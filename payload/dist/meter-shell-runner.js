'use strict';

/**
 * Local shell code-block runner for 哈基米.app main process.
 *
 * Responsibilities:
 * - Resolves the active conversation's workspace directory (`cwd`) from
 *   `GetAllCascadeTrajectories` so relative paths (`./build-hakimi.sh`, `npm test`)
 *   and absolute paths work seamlessly without manually opening a terminal.
 * - Executes user-clicked shell code blocks inline with streaming stdout/stderr,
 *   process-group termination, output cap, and login-shell PATH preservation.
 * - Routes commands that restart the running `哈基米.app` (or explicit external
 *   terminal requests) to a detached `.command` script in macOS Terminal.app so
 *   restarting the host never kills the script mid-flight.
 */

const crypto = require('crypto');
const fs = require('fs');
const os = require('os');
const path = require('path');
const { fileURLToPath } = require('url');
const { spawn } = require('child_process');

const MAX_COMMAND_BYTES = 64 * 1024;
const MAX_OUTPUT_BYTES = 256 * 1024;
const MAX_CONCURRENT_PER_WINDOW = 8;
const DEFAULT_TIMEOUT_MS = 10 * 60 * 1000;
const CWD_CACHE_TTL_MS = 15 * 1000;
const FLUSH_INTERVAL_MS = 40;
const UUID_RE = /^[a-f\d-]{36}$/i;

// Strip ANSI/OSC terminal escape sequences for clean inline rendering
const ANSI_ESCAPE_RE = /\x1B(?:\][^\x07\x1B]*(?:\x07|\x1B\\)|\[[0-?]*[ -/]*[@-~]|[@-Z\\-_])/g;

const STRIPPED_ELECTRON_ENV_KEYS = [
  'ELECTRON_RUN_AS_NODE',
  'ELECTRON_NO_ASAR',
  'ELECTRON_OZONE_PLATFORM_HINT',
  'NODE_OPTIONS',
  'DEV_URL',
];

const WIN_POWERSHELL_LANGS = new Set(['powershell', 'ps1', 'pwsh']);
const WIN_CMD_LANGS = new Set(['cmd', 'bat', 'dos']);
const POSIX_SHELL_LANGS = new Set(['bash', 'sh', 'zsh', 'shellscript']);

const cwdCache = new Map();
const activeRuns = new Map();

function stripAnsi(text) {
  return String(text || '').replace(ANSI_ESCAPE_RE, '');
}

function shellQuotePosix(str) {
  return `'${String(str).replace(/'/g, `'\\''`)}'`;
}

function shellQuotePowerShellSingle(str) {
  return `'${String(str).replace(/'/g, "''")}'`;
}

function normalizeShellLanguage(raw) {
  if (typeof raw !== 'string') return '';
  return raw.trim().toLowerCase().replace(/^language-|^lang-/, '').trim();
}

function looksLikePowerShellCommand(command) {
  const text = String(command || '');
  return (
    /(?:^|[\s;|&])\.\\[^\s]+\.ps1(?:\s|$)/im.test(text) ||
    /(?:^|[\s;|&])powershell(?:\.exe)?\b|(?:^|[\s;|&])pwsh(?:\.exe)?\b/im.test(text) ||
    /\$env:[A-Za-z_][A-Za-z0-9_]*/i.test(text) ||
    /(?:^|[\s;|&])(?:Get|Set|New|Remove|Invoke|Test|Select|Write|Start|Stop)-[A-Z][A-Za-z]+\b/m.test(text)
  );
}

function encodePowerShellCommand(script) {
  const wrapped = [
    '[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)',
    '$OutputEncoding = [System.Text.UTF8Encoding]::new($false)',
    '$global:LASTEXITCODE = 0',
    String(script || '').replace(/\r?\n/g, '\r\n'),
    'if ($null -ne $LASTEXITCODE -and $LASTEXITCODE -ne 0) { exit $LASTEXITCODE } elseif (-not $?) { exit 1 }',
  ].join('\r\n');
  return Buffer.from(wrapped, 'utf16le').toString('base64');
}

function findWindowsPowerShell(options = {}) {
  if (options.powershellBin) return options.powershellBin;
  const env = options.env || process.env;
  const fsImpl = options.fs || fs;
  const lang = normalizeShellLanguage(options.language);
  if (lang === 'pwsh') {
    const pwshCandidates = [
      path.join(env.ProgramFiles || 'C:\\Program Files', 'PowerShell', '7', 'pwsh.exe'),
    ];
    for (const cand of pwshCandidates) {
      try {
        if (fsImpl.existsSync(cand)) return cand;
      } catch {}
    }
  }
  const sysRoot = env.SystemRoot || env.WINDIR || 'C:\\Windows';
  const winPs = path.join(sysRoot, 'System32', 'WindowsPowerShell', 'v1.0', 'powershell.exe');
  try {
    if (fsImpl.existsSync(winPs)) return winPs;
  } catch {}
  return 'powershell.exe';
}

function findWindowsGitBash(options = {}) {
  if (options.gitBashBin !== undefined) return options.gitBashBin || null;
  const env = options.env || process.env;
  const fsImpl = options.fs || fs;
  const candidates = [];
  if (env.HAKIMI_GIT_BASH) candidates.push(env.HAKIMI_GIT_BASH);
  const pf = env.ProgramFiles || 'C:\\Program Files';
  const pf86 = env['ProgramFiles(x86)'] || 'C:\\Program Files (x86)';
  const localAppData = env.LOCALAPPDATA || '';
  candidates.push(
    path.join(pf, 'Git', 'bin', 'bash.exe'),
    path.join(pf, 'Git', 'usr', 'bin', 'bash.exe'),
    path.join(pf86, 'Git', 'bin', 'bash.exe'),
    path.join(pf86, 'Git', 'usr', 'bin', 'bash.exe')
  );
  if (localAppData) {
    candidates.push(
      path.join(localAppData, 'Programs', 'Git', 'bin', 'bash.exe'),
      path.join(localAppData, 'Programs', 'Git', 'usr', 'bin', 'bash.exe')
    );
  }
  const pathVal = env.PATH || env.Path || '';
  for (const dir of String(pathVal).split(';')) {
    const trimmed = dir.trim();
    if (!trimmed) continue;
    const cand = path.join(trimmed, 'bash.exe');
    if (/[\\/](?:system32|syswow64|windowsapps)[\\/]bash\.exe$/i.test(cand)) continue;
    candidates.push(cand);
  }
  for (const cand of candidates) {
    try {
      if (cand && fsImpl.existsSync(cand)) return cand;
    } catch {}
  }
  return null;
}

function findWindowsTerminal(options = {}) {
  if (options.wtBin !== undefined) return options.wtBin || null;
  const env = options.env || process.env;
  const fsImpl = options.fs || fs;
  const localAppData = env.LOCALAPPDATA || '';
  if (localAppData) {
    const wt = path.join(localAppData, 'Microsoft', 'WindowsApps', 'wt.exe');
    try {
      if (fsImpl.existsSync(wt)) return wt;
    } catch {}
  }
  return null;
}

function uriOrPathToDirectory(raw, options = {}) {
  if (typeof raw !== 'string') return null;
  const trimmed = raw.trim();
  if (!trimmed) return null;
  const homeDir = options.homeDir || os.homedir();
  const fsImpl = options.fs || fs;

  let candidate = trimmed;
  if (/^file:\/\//i.test(candidate)) {
    try {
      candidate = fileURLToPath(candidate);
    } catch {
      try {
        const u = new URL(candidate);
        candidate = decodeURIComponent(u.pathname || '');
      } catch {
        return null;
      }
    }
  } else if (candidate === '~') {
    candidate = homeDir;
  } else if (candidate.startsWith('~/') || candidate.startsWith('~\\')) {
    candidate = path.join(homeDir, candidate.slice(2));
  }

  if (!path.isAbsolute(candidate)) return null;
  const resolved = path.resolve(candidate);
  try {
    const stat = fsImpl.statSync(resolved);
    if (stat.isDirectory()) return resolved;
    const parent = path.dirname(resolved);
    if (fsImpl.statSync(parent).isDirectory()) return parent;
  } catch {
    return null;
  }
  return null;
}

function extractWorkspaceCandidatesFromSummary(summary) {
  if (!summary || typeof summary !== 'object') return [];
  const out = [];
  const push = (val) => {
    if (typeof val === 'string' && val.trim()) out.push(val.trim());
  };
  const collectWorkspaceList = (list) => {
    if (!Array.isArray(list)) return;
    for (const ws of list) {
      if (!ws || typeof ws !== 'object') continue;
      push(ws.workspaceFolderAbsoluteUri);
      push(ws.workspace_folder_absolute_uri);
      push(ws.gitRootAbsoluteUri);
      push(ws.git_root_absolute_uri);
      push(ws.uri);
      push(ws.path);
    }
  };

  collectWorkspaceList(summary.workspaces);
  collectWorkspaceList(summary.trajectoryMetadata?.workspaces);
  collectWorkspaceList(summary.trajectory_metadata?.workspaces);

  const uriLists = [
    summary.workspaceUris,
    summary.workspace_uris,
    summary.trajectoryMetadata?.workspaceUris,
    summary.trajectoryMetadata?.workspace_uris,
    summary.trajectory_metadata?.workspaceUris,
    summary.trajectory_metadata?.workspace_uris,
    summary.metadata?.workspaceUris,
  ];
  for (const list of uriLists) {
    if (Array.isArray(list)) {
      for (const item of list) push(item);
    }
  }
  return out;
}

async function resolveConversationCwd(options = {}) {
  const homeDir = options.homeDir || os.homedir();
  const fsImpl = options.fs || fs;
  const cascadeId = typeof options.cascadeId === 'string' ? options.cascadeId.trim() : '';
  const workspaceUriHint = typeof options.workspaceUriHint === 'string' ? options.workspaceUriHint.trim() : '';
  const explicitCwd = typeof options.cwd === 'string' ? options.cwd.trim() : '';

  if (explicitCwd) {
    const dir = uriOrPathToDirectory(explicitCwd, { homeDir, fs: fsImpl });
    if (dir) return { ok: true, cwd: dir, cwdSource: 'explicit' };
  }

  const now = Date.now();
  if (cascadeId && UUID_RE.test(cascadeId) && options.bypassCache !== true) {
    const cached = cwdCache.get(cascadeId);
    if (cached && now - cached.ts < CWD_CACHE_TTL_MS) {
      const stillValid = uriOrPathToDirectory(cached.cwd, { homeDir, fs: fsImpl });
      if (stillValid) {
        return { ok: true, cwd: stillValid, cwdSource: cached.cwdSource };
      }
      cwdCache.delete(cascadeId);
    }
  }

  if (cascadeId && UUID_RE.test(cascadeId) && typeof options.callRpc === 'function') {
    try {
      const allTraj = await options.callRpc('GetAllCascadeTrajectories', {});
      const summaries = allTraj?.trajectorySummaries || {};
      const summary = summaries[cascadeId];
      const candidates = extractWorkspaceCandidatesFromSummary(summary);
      for (const raw of candidates) {
        const dir = uriOrPathToDirectory(raw, { homeDir, fs: fsImpl });
        if (dir) {
          cwdCache.set(cascadeId, { cwd: dir, cwdSource: 'workspace', ts: now });
          if (cwdCache.size > 64) {
            const oldestKey = cwdCache.keys().next().value;
            if (oldestKey) cwdCache.delete(oldestKey);
          }
          return { ok: true, cwd: dir, cwdSource: 'workspace' };
        }
      }
    } catch {}
  }

  if (workspaceUriHint) {
    const dir = uriOrPathToDirectory(workspaceUriHint, { homeDir, fs: fsImpl });
    if (dir) {
      return { ok: true, cwd: dir, cwdSource: 'hint' };
    }
  }

  const fallback = uriOrPathToDirectory(homeDir, { homeDir, fs: fsImpl }) || os.tmpdir();
  return { ok: true, cwd: fallback, cwdSource: 'home' };
}

/**
 * Detect commands that will quit/restart the running `哈基米.app` host process
 * (so running them inline inside the host would terminate the script mid-flight).
 */
function detectHostRestartCommand(command) {
  const text = String(command || '');
  const lines = text
    .split(/\r?\n/)
    .map((line) => line.replace(/(^|\s)#.*$/, '').trim())
    .filter((line) => line && !/^(?:rem(?:\s|$)|::)/i.test(line));

  for (const line of lines) {
    if (/(?:^|[\s/;|&])build-hakimi\.sh(?:\s|$)/.test(line)) {
      const safeFlags = /--stage-only\b|--no-restart\b|--no-open\b|--cli-only\b|--help\b|-h\b/;
      if (!safeFlags.test(line)) {
        return {
          needsExternalTerminal: true,
          reason: '检测到会覆盖并重启当前 哈基米.app 的构建命令，已自动在独立终端窗口运行以避免中断',
        };
      }
    }
    if (/(?:^|[\s/;|&])set-hakimi-icon\.sh(?:\s|$)/.test(line)) {
      if (/(?:^|\s)(?:--restart|-r)(?:\s|$)/.test(line)) {
        return {
          needsExternalTerminal: true,
          reason: '检测到会重启当前 哈基米.app 的图标替换命令，已自动在独立终端窗口运行以避免中断',
        };
      }
    }
    if (/(?:^|[\s/\\;|&])(?:build-hakimi\.ps1|build-hakimi-win\.js)(?:\s|$)/i.test(line)) {
      const safeWinFlags = /--stage-only\b|-StageOnly\b|--no-restart\b|-NoRestart\b|--no-open\b|--help\b|-h\b/i;
      if (!safeWinFlags.test(line)) {
        return {
          needsExternalTerminal: true,
          reason: '检测到会覆盖并重启当前哈基米客户端的构建命令，已自动在独立终端窗口运行以避免中断',
        };
      }
    }
    if (/(?:^|[\s/\\;|&])install-hakimi\.bat(?:\s|$)/i.test(line)) {
      return {
        needsExternalTerminal: true,
        reason: '检测到会覆盖并重启当前哈基米客户端的安装脚本，已自动在独立终端窗口运行以避免中断',
      };
    }
    if (/(?:^|[\s;&|])npm\s+run\s+build:win(?:\s|$)/i.test(line)) {
      if (!/--stage-only\b|--no-restart\b/i.test(line)) {
        return {
          needsExternalTerminal: true,
          reason: '检测到会覆盖并重启当前哈基米客户端的构建命令，已自动在独立终端窗口运行以避免中断',
        };
      }
    }
  }

  return { needsExternalTerminal: false, reason: null };
}

function resolveLoginShell(options = {}) {
  const env = options.env || process.env;
  const fsImpl = options.fs || fs;
  const platform = options.platform || process.platform;
  if (platform === 'win32') {
    const lang = normalizeShellLanguage(options.language);
    const cmdText = String(options.command || '');
    const cmdBin = env.ComSpec || 'cmd.exe';
    const psRunner = () => ({
      shell: findWindowsPowerShell(options),
      kind: 'powershell',
      argsFor: (cmd) => [
        '-NoProfile',
        '-NonInteractive',
        '-ExecutionPolicy',
        'Bypass',
        '-EncodedCommand',
        encodePowerShellCommand(cmd),
      ],
    });
    if (WIN_POWERSHELL_LANGS.has(lang)) {
      return psRunner();
    }
    if (WIN_CMD_LANGS.has(lang)) {
      return {
        shell: cmdBin,
        kind: 'cmd',
        argsFor: (cmd) => ['/d', '/s', '/c', `chcp 65001 >nul 2>&1 & ${cmd}`],
      };
    }
    if (POSIX_SHELL_LANGS.has(lang)) {
      const gitBash = findWindowsGitBash(options);
      if (gitBash) {
        return { shell: gitBash, kind: 'git-bash', argsFor: (cmd) => ['-c', cmd] };
      }
      if (looksLikePowerShellCommand(cmdText) || cmdText.includes('\n')) {
        return psRunner();
      }
      return { shell: cmdBin, kind: 'cmd', argsFor: (cmd) => ['/d', '/s', '/c', cmd] };
    }
    if (looksLikePowerShellCommand(cmdText) || cmdText.includes('\n')) {
      return psRunner();
    }
    return { shell: cmdBin, kind: 'cmd', argsFor: (cmd) => ['/d', '/s', '/c', cmd] };
  }
  const preferred = [env.SHELL, '/bin/zsh', '/bin/bash', '/bin/sh'].filter(Boolean);
  for (const cand of preferred) {
    const base = path.basename(cand);
    if (!['zsh', 'bash', 'sh'].includes(base)) continue;
    try {
      if (fsImpl.existsSync(cand)) {
        const flag = base === 'sh' ? '-c' : '-lc';
        return { shell: cand, kind: 'posix', argsFor: (cmd) => [flag, cmd] };
      }
    } catch {}
  }
  return { shell: '/bin/sh', kind: 'posix', argsFor: (cmd) => ['-c', cmd] };
}

function buildCleanChildEnv(options = {}) {
  const baseEnv = { ...(options.env || process.env) };
  for (const k of STRIPPED_ELECTRON_ENV_KEYS) {
    delete baseEnv[k];
  }
  if (!baseEnv.LANG) baseEnv.LANG = 'en_US.UTF-8';
  baseEnv.TERM = 'xterm-256color';
  baseEnv.CLICOLOR = '0';
  baseEnv.NO_COLOR = '1';
  baseEnv.FORCE_COLOR = '0';

  const platform = options.platform || process.platform;
  if (platform === 'win32') {
    if (!baseEnv.PYTHONUTF8) baseEnv.PYTHONUTF8 = '1';
    if (!baseEnv.PYTHONIOENCODING) baseEnv.PYTHONIOENCODING = 'utf-8';
  }

  // Ensure standard macOS / Homebrew tool paths are present even before login shell rc runs
  if (platform === 'darwin') {
    const extra = ['/opt/homebrew/bin', '/opt/homebrew/sbin', '/usr/local/bin', '/usr/bin', '/bin', '/usr/sbin', '/sbin'];
    const current = String(baseEnv.PATH || '').split(':').filter(Boolean);
    const merged = [...current];
    for (const p of extra) {
      if (!merged.includes(p)) merged.push(p);
    }
    baseEnv.PATH = merged.join(':');
  }
  return baseEnv;
}

function launchInExternalTerminal(command, cwd, options = {}) {
  const platform = options.platform || process.platform;
  const fsImpl = options.fs || fs;
  const spawnImpl = options.spawn || spawn;
  const tmpDir = options.tmpDir || os.tmpdir();
  const token = crypto.randomBytes(6).toString('hex');

  if (platform === 'win32') {
    const lang = normalizeShellLanguage(options.language);
    const env = options.env || process.env;
    const wtBin = findWindowsTerminal(options);
    const cmdBin = env.ComSpec || 'cmd.exe';
    const childEnv = buildCleanChildEnv(options);

    if (WIN_CMD_LANGS.has(lang)) {
      const scriptPath = path.join(tmpDir, `hakimi-run-${Date.now()}-${token}.cmd`);
      const safeCwd = String(cwd).replace(/"/g, '""');
      const scriptContent = [
        '@echo off',
        'chcp 65001 >nul 2>&1',
        `cd /d "${safeCwd}" || exit /b 1`,
        `echo [Hakimi] cwd: ${cwd}`,
        String(command).replace(/\r?\n/g, '\r\n'),
        'echo.',
        'echo [Hakimi] exit code: %ERRORLEVEL%',
        '',
      ].join('\r\n');
      fsImpl.writeFileSync(scriptPath, scriptContent, { encoding: 'utf8' });

      const cleanupCmd = `call "${scriptPath}" & del /f /q "${scriptPath}" >nul 2>&1`;
      let child;
      if (wtBin) {
        child = spawnImpl(wtBin, ['-d', cwd, cmdBin, '/d', '/k', cleanupCmd], {
          cwd,
          env: childEnv,
          detached: true,
          stdio: 'ignore',
        });
      } else {
        child = spawnImpl(cmdBin, ['/d', '/c', 'start', 'Hakimi Terminal', '/D', cwd, cmdBin, '/d', '/k', cleanupCmd], {
          cwd,
          env: childEnv,
          detached: true,
          stdio: 'ignore',
          windowsHide: true,
        });
      }
      if (child && typeof child.unref === 'function') child.unref();
      return {
        ok: true,
        mode: 'terminal',
        scriptPath,
        launcher: wtBin ? 'wt' : 'start',
      };
    }

    const scriptPath = path.join(tmpDir, `hakimi-run-${Date.now()}-${token}.ps1`);
    const psBin = findWindowsPowerShell(options);
    const scriptContent = [
      '\uFEFF[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)',
      '$OutputEncoding = [System.Text.UTF8Encoding]::new($false)',
      `Set-Location -LiteralPath ${shellQuotePowerShellSingle(cwd)}`,
      `Write-Host ${shellQuotePowerShellSingle(`[哈基米] cwd: ${cwd}`)} -ForegroundColor DarkGray`,
      'Remove-Item -LiteralPath $MyInvocation.MyCommand.Path -Force -ErrorAction SilentlyContinue',
      String(command).replace(/\r?\n/g, '\r\n'),
      '$hakimiRc = if ($null -ne $LASTEXITCODE) { $LASTEXITCODE } elseif ($?) { 0 } else { 1 }',
      'Write-Host "`n[哈基米] 退出码: $hakimiRc" -ForegroundColor DarkGray',
      '',
    ].join('\r\n');
    fsImpl.writeFileSync(scriptPath, scriptContent, { encoding: 'utf8' });

    const psArgs = ['-NoExit', '-NoProfile', '-ExecutionPolicy', 'Bypass', '-File', scriptPath];
    let child;
    if (wtBin) {
      child = spawnImpl(wtBin, ['-d', cwd, psBin, ...psArgs], {
        cwd,
        env: childEnv,
        detached: true,
        stdio: 'ignore',
      });
    } else {
      child = spawnImpl(cmdBin, ['/d', '/c', 'start', 'Hakimi Terminal', '/D', cwd, psBin, ...psArgs], {
        cwd,
        env: childEnv,
        detached: true,
        stdio: 'ignore',
        windowsHide: true,
      });
    }
    if (child && typeof child.unref === 'function') child.unref();
    return {
      ok: true,
      mode: 'terminal',
      scriptPath,
      launcher: wtBin ? 'wt' : 'start',
    };
  }

  if (platform !== 'darwin') {
    return { ok: false, error: '当前平台暂不支持独立终端启动，请使用内嵌运行模式' };
  }
  const scriptPath = path.join(tmpDir, `hakimi-run-${Date.now()}-${token}.command`);

  const scriptContent = [
    '#!/bin/zsh',
    'clear',
    `cd ${shellQuotePosix(cwd)} || exit 1`,
    `printf '\\033[90m[哈基米] cwd: %s\\033[0m\\n' ${shellQuotePosix(cwd)}`,
    'rm -f -- "$0" 2>/dev/null || true',
    String(command),
    '_hakimi_rc=$?',
    'printf "\\n\\033[90m[哈基米] 退出码: %d\\033[0m\\n" "$_hakimi_rc"',
    'exit "$_hakimi_rc"',
    '',
  ].join('\n');

  fsImpl.writeFileSync(scriptPath, scriptContent, { encoding: 'utf8', mode: 0o700 });

  const openBin = fsImpl.existsSync('/usr/bin/open') ? '/usr/bin/open' : 'open';
  const child = spawnImpl(openBin, ['-a', 'Terminal', scriptPath], {
    cwd,
    env: buildCleanChildEnv(options),
    detached: true,
    stdio: 'ignore',
  });
  if (child && typeof child.unref === 'function') child.unref();

  return {
    ok: true,
    mode: 'terminal',
    scriptPath,
  };
}

function killProcessGroup(pid, signal) {
  if (!Number.isInteger(pid) || pid <= 0) return;
  if (process.platform === 'win32') {
    try {
      const killer = spawn('taskkill.exe', ['/PID', String(pid), '/T', '/F'], {
        stdio: 'ignore',
        windowsHide: true,
      });
      if (killer && typeof killer.unref === 'function') killer.unref();
      return;
    } catch {}
  } else {
    try {
      process.kill(-pid, signal);
      return;
    } catch {}
  }
  try {
    process.kill(pid, signal);
  } catch {}
}

function countActiveRunsForOwner(ownerKey) {
  let count = 0;
  for (const entry of activeRuns.values()) {
    if (entry.ownerKey === ownerKey) count += 1;
  }
  return count;
}

function startCodeBlockRun(payload = {}, options = {}) {
  const command = typeof payload.command === 'string' ? payload.command.replace(/\r\n/g, '\n') : '';
  if (!command.trim()) {
    return { ok: false, error: '命令内容为空' };
  }
  if (Buffer.byteLength(command, 'utf8') > MAX_COMMAND_BYTES) {
    return { ok: false, error: '命令内容过长（超过 64KB 限制）' };
  }

  const cwd = options.cwd || os.homedir();
  const cwdSource = options.cwdSource || 'home';
  const requestedMode = payload.mode === 'terminal' ? 'terminal' : payload.mode === 'inline' ? 'inline' : 'auto';
  const language = normalizeShellLanguage(payload.language || options.language || '');
  const platform = options.platform || process.platform;
  const fsImpl = options.fs || fs;

  const restartCheck = requestedMode === 'auto' ? detectHostRestartCommand(command) : { needsExternalTerminal: false, reason: null };
  if (requestedMode === 'terminal' || restartCheck.needsExternalTerminal) {
    const ext = launchInExternalTerminal(command, cwd, { ...options, language });
    if (!ext.ok) return ext;
    const runId = `term-${Date.now()}-${crypto.randomBytes(4).toString('hex')}`;
    return {
      ok: true,
      runId,
      mode: 'terminal',
      cwd,
      cwdSource,
      autoTerminalReason: restartCheck.reason,
    };
  }

  const ownerKey = options.ownerKey || 'default';
  if (countActiveRunsForOwner(ownerKey) >= MAX_CONCURRENT_PER_WINDOW) {
    return { ok: false, error: `当前窗口同时运行的命令已达上限 (${MAX_CONCURRENT_PER_WINDOW})，请先停止部分任务` };
  }

  const runId = `run-${Date.now()}-${crypto.randomBytes(4).toString('hex')}`;
  const startedAt = Date.now();
  const emit = typeof options.emit === 'function' ? options.emit : () => {};
  const spawnImpl = options.spawn || spawn;
  const maxOutputBytes = Number(options.maxOutputBytes) > 0 ? Number(options.maxOutputBytes) : MAX_OUTPUT_BYTES;
  const timeoutMs = Number(options.timeoutMs) > 0 ? Number(options.timeoutMs) : DEFAULT_TIMEOUT_MS;
  const { shell, kind, argsFor } = resolveLoginShell({ ...options, language, command });

  let tempBatchScript = null;
  let spawnArgs;
  if (platform === 'win32' && kind === 'cmd' && command.includes('\n')) {
    const tmpDir = options.tmpDir || os.tmpdir();
    tempBatchScript = path.join(tmpDir, `hakimi-inline-${Date.now()}-${crypto.randomBytes(4).toString('hex')}.cmd`);
    const batchBody = ['@echo off', 'chcp 65001 >nul 2>&1', command.replace(/\r?\n/g, '\r\n'), ''].join('\r\n');
    try {
      fsImpl.writeFileSync(tempBatchScript, batchBody, { encoding: 'utf8' });
    } catch (err) {
      return { ok: false, error: err?.message || String(err) };
    }
    spawnArgs = ['/d', '/c', tempBatchScript];
  } else {
    spawnArgs = argsFor(command);
  }

  let child;
  try {
    child = spawnImpl(shell, spawnArgs, {
      cwd,
      env: buildCleanChildEnv(options),
      detached: platform !== 'win32',
      windowsHide: platform === 'win32',
      stdio: ['ignore', 'pipe', 'pipe'],
    });
  } catch (err) {
    if (tempBatchScript) {
      try { fsImpl.unlinkSync(tempBatchScript); } catch {}
    }
    return { ok: false, error: err?.message || String(err) };
  }

  const entry = {
    runId,
    ownerKey,
    child,
    cwd,
    startedAt,
    totalBytes: 0,
    truncated: false,
    stopped: false,
    timedOut: false,
    finished: false,
    pendingChunks: [],
    flushTimer: null,
    timeoutTimer: null,
    killTimer: null,
  };
  activeRuns.set(runId, entry);

  const flushPending = () => {
    if (entry.flushTimer) {
      clearTimeout(entry.flushTimer);
      entry.flushTimer = null;
    }
    if (!entry.pendingChunks.length) return;
    const batch = entry.pendingChunks.splice(0, entry.pendingChunks.length);
    for (const item of batch) {
      try {
        emit({ runId, type: 'chunk', stream: item.stream, text: item.text });
      } catch {}
    }
  };

  const enqueueChunk = (stream, rawBuf) => {
    if (entry.finished || entry.truncated) return;
    const clean = stripAnsi(Buffer.isBuffer(rawBuf) ? rawBuf.toString('utf8') : String(rawBuf || ''));
    if (!clean) return;
    const bytes = Buffer.byteLength(clean, 'utf8');
    let textToSend = clean;
    if (entry.totalBytes + bytes > maxOutputBytes) {
      const remaining = Math.max(0, maxOutputBytes - entry.totalBytes);
      textToSend = remaining > 0 ? Buffer.from(clean, 'utf8').subarray(0, remaining).toString('utf8') : '';
      entry.totalBytes = maxOutputBytes;
      entry.truncated = true;
    } else {
      entry.totalBytes += bytes;
    }

    if (textToSend) {
      const last = entry.pendingChunks[entry.pendingChunks.length - 1];
      if (last && last.stream === stream) {
        last.text += textToSend;
      } else {
        entry.pendingChunks.push({ stream, text: textToSend });
      }
    }
    if (entry.truncated) {
      entry.pendingChunks.push({ stream: 'stderr', text: '\n[输出超过上限，后续内容已省略]\n' });
      flushPending();
      return;
    }
    if (!entry.flushTimer) {
      entry.flushTimer = setTimeout(flushPending, FLUSH_INTERVAL_MS);
      if (typeof entry.flushTimer.unref === 'function') entry.flushTimer.unref();
    }
  };

  const finalize = ({ exitCode = null, signal = null, error = null }) => {
    if (entry.finished) return;
    entry.finished = true;
    if (entry.timeoutTimer) {
      clearTimeout(entry.timeoutTimer);
      entry.timeoutTimer = null;
    }
    if (entry.killTimer) {
      clearTimeout(entry.killTimer);
      entry.killTimer = null;
    }
    flushPending();
    activeRuns.delete(runId);
    if (tempBatchScript) {
      try { fsImpl.unlinkSync(tempBatchScript); } catch {}
      tempBatchScript = null;
    }
    try {
      emit({
        runId,
        type: 'exit',
        exitCode: typeof exitCode === 'number' ? exitCode : null,
        signal: signal || null,
        durationMs: Math.max(0, Date.now() - startedAt),
        truncated: entry.truncated,
        stopped: entry.stopped,
        timedOut: entry.timedOut,
        error: error || null,
      });
    } catch {}
  };

  if (child.stdout) {
    child.stdout.on('data', (chunk) => enqueueChunk('stdout', chunk));
  }
  if (child.stderr) {
    child.stderr.on('data', (chunk) => enqueueChunk('stderr', chunk));
  }
  child.on('error', (err) => {
    finalize({ exitCode: null, signal: null, error: err?.message || String(err) });
  });
  child.on('close', (code, signal) => {
    finalize({ exitCode: code, signal });
  });

  entry.timeoutTimer = setTimeout(() => {
    if (entry.finished) return;
    entry.timedOut = true;
    stopCodeBlockRun(runId, { reason: 'timeout' });
  }, timeoutMs);
  if (typeof entry.timeoutTimer.unref === 'function') entry.timeoutTimer.unref();

  return {
    ok: true,
    runId,
    mode: 'inline',
    cwd,
    cwdSource,
    pid: child.pid || null,
  };
}

function stopCodeBlockRun(runId, options = {}) {
  const id = typeof runId === 'string' ? runId.trim() : '';
  const entry = activeRuns.get(id);
  if (!entry || entry.finished) {
    return { ok: true, alreadyFinished: true };
  }
  if (options.ownerKey && entry.ownerKey !== options.ownerKey) {
    return { ok: false, error: '无权终止其他窗口的命令' };
  }
  if (options.reason !== 'timeout') {
    entry.stopped = true;
  }
  const pid = entry.child?.pid;
  killProcessGroup(pid, 'SIGTERM');
  if (!entry.killTimer) {
    entry.killTimer = setTimeout(() => {
      if (!entry.finished) killProcessGroup(pid, 'SIGKILL');
    }, 1500);
    if (typeof entry.killTimer.unref === 'function') entry.killTimer.unref();
  }
  return { ok: true, stopped: true };
}

function stopAllRunsForOwner(ownerKey) {
  let stopped = 0;
  for (const [runId, entry] of activeRuns.entries()) {
    if (!ownerKey || entry.ownerKey === ownerKey) {
      stopCodeBlockRun(runId);
      stopped += 1;
    }
  }
  return stopped;
}

function clearCachesForTest() {
  cwdCache.clear();
}

function getActiveRunCountForTest() {
  return activeRuns.size;
}

module.exports = {
  MAX_COMMAND_BYTES,
  MAX_OUTPUT_BYTES,
  MAX_CONCURRENT_PER_WINDOW,
  stripAnsi,
  shellQuotePosix,
  shellQuotePowerShellSingle,
  encodePowerShellCommand,
  findWindowsPowerShell,
  findWindowsGitBash,
  findWindowsTerminal,
  uriOrPathToDirectory,
  extractWorkspaceCandidatesFromSummary,
  resolveConversationCwd,
  detectHostRestartCommand,
  resolveLoginShell,
  buildCleanChildEnv,
  launchInExternalTerminal,
  startCodeBlockRun,
  stopCodeBlockRun,
  stopAllRunsForOwner,
  clearCachesForTest,
  getActiveRunCountForTest,
};
