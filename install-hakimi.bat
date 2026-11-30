@echo off
chcp 65001 >nul
setlocal
echo ========================================================
echo   Antigravity Hakimi (Windows Standalone Installer)
echo ========================================================
echo.
powershell.exe -NoProfile -ExecutionPolicy Bypass -File "%~dp0build-hakimi.ps1" %*
set EXIT_CODE=%ERRORLEVEL%
echo.
if not "%EXIT_CODE%"=="0" (
  echo [ERROR] Build failed with exit code %EXIT_CODE%.
  pause
  exit /b %EXIT_CODE%
)
echo [OK] Done! You can launch Hakimi from Desktop or Start Menu.
pause
exit /b 0
