# Build the PDF from the HTML source with headless Chrome or Edge. KaTeX is loaded from a CDN, so this needs
# a network connection.  usage: python build.py [name]      (default: connectivity-3xMxN)
import os, subprocess, sys, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
name = sys.argv[1] if len(sys.argv) > 1 else 'connectivity-3xMxN'
browsers = [r'C:\Program Files\Google\Chrome\Application\chrome.exe',
            r'C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe',
            '/usr/bin/google-chrome', '/usr/bin/chromium',
            '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome']
browser = next(b for b in browsers if os.path.exists(b))
with tempfile.TemporaryDirectory() as profile:
    subprocess.run([browser, '--headless', '--disable-gpu', '--no-first-run', '--user-data-dir=' + profile,
                    '--no-pdf-header-footer', '--virtual-time-budget=20000',
                    '--print-to-pdf=' + str(here / (name + '.pdf')), (here / (name + '.html')).as_uri()],
                   check=True, capture_output=True)
print('wrote', here / (name + '.pdf'))
