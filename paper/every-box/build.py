"""Fill the figures into every-box.src.html and print it to PDF with headless Chrome or Edge.
KaTeX is loaded from a CDN, so this needs a network connection.  usage: python build.py"""
import os, re, subprocess, tempfile
from pathlib import Path
from figures import *
here = Path(__file__).resolve().parent
l1, l2 = fig_line()
fill = {'ends': fig_ends(), 'sites': fig_sites(), 'loop': fig_loop(), 'gamma': fig_gamma(), 'moves': fig_moves(),
        'line1': l1, 'line2': l2, 'frozen': fig_frozen(), 'stairs': fig_stairs()}
log = [eval(l.split(' no failure')[0]) for l in (here / 'check_parity.txt').read_text().splitlines()]
fill['parity_slabs'] = f"{sum(d['slabs'] for d in log):,}"
fill['parity_curves'] = f"{sum(d['curves of arcs only'] + d['curves with a grid edge'] for d in log):,}"
t = re.sub(r'\{\{(\w+)\}\}', lambda m: fill.pop(m[1]), (here / 'every-box.src.html').read_text(encoding='utf-8'))
assert not fill
(here / 'every-box.html').write_text(t, encoding='utf-8')
browsers = [r'C:\Program Files\Google\Chrome\Application\chrome.exe', r'C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe',
            '/usr/bin/google-chrome', '/usr/bin/chromium', '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome']
with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as profile:
    subprocess.run([next(b for b in browsers if os.path.exists(b)), '--headless', '--disable-gpu', '--no-first-run', '--user-data-dir=' + profile,
                    '--no-pdf-header-footer', '--virtual-time-budget=20000', '--print-to-pdf=' + str(here / 'every-box.pdf'),
                    (here / 'every-box.html').as_uri()], check=True, capture_output=True)
print('wrote', here / 'every-box.pdf')
