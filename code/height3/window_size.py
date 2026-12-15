# Smaller windows for the Theorem 17 formula: rebuild straight_window.formula with an n x n window (p at the
# four central corners) and the matching psi range, and solve with CaDiCaL. Needs PySAT (pip install python-sat).
# No certificates are produced, so these results are not part of the proof.
# usage: python window_size.py n
import sys
from pathlib import Path
from pysat.solvers import Cadical153
n = int(sys.argv[1])
lo, hi = n // 2 - 1, n // 2
maxdist = max(abs(a - b) + abs(c - d) for a in (lo, hi) for c in (lo, hi) for b in (1, n - 1) for d in (1, n - 1))
limit = 2 * maxdist + 1
src = Path(__file__).with_name('straight_window.py').read_text(encoding='utf-8').split("def check(")[0]
assert src.count("    n = 14\n") == 1 and src.count("    limit = 29\n") == 1
src = src.replace("    n = 14\n", "    n = %d\n" % n).replace("    limit = 29\n", "    limit = %d\n" % limit)
ns = {}
exec(compile(src, 'sw_n', 'exec'), ns)
for x in (lo, hi):
    for y in (lo, hi):
        total, clauses = ns['formula'](x, y)
        with Cadical153(bootstrap_with=clauses) as s:
            r = s.solve()
        print('window', n, 'p', (x, y), 'limit', limit, 'clauses', len(clauses), 'SAT (no contradiction)' if r else 'UNSAT', flush=True)
