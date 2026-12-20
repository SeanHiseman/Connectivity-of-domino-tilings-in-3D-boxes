"""Replay the 6x6x4 supports, rebuild the CNF, and verify the hinted proof.
Requires Python with assertions enabled. Uses no SAT libraries.
"""
import gzip
import json
from pathlib import Path

from pat_core import Box, initial, placements, unpack

PROOF = Path(__file__).with_name('pat_664.txt.gz')


def formula(walks):
    b = Box(6,6,4)
    clauses = initial(b)
    for w in walks:
        assert unpack(w)[1][:2] < (0,0)
        clauses.extend(placements(b,w))
    return clauses


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    with gzip.open(PROOF,'rt') as f:
        walks = json.loads(next(f))
        clauses = formula(walks)
        db = [None] + list(map(frozenset, clauses))
        for line in f:
            row = list(map(int,line.split()))
            i = row.index(0)
            goal = frozenset(row[:i])
            false = set(goal)
            for k in row[i+1:]:
                assert 0 < k < len(db)
                rest = db[k] - false
                if not rest:
                    break
                assert len(rest) == 1
                false.add(-next(iter(rest)))
            else:
                raise ValueError('missing contradiction')
            db.append(goal)
    assert db[-1] == frozenset()
    print('6x6x4 OK:',len(walks),'learned supports,',len(clauses),'initial,',
          len(db)-1-len(clauses),'derived, final empty clause')


if __name__ == '__main__':
    check()
