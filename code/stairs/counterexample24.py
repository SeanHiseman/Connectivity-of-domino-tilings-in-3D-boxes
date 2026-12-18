"""Generate two complete tilings of one R(24,C). Python standard library."""
import json
from pathlib import Path
from octant import layer, up
from recursion import Mat


def build():
    L = set(layer(23))
    F = {v for v in L if v[2]>=2}
    S = {v for v in F if min(v[:2])>=3 or v[2]>=20}
    Y = F-S
    X = {c for c in layer(24) if c[2]>=2 and not set(up(c)) & S}
    c1,c2 = (2,20,2),(1,21,2)
    a,d,b = (2,20,1),(1,20,2),(1,21,1)
    print('L F S Y X',*[len(s) for s in (L,F,S,Y,X)])
    assert {c1,c2}<=X and len(X)==len(Y)+1
    owner = {}
    def extend(c,seen):
        for v in up(c):
            if v in Y and v!=d and v not in seen:
                seen.add(v)
                if v not in owner or extend(owner[v],seen):
                    owner[v] = c
                    return True
        return False
    for c in sorted(X-{c1,c2}):
        assert extend(c,set())
    assert set(owner)==Y-{d}
    m = Mat(23)
    m.reset()
    H = {x for x in sorted(S) if m.add(x) is True}
    print('H',len(H),'S-H',sorted(S-H))
    common = {c:v for v,c in owner.items()}
    for i,j,k in S-H:
        common[i,j,k+1] = (i,j,k)
    for i,j,k in L-F-{a,b}:
        common[i,j+1,k] = (i,j,k)
    C = set(common)|{c1,c2}
    outside = {c for c in C if c[2]<2}
    assert len(outside)==len(L-F)-2
    print('C outside',len(C),len(outside),'X with exit',sorted(c for c in X if c[2]==2))
    # Any state has a hole at k<=1 to serve the 23 cells (i,22-i,0)
    # with only 22 neighbors above. Thus exactly one X uses k<=1.
    # A turn changing c2's exit status would need one of these two cells.
    assert not C & {(1,22,1),(2,21,1)}
    result = []
    for P,h in (({c1:a,c2:d},b),({c1:d,c2:b},a)):
        M = common|P
        assert len(set(M.values()))==len(M)==len(C) and L-set(M.values())==H|{h}
        m.reset()
        for v in sorted(H|{h}):
            assert m.add(v) is True
        tiling = sorted(M.items())+sorted(m.mate.items())
        region = C.union(*(layer(t) for t in range(24)))
        assert all(y in up(x) or x in up(y) for x,y in tiling)
        assert {v for e in tiling for v in e}==region and len(region)==2*len(tiling)
        result.append(tiling)
        print('outside hole',h,'c2',M[c2],'region',len(region),'dominoes',len(tiling))
    return result


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O so that all checks are enabled.')
    Path('logs/pair24.json').write_text(json.dumps(build(),separators=(',',':')),encoding='ascii')
