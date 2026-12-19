"""Test the cases of notes/FUNNEL.md on every sock. Run python socks.py rect 4 5 --bends."""
from collections import Counter


def tester(faces, cells):
    a, b = cells[-1][0]+1, cells[-1][1]+1
    n = a*b
    assert b >= 2 and n == len(cells)
    index = {p:i+1 for i,p in enumerate(faces)}
    edges = []
    for i,(x,y) in enumerate(cells):
        # For a positive-axis edge, store the face on the left and the one on the right.
        if x+1 < a:
            edges.append((i,b,index.get((x,y),0),index.get((x,y-1),0),(x+y)%2))
        if y+1 < b:
            edges.append((i,1,index.get((x-1,y),0),index.get((x,y),0),(x+y)%2))
    det = {(b,1):1, (1,-b):1, (-b,-1):1, (-1,b):1}
    det.update({(v,u):-1 for u,v in list(det)})
    counts = Counter()

    def turn(f,i,j):
        # Flip parallel edges starting at i and j on one floor.
        d = f[i]
        assert d and f[j] == d and (d,j-i) in det
        f[i] = f[i+d] = j-i
        f[j] = f[j+d] = i-j

    def test(h,J,w):
        B,T = [0]*n, [0]*n
        for i,d,l,r,z in edges:
            if h[l] != h[r]:
                # socks.py gives odd jewels positive colour. Reverse h for the
                # even-to-odd arrows and even-positive convention in the proof.
                f = (B,T)[z ^ (h[l] > h[r])]
                assert f[i] == f[i+d] == 0
                f[i],f[i+d] = d,-d
        assert all((u == v == 0) if J>>i&1 else (u and v and u != v)
                   for i,(u,v) in enumerate(zip(B,T)))
        signed = 0
        ends = set()
        bends = set()
        for p,(u,v) in enumerate(zip(B,T)):
            if not (sign := det.get((u,v))):
                continue
            bends.add(sign)
            signed += sign
            r,s,q = p+u,p+v,p+u+v
            assert 0 <= q < n and all(abs(cells[q][k]-cells[p][k]) == 1 for k in (0,1))
            if not B[q]:
                # Move the jewel q -> p and recompute the four changed determinants.
                old = sign + det.get((-u,T[r]),0) + det.get((B[s],-v),0)
                new = -sign + det.get((B[s],u),0) + det.get((v,T[r]),0)
                assert new-old == -4*sign
                counts['trit'] += 1
            elif B[q] == -u or T[q] == -v:
                f = B.copy() if B[q] == -u else T.copy()
                turn(f,p,s if B[q] == -u else r)
                assert f[p] == (v if B[q] == -u else u)
                counts['one floor flip'] += 1
            elif (B[q],T[q]) == (u,v):
                counts['same bend'] += 1
                continue
            else:
                assert (B[q],T[q]) == (v,u)
                if T[r] == u or B[s] == v:
                    f,j = (T.copy(),r) if T[r] == u else (B.copy(),s)
                    turn(f,j,q)
                    turn(f,p,j)
                    assert f[p] == j-p
                    counts['two floor flips'] += 1
                else:
                    assert (B[r],T[r]) == (B[s],T[s]) == (-u,-v)
                    counts['two reverse bends'] += 1
                    continue
            ends.add(sign)
        assert signed == 4*w and ends == bends
        if not bends:
            assert J == (1<<n)-1

    test.counts = counts
    return test


def seam():
    from pathlib import Path
    import verify_duplex as cert

    rows = Path('duplex.txt').read_text().splitlines()
    cells,t = cert.decode(rows)
    box,extended = cert.decode([row.replace('.','*') for row in rows])

    def directions(x,y):
        return tuple((t[x,y,z][0]-x,t[x,y,z][1]-y) for z in (0,1))

    same = split = 0
    missing = set()
    for x,y,z in cells:
        if z:
            continue
        (a,b),(c,d) = directions(x,y)
        if a*d-b*c != 1:
            continue
        i,j = x+a+c,y+b+d
        if (i,j,0) not in cells:
            missing.add(((i,j),(x,y)))
        elif directions(i,j) == ((a,b),(c,d)):
            same += 1
        else:
            assert directions(i,j) == ((c,d),(a,b))
            assert directions(x+a,y+b) == directions(x+c,y+d) == ((-a,-b),(-c,-d))
            split += 1
    expected = {((i,8-i),(i+1,9-i)) for i in range(1,8)}
    expected.update(((i,22-i),(i-1,21-i)) for i in range(7,14))
    expected.update([((1,13),(2,12)),((13,3),(12,4))])
    assert missing == expected and (same,split) == (26,12)
    down = []
    for k,t2 in cert.moves(box,extended):
        if k==3 and cert.twist(box,t2)==0:
            q, = [(x,y) for x,y,z in box if not z and extended[x,y,z][2] and not t2[x,y,z][2]]
            p, = [(x,y) for x,y,z in box if not z and t2[x,y,z][2] and not extended[x,y,z][2]]
            arrows = [(r,s) for r,s in t2.items() if sum(r)%2 == 0 and r[2]==s[2]]
            assert cert.winding(arrows,*p) == -1
            down.append((q,p))
    assert len(down)==16 and set(down)==missing
    print('54 positive bends, 26 same, 12 split, 16 missing. All 16 down-trits matched.')


if __name__ == '__main__':
    seam()
