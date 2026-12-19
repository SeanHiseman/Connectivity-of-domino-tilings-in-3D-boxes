"""Regression checks. SAT counts are uncertified evidence only."""
from collections import Counter
from pathlib import Path

import landscape as ls
import sat_local
import verify_duplex as cert
from count import count
from socks import check, enumerate_socks


def compare_moves():
    cells,t = cert.decode(Path('duplex.txt').read_text().splitlines())
    _,box,_,squares,hexes = ls.setup(15,17,2)
    pos = [p for p in box if p in cells]
    index = {p:i for i,p in enumerate(pos)}

    def pack(u):
        return tuple(index[u[p]] for p in pos)

    def restrict(cycles):
        return [[index[box[j]] for j in c] for c in cycles if all(box[j] in cells for j in c)]

    assert ls.twist4(pack(t),pos) == 4
    found = set(ls.moves(pack(t),restrict(squares),restrict(hexes)))
    assert found == {('f' if k==2 else 't',pack(u)) for k,u in cert.moves(cells,t)}
    assert Counter((kind,ls.twist4(u,pos)) for kind,u in found) == {('t',8):28}
    print('landscape agrees on all 28 neighbours')


def cross_example():
    fields,faces,_ = enumerate_socks({(x,y) for x in range(5) for y in range(5)})
    key = (0,)+tuple(-int(x in (1,2) or y in (1,2)) for x,y in faces)
    local = Counter((sum(map(abs,h)),w) for h,_,w in fields
                    if sum(map(abs,h)) <= 12 and sum(abs(u-v) for u,v in zip(h,key)) <= 1)
    assert local == {(12,-3):1, (11,-2):8}
    print('5x5 cross and its eight shrinking trits',local)


def height_example():
    # 4 by 4 by 3. Integrate (H-H0)/4 along each row of corners.
    # The straight target has no north-south edges, and the overall sign
    # on each row is immaterial for |psi|.
    _, pos, idx, _, hexes = ls.setup(4,4,3)

    def phi(t):
        total = 0
        for y in range(1,4):
            psi = 0
            for x in range(4):
                for z in range(3):
                    if t[idx(x,y-1,z)] == idx(x,y,z):
                        psi += (-1)**(x+z)
                total += abs(psi)
            assert psi == 0
        return total

    t = bytes([16,5,3,2,8,1,10,23,4,13,6,15,28,9,30,11,
               0,33,22,35,21,20,18,7,25,24,27,26,12,45,14,47,
               36,17,38,19,32,41,34,43,44,37,46,39,40,29,42,31])
    assert all(t[q]==p and sum(abs(a-b) for a,b in zip(pos[p],pos[q]))==1
               for p,q in enumerate(t))
    assert (ls.twist4(t,pos),phi(t)) == (4,5)
    assert any((ls.twist4(u,pos),phi(u)) == (8,4) for _,u in ls.moves(t,[],hexes))
    print('4x4x3 trit: Phi 5 -> 4, Tw 1 -> 2')


def validate():
    assert count(4,4,4) == 5051532105
    assert len(sat_local.sign_table()) == 8
    print('4x4x4 total 5051532105, 8 signed trit configurations')
    print('SAT evidence only. Expect {-4: 6, 0: 12, 4: 6}')
    sat_local.main(4,4,4,0,100)
    _, pos, _, squares, hexes = ls.setup(2,4,4)
    counts = Counter()
    for t in ls.tilings(2,4,4):
        w = ls.twist4(t,pos)
        assert w%4 == 0
        flips = 0
        for kind,u in ls.moves(t,squares,hexes):
            assert abs(ls.twist4(u,pos)-w) == (0 if kind=='f' else 4)
            flips += kind == 'f'
        if w>0 and flips<=2:
            counts[w//4,flips] += 1
    assert counts[2,0] == 2
    assert check(set((x,y) for x in range(4) for y in range(4)))['isolated 2'] == 2
    print('2x4x4 brute force by (twist, flips)',counts)
    print('SAT evidence only. With both bounds expect 24 at +1, 2 at +2')
    sat_local.main(2,4,4,0,100,1,2)


if __name__ == '__main__':
    compare_moves()
    cross_example()
    height_example()
    validate()
