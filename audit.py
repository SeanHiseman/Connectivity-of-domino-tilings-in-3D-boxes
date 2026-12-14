"""Check the classification and compare independent window calculations.

Run from this directory after compiling layers.rs and checker.rs in engine/target.
"""
from ast import literal_eval
from collections import Counter
from pathlib import Path
from subprocess import check_output
import os

from boundaries import orbit, representatives
from verify_lemma import adjacent, neighbours, tilings
from witnesses import CASES, interface, window, escape


def binary(name, w, l, h, mode, masks=()):
    program = Path('engine/target') / (name + ('.exe' if os.name == 'nt' else ''))
    return check_output([program, str(w), str(l), str(h), mode], text=True,
                        input=''.join(f'{m}\n' for m in masks)).splitlines()


def maximal_matchings(w,l):
    # Independently enumerate matchings leaving no adjacent uncovered pair.
    cells = {(x,y) for x in range(w) for y in range(l)}
    adj = {v: {(v[0]+dx,v[1]+dy) for dx,dy in ((1,0),(-1,0),(0,1),(0,-1))} & cells
           for v in cells}

    def visit(todo,unused):
        if not todo:
            yield sum(1 << (x+w*y) for x,y in unused)
            return
        a = min(todo)
        for b in adj[a] & todo:
            yield from visit(todo-{a,b}, unused)
        if not adj[a] & unused:
            yield from visit(todo-{a},unused|{a})

    return set(visit(cells,set()))


def compare(w,l,h,masks):
    results=[]
    for method in ('layers','checker'):
        lines = binary(method,w,l,h,'--fixed',masks)
        d = {int(m):literal_eval(values) for m,values in
             (line.split(' ',1) for line in lines)}
        assert set(d)==set(masks) and len(d)==len(lines)
        results.append(d)
    sizes,flags = results
    assert sizes=={m:[v for v,_ in values] for m,values in flags.items()}
    return flags


def exceptions():
    lines=Path('exceptions45.tsv').read_text().splitlines()
    recorded={}
    for line in lines[1:]:
        m,size,vertical,low,high,pairs=map(literal_eval,line.split('\t'))
        group=orbit(m,4,5)
        assert len(group)==4 and not group.intersection(recorded)
        recorded.update({s:size for s in group})
        def cell(i,z):
            return (i%4,i//4,z)
        absent={i for i in range(20) if m>>i&1}
        assert sorted(i for e in pairs for i in e)==sorted(absent)
        assert all(adjacent(cell(i,0),cell(j,0)) for i,j in pairs)
        assert len(tilings([cell(i,0) for i in range(20) if i not in absent]))==1
        t=frozenset([frozenset((cell(i,z),cell(j,z))) for z,edges in
                     enumerate((low,high)) for i,j in edges] +
                    [frozenset((cell(i,0),cell(i,1))) for i in vertical])
        cells={cell(i,z) for i in range(20) for z in (0,1) if not z or i not in absent}
        assert all(adjacent(*e) for e in t)
        assert len(t)*2==len(cells) and frozenset.union(*t)==cells
        comp=[t]
        for u in comp:
            assert {1,13}<=set(interface(u,4,0))
            assert frozenset((cell(5,1),cell(9,1))) in u
            for v in neighbours(u):
                if v not in comp:
                    comp.append(v)
        assert len(comp)==size and len(vertical)==2
    assert Counter(recorded.values())=={1:76,2:20,6:4}
    return sorted(f'repeat 2 {m} {s}' for m,s in recorded.items())


def main():
    expected=exceptions()
    print('4x5 representative components and escape matchings checked',flush=True)
    for w in CASES:
        t,extra=window(w)
        before=sum(1<<i for i in CASES[w][-1])
        shifted=escape(t|extra,w)
        counts=compare(w,w+1,2,[before,shifted])
        assert [c for c,f in counts[before] if not f]==[{6:6,7:1}[w]]
        assert len(counts[shifted])==1 and counts[shifted][0][1]==1
        print(w, counts,flush=True)
    for w,l in [(3,8),(4,6),(5,5)]:
        masks=list(representatives(w,l))
        coverage=[s for m in masks for s in orbit(m,w,l)]
        assert len(coverage)==len(set(coverage)) and set(coverage)==maximal_matchings(w,l)
        for h in ([3] if w*l%2 else [2,3]):
            flags=compare(w,l,h,masks)
            assert all(len(v)==1 and v[0][1] for v in flags.values())
            print(w,l,h,len(masks),'orbits',len(coverage),'sets, all connected',flush=True)
    for method in ('checker','layers'):
        result=binary(method,4,5,5,'--repeats')
        assert sorted(row for row in result if row.startswith('repeat'))==expected
        assert result[-1]=='h=5 classes=0 sets=0 tilings=0 full=0'
        print(method,'4x5 exhaustive classification verified',flush=True)


if __name__=='__main__':
    main()
