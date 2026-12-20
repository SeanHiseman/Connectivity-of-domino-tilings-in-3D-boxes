"""6x6x4, uncertified SAT sample. Check complete small components and replay exits."""
from collections import Counter
from itertools import islice

import landscape as ls
from paths4 import category, projections, score
from sat_cut4 import seeds
from stress_cut4 import Box


def component(box,x):
    seen = {x}
    todo = [x]
    for v in todo:
        for w in box.moves(v,box.flips):
            if w not in seen:
                seen.add(w)
                if len(seen)>10000:
                    return None
                todo.append(w)
    # Check closure with the coordinate generator too.
    for v in seen:
        assert {box.encode(t) for _,t in ls.moves(box.decode(v),box.squares,[])} == set(box.moves(v,box.flips))
    return seen


def exit_path(box,t):
    start = score(t,6)[:2]
    todo = [u for _,u in ls.moves(t,[],box.hexes)]
    prev = dict.fromkeys(todo,t)
    for i,v in enumerate(todo):
        if score(v,6)[:2]<start:
            path = [v]
            while path[-1]!=t:
                path.append(prev[path[-1]])
            path.reverse()
            for j,(p,q) in enumerate(zip(path,path[1:])):
                assert any(w==q for _,w in ls.moves(p,box.squares if j else [],[] if j else box.hexes))
            return len(path)-2
        if i>=10000:
            break
        for _,w in ls.moves(v,box.squares,[]):
            if w not in prev:
                todo.append(w)
                prev[w] = v


if __name__ == '__main__':
    box = Box(6,6)
    done = set()
    for f in (1,2):
        hist,classes,lengths = Counter(),Counter(),Counter()
        for t in islice(seeds(6,6,f),300):
            x = box.encode(t)
            if len(list(box.moves(x,box.flips)))!=f:
                hist['lower degree'] += 1
                continue
            if x in done:
                hist['duplicate'] += 1
                continue
            group = component(box,x)
            if group is None:
                hist['cap'] += 1
                continue
            done.update(group)
            best,v = min((score(box.decode(u),6),u) for u in group)
            if best[0]==0:
                hist['split'] += 1
                continue
            seed = box.decode(v)
            hist['positive'] += 1
            classes[best[0],category(list(projections(seed,6)),6)] += 1
            lengths[exit_path(box,seed)] += 1
        print('uncertified SAT',f,hist,classes,'flips after trit',lengths,flush=True)
