"""Find mutually blocked changes by choosing the basis before the cells of C."""
from shape_checks import Box, solve, up
import random, time
from collections import Counter


def attack(t,tries):
    X = Box(t,(t,)*3)
    rng = random.Random(4168)
    stats = Counter()
    end = time.monotonic()+100
    for i in range(tries):
        if time.monotonic()>end or stats['joined']>=10:
            break
        weights = [rng.randrange(-2,3) for _ in range(3)]
        bias = rng.choice([1,3,6])
        sides = rng.sample(range(3),2)
        cut = rng.choices([0,1,2,3,t-3,t-4],k=2)
        order = sorted(X.E)
        order.sort(key=lambda x: rng.random()*bias + sum(a*b for a,b in zip(x,weights)) +
                   20*sum(x[a]<=b for a,b in zip(sides,cut)))
        mate = X.base.copy()
        H = frozenset(x for x in order if X.aug(x,mate,set()))
        ci = X.circ(H)
        stats['bases']+=1
        partial = [x for x in ci if len(ci[x])<len(H)]
        # Look for short blocked paths. Their interiors are covered.
        def ways(x,exits):
            queue = [(x,[])]
            seen = {x}
            for y,p in queue:
                for c in X.down[y]:
                    if any(c==u for u,v,w in p):
                        continue
                    for z in up(c)-seen:
                        if z in exits:
                            yield p+[(c,y,z)]
                        elif z not in H and len(p)<5:
                            seen.add(z)
                            queue.append((z,p+[(c,y,z)]))
        for x in partial:
            for y in partial:
                if x>=y or not ci[x]-ci[y] or not ci[y]-ci[x]:
                    continue
                stats['incomparable']+=1
                for p in ways(x,ci[y]-ci[x]):
                    for q in ways(y,ci[x]-ci[y]):
                        fixed = {c:v for c,v,w in p+q}
                        if len(fixed)!=len(p+q) or len(set(fixed.values()))!=len(fixed):
                            continue
                        D = dict(fixed)
                        for v in ci:
                            if v in fixed.values():
                                continue
                            c = rng.choice([c for c in X.down[v] if c not in D] or [None])
                            if c is None:
                                break
                            D[c] = v
                        else:
                            B = D|{c:w for c,v,w in p+q}
                            assert X.match(X.E-set(B.values()))
                            result = solve(X,frozenset(D.items()),frozenset(B.items()),'joint',
                                           f'logs/joint_{t}.jsonl',5000)
                            stats[result.get('status','joined')]+=1
                            break
                    else:
                        continue
                    break
                else:
                    continue
                break
            else:
                continue
            break
    print(t, dict(stats),flush=True)


if __name__=='__main__':
    for t in range(8,13):
        attack(t,3000)
