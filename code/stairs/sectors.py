from forks import *


def test(l,n):
    rng = random.Random(4168+l)
    st = Counter()
    m = M(l)
    end = time.monotonic()+80
    coords = {0,1,2}
    ray = {(x,i):frozenset(y for y in m.L if all(y[j]<=x[j] for j in coords-{i})) for x in m.L for i in coords}
    for _ in range(n):
        if time.monotonic()>end:
            break
        w = rng.choices(range(-2,3),k=3)
        cut = rng.choices([0,1,2,3,l-3,l-4],k=3)
        sign = rng.choices([-1,1],k=3)
        def score(x):
            return (sum(a*b for a,b in zip(w,x)) + rng.random()*rng.choice([1,3,6]) +
                    30*sum(s*(a<=b) for a,b,s in zip(x,cut,sign)))
        m.reset()
        H = {x for x in sorted(m.L,key=score) if m.add(x) is True}
        ci = {x:m.add(x,False)&H for x in set(m.L)-H}
        fs = {x:frozenset(r|{y for y,s in ci.items() if s<=r}) for x,r in ci.items()}
        good = {x:{i for i in coords if ray[x,i]&r} for x,r in ci.items()}
        st['bases']+=1
        def fail(name):
            if not st[name]:
                print(name,l,'d',d,'R',sorted(ci[d]),'H',sorted(H),flush=True)
            st[name]+=1
        for d,F in fs.items():
            if len(F)==len(m.L):
                continue
            exits = {i for i,c in enumerate(down(d)) if set(up(c))-F}
            st['covered']+=1
            if len(exits-good[d])>1:
                fail('fork')
            if len(exits)>=2:
                st['forks']+=1
            for i in good[d]:
                c = down(d)[i]
                st['good']+=1
                success = False
                for z in set(up(c)) & F - {d}:
                    j = next(k for k in coords if z[k]<d[k])
                    if z in H or coords-{j}<=good[z]:
                        success = True
                if not success:
                    fail('step')
                for j in coords-{i}:
                    if not coords-{j}<=good[d]:
                        continue
                    if not d[j]:
                        fail('zero')
                        continue
                    z = tuple(a-(b==j) for b,a in enumerate(c))
                    if z not in F or z not in H and not coords-{j}<=good[z]:
                        fail('straight')
    print(l,dict(st),flush=True)


if __name__=='__main__':
    for l in range(4,13):
        test(l,int(sys.argv[1]))
