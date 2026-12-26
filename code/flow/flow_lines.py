"""Every line of random slabs that starts at a black vertical or a white box corner and ends at a white vertical or a black box corner:
cut its loops (Lemma 3 (a)), test (b) and (c), carry it out, compare the verticals with Lemma 4, restore.  Standard library only.
usage: flow_lines.py a b seconds seed"""
import sys,time,random
from flow import Slab,random_box
a,b,T,seed=map(int,sys.argv[1:5]); rnd=random.Random(seed); t0=time.time(); n=[0]*5; mx=0
while time.time()-t0<T:
    B=random_box(a,b,rnd.choice((2,3,4,5)),rnd,rnd.choice((.3,1,2,5,10)))
    for z in range(B.n-1):
        S=Slab(B,z); S.look(); S.conserve(); p0=dict(B.p); M={t for t,k in S.k.items() if k=='v'}; n[0]+=1
        for rep in range(2):
            S.pairing(rnd); st=[(t,(t[0]+i,t[1]+j)) for t in sorted(M) if sum(t)%2==0 for i in(0,1) for j in(0,1)]
            st+=[(None,(x and a,y and b)) for x in(0,a-1) for y in(0,b-1) if (x+y)%2]
            for t,v in st:
                L=S.line(t,v); e=L[-1][1]
                if e is not None and e not in M: continue
                if t is None and (e is None): c=(v[0] and a-1,v[1] and b-1)
                l,cut=S.do(t,L); n[1]+=1; n[2]+=cut; mx=max(mx,l)
                c=None if t is not None else (v[0] and a-1,v[1] and b-1); d=None if e is not None else (L[-1][0][0] and a-1,L[-1][0][1] and b-1)
                want=set(M); want.discard(t); want.discard(e)
                if c: want.add(c)
                if d: want.add(d)
                now={(x,y) for x in range(a) for y in range(b) if B.p[x,y,z]==(x,y,z+1)}
                assert now==want,(t,e,c,d); n[3]+=(c is not None)+(d is not None)
                assert all(B.p[q]==p0[q] for q in p0 if q[2] not in(z,z+1)); B.p=dict(p0)
print(f'{a}x{b}: {n[0]} slabs, {n[1]} lines carried out ({n[3]} corner ends), {n[2]} loops cut, longest {mx} sites; no failure',flush=True)
