"""Proofs for one base.  usage: prove.py a b n patterns/AxBxN.txt workdir [part/parts]
Build the proof checker first: cargo build, in rup/.  Needs python-sat.
For every top edge up to symmetry: write the CNF (encode.py), let Glucose refute it with a proof, check the proof with rup."""
import sys,os,subprocess,time
from encode import *
from pysat.solvers import Glucose4
a,b,n=map(int,sys.argv[1:4]); L=lines(sys.argv[4]); W=sys.argv[5]; os.makedirs(W,exist_ok=True)
i,k=map(int,sys.argv[6].split('/')) if len(sys.argv)>6 else (0,1)
E=Enc(a,b,n); cl=list(E.cl); seen=set()
for dp,dn,p in L:
    if max(h[3] for h in p)-min(h[2] for h in p)<n:
        for c in E.place(dp,dn,p):
            if c not in seen: seen.add(c); cl.append(sorted(c))
R=reps(a,b); rup=os.path.join(os.path.dirname(os.path.abspath(__file__)),'rup/target/debug/rup'+('.exe' if os.name=='nt' else ''))
for j,e in list(enumerate(R))[i::k]:
    t0=time.time(); F=cl+E.topclauses(e); f=f'{W}/{a}x{b}x{n}_{j}'
    with open(f+'.cnf','w') as o: o.write(f'p cnf {len(E.v)} {len(F)}\n'); o.writelines(' '.join(map(str,c))+' 0\n' for c in F)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        r=s.solve(); 
        if r: print(f'{a}x{b} n={n} top edge {e}: SATISFIABLE'); continue
        P=s.get_proof()
    open(f+'.drup','w').write('\n'.join(P)+'\n0\n')
    q=subprocess.run([rup,f+'.cnf',f+'.drup'],capture_output=True,text=True)
    print(f'{a}x{b} n={n} top edge {j+1}/{len(R)} {e}:',q.stdout.strip() or f'NO VERDICT, exit {q.returncode} {q.stderr[-200:]}',f'({time.time()-t0:.0f}s)',flush=True)
    os.remove(f+'.cnf'); os.remove(f+'.drup')
