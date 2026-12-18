"""Independent finite checks. No project imports. Run with python audit_layers.py."""
from collections import defaultdict, Counter
from itertools import product, combinations
counts = Counter()


def up(x):
    return {x[:i] + (a-1,) + x[i+1:] for i,a in enumerate(x) if a}


def layers(far):
    L = [set() for _ in range(sum(far)+1)]
    for x in product(*(range(a+1) for a in far)):
        L[sum(x)].add(x)
    return L


def connected(graph, vertices):
    pending = [next(iter(vertices))]
    seen = set(pending)
    while pending:
        for y in graph[pending.pop()] & vertices - seen:
            seen.add(y)
            pending.append(y)
    return seen == vertices


def parts(m, n):
    # Components of the symmetric difference, ordered by directed edges m -> n.
    left = {x: i for i,x in enumerate(m) if n[i] != x}
    for start in list(left.keys()-set(n)) + list(left):
        if start in left:
            v, ids, path = start, [], [start]
            while v in left:
                ids.append(left.pop(v))
                v = n[ids[-1]]
                path.append(v)
            yield ids, path


def check_pair(C, states, m, n, bases, L):
    p = list(parts(m,n))
    diff = sum(a!=b for a,b in zip(m,n))
    def middle(s, bridge=False):
        s = tuple(s)
        assert s in states
        a,b = [sum(x!=y for x,y in zip(s,k)) for k in (m,n)]
        assert max(a,b)<diff or (bridge and min(a,b)==1 and max(a,b)==diff)
    if len(p)>1:
        for r in range(1,len(p)):
            for group in combinations(p,r):
                s = list(m)
                for ids,_ in group:
                    for i in ids:
                        s[i] = n[i]
                if L-set(s) in bases:
                    middle(s)
                    counts['split components'] += 1
                    return
        assert all(v[0]!=v[-1] for _,v in p)
        counts['joint paths'] += 1
        return
    ids,v = p[0]
    if v[0]==v[-1]:
        assert diff>=3
        counts['cycle'] += 1
        return
    H0 = L-set(m)-{v[-1]}
    hard = True
    for i in range(1,diff):
        s = list(m)
        for j in ids[i:]:
            s[j] = n[j]
        assert L-set(s)==H0|{v[i]}
        if tuple(s) in states:
            middle(s)
            hard = False
    if hard and diff>=2:
        counts['hard paths'] += 1
    for i,k in enumerate(ids,1):
        for x in up(C[k])-{m[k],n[k]}:
            if 1<i<diff and x in H0 and (H0-{x})|{v[0],v[-1]} in bases:
                s = list(m)
                for j in ids[:i-1]:
                    s[j] = n[j]
                s[k] = x
                middle(s)
                counts['P1'] += 1
            if x in v:
                j = v.index(x)
                s = list(m)
                for a in (ids[:i-1]+ids[j:] if j>i else ids[j:i-1]):
                    s[a] = n[a]
                s[k] = x
                bridge = (i,j) in ((1,diff),(diff,0))
                middle(s,bridge)
                cycle = list(parts(s,n if j>i else m))
                assert len(cycle)==1 and cycle[0][1][0]==cycle[0][1][-1]
                counts['P2'] += 1


def graph_check(L, t, B):
    # Every tiling has one edge per vertex of the parity opposite to C.
    W = sorted(set().union(*L[t-1::-2]))
    A = set().union(*L[t-2::-2]) if t>=2 else set()
    choices = [sorted(a for a in A|L[t] if a in up(w) or w in up(a)) for w in W]
    tilings = defaultdict(set)
    def visit(row, used):
        if len(row)==len(W):
            if used>=A:
                tilings[tuple(sorted(used-A))].add(row)
            return
        for a in choices[len(row)]:
            if a not in used:
                visit(row+(a,),used|{a})
    visit((), set())
    assert set(map(frozenset,tilings))==B[t]
    rot = []
    for size in (2,3):
        for I in combinations(range(len(W)),size):
            if all(max(u)-min(u)<=1 for u in zip(*(W[i] for i in I))):
                rot.append(I)
    for C,T in tilings.items():
        counts['regions'] += 1
        counts['tilings'] += len(T)
        state = {z:tuple(W[z.index(x)] for x in C) for z in T}
        S = set(state.values())
        assert S=={m for m in product(*(up(c) for c in C))
                   if len(set(m))==len(C) and L[t-1]-set(m) in B[t-1]}
        moves,links,X = (defaultdict(set) for _ in range(3))
        for z in T:
            for I in rot:
                cells = [W[i] for i in I]+[z[i] for i in I]
                if not all(max(u)-min(u)<=1 for u in zip(*cells)):
                    continue
                if len(I)==3:
                    # Opposite missing corners iff each coordinate is balanced.
                    if not all(sum(u)-6*min(u)==3 for u in zip(*cells)):
                        continue
                for shift in range(1,len(I)):
                    y = list(z)
                    for a,b in zip(I,I[shift:]+I[:shift]):
                        y[a] = z[b]
                    y = tuple(y)
                    if y in T:
                        moves[z].add(y)
                        if state[z]!=state[y]:
                            links[state[z]].add(state[y])
                            counts['link '+str(len(I))] += 1
        for m,n in combinations(S,2):
            check_pair(C,S,m,n,B[t-1],L[t-1])
            d = sum(a!=b for a,b in zip(m,n))
            if d==1 or d==3 and set(m)==set(n):
                X[m].add(n)
                X[n].add(m)
                if d==3:
                    assert n in links[m]
            else:
                assert n not in links[m]
        for m in S:
            assert connected(moves,{z for z in T if state[z]==m})
        assert connected(moves,T)==connected(links,S)==connected(X,S)
        assert connected(links,S)


def bases(L):
    B = [{frozenset()}]
    for a,b in zip(L,L[1:]):
        found = set()
        for h in B[-1]:
            todo = a-h
            for p in product(*([x for x in b if y in up(x)] for y in todo)):
                if len(set(p))==len(p):
                    found.add(frozenset(p))
        assert found
        B.append(found)
        # For each deletion check its possible replacements meet EVERY basis.
        masks = {x:1<<i for i,x in enumerate(b)}
        bm = [sum(masks[x] for x in h) for h in found]
        for d in {s-{x} for s in found for x in s}:
            ext = sum(masks[x] for x in b-d if d|{x} in found)
            assert all(ext & mask for mask in bm)
            counts['basis deletions'] += 1
    return B


def counting(L,B):
    def U(S):
        return frozenset().union(*(up(x) for x in S))
    null = []
    for j,E in enumerate(L):
        sets = [frozenset(s) for n in range(len(E)+1) for s in combinations(E,n)]
        independent = {frozenset(s) for b in B[j] for n in range(len(b)+1) for s in combinations(b,n)}
        R = {}
        for k in sets:
            R[k] = len(k) if k in independent else max(R[k-{x}] for x in k)
        D = {k:len(k)-R[k] for k in sets}
        null.append(D)
        assert R[frozenset(E)]==(j+1)**2//4
        if not j:
            continue
        # r*(S) = null(E) - null(E-S)
        T = {k:null[j-1][frozenset(L[j-1])]-null[j-1][frozenset(L[j-1])-U(k)] for k in sets}
        for k in sets:
            counts['Fact 1'] += 1
            val = min([T[k]]+[1+R[k-{x}] for x in k])
            assert R[k]==val
            cl = k|{x for x in E-k if R[k|{x}]==R[k]}
            if T[k]==R[k]:
                for x in cl-k:
                    assert T[k|{x}]==R[k]
                    counts['Lemma 1'] += 1
            if all(R[k-{x}]==R[k] for x in k):
                assert T[k]==R[k]
                if j>=2 and cl==k:
                    K = frozenset(L[j-1])-U(k)
                    F1 = K|{x for x in L[j-1]-K if null[j-1][K|{x}]>null[j-1][K]}
                    for a in (K,F1):
                        assert len(a)-null[j-1][a]==prev[a]
                    A = frozenset(L[j-2])-U(F1)
                    core = {x for x in A if null[j-2][A-{x}]<null[j-2][A]}
                    assert D[k]==len(k)-len(U(k))+null[j-2][frozenset(core)]
                    assert all(up(x).isdisjoint(core) for x in K)
                    counts['Lemma 2 and Theorem 2'] += 1
        prev = T


if __name__=='__main__':
    free = layers((4,4,4))[:5]
    for L in (free,layers((1,2,2)),layers((2,2,2)),layers((1,1,3))):
        B = bases(L)
        if L==free:
            counting(L,B)
        for t in range(1,len(L)):
            graph_check(L,t,B)
        print(max(L[-1]),len(L)-1,counts,flush=True)
    states = [(a,b) for a,b in product('01h','12') if a!=b and len(set('02')-{a,b})==1]
    assert set(states)=={('0','1'),('1','2'),('h','2')}
    assert all(a!='0' and b!='1' for a,b in states if (a,b)!=('0','1'))
    print('abstract OK',states)
