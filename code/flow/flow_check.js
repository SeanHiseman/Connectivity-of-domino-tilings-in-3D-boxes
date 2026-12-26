// Exhaustive check of the lemmas of notes/EVERYBOX.md (no code shared with flow.py).
// All two-floor slabs on a x b with any holes; true flip/trit classes by union-find; EVERY non-crossing pairing of the flow at the vertices.
//  (C) Lemma 1: flow conserved at each vertex but the box corners   (R) Lemma 4 (1): line black vertical x -> white vertical y  =>  the class has a member with verticals M-{x,y}
//  (Rc) Lemma 4 (2), (3): line from x to a black box corner c  =>  the class has a member with verticals M-x+c ; same for white corners
//  (E) Lemma 5: no line x->y in a pairing  =>  e <= min(kw-hb, kb-hw)      (F1,F2,F3) Proposition 6 for the least members of every class
// usage: node flow_check.js a b [notrits|trits] [part/parts]
const a=+process.argv[2], b=+process.argv[3], TR=process.argv[4]!=='notrits', N=a*b, [PR,PT]=(process.argv[5]||'0/1').split('/').map(Number);   // part PR of PT: classes from all slabs, lines only for slabs i = PR mod PT
const X=i=>i%a, Y=i=>(i/a)|0, col=i=>(X(i)+Y(i))&1;
const DX=[1,0,-1,0], DY=[0,1,0,-1];
const nbr=(i,d)=>{const x=X(i)+DX[d],y=Y(i)+DY[d];return x<0||x>=a||y<0||y>=b?-1:y*a+x;};
// all matchings (monomer-dimer) of the rectangle; d[i] = direction of the partner, -1 = uncovered
const mat=[], id=new Map();
(function rec(i,d){ if(i===N){id.set(d.join(),mat.length);mat.push(d.slice());return;}
  if(d[i]!==-2){rec(i+1,d);return;}
  d[i]=-1;rec(i+1,d);
  for(const k of[0,1]){const j=nbr(i,k);if(j>=0&&d[j]===-2){d[i]=k;d[j]=k+2;rec(i+1,d);d[j]=-2;}}
  d[i]=-2;})(0,Array(N).fill(-2));
const K=mat.length, free=mat.map(d=>d.reduce((m,v,i)=>v<0?m|1<<i:m,0));
const sid=d=>id.get(d.join());
const flips=mat.map(d=>{const r=[];for(let i=0;i<N;i++)for(const[p,q]of[[0,1],[1,0]])if(d[i]===p){const j=nbr(i,q);if(j>=0&&d[j]===p){const e=d.slice(),i2=nbr(i,p),j2=nbr(j,p);e[i]=q;e[j]=q+2;e[i2]=q;e[j2]=q+2;r.push(sid(e));}}return r;});
const key=(u,w,m)=>(u*K+w)*(1<<N)+m, ix=new Map(), S=[];
for(let u=0;u<K;u++)for(let w=0;w<K;w++){const c=free[u]&free[w];for(let m=c;;m=(m-1)&c){ix.set(key(u,w,m),S.length);S.push([u,w,m]);if(!m)break;}}
const par=Int32Array.from(S,(_,i)=>i), find=i=>{while(par[i]!==i)i=par[i]=par[par[i]];return i;};
const uni=(i,k)=>{const j=ix.get(k);if(j===undefined)throw 'bad move';const p=find(i),q=find(j);if(p!==q)par[p]=q;};
S.forEach(([u,w,m],i)=>{const U=mat[u],W=mat[w];
  for(const v of flips[u])uni(i,key(v,w,m)); for(const v of flips[w])uni(i,key(u,v,m));
  for(let s=0;s<N;s++)if(m>>s&1){
    for(const k of[0,1]){const t=nbr(s,k);if(t>=0&&m>>t&1){const A=U.slice(),B=W.slice();A[s]=B[s]=k;A[t]=B[t]=k+2;uni(i,key(sid(A),sid(B),m&~(1<<s)&~(1<<t)));}}
    if(TR)for(let k=0;k<4;k++)for(const l of[(k+1)%4,(k+3)%4]){               // t diagonal to s; U: t-w1, W: t-w2 with w1 = s+k, w2 = s+l
      const w1=nbr(s,k),w2=nbr(s,l);if(w1<0||w2<0)continue;const t=nbr(w1,l);
      if(U[t]>=0&&nbr(t,U[t])===w1&&W[t]>=0&&nbr(t,W[t])===w2){const A=U.slice(),B=W.slice();A[t]=-1;B[t]=-1;A[s]=k;A[w1]=(k+2)%4;B[s]=l;B[w2]=(l+2)%4;uni(i,key(sid(A),sid(B),m&~(1<<s)|1<<t));}}}});
const has=new Set(), least=new Map(), pop=m=>{let c=0;while(m){m&=m-1;c++;}return c;};
S.forEach(([u,w,m],i)=>{const c=find(i);has.add(c*(1<<N)+m);const p=pop(m);if(!(least.get(c)<=p))least.set(c,p);});
// flow: one arc end per face and vertex.  Faces round the vertex (i,j): 0:(i,j) 1:(i-1,j) 2:(i-1,j-1) 3:(i,j-1)
const VX=a+1, FO=[[0,0],[-1,0],[-1,-1],[0,-1]];
const bc=[0,a-1,(b-1)*a,N-1], cv=[0,a,b*VX,b*VX+a];                            // corner sites and their box-corner vertices
let ns=0,nl=0,nxy=0,nc=0,np=0,bad={C:0,R:0,Rc:0,E:0,F1:0,F2:0,F3:0},ex={}; const no=(k,i)=>{bad[k]++;ex[k]??=i;};
const cornerSeen=new Map();                                                      // class -> bits: 1 least member with black corner vertical, 2 white
S.forEach(([u,w,m],i)=>{const c=find(i);if(pop(m)===least.get(c)){let f=0;for(const s of bc)if(m>>s&1)f|=1<<col(s);cornerSeen.set(c,(cornerSeen.get(c)||0)|f);}});
S.forEach(([u,w,m],i)=>{if(i%PT!==PR)return;ns++;const U=mat[u],W=mat[w],c=find(i),hu=free[u]&~m,hw=free[w]&~m,H=hu|hw,ch=m|H,e=2*pop(m)-pop(hu)-pop(hw),isL=pop(m)===least.get(c);
  if(isL){const f=cornerSeen.get(c);const hc=[0,0];for(const s of bc)if(H>>s&1)hc[col(s)]++;
    if(e>2)no('F1',i); if(e===2&&(hc[0]+hc[1]||f!==3))no('F2',i); if(e>=0&&(hc[0]&&!(f&2)||hc[1]&&!(f&1)))no('F3',i);}
  // ends: at[v][k] = +1 line enters v out of face k, -1 line leaves v into face k; to[s*? ] arcs
  const at=[],arc=new Map();
  for(let v=0;v<VX*(b+1);v++)at.push([0,0,0,0]);
  const face=(s,v)=>{for(let k=0;k<4;k++)if(X(s)===v%VX+FO[k][0]&&Y(s)===((v/VX)|0)+FO[k][1])return k;};
  const put=(s,p,q)=>{const P=(Y(s)+p[1])*VX+X(s)+p[0],Q=(Y(s)+q[1])*VX+X(s)+q[0];const[f,t]=col(s)?[Q,P]:[P,Q];at[f][face(s,f)]=-1;at[t][face(s,t)]=1;arc.set(f*4+face(s,f),t*4+face(s,t));};
  for(let s=0;s<N;s++){
    if(ch>>s&1){const ds=[];if(U[s]>=0)ds.push(U[s]);if(W[s]>=0)ds.push(W[s]);
      for(const p of[[0,0],[1,0],[0,1],[1,1]]){let h=0;for(const d of ds)if(DX[d]?(DX[d]>0)===(p[0]>0):(DY[d]>0)===(p[1]>0))h=1;if(!h){const v=(Y(s)+p[1])*VX+X(s)+p[0];at[v][face(s,v)]=col(s)?-1:1;}}
      continue;}
    const p=U[s],q=W[s];
    if(p===q){for(const t of[0,1])if(DX[p]){const h=DX[p]>0?1:0;put(s,[h,t],[1-h,t]);}else{const h=DY[p]>0?1:0;put(s,[t,h],[t,1-h]);}}
    else if((p^q)&1){const h=DX[p]+DX[q]>0?1:0,t=DY[p]+DY[q]>0?1:0;put(s,[h,t],[1-h,1-t]);}}
  const alt=[],pr=[];
  for(let v=0;v<at.length;v++){const g=at[v],su=g[0]+g[1]+g[2]+g[3],k=cv.indexOf(v);
    if(k>=0){if(su!==(col(bc[k])?-1:1))no('C',i);pr.push(null);continue;}
    if(su){no('C',i);pr.push(null);continue;}
    const I=[0,1,2,3].filter(k=>g[k]>0),O=[0,1,2,3].filter(k=>g[k]<0);
    if(I.length===2&&(I[0]+I[1])%2===0){alt.push(v);pr.push(I);}
    else pr.push(I.map(k=>[k,I.length===1?O[0]:O.find(o=>(o-k+4)%2===1)]));}
  for(let ch2=0;ch2<1<<alt.length;ch2++){np++;
    const go=(v,k)=>{if(pr[v]===null)return -1;const j=alt.indexOf(v);if(j>=0)return (k+(ch2>>j&1?1:3))%4;return pr[v].find(z=>z[0]===k)[1];};
    const site=(v,k)=>(((v/VX)|0)+FO[k][1])*a+v%VX+FO[k][0];
    const follow=(v,k)=>{for(;;){const o=go(v,k);if(o<0)return[-1,v];const s=site(v,o);if(ch>>s&1)return[s,v];const t=arc.get(v*4+o);v=t>>2;k=t&3;}};
    let xy=false,kb=0,kw=0;
    for(let s=0;s<N;s++)if(m>>s&1&&!col(s))for(const p of[[0,0],[1,0],[0,1],[1,1]]){nl++;const v=(Y(s)+p[1])*VX+X(s)+p[0],[t,q]=follow(v,face(s,v));
      if(t>=0){if(m>>t&1){xy=true;nxy++;if(!has.has(c*(1<<N)+(m&~(1<<s)&~(1<<t))))no('R',i);}}
      else{kb++;nc++;const z=bc[cv.indexOf(q)];if(!has.has(c*(1<<N)+(m&~(1<<s)|1<<z)))no('Rc',i);}}
    let hb=0,hw2=0;for(let k=0;k<4;k++){const s=bc[k];if(H>>s&1){col(s)?hw2++:hb++;}
      if(col(s)&&!(H>>s&1)){nl++;const v=cv[k];let t;if(m>>s&1)t=s;else{const g=arc.get(v*4+face(s,v));t=follow(g>>2,g&3)[0];}
        if(t>=0&&m>>t&1){kw++;nc++;if(!has.has(c*(1<<N)+(m&~(1<<t)|1<<s)))no('Rc',i);}}}
    if(!xy&&e>Math.min(kw-hb,kb-hw2))no('E',i);}
});
console.log(`${a}x${b}${TR?'':' WITHOUT TRITS'}: ${ns} of ${S.length} slabs, ${least.size} classes, ${np} pairings, ${nl} lines (${nxy} join two verticals, ${nc} end at a box corner); failures ${JSON.stringify(bad)}`);
if(Object.keys(ex).length)for(const[k,i]of Object.entries(ex)){const[u,w,m]=S[i];const g=d=>{let r='';for(let s=0;s<N;s++)r+=(m>>s&1?'x':d[s]<0?'o':'>v<^'[d[s]])+(X(s)===a-1?' ':'');return r;};console.log(' first',k,g(mat[u]),'|',g(mat[w]));}
