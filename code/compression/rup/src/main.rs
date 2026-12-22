// Forward RUP checker.  usage: rup formula.cnf proof.drup
// Every added clause must follow by unit propagation from the clauses before it.  Deletions ("d ...") are honoured, except for unit clauses.
// Accepts only if the empty clause is derived.
use std::collections::HashMap;
struct S{cl:Vec<Vec<i32>>,w:Vec<Vec<u32>>,val:Vec<i8>,tr:Vec<i32>,head:usize,ix:HashMap<Vec<i32>,Vec<u32>>,dead:Vec<bool>,bad:bool}
fn li(l:i32)->usize{((l.unsigned_abs() as usize)<<1)|(l<0) as usize}
impl S{
 fn v(&self,l:i32)->i8{let x=self.val[l.unsigned_abs() as usize];if l<0{-x}else{x}}
 fn set(&mut self,l:i32){self.val[l.unsigned_abs() as usize]=if l<0{-1}else{1};self.tr.push(l)}
 fn prop(&mut self)->bool{ // true if conflict
  while self.head<self.tr.len(){let f=-self.tr[self.head];self.head+=1;let mut ws=std::mem::take(&mut self.w[li(f)]);let mut i=0;let mut conf=false;
   while i<ws.len(){let c=ws[i] as usize;if self.dead[c]{ws.swap_remove(i);continue}
    if self.cl[c][0]==f{self.cl[c].swap(0,1)}let a=self.cl[c][0];if self.v(a)==1{i+=1;continue}
    let mut moved=false;for k in 2..self.cl[c].len(){let l=self.cl[c][k];if self.v(l)!=-1{self.cl[c].swap(1,k);self.w[li(l)].push(c as u32);ws.swap_remove(i);moved=true;break}}
    if moved{continue}if self.v(a)==-1{conf=true;break}self.set(a);i+=1;}
   let mut o=std::mem::take(&mut self.w[li(f)]);ws.append(&mut o);self.w[li(f)]=ws;if conf{return true}}false}
 fn add(&mut self,mut c:Vec<i32>){c.sort();c.dedup();let key=c.clone();
  // two watches that are not false now, if possible
  let mut k=0;for i in 0..c.len(){if self.v(c[i])!=-1{c.swap(i,k);k+=1;if k==2{break}}}
  if k==0{self.bad=true;return}if k==1{if self.v(c[0])==0{self.set(c[0])}if c.len()==1{if self.prop(){self.bad=true}return}}
  let id=self.cl.len() as u32;self.w[li(c[0])].push(id);self.w[li(c[1])].push(id);self.cl.push(c);self.dead.push(false);self.ix.entry(key).or_default().push(id);if self.prop(){self.bad=true}}
 fn rup(&mut self,c:&[i32])->bool{let m=self.tr.len();let mut ok=false;for &l in c{match self.v(l){1=>{ok=true;break}0=>self.set(-l),_=>{}}}
  if !ok{ok=self.prop()}while self.tr.len()>m{let l=self.tr.pop().unwrap();self.val[l.unsigned_abs() as usize]=0}self.head=m;ok}}
fn main(){let a:Vec<String>=std::env::args().collect();let f=std::fs::read_to_string(&a[1]).unwrap();let mut cs=vec![];let mut nv=0;
 for l in f.lines(){if l.starts_with('p')||l.starts_with('c')||l.trim().is_empty(){continue}let c:Vec<i32>=l.split_whitespace().map(|x|x.parse().unwrap()).filter(|&x|x!=0).collect();for x in &c{nv=nv.max(x.unsigned_abs() as usize)}cs.push(c)}
 let mut s=S{cl:vec![],w:vec![vec![];2*nv+2],val:vec![0;nv+1],tr:vec![],head:0,ix:HashMap::new(),dead:vec![],bad:false};let n0=cs.len();for c in cs{if s.bad{break}s.add(c)}
 let p=std::fs::read_to_string(&a[2]).unwrap();let mut k=0usize;
 for l in p.lines(){if s.bad{break}let del=l.starts_with('d');let mut c:Vec<i32>=l.trim_start_matches('d').split_whitespace().map(|x|x.parse().unwrap()).filter(|&x|x!=0).collect();
  if c.iter().any(|x|x.unsigned_abs() as usize>nv){println!("REJECTED: new variable");std::process::exit(1)}
  if del{c.sort();c.dedup();if let Some(v)=s.ix.get_mut(&c){if let Some(i)=v.pop(){
     // keep a clause that is the reason of a top-level literal: deleting it could only lose strength, never soundness, but the trail is permanent anyway
     s.dead[i as usize]=true;}}continue}
  k+=1;if !s.rup(&c){println!("REJECTED at added clause {k}");std::process::exit(1)}
  if c.is_empty(){s.bad=true;break}s.add(c);}
 if s.bad{println!("VERIFIED: {n0} clauses, {k} proof steps")}else{println!("REJECTED: no empty clause");std::process::exit(1)}}
