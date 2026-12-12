import OMAReductions.R_oeis_a194435_R1_H2_R1_H1_R1

-- Shared chamber input to both A194443 (PR #263293) and A194435.
-- The earlier A194433 proofs are credited at their source lines below.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263293 (via LTS Wiki)
-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a194433.R1.H1.R1.H1.lean (via LTS Wiki)
namespace OMA.R_oeis_a194435_R1_H2_R1_H1_R1_H1_R1
open OMA.S_oeis_a194435 Finset

/-- Replay the two empty wedge chambers to constrain the square shell. -/
def H1 : Prop :=
let E:=mkEdge;let F:=Finset Edge;let T:=true;let V:=vertices;let N:=neighbors
let B:=Nat.rec (motive:=fun _=>F) ∅ fun n S=>
 if n=0 then {E 0 (1,0),E 0 (-1,0),E 0 (0,1),E 0 (0,-1)} else
 let r:=(V S).biUnion fun p=>let N:=N S p
  if N.card=1 then N.biUnion fun u=>(branchDirs (p-u)).toFinset.image fun v=>E p (p+v) else ∅
 let ok(G:F)e:=¬(isDiag e=T∧oppDiag e∈G)
 let f:=r.filter fun e=>e∉S∧ok S e
 S∪f.filter (ok f)
let R(o:Bool)(h:ℕ)(P:Point→Bool)t:=
 let b:ℤ:=o.toNat
 let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
 let L(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
 let X(p q:Point):F:={(p,q),(m p,m q)}
 let Y(s:F):=s.image fun z=>E z.1 z.2
 let U:=(range (2*h)).biUnion fun i=>Y (X (L i) (L (i+1)))
 let B:=(range h).biUnion fun i=>
  let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
  {E p (p+(1,b-1)),E p (p+(1-b,1))}
 Nat.rec (motive:=fun _=>F×F) (B∪U,∅) (fun n z=>
  let j:=n+1
  let p:=L (j+o.toNat-2)
  let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then X p (p+(b,1-2*b)) else ∅
  let A:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>E e.1 (e.1+v))∪Y (J.filter fun e=>P e.1)
  let ok(g:F)e:=isDiag e=false∨oppDiag e∉g
  let f:=A.filter fun e=>e∉z.1∧ok z.1 e
  let a:=f.filter (ok f)
  let N:=N a
  let v:=(V a\V z.1).filter fun p=>P p∧(N p).card=1
  (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
let K(c:ℤ)(p:Point):=decide (p.1+p.2<c)
let a0 (_:Point):=T
(∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1
 (∀j<k,let h:=2^j;2≤h→∀o,(R o h a0 (2*h)).2=∅)→
 (∀p,p∉V (B (n-1))→(N (B n) p).card=1→|p.1|=n∨|p.2|=n))

/-- Census the first live tips along the western rim. -/
def H2 : Prop :=
let E:=mkEdge
let R(o:Bool)(h:ℕ)(P:Point→Bool)t:=
 let b:ℤ:=o.toNat
 let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
 let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
 let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
 let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
 let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
 let B:=(Finset.range h).biUnion fun i=>
  let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
  {E p (p+(1,b-1)),E p (p+(1-b,1))}
 Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (B∪U,∅) (fun n z=>
  let j:=n+1
  let p:=lip (j+o.toNat-2)
  let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
  let A:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>E e.1 (e.1+v))∪und (J.filter fun e=>P e.1)
  let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
  let f:=A.filter fun e=>e∉z.1∧ok z.1 e
  let a:=f.filter (ok f)
  let N:=neighbors a
  let v:=(vertices a\vertices z.1).filter fun p=>P p∧(N p).card=1
  (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
let T:=true;let a0 (_:Point):=T
(∀ k:ℕ,let d:ℕ:=2^k;let b:ℤ:=d;let n:=2*d-1
 (∀j<k,let h:=2^j;2≤h→∀o,(R o h a0 (2*h)).2=∅)→
 (2≤k→∀p u,(p,u)∈(R false (2*d) a0 (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1))))

/-- Two successive clocks of the Pascal descendants close a truncated room. -/
def H3 : Prop :=
let E:=mkEdge
let R(o:Bool)(h:ℕ)(P:Point→Bool)t:=
 let b:ℤ:=o.toNat
 let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
 let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
 let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
 let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
 let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
 let B:=(Finset.range h).biUnion fun i=>
  let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
  {E p (p+(1,b-1)),E p (p+(1-b,1))}
 Nat.rec (motive:=fun _=>Finset Edge×Finset Edge) (B∪U,∅) (fun n z=>
  let j:=n+1
  let p:=lip (j+o.toNat-2)
  let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
  let A:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>E e.1 (e.1+v))∪und (J.filter fun e=>P e.1)
  let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
  let f:=A.filter fun e=>e∉z.1∧ok z.1 e
  let a:=f.filter (ok f)
  let N:=neighbors a
  let v:=(vertices a\vertices z.1).filter fun p=>P p∧(N p).card=1
  (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
let K(c:ℤ)(p:Point):=decide (p.1+p.2<c)
(∀k T:ℕ,∀c,let d:ℕ:=2^k
 8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
 (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let V:=2*h*j;let r:=U+V+h
  2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→(R false h (fun p=>decide (V+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))).2=∅)∧
  (2*r+2<n→(R true h (K (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (K c) T).2=∅)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a194435_R1_H2_R1_H1_R1.H1 := by
  intro shell west late
  exact ⟨fun k prior => ⟨shell k prior,west k prior⟩,late⟩

end OMA.R_oeis_a194435_R1_H2_R1_H1_R1_H1_R1

