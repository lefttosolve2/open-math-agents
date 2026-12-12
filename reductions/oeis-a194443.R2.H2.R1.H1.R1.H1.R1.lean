import OMAReductions.R_oeis_a194443_R2_H2_R1_H1_R1

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263293
namespace OMA.R_oeis_a194443_R2_H2_R1_H1_R1_H1_R1
open OMA.S_oeis_a194443

/-- Empty snapshots of both orientations, including the narrow axial
cutoff needed for the ordinary descendants of a tall oblique room. -/
def H1 : Prop :=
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
let S o h (c:ℤ):=R o h (fun p=>c=0 || decide (p.1+p.2<c))
∀ j:ℕ,let h:ℕ:=2^j;let w:=h-2
 (2≤h→∀o,(S o h 0 (2*h)).2=∅) ∧
 (4≤h→∀c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ),(S true w c (2*w)).2=∅) ∧
 (8≤h→(S false h (h+2) (2*h-4)).2=∅) ∧
 (2≤h→∀t:ℕ,2*h≤t+7→(S false h (h+1) t).2=∅)

/-- Beyond the signed diamond no late tip can survive. -/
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
(let S o h (c:ℤ):=R o h (fun p=>c=0 || decide (p.1+p.2<c))
∀ j:ℕ,let h:ℕ:=2^j;let w:=h-2
 (2≤h→∀o,(S o h 0 (2*h)).2=∅) ∧
 (4≤h→∀c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ),(S true w c (2*w)).2=∅) ∧
 (8≤h→(S false h (h+2) (2*h-4)).2=∅) ∧
 (2≤h→∀t:ℕ,2*h≤t+7→(S false h (h+1) t).2=∅)) →
∀ k t:ℕ, 8≤(2:ℕ)^k → 2*2^k≤t+7 → t≤2*2^k →
 ∀ p u:Point,p.1<p.2→p.1≤2*((((2^k:ℕ):ℤ))+1-p.2) →
 (p,u)∉(R true (2^k) (fun _=>true) t).2

/-- Cover the rest with axial pockets. Each surviving tip is off the
reflection axis, and both of its coordinates have reached the clock. -/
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
(let S o h (c:ℤ):=R o h (fun p=>c=0 || decide (p.1+p.2<c))
∀ j:ℕ,let h:ℕ:=2^j;let w:=h-2
 (2≤h→∀o,(S o h 0 (2*h)).2=∅) ∧
 (4≤h→∀c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ),(S true w c (2*w)).2=∅) ∧
 (8≤h→(S false h (h+2) (2*h-4)).2=∅) ∧
 (2≤h→∀t:ℕ,2*h≤t+7→(S false h (h+1) t).2=∅)) →
(∀ k t:ℕ, 8≤(2:ℕ)^k → 2*2^k≤t+7 → t≤2*2^k →
 ∀ p u:Point,p.1<p.2→p.1≤2*((((2^k:ℕ):ℤ))+1-p.2) →
 (p,u)∉(R true (2^k) (fun _=>true) t).2) →
∀ j:ℕ, 2≤(2:ℕ)^j → ∀ t:ℕ,2*2^j≤t+7 →
 ∀ p u:Point,(p,u)∈(R true (2^j) (fun _=>true) t).2 →
 t<2*2^j ∧ (t:ℤ)≤p.1 ∧ (t:ℤ)≤p.2 ∧ p.1≠p.2

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a194443_R2_H2_R1_H1_R1.H1 := by
  intro fixed sides corner k h t late p u placed
  obtain ⟨a,b,c,d⟩ := corner fixed (sides fixed) k h t late p u placed
  exact ⟨a,by omega⟩

end OMA.R_oeis_a194443_R2_H2_R1_H1_R1_H1_R1

