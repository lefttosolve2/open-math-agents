import OMAReductions.R_oeis_a194693_R3
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/266994 (via LTS Wiki)
-- A194693 desk notes 2406772 and 2404644, PLAN 2452943.
-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a194433.R1.H1.R1.H4.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263293
-- Joint induction on the dyadic rank. The west census is supplied by H3
-- of A194693.R3, so it is needed only once. The full oblique room is
-- observed on its terminal clock and the two preceding clocks, using
-- the same straight, diamond and cage chains as in A194435.
namespace OMA.R_oeis_a194693_R3_H4_R1
open OMA.S_oeis_a194693 Finset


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
 (∀p,p∉V (B (n-1))→(N (B n) p).card=1→|p.1|=n∨|p.2|=n))∧
(∀k T:ℕ,∀c,let d:ℕ:=2^k
 8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
 (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let V:=2*h*j;let r:=U+V+h
  2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→(R false h (fun p=>decide (V+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))).2=∅)∧
  (2*r+2<n→(R true h (K (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (K c) T).2=∅)

def H2 : Prop :=
 let E:=mkEdge;let F:=Finset Edge
 let run (w s:F) (j:ℕ→F) (P:Point→Bool) t:=
  (Nat.rec (motive:=fun _=>F×F) (w,s) (fun n z=>
    let r:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>E e.1 (e.1+d))∪j (n+1)
    let ok (g:F) e:=isDiag e=false∨oppDiag e∉g
    let f:=r.filter fun e=>e∉z.1∧ok z.1 e
    let a:=f.filter (ok f)
    let v:=(vertices a\vertices z.1).filter fun p=>P p∧(neighbors a p).card=1
    (z.1∪a,v.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t).2
 let R (o:Bool) (h:ℕ) (c:ℤ):=
   let P (p:Point):=decide (c=0∨p.1+p.2<c)
   let m (p:Point):= if o then p.swap else (p.1,2*(h:ℤ)-p.2)
   let L (i:ℕ):Point:= if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
   let U:= (range (2*h)).biUnion fun i=>
     let p:=L i; let q:=L (i+1); {E p q,E (m p) (m q)}
   let B:= (range h).biUnion fun i=>
     let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
     {E p (p+(1,if o then 0 else -1)),E p (p+(if o then 0 else 1,1))}
   let J (t:ℕ):F:=
     if 3≤t∧t≤2*h∧t%2=o.toNat then
       let p:=L (if o then t-1 else t-2)
       let q:=p+(if o then 1 else 0,if o then -1 else 1)
       {(p,q),(m p,m q)}
     else ∅
   run (B∪U) ∅ (fun t=>((J t).filter fun z=>P z.1).image fun z=>E z.1 z.2) P
 let D (d:ℤ):= run (({-1,1}:Finset ℤ).biUnion fun i=>
   {E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)})
   {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
  (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))
 ∀ k:ℕ,let L:ℕ:=2^k; let b:ℤ:=L; 4≤L→
 (∀ j<k,let h:ℕ:=2^j; let w:=h-2
   (2≤h →R false h 0 (2*h)=∅)∧(8≤h →R false h (h+2) (2*h-4)=∅) ∧
   (4≤h →∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), R true w c (2*w)=∅)) →
 (∀ h:ℕ,4≤h →(h=L∨h+2=L) →∀ c:ℤ,c=0∨(h:ℤ)+7<3*(c-h) →
   ∀t:ℕ,t=2*h∨h=L∧c=0∧2*h≤t+2∧t≤2*h→∀ p u:Point,p.1<p.2 →p.1≤2*((h:ℤ)+1-p.2) →(p,u)∉R true h c t) ∧
 D b (2*L-4)=∅∧∀ p u:Point,(p,u)∈D (16*b+20) (2*L-2) →
 p.1=2*b-2∨|p.1-(3*b-2)|=|p.2|

def H3 : Prop :=
let E:=mkEdge;let F:=Finset Edge;let T:=true;let V:=vertices;let N:=neighbors
let B:=Nat.rec (motive:=fun _=>F) ∅ fun n S=>
 if n=0 then {E 0 (1,0),E 0 (-1,0),E 0 (0,1),E 0 (0,-1)} else
 let r:=(V S).biUnion fun p=>let N:=N S p
  if N.card=1 then N.biUnion fun u=>(branchDirs (p-u)).toFinset.image fun v=>E p (p+v) else ∅
 let ok(G:F)e:=¬(isDiag e=T∧oppDiag e∈G)
 let f:=r.filter fun e=>e∉S∧ok S e
 S∪f.filter (ok f)
let U (w s:F) (J:ℕ→F) (P:Point→Bool):=
  Nat.rec (motive:=fun _=>F×F) (w,s) fun n z=>
    let r:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>E e.1 (e.1+d))∪J (n+1)
    let ok (g:F) e:=isDiag e=false∨oppDiag e∉g
    let f:=r.filter fun e=>e∉z.1∧ok z.1 e
    let a:=f.filter (ok f)
    let q:=(V a \ V z.1).filter fun p=>P p∧(N a p).card=1
    (z.1∪a,q.biUnion fun p=>(N a p).image fun u=>(p,u))
let R (h:ℕ) (v:Bool):=
  let m (p:Point):Point:=(p.1,2*(h:ℤ)-p.2)
  let X (p q:Point):F:={E p q,E (m p) (m q)}
  let K n (f:ℕ→Point):=(range n).biUnion fun i=>X (f i) (f (i+1))
  let L (i:ℕ):Point:=(i+1,(i:ℤ)/2)
  let W (i:ℕ):Point:=if v then (1-(i:ℤ)/2,((i:ℤ)+1)/2) else (1-(i:ℤ)%2,i)
  U (K (if v then 2*h-1 else h) W∪K (2*h) L) ∅ (fun t=>
    if 4≤t∧t≤2*h∧t%2=0 then let p:=L (t-2); X p (p+(0,1)) else ∅) (fun _=>T)
let D (d:ℤ):=U (({-1,1}:Finset ℤ).biUnion fun i=>
  {E (-3,i) (-2,2*i),E (-3,i) (-2,0),E (-2,2*i) (-1,i)})
  {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
  (-4<x-|y|∧x+|y|<d-2∧(x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))
∀ k:ℕ, let d:ℕ:=2^k; let b:ℤ:=d; let n:=2*d-1
  (∀ j<k, let w:=2^j; 2≤w→∀ p q, (p,q)∈(R w T 0).1→
    let a:Point:=(2*(b-w),b-w); (p+a,q+a)∈(R d false (2*(d-w)+2)).1)∧
  ((8≤d→(∀ p u, (p,u)∈(R (2*d) false (2*d+2)).2→p.2<2*b→(p,u)=((b-1,2*b-1),(b,2*b-1)))∧
    (∀ p, p∉V (B (n-1))→(N (B n) p).card=1→|p.1|=n∨|p.2|=n)∧
    (∀ p u, (p,u)∈(D (16*b+20) (2*d-2)).2→p.1=2*b-2∨p.1+p.2=3*b-2∨p.1-p.2=3*b-2)∧
    (D b (2*d-4)).2=∅∧(R d T (2*d)).2=∅)→∀ v, (R (2*d) v (4*d)).2=∅)

def H4 : Prop :=
let E:=mkEdge;let F:=Finset Edge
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
  let N:=neighbors a
  let v:=(vertices a\vertices z.1).filter fun p=>P p∧(N p).card=1
  (z.1∪a,v.biUnion fun p=>(N p).image fun u=>(p,u))) t
let K(c:ℤ)(p:Point):=decide (p.1+p.2<c)
let S o h c:=R o h (fun p=>c=0 || K c p)
let Q o h c:=(S o h c (2*h-if o || c=0 then 0 else 4)).2=∅
let C (h:ℕ):=let w:=h-2;let a:ℤ:=2*w+2
 (2≤h→Q true h 0)∧(4≤h→∀e∈({0,a,a+2}:Finset ℤ),Q true w e)∧(8≤h→∀e∈({-1,1,2}:Finset ℤ),Q false h (h+e))
(∀k T:ℕ,∀c,let d:ℕ:=2^k
 8≤d→5<c→c<2*(d:ℤ)→c+2≤T→
 (∀n∈[T-1,T],∀a i j:ℕ,i&&&j=0→let h:=2^a;let U:=2*h*i;let V:=2*h*j;let r:=U+V+h
  2≤h→ r+h≤2*d→(3≤ r→2*r-2<n→(R false h (fun p=>decide (V+(h:ℤ)<U+p.2∧p.1+p.2<c-3*U-V-h+3)) (n-(2*r-2))).2=∅)∧
  (2*r+2<n→(R true h (K (c-3*(U:ℤ)-3*V-2*h-2)) (n-(2*r+2))).2=∅))→(R false d (K c) T).2=∅)→
∀k:ℕ,(∀j<k,let h:=2^j;C h∧(2≤h→Q false h 0)∧∀l<j,let d:ℕ:=2^l;2≤d→
 let p(i:ℤ):Point:=(2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
 ∀i:ℕ,i<2*d-1→E (p i) (p (i+1))∈(S false h 0 (2*(h-d)+2)).1)→
 (∀i≤k,∀h∈[(2:ℕ)^i,2^i-2],4≤h→∀c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→∀t:ℕ,t=2*h∨h=2^i∧c=0∧2*h≤t+2∧t≤2*h→∀p u:Point,p.1<p.2→p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉(S true h c t).2)→let h:ℕ:=2^k;C h∧(2≤h→∀t:ℕ,2*h≤t+2→(S true h 0 t).2=∅)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.lean (via LTS Wiki)
theorem mk_swap :
    ∀ (p q : Point), mkEdge q p = mkEdge p q := by
  exact fun (p q : Point) => by
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp only [mkEdge, ptLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    split <;> split <;> simp_all [Prod.ext_iff] <;> omega

namespace NativeChamberCoordinates

/-- Reflecting one half of the straight rear zigzag gives exactly the
two diagonals incident to each successive odd-height rear site. -/
theorem straightRear (h : ℕ) :
    let m (p : Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let z (i : ℕ) : Point := (1-(i:ℤ)%2,i)
    (Finset.range h).biUnion (fun i=>{mkEdge (z i) (z (i+1)),mkEdge (m (z i)) (m (z (i+1)))}) =
      (Finset.range h).biUnion fun i=>
        let p : Point := (0,2*(i:ℤ)+1)
        {mkEdge p (p+(1,-1)),mkEdge p (p+(1,1))} := by
  let z (i : ℕ) : Point := (1-(i:ℤ)%2,i)
  let m (p : Point) : Point := (p.1,2*(h:ℤ)-p.2)
  let rail (i : ℕ) := mkEdge (z i) (z (i+1))
  have mir (i : ℕ) (ok : i≤2*h) : m (z i)=z (2*h-i) := by
    apply Prod.ext <;> dsimp [m,z] <;> omega
  have other (i : ℕ) (ok : i<2*h) : mkEdge (m (z i)) (m (z (i+1)))=rail (2*h-1-i) := by
    rw [mir i (by omega),mir (i+1) (by omega)]
    dsimp only [rail]
    rw [show 2*h-1-i+1=2*h-i by omega,show 2*h-(i+1)=2*h-1-i by omega]
    exact mk_swap _ _
  have even (i : ℕ) : z (2*i)=(1,2*(i:ℤ)) := by apply Prod.ext <;> dsimp [z] <;> omega
  have odd (i : ℕ) : z (2*i+1)=(0,2*(i:ℤ)+1) := by apply Prod.ext <;> dsimp [z] <;> omega
  have edges (i : ℕ) :
      let p : Point := (0,2*(i:ℤ)+1)
      {mkEdge p (p+(1,-1)),mkEdge p (p+(1,1))} = ({rail (2*i),rail (2*i+1)}:Finset Edge) := by
    dsimp only [rail]
    rw [even,odd,show 2*i+1+1=2*(i+1) by omega,even]
    rw [mk_swap (0,2*(i:ℤ)+1) (1,2*(i:ℤ))]
    congr 2 <;> congr 1 <;> (try apply Prod.ext) <;> (try dsimp) <;> push_cast <;> omega
  change (Finset.range h).biUnion (fun i=>{rail i,mkEdge (m (z i)) (m (z (i+1)))})=_
  simp_rw [edges]
  ext e
  simp only [Finset.mem_biUnion,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
  have left (i : ℕ) (lt : i<2*h) : ∃ k<h,e=rail i →
      e=rail k ∨ e=mkEdge (m (z k)) (m (z (k+1))) := by
    by_cases early : i<h
    · exact ⟨i,early,fun hit=>Or.inl hit⟩
    · refine ⟨2*h-1-i,by omega,fun hit=>Or.inr ?_⟩
      rw [other _ (by omega),show 2*h-1-(2*h-1-i)=i by omega]
      exact hit
  have right (i : ℕ) (lt : i<2*h) (hit : e=rail i) :
      ∃ k<h,e=rail (2*k) ∨ e=rail (2*k+1) := by
    refine ⟨i/2,by omega,?_⟩
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with eq|eq
    · exact Or.inl (hit.trans (congrArg rail eq))
    · exact Or.inr (hit.trans (congrArg rail eq))
  constructor
  · rintro ⟨i,lt,a|a⟩
    · exact right i (by omega) a
    · exact right (2*h-1-i) (by omega) (a.trans (other i (by omega)))
  · rintro ⟨i,lt,a|a⟩
    · obtain ⟨k,kt,f⟩:=left (2*i) (by omega);exact ⟨k,kt,f a⟩
    · obtain ⟨k,kt,f⟩:=left (2*i+1) (by omega);exact ⟨k,kt,f a⟩

/-- Before clipping, the even-clock axial nozzles may be canonicalized
before or after reflecting the pair of directed offers. -/
theorem straightJets (h t : ℕ) :
    let m (p : Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let p : Point := ((t-2:ℕ)+1,((t-2:ℕ):ℤ)/2)
    let q:=p+(0,1)
    (if 4≤t ∧ t≤2*h ∧ t%2=0 then {mkEdge p q,mkEdge (m p) (m q)} else ∅) =
      ((if 3≤t ∧ t≤2*h ∧ t%2=0 then {(p,q),(m p,m q)} else ∅):Finset Edge).image
        (fun e=>mkEdge e.1 e.2) := by
  dsimp only
  split_ifs <;> simp_all <;> omega

/-- At aperture zero the two literal descriptions of the straight room
give the same cumulative edges and directed arrivals at every clock. -/
theorem straightAgreement (H T : ℕ) :
  let run (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
  let room (h:ℕ) (v:Bool) :=
    let m (p:Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let pair (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (m p) (m q)}
    let links n (f:ℕ→Point) := (Finset.range n).biUnion fun i=>pair (f i) (f (i+1))
    let roof (i:ℕ) : Point := (i+1,(i:ℤ)/2)
    let back (i:ℕ) : Point := if v then (1-(i:ℤ)/2,((i:ℤ)+1)/2) else (1-(i:ℤ)%2,i)
    run (links (if v then 2*h-1 else h) back ∪ links (2*h) roof) ∅ (fun t=>
      if 4≤t ∧ t≤2*h ∧ t%2=0 then let p:=roof (t-2); pair p (p+(0,1)) else ∅) (fun _=>true)
  let R (o:Bool) (h:ℕ) (c:ℤ) t :=
     let P (p:Point) := decide (c=0 ∨ p.1+p.2<c)
     let m (p:Point) := if o then p.swap else (p.1,2*(h:ℤ)-p.2)
     let lip (i:ℕ):Point := if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
     let roof := (Finset.range (2*h)).biUnion fun i =>
       let p:=lip i; let q:=lip (i+1); {mkEdge p q,mkEdge (m p) (m q)}
     let back := (Finset.range h).biUnion fun i =>
       let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
       {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
     let jets (t:ℕ):Finset Edge :=
       if 3≤t ∧ t≤2*h ∧ t%2=(o.toNat) then
         let p:=lip (if o then t-1 else t-2)
         let q:=p+(if o then 1 else 0,if o then -1 else 1)
         {(p,q),(m p,m q)}
       else ∅
     Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (back∪roof,∅) (fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ (((jets (n+1)).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2)
      let clear (g : Finset Edge) e := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>P p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t
  room H false T=R false H 0 T := by
  let run (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))

  let m (p : Point) : Point := (p.1,2*(H:ℤ)-p.2)
  let both (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (m p) (m q)}
  let lip (i : ℕ) : Point := ((i:ℤ)+1,(i:ℤ)/2)
  let front := (Finset.range (2*H)).biUnion fun i=>both (lip i) (lip (i+1))
  let low (i : ℕ) : Point := (1-(i:ℤ)%2,i)
  let zig := (Finset.range H).biUnion fun i=>both (low i) (low (i+1))
  let back := (Finset.range H).biUnion fun i=>
    let p : Point := (0,2*(i:ℤ)+1)
    {mkEdge p (p+(1,-1)),mkEdge p (p+(1,1))}
  let shoot (t : ℕ) : Finset Edge := if 4≤t ∧ t≤2*H ∧ t%2=0 then
    let p:=lip (t-2); both p (p+(0,1)) else ∅
  let direct (t : ℕ) : Finset Edge := if 3≤t ∧ t≤2*H ∧ t%2=0 then
    let p:=lip (t-2); let q:=p+(0,1); {(p,q),(m p,m q)} else ∅
  let P (p : Point) := decide ((0:ℤ)=0 ∨ p.1+p.2<0)
  change run (zig∪front) ∅ shoot (fun _=>true) T=
    run (back∪front) ∅ (fun t=>((direct t).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2) P T
  have rear : zig=back := straightRear H
  have shots : shoot=fun t=>(direct t).image fun e=>mkEdge e.1 e.2 := funext (straightJets H)
  have allSites : P=fun _=>true := by funext p;simp [P]
  rw [rear,shots,allSites]
  simp

end NativeChamberCoordinates


/-- A physical upward or rightward edge of the lower nested staircase is
the translate of an explicit edge in the earlier width-d initial V wall. -/
theorem lowerRearPreimage (h d i : ℕ) (idx : i<d) (z : Point)
    (turn : z=(0,1) ∨ (0 < i ∧ z=(1,0))) :
    let mirror (p : Point) : Point := (p.1,2*(d:ℤ)-p.2)
    let back (n : ℕ) : Point := (1-(n:ℤ)/2,((n:ℤ)+1)/2)
    let walls := (Finset.range (2*d-1)).biUnion fun n =>
      let p:=back n; let q:=back (n+1)
      ({mkEdge p q,mkEdge (mirror p) (mirror q)} : Finset Edge)
    let offset : Point := (2*((h:ℤ)-d),(h:ℤ)-d)
    let p : Point := (2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
    ∃ a b, (a,b)∈walls ∧ (a+offset,b+offset)=mkEdge p (p+z) := by
  intro mirror back walls shift p
  let start : Point := (1-(i:ℤ),i)
  have lower : mkEdge start (start+z)∈walls := by
    rcases turn with rfl|⟨positive,rfl⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨2*i,Finset.mem_range.mpr (by omega),Finset.mem_insert.mpr (Or.inl ?_)⟩
      have a : back (2*i)=start := by apply Prod.ext <;> dsimp [back,start] <;> omega
      have b : back (2*i+1)=start+(0,1) := by apply Prod.ext <;> dsimp [back,start] <;> omega
      rw [a,b]
    · apply Finset.mem_biUnion.mpr
      refine ⟨2*i-1,Finset.mem_range.mpr (by omega),Finset.mem_insert.mpr (Or.inl ?_)⟩
      have a : back (2*i-1)=start+(1,0) := by apply Prod.ext <;> dsimp [back,start] <;> omega
      have b : back (2*i-1+1)=start := by apply Prod.ext <;> dsimp [back,start] <;> omega
      rw [a,b,mk_swap]
  have plus : start+shift=p := by
    apply Prod.ext <;> dsimp [p,start,shift] <;> omega
  have other : start+z+shift=p+z := by
    rw [←plus]; abel
  have ordered (v : Point) : mkEdge v (v+z)=(v,v+z) := by
    rcases turn with rfl|⟨_,rfl⟩ <;> rcases v with ⟨x,y⟩ <;> simp [mkEdge,ptLe]
  rw [ordered] at lower ⊢
  exact ⟨start,start+z,lower,Prod.ext plus other⟩


namespace NativeChamberCoordinates

/-- The short masked wall and nozzle formulas produce the same cumulative and
directed snapshots as the explicit chamber at every ordinary or clipped aperture. -/
theorem compactBoardAgreement (orientation : Bool) (width : ℕ) (aperture : ℤ) (clock : ℕ) :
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
  let cap(c:ℤ)(p:Point):=decide (p.1+p.2<c)
  let S o h c:=R o h (fun p=>c=0 || cap c p)
  let old (o:Bool) (h:ℕ) (c:ℤ) t :=
       let P (p:Point) := decide (c=0 ∨ p.1+p.2<c)
       let m (p:Point) := if o then p.swap else (p.1,2*(h:ℤ)-p.2)
       let lip (i:ℕ):Point := if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
       let roof := (Finset.range (2*h)).biUnion fun i =>
         let p:=lip i; let q:=lip (i+1); {mkEdge p q,mkEdge (m p) (m q)}
       let back := (Finset.range h).biUnion fun i =>
         let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
         {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
       let jets (t:ℕ):Finset Edge :=
         if 3≤t ∧ t≤2*h ∧ t%2=(o.toNat) then
           let p:=lip (if o then t-1 else t-2)
           let q:=p+(if o then 1 else 0,if o then -1 else 1)
           {(p,q),(m p,m q)}
         else ∅
       Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (back∪roof,∅) (fun n z =>
        let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ (((jets (n+1)).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2)
        let clear (g : Finset Edge) e := isDiag e=false ∨ oppDiag e∉g
        let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
        let a := f.filter (clear f)
        let tips := (vertices a \ vertices z.1).filter fun p=>P p ∧ (neighbors a p).card=1
        (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t
  S orientation width aperture clock = old orientation width aperture clock := by
  let lip (o : Bool) (h i : ℕ) : Point :=
    if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
  let mirror (o : Bool) (h : ℕ) (p : Point) : Point :=
    if o then p.swap else (p.1,2*(h:ℤ)-p.2)
  let nozzles (o : Bool) (h t : ℕ) : Finset Edge :=
    if 3≤t ∧ t≤2*h ∧ t%2=o.toNat then
      let p:=lip o h (if o then t-1 else t-2)
      let q:=p+(if o then 1 else 0,if o then -1 else 1)
      {(p,q),(mirror o h p,mirror o h q)}
    else ∅
  let rear (o : Bool) (h : ℕ) : Finset Edge :=
    (Finset.range h).biUnion fun i =>
      let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
      {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
  let crown (o : Bool) (h : ℕ) : Finset Edge :=
    (Finset.range (2*h)).biUnion fun i =>
      let p:=lip o h i; let q:=lip o h (i+1)
      {mkEdge p q,mkEdge (mirror o h p) (mirror o h q)}
  let rail (o : Bool) (h : ℕ) :=
   let lip(i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
   lip
  let reflect (o : Bool) (h : ℕ) :=
   let m(p:Point):=if o then p.swap else (p.1,2*h-p.2)
   m
  let backEdges (o : Bool) (h : ℕ) :=
   let E:=mkEdge
   let b:ℤ:=o.toNat
   let B:=(Finset.range h).biUnion fun i=>
    let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*i+1)
    {E p (p+(1,b-1)),E p (p+(1-b,1))}
   B
  let roofEdges (o : Bool) (h : ℕ) :=
   let E:=mkEdge
   let m:=reflect o h
   let lip:=rail o h
   let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
   let und(s:Finset Edge):=s.image fun z=>E z.1 z.2
   let U:=(Finset.range (2*h)).biUnion fun i=>und (pair (lip i) (lip (i+1)))
   U
  let inlet (o : Bool) (h j : ℕ) :=
   let b:ℤ:=o.toNat
   let m:=reflect o h
   let lip:=rail o h
   let pair(p q:Point):Finset Edge:={(p,q),(m p,m q)}
   let p:=lip (j+o.toNat-2)
   let J:=if 3≤j∧j≤2*h∧j%2=o.toNat then pair p (p+(b,1-2*b)) else ∅
   J
  let evolve (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
  have railEq (o : Bool) (h : ℕ) : rail o h=lip o h := by
    funext i
    cases o <;> simp [rail,lip]

  have reflectEq (o : Bool) (h : ℕ) : reflect o h=mirror o h := by
    funext p
    cases o <;> simp [reflect,mirror]

  have backEq (o : Bool) (h : ℕ) : backEdges o h=rear o h := by
    cases o <;> simp [backEdges,rear]

  have roofEq (o : Bool) (h : ℕ) : roofEdges o h=crown o h := by
    simp [roofEdges,railEq,reflectEq,crown]

  have inletEq (o : Bool) (h j : ℕ) : inlet o h j=nozzles o h j := by
    cases o with
    | false => simp [inlet,railEq,reflectEq,nozzles]
    | true =>
      have idx : j+1-2=j-1 := by omega
      simp [inlet,railEq,reflectEq,nozzles,idx]
  let P (p : Point) := decide (aperture=0 ∨ p.1+p.2<aperture)
  let W (p : Point) := aperture=0 || decide (p.1+p.2<aperture)
  have mask : W=P := by
    funext p
    by_cases zero : aperture=0 <;> simp [P,W,zero]
  change evolve (backEdges orientation width ∪ roofEdges orientation width) ∅
      (fun n=>((inlet orientation width n).filter fun e=>W e.1).image fun e=>mkEdge e.1 e.2) W clock
    = evolve (rear orientation width ∪ crown orientation width) ∅
      (fun n=>((nozzles orientation width n).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2) P clock
  rw [backEq,roofEq,funext (inletEq orientation width),mask]

end NativeChamberCoordinates


theorem zigzagLinks (h d : ℕ) (S : Finset Edge) :
    (let q (i : ℤ) : Point := (2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
     ∀ i : ℕ, i<2*d-1 → mkEdge (q i) (q (i+1))∈S) ↔
    (∀ i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
     let p : Point := (2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
     mkEdge p (p+z)∈S) := by
  let q (i : ℤ) : Point := (2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
  let p (i : ℤ) : Point := (2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
  change (∀ i : ℕ, i<2*d-1 → mkEdge (q i) (q (i+1))∈S) ↔
    (∀ i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
      mkEdge (p i) (p i+z)∈S)
  have even (i : ℤ) : q (2*i)=p i := by apply Prod.ext <;> dsimp [p,q] <;> omega
  have up (i : ℤ) : q (2*i+1)=p i+(0,1) := by apply Prod.ext <;> dsimp [p,q] <;> omega
  have left (i : ℤ) : q (2*i-1)=p i+(1,0) := by apply Prod.ext <;> dsimp [p,q] <;> omega
  constructor
  · intro chain i lt z dir
    rcases dir with rfl|⟨pos,rfl⟩
    · have edge := chain (2*i) (by omega)
      simpa only [Nat.cast_mul,Nat.cast_ofNat,even,up] using edge
    · have edge := chain (2*i-1) (by omega)
      rw [show ((2*i-1:ℕ):ℤ)=2*(i:ℤ)-1 by omega,
        show 2*(i:ℤ)-1+1=2*(i:ℤ) by omega,left,even,mk_swap] at edge
      exact edge
  · intro links i idx
    by_cases parity : i%2=0
    · let j : ℕ := i/2
      have same : (i:ℤ)=2*(j:ℤ) := by dsimp [j]; omega
      rw [same,even,up]
      exact links j (by dsimp [j]; omega) (0,1) (Or.inl rfl)
    · let j : ℕ := i/2+1
      have same : (i:ℤ)=2*(j:ℤ)-1 := by dsimp [j]; omega
      rw [same,show 2*(j:ℤ)-1+1=2*(j:ℤ) by omega,left,even,mk_swap]
      exact links j (by dsimp [j]; omega) (1,0) (Or.inr ⟨by dsimp [j];omega,rfl⟩)



/-- Consecutive staircase sites, the two eligible widths, and the explicit
terminal observation clocks are equivalent ways to index the three snapshots. -/
theorem unpackFixedSnapshots (S : Bool → ℕ → ℤ → ℕ → Finset Edge × Finset Edge) :
  let Q o h c := (S o h c (2*h-if o || c=0 then 0 else 4)).2=∅
  let fixed (h:ℕ) := let w:=h-2; let a:ℤ:=2*w+2
    (2≤h→Q true h 0) ∧ (4≤h→∀e∈({0,a,a+2}:Finset ℤ), Q true w e) ∧
    (8≤h→∀e∈({-1,1,2}:Finset ℤ), Q false h (h+e))
  let stopped (h:ℕ) := let w:=h-2
    (2≤h → (S true h 0 (2*h)).2=∅) ∧
    (4≤h → ∀ e∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (S true w e (2*w)).2=∅) ∧
    (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (S false h ((h:ℤ)+e) (2*h-4)).2=∅)
  (∀ k:ℕ,(∀j<k,let h:=2^j;fixed h∧(2≤h→Q false h 0)∧∀l<j,let d:ℕ:=2^l;2≤d→
     let p(i:ℤ):Point:=(2*(h:ℤ)-2*d+1-i/2,(h:ℤ)-d+(i+1)/2)
     ∀i:ℕ,i<2*d-1→mkEdge (p i) (p (i+1))∈(S false h 0 (2*(h-d)+2)).1)→
     (∀i≤k,∀h∈[(2:ℕ)^i,2^i-2],4≤h→∀c:ℤ,c=0∨(h:ℤ)+7<3*(c-h)→∀t:ℕ,t=2*h∨h=2^i∧c=0∧2*h≤t+2∧t≤2*h→∀p u:Point,p.1<p.2→
       p.1≤2*((h:ℤ)+1-p.2)→(p,u)∉(S true h c t).2)→fixed (2^k) ∧ (let h:ℕ:=2^k;2≤h→∀t:ℕ,2*h≤t+2→(S true h 0 t).2=∅)) →
  ∀ k:ℕ,(∀j<k,let h:=2^j;stopped h ∧ (2≤h→(S false h 0 (2*h)).2=∅) ∧
      ∀ l<j, let d:ℕ:=2^l;2≤d → ∀ i:ℕ,i<d → ∀ z:Point,z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
        let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
        mkEdge p (p+z)∈(S false h 0 (2*(h-d)+2)).1) →
    (∀ i≤k, ∀ h:ℕ,4≤h →(h=2^i ∨ h+2=2^i) →∀ c:ℤ,(c=0 ∨ (h:ℤ)+7<3*(c-h)) →
       ∀t:ℕ,t=2*h∨h=2^i∧c=0∧2*h≤t+2∧t≤2*h→∀ p u:Point,p.1<p.2 →p.1≤2*((h:ℤ)+1-p.2) →(p,u)∉(S true h c t).2) →stopped (2^k) ∧ (let h:ℕ:=2^k;2≤h→∀t:ℕ,2*h≤t+2→(S true h 0 t).2=∅) := by
  intro Q fixed stopped compact k old wing
  have convert (h : ℕ) : fixed h ↔ stopped h := by
    have clock (large : 8≤h) (e : ℤ) (allowed : e∈({-1,1,2}:Finset ℤ)) :
        Q false h ((h:ℤ)+e) ↔ (S false h ((h:ℤ)+e) (2*h-4)).2=∅ := by
      have nz : (h:ℤ)+e≠0 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at allowed
        rcases allowed with rfl|rfl|rfl <;> omega
      simp [Q,nz]
    have horiz (w : ℕ) : 2*(w:ℤ)+2+2=2*(w:ℤ)+4 := by omega
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨by simpa [Q] using a,by simpa [Q,horiz] using b,
        fun large e allowed => (clock large e allowed).mp (c large e allowed)⟩
    · rintro ⟨a,b,c⟩
      exact ⟨by simpa [Q] using a,by simpa [Q,horiz] using b,
        fun large e allowed => (clock large e allowed).mpr (c large e allowed)⟩
  apply And.imp (convert _).mp id
  apply compact k
  · intro j lt
    obtain ⟨crops,ordinary,links⟩ := old j lt
    refine ⟨(convert _).mpr crops,by simpa [Q] using ordinary,?_⟩
    intro l below
    dsimp only
    intro wide
    exact (zigzagLinks (2^j) (2^l) _).mpr (links l below wide)
  · intro i le h allowed four
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    apply wing i le h four
    omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem allScales
    (board : Bool → ℕ → ℤ → ℕ → Finset Edge × Finset Edge)
    (plane : ℕ → Finset Edge)
    (room : ℕ → Bool → ℕ → Finset Edge × Finset Edge)
    (pulse : ℤ → ℕ → Finset Edge × Finset Edge)
    (chart : ∀ h t, room h false t = board false h 0 t)
    (rear : ∀ h d i : ℕ, i<d → ∀ z : Point, z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
      let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
      let v:Point:=(2*((h:ℤ)-d),(h:ℤ)-d)
      ∃ a b, (a,b)∈(room d true 0).1 ∧ (a+v,b+v)=mkEdge p (p+z))
    (shell :
      let R o h c t := (board o h c t).2
      ∀ k : ℕ, let d : ℕ := 2^k; let n := 2*d-1
        (∀ j<k, let h : ℕ := 2^j; 2≤h → ∀ o, R o h 0 (2*h)=∅) →
        (∀ p, p∉vertices (plane (n-1)) → (neighbors (plane n) p).card=1 →
          |p.1|=(n:ℤ) ∨ |p.2|=(n:ℤ)) ∧
        (2≤k → ∀ p u : Point, (p,u)∈R false (2*d) 0 (2*d+2) → p.2<2*(d:ℤ) →
          p=((d:ℤ)-1,2*(d:ℤ)-1) ∧ u=((d:ℤ),2*(d:ℤ)-1)))
    (diamond :
      let R o h c t := (board o h c t).2
      let D d t := (pulse d t).2
      ∀ k:ℕ,let L:ℕ:=2^k; let b:ℤ:=L; 4≤L→
       (∀ j<k,let h:ℕ:=2^j; let w:=h-2
         (2≤h →R false h 0 (2*h)=∅) ∧ (8≤h →R false h (h+2) (2*h-4)=∅) ∧
         (4≤h →∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), R true w c (2*w)=∅)) →
       (∀ h:ℕ,4≤h →(h=L ∨ h+2=L) →∀ c:ℤ,c=0 ∨ (h:ℤ)+7<3*(c-h) →
         ∀t:ℕ,t=2*h∨h=L∧c=0∧2*h≤t+2∧t≤2*h→∀ p u:Point,p.1<p.2 →p.1≤2*((h:ℤ)+1-p.2) →(p,u)∉R true h c t) ∧
       D b (2*L-4)=∅ ∧ ∀ p u:Point,(p,u)∈D (16*b+20) (2*L-2) →
       p.1=2*b-2 ∨ |p.1-(3*b-2)|=|p.2|)
    (straight :
      ∀ k:ℕ, let d:ℕ:=2^k; let b:ℤ:=d; let n:=2*d-1
          (∀ j<k, let w:=2^j; 2≤w → ∀ p q, (p,q)∈(room w true 0).1 →
            let a:Point:=(2*(b-w),b-w); (p+a,q+a)∈(room d false (2*(d-w)+2)).1) ∧
          ((8≤d → (∀ p u, (p,u)∈(room (2*d) false (2*d+2)).2 → p.2<2*b → (p,u)=((b-1,2*b-1),(b,2*b-1))) ∧
            (∀ p, p∉vertices (plane (n-1)) → (neighbors (plane n) p).card=1 → |p.1|=n ∨ |p.2|=n) ∧
            (∀ p u, (p,u)∈(pulse (16*b+20) (2*d-2)).2 → p.1=2*b-2 ∨ p.1+p.2=3*b-2 ∨ p.1-p.2=3*b-2) ∧
            (pulse b (2*d-4)).2=∅ ∧ (room d true (2*d)).2=∅) → ∀ v, (room (2*d) v (4*d)).2=∅))
    (cages :
      let R := board
      let stopped (j:ℕ) := let h:ℕ:=2^j; let w:=h-2
        (2≤h → (R true h 0 (2*h)).2=∅) ∧
        (4≤h → ∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (R true w c (2*w)).2=∅) ∧
        (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (R false h ((h:ℤ)+e) (2*h-4)).2=∅)
      ∀ k:ℕ, (∀ j<k, let h:ℕ:=2^j; stopped j ∧ (2≤h → (R false h 0 (2*h)).2=∅) ∧
        ∀ l<j,let d:=2^l;2≤d → ∀ i:ℕ,i<d → ∀ z:Point,z=(0,1) ∨ (0 < i ∧ z=(1,0)) →
          let p:Point:=(2*(h:ℤ)-2*d+1-i,(h:ℤ)-d+i)
          mkEdge p (p+z)∈(R false h 0 (2*(h-d)+2)).1) →
        (∀ i≤k, ∀ h:ℕ, 4≤h → (h=2^i ∨ h+2=2^i) → ∀ c:ℤ, (c=0 ∨ (h:ℤ)+7<3*(c-h)) →
          ∀t:ℕ,t=2*h∨h=2^i∧c=0∧2*h≤t+2∧t≤2*h→∀ p u:Point, p.1<p.2 → p.1≤2*((h:ℤ)+1-p.2) → (p,u)∉(R true h c t).2) →
        stopped k ∧ (let h:ℕ:=2^k;2≤h→∀t:ℕ,2*h≤t+2→(R true h 0 t).2=∅))
    : (∀ k:ℕ,let d:ℕ:=2^k;let n:=2*d-1
          ∀p,p∉vertices (plane (n-1))→(neighbors (plane n) p).card=1→|p.1|=n∨|p.2|=n) ∧
      (∀k:ℕ,let h:ℕ:=2^k;2≤h→(board false h 0 (2*h)).2=∅∧∀t,2*h≤t+2→(board true h 0 t).2=∅) := by
  let stopped (j:ℕ) := let h:ℕ:=2^j; let w:=h-2
    (2≤h → (board true h 0 (2*h)).2=∅) ∧
    (4≤h → ∀ c∈({0,2*(w:ℤ)+2,2*(w:ℤ)+4}:Finset ℤ), (board true w c (2*w)).2=∅) ∧
    (8≤h → ∀ e∈({-1,1,2}:Finset ℤ), (board false h ((h:ℤ)+e) (2*h-4)).2=∅)
  let good (j : ℕ) := let h : ℕ := 2^j
    (stopped j ∧ (2≤h→∀t:ℕ,2*h≤t+2→(board true h 0 t).2=∅)) ∧ (2≤h → ∀ v : Bool, (room h v (2*h)).2=∅)
  have ordinary {k : ℕ} (old : ∀ j<k, good j) (j : ℕ) (smaller : j<k)
      (wide : 2≤(2:ℕ)^j) (o : Bool) :
      (board o (2^j) 0 (2*2^j)).2=∅ := by
    cases o with
    | false => simpa only [←chart] using (old j smaller).2 wide false
    | true => exact (old j smaller).1.1.1 wide
  have east {k : ℕ} (old : ∀ j<k, good j) (wide : 4≤(2:ℕ)^k) :=
    diamond k wide (by
      intro j smaller
      dsimp only
      refine ⟨fun large => ordinary old j smaller large false, ?_, (old j smaller).1.1.2.1⟩
      intro large
      exact (old j smaller).1.1.2.2 large 2 (by simp))
  have forward (k : ℕ) (old : ∀ j<k, good j) : good k := by
    constructor
    · apply cages k
      · intro j smaller
        dsimp only
        refine ⟨(old j smaller).1.1,fun wide=>ordinary old j smaller wide false,?_⟩
        intro l short
        intro size i bound z offset
        obtain ⟨a,b,belongs,moved⟩ := rear (2^j) (2^l) i bound z offset
        have link := (straight j).1 l short size a b belongs
        rw [chart] at link
        simpa only [←moved] using link
      · intro i le h four size c range t time p u lower side
        have wide : 4≤(2:ℕ)^i := by rcases size with eq | eq <;> omega
        exact (east (k:=i) (fun j lt => old j (lt_of_lt_of_le lt le)) wide).1 h four size c range t time p u lower side
    · intro wide v
      cases k with
      | zero => norm_num at wide
      | succ j =>
        have prev : ∀ i<j, good i := fun i hi => old i (by omega)
        have next : (2:ℕ)^(j+1)=2*2^j := pow_succ' ..
        have clock : 2*(2*2^j)=4*2^j := by omega
        rw [next,clock]
        apply (straight j).2 _ v
        intro big
        have rank : 2≤j := by
          by_contra! small
          interval_cases j <;> norm_num at big
        obtain ⟨face,west⟩ := shell j (ordinary prev)
        have rays := east prev (by omega : 4≤(2:ℕ)^j)
        refine ⟨?_,face,?_,rays.2.1,(old j (by omega)).2 (by omega) true⟩
        · intro p u hot low
          rw [chart] at hot
          obtain ⟨hp,hu⟩ := west rank p u hot low
          exact Prod.ext hp hu
        · intro p u hot
          rcases rays.2.2 p u hot with onFront | endpoints
          · exact Or.inl onFront
          · rcases abs_eq_abs.mp endpoints with first | second <;> omega
  have complete : ∀ k, good k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih => exact forward k ih
  constructor
  · intro k
    exact (shell k (ordinary (k:=k) (fun i _ => complete i))).1
  · intro k h wide
    exact ⟨ordinary (k:=k+1) (fun i _ => complete i) k (by omega) wide false,(complete k).1.2 wide⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a194693_R3.H4 := by
  intro joint diamond straight cages
  let run (w s:Finset Edge) (jets : ℕ→Finset Edge) (allowed : Point→Bool) :=
    Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (w,s) fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ jets (n+1)
      let clear (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>allowed p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))
  let room (h:ℕ) (v:Bool) :=
    let m (p:Point) : Point := (p.1,2*(h:ℤ)-p.2)
    let pair (p q : Point) : Finset Edge := {mkEdge p q,mkEdge (m p) (m q)}
    let links n (f:ℕ→Point) := (Finset.range n).biUnion fun i=>pair (f i) (f (i+1))
    let roof (i:ℕ) : Point := (i+1,(i:ℤ)/2)
    let back (i:ℕ) : Point := if v then (1-(i:ℤ)/2,((i:ℤ)+1)/2) else (1-(i:ℤ)%2,i)
    run (links (if v then 2*h-1 else h) back ∪ links (2*h) roof) ∅ (fun t=>
      if 4≤t ∧ t≤2*h ∧ t%2=0 then let p:=roof (t-2); pair p (p+(0,1)) else ∅) (fun _=>true)
  let pulse (d:ℤ) := run (({-1,1}:Finset ℤ).biUnion fun i=>
    {mkEdge (-3,i) (-2,2*i),mkEdge (-3,i) (-2,0),mkEdge (-2,2*i) (-1,i)})
    {((0,-1),(-1,-1)),((0,1),(-1,1))} (fun _=>∅) (fun (x,y)=>decide
    (-4<x-|y| ∧ x+|y|<d-2 ∧ (x,|y|)∉({(-2,0),(-1,0),(-1,1),(0,1)}:Finset Point)))
  
  let B (o:Bool) (h:ℕ) (c:ℤ) t :=
     let P (p:Point) := decide (c=0 ∨ p.1+p.2<c)
     let m (p:Point) := if o then p.swap else (p.1,2*(h:ℤ)-p.2)
     let lip (i:ℕ):Point := if o then (i,h+((i:ℤ)+1)/2) else ((i:ℤ)+1,(i:ℤ)/2)
     let roof := (Finset.range (2*h)).biUnion fun i =>
       let p:=lip i; let q:=lip (i+1); {mkEdge p q,mkEdge (m p) (m q)}
     let back := (Finset.range h).biUnion fun i =>
       let p:Point:=if o then (i,(h:ℤ)-1-i) else (0,2*(i:ℤ)+1)
       {mkEdge p (p+(1,if o then 0 else -1)),mkEdge p (p+(if o then 0 else 1,1))}
     let jets (t:ℕ):Finset Edge :=
       if 3≤t ∧ t≤2*h ∧ t%2=(o.toNat) then
         let p:=lip (if o then t-1 else t-2)
         let q:=p+(if o then 1 else 0,if o then -1 else 1)
         {(p,q),(m p,m q)}
       else ∅
     Nat.rec (motive:=fun _=>Finset Edge × Finset Edge) (back∪roof,∅) (fun n z =>
      let raw := z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun d=>mkEdge e.1 (e.1+d)) ∪ (((jets (n+1)).filter fun e=>P e.1).image fun e=>mkEdge e.1 e.2)
      let clear (g : Finset Edge) e := isDiag e=false ∨ oppDiag e∉g
      let f := raw.filter fun e=>e∉z.1 ∧ clear z.1 e
      let a := f.filter (clear f)
      let tips := (vertices a \ vertices z.1).filter fun p=>P p ∧ (neighbors a p).card=1
      (z.1∪a,tips.biUnion fun p=>(neighbors a p).image fun u=>(p,u))) t
  
  let E:=mkEdge
  let plane:=Nat.rec (motive:=fun _=>Finset Edge) ∅ fun n S=>
   if n=0 then {E 0 (1,0),E 0 (-1,0),E 0 (0,1),E 0 (0,-1)} else
   let r:=(vertices S).biUnion fun p=>let N:=neighbors S p
    if N.card=1 then N.biUnion fun u=>(branchDirs (p-u)).toFinset.image fun v=>E p (p+v) else ∅
   let ok(G:Finset Edge)e:=¬(isDiag e=true∧oppDiag e∈G)
   let f:=r.filter fun e=>e∉S∧ok S e
   S∪f.filter (ok f)
  
  let K(o:Bool)(h:ℕ)(P:Point→Bool)t:=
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
  let cap(c:ℤ)(p:Point):=decide (p.1+p.2<c)
  let S o h c:=K o h (fun p=>c=0 || cap c p)
  have coincide : S=B := by
    funext o h c t
    exact NativeChamberCoordinates.compactBoardAgreement o h c t
  have full (o : Bool) (h t : ℕ) : K o h (fun _=>true) t=B o h 0 t := by
    have mask : (fun p : Point=>((0:ℤ)=0 || cap 0 p))=fun _=>true := by
      funext p
      simp
    rw [←coincide]
    change K o h (fun _=>true) t=K o h (fun p=>((0:ℤ)=0 || cap 0 p)) t
    rw [mask]
  have converted := unpackFixedSnapshots S (cages joint.2)
  rw [coincide] at converted
  unfold OMA.R_oeis_a194693_R3.H4
  intro E0 F V N Z G R west
  have plain (o : Bool) (h t : ℕ) : R o h t=B o h 0 t := by
    rw [←full]
    dsimp only [R,G,F,N,V,E0,K,E]
    congr 1
    · simp
    · funext n z
      have same (cond : Prop) [Decidable cond] (p q x y : Point) :
          (if cond then {mkEdge p q,mkEdge x y} else (∅:Finset Edge)) =
          (((if cond then {(p,q),(x,y)} else (∅:Finset Edge)).filter fun _ => true=true).image fun a=>mkEdge a.1 a.2) := by
        split <;> simp
      let b:ℤ:=o.toNat
      let m (p:Point):=if o then p.swap else (p.1,2*h-p.2)
      let L (i:ℕ):Point:=if o then (i,h+((i:ℤ)+1)/2) else (i+1,(i:ℤ)/2)
      let p:=L (n+1+o.toNat-2)
      let q:=p+(b,1-2*b)
      let step (P:Prop) [Decidable P] (j:Finset Edge):=
        let r:=z.2.biUnion (fun e=>(branchDirs (e.1-e.2)).toFinset.image fun v=>mkEdge e.1 (e.1+v))∪j
        let ok(g:Finset Edge)e:=isDiag e=false∨oppDiag e∉g
        let f:=r.filter fun e=>e∉z.1∧ok z.1 e
        let a:=f.filter (ok f)
        let v:=(vertices a\vertices z.1).filter fun r=>P∧(neighbors a r).card=1
        (z.1∪a,v.biUnion fun r=>(neighbors a r).image fun u=>(r,u))
      have key := same (3≤n+1∧n+1≤2*h∧(n+1)%2=o.toNat) p q (m p) (m q)
      have transfer (P Q:Prop) [ip:Decidable P] [iq:Decidable Q] (agree:P=Q) :
          step P=step Q := by
        subst Q
        cases Subsingleton.elim ip iq
        rfl
      exact (congrArg (step True) key).trans
        (congrFun (transfer True (true=true) (by simp)) _)
  simp_rw [plain] at west ⊢
  apply allScales B plane room pulse _ _ _ diamond straight converted
  · exact NativeChamberCoordinates.straightAgreement
  · intro h d i bound z turn
    obtain ⟨a,b,mem,moved⟩ := lowerRearPreimage h d i bound z turn
    exact ⟨a,b,Finset.mem_union_left _ mem,moved⟩
  · dsimp only
    intro k early
    have shell := joint.1 k (by
      intro j small
      try dsimp only
      intro size o
      change (K o (2^j) (fun _=>true) (2*2^j)).2=∅
      rw [full]
      exact early j small size o)
    refine ⟨shell,?_⟩
    intro wide p u live low
    have pair := west k early wide p u live low
    exact ⟨congrArg Prod.fst pair,congrArg Prod.snd pair⟩


end OMA.R_oeis_a194693_R3_H4_R1

