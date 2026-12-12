import OMAReductions.R_oeis_a194443_R2_H2_R1

-- Credit: @DoyeonKim3604
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a194433.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/263293
-- R is a clipped chamber with the A194433 wall data. B is the actual
-- plus-seeded graph. The initial clippings below leave the full room open.
namespace OMA.R_oeis_a194443_R2_H2_R1_H1_R1
open OMA.S_oeis_a194443

/-- In the last seven ticks the full oblique chamber has no low live tips. -/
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
∀ j:ℕ, 2≤(2:ℕ)^j → ∀ t:ℕ,2*2^j≤t+7 →
 ∀ p u:Point,(p,u)∈(R true (2^j) (fun _=>true) t).2 →
 t<2*2^j ∧ 2*(t:ℤ)<p.1+p.2

/-- A chamber estimate transfers to the middle sector of the plus seed. -/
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
let B:=Nat.rec (motive:=fun _=>Finset Edge) ∅ fun n S=>
 if n=0 then {E 0 (1,0),E 0 (-1,0),E 0 (0,1),E 0 (0,-1)} else
 let r:=(vertices S).biUnion fun p=>let N:=neighbors S p
  if N.card=1 then N.biUnion fun u=>(branchDirs (p-u)).toFinset.image fun v=>E p (p+v) else ∅
 let ok(G:Finset Edge)e:=¬(isDiag e=true∧oppDiag e∈G)
 let f:=r.filter fun e=>e∉S∧ok S e
 S∪f.filter (ok f)
(∀ j:ℕ, 2≤(2:ℕ)^j → ∀ t:ℕ,2*2^j≤t+7 →
 ∀ p u:Point,(p,u)∈(R true (2^j) (fun _=>true) t).2 →
 t<2*2^j ∧ 2*(t:ℤ)<p.1+p.2) →
∀ k t:ℕ, 8≤(2:ℕ)^k → 2*2^k≤t+8 → t+2≤2*2^k →
 ∀ p:Point, (0≤p.1 ∧ 0≤p.2 ∧ p.1≤2*p.2+1 ∧ p.2≤2*p.1+1) →
 (p∈vertices (B t) ∧ p∉vertices (B (t-1)) ∧ (neighbors (B t) p).card=1) → (t:ℤ)+(t:ℤ)/2≤p.1+p.2+3

/-- Each new eligible tip of the narrow seed is a translated new tip of
the plus seed. Its checkerboard color is determined by the clock. -/
def H3 : Prop :=
let E:=mkEdge
let B:=Nat.rec (motive:=fun _=>Finset Edge) ∅ fun n S=>
 if n=0 then {E 0 (1,0),E 0 (-1,0),E 0 (0,1),E 0 (0,-1)} else
 let r:=(vertices S).biUnion fun p=>let N:=neighbors S p
  if N.card=1 then N.biUnion fun u=>(branchDirs (p-u)).toFinset.image fun v=>E p (p+v) else ∅
 let ok(G:Finset Edge)e:=¬(isDiag e=true∧oppDiag e∈G)
 let f:=r.filter fun e=>e∉S∧ok S e
 S∪f.filter (ok f)
∀ t:ℕ, 1≤t → ∀ q:Point,
 q∉vertices (structureAt t) → (neighbors (structureAt (t+1)) q).card=1 →
 q≠0 → q.1≤2*q.2 → q.2≤2*q.1 →
 let p:Point:=(q.1-1,q.2-1)
 (0≤p.1 ∧ 0≤p.2 ∧ p.1≤2*p.2+1 ∧ p.2≤2*p.1+1) ∧
 (p∈vertices (B t) ∧ p∉vertices (B (t-1)) ∧ (neighbors (B t) p).card=1) ∧
 (q.1+q.2)%2=((t:ℤ)+2+(t:ℤ)/2)%2

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a194443_R2_H2_R1.H1 := by
  intro tail plane lift k j hj
  dsimp only
  intro p _ old one nz a b
  let t := 2^(k+4)-j-2
  have big : 8 ≤ (2:ℕ)^(k+3) :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤k+3 by omega)
  have double : (2:ℕ)^(k+4)=2*2^(k+3) := pow_succ' _ _
  have hn : 1 ≤ t := by dsimp [t];omega
  have clock : t+1=2^(k+4)-j-1 := by dsimp [t];omega
  rw [←clock] at one
  obtain ⟨inside,fresh,parity⟩ := lift t hn p old one nz a b
  have bound := plane tail (k+3) t big (by dsimp [t];omega) (by dsimp [t];omega)
    (p.1-1,p.2-1) inside fresh
  dsimp [t] at bound parity
  omega

end OMA.R_oeis_a194443_R2_H2_R1_H1_R1
