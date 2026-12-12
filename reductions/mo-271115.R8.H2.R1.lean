import OMAReductions.R_mo_271115_R8
import Mathlib

/-! Independent shifts of columns determine a distribution on row shapes.
The two bounds below give a row charge with enough space for the horizontal shifts.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H2_R1
open Finset OMA.S_mo_271115
open scoped Classical

/-- A uniform row charge satisfying the four size bounds, the mean bound, and the
disjoint-translate bound gives a transversal from the displayed numerical cutoff onward. -/
def H1 : Prop := ∀fee:∀n:ℕ,[NeZero n]→Finset (Fin n)→ℝ,
  (∀(n:ℕ)[NeZero n], let f:=fee n
   ∀ S : Finset (Fin n),
    (S.card≤1 → f S=0) ∧ (S.card=2 → 2≤f S ∧ f S≤3) ∧
    (S.card=3 → 4≤f S ∧ f S≤7) ∧ (4≤S.card → f S=(S.card:ℝ)^2-S.card+1)) →
  (∀(n:ℕ)[NeZero n], let f:=fee n
   ∀p:Fin n→ℝ,(∀i,0≤p i ∧ p i≤1) → (∑i,p i)=1 →
    (∑S:Finset (Fin n),f S*(∏i,if i∈S then p i else 1-p i)) ≤ 199/200) →
  (∀(n:ℕ)[NeZero n], let f:=fee n
   ∀S:Finset (Fin n),2≤S.card → S.card≤64 → ∃P:Finset (Fin n),
    (∀x∈P,∀y∈P,∀a∈S,∀b∈S,x+a=y+b → x=y) ∧ (n:ℝ)≤f S*P.card) →
  let scale (h:ℕ) : ℕ×ℕ :=
    let d:=h-1
    let radius:=2^26*(d+1)^2
    let types:=2^(d+1)+1
    let K:=(2^25*types)^64
    let b:=(4*64^2+4)*K+1
    let B:=8*b
    let it:=32*B^2*(64+3)
    let H:=b*2^it
    let M:=40*B*2^it*H
    let P:=1+8*66^2*H+16*(B*(it+1))*(B+4*(64+1)*M)*(66+8*66^2)*M^2
    let u:=65536*K
    let e:=8*u
    let onset:=(4*H+M)+64*P+(6*(524288*K)^4+524288*K+4*K+1)+1
    let W:=(2*(radius+2)+1)^d
    let Z:=(2*(2*(radius+2))+1)^d
    let C:=1000*((8+8*(d+1)^2)+1)
    let F:=1+(256*types*W^2*C*e*u^2+1)+Z*C*b^2+C*P^2
    (2*(F+1),max onset (16*(4*(64*W*e)^2)^2+1))
  let cut:ℕ→ℕ:=Nat.rec 1 (fun _ h=>max (h+1) ((scale h).1+1))
  let bands:ℕ:=10^22+1
  let N:=max (max (cut bands) ((Finset.range bands).sup (fun j=>
    max (scale (cut j)).2 (scale (cut j)).1))) 1
  ∀n≥N,hasColumnTransversal n

/-- The expected charge for any column distribution of mass one is at most 199/200. -/
def H2 : Prop := ∀(n:ℕ)[NeZero n],
  let o:=fun (S:Finset (Fin n)) (k:ℕ) => ∃x∈S,∃y∈S,addOrderOf (x-y)=k
  let c:=fun (S:Finset (Fin n)) (k:ℕ) => ∀x∈S,∀y∈S,k•(x-y)=0
  let ap:=fun (S:Finset (Fin n)) => ∃x∈S,∃y∈S,∃z∈S,x≠z ∧ x+z=y+y
  let f:=fun (S:Finset (Fin n)) => let q:=S.sup (fun x=>S.sup (fun y=>addOrderOf (y-x)))
    if S.card=2 then (q:ℝ)/((q/2:ℕ):ℝ)
    else if S.card=3 ∧ ((∃z d:Fin n,addOrderOf d=15 ∧ S={z,z+d,z+3•d}) ∨ (c S 10 ∧ o S 5)) then 5
    else if S.card=3 then (if c S 7 ∧ ¬ap S then 7 else if c S 11 ∧ ¬ap S then 11/2 else if o S 2 ∧ o S 3 then 6 else 19/4)
    else if S.card≤1 then 0 else (S.card:ℝ)^2-S.card+1
  ∀p:Fin n→ℝ,(∀i,0≤p i ∧ p i≤1) → (∑i,p i)=1 →
    (∑S:Finset (Fin n),f S*(∏i,if i∈S then p i else 1-p i)) ≤ 199/200

/-- Each row charge respects the size bounds and gives sufficiently many disjoint translates. -/
def H3 : Prop := ∀(n:ℕ)[NeZero n],
  let o:=fun (S:Finset (Fin n)) (k:ℕ) => ∃x∈S,∃y∈S,addOrderOf (x-y)=k
  let c:=fun (S:Finset (Fin n)) (k:ℕ) => ∀x∈S,∀y∈S,k•(x-y)=0
  let ap:=fun (S:Finset (Fin n)) => ∃x∈S,∃y∈S,∃z∈S,x≠z ∧ x+z=y+y
  let f:=fun (S:Finset (Fin n)) => let q:=S.sup (fun x=>S.sup (fun y=>addOrderOf (y-x)))
    if S.card=2 then (q:ℝ)/((q/2:ℕ):ℝ)
    else if S.card=3 ∧ ((∃z d:Fin n,addOrderOf d=15 ∧ S={z,z+d,z+3•d}) ∨ (c S 10 ∧ o S 5)) then 5
    else if S.card=3 then (if c S 7 ∧ ¬ap S then 7 else if c S 11 ∧ ¬ap S then 11/2 else if o S 2 ∧ o S 3 then 6 else 19/4)
    else if S.card≤1 then 0 else (S.card:ℝ)^2-S.card+1
  (∀ S : Finset (Fin n),
    (S.card≤1 → f S=0) ∧ (S.card=2 → 2≤f S ∧ f S≤3) ∧
    (S.card=3 → 4≤f S ∧ f S≤7) ∧ (4≤S.card → f S=(S.card:ℝ)^2-S.card+1)) ∧ (∀S:Finset (Fin n),2≤S.card → S.card≤64 → ∃P:Finset (Fin n),
    (∀x∈P,∀y∈P,∀a∈S,∀b∈S,x+a=y+b → x=y) ∧ (n:ℝ)≤f S*P.card)

theorem main : H1 → H2 → H3 → OMA.R_mo_271115_R8.H2 := by
  classical
  intro place mean geometry
  let fee (n:ℕ) [NeZero n] : Finset (Fin n)→ℝ :=
    let o:=fun (S:Finset (Fin n)) (k:ℕ) => ∃x∈S,∃y∈S,addOrderOf (x-y)=k
    let c:=fun (S:Finset (Fin n)) (k:ℕ) => ∀x∈S,∀y∈S,k•(x-y)=0
    let ap:=fun (S:Finset (Fin n)) => ∃x∈S,∃y∈S,∃z∈S,x≠z ∧ x+z=y+y
    let f:=fun (S:Finset (Fin n)) => let q:=S.sup (fun x=>S.sup (fun y=>addOrderOf (y-x)))
      if S.card=2 then (q:ℝ)/((q/2:ℕ):ℝ)
      else if S.card=3 ∧ ((∃z d:Fin n,addOrderOf d=15 ∧ S={z,z+d,z+3•d}) ∨ (c S 10 ∧ o S 5)) then 5
      else if S.card=3 then (if c S 7 ∧ ¬ap S then 7 else if c S 11 ∧ ¬ap S then 11/2 else if o S 2 ∧ o S 3 then 6 else 19/4)
      else if S.card≤1 then 0 else (S.card:ℝ)^2-S.card+1
    f
  apply place fee
  · intro n inst
    exact (geometry n).1
  · exact mean
  · intro n inst
    exact (geometry n).2
end OMA.R_mo_271115_R8_H2_R1
