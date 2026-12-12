import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Side 52. After rotating columns, pack all rows containing two or three marks. The remaining rows fit one by one.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Finset OMA.S_mo_271115

def H1 : Prop := let scale (h:ℕ) : ℕ×ℕ :=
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
  ∀ (n : ℕ) [NeZero n], n < N → 52 < n → ¬n.Prime → n ≠ 55 → n ≠ 57 → n ≠ 58 →
  ∀ S : Finset (Cell n), S.card=n →
    (∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) →
    let score (v : Shifts n) (d : Fin n) : ℕ := ∑p∈S, 2^(n*(p.2+d).val+(p.1+v p.2).val)
    (∀ c z : Fin n, score 0 0 ≤ score (Function.update 0 c z) 0) →
    (∀ d : Fin n, score 0 0 ≤ score 0 d) →
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p∈S ∧ (shiftRows h (shiftColumns v p)).2=j

/-- The vertical move produces one of the stated pair and triple counts. -/
def H2 : Prop :=
  ∀ A : Fin 52 → Finset (Fin 52), (∑ i, (A i).card) = 52 →
    (∀ i, (A i).Nonempty → 2 ≤ (A i).card) →
    let row := fun (v : Fin 52 → Fin 52) (y : Fin 52) => univ.filter (fun i => y-v i ∈ A i)
    let ready := fun (r : List ℕ) =>
      (∀ k∈r, k=2 ∨ k=3) ∧ ((r.count 3≤7 ∧ r.count 2+2*r.count 3≤17) ∨ (1≤r.count 3 ∧ r.count 3≤4 ∧ r.count 2+2*r.count 3≤18) ∨ (r.count 3=8 ∧ r.count 2=0))
    ∃ v : Fin 52 → Fin 52, ∃ r : List ℕ,
      r.Perm ((univ.filter (fun y => 2≤(row v y).card)).toList.map (fun y => (row v y).card)) ∧ ready r

/-- Place every family of pair and triple rows bounded by the vertical step. -/
def H3 : Prop :=
  ∀ (R : Fin 52 → Finset (Fin 52)) (s : Finset (Fin 52)) (r : List ℕ),
    r.Perm (s.toList.map (fun i => (R i).card)) →
    let ready := fun (r : List ℕ) =>
      (∀ k∈r, k=2 ∨ k=3) ∧ ((r.count 3≤7 ∧ r.count 2+2*r.count 3≤17) ∨ (1≤r.count 3 ∧ r.count 3≤4 ∧ r.count 2+2*r.count 3≤18) ∨ (r.count 3=8 ∧ r.count 2=0))
    ready r → ∃ h : Fin 52 → Fin 52, ∀ i∈s, ∀ j∈s, i≠j →
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
               ((R j).map (Equiv.addRight (h j)).toEmbedding)

theorem main : H1 → H2 → H3 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro later vertical horizontal n inst upper lower composite e55 e57 e58 S size paired
  by_cases after : 52 < n
  · exact later n upper after composite e55 e57 e58 S size paired
  have side : n = 52 := by omega
  subst n
  intro _ _ _
  apply OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1.Bridge.core _ S size paired
  intro A mass two
  obtain ⟨v,r,order,ok⟩:=vertical A mass two
  let row:=fun y : Fin 52 => univ.filter (fun i=> y-v i∈A i)
  let ids:=univ.filter (fun y=>2≤(row y).card)
  obtain ⟨h,dis⟩:=horizontal row ids r order ok
  exact ⟨v,h,dis⟩
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
