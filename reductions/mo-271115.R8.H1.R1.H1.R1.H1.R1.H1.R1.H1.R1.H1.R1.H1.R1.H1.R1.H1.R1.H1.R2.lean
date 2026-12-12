import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Separate sides with a vertical placement into rows of size at most four.
A single horizontal packing lemma works at every side length.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
open Finset OMA.S_mo_271115

/-- Only sides where some column arrangement resists the three bounds remain. -/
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
  ∀ (n : ℕ) [NeZero n], n < N → 60 < n → ¬n.Prime → (¬ (∀ A : Fin n → Finset (Fin n), (∑ i, (A i).card) = n →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin n → Fin n, ∃ r : List ℕ,
    (let load := fun y : Fin n => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ n + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 8 ∧
    3 * r.count 2 + 2 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 1)) →
  ∀ S : Finset (Cell n), S.card=n →
    (∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) →
    let score (v : Shifts n) (d : Fin n) : ℕ := ∑p∈S, 2^(n*(p.2+d).val+(p.1+v p.2).val)
    (∀ c z : Fin n, score 0 0 ≤ score (Function.update 0 c z) 0) →
    (∀ d : Fin n, score 0 0 ≤ score 0 d) →
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p∈S ∧ (shiftRows h (shiftColumns v p)).2=j

/-- Vertical placements at side 56. -/
def H2 : Prop := ∀ A : Fin 56 → Finset (Fin 56), (∑ i, (A i).card) = 56 →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin 56 → Fin 56, ∃ r : List ℕ,
    (let load := fun y : Fin 56 => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ 56 + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ 56 + 8 ∧
    3 * r.count 2 + 2 * (3 * r.count 3 + 4 * r.count 4) ≤ 56 + 1

/-- A uniform horizontal packing result. -/
def H3 : Prop := ∀ (n : ℕ) [NeZero n] (R : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (r : List ℕ),
  r.Perm (s.toList.map (fun i => (R i).card)) → (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) →
  16 * r.count 4 ≤ n + 15 →
  3 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 8 →
  3 * r.count 2 + 2 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 1 →
  ∃ h : Fin n → Fin n, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
      ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- Vertical placements at side 60. -/
def H4 : Prop := ∀ A : Fin 60 → Finset (Fin 60), (∑ i, (A i).card) = 60 →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin 60 → Fin 60, ∃ r : List ℕ,
    (let load := fun y : Fin 60 => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ 60 + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ 60 + 8 ∧
    3 * r.count 2 + 2 * (3 * r.count 3 + 4 * r.count 4) ≤ 60 + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro later first horizontal second n inst upper lower composite e55 e57 e58 S size paired
  by_cases vertical : ∀ A : Fin n → Finset (Fin n), (∑ i, (A i).card) = n →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin n → Fin n, ∃ r : List ℕ,
    (let load := fun y : Fin n => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ n + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 8 ∧
    3 * r.count 2 + 2 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 1
  · intro _ _ _
    apply OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1.Bridge.core _ S size paired
    intro A mass two
    obtain ⟨v, r, order, types, q, t, p⟩ := vertical A mass two
    let row := fun y : Fin n => univ.filter (fun i => y - v i ∈ A i)
    let ids := univ.filter (fun y => 2 ≤ (row y).card)
    obtain ⟨h, apart⟩ := horizontal n row ids r order types q t p
    exact ⟨v, h, apart⟩
  by_cases after : 60 < n
  · exact later n upper after composite vertical S size paired
  have e59 : n ≠ 59 := by
    rintro rfl
    exact composite (by decide)
  have sides : n = 56 ∨ n = 60 := by omega
  rcases sides with rfl|rfl
  · exact (vertical first).elim
  · exact (vertical second).elim
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
