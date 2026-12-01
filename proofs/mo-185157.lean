import OMAStatements.S_mo_185157
import Mathlib

/-!
Disproof. Two independent fair bits `X₁, X₂ ∈ {0, 1}` each have modal probability `1/2`, but
`P(X₁ + X₂ = 1) = 1/2 > 1/4 = (1/2) * (1/2)`.
-/

namespace OMA.P185157
open OMA.S_mo_185157

noncomputable def w : Fin 2 → Bool → ℝ := fun _ _ => 1 / 2
def X : Fin 2 → Bool → ℤ := fun _ b => if b then 1 else 0

lemma atom (i : Fin 2) (z : ℤ) : atomMass (w i) (X i) z =
    (if (0 : ℤ) = z then 1 / 2 else 0) + (if (1 : ℤ) = z then 1 / 2 else 0) := by
  simp [atomMass, w, X, add_comm]

lemma modal (i : Fin 2) : IsModal (w i) (X i) (1 / 2) := by
  refine ⟨fun z => ?_, ⟨0, ?_⟩⟩
  · rw [atom]
    by_cases h0 : (0 : ℤ) = z <;> by_cases h1 : (1 : ℤ) = z
    · omega
    all_goals simp [h0, h1]
  · rw [atom]; norm_num

lemma sum_one : sumMass w X 1 = 1 / 2 := by
  unfold sumMass
  rw [Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 => Bool) _
    (fun q => if X 0 q.1 + X 1 q.2 = 1 then w 0 q.1 * w 1 q.2 else 0)
    (by intro f; simp [Fin.sum_univ_two, Fin.prod_univ_two])]
  simp [Fintype.sum_prod_type, w, X]
  norm_num

end OMA.P185157

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185157.main) := by
  intro h
  have := h 2 Bool OMA.P185157.w OMA.P185157.X (fun _ => 1 / 2)
    (fun i => ⟨fun _ => by norm_num [OMA.P185157.w], by simp [OMA.P185157.w]⟩)
    OMA.P185157.modal 1
  rw [OMA.P185157.sum_one, Fin.prod_univ_two] at this
  norm_num at this
