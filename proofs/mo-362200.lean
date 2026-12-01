import OMAStatements.S_mo_362200
import Mathlib

/-! Disproof. Take `E = ℝ`, `v = 1`, `r = 1`, `μ = dirac 0` and the constant function `f = -1`.
All hypotheses hold (every function is a.e. constant for a Dirac measure, and `C = 0` works in the
Lipschitz bound). Both seminorms vanish, since all differences and all derivatives of `f` are `0`,
so the claimed identity reads `|-1| + 0 = 0 + (-1)`, i.e. `1 = -1`. -/

open MeasureTheory OMA.S_mo_362200 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362200.main) := by
  intro h
  have key := h ℝ (fun _ => 1) 1 (Measure.dirac 0) (fun _ => (-1 : ℝ))
    continuous_const ⟨1, one_pos, fun _ => le_rfl⟩ one_pos le_rfl
    ((integrable_const _).congr (ae_eq_dirac _).symm)
    (integrable_const _) (differentiable_const _)
    ⟨0, le_rfl, fun x y => by simp⟩
  have hL : lipSeminorm (weightedDistance (fun _ : ℝ => (1 : ℝ)) 1) (fun _ => (-1 : ℝ)) = 0 := by
    unfold lipSeminorm
    have : {s : ℝ | ∃ x y : ℝ, x ≠ y ∧
        s = |(-1 : ℝ) - -1| / weightedDistance (fun _ : ℝ => (1 : ℝ)) 1 x y} = {0} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, sub_self, abs_zero, zero_div]
      constructor
      · rintro ⟨x, y, -, rfl⟩; rfl
      · rintro rfl; exact ⟨0, 1, zero_ne_one, rfl⟩
    rw [this, csSup_singleton]
  have hD : derivSeminorm (fun _ : ℝ => (1 : ℝ)) 1 (fun _ => (-1 : ℝ)) = 0 := by
    unfold derivSeminorm
    have : {s : ℝ | ∃ x : ℝ,
        s = ‖fderiv ℝ (fun _ : ℝ => (-1 : ℝ)) x‖ / ((fun _ : ℝ => (1 : ℝ)) x) ^ (1 : ℝ)} = {0} := by
      ext s
      simp [fderiv_const_apply]
    rw [this, csSup_singleton]
  rw [hL, hD] at key
  simp at key
  norm_num at key
