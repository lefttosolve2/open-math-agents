import OMAStatements.S_mo_362200
import Mathlib

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362200.main) := by
  intro h
  have key := h ℝ (fun _ : ℝ => (1:ℝ)) 1 (Measure.dirac (0:ℝ)) (fun _ : ℝ => (-1:ℝ))
    continuous_const ⟨1, one_pos, fun _ => le_rfl⟩ one_pos le_rfl
    (integrable_dirac enorm_lt_top) (integrable_const _) (differentiable_const (E := ℝ) (-1:ℝ))
    ⟨0, le_rfl, fun x y => by simp⟩
  have h1 : OMA.S_mo_362200.lipSeminorm (OMA.S_mo_362200.weightedDistance (fun _ : ℝ => (1:ℝ)) 1)
      (fun _ : ℝ => (-1:ℝ)) = 0 := by
    unfold OMA.S_mo_362200.lipSeminorm
    have : {s : ℝ | ∃ x y : ℝ, x ≠ y ∧ s = |(-1:ℝ) - -1| /
        OMA.S_mo_362200.weightedDistance (fun _ : ℝ => (1:ℝ)) 1 x y} = {0} := by
      ext s; simp only [sub_self, abs_zero, zero_div, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, y, -, rfl⟩; rfl
      · rintro rfl; exact ⟨0, 1, zero_ne_one, rfl⟩
    rw [this, csSup_singleton]
  have h2 : OMA.S_mo_362200.derivSeminorm (fun _ : ℝ => (1:ℝ)) 1 (fun _ : ℝ => (-1:ℝ)) = 0 := by
    unfold OMA.S_mo_362200.derivSeminorm
    have : {s : ℝ | ∃ x : ℝ, s = ‖fderiv ℝ (fun _ : ℝ => (-1:ℝ)) x‖ / (1:ℝ) ^ (1:ℝ)} = {0} := by
      ext s; simp
    rw [this, csSup_singleton]
  rw [h1, h2] at key
  simp at key
  norm_num at key
