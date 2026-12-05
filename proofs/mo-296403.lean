import OMAStatements.S_mo_296403
import Mathlib

private lemma errBound (p c : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    min p (1-p) ≤ p*|1-c|+(1-p)*|c| := by
  have hs : 1 ≤ |1-c| + |c| := by linarith [le_abs_self (1-c), le_abs_self c]
  have hm : 0 ≤ min p (1-p) := le_min hp (sub_nonneg.mpr hq)
  calc
    min p (1-p) ≤ min p (1-p) * (|1-c| + |c|) := by simpa using mul_le_mul_of_nonneg_left hs hm
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)) (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp hq
  refine ⟨fun c => errBound p c hp hq, ?_⟩
  rcases le_total p (1-p) with h | h
  · exact ⟨0, by simp [min_eq_left h]⟩
  · exact ⟨1, by simp [min_eq_right h]⟩
