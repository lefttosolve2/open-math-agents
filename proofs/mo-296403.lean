import OMAStatements.S_mo_296403

namespace OMA.P_mo_296403

open OMA.S_mo_296403

theorem solution : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    (∀ c : ℝ, min p (1-p) ≤ p*|1-c|+(1-p)*|c|) ∧
    (∃ c : ℝ, p*|1-c|+(1-p)*|c| = min p (1-p)) := by
  intro p hp0 hp1
  constructor
  · intro c
    have htri : (1 : ℝ) ≤ |1 - c| + |c| := by
      have := abs_add_le (1 - c) c
      simpa using this
    have hmin1 : min p (1 - p) ≤ p := min_le_left _ _
    have hmin2 : min p (1 - p) ≤ 1 - p := min_le_right _ _
    have h1 : min p (1 - p) * |1 - c| ≤ p * |1 - c| :=
      mul_le_mul_of_nonneg_right hmin1 (abs_nonneg _)
    have h2 : min p (1 - p) * |c| ≤ (1 - p) * |c| :=
      mul_le_mul_of_nonneg_right hmin2 (abs_nonneg _)
    have hmin0 : 0 ≤ min p (1 - p) := le_min hp0 (by linarith)
    nlinarith
  · by_cases h : p ≤ 1 - p
    · refine ⟨0, ?_⟩
      rw [min_eq_left h]
      norm_num
    · refine ⟨1, ?_⟩
      rw [min_eq_right (le_of_not_ge h)]
      norm_num

end OMA.P_mo_296403

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := OMA.P_mo_296403.solution
