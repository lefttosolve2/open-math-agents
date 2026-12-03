import OMAStatements.S_mo_197878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr h2r
  refine ⟨fun x hx => ?_, fun y hy hball => ?_⟩
  · refine ⟨min (max x r) (L - r), ?_, ?_, ?_⟩
    · constructor <;> simp only [le_min_iff, min_le_iff, le_max_iff, max_le_iff] <;>
        rcases hx with ⟨hx0, hxL⟩ <;> linarith
    · intro z hz
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
      have hlo : r ≤ min (max x r) (L - r) := le_min (le_max_right x r) (by linarith)
      have hhi : min (max x r) (L - r) ≤ L - r := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    · rw [Real.dist_eq, abs_le]
      rcases hx with ⟨hx0, hxL⟩
      by_cases h1 : x ≤ r
      · have hmin : min (max x r) (L - r) = r := by
          rw [max_eq_right h1, min_eq_left (by linarith)]
        rw [hmin]
        exact ⟨by linarith, by linarith⟩
      · by_cases h2 : x ≤ L - r
        · have hmin : min (max x r) (L - r) = x := by
            rw [max_eq_left (le_of_not_ge h1), min_eq_left h2]
          rw [hmin]
          exact ⟨by linarith, by linarith⟩
        · have hmin : min (max x r) (L - r) = L - r := by
            rw [max_eq_left (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]
          rw [hmin]
          exact ⟨by linarith, by linarith⟩
  · have hmem : y - r ∈ Metric.closedBall y r := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      have : y - r - y = -r := by ring
      rw [this, abs_neg, abs_of_nonneg hr]
    have h0 : 0 ≤ y - r := (hball hmem).1
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hy.1]
    linarith
