import OMAStatements.S_mo_197878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr hL
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Set.mem_Icc.mp hx with ⟨hx0, hxL⟩
    by_cases h1 : x ≤ r
    · refine ⟨r, Set.mem_Icc.mpr ⟨hr, by linarith⟩, ?_, ?_⟩
      · rw [Real.closedBall_eq_Icc]
        exact Set.Icc_subset_Icc (by linarith) (by linarith)
      · rw [Real.dist_eq, abs_le]
        constructor <;> linarith
    · by_cases h2 : L - r ≤ x
      · refine ⟨L - r, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · rw [Real.closedBall_eq_Icc]
          exact Set.Icc_subset_Icc (by linarith) (by linarith)
        · rw [Real.dist_eq, abs_le]
          constructor <;> linarith
      · refine ⟨x, hx, ?_, ?_⟩
        · rw [Real.closedBall_eq_Icc]
          exact Set.Icc_subset_Icc (by linarith) (by linarith)
        · rw [dist_self]
          exact hr
  · intro y hy hsub
    have hmem : y - r ∈ Metric.closedBall y r := by
      rw [Real.closedBall_eq_Icc]
      exact Set.left_mem_Icc.mpr (by linarith)
    have h0 : (0 : ℝ) ≤ y - r := (Set.mem_Icc.mp (hsub hmem)).1
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
    linarith
