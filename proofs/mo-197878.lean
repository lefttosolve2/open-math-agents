import OMAStatements.S_mo_197878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr hL
  constructor
  · intro x hx
    rw [Set.mem_Icc] at hx
    refine ⟨max r (min x (L - r)), ?_, ?_, ?_⟩
    · rw [Set.mem_Icc]
      exact ⟨le_trans hr (le_max_left _ _),
        max_le (by linarith) (le_trans (min_le_right _ _) (by linarith))⟩
    · rw [Real.closedBall_eq_Icc]
      apply Set.Icc_subset_Icc
      · have := le_max_left r (min x (L - r))
        linarith
      · have : max r (min x (L - r)) ≤ L - r := max_le (by linarith) (min_le_right _ _)
        linarith
    · rw [Real.dist_eq, abs_le]
      constructor
      · have : max r (min x (L - r)) ≤ x + r :=
          max_le (by linarith) (le_trans (min_le_left _ _) (by linarith))
        linarith
      · have h1 : min x (L - r) ≤ max r (min x (L - r)) := le_max_right _ _
        have h2 : x - r ≤ min x (L - r) := le_min (by linarith) (by linarith)
        linarith
  · intro y hy hsub
    rw [Real.closedBall_eq_Icc] at hsub
    rw [Set.mem_Icc] at hy
    have hmem : y - r ∈ Set.Icc (y - r) (y + r) := ⟨le_refl _, by linarith⟩
    have := (hsub hmem).1
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hy.1]
    linarith
