import OMAReductions.R_opg_sets_with_distinct_subset_sums_R3
import Mathlib

-- READY step opg-sets-with-distinct-subset-sums.R3.H1 | PR 117179 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_opg_sets_with_distinct_subset_sums_R3.H1 := by
  rintro ⟨C, h⟩
  refine ⟨(C : ℝ), fun n S hS hd => ?_⟩
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have := hS hx
      simp at this
    subst this
    simp
  · have h1 := h n S hn hS hd
    have h1r : (2 : ℝ) ^ S.card ≤ 2 ^ C * (n : ℝ) := by exact_mod_cast h1
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 := Real.log_le_log (by positivity) h1r
    rw [Real.log_mul (by positivity) hnr.ne', Real.log_pow, Real.log_pow] at h2
    rw [div_add' _ _ _ hl2.ne', le_div_iff₀ hl2]
    linarith
