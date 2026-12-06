import OMAStatements.S_mse_2104389
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2104389.main := by
  constructor
  · have h0 : Filter.Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.const_add (1 : ℝ)
    have h1 := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h0
    rw [Real.log_one] at h1
    exact h1
  · intro hs
    have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, Real.log (1 + 1 / (i : ℝ)) = Real.log N := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h
          simp
        · have hN : (0 : ℝ) < N := Nat.cast_pos.mpr h
          rw [← Real.log_mul hN.ne' (show (1 + 1 / (N : ℝ)) ≠ 0 by positivity)]
          congr 1
          push_cast
          rw [mul_add, mul_one, mul_one_div_cancel hN.ne']
    have h1 := hs.hasSum.tendsto_sum_nat
    simp only [hpart] at h1
    exact not_tendsto_atTop_of_tendsto_nhds h1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
