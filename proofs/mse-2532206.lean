import OMAStatements.S_mse_2532206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2532206.main := by
  intro n
  have key : ∀ r ∈ Finset.Icc 1 n, Real.cot ((r : ℝ) * Real.pi / ((n : ℝ) + 1)) + Real.cot (((n + 1 - r : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) = 0 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hc : ((n + 1 - r : ℕ) : ℝ) = (n : ℝ) + 1 - r := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have ht : ((n + 1 - r : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) = Real.pi - (r : ℝ) * Real.pi / ((n : ℝ) + 1) := by
      rw [hc, eq_sub_iff_add_eq, ← add_div, div_eq_iff hn]
      ring
    rw [ht, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, add_neg_cancel]
  refine Finset.sum_involution (fun r _ => n + 1 - r) (fun r hr => key r hr) (fun r hr hne => ?_) (fun r hr => ?_) (fun r hr => ?_)
  · show n + 1 - r ≠ r
    intro heq
    apply hne
    have h := key r hr
    rw [heq] at h
    linarith
  · show n + 1 - r ∈ Finset.Icc 1 n
    rw [Finset.mem_Icc] at hr ⊢
    omega
  · show n + 1 - (n + 1 - r) = r
    rw [Finset.mem_Icc] at hr
    omega
