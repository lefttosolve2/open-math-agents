import OMAStatements.S_mse_2497775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2497775.main := by
  intro n a h
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range (n + 1), a k / ((k : ℝ) + 1) * y ^ (k + 1)) (∑ k ∈ Finset.range (n + 1), a k * x ^ k) x := by
    intro x
    have h1 : ∀ k ∈ Finset.range (n + 1), HasDerivAt (fun y : ℝ => a k / ((k : ℝ) + 1) * y ^ (k + 1)) (a k * x ^ k) x := by
      intro k _
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 := (hasDerivAt_pow (k + 1) x).const_mul (a k / ((k : ℝ) + 1))
      refine h2.congr_deriv ?_
      rw [Nat.add_sub_cancel]
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff hk]
      ring
    exact HasDerivAt.fun_sum h1
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_zero (f := fun y : ℝ => ∑ k ∈ Finset.range (n + 1), a k / ((k : ℝ) + 1) * y ^ (k + 1)) (f' := fun x : ℝ => ∑ k ∈ Finset.range (n + 1), a k * x ^ k) zero_lt_one (fun x _ => (hd x).continuousAt.continuousWithinAt) (by simp [h]) (fun x _ => hd x)
  exact ⟨c, hc⟩
