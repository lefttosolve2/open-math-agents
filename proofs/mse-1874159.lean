import OMAStatements.S_mse_1874159
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1874159.main := by
  intro n a h
  set F : ℝ → ℝ := fun x => ∑ i ∈ Finset.range (n + 1), a i / (i + 1) * x ^ (i + 1) with hF
  have hd : ∀ x, HasDerivAt F (∑ i ∈ Finset.range (n + 1), a i * x ^ i) x := by
    intro x
    have hs := HasDerivAt.fun_sum (u := Finset.range (n + 1)) (A := fun i y => a i / (i + 1) * y ^ (i + 1)) (fun i _ => (hasDerivAt_pow (i + 1) x).const_mul (a i / (i + 1)))
    refine hs.congr_deriv ?_
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, div_mul_cancel₀ (a i) hi]
  have hcont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have h0 : F 0 = 0 := by simp [hF]
  have h1 : F 1 = 0 := by
    simp only [hF, one_pow, mul_one]
    exact h
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_zero zero_lt_one hcont.continuousOn (h0.trans h1.symm) (fun x _ => hd x)
  exact ⟨c, hc, hc'⟩
