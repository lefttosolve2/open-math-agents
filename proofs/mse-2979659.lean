import OMAStatements.S_mse_2979659
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2979659.main := by
  have hE : HasSum (fun n : ℕ => 1 / (n.factorial : ℝ)) (Real.exp 1) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
    rw [← Real.exp_eq_exp_ℝ] at h
    simp only [one_pow] at h
    exact h
  have hE1 : HasSum (fun n : ℕ => 1 / ((n + 1).factorial : ℝ)) (Real.exp 1 - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hE
    rw [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one] at h
    exact h
  have hsum := hE.add hE1
  have hfun : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ 2 / ((n + 2).factorial : ℝ))
      = fun n : ℕ => 1 / (n.factorial : ℝ) + 1 / ((n + 1).factorial : ℝ) := by
    funext n
    have hf : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [show n + 2 = n + 1 + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hf1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hf, hf1]
    have h0 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    first
    | (field_simp; ring)
    | (field_simp; done)
  have hval : 2 * Real.exp 1 - ∑ i ∈ Finset.range 2, (i : ℝ) ^ 2 / (i.factorial : ℝ)
      = Real.exp 1 + (Real.exp 1 - 1) := by
    simp [Finset.sum_range_succ] <;> ring
  rw [← hasSum_nat_add_iff' 2, hval, hfun]
  exact hsum
