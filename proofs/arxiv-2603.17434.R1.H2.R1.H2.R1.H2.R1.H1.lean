import OMAReductions.R_arxiv_2603_17434_R1_H2_R1_H2_R1_H2_R1

/-!
# An invariant and growth estimate for the integral Chebyshev S recurrence

Credit: @tyagishubham177
Reference for the collision problem: https://arxiv.org/abs/2603.17434
-/

open Polynomial.Chebyshev

theorem OMA.solution : OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x hx m
  let U := fun j : ℤ => (S ℤ j).eval x
  have recU (j : ℤ) : U (j + 2) = x * U (j + 1) - U j := by
    simpa only [U, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      using congrArg (Polynomial.eval x) (S_add_two ℤ j)
  change 1 ≤ U m ∧ U m < U ((m : ℤ) + 1) ∧
    x + (m : ℤ) ≤ U ((m : ℤ) + 1) ∧ (2 ≤ m → x < U m) ∧
    U m ^ 2 + U ((m : ℤ) + 1) ^ 2 - x * U m * U ((m : ℤ) + 1) = 1
  induction m with
  | zero =>
    have h0 : U 0 = 1 := by simp [U]
    have h1 : U 1 = x := by simp [U]
    simp only [Nat.cast_zero, zero_add, add_zero, h0, h1]
    exact ⟨le_rfl, by omega, le_rfl, by omega, by ring⟩
  | succ m ih =>
    obtain ⟨ha, hab, hb, _, norm⟩ := ih
    have hbc : U ((m : ℤ) + 1) < x * U ((m : ℤ) + 1) - U m := by
      have hpos : 0 ≤ U ((m : ℤ) + 1) := by omega
      linarith only [mul_le_mul_of_nonneg_right hx hpos, hpos, hab]
    rw [Nat.cast_succ, show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring, recU]
    refine ⟨by omega, hbc, by omega, by omega, ?_⟩
    linear_combination norm
