import OMAStatements.S_mo_252483
import Mathlib

/-!
The prefactor is positive. The left exponential is at most one since the integral of a square
is nonnegative. The theta series over the integers is summable (comparison with a geometric
series) with nonnegative terms, so it is at least its terms at 0 and 1, i.e. 1 + exp(-1/(4t)) > 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_252483.main := by
  intro t ht v
  unfold OMA.S_mo_252483.circleDiagonal
  have hN : Summable (fun n : ℕ => Real.exp (-((n : ℝ) ^ 2) / (4 * t))) := by
    have hc : -(1 / (4 * t)) < 0 := by
      have : 0 < 1 / (4 * t) := by positivity
      linarith
    exact (Real.summable_exp_nat_mul_of_ge hc (f := fun n : ℕ => (n : ℝ) ^ 2)
      (fun i => by exact_mod_cast Nat.le_self_pow two_ne_zero i)).congr
      (fun n => by congr 1; ring)
  have hZ : Summable (fun k : ℤ => Real.exp (-((k : ℝ) ^ 2) / (4 * t))) := by
    apply Summable.of_nat_of_neg
    · simpa only [Int.cast_natCast] using hN
    · simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hN
  have hs := hZ.sum_le_tsum {0, 1} (fun i _ => (Real.exp_pos _).le)
  rw [Finset.sum_pair (by norm_num)] at hs
  have h0 : Real.exp (-(((0 : ℤ) : ℝ) ^ 2) / (4 * t)) = 1 := by simp
  have hp := Real.exp_pos (-(((1 : ℤ) : ℝ) ^ 2) / (4 * t))
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, (v s) ^ 2 :=
    intervalIntegral.integral_nonneg ht.le (fun s _ => sq_nonneg _)
  have hL : Real.exp (-(∫ s in (0 : ℝ)..t, (v s) ^ 2) / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith)
    (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
