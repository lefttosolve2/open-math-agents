import OMAStatements.S_oeis_a000274
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_oeis_a000274.main := by
  have fd (n : ℕ) : ⌊(n.factorial : ℝ) / Real.exp 1⌋ = (numDerangements n : ℤ) - if Even n then 1 else 0 := by
    have hne : (0 : ℝ) ≠ -1 := by norm_num
    obtain ⟨t, ht, rem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hne Real.contDiff_exp.contDiffOn
    rw [Set.uIoo_of_ge (by norm_num : (-1 : ℝ) ≤ 0)] at ht
    have hd (k : ℕ) : iteratedDerivWithin k Real.exp (Set.uIcc 0 (-1)) 0 = 1 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) Real.contDiff_exp.contDiffAt Set.left_mem_uIcc,
        iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
    have hp : taylorWithinEval Real.exp n (Set.uIcc 0 (-1)) 0 (-1) = (numDerangements n : ℝ) / n.factorial := by
      rw [taylor_within_apply, ← Int.cast_natCast, numDerangements_sum]; push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h := Finset.mem_range_succ_iff.mp hk
      simp only [hd, smul_eq_mul, mul_one, sub_zero]
      rw [Nat.ascFactorial_eq_div, add_tsub_cancel_of_le h]; push_cast [Nat.factorial_dvd_factorial h]; field
    rw [hp, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, sub_zero] at rem
    let err : ℝ := Real.exp t * ((n.factorial : ℝ) / (n + 1).factorial)
    have hpos : 0 < err := by dsimp [err]; positivity
    have hsm : err < 1 := (mul_lt_mul_of_pos_right (Real.exp_lt_one_iff.2 ht.2) (by positivity)).trans_le
      (by simpa using (div_le_one (by positivity : (0 : ℝ) < (n + 1).factorial)).2 (by exact_mod_cast Nat.factorial_le (Nat.le_succ n)))
    have hsc : Real.exp (-1) * n.factorial - numDerangements n = (-1 : ℝ) ^ (n + 1) * err := by
      rw [← div_mul_cancel₀ (numDerangements n : ℝ) (by positivity : (n.factorial : ℝ) ≠ 0), ← sub_mul, rem]; dsimp [err]; ring
    rw [div_eq_mul_inv, ← Real.exp_neg]; apply Int.floor_eq_iff.2
    by_cases he : Even n
    · simp [he, pow_succ, he.neg_one_pow] at hsc ⊢; exact ⟨by linarith, by linarith⟩
    · simp [he, pow_succ, (Nat.not_even_iff_odd.1 he).neg_one_pow] at hsc ⊢; exact ⟨by linarith, by linarith⟩
  intro n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold OMA.S_oeis_a000274.a; rw [Nat.add_sub_cancel, fd, fd, numDerangements_succ]
  by_cases he : Even k
  · rw [if_neg (by simpa [Nat.even_add_one] using he), if_pos he, he.neg_one_pow]; push_cast; ring
  · rw [if_pos (Nat.even_add_one.2 he), if_neg he, (Nat.not_even_iff_odd.1 he).neg_one_pow]; push_cast; ring
