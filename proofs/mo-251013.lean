import OMAStatements.S_mo_251013

/-- Proof that for `1 < s < 2`, `log (s - 1) < 0` and `(ζ s).re = ∑' n, (n + 1) ^ (-s) > 0`,
so their product is strictly negative. -/
theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by
  intro s hs1 hs2
  have hlog : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have hsre : 1 < (s : ℂ).re := by simpa using hs1
  have hzeta : riemannZeta (s : ℂ) = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (s : ℂ) :=
    zeta_eq_tsum_one_div_nat_add_one_cpow hsre
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (s : ℂ) = ((1 / ((n : ℝ) + 1) ^ s : ℝ) : ℂ) := by
    intro n
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow hpos]
    simp
  have hsum_real : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s) := by
    have h := (Real.summable_one_div_nat_rpow.mpr hs1).comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using h
  have hsum_c : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (s : ℂ)) := by
    simp_rw [hterm]
    exact Complex.summable_ofReal.mpr hsum_real
  have hre : (riemannZeta (s : ℂ)).re = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s := by
    rw [hzeta, Complex.re_tsum hsum_c]
    simp_rw [hterm, Complex.ofReal_re]
  have hpos_zeta : 0 < (riemannZeta (s : ℂ)).re := by
    rw [hre]
    exact hsum_real.tsum_pos (fun n => by positivity) 0 (by norm_num)
  exact mul_neg_of_neg_of_pos hlog hpos_zeta
