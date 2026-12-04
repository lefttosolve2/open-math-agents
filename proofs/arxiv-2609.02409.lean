import OMAStatements.S_arxiv_2609_02409

namespace OMA.S_arxiv_2609_02409.ReflectionProof

open PowerSeries

theorem gammaLog_const (x : Coeff) : constantCoeff (gammaLog x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [gammaLog]

theorem sLog_const (x : Coeff) : constantCoeff (sLog x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [sLog]

theorem gammaLog_reflect (x : Coeff) : gammaLog (-x) = -gammaLog (x + 1) := by
  ext n
  simp only [map_neg, gammaLog, coeff_mk]
  split_ifs with hn
  · have he : Even n := even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hn.2)
    have hp : (-1 : Coeff) ^ (n + 1) = -1 := by rw [pow_succ, he.neg_one_pow, one_mul]
    have h := congrArg (Polynomial.aeval (x + 1)) (Polynomial.bernoulli_comp_one_sub_X (n + 1))
    simp only [Polynomial.aeval_comp, map_sub, map_one, Polynomial.aeval_X, map_neg, hp, neg_one_mul] at h
    rw [show (1 : Coeff) - (x + 1) = -x by abel] at h
    rw [h, smul_neg]
  · simp

theorem gammaLog_shift (x : Coeff) : gammaLog (x + 1) = gammaLog x + sLog x := by
  ext n
  simp only [map_add, gammaLog, sLog, coeff_mk]
  split_ifs with hn
  · have h := congrArg (Polynomial.aeval x) (Polynomial.bernoulli_comp_one_add_X (n + 1))
    simp only [Polynomial.aeval_comp, map_add, map_one, Polynomial.aeval_X, map_nsmul,
      map_pow, Nat.add_sub_cancel] at h
    rw [add_comm (1 : Coeff) x] at h
    rw [h, smul_add]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.1.ne'
    have hfq : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hs : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  · simp

-- Each bivariate coefficient of the exponential of the sum is a binomial coefficient
-- divided by the factorial of the total degree.
theorem exp_two_variables :
    (PowerSeries.exp Coeff).subst
        (MvPowerSeries.X (R := Coeff) (0 : Fin 2) + MvPowerSeries.X (R := Coeff) (1 : Fin 2)) =
      (PowerSeries.exp Coeff).subst (MvPowerSeries.X (R := Coeff) (0 : Fin 2)) *
        (PowerSeries.exp Coeff).subst (MvPowerSeries.X (R := Coeff) (1 : Fin 2)) := by
  apply MvPowerSeries.ext
  intro e
  rw [PowerSeries.coeff_subst_X_zero_add_X_one, PowerSeries.coeff_subst_X_zero_subst_mul_X_one]
  simp only [PowerSeries.coeff_exp]
  rw [← map_natCast (algebraMap ℚ Coeff), ← map_mul, ← map_mul]
  congr 1
  have h : ((e 0 + e 1).choose (e 0) : ℚ) * (e 1).factorial * (e 0).factorial =
      (e 0 + e 1).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial (e 1) (e 0)
    rw [Nat.add_comm (e 1) (e 0)] at h
    exact_mod_cast h
  have h0 : ((e 0).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (e 0)
  have h1 : ((e 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (e 1)
  have h01 : ((e 0 + e 1).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (e 0 + e 1)
  field_simp
  nlinarith only [h]

theorem exp_subst_add {f g : PowerSeries Coeff}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    (PowerSeries.exp Coeff).subst (f + g) =
      (PowerSeries.exp Coeff).subst f * (PowerSeries.exp Coeff).subst g := by
  let a : Fin 2 → PowerSeries Coeff := ![f, g]
  have ha : MvPowerSeries.HasSubst a := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro i
    fin_cases i
    · simpa [a, ← constantCoeff.eq_def] using hf
    · simpa [a, ← constantCoeff.eq_def] using hg
  have substExp {p : MvPowerSeries (Fin 2) Coeff} (hp : HasSubst p) :
      MvPowerSeries.subst a ((PowerSeries.exp Coeff).subst p) =
        (PowerSeries.exp Coeff).subst (MvPowerSeries.subst a p) :=
    MvPowerSeries.subst_comp_subst_apply hp.const ha _
  have h0 : HasSubst (MvPowerSeries.X (R := Coeff) (0 : Fin 2)) := HasSubst.X _
  have h1 : HasSubst (MvPowerSeries.X (R := Coeff) (1 : Fin 2)) := HasSubst.X _
  have h := congrArg (MvPowerSeries.subst (R := Coeff) a) exp_two_variables
  rw [substExp (h0.add h1), MvPowerSeries.subst_mul ha, substExp h0, substExp h1,
    MvPowerSeries.subst_add ha, MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha] at h
  simpa [a] using h

theorem exp_subst_zero :
    (PowerSeries.exp Coeff).subst (0 : PowerSeries Coeff) = 1 := by
  simp [PowerSeries.subst_zero_eq_C_constantCoeff]

theorem exp_subst_const {f : PowerSeries Coeff} (hf : constantCoeff f = 0) :
    constantCoeff ((PowerSeries.exp Coeff).subst f) = 1 := by
  change MvPowerSeries.constantCoeff _ = 1
  rw [PowerSeries.constantCoeff_subst (HasSubst.of_constantCoeff_zero' hf), finsum_eq_single _ 0]
  · simp
  · intro n hn
    simp [map_pow, ← constantCoeff.eq_def, hf, zero_pow hn]

theorem exp_subst_neg {f : PowerSeries Coeff} (hf : constantCoeff f = 0) :
    (PowerSeries.exp Coeff).subst (-f) =
      PowerSeries.invOfUnit ((PowerSeries.exp Coeff).subst f) 1 := by
  have hneg : constantCoeff (-f) = 0 := by simp [hf]
  have h := exp_subst_add hneg hf
  rw [neg_add_cancel, exp_subst_zero] at h
  exact left_inv_eq_right_inv h.symm
    (PowerSeries.mul_invOfUnit _ 1 (by simpa using exp_subst_const hf))

theorem gammaLog_nat_shift (x : Coeff) (m : ℕ) :
    gammaLog (x + m) = gammaLog x + ∑ k ∈ Finset.range m, sLog (x + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, gammaLog_shift, ih, Finset.sum_range_succ, add_assoc]

theorem exp_negative_sum (x : Coeff) (m : ℕ) :
    (PowerSeries.exp Coeff).subst (-∑ k ∈ Finset.range m, sLog (x + k)) =
      ∏ k ∈ Finset.range m, (seriesS (x + k)).invOfUnit 1 := by
  induction m with
  | zero => simp [exp_subst_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, neg_add, exp_subst_add, ih,
      exp_subst_neg (sLog_const _)]
    · rfl
    · simp [map_sum, sLog_const]
    · simp [sLog_const]

end OMA.S_arxiv_2609_02409.ReflectionProof

open OMA.S_arxiv_2609_02409 OMA.S_arxiv_2609_02409.ReflectionProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02409.main := by
  intro x d _
  constructor
  · unfold gamma
    rw [gammaLog_reflect, exp_subst_neg (gammaLog_const _)]
  · unfold gamma
    rw [← exp_subst_add (gammaLog_const _) (gammaLog_const _)]
    rw [show -x - (d : Coeff) = -(x + d) by abel, gammaLog_reflect]
    rw [show x + (d : Coeff) + 1 = x + (↑(d + 1) : Coeff) by simp [Nat.cast_add, add_assoc]]
    rw [gammaLog_nat_shift]
    simp only [neg_add, ← add_assoc, add_neg_cancel, zero_add]
    exact exp_negative_sum x (d + 1)
