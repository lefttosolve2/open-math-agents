import OMAStatements.S_mo_379999

-- Crux
-- For every z in the upper half-plane and every 2 × 2 integer matrix A
-- of determinant one, the weight-two slash of the function
-- w ↦ E₂(w) - π / (2 ζ(2) Im(w)) by A agrees with that function at z.
-- The correction scales by one half under z ↦ 2z, so it cancels in the
-- level-two difference and supplies both the transformation and cusp bounds.

open Complex Matrix Matrix.SpecialLinearGroup Filter
open UpperHalfPlane hiding I
open OMA.S_mo_379999
open scoped MatrixGroups ModularGroup ModularForm Pointwise ArithmeticFunction.sigma Manifold ContDiff

noncomputable section

private abbrev levelTwo :=
  (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ))

private def dil : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by norm_num [Matrix.det_fin_two])

private lemma dil_det : dil.det.val = 2 := by
  norm_num [dil, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

private lemma dil_apply (z : ℍ) : ((dil • z : ℍ) : ℂ) = 2 * (z : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [dil_det]; norm_num)]
  norm_num [UpperHalfPlane.num, UpperHalfPlane.denom, dil]

private lemma dil_slash (k : ℕ) (F : ℍ → ℂ) (z : ℍ) :
    (F ∣[((k : ℤ) + 1)] dil) z = (2 : ℂ) ^ k * F (dil • z) := by
  rw [ModularForm.slash_apply, dil_det]
  simp [UpperHalfPlane.σ, UpperHalfPlane.denom, dil, mul_comm]

private lemma levelTwo_le : levelTwo ≤ 𝒮ℒ := by
  rintro g ⟨A, hA, rfl⟩
  exact ⟨A, rfl⟩

private lemma dil_conjugate (g : GL (Fin 2) ℝ) (hg : g ∈ levelTwo) :
    ∃ B : SL(2, ℤ), dil * g = mapGL ℝ B * dil := by
  obtain ⟨A, hA, rfl⟩ := hg
  have h₂ : (2 : ℤ) ∣ A 1 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hA)
  obtain ⟨c, hc⟩ := h₂
  have hdet := A.property
  change (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1 at hdet
  rw [Matrix.det_fin_two, hc] at hdet
  let B : SL(2, ℤ) := ⟨!![A 0 0, 2 * A 0 1; c, A 1 1], by
    simpa [Matrix.det_fin_two, mul_assoc, mul_left_comm] using hdet⟩
  refine ⟨B, Matrix.GeneralLinearGroup.ext fun i j => ?_⟩
  change (((dil : Matrix (Fin 2) (Fin 2) ℝ) * (mapGL ℝ A : Matrix (Fin 2) (Fin 2) ℝ)) i j) =
    (((mapGL ℝ B : Matrix (Fin 2) (Fin 2) ℝ) * (dil : Matrix (Fin 2) (Fin 2) ℝ)) i j)
  have entry (C : SL(2, ℤ)) (i j : Fin 2) :
      (mapGL ℝ C : Matrix (Fin 2) (Fin 2) ℝ) i j = (C i j : ℝ) := rfl
  simp only [Matrix.mul_apply, Fin.sum_univ_two, entry]
  fin_cases i <;> fin_cases j <;> simp [dil, B, hc, mul_comm]

private lemma dil_cusp {c : OnePoint ℝ} (hc : IsCusp c levelTwo) :
    IsCusp (dil • c) 𝒮ℒ := by
  apply (hc.smul dil).mono
  intro x hx
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul] at hx
  obtain ⟨B, hB⟩ := dil_conjugate _ hx
  exact ⟨B, by simpa [mul_assoc] using congrArg (· * dil⁻¹) hB.symm⟩

private lemma slash_sub_gl (w : ℤ) (g : GL (Fin 2) ℝ) (F G : ℍ → ℂ) :
    (F - G) ∣[w] g = (F ∣[w] g) - (G ∣[w] g) := by
  simp [sub_eq_add_neg]

private def levelTwoDifference (w : ℤ) (F : ℍ → ℂ)
    (hF : ∀ A : SL(2, ℤ), F ∣[w] A = F)
    (hb : IsBoundedAtImInfty F)
    (hh : MDiff (F - (F ∣[w] dil))) : ModularForm levelTwo w where
  toFun := F - (F ∣[w] dil)
  holo' := hh
  slash_action_eq' g hg := by
    have ⟨A, hA⟩ := levelTwo_le hg
    obtain ⟨B, hB⟩ := dil_conjugate g hg
    have inv (C : SL(2, ℤ)) : F ∣[w] mapGL ℝ C = F := hF C
    rw [slash_sub_gl, ← SlashAction.slash_mul, hB, SlashAction.slash_mul, inv, ← hA, inv]
  bdd_at_cusps' {c} hc := by
    have hbd : ∀ {b : OnePoint ℝ}, IsCusp b 𝒮ℒ → b.IsBoundedAt F w := by
      intro b hb'
      obtain ⟨A, hA⟩ := isCusp_SL2Z_iff'.mp hb'
      exact (OnePoint.isBoundedAt_iff hA.symm).mpr
        (show IsBoundedAtImInfty (F ∣[w] A) by rw [hF A]; exact hb)
    have hleft := hbd (hc.mono levelTwo_le)
    have hright := OnePoint.IsBoundedAt.smul_iff.mp (hbd (dil_cusp hc))
    intro g hg
    rw [slash_sub_gl]
    exact (hleft g hg).sub (hright g hg)

private def e2Correction (z : ℍ) : ℂ :=
  (1 / (2 * riemannZeta 2)) * (Real.pi / (z.im : ℂ))

private def completedE2 : ℍ → ℂ := EisensteinSeries.E2 - e2Correction

private lemma correction_slash (A : SL(2, ℤ)) :
    e2Correction ∣[(2 : ℤ)] A =
      e2Correction - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 A := by
  funext z
  rw [ModularForm.SL_slash_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e2Correction, EisensteinSeries.D2,
    ModularGroup.im_smul_eq_div_normSq, Complex.ofReal_div, _root_.zpow_neg, zpow_ofNat]
  have hden := UpperHalfPlane.denom_ne_zero A z
  have him : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  have hn : (Complex.normSq (UpperHalfPlane.denom A z) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hden).ne'
  have hd : UpperHalfPlane.denom A z - (starRingEnd ℂ) (UpperHalfPlane.denom A z) =
      2 * (z.im : ℂ) * I * (A 1 0 : ℂ) := by
    rw [Complex.sub_conj, ModularGroup.denom_apply]
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
      UpperHalfPlane.coe_im]
    ring
  rw [← Complex.mul_conj] at hn ⊢
  have hrat : (starRingEnd ℂ) (UpperHalfPlane.denom A z) / ((z.im : ℂ) * UpperHalfPlane.denom A z) =
      1 / (z.im : ℂ) - (2 * I * (A 1 0 : ℂ)) / UpperHalfPlane.denom A z := by
    field_simp [hden, him]
    linear_combination -hd
  calc
    _ = (1 / (2 * riemannZeta 2)) * (Real.pi : ℂ) *
        ((starRingEnd ℂ) (UpperHalfPlane.denom A z) / ((z.im : ℂ) * UpperHalfPlane.denom A z)) := by
          field_simp [hden, him, hn]
    _ = _ := by rw [hrat]; ring

private lemma completedE2_slash (A : SL(2, ℤ)) : completedE2 ∣[(2 : ℤ)] A = completedE2 := by
  change ((EisensteinSeries.E2 - e2Correction) ∣[(2 : ℤ)] (A : GL (Fin 2) ℝ)) = _
  rw [slash_sub_gl]
  change (EisensteinSeries.E2 ∣[(2 : ℤ)] A) - (e2Correction ∣[(2 : ℤ)] A) =
    EisensteinSeries.E2 - e2Correction
  rw [EisensteinSeries.E2_slash_action, correction_slash]
  abel

private lemma completedE2_bounded : IsBoundedAtImInfty completedE2 := by
  apply EisensteinSeries.isBoundedAtImInfty_E2.sub
  change IsBoundedAtImInfty e2Correction
  rw [isBoundedAtImInfty_iff]
  refine ⟨‖(1 / (2 * riemannZeta 2)) * (Real.pi : ℂ)‖, 1, fun z hz => ?_⟩
  unfold e2Correction
  rw [show (Real.pi : ℂ) / (z.im : ℂ) = (Real.pi : ℂ) * (z.im : ℂ)⁻¹ from div_eq_mul_inv _ _,
    ← mul_assoc, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos z.im_pos]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hz)

private lemma completedE2_sub (z : ℍ) :
    (completedE2 - (completedE2 ∣[(2 : ℤ)] dil)) z =
      (EisensteinSeries.E2 - (EisensteinSeries.E2 ∣[(2 : ℤ)] dil)) z := by
  have hd : (dil • z).im = 2 * z.im := by
    change (((dil • z : ℍ) : ℂ).im) = _
    rw [dil_apply]
    simp
  rw [Pi.sub_apply, Pi.sub_apply,
    show (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 by norm_num, dil_slash 1, dil_slash 1]
  simp only [pow_one, completedE2, Pi.sub_apply, e2Correction, hd, ofReal_mul, ofReal_ofNat]
  have hz : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  field_simp [hz]
  ring

private lemma sigmaOdd_le (k n : ℕ) : sigmaOdd k n ≤ n ^ (k + 1) := by
  refine le_trans ?_ (ArithmeticFunction.sigma_le_pow_succ k n)
  rw [sigmaOdd, ArithmeticFunction.sigma_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

private def aCoeff (k n : ℕ) : ℂ := (sigmaOdd k n : ℂ) / (n : ℂ) ^ k

private lemma aCoeff_bound (k n : ℕ) : ‖aCoeff k n‖ ≤ (n : ℝ) ^ (k + 1) := by
  rcases n with _ | n
  · simp [aCoeff, sigmaOdd]
  · simp only [aCoeff, norm_div, Complex.norm_natCast, norm_pow]
    have hn : (1 : ℝ) ≤ (n.succ : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hn)).trans (by exact_mod_cast sigmaOdd_le k n.succ)

private lemma derivative_formula (k : ℕ) (z : ℍ) :
    iteratedDerivWithin k (gExp k) upperHalfPlaneSet (z : ℂ) =
      (2 * Real.pi * Complex.I) ^ k * thetaSeries k z := by
  let q : ℂ → ℂ := fun w => exp (2 * Real.pi * I * w)
  have hs (w : ℂ) (hw : w ∈ upperHalfPlaneSet) :
      Summable (fun n : ℕ => aCoeff k n * q w ^ n) := by
    apply Summable.of_norm_bounded
      (summable_norm_pow_mul_geometric_of_norm_lt_one (k + 1)
        (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨w, hw⟩))
    intro n
    simp only [q, norm_mul, norm_pow, norm_natCast]
    gcongr
    exact aCoeff_bound k n
  have hEq : Set.EqOn (gExp k) (fun w => ∑' n : ℕ, aCoeff k n * q w ^ n)
      upperHalfPlaneSet := by
    intro w hw
    change (∑' n : ℕ+, aCoeff k n * q w ^ (n : ℕ)) =
      (∑' n : ℕ, aCoeff k n * q w ^ n)
    rw [← tsum_zero_pnat_eq_tsum_nat (hs w hw)]
    simp [aCoeff, sigmaOdd]
  have hbig : aCoeff k =O[atTop] (fun n : ℕ => ((n ^ (k + 1)) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simpa using aCoeff_bound k n
  rw [iteratedDerivWithin_congr hEq z.im_pos,
    iteratedDerivWithin_tsum k isOpen_upperHalfPlaneSet z.im_pos hs]
  · have hterm (n : ℕ) : iteratedDerivWithin k (fun w => aCoeff k n * q w ^ n)
          upperHalfPlaneSet (z : ℂ) =
        (2 * (Real.pi : ℂ) * I) ^ k * ((sigmaOdd k n : ℂ) * q z ^ n) := by
      rw [iteratedDerivWithin_const_mul_field]
      have hq : (fun w => q w ^ n) = fun w => exp ((2 * Real.pi * I * n) * w) := by
        funext w
        change exp (2 * Real.pi * I * w) ^ n = _
        rw [← exp_nat_mul]
        congr 1
        ring
      rw [hq, iteratedDerivWithin_of_isOpen isOpen_upperHalfPlaneSet z.im_pos,
        iteratedDeriv_cexp_const_mul]
      dsimp only
      rw [← show q z ^ n = exp ((2 * Real.pi * I * n) * z) from congrFun hq z]
      simp only [mul_pow, aCoeff]
      rcases n with _ | n
      · simp [sigmaOdd]
      · have hn : ((n.succ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp [hn]
    simp_rw [hterm, tsum_mul_left]
    congr 1
    rw [thetaSeries, ← tsum_zero_pnat_eq_tsum_nat]
    · simp [sigmaOdd, q]
    · apply Summable.of_norm_bounded (EisensteinSeries.summable_sigma_mul_cexp_pow
        (k := k + 1) (by omega) z).norm
      intro n
      simp only [q, norm_mul, norm_pow, Complex.norm_natCast]
      gcongr
      rw [Nat.add_sub_cancel]
      exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset Odd n.divisors) (fun d _ _ => Nat.zero_le (d ^ k))
  · intro j _ _
    have hlu : SummableLocallyUniformlyOn
        (fun n : ℕ => aCoeff k n • iteratedDerivWithin j (fun w => q w ^ n) upperHalfPlaneSet)
        upperHalfPlaneSet := by
      simpa [q] using (summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp j (k + 1)
        (p := 1) (by norm_num) hbig)
    exact SummableLocallyUniformlyOn_congr
      (fun n w _ => (iteratedDerivWithin_const_mul_field (aCoeff k n) (fun w => q w ^ n)).symm)
      hlu
  · intro n j w _ hw
    have he : iteratedDerivWithin j (fun w => aCoeff k n * q w ^ n) upperHalfPlaneSet =
        fun w => aCoeff k n * iteratedDerivWithin j (fun w => q w ^ n) upperHalfPlaneSet w :=
      funext (fun _ => iteratedDerivWithin_const_mul_field (aCoeff k n) _)
    rw [he]
    exact (differentiableAt_iteratedDerivWithin_cexp n j isOpen_upperHalfPlaneSet hw).const_mul _

private def sigSeries (k : ℕ) (z : ℍ) : ℂ :=
  ∑' n : ℕ+, (σ k n : ℂ) * exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ)

private lemma make_levelTwo (k : ℕ) (hk : Odd k) :
    ∃ H : ModularForm levelTwo ((k : ℤ) + 1), ∀ z : ℍ,
      H z = (1 - (2 * ((k : ℂ) + 1) / (bernoulli (k + 1) : ℂ)) * sigSeries k z) -
        (2 : ℂ) ^ k *
          (1 - (2 * ((k : ℂ) + 1) / (bernoulli (k + 1) : ℂ)) * sigSeries k (dil • z)) := by
  by_cases h : k = 1
  · subst k
    have he : MDiff (completedE2 - (completedE2 ∣[(2 : ℤ)] dil)) := by
      rw [funext completedE2_sub]
      exact E2_mdifferentiable.sub (E2_mdifferentiable.slash _ _)
    refine ⟨levelTwoDifference 2 completedE2 completedE2_slash completedE2_bounded he, fun z => ?_⟩
    change (completedE2 - (completedE2 ∣[(2 : ℤ)] dil)) z = _
    have hs := dil_slash 1 EisensteinSeries.E2 z
    norm_num at hs
    rw [completedE2_sub, Pi.sub_apply, hs,
      EisensteinSeries.E2_eq_tsum_cexp, EisensteinSeries.E2_eq_tsum_cexp]
    norm_num [sigSeries, Function.Periodic.qParam, bernoulli_two]
  · have hw : 3 ≤ k + 1 := by obtain ⟨j, hj⟩ := hk; omega
    have hev : Even (k + 1) := by obtain ⟨j, hj⟩ := hk; exact ⟨j + 1, by omega⟩
    let F : ModularForm 𝒮ℒ ((k : ℤ) + 1) := ModularForm.E hw
    have hF (A : SL(2, ℤ)) : (F : ℍ → ℂ) ∣[((k : ℤ) + 1)] A = ↑F :=
      F.slash_action_eq' _ ⟨A, rfl⟩
    have he (z : ℍ) : F z =
        1 - (2 * ((k : ℂ) + 1) / (bernoulli (k + 1) : ℂ)) * sigSeries k z := by
      have hq := EisensteinSeries.q_expansion_bernoulli hw hev z
      simpa [F, sigSeries, zpow_natCast] using hq
    refine ⟨levelTwoDifference _ F hF (ModularFormClass.bdd_at_infty F)
      ((ModularFormClass.holo F).sub ((ModularFormClass.holo F).slash _ _)), fun z => ?_⟩
    change F z - ((F : ℍ → ℂ) ∣[((k : ℤ) + 1)] dil) z = _
    rw [dil_slash k, he, he]

private def twice (n : ℕ+) : ℕ+ := ⟨2 * (n : ℕ), Nat.mul_pos (by decide) n.2⟩

private lemma twice_inj : Function.Injective twice := by
  intro a b h
  have e := congrArg PNat.val h
  change 2 * (a : ℕ) = 2 * (b : ℕ) at e
  exact PNat.coe_injective (by omega)

private lemma twice_range (n : ℕ+) : n ∈ Set.range twice ↔ Even (n : ℕ) := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨(d : ℕ), by change 2 * (d : ℕ) = _; omega⟩
  · rintro ⟨d, hd⟩
    have hp : 0 < (n : ℕ) := n.2
    refine ⟨⟨d, by omega⟩, PNat.coe_injective ?_⟩
    change 2 * d = (n : ℕ)
    omega

private lemma even_divisor_sum (k : ℕ) (n : ℕ+) :
    (∑ d ∈ (twice n : ℕ).divisors.filter Even, (d : ℂ) ^ k) =
      (2 : ℂ) ^ k * σ k n := by
  rw [ArithmeticFunction.sigma_apply, Nat.cast_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun d _ => 2 * d) ?_ ?_ ?_ ?_
  · intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left 2 hdvd, (twice n).2.ne'⟩, ⟨d, by omega⟩⟩
  · intro a _ b _ h
    omega
  · intro b hb
    obtain ⟨hdvd, d, hd⟩ := Finset.mem_filter.mp hb
    rw [Nat.mem_divisors] at hdvd
    have hh : b = 2 * d := by omega
    refine ⟨d, Nat.mem_divisors.mpr ⟨?_, n.2.ne'⟩, hh.symm⟩
    have hdd := hdvd.1
    rw [hh] at hdd
    change 2 * d ∣ 2 * (n : ℕ) at hdd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdd
  · intro d hd
    push_cast
    rw [mul_pow]

private lemma odd_sigma_q (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ+, (sigmaOdd k n : ℂ) * q ^ (n : ℕ)) =
      (∑' n : ℕ+, (σ k n : ℂ) * q ^ (n : ℕ)) -
        (2 : ℂ) ^ k * (∑' n : ℕ+, (σ k n : ℂ) * (q ^ 2) ^ (n : ℕ)) := by
  let ev : ℕ+ → ℂ := fun n => ∑ d ∈ (n : ℕ).divisors.filter Even, (d : ℂ) ^ k
  have hs (s : ℕ+ → ℂ) (h : ∀ n, ‖s n‖ ≤ (n : ℝ) ^ (k + 1)) :
      Summable (fun n : ℕ+ => s n * q ^ (n : ℕ)) := by
    apply Summable.of_norm_bounded
      ((summable_norm_pow_mul_geometric_of_norm_lt_one (k + 1) hq).subtype (fun n : ℕ => 0 < n))
    intro n
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (h n) (pow_nonneg (norm_nonneg _) _)
  have hfull := hs (fun n => σ k n) (fun n => by
    rw [Complex.norm_natCast]
    exact_mod_cast ArithmeticFunction.sigma_le_pow_succ k (n : ℕ))
  have hev := hs ev (fun n => by
    dsimp [ev]
    simp_rw [← Nat.cast_pow]
    rw [← Nat.cast_sum, Complex.norm_natCast]
    exact_mod_cast (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Even (n : ℕ).divisors)
      (fun d _ _ => Nat.zero_le (d ^ k))).trans (ArithmeticFunction.sigma_le_pow_succ k (n : ℕ)))
  have hre : (∑' n, ev n * q ^ (n : ℕ)) =
      (2 : ℂ) ^ k * (∑' n : ℕ+, (σ k n : ℂ) * (q ^ 2) ^ (n : ℕ)) := by
    rw [← twice_inj.tsum_eq (f := fun n => ev n * q ^ (n : ℕ)), ← tsum_mul_left]
    · apply tsum_congr
      intro n
      rw [show ev (twice n) = _ from even_divisor_sum k n, mul_assoc, ← pow_mul]
      rfl
    · intro n hn
      rw [twice_range]
      by_contra h
      apply hn
      suffices (n : ℕ).divisors.filter Even = ∅ by simp [ev, this]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hd, j, hj⟩ := Finset.mem_filter.mp hd
      obtain ⟨m, hm⟩ := Nat.dvd_of_mem_divisors hd
      exact h ⟨j * m, by rw [hm, hj, add_mul]⟩
  rw [← hre, ← hfull.tsum_sub hev]
  apply tsum_congr
  intro n
  rw [← sub_mul]
  congr 1
  have hf := Finset.sum_filter_add_sum_filter_not (s := (n : ℕ).divisors)
    Odd (f := fun d : ℕ => (d : ℂ) ^ k)
  simpa only [sigmaOdd, ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow,
    Nat.not_odd_iff_even, ev] using (eq_sub_iff_add_eq.mpr hf)

private lemma sigSeries_sub (k : ℕ) (z : ℍ) :
    thetaSeries k z = sigSeries k z - (2 : ℂ) ^ k * sigSeries k (dil • z) := by
  have hq : exp (2 * Real.pi * I * ((dil • z : ℍ) : ℂ)) =
      exp (2 * Real.pi * I * (z : ℂ)) ^ 2 := by
    rw [dil_apply, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [thetaSeries, sigSeries, sigSeries, hq,
    odd_sigma_q k (UpperHalfPlane.norm_exp_two_pi_I_lt_one z)]

private def oddIndex (n : ℕ) : ℕ+ := ⟨2 * n + 1, by omega⟩

private lemma oddIndex_inj : Function.Injective oddIndex := by
  intro a b h
  have h' := congrArg PNat.val h
  change 2 * a + 1 = 2 * b + 1 at h'
  omega

private lemma odd_geometric (r : ℂ) (hr : ‖r‖ < 1) :
    (∑' d : ℕ+, if Odd (d : ℕ) then r ^ (d : ℕ) else 0) = r / (1 - r ^ 2) := by
  rw [← oddIndex_inj.tsum_eq (f := fun d => if Odd (d : ℕ) then r ^ (d : ℕ) else 0)]
  · have hodd (n : ℕ) : Odd (oddIndex n : ℕ) := ⟨n, rfl⟩
    simp only [if_pos (hodd _)]
    simp only [oddIndex, PNat.mk_coe, pow_add, pow_mul, pow_one]
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one]
    · rw [div_eq_mul_inv, mul_comm]
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
  · intro d hd
    have ho : Odd (d : ℕ) := by
      by_contra hn
      exact hd (if_neg hn)
    obtain ⟨j, hj⟩ := ho
    exact ⟨j, PNat.coe_injective hj.symm⟩

private lemma odd_lambert (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ+, q ^ (m : ℕ) / (1 - (q ^ (m : ℕ)) ^ 2) / (m : ℂ) ^ k) =
      ∑' n : ℕ+, aCoeff k n * q ^ (n : ℕ) := by
  let f : ℕ+ × ℕ+ → ℂ := fun p =>
    if Odd (p.1 : ℕ) then q ^ ((p.1 : ℕ) * (p.2 : ℕ)) / (p.2 : ℂ) ^ k else 0
  have hf : Summable f := by
    apply Summable.of_norm_bounded (summable_prod_mul_pow (𝕜 := ℂ) 0 hq).norm
    rintro ⟨d, m⟩
    by_cases hd : Odd (d : ℕ)
    · simp only [f, hd, if_true, norm_div, norm_pow, Complex.norm_natCast, pow_zero, one_mul]
      apply div_le_self (pow_nonneg (norm_nonneg _) _)
      exact one_le_pow₀ (by exact_mod_cast m.2)
    · simp [f, hd]
  calc
    _ = ∑' p, f p := by
      rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq f]
      change _ = ∑' p : ℕ+ × ℕ+, f p.swap
      rw [(hf.prod_symm).tsum_prod]
      apply tsum_congr
      intro m
      have hm : ‖q ^ (m : ℕ)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq m.2.ne'
      rw [← odd_geometric (q ^ (m : ℕ)) hm, ← tsum_div_const]
      apply tsum_congr
      intro d
      by_cases hd : Odd (d : ℕ) <;> simp [f, hd, ← pow_mul, mul_comm]
    _ = _ := by
      rw [← sigmaAntidiagonalEquivProd.tsum_eq f]
      change (∑' p, (f ∘ sigmaAntidiagonalEquivProd) p) = _
      rw [(sigmaAntidiagonalEquivProd.summable_iff.mpr hf).tsum_sigma'
        (fun _ => (hasSum_fintype _).summable)]
      simp only [Function.comp_apply]
      apply tsum_congr
      intro n
      simp only [f, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, Equiv.coe_fn_mk,
        PNat.mk_coe, tsum_fintype, Finset.univ_eq_attach]
      let term : ℕ × ℕ → ℂ := fun x =>
        if Odd x.1 then q ^ (x.1 * x.2) / (x.2 : ℂ) ^ k else 0
      change (∑ c ∈ (n : ℕ).divisorsAntidiagonal.attach, term c.val) = _
      rw [Finset.sum_attach _ term, Nat.sum_divisorsAntidiagonal (fun x y => term (x, y))]
      dsimp only [term]
      rw [aCoeff, sigmaOdd, Nat.cast_sum, Finset.sum_div, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hx := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      by_cases ho : Odd d
      · simp only [ho, if_true, hx, Nat.cast_pow]
        have he : ((n : ℕ) : ℂ) = (d : ℂ) * ((n : ℕ) / d : ℕ) := by exact_mod_cast hx.symm
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
        have hp : (((n : ℕ) / d : ℕ) : ℂ) ≠ 0 := by
          apply Nat.cast_ne_zero.mpr
          intro he0
          rw [he0, mul_zero] at hx
          exact n.2.ne' hx.symm
        rw [show (n : ℂ) = ((n : ℕ) : ℂ) from rfl, he, mul_pow]
        field_simp
      · simp [ho]

private lemma sine_formula (k : ℕ) (z : ℍ) :
    fk k (shift z) / (2 * I) = ∑' n : ℕ+, aCoeff k n * exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ) := by
  let q := exp (2 * Real.pi * I * (z : ℂ))
  rw [← odd_lambert k (UpperHalfPlane.norm_exp_two_pi_I_lt_one z), fk, ← tsum_div_const]
  apply tsum_congr
  intro n
  let w : ℂ := Real.pi * (shift z : ℂ) * (n : ℂ)
  let r := q ^ (n : ℕ)
  let e := exp (w * I)
  have he : e = (-1 : ℂ) ^ (n : ℕ) * r := by
    change exp (w * I) = _
    have hw : w * I = (n : ℂ) * (Real.pi * I + 2 * Real.pi * I * (z : ℂ)) := by
      change (Real.pi : ℂ) * (2 * (z : ℂ) + 1) * (n : ℂ) * I = _
      ring
    have hn : (n : ℂ) = ((n : ℕ) : ℂ) := rfl
    rw [hw, hn, exp_nat_mul, exp_add, exp_pi_mul_I, mul_pow]
  have he0 : e ≠ 0 := exp_ne_zero _
  have he2 : e ^ 2 = r ^ 2 := by
    rw [he, mul_pow, ← pow_mul, mul_comm (n : ℕ) 2, pow_mul]
    norm_num
  have hsin : sin w * (2 * I) = (r ^ 2 - 1) / e := by
    have hneg : exp (-w * I) = e⁻¹ := by rw [neg_mul, Complex.exp_neg]
    rw [Complex.sin, hneg, show exp (w * I) = e from rfl, ← he2]
    calc
      _ = (e⁻¹ - e) * (I * I) := by ring
      _ = _ := by rw [I_mul_I]; field_simp [he0]; ring
  change (-1 : ℂ) ^ ((n : ℕ) + 1) / ((n : ℂ) ^ k * sin w) / (2 * I) =
    r / (1 - r ^ 2) / (n : ℂ) ^ k
  rw [div_div, mul_assoc, hsin, ← mul_div_assoc, div_div_eq_mul_div, he, pow_succ]
  have hsign : (-1 : ℂ) ^ (n : ℕ) * (-1 : ℂ) ^ (n : ℕ) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [show (-1 : ℂ) ^ (n : ℕ) * (-1) * ((-1 : ℂ) ^ (n : ℕ) * r) = -r by
    linear_combination -r * hsign]
  rw [show r ^ 2 - 1 = -(1 - r ^ 2) by ring, mul_neg, neg_div_neg_eq]
  rw [div_div, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_379999.main := by
  intro k hk
  obtain ⟨H, hH⟩ := make_levelTwo k hk
  refine ⟨H, ?_, derivative_formula k, fun z => ?_⟩
  · exact sine_formula k
  · rw [hH, sigSeries_sub]
    ring
