import OMAReductions.R_oeis_a000521_R1

-- Solution for oeis-a000521.R1.H2 (Brisebarre-Philibert 2005 Theorem 1.3 effective j-coefficient asymptotic)
-- Credit: @LocalSymmetry

namespace Oeisa000521H2
section Part1
/-!
# Part 1: Modular j-function, SL(2, ℤ) invariance, exact q-expansion, and fundamental-domain bound
-/


open Complex Real Filter Topology MeasureTheory ModularForm ModularGroup
  SlashInvariantForm MatrixGroups ArithmeticFunction PowerSeries Function
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups Manifold

/-- Weight-4 normalized Eisenstein series `E₄`. -/
noncomputable def E4Fun : ModularForm 𝒮ℒ 4 := ModularForm.E (k := 4) (by norm_num)

/-- The modular `j`-function on the upper half-plane `ℍ`: `j(z) = E₄(z)³ / Δ(z)`. -/
noncomputable def jFun (z : ℍ) : ℂ := (E4Fun z) ^ 3 / ModularForm.discriminant z

/-- The infinite product `D(q) = ∏_{k ≥ 1} (1 - q^k)^24` on the open unit disc. -/
noncomputable def DProd (q : ℂ) : ℂ := ∏' k : ℕ, (1 - q ^ (k + 1)) ^ 24

/-- The holomorphic function `q · j(z)` on `ℍ`. -/
noncomputable def qjFun (z : ℍ) : ℂ := Periodic.qParam 1 z * jFun z

/-- The holomorphic function `D(q(z)) = Δ(z) / q(z)` on `ℍ`. -/
noncomputable def DFun (z : ℍ) : ℂ := DProd (Periodic.qParam 1 z)

/-! ### 1.1 `SL(2, ℤ)` invariance of `jFun` -/

lemma E4Fun_smul (γ : SL(2, ℤ)) (z : ℍ) :
    E4Fun (γ • z) = (denom γ z) ^ 4 * E4Fun z := by
  have h : (E4Fun.toFun ∣[(4 : ℤ)] γ) z = E4Fun.toFun z :=
    congrFun (E4Fun.slash_action_eq' _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)) z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat] at h
  change E4Fun (γ • z) * ((denom γ z) ^ 4)⁻¹ = E4Fun z at h
  have hd : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hpow : (denom γ z) ^ 4 ≠ 0 := pow_ne_zero 4 hd
  calc E4Fun (γ • z)
      = (E4Fun (γ • z) * ((denom γ z) ^ 4)⁻¹) * (denom γ z) ^ 4 := by
        rw [mul_assoc, inv_mul_cancel₀ hpow, mul_one]
    _ = E4Fun z * (denom γ z) ^ 4 := by rw [h]
    _ = (denom γ z) ^ 4 * E4Fun z := by rw [mul_comm]

lemma discriminant_smul (γ : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (γ • z) = (denom γ z) ^ 12 * ModularForm.discriminant z := by
  have h : (CuspForm.discriminant.toFun ∣[(12 : ℤ)] γ) z = CuspForm.discriminant.toFun z :=
    congrFun (CuspForm.discriminant.slash_action_eq' _ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)) z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat] at h
  change ModularForm.discriminant (γ • z) * ((denom γ z) ^ 12)⁻¹ = ModularForm.discriminant z at h
  have hd : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hpow : (denom γ z) ^ 12 ≠ 0 := pow_ne_zero 12 hd
  calc ModularForm.discriminant (γ • z)
      = (ModularForm.discriminant (γ • z) * ((denom γ z) ^ 12)⁻¹) * (denom γ z) ^ 12 := by
        rw [mul_assoc, inv_mul_cancel₀ hpow, mul_one]
    _ = ModularForm.discriminant z * (denom γ z) ^ 12 := by rw [h]
    _ = (denom γ z) ^ 12 * ModularForm.discriminant z := by rw [mul_comm]

theorem jFun_sl2_inv (γ : SL(2, ℤ)) (z : ℍ) : jFun (γ • z) = jFun z := by
  unfold jFun
  rw [E4Fun_smul γ z, discriminant_smul γ z]
  have hd : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hΔ : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hd12 : (denom γ z) ^ 12 ≠ 0 := pow_ne_zero 12 hd
  rw [mul_pow, ← pow_mul]
  norm_num
  field_simp [hd12, hΔ]

lemma jFun_periodic_one (z : ℍ) :
    jFun ⟨(z : ℂ) + 1, by simpa using z.2⟩ = jFun z := by
  have h := jFun_sl2_inv ModularGroup.T z
  have hT : ModularGroup.T • z = ⟨(z : ℂ) + 1, by simpa using z.2⟩ := by
    rw [UpperHalfPlane.modular_T_smul]
    ext
    simp [add_comm]
  rw [← hT]
  exact h

/-! ### 1.2 Elementary finite/infinite product bounds -/

lemma norm_finset_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + u i)) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖u i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hsplit : (1 + u a) * (∏ i ∈ s, (1 + u i)) - 1 =
        ((∏ i ∈ s, (1 + u i)) - 1) + u a * ((∏ i ∈ s, (1 + u i)) - 1) + u a := by ring
    rw [hsplit]
    have hnorm : ‖((∏ i ∈ s, (1 + u i)) - 1) + u a * ((∏ i ∈ s, (1 + u i)) - 1) + u a‖ ≤
        (1 + ‖u a‖) * ‖(∏ i ∈ s, (1 + u i)) - 1‖ + ‖u a‖ := by
      calc ‖((∏ i ∈ s, (1 + u i)) - 1) + u a * ((∏ i ∈ s, (1 + u i)) - 1) + u a‖
          ≤ ‖((∏ i ∈ s, (1 + u i)) - 1) + u a * ((∏ i ∈ s, (1 + u i)) - 1)‖ + ‖u a‖ := norm_add_le _ _
        _ ≤ ‖(∏ i ∈ s, (1 + u i)) - 1‖ + ‖u a * ((∏ i ∈ s, (1 + u i)) - 1)‖ + ‖u a‖ := by
            gcongr; exact norm_add_le _ _
        _ = (1 + ‖u a‖) * ‖(∏ i ∈ s, (1 + u i)) - 1‖ + ‖u a‖ := by rw [norm_mul]; ring
    have h1 : 1 + ‖u a‖ ≤ Real.exp ‖u a‖ := by linarith [Real.add_one_le_exp ‖u a‖]
    have h2 : 0 ≤ Real.exp (∑ i ∈ s, ‖u i‖) - 1 := by
      have : 0 ≤ ∑ i ∈ s, ‖u i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith [Real.one_le_exp this]
    calc ‖((∏ i ∈ s, (1 + u i)) - 1) + u a * ((∏ i ∈ s, (1 + u i)) - 1) + u a‖
        ≤ (1 + ‖u a‖) * ‖(∏ i ∈ s, (1 + u i)) - 1‖ + ‖u a‖ := hnorm
      _ ≤ (1 + ‖u a‖) * (Real.exp (∑ i ∈ s, ‖u i‖) - 1) + ‖u a‖ := by
          gcongr
      _ = (1 + ‖u a‖) * Real.exp (∑ i ∈ s, ‖u i‖) - 1 := by ring
      _ ≤ Real.exp ‖u a‖ * Real.exp (∑ i ∈ s, ‖u i‖) - 1 := by
          gcongr
      _ = Real.exp (‖u a‖ + ∑ i ∈ s, ‖u i‖) - 1 := by rw [← Real.exp_add]

lemma norm_tprod_one_add_sub_one_le {u : ℕ → ℂ} (hu : Summable (fun k => ‖u k‖)) :
    ‖(∏' k : ℕ, (1 + u k)) - 1‖ ≤ Real.exp (∑' k : ℕ, ‖u k‖) - 1 := by
  have hmul : Multipliable (fun k : ℕ => 1 + u k) :=
    Complex.multipliable_one_add_of_summable (hu.of_norm)
  have ht1 : Tendsto (fun N : ℕ => ‖(∏ k ∈ Finset.range N, (1 + u k)) - 1‖) atTop
      (𝓝 ‖(∏' k : ℕ, (1 + u k)) - 1‖) :=
    ((hmul.hasProd.tendsto_prod_nat.sub tendsto_const_nhds).norm)
  have ht2 : Tendsto (fun N : ℕ => Real.exp (∑ k ∈ Finset.range N, ‖u k‖) - 1) atTop
      (𝓝 (Real.exp (∑' k : ℕ, ‖u k‖) - 1)) :=
    (Real.continuous_exp.tendsto _).comp hu.hasSum.tendsto_sum_nat |>.sub tendsto_const_nhds
  exact le_of_tendsto_of_tendsto ht1 ht2
    (Eventually.of_forall fun N => norm_finset_prod_one_add_sub_one_le (Finset.range N) u)

lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 2) (by norm_num)
  have h1 : |Real.exp x - (1 + x)| ≤ x ^ 2 * (3 / 4) := by
    have h' : |Real.exp x - (1 + x)| ≤ x ^ 2 * (3 / (2 * 2)) := by
      simpa [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hx0] using h
    linarith
  have h2 := (abs_le.mp h1).2
  nlinarith

/-! ### 1.3 `DProd` and `qjFun` properties and exact `q`-expansion coefficients -/

lemma multipliable_DProd_terms {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ => (1 - q ^ (k + 1)) ^ 24) := by
  have h1 : Multipliable (fun k : ℕ => 1 - q ^ (k + 1)) := by
    have hs : Summable (fun k : ℕ => -q ^ (k + 1)) := by
      refine Summable.neg ?_
      have h := summable_geometric_of_norm_lt_one hq
      simpa only [pow_succ'] using h.mul_left q
    simpa only [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hs
  exact h1.pow 24

lemma eta_q_eq_qParam_pow (k : ℕ) (z : ℍ) :
    ModularForm.eta_q k z = (Periodic.qParam 1 z) ^ (k + 1) := by
  simp only [ModularForm.eta_q, Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]

lemma discriminant_eq_qParam_mul_DFun (z : ℍ) :
    ModularForm.discriminant z = Periodic.qParam 1 z * DFun z := by
  rw [ModularForm.discriminant_eq_q_prod z]
  refine congrArg (Periodic.qParam 1 z * ·) ?_
  unfold DFun DProd
  exact tprod_congr fun k => by rw [eta_q_eq_qParam_pow k z]

lemma DProd_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : DProd q ≠ 0 := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [DProd]
  · have him : 0 < (Periodic.invQParam 1 q).im :=
      Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0
    obtain ⟨τ, hqτ⟩ : ∃ τ : ℍ, Periodic.qParam 1 τ = q :=
      ⟨⟨Periodic.invQParam 1 q, him⟩, Periodic.qParam_right_inv one_ne_zero hq0⟩
    have hΔ : ModularForm.discriminant τ = q * DProd q := by
      rw [discriminant_eq_qParam_mul_DFun τ, DFun, hqτ]
    intro h0
    have hne := ModularForm.discriminant_ne_zero τ
    rw [hΔ, h0, mul_zero] at hne
    exact hne rfl

lemma qjFun_mul_DFun (z : ℍ) : qjFun z * DFun z = (E4Fun z) ^ 3 := by
  unfold qjFun jFun
  have hΔ : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have h1 : Periodic.qParam 1 z * (E4Fun z ^ 3 / ModularForm.discriminant z) * DFun z =
      E4Fun z ^ 3 * (Periodic.qParam 1 z * DFun z) / ModularForm.discriminant z := by ring
  rw [h1, ← discriminant_eq_qParam_mul_DFun z, mul_div_cancel_right₀ _ hΔ]

lemma qjFun_eq_E4_div_DFun (z : ℍ) : qjFun z = (E4Fun z) ^ 3 / DFun z := by
  have hD : DFun z ≠ 0 := DProd_ne_zero (by
    simpa [Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one z)
  exact eq_div_of_mul_eq hD (qjFun_mul_DFun z)

lemma DFun_periodic : Periodic (DFun ∘ ofComplex) 1 := by
  intro z
  change DProd (Periodic.qParam 1 (ofComplex (z + 1))) = DProd (Periodic.qParam 1 (ofComplex z))
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    rw [ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1]
    congr 1
    simp [Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    rw [ofComplex_apply_of_im_nonpos (not_lt.mp hz), ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]

lemma isBoundedAtImInfty_of_tendsto {f : ℍ → ℂ} {c : ℂ} (hf : Tendsto f atImInfty (𝓝 c)) :
    IsBoundedAtImInfty f := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  have hev : ∀ᶠ z : ℍ in atImInfty, ‖f z - c‖ < 1 := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hf 1 one_pos
  rw [atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
  obtain ⟨A, hA⟩ := hev
  refine ⟨‖c‖ + 1, A, fun z hz => ?_⟩
  have h1 := norm_add_le (f z - c) c
  have h2 : ‖f z - c‖ < 1 := hA z.im hz z rfl
  simp only [sub_add_cancel] at h1
  linarith

lemma DFun_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) DFun := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 : DifferentiableOn ℂ (fun z : ℂ => DProd (Periodic.qParam 1 z)) upperHalfPlaneSet := by
    refine (differentiableOn_tprod_one_sub_pow_pow 24).comp ?_ ?_
    · unfold Periodic.qParam
      fun_prop
    · intro z hz
      simp only [Metric.mem_ball, dist_zero_right, Periodic.qParam, ofReal_one, div_one]
      exact UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z, hz⟩
  refine h1.congr fun z hz => ?_
  simp [DFun, ofComplex_apply_of_im_pos hz]

lemma DFun_tendsto_atImInfty : Tendsto DFun atImInfty (𝓝 1) := by
  refine ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.congr fun z => ?_
  unfold DFun DProd
  exact tprod_congr fun k => by rw [eta_q_eq_qParam_pow k z]

lemma DFun_isBoundedAtImInfty : IsBoundedAtImInfty DFun :=
  isBoundedAtImInfty_of_tendsto DFun_tendsto_atImInfty

lemma DFun_cuspFunction_eqOn : Set.EqOn (cuspFunction 1 DFun) DProd (Metric.ball 0 1) := by
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0
    have h1 : cuspFunction 1 DFun 0 = 1 := by
      have hD_an : AnalyticAt ℂ (cuspFunction 1 DFun) 0 :=
        UpperHalfPlane.analyticAt_cuspFunction_zero one_pos DFun_periodic DFun_mdiff DFun_isBoundedAtImInfty
      have h0 := UpperHalfPlane.cuspFunction_apply_zero one_pos hD_an DFun_periodic
      rw [h0, UpperHalfPlane.valueAtInfty]
      exact DFun_tendsto_atImInfty.limUnder_eq
    simp [h1, DProd]
  · have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [dist_zero_right] using hq) hq0
    simp [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq0,
      ofComplex_apply_of_im_pos him, DFun, Periodic.qParam_right_inv one_ne_zero hq0]

lemma qjFun_periodic : Periodic (qjFun ∘ ofComplex) 1 := by
  intro z
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz1,
      qjFun]
    have hq : Periodic.qParam 1 (⟨z + 1, hz1⟩ : ℍ) = Periodic.qParam 1 (⟨z, hz⟩ : ℍ) := by
      simp [Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]
    have hj := jFun_periodic_one ⟨z, hz⟩
    rw [hq, hj]
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp hz1)]

lemma qjFun_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) qjFun := by
  have heq : qjFun = fun z : ℍ => (E4Fun z) ^ 3 / DFun z := funext qjFun_eq_E4_div_DFun
  rw [heq, UpperHalfPlane.mdifferentiable_iff]
  have hE4 : DifferentiableOn ℂ (E4Fun ∘ ofComplex) upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp E4Fun.holo')
  have hD : DifferentiableOn ℂ (DFun ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp DFun_mdiff
  have hdiv : DifferentiableOn ℂ (fun z => (E4Fun (ofComplex z)) ^ 3 / DFun (ofComplex z))
      upperHalfPlaneSet := by
    refine (hE4.pow 3).div hD fun z hz => ?_
    rw [ofComplex_apply_of_im_pos hz]
    exact DProd_ne_zero (by simpa [Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z, hz⟩)
  exact hdiv

lemma qjFun_isBoundedAtImInfty : IsBoundedAtImInfty qjFun := by
  have heq : qjFun = fun z : ℍ => (E4Fun z) ^ 3 / DFun z := funext qjFun_eq_E4_div_DFun
  rw [heq, UpperHalfPlane.isBoundedAtImInfty_iff]
  have hE4 : IsBoundedAtImInfty (E4Fun : ℍ → ℂ) := ModularFormClass.bdd_at_infty (f := E4Fun)
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hE4
  obtain ⟨M1, A1, hA1⟩ := hE4
  have hDinv : IsBoundedAtImInfty (fun z : ℍ => (DFun z)⁻¹) :=
    isBoundedAtImInfty_of_tendsto (DFun_tendsto_atImInfty.inv₀ one_ne_zero)
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hDinv
  obtain ⟨M2, A2, hA2⟩ := hDinv
  refine ⟨max M1 0 ^ 3 * max M2 0, max A1 A2, fun z hz => ?_⟩
  have h1 : ‖E4Fun z‖ ≤ max M1 0 := le_trans (hA1 z (le_trans (le_max_left _ _) hz)) (le_max_left _ _)
  have h2 : ‖(DFun z)⁻¹‖ ≤ max M2 0 := le_trans (hA2 z (le_trans (le_max_right _ _) hz)) (le_max_left _ _)
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 3) h2 (norm_nonneg _) (by positivity)

/-! ### 1.4 Identification of `qExpansion 1 E4Fun`, `qExpansion 1 DFun`, and `qExpansion 1 qjFun` -/

lemma bernoulli_four_eq : bernoulli 4 = -(1 / 30 : ℚ) := by
  norm_num [bernoulli_eq_bernoulli'_of_ne_one, bernoulli']

lemma qExpansion_E4Fun_coeff (m : ℕ) :
    (qExpansion 1 E4Fun).coeff m = ((PowerSeries.coeff (R := ℤ) m OMA.S_oeis_a000521.E4 : ℤ) : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) (by decide) m
  change (qExpansion 1 E4Fun).coeff m = _ at h
  rw [h]
  simp only [OMA.S_oeis_a000521.E4, PowerSeries.coeff_mk]
  split_ifs with hm
  · simp
  · rw [bernoulli_four_eq]
    push_cast
    ring

lemma qExpansion_E4Fun :
    qExpansion 1 E4Fun = OMA.S_oeis_a000521.E4.map (Int.castRingHom ℂ) := by
  ext m
  rw [qExpansion_E4Fun_coeff, PowerSeries.coeff_map]
  simp

lemma norm_one_sub_pow_24_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖(1 - z) ^ 24 - 1‖ ≤ (2 : ℝ) ^ 24 * ‖z‖ := by
  have h1 : (1 - z) ^ 24 - 1 = (-z) * ∑ i ∈ Finset.range 24, (1 - z) ^ i := by
    have := geom_sum_mul (1 - z) 24
    linear_combination -this
  rw [h1, norm_mul, norm_neg]
  have hstep : ‖1 - z‖ ≤ 2 := by
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 1 + 1 / 2 := by rw [norm_one]; linarith
      _ ≤ 2 := by norm_num
  have hsum : ‖∑ i ∈ Finset.range 24, (1 - z) ^ i‖ ≤ (2 : ℝ) ^ 24 := by
    calc ‖∑ i ∈ Finset.range 24, (1 - z) ^ i‖
        ≤ ∑ i ∈ Finset.range 24, ‖(1 - z) ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range 24, (2 : ℝ) ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hstep i
      _ = (2 : ℝ) ^ 24 - 1 := by
          have hgs := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) 24
          rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hgs
          exact hgs
      _ ≤ (2 : ℝ) ^ 24 := by linarith
  calc ‖z‖ * ‖∑ i ∈ Finset.range 24, (1 - z) ^ i‖
      ≤ ‖z‖ * (2 : ℝ) ^ 24 := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (2 : ℝ) ^ 24 * ‖z‖ := mul_comm _ _

lemma iteratedDeriv_pow_at_zero (m i : ℕ) :
    iteratedDeriv m (fun q : ℂ => q ^ i) 0 = if i = m then (m.factorial : ℂ) else 0 := by
  induction m generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ k => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun q : ℂ => q ^ i) = fun q : ℂ => (i : ℂ) * q ^ (i - 1) := by
      ext q
      cases i with
      | zero => simp
      | succ k => simp
    rw [hderiv, iteratedDeriv_const_mul_field, ih (i - 1)]
    cases i with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.succ.injEq]
      split_ifs with h
      · subst h; rw [Nat.factorial_succ]; push_cast; ring
      · simp

lemma qExpansion_DFun_coeff (m : ℕ) :
    (qExpansion 1 DFun).coeff m = ((PowerSeries.coeff (R := ℤ) m OMA.S_oeis_a000521.D : ℤ) : ℂ) := by
  let P : Polynomial ℂ := ∏ k ∈ Finset.range m, (1 - Polynomial.X ^ (k + 1) : Polynomial ℂ) ^ 24
  let T : ℂ → ℂ := fun q => ∏' k : ℕ, (1 - q ^ (m + k + 1)) ^ 24
  have hsplit : Set.EqOn DProd (fun q => P.eval q * T q) (Metric.ball 0 1) := by
    intro q hq
    have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    let f : ℕ → ℂ := fun k => (1 - q ^ (k + 1)) ^ 24
    have hmul : Multipliable f := multipliable_DProd_terms hq1
    have hmul_tail : Multipliable (fun k : ℕ => f (m + k)) := by
      have h1 : Multipliable (fun k : ℕ => 1 - q ^ (m + k + 1)) := by
        have hs : Summable (fun k : ℕ => -q ^ (m + k + 1)) := by
          refine Summable.neg ?_
          have h := (summable_geometric_of_norm_lt_one hq1).mul_left (q ^ (m + 1))
          refine h.congr fun k => ?_
          rw [← pow_add]; congr 1; omega
        simpa only [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hs
      exact h1.pow 24
    have ht1 : Tendsto (fun N : ℕ => ∏ k ∈ Finset.range (m + N), f k) atTop (𝓝 (∏' k : ℕ, f k)) :=
      hmul.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat m |>.congr fun N => add_comm N m)
    have ht2 : Tendsto (fun N : ℕ => (∏ k ∈ Finset.range m, f k) * ∏ k ∈ Finset.range N, f (m + k))
        atTop (𝓝 ((∏ k ∈ Finset.range m, f k) * ∏' k : ℕ, f (m + k))) :=
      hmul_tail.hasProd.tendsto_prod_nat.const_mul _
    have ht1' : Tendsto (fun N : ℕ => (∏ k ∈ Finset.range m, f k) * ∏ k ∈ Finset.range N, f (m + k))
        atTop (𝓝 (∏' k : ℕ, f k)) :=
      ht1.congr fun N => Finset.prod_range_add f m N
    have heq : (∏' k : ℕ, f k) = (∏ k ∈ Finset.range m, f k) * ∏' k : ℕ, f (m + k) :=
      tendsto_nhds_unique ht1' ht2
    change (∏' k : ℕ, f k) = P.eval q * T q
    rw [heq]
    congr 1
    simp [P, f, Polynomial.eval_prod]
  have hPne : ∀ q ∈ Metric.ball (0 : ℂ) 1, P.eval q ≠ 0 := by
    intro q hq
    have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    simp only [P, Polynomial.eval_prod, Finset.prod_ne_zero_iff, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    intro k _
    have hne : (1 : ℂ) - q ^ (k + 1) ≠ 0 := by
      refine sub_ne_zero.mpr fun h1 => ?_
      have hnorm : ‖q ^ (k + 1)‖ = 1 := by rw [← h1, norm_one]
      rw [norm_pow] at hnorm
      have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq1 (Nat.succ_ne_zero k)
      linarith
    exact pow_ne_zero 24 hne
  have hTdiff : DifferentiableOn ℂ T (Metric.ball 0 1) := by
    have hdiv : DifferentiableOn ℂ (fun q => DProd q / P.eval q) (Metric.ball 0 1) :=
      (differentiableOn_tprod_one_sub_pow_pow 24).div P.differentiable.differentiableOn hPne
    refine hdiv.congr fun q hq => ?_
    rw [hsplit hq, mul_div_cancel_left₀ _ (hPne q hq)]
  have hT0 : T 0 = 1 := by simp [T]
  have hT_bound : ∀ {r : ℝ}, 0 < r → r ≤ (1 : ℝ) / (2 : ℝ) ^ 26 → ∀ q : ℂ, ‖q‖ = r →
      ‖T q - 1‖ ≤ (2 : ℝ) ^ 26 * r ^ (m + 1) := by
    intro r hr0 hr1 q hqr
    have hr_half : r ≤ 1 / 2 := le_trans hr1 (by norm_num)
    let u : ℕ → ℂ := fun k => (1 - q ^ (m + k + 1)) ^ 24 - 1
    have hu_bound : ∀ k : ℕ, ‖u k‖ ≤ (2 : ℝ) ^ 24 * r ^ (m + k + 1) := fun k => by
      have hqk : ‖q ^ (m + k + 1)‖ ≤ 1 / 2 := by
        rw [norm_pow, hqr]
        exact le_trans (pow_le_of_le_one hr0.le (by linarith) (Nat.succ_ne_zero _)) hr_half
      simpa only [u, norm_pow, hqr] using norm_one_sub_pow_24_sub_one_le hqk
    have hgeom : Summable (fun k : ℕ => (2 : ℝ) ^ 24 * r ^ (m + k + 1)) := by
      have h := summable_geometric_of_lt_one hr0.le (by linarith : r < 1)
      have heq : (fun k : ℕ => (2 : ℝ) ^ 24 * r ^ (m + k + 1)) =
          fun k : ℕ => ((2 : ℝ) ^ 24 * r ^ (m + 1)) * r ^ k := by
        ext k; rw [show m + k + 1 = (m + 1) + k by omega, pow_add]; ring
      rw [heq]; exact h.mul_left _
    have hu_sum : Summable (fun k => ‖u k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu_bound hgeom
    have hsum_le : ∑' k : ℕ, ‖u k‖ ≤ (2 : ℝ) ^ 25 * r ^ (m + 1) := by
      calc ∑' k : ℕ, ‖u k‖
          ≤ ∑' k : ℕ, (2 : ℝ) ^ 24 * r ^ (m + k + 1) :=
            hu_sum.tsum_le_tsum hu_bound hgeom
        _ = ((2 : ℝ) ^ 24 * r ^ (m + 1)) * ∑' k : ℕ, r ^ k := by
            rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
            rw [show m + k + 1 = (m + 1) + k by omega, pow_add]; ring
        _ = ((2 : ℝ) ^ 24 * r ^ (m + 1)) * (1 - r)⁻¹ := by
            rw [tsum_geometric_of_lt_one hr0.le (by linarith)]
        _ ≤ ((2 : ℝ) ^ 24 * r ^ (m + 1)) * 2 := by
            gcongr
            rw [inv_le_comm₀ (by linarith) two_pos]; linarith
        _ = (2 : ℝ) ^ 25 * r ^ (m + 1) := by ring
    have hsum_le1 : ∑' k : ℕ, ‖u k‖ ≤ 1 := by
      have hrm : r ^ (m + 1) ≤ r := pow_le_of_le_one hr0.le (by linarith) (Nat.succ_ne_zero m)
      calc ∑' k : ℕ, ‖u k‖ ≤ (2 : ℝ) ^ 25 * r ^ (m + 1) := hsum_le
        _ ≤ (2 : ℝ) ^ 25 * r := by gcongr
        _ ≤ (2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 26) := by gcongr
        _ ≤ 1 := by norm_num
    have hTu : T q = ∏' k : ℕ, (1 + u k) := by
      unfold T; refine tprod_congr fun k => ?_; dsimp [u]; ring
    rw [hTu]
    calc ‖(∏' k : ℕ, (1 + u k)) - 1‖
        ≤ Real.exp (∑' k : ℕ, ‖u k‖) - 1 := norm_tprod_one_add_sub_one_le hu_sum
      _ ≤ 2 * (∑' k : ℕ, ‖u k‖) :=
          exp_sub_one_le_two_mul (tsum_nonneg fun _ => norm_nonneg _) hsum_le1
      _ ≤ 2 * ((2 : ℝ) ^ 25 * r ^ (m + 1)) := by gcongr
      _ = (2 : ℝ) ^ 26 * r ^ (m + 1) := by ring
  have hT_deriv_zero : ∀ j : ℕ, 1 ≤ j → j ≤ m → iteratedDeriv j T 0 = 0 := by
    intro j hj1 hjm
    have hTsub : DifferentiableOn ℂ (fun q => T q - 1) (Metric.ball 0 1) :=
      hTdiff.sub (differentiableOn_const 1)
    have hderiv_eq : iteratedDeriv j T 0 = iteratedDeriv j (fun q => T q - 1) 0 := by
      have hsub : (fun q => T q - 1) = T - fun _ => (1 : ℂ) := rfl
      rw [hsub, iteratedDeriv_sub ((hTdiff.analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self one_pos)).contDiffAt)
        contDiffAt_const, iteratedDeriv_const, if_neg (by omega), sub_zero]
    rw [hderiv_eq]
    suffices h0 : ‖iteratedDeriv j (fun q => T q - 1) 0‖ ≤ 0 from
      norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    have hle : ∀ r : ℝ, 0 < r → r ≤ (1 : ℝ) / (2 : ℝ) ^ 26 →
        ‖iteratedDeriv j (fun q => T q - 1) 0‖ ≤ (j.factorial : ℝ) * (2 : ℝ) ^ 26 * r ^ (m + 1 - j) := by
      intro r hr0 hr1
      have hrlt : r < 1 := lt_of_le_of_lt hr1 (by norm_num)
      have hci := (hTsub.mono (Metric.closedBall_subset_ball hrlt)).circleIntegral_one_div_sub_center_pow_smul hr0 j
      simp only [sub_zero, smul_eq_mul, one_div] at hci
      have hci' : iteratedDeriv j (fun q => T q - 1) 0 =
          ((j.factorial : ℂ) / (2 * π * I)) * ∮ z in C(0, r), (z ^ (j + 1))⁻¹ * (T z - 1) := by
        rw [hci]
        have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        field_simp [Complex.two_pi_I_ne_zero, hfac]
      rw [hci', norm_mul, norm_div, Complex.norm_natCast, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hcb : ‖∮ z in C(0, r), (z ^ (j + 1))⁻¹ * (T z - 1)‖ ≤
          2 * π * r * ((r ^ (j + 1))⁻¹ * ((2 : ℝ) ^ 26 * r ^ (m + 1))) := by
        refine circleIntegral.norm_integral_le_of_norm_le_const hr0.le fun z hz => ?_
        have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        rw [norm_mul, norm_inv, norm_pow, hzr]
        exact mul_le_mul_of_nonneg_left (hT_bound hr0 hr1 z hzr) (by positivity)
      calc (j.factorial : ℝ) / (2 * π) * ‖∮ z in C(0, r), (z ^ (j + 1))⁻¹ * (T z - 1)‖
          ≤ (j.factorial : ℝ) / (2 * π) * (2 * π * r * ((r ^ (j + 1))⁻¹ * ((2 : ℝ) ^ 26 * r ^ (m + 1)))) := by
            gcongr
        _ = (j.factorial : ℝ) * (2 : ℝ) ^ 26 * (r ^ (m + 1) / r ^ j) := by
            field_simp [Real.pi_ne_zero, hr0.ne']; ring
        _ = (j.factorial : ℝ) * (2 : ℝ) ^ 26 * r ^ (m + 1 - j) := by
            rw [div_eq_mul_inv, ← pow_sub₀ _ hr0.ne' (by omega)]
    have htend : Tendsto (fun k : ℕ => (j.factorial : ℝ) * (2 : ℝ) ^ 26 *
        ((1 / ((2 : ℝ) ^ 26 * ((k : ℝ) + 1))) ^ (m + 1 - j))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((2 : ℝ) ^ 26 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
        have hnat : Tendsto (fun k : ℕ => (2 : ℝ) ^ 26 * ((k : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
        exact tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hnat
      have h2 : Tendsto (fun k : ℕ => ((1 : ℝ) / ((2 : ℝ) ^ 26 * ((k : ℝ) + 1))) ^ (m + 1 - j))
          atTop (𝓝 ((0 : ℝ) ^ (m + 1 - j))) := h1.pow _
      rw [zero_pow (by omega)] at h2
      simpa using h2.const_mul ((j.factorial : ℝ) * (2 : ℝ) ^ 26)
    refine ge_of_tendsto' htend fun k => ?_
    refine hle (1 / ((2 : ℝ) ^ 26 * ((k : ℝ) + 1))) (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 26 by positivity]
  have hD_eq : iteratedDeriv m (cuspFunction 1 DFun) 0 = iteratedDeriv m (fun q => P.eval q * T q) 0 := by
    have hmem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
    have hEq : Set.EqOn (cuspFunction 1 DFun) (fun q => P.eval q * T q) (Metric.ball 0 1) :=
      DFun_cuspFunction_eqOn.trans hsplit
    rw [← iteratedDerivWithin_of_isOpen Metric.isOpen_ball hmem,
      ← iteratedDerivWithin_of_isOpen Metric.isOpen_ball hmem]
    exact iteratedDerivWithin_congr hEq hmem
  have hP_contDiff : ContDiffAt ℂ m (fun q : ℂ => P.eval q) 0 := by
    have hev : (fun q : ℂ => P.eval q) = fun q : ℂ => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * q ^ i :=
      funext fun q => Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _) q
    rw [hev]
    exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (contDiffAt_id.pow i)
  have hD_prod : iteratedDeriv m (fun q => P.eval q * T q) 0 = iteratedDeriv m (fun q => P.eval q) 0 := by
    change iteratedDeriv m ((fun q => P.eval q) * T) 0 = _
    rw [iteratedDeriv_mul hP_contDiff
      ((hTdiff.analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self one_pos)).contDiffAt)]
    rw [Finset.sum_eq_single m]
    · simp [hT0]
    · intro i hi hne
      have hi_le : i < m := by
        have := Finset.mem_range.mp hi; omega
      have h0 := hT_deriv_zero (m - i) (by omega) (by omega)
      simp [h0]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  have hP_deriv : iteratedDeriv m (fun q => P.eval q) 0 = (m.factorial : ℂ) * P.coeff m := by
    let N : ℕ := max (P.natDegree + 1) (m + 1)
    have heval : (fun q : ℂ => P.eval q) = fun q : ℂ => ∑ i ∈ Finset.range N, P.coeff i * q ^ i := by
      ext q
      exact Polynomial.eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) q
    rw [heval, iteratedDeriv_fun_sum (fun i _ => contDiffAt_const.mul (contDiffAt_id.pow i))]
    have hmem : m ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    rw [Finset.sum_eq_single m]
    · rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_at_zero, if_pos rfl, mul_comm]
    · intro i _ hne
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_at_zero, if_neg hne, mul_zero]
    · intro h; exact absurd hmem h
  rw [UpperHalfPlane.qExpansion_coeff, hD_eq, hD_prod, hP_deriv]
  have hfac : ((m.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [inv_mul_cancel_left₀ hfac]
  simp only [OMA.S_oeis_a000521.D, PowerSeries.coeff_mk]
  have hP_map : P = (∏ k ∈ Finset.range m, (1 - Polynomial.X ^ (k + 1) : Polynomial ℤ) ^ 24).map (Int.castRingHom ℂ) := by
    simp [P, Polynomial.map_prod]
  rw [hP_map, Polynomial.coeff_map]
  have hpoly_ps : ∀ (Q : Polynomial ℤ),
      PowerSeries.coeff (R := ℤ) m (Q : PowerSeries ℤ) = Q.coeff m := fun Q => Polynomial.coeff_coe Q m
  have hcoe : (∏ k ∈ Finset.range m, (1 - PowerSeries.X ^ (k + 1) : PowerSeries ℤ) ^ 24) =
      ((∏ k ∈ Finset.range m, (1 - Polynomial.X ^ (k + 1) : Polynomial ℤ) ^ 24 : Polynomial ℤ) : PowerSeries ℤ) := by
    change _ = Polynomial.coeToPowerSeries.ringHom (∏ k ∈ Finset.range m, (1 - Polynomial.X ^ (k + 1) : Polynomial ℤ) ^ 24)
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_pow, map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [hcoe, hpoly_ps]
  simp

lemma qExpansion_DFun :
    qExpansion 1 DFun = OMA.S_oeis_a000521.D.map (Int.castRingHom ℂ) := by
  ext m
  rw [qExpansion_DFun_coeff, PowerSeries.coeff_map]
  simp

lemma qExpansion_qjFun :
    qExpansion 1 qjFun = OMA.S_oeis_a000521.qj.map (Int.castRingHom ℂ) := by
  have hE4_an : AnalyticAt ℂ (cuspFunction 1 E4Fun) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E4Fun one_pos one_mem_strictPeriods_SL
  have hD_an : AnalyticAt ℂ (cuspFunction 1 DFun) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos DFun_periodic DFun_mdiff DFun_isBoundedAtImInfty
  have hqj_an : AnalyticAt ℂ (cuspFunction 1 qjFun) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos qjFun_periodic qjFun_mdiff qjFun_isBoundedAtImInfty
  have hmul : qExpansion 1 qjFun * qExpansion 1 DFun = (qExpansion 1 E4Fun) ^ 3 := by
    rw [← UpperHalfPlane.qExpansion_mul hqj_an hD_an]
    have hfn : (qjFun * DFun : ℍ → ℂ) = (E4Fun : ℍ → ℂ) * ((E4Fun : ℍ → ℂ) * (E4Fun : ℍ → ℂ)) := by
      ext z; change qjFun z * DFun z = E4Fun z * (E4Fun z * E4Fun z)
      rw [qjFun_mul_DFun z]; ring
    rw [hfn]
    have hE42_an : AnalyticAt ℂ (cuspFunction 1 ((E4Fun : ℍ → ℂ) * (E4Fun : ℍ → ℂ))) 0 := by
      rw [UpperHalfPlane.cuspFunction_mul hE4_an.continuousAt hE4_an.continuousAt]
      exact hE4_an.mul hE4_an
    rw [UpperHalfPlane.qExpansion_mul hE4_an hE42_an, UpperHalfPlane.qExpansion_mul hE4_an hE4_an]
    ring
  rw [qExpansion_DFun, qExpansion_E4Fun] at hmul
  have hD0 : PowerSeries.constantCoeff OMA.S_oeis_a000521.D = (↑(1 : ℤˣ) : ℤ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [OMA.S_oeis_a000521.D]
  have hDinv : OMA.S_oeis_a000521.D * PowerSeries.invOfUnit OMA.S_oeis_a000521.D 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 hD0
  have hDinv_map : (OMA.S_oeis_a000521.D.map (Int.castRingHom ℂ)) *
      ((PowerSeries.invOfUnit OMA.S_oeis_a000521.D 1).map (Int.castRingHom ℂ)) = 1 := by
    rw [← map_mul, hDinv, map_one]
  calc qExpansion 1 qjFun
      = qExpansion 1 qjFun * ((OMA.S_oeis_a000521.D.map (Int.castRingHom ℂ)) *
          ((PowerSeries.invOfUnit OMA.S_oeis_a000521.D 1).map (Int.castRingHom ℂ))) := by
        rw [hDinv_map, mul_one]
    _ = (qExpansion 1 qjFun * (OMA.S_oeis_a000521.D.map (Int.castRingHom ℂ))) *
          ((PowerSeries.invOfUnit OMA.S_oeis_a000521.D 1).map (Int.castRingHom ℂ)) := by ring
    _ = (OMA.S_oeis_a000521.E4.map (Int.castRingHom ℂ)) ^ 3 *
          ((PowerSeries.invOfUnit OMA.S_oeis_a000521.D 1).map (Int.castRingHom ℂ)) := by rw [hmul]
    _ = OMA.S_oeis_a000521.qj.map (Int.castRingHom ℂ) := by
        unfold OMA.S_oeis_a000521.qj; rw [map_mul, map_pow]

theorem a_eq_horizontal_integral (n : ℕ) {y : ℝ} (hy : 0 < y) :
    (OMA.S_oeis_a000521.a n : ℂ) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2),
        jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ *
          Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I)) := by
  have hcoef : (OMA.S_oeis_a000521.a n : ℂ) = (qExpansion 1 qjFun).coeff (n + 1) := by
    rw [qExpansion_qjFun, PowerSeries.coeff_map]; rfl
  rw [hcoef, UpperHalfPlane.qExpansion_coeff_eq_intervalIntegral one_pos qjFun_periodic
    qjFun_mdiff qjFun_isBoundedAtImInfty (n + 1) hy]
  simp only [Complex.ofReal_one, div_one, one_mul, UpperHalfPlane.coe_I]
  let g : ℝ → ℂ := fun u =>
    jFun ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩ *
      Complex.exp (-2 * π * I * (n : ℂ) * ((u : ℂ) + (y : ℂ) * I))
  have hg_eq : ∀ u : ℝ,
      (Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * I) ^ (n + 1))⁻¹ *
        qjFun ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩ = g u := fun u => by
    unfold qjFun g
    have hq_ne : Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have hq_inv : (Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * I) ^ n)⁻¹ =
        Complex.exp (-2 * π * I * (n : ℂ) * ((u : ℂ) + (y : ℂ) * I)) := by
      simp only [Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; ring
    change (Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * I) ^ (n + 1))⁻¹ *
      (Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * I) * jFun _) = _
    have hcancel : (Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * I) ^ (n + 1))⁻¹ *
        Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * I) =
        (Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * I) ^ n)⁻¹ := by
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq_ne, mul_one]
    rw [← mul_assoc, hcancel, hq_inv, mul_comm]
  have hg_per : Function.Periodic g 1 := fun u => by
    unfold g
    have h1 : ((u + 1 : ℝ) : ℂ) + (y : ℂ) * I = ((u : ℂ) + (y : ℂ) * I) + 1 := by push_cast; ring
    have hj : jFun ⟨((u + 1 : ℝ) : ℂ) + (y : ℂ) * I, by simpa using hy⟩ =
        jFun ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩ := by
      have hper := jFun_periodic_one ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩
      have hpt : (⟨((u + 1 : ℝ) : ℂ) + (y : ℂ) * I, by simpa using hy⟩ : ℍ) =
          ⟨(⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩ : ℍ) + 1, by simpa using hy⟩ := by
        ext; exact h1
      rw [hpt]; exact hper
    have he : Complex.exp (-2 * π * I * (n : ℂ) * (((u + 1 : ℝ) : ℂ) + (y : ℂ) * I)) =
        Complex.exp (-2 * π * I * (n : ℂ) * ((u : ℂ) + (y : ℂ) * I)) := by
      rw [h1, mul_add, mul_one, Complex.exp_add]
      have hexp1 : Complex.exp (-2 * π * I * (n : ℂ)) = 1 := by
        rw [show (-2 * π * I * (n : ℂ)) = ((-n : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-n)
      rw [hexp1, mul_one]
    rw [hj, he]
  have hcongr : ∫ u in (0 : ℝ)..1,
      (Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * I) ^ (n + 1))⁻¹ *
        qjFun ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩ = ∫ u in (0 : ℝ)..1, g u :=
    intervalIntegral.integral_congr fun u _ => hg_eq u
  have hlhs_congr : (∫ u in (0 : ℝ)..1,
      (Periodic.qParam 1 ((u : ℂ) + (y : ℂ) * I) ^ (n + 1))⁻¹ *
        qjFun ⟨(u : ℂ) + (y : ℂ) * I, by simpa using hy⟩) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), g x := by
    rw [hcongr]
    have hshift := hg_per.intervalIntegral_add_eq (-1 / 2 : ℝ) (0 : ℝ)
    simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hshift.symm
  refine Eq.trans ?_ (hlhs_congr.trans (by simp [g]))
  exact intervalIntegral.integral_congr fun u _ => by rw [one_div]

/-! ### 1.5 Explicit fundamental-domain bound `‖j(w) - e^{-2πiw}‖ ≤ 2500` for `Im w ≥ √3 / 2` -/

lemma pow_four_le_sixteen_mul_six_pow (m : ℕ) (hm : 2 ≤ m) :
    (m : ℝ) ^ 4 ≤ 16 * (6 : ℝ) ^ (m - 2) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k : ℝ) + 1) ^ 4 ≤ 6 * (k : ℝ) ^ 4 := by
      have : 0 ≤ (k : ℝ) - 2 := by linarith
      nlinarith [sq_nonneg ((k : ℝ) - 2), sq_nonneg (k : ℝ)]
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
    calc ((k : ℝ) + 1) ^ 4 ≤ 6 * (k : ℝ) ^ 4 := hstep
      _ ≤ 6 * (16 * (6 : ℝ) ^ (k - 2)) := by gcongr
      _ = 16 * (6 : ℝ) ^ (k - 2 + 1) := by rw [pow_succ]; ring

lemma exp_neg_pi_mul_sqrt_three_le :
    Real.exp (-(Real.pi * Real.sqrt 3)) ≤ 1 / 228 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsq3 : (1.732 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hprod : (544 / 100 : ℝ) ≤ Real.pi * Real.sqrt 3 := by nlinarith
  have hexp : (228 : ℝ) ≤ Real.exp (544 / 100) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 544 / 100) (by norm_num) 15)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Real.exp_neg]
  calc (Real.exp (Real.pi * Real.sqrt 3))⁻¹
      ≤ (Real.exp (544 / 100))⁻¹ := inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hprod)
    _ ≤ (228 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
    _ = 1 / 228 := by norm_num

theorem norm_jFun_sub_inv_q_le {w : ℍ} (hw : Real.sqrt 3 / 2 ≤ w.im) :
    ‖jFun w - Complex.exp (-2 * π * I * (w : ℂ))‖ ≤ 2500 := by
  let q : ℂ := Periodic.qParam 1 w
  have hq_norm : ‖q‖ = Real.exp (-2 * π * w.im) := by
    simp [q, Periodic.qParam, Complex.norm_exp]
  have hq_pos : 0 < ‖q‖ := by rw [hq_norm]; exact Real.exp_pos _
  have hq_le : ‖q‖ ≤ 1 / 228 := by
    rw [hq_norm]
    refine le_trans (Real.exp_le_exp.mpr ?_) exp_neg_pi_mul_sqrt_three_le
    nlinarith [Real.pi_pos]
  have hq_lt1 : ‖q‖ < 1 := lt_of_le_of_lt hq_le (by norm_num)
  -- Step 1: bound `‖E4Fun w - 1‖ ≤ 258 * ‖q‖`
  have hE4_sub : ‖E4Fun w - 1‖ ≤ 258 * ‖q‖ := by
    have hqexp := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide) w
    change E4Fun w = _ at hqexp
    rw [bernoulli_four_eq] at hqexp
    have hsub : E4Fun w - 1 = 240 * ∑' m : ℕ, (ArithmeticFunction.sigma 3 (m + 1) : ℂ) * q ^ (m + 1) := by
      have h1 : E4Fun w - 1 = 240 * ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * Complex.exp (2 * π * I * w) ^ (n : ℤ) := by
        rw [hqexp]; push_cast; ring
      rw [h1]; congr 1
      have hsum : ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * Complex.exp (2 * π * I * w) ^ (n : ℤ) =
          ∑' m : ℕ, (ArithmeticFunction.sigma 3 (m + 1) : ℂ) * Complex.exp (2 * π * I * w) ^ (m + 1) := by
        rw [← Equiv.tsum_eq (Equiv.pnatEquivNat.symm)]
        refine tsum_congr fun m => ?_
        simp only [Equiv.pnatEquivNat, Equiv.coe_fn_symm_mk, Nat.succPNat_coe, zpow_natCast]
      rw [hsum]
      refine tsum_congr fun m => ?_
      simp [q, Periodic.qParam]
    rw [hsub, norm_mul, Complex.norm_ofNat]
    have hdom_sum : Summable (fun m : ℕ => (ArithmeticFunction.sigma 3 (m + 1) : ℝ) * ‖q‖ ^ (m + 1)) := by
      have h := EisensteinSeries.summable_sigma_mul_cexp_pow (k := 4) (by norm_num) w
      have h' := (summable_nat_add_iff 1).mpr h.norm
      refine h'.congr fun m => ?_
      simp [q, Periodic.qParam, norm_pow]
    have htsum_le : ‖∑' m : ℕ, (ArithmeticFunction.sigma 3 (m + 1) : ℂ) * q ^ (m + 1)‖ ≤
        ∑' m : ℕ, (ArithmeticFunction.sigma 3 (m + 1) : ℝ) * ‖q‖ ^ (m + 1) := by
      refine le_trans (norm_tsum_le_tsum_norm ?_) (le_of_eq ?_)
      · exact hdom_sum.congr fun m => by simp [norm_pow]
      · refine tsum_congr fun m => by simp [norm_pow]
    have hsplit_sum : ∑' m : ℕ, (ArithmeticFunction.sigma 3 (m + 1) : ℝ) * ‖q‖ ^ (m + 1) =
        ‖q‖ + ∑' m : ℕ, (ArithmeticFunction.sigma 3 (m + 2) : ℝ) * ‖q‖ ^ (m + 2) := by
      rw [hdom_sum.tsum_eq_zero_add]
      simp [ArithmeticFunction.sigma_one]
    have htail_dom : Summable (fun m : ℕ => 16 * ‖q‖ ^ 2 * (6 * ‖q‖) ^ m) :=
      (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
    have htail_le : ∑' m : ℕ, (ArithmeticFunction.sigma 3 (m + 2) : ℝ) * ‖q‖ ^ (m + 2) ≤
        16 * ‖q‖ ^ 2 * (1 - 6 * ‖q‖)⁻¹ := by
      have hle_pt : ∀ m : ℕ, (ArithmeticFunction.sigma 3 (m + 2) : ℝ) * ‖q‖ ^ (m + 2) ≤ 16 * ‖q‖ ^ 2 * (6 * ‖q‖) ^ m := fun m => by
        have hsig : (ArithmeticFunction.sigma 3 (m + 2) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 4 := by
          exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 3 (m + 2)
        have hpow4 := pow_four_le_sixteen_mul_six_pow (m + 2) (by omega)
        simp only [Nat.add_sub_cancel] at hpow4
        calc (ArithmeticFunction.sigma 3 (m + 2) : ℝ) * ‖q‖ ^ (m + 2)
            ≤ (16 * (6 : ℝ) ^ m) * ‖q‖ ^ (m + 2) :=
              mul_le_mul_of_nonneg_right (le_trans hsig hpow4) (by positivity)
          _ = 16 * ‖q‖ ^ 2 * (6 * ‖q‖) ^ m := by rw [mul_pow, pow_add]; ring
      calc ∑' m : ℕ, (ArithmeticFunction.sigma 3 (m + 2) : ℝ) * ‖q‖ ^ (m + 2)
          ≤ ∑' m : ℕ, 16 * ‖q‖ ^ 2 * (6 * ‖q‖) ^ m :=
            ((summable_nat_add_iff 1).mpr hdom_sum).tsum_le_tsum hle_pt htail_dom
        _ = 16 * ‖q‖ ^ 2 * (1 - 6 * ‖q‖)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    have htail_num : 16 * ‖q‖ ^ 2 * (1 - 6 * ‖q‖)⁻¹ ≤ (16 / 222 : ℝ) * ‖q‖ := by
      have h1 : (222 / 228 : ℝ) ≤ 1 - 6 * ‖q‖ := by linarith
      have hinv : (1 - 6 * ‖q‖)⁻¹ ≤ 228 / 222 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc 16 * ‖q‖ ^ 2 * (1 - 6 * ‖q‖)⁻¹
          = (16 * ‖q‖ * (1 - 6 * ‖q‖)⁻¹) * ‖q‖ := by ring
        _ ≤ (16 * (1 / 228) * (228 / 222)) * ‖q‖ := by gcongr
        _ = (16 / 222 : ℝ) * ‖q‖ := by ring
    calc (240 : ℝ) * ‖∑' m : ℕ, (ArithmeticFunction.sigma 3 (m + 1) : ℂ) * q ^ (m + 1)‖
        ≤ 240 * (‖q‖ + (16 / 222 : ℝ) * ‖q‖) := by linarith
      _ ≤ 258 * ‖q‖ := by nlinarith
  have hE4_norm : ‖E4Fun w‖ ≤ 214 / 100 := by
    have h1 : ‖E4Fun w‖ ≤ 1 + ‖E4Fun w - 1‖ := by
      simpa using norm_add_le (1 : ℂ) (E4Fun w - 1)
    linarith
  have hE4_cube_sub : ‖(E4Fun w) ^ 3 - 1‖ ≤ 2000 * ‖q‖ := by
    have hfac : (E4Fun w) ^ 3 - 1 = (E4Fun w - 1) * ((E4Fun w) ^ 2 + E4Fun w + 1) := by ring
    rw [hfac, norm_mul]
    have hq2 : ‖(E4Fun w) ^ 2 + E4Fun w + 1‖ ≤ 775 / 100 := by
      calc ‖(E4Fun w) ^ 2 + E4Fun w + 1‖
          ≤ ‖(E4Fun w) ^ 2 + E4Fun w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖E4Fun w‖ ^ 2 + ‖E4Fun w‖ + 1 := by
            rw [norm_one]
            have h2 := norm_add_le ((E4Fun w) ^ 2) (E4Fun w)
            rw [norm_pow] at h2
            linarith
        _ ≤ (214 / 100) ^ 2 + (214 / 100) + 1 := by gcongr
        _ ≤ 775 / 100 := by norm_num
    calc ‖E4Fun w - 1‖ * ‖(E4Fun w) ^ 2 + E4Fun w + 1‖
        ≤ (258 * ‖q‖) * (775 / 100) := by gcongr
      _ ≤ 2000 * ‖q‖ := by nlinarith
  -- Step 2: bound `‖(DProd q)⁻¹ - 1‖ ≤ 50 * ‖q‖` and `‖(DProd q)⁻¹‖ ≤ 12 / 10`
  let g : ℂ := ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹
  have h1_mul : Multipliable (fun k : ℕ => 1 - q ^ (k + 1)) := by
    have hs : Summable (fun k : ℕ => -q ^ (k + 1)) := by
      refine Summable.neg ?_
      simpa only [pow_succ'] using (summable_geometric_of_norm_lt_one hq_lt1).mul_left q
    simpa only [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hs
  have h1_ne : (∏' k : ℕ, (1 - q ^ (k + 1))) ≠ 0 := by
    intro h0
    have hD0 : DProd q = 0 := by
      unfold DProd
      rw [h1_mul.tprod_pow, h0, zero_pow (by norm_num)]
    exact DProd_ne_zero hq_lt1 hD0
  have hDinv_eq : (DProd q)⁻¹ = g ^ 24 := by
    unfold DProd g
    rw [h1_mul.tprod_pow, ← inv_pow, ← h1_mul.tprod_inv₀ h1_ne]
  have hg_sub : ‖g - 1‖ ≤ (21 / 20 : ℝ) * ‖q‖ := by
    let v : ℕ → ℂ := fun k => q ^ (k + 1) / (1 - q ^ (k + 1))
    have hv_eq : ∀ k : ℕ, (1 - q ^ (k + 1))⁻¹ = 1 + v k := fun k => by
      have hne : 1 - q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr fun heq => by
        have hn : ‖q ^ (k + 1)‖ = 1 := by rw [← heq, norm_one]
        rw [norm_pow] at hn
        have hlt : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (Nat.succ_ne_zero k)
        linarith
      dsimp [v]; field_simp [hne]; ring
    have hv_bound : ∀ k : ℕ, ‖v k‖ ≤ (1 - ‖q‖)⁻¹ * ‖q‖ ^ (k + 1) := fun k => by
      dsimp [v]; rw [norm_div, norm_pow]
      have hlo : 1 - ‖q‖ ≤ ‖1 - q ^ (k + 1)‖ := by
        have h1 : 1 - ‖q ^ (k + 1)‖ ≤ ‖1 - q ^ (k + 1)‖ := by
          simpa using norm_sub_norm_le (1 : ℂ) (q ^ (k + 1))
        rw [norm_pow] at h1
        have hle : ‖q‖ ^ (k + 1) ≤ ‖q‖ := pow_le_of_le_one hq_pos.le hq_lt1.le (Nat.succ_ne_zero k)
        linarith
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hlo) (by positivity)
    have hgeom : Summable (fun k : ℕ => (1 - ‖q‖)⁻¹ * ‖q‖ ^ (k + 1)) := by
      have h := summable_geometric_of_lt_one hq_pos.le hq_lt1
      simpa only [pow_succ'] using (h.mul_left ‖q‖).mul_left (1 - ‖q‖)⁻¹
    have hv_sum : Summable (fun k => ‖v k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hv_bound hgeom
    have htsum_v : ∑' k : ℕ, ‖v k‖ ≤ (101 / 100 : ℝ) * ‖q‖ := by
      calc ∑' k : ℕ, ‖v k‖
          ≤ ∑' k : ℕ, (1 - ‖q‖)⁻¹ * ‖q‖ ^ (k + 1) := hv_sum.tsum_le_tsum hv_bound hgeom
        _ = (1 - ‖q‖)⁻¹ * ‖q‖ * (1 - ‖q‖)⁻¹ := by
            simp_rw [pow_succ', ← mul_assoc, tsum_mul_left]
            rw [tsum_geometric_of_lt_one hq_pos.le hq_lt1]
        _ ≤ (228 / 227) * ‖q‖ * (228 / 227) := by
            have hinv : (1 - ‖q‖)⁻¹ ≤ 228 / 227 := by
              rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
            gcongr
        _ ≤ (101 / 100 : ℝ) * ‖q‖ := by nlinarith
    have hg_eq : g = ∏' k : ℕ, (1 + v k) := tprod_congr hv_eq
    rw [hg_eq]
    have hs1 : ∑' k : ℕ, ‖v k‖ ≤ 1 / 200 := by linarith
    have hexp_b := Real.exp_bound (x := ∑' k : ℕ, ‖v k‖)
      (by rw [abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]; linarith) (n := 2) (by norm_num)
    have h2 : Real.exp (∑' k : ℕ, ‖v k‖) - 1 ≤ (102 / 100 : ℝ) * (∑' k : ℕ, ‖v k‖) := by
      have habs := (abs_le.mp (by simpa [Finset.sum_range_succ, Nat.factorial] using hexp_b)).2
      have hnn : 0 ≤ ∑' k : ℕ, ‖v k‖ := tsum_nonneg fun k => norm_nonneg (v k)
      nlinarith
    calc ‖(∏' k : ℕ, (1 + v k)) - 1‖
        ≤ Real.exp (∑' k : ℕ, ‖v k‖) - 1 := norm_tprod_one_add_sub_one_le hv_sum
      _ ≤ (102 / 100 : ℝ) * (∑' k : ℕ, ‖v k‖) := h2
      _ ≤ (102 / 100 : ℝ) * ((101 / 100 : ℝ) * ‖q‖) := by gcongr
      _ ≤ (21 / 20 : ℝ) * ‖q‖ := by nlinarith
  have hg_norm : ‖g‖ ≤ 101 / 100 := by
    have h1 : ‖g‖ ≤ 1 + ‖g - 1‖ := by simpa using norm_add_le (1 : ℂ) (g - 1)
    linarith
  have hDinv_sub : ‖(DProd q)⁻¹ - 1‖ ≤ 35 * ‖q‖ := by
    rw [hDinv_eq]
    have hfac : g ^ 24 - 1 = (g - 1) * ∑ i ∈ Finset.range 24, g ^ i := by
      have := geom_sum_mul g 24; linear_combination -this
    rw [hfac, norm_mul]
    have hsum_g : ‖∑ i ∈ Finset.range 24, g ^ i‖ ≤ 32 := by
      calc ‖∑ i ∈ Finset.range 24, g ^ i‖
          ≤ ∑ i ∈ Finset.range 24, ‖g‖ ^ i := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => by rw [norm_pow])
        _ ≤ ∑ i ∈ Finset.range 24, (101 / 100 : ℝ) ^ i :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) hg_norm i
        _ ≤ 32 := by norm_num [Finset.sum_range_succ]
    calc ‖g - 1‖ * ‖∑ i ∈ Finset.range 24, g ^ i‖
        ≤ ((21 / 20 : ℝ) * ‖q‖) * 32 := by gcongr
      _ ≤ 35 * ‖q‖ := by nlinarith
  have hDinv_norm : ‖(DProd q)⁻¹‖ ≤ 12 / 10 := by
    have h1 : ‖(DProd q)⁻¹‖ ≤ 1 + ‖(DProd q)⁻¹ - 1‖ := by
      simpa using norm_add_le (1 : ℂ) ((DProd q)⁻¹ - 1)
    linarith
  -- Step 3: combine for `jFun w - q⁻¹`
  have hinvq : Complex.exp (-2 * π * I * (w : ℂ)) = q⁻¹ := by
    simp only [q, Periodic.qParam, ofReal_one, div_one, ← Complex.exp_neg]
    congr 1; ring
  have hj_eq : jFun w - q⁻¹ = q⁻¹ * (((E4Fun w) ^ 3 - 1) * (DProd q)⁻¹ + ((DProd q)⁻¹ - 1)) := by
    have h1 : jFun w = q⁻¹ * ((E4Fun w) ^ 3 * (DProd q)⁻¹) := by
      unfold jFun
      rw [discriminant_eq_qParam_mul_DFun w]
      change (E4Fun w) ^ 3 / (q * DProd q) = _
      rw [div_eq_mul_inv, mul_inv]; ring
    rw [h1]; ring
  rw [hinvq, hj_eq, norm_mul, norm_inv]
  have hinner : ‖((E4Fun w) ^ 3 - 1) * (DProd q)⁻¹ + ((DProd q)⁻¹ - 1)‖ ≤ 2500 * ‖q‖ := by
    calc ‖((E4Fun w) ^ 3 - 1) * (DProd q)⁻¹ + ((DProd q)⁻¹ - 1)‖
        ≤ ‖(E4Fun w) ^ 3 - 1‖ * ‖(DProd q)⁻¹‖ + ‖(DProd q)⁻¹ - 1‖ := by
          have h1 := norm_add_le (((E4Fun w) ^ 3 - 1) * (DProd q)⁻¹) ((DProd q)⁻¹ - 1)
          rw [norm_mul] at h1
          exact h1
      _ ≤ (2000 * ‖q‖) * (12 / 10) + 35 * ‖q‖ := by gcongr
      _ ≤ 2500 * ‖q‖ := by nlinarith
  calc ‖q‖⁻¹ * ‖((E4Fun w) ^ 3 - 1) * (DProd q)⁻¹ + ((DProd q)⁻¹ - 1)‖
      ≤ ‖q‖⁻¹ * (2500 * ‖q‖) := by gcongr
    _ = 2500 := by field_simp [hq_pos.ne']
end Part1

section Part2
/-!
# Part 2: Rectangle-to-Bessel Laurent identity and elementary Gaussian Bessel asymptotic bound
-/


open Complex Real Filter Topology MeasureTheory
open scoped Real Topology

/-- The principal Bessel integrand `exp(2πi/τ - 2πinτ)`. -/
noncomputable def F_main (n : ℕ) (τ : ℂ) : ℂ :=
  Complex.exp (2 * π * I / τ - 2 * π * I * (n : ℂ) * τ)

/-- The leading Bessel `I₁` main term `(2π / √n) I₁(4π√n)`. -/
noncomputable def besselMain (n : ℕ) : ℝ :=
  (2 / Real.sqrt (n : ℝ)) *
    ∫ θ in (0 : ℝ)..π, Real.exp (4 * π * Real.sqrt (n : ℝ) * Real.cos θ) * Real.cos θ

/-- Normalization factor `scale(n) = exp(4π√n - 3/4 log n - log 2 / 2)`. -/
noncomputable def scaleOf (n : ℕ) : ℝ :=
  Real.exp (4 * π * Real.sqrt (n : ℝ) - (3 / 4) * Real.log (n : ℝ) - Real.log 2 / 2)

/-- Three-term asymptotic polynomial `d(n) = 1 - 3/(32π√n) - 15/(2048π²n)`. -/
noncomputable def dMain (n : ℕ) : ℝ :=
  1 - (3 / (32 * π)) / Real.sqrt (n : ℝ) - (15 / (2048 * π ^ 2)) / (n : ℝ)

lemma scaleOf_eq (n : ℕ) (hn : 1 ≤ n) :
    scaleOf n = Real.exp (4 * π * Real.sqrt (n : ℝ)) /
      (Real.sqrt 2 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq2 : Real.sqrt 2 = Real.exp (Real.log 2 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
  have hsqn : Real.sqrt (n : ℝ) = Real.exp (Real.log (n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]; ring_nf
  have hsqsqn : Real.sqrt (Real.sqrt (n : ℝ)) = Real.exp (Real.log (n : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hsn_pos, hsqn, Real.log_exp]; ring_nf
  have hden : Real.sqrt 2 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) =
      Real.exp (Real.log 2 / 2 + (3 / 4) * Real.log (n : ℝ)) := by
    rw [hsqsqn, hsq2, hsqn, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hden, ← Real.exp_sub]
  unfold scaleOf
  congr 1; ring

lemma scaleOf_pos (n : ℕ) : 0 < scaleOf n := Real.exp_pos _

/-! ### 2.1 Counterclockwise Rectangle & Circle Integrals via Laurent Series -/

noncomputable def rectIntegral (y : ℝ) (g : ℂ → ℂ) : ℂ :=
  (∫ x in (-1 / 2 : ℝ)..(1 / 2), g ((x : ℂ) - (y : ℂ) * I))
    + I * (∫ t in (-y)..y, g (1 / 2 + (t : ℂ) * I))
    - (∫ x in (-1 / 2 : ℝ)..(1 / 2), g ((x : ℂ) + (y : ℂ) * I))
    - I * (∫ t in (-y)..y, g (-1 / 2 + (t : ℂ) * I))

noncomputable def circInt (r : ℝ) (g : ℂ → ℂ) : ℂ :=
  ∫ φ in (0 : ℝ)..(2 * π),
    g ((r : ℂ) * Complex.exp ((φ : ℂ) * I)) * (I * (r : ℂ) * Complex.exp ((φ : ℂ) * I))

lemma hasDerivAt_line_re (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) + c) 1 x := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const c

lemma hasDerivAt_line_im (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => c + (s : ℂ) * I) I t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) (1 * I) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
  simpa using h1.const_add c

lemma hasDerivAt_comp_complex {f : ℂ → ℂ} {g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (g t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f (g s)) (f' * g') t := by
  have h1 : HasFDerivAt (f ∘ g)
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g')) t :=
    (hf.hasFDerivAt.restrictScalars ℝ).comp t hg.hasFDerivAt
  have hclm : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ).comp
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g') =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' * g') := by
    ext
    simp [mul_comm]
  rw [hclm] at h1
  have h2 : HasDerivAt (f ∘ g) (f' * g') t := by simpa using h1.hasDerivAt
  exact h2

lemma rectIntegral_zpow_of_ne_neg_one {p : ℤ} (hp : p ≠ -1) {y : ℝ} (hy : 0 < y) :
    rectIntegral y (fun τ => τ ^ p) = 0 := by
  have hp1 : ((p + 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show p + 1 ≠ 0 by omega)
  let G : ℂ → ℂ := fun τ => τ ^ (p + 1) / ((p + 1 : ℤ) : ℂ)
  have hG : ∀ τ : ℂ, τ ≠ 0 → HasDerivAt G (τ ^ p) τ := fun τ hτ => by
    have h1 := hasDerivAt_zpow (p + 1) τ (Or.inl hτ)
    have h2 : HasDerivAt G ((((p + 1 : ℤ) : ℂ) * τ ^ (p + 1 - 1)) / ((p + 1 : ℤ) : ℂ)) τ :=
      h1.div_const _
    refine h2.congr_deriv ?_
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hp1]
  have hbot : ∫ x in (-1 / 2 : ℝ)..(1 / 2), ((x : ℂ) - (y : ℂ) * I) ^ p =
      G (1 / 2 - (y : ℂ) * I) - G (-1 / 2 - (y : ℂ) * I) := by
    have hd : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ => G ((t : ℂ) + (-(y : ℂ) * I))) (((x : ℂ) - (y : ℂ) * I) ^ p) x := fun x _ => by
      have hne : (x : ℂ) + (-(y : ℂ) * I) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hc := hasDerivAt_comp_complex (g := fun t : ℝ => (t : ℂ) + (-(y : ℂ) * I))
        (hG _ hne) (hasDerivAt_line_re (-(y : ℂ) * I) x)
      refine hc.congr_deriv ?_
      simp [sub_eq_add_neg]
    have hint : IntervalIntegrable (fun x : ℝ => ((x : ℂ) - (y : ℂ) * I) ^ p) volume (-1 / 2) (1 / 2) := by
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      have hne : (x : ℂ) - (y : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      exact (ContinuousAt.zpow₀ ((Complex.continuous_ofReal.continuousAt).sub continuousAt_const)
        p (Or.inl hne)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa [sub_eq_add_neg] using hftc
  have htop : ∫ x in (-1 / 2 : ℝ)..(1 / 2), ((x : ℂ) + (y : ℂ) * I) ^ p =
      G (1 / 2 + (y : ℂ) * I) - G (-1 / 2 + (y : ℂ) * I) := by
    have hd : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ => G ((t : ℂ) + (y : ℂ) * I)) (((x : ℂ) + (y : ℂ) * I) ^ p) x := fun x _ => by
      have hne : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      simpa using hasDerivAt_comp_complex (g := fun t : ℝ => (t : ℂ) + (y : ℂ) * I)
        (hG _ hne) (hasDerivAt_line_re ((y : ℂ) * I) x)
    have hint : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I) ^ p) volume (-1 / 2) (1 / 2) := by
      refine ContinuousOn.intervalIntegrable fun x _ => ?_
      have hne : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      exact (ContinuousAt.zpow₀ ((Complex.continuous_ofReal.continuousAt).add continuousAt_const)
        p (Or.inl hne)).continuousWithinAt
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hright : I * ∫ t in (-y)..y, (1 / 2 + (t : ℂ) * I) ^ p =
      G (1 / 2 + (y : ℂ) * I) - G (1 / 2 - (y : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hd : ∀ t ∈ Set.uIcc (-y) y,
        HasDerivAt (fun s : ℝ => G (1 / 2 + (s : ℂ) * I)) (I * (1 / 2 + (t : ℂ) * I) ^ p) t := fun t _ => by
      have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; norm_num at this
      have hc := hasDerivAt_comp_complex (g := fun s : ℝ => (1 / 2 : ℂ) + (s : ℂ) * I)
        (hG _ hne) (hasDerivAt_line_im (1 / 2 : ℂ) t)
      exact hc.congr_deriv (mul_comm _ _)
    have hint : IntervalIntegrable (fun t : ℝ => I * (1 / 2 + (t : ℂ) * I) ^ p) volume (-y) y := by
      refine ContinuousOn.intervalIntegrable fun t _ => ?_
      have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; norm_num at this
      exact (continuousAt_const.mul (ContinuousAt.zpow₀
        (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const))
        p (Or.inl hne))).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa [sub_eq_add_neg] using hftc
  have hleft : I * ∫ t in (-y)..y, (-1 / 2 + (t : ℂ) * I) ^ p =
      G (-1 / 2 + (y : ℂ) * I) - G (-1 / 2 - (y : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hd : ∀ t ∈ Set.uIcc (-y) y,
        HasDerivAt (fun s : ℝ => G (-1 / 2 + (s : ℂ) * I)) (I * (-1 / 2 + (t : ℂ) * I) ^ p) t := fun t _ => by
      have hne : (-1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; norm_num at this
      have hc := hasDerivAt_comp_complex (g := fun s : ℝ => (-1 / 2 : ℂ) + (s : ℂ) * I)
        (hG _ hne) (hasDerivAt_line_im (-1 / 2 : ℂ) t)
      exact hc.congr_deriv (mul_comm _ _)
    have hint : IntervalIntegrable (fun t : ℝ => I * (-1 / 2 + (t : ℂ) * I) ^ p) volume (-y) y := by
      refine ContinuousOn.intervalIntegrable fun t _ => ?_
      have hne : (-1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; norm_num at this
      exact (continuousAt_const.mul (ContinuousAt.zpow₀
        (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt).mul continuousAt_const))
        p (Or.inl hne))).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa [sub_eq_add_neg] using hftc
  unfold rectIntegral
  rw [hbot, hright, htop, hleft]
  ring

lemma rectIntegral_zpow_neg_one {y : ℝ} (hy : 0 < y) :
    rectIntegral y (fun τ => τ ^ (-1 : ℤ)) = 2 * π * I := by
  have hint_bot : IntervalIntegrable (fun x : ℝ => ((x : ℂ) - (y : ℂ) * I)⁻¹) volume (-1 / 2) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable fun x _ => ?_
    have hne : (x : ℂ) - (y : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    exact ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).inv₀ hne).continuousWithinAt
  have hint_top : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹) volume (-1 / 2) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable fun x _ => ?_
    have hne : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this; linarith
    exact ((Complex.continuous_ofReal.continuousAt.add continuousAt_const).inv₀ hne).continuousWithinAt
  have hint_right : IntervalIntegrable (fun t : ℝ => (1 / 2 + (t : ℂ) * I)⁻¹) volume (-y) y := by
    refine ContinuousOn.intervalIntegrable fun t _ => ?_
    have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; norm_num at this
    exact ((continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).inv₀ hne).continuousWithinAt
  have hint_left : IntervalIntegrable (fun t : ℝ => (-1 / 2 + (t : ℂ) * I)⁻¹) volume (-y) y := by
    refine ContinuousOn.intervalIntegrable fun t _ => ?_
    have hne : (-1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; norm_num at this
    exact ((continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).inv₀ hne).continuousWithinAt
  have hhoriz : (∫ x in (-1 / 2 : ℝ)..(1 / 2), ((x : ℂ) - (y : ℂ) * I)⁻¹) -
      (∫ x in (-1 / 2 : ℝ)..(1 / 2), ((x : ℂ) + (y : ℂ) * I)⁻¹) =
      4 * I * (Real.arctan (1 / (2 * y)) : ℂ) := by
    rw [← intervalIntegral.integral_sub hint_bot hint_top]
    have hcongr : ∫ x in (-1 / 2 : ℝ)..(1 / 2), (((x : ℂ) - (y : ℂ) * I)⁻¹ - ((x : ℂ) + (y : ℂ) * I)⁻¹) =
        (2 * I) * ∫ x in (-1 / 2 : ℝ)..(1 / 2), ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have h1 : (x : ℂ) - (y : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have h3 : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        have : (0 : ℝ) < x ^ 2 + y ^ 2 := by positivity
        exact_mod_cast this.ne'
      push_cast; field_simp [h1, h2, h3]; ring_nf; simp
    rw [hcongr, intervalIntegral.integral_ofReal]
    have hreal : ∫ x in (-1 / 2 : ℝ)..(1 / 2), y / (x ^ 2 + y ^ 2) = 2 * Real.arctan (1 / (2 * y)) := by
      have hd : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun u : ℝ => Real.arctan (u / y)) (y / (x ^ 2 + y ^ 2)) x := fun x _ => by
        have h1 := (Real.hasDerivAt_arctan (x / y)).comp x ((hasDerivAt_id x).div_const y)
        refine h1.congr_deriv ?_
        have hden : 1 + (x / y) ^ 2 ≠ 0 := by positivity
        field_simp [hy.ne', hden]; ring
      have hint : IntervalIntegrable (fun x : ℝ => y / (x ^ 2 + y ^ 2)) volume (-1 / 2) (1 / 2) :=
        ContinuousOn.intervalIntegrable fun x _ =>
          (continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const)
            (show x ^ 2 + y ^ 2 ≠ 0 by positivity)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      rw [show (-1 / 2 : ℝ) / y = -(1 / (2 * y)) by ring,
        show (1 / 2 : ℝ) / y = 1 / (2 * y) by ring, Real.arctan_neg]
      ring
    rw [hreal]; push_cast; ring
  have hvert : I * (∫ t in (-y)..y, (1 / 2 + (t : ℂ) * I)⁻¹) -
      I * (∫ t in (-y)..y, (-1 / 2 + (t : ℂ) * I)⁻¹) =
      4 * I * (Real.arctan (2 * y) : ℂ) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_right hint_left]
    have hcongr : ∫ t in (-y)..y, ((1 / 2 + (t : ℂ) * I)⁻¹ - (-1 / 2 + (t : ℂ) * I)⁻¹) =
        ∫ t in (-y)..y, ((1 / ((1 / 4 : ℝ) + t ^ 2) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      have h1 : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; norm_num at this
      have h2 : (-1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; norm_num at this
      have h3 : (1 / 4 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
        have h3r : (1 / 4 : ℝ) + t ^ 2 ≠ 0 := by positivity
        have h3c : (((1 / 4 : ℝ) + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h3r
        simpa [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow] using h3c
      have hmul : ((1 / 2 : ℂ) + (t : ℂ) * I) * ((-1 / 2 : ℂ) + (t : ℂ) * I) =
          -((1 / 4 : ℂ) + (t : ℂ) ^ 2) := by
        linear_combination (t : ℂ) ^ 2 * Complex.I_sq
      calc ((1 / 2 : ℂ) + (t : ℂ) * I)⁻¹ - ((-1 / 2 : ℂ) + (t : ℂ) * I)⁻¹
          = ((-1 / 2 + (t : ℂ) * I) - (1 / 2 + (t : ℂ) * I)) /
              (((1 / 2 : ℂ) + (t : ℂ) * I) * ((-1 / 2 : ℂ) + (t : ℂ) * I)) := inv_sub_inv h1 h2
        _ = (-1 : ℂ) / (-((1 / 4 : ℂ) + (t : ℂ) ^ 2)) := by rw [hmul]; ring
        _ = ((1 / ((1 / 4 : ℝ) + t ^ 2) : ℝ) : ℂ) := by push_cast; field_simp [h3]
    rw [hcongr, intervalIntegral.integral_ofReal]
    have hreal : ∫ t in (-y)..y, 1 / ((1 / 4 : ℝ) + t ^ 2) = 4 * Real.arctan (2 * y) := by
      have hd : ∀ t ∈ Set.uIcc (-y) y,
          HasDerivAt (fun s : ℝ => 2 * Real.arctan (2 * s)) (1 / ((1 / 4 : ℝ) + t ^ 2)) t := fun t _ => by
        have h1 := ((Real.hasDerivAt_arctan (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul 2
        refine h1.congr_deriv ?_
        have hden : 1 + (2 * t) ^ 2 ≠ 0 := by positivity
        field_simp [hden]; ring
      have hint : IntervalIntegrable (fun t : ℝ => 1 / ((1 / 4 : ℝ) + t ^ 2)) volume (-y) y :=
        ContinuousOn.intervalIntegrable fun t _ =>
          (continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
            (show (1 / 4 : ℝ) + t ^ 2 ≠ 0 by positivity)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint,
        show 2 * (-y) = -(2 * y) by ring, Real.arctan_neg]
      ring
    rw [hreal]; push_cast; ring
  have hsum : rectIntegral y (fun τ => τ ^ (-1 : ℤ)) =
      4 * I * ((Real.arctan (1 / (2 * y)) + Real.arctan (2 * y) : ℝ) : ℂ) := by
    unfold rectIntegral
    simp only [zpow_neg_one]
    have hrearr : (∫ x in (-1 / 2 : ℝ)..(1 / 2), ((x : ℂ) - (y : ℂ) * I)⁻¹) +
        I * (∫ t in (-y)..y, (1 / 2 + (t : ℂ) * I)⁻¹) -
        (∫ x in (-1 / 2 : ℝ)..(1 / 2), ((x : ℂ) + (y : ℂ) * I)⁻¹) -
        I * (∫ t in (-y)..y, (-1 / 2 + (t : ℂ) * I)⁻¹) =
        ((∫ x in (-1 / 2 : ℝ)..(1 / 2), ((x : ℂ) - (y : ℂ) * I)⁻¹) -
          (∫ x in (-1 / 2 : ℝ)..(1 / 2), ((x : ℂ) + (y : ℂ) * I)⁻¹)) +
        (I * (∫ t in (-y)..y, (1 / 2 + (t : ℂ) * I)⁻¹) -
          I * (∫ t in (-y)..y, (-1 / 2 + (t : ℂ) * I)⁻¹)) := by ring
    rw [hrearr, hhoriz, hvert]; push_cast; ring
  rw [hsum]
  have harctan : Real.arctan (1 / (2 * y)) + Real.arctan (2 * y) = π / 2 := by
    rw [one_div, Real.arctan_inv_of_pos (by positivity : 0 < 2 * y)]
    ring
  rw [harctan]; push_cast; ring

lemma circInt_zpow {p : ℤ} {r : ℝ} (hr : 0 < r) :
    circInt r (fun τ => τ ^ p) = if p = -1 then 2 * π * I else 0 := by
  split_ifs with hp
  · subst hp
    unfold circInt
    have hcongr : ∫ φ in (0 : ℝ)..(2 * π),
        ((r : ℂ) * Complex.exp ((φ : ℂ) * I)) ^ (-1 : ℤ) * (I * (r : ℂ) * Complex.exp ((φ : ℂ) * I)) =
        ∫ _φ in (0 : ℝ)..(2 * π), I := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have he0 : Complex.exp ((φ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
      rw [zpow_neg_one]; field_simp [hr0, he0]
    rw [hcongr, intervalIntegral.integral_const]
    simp [Complex.real_smul, sub_zero]
  · have hp1 : ((p + 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show p + 1 ≠ 0 by omega)
    let G : ℂ → ℂ := fun τ => τ ^ (p + 1) / ((p + 1 : ℤ) : ℂ)
    have hG : ∀ φ : ℝ, HasDerivAt (fun t : ℝ => G ((r : ℂ) * Complex.exp ((t : ℂ) * I)))
        (((r : ℂ) * Complex.exp ((φ : ℂ) * I)) ^ p * (I * (r : ℂ) * Complex.exp ((φ : ℂ) * I))) φ := fun φ => by
      have hne : (r : ℂ) * Complex.exp ((φ : ℂ) * I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
      have h1 : HasDerivAt G (((r : ℂ) * Complex.exp ((φ : ℂ) * I)) ^ p) ((r : ℂ) * Complex.exp ((φ : ℂ) * I)) := by
        have hz := (hasDerivAt_zpow (p + 1) _ (Or.inl hne)).div_const ((p + 1 : ℤ) : ℂ)
        refine hz.congr_deriv ?_
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hp1]
      have h2 : HasDerivAt (fun t : ℝ => (r : ℂ) * Complex.exp ((t : ℂ) * I))
          (I * (r : ℂ) * Complex.exp ((φ : ℂ) * I)) φ := by
        have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * I) (1 * I) φ :=
          (Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const I
        have hexp := hasDerivAt_comp_complex (Complex.hasDerivAt_exp _) hlin
        have hmul := hexp.const_mul (r : ℂ)
        exact hmul.congr_deriv (by ring)
      exact hasDerivAt_comp_complex h1 h2
    have hint : IntervalIntegrable
        (fun φ : ℝ => ((r : ℂ) * Complex.exp ((φ : ℂ) * I)) ^ p * (I * (r : ℂ) * Complex.exp ((φ : ℂ) * I)))
        volume 0 (2 * π) := by
      refine ContinuousOn.intervalIntegrable fun φ _ => ?_
      have hne : (r : ℂ) * Complex.exp ((φ : ℂ) * I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
      exact ((ContinuousAt.zpow₀
        (continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))
        p (Or.inl hne)).mul
        (continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)))).continuousWithinAt
    unfold circInt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hG φ) hint]
    have h2pi : Complex.exp (((2 * π : ℝ) : ℂ) * I) = Complex.exp ((0 : ℂ) * I) := by
      push_cast; simp [Complex.exp_two_pi_mul_I]
    simp [G]

lemma intervalIntegral_tsum_of_norm_le {a b : ℝ} (hab : a ≤ b) (f : ℕ → ℝ → ℂ) (M : ℕ → ℝ)
    (hcont : ∀ k, ContinuousOn (f k) (Set.Icc a b))
    (hbound : ∀ k, ∀ t ∈ Set.Icc a b, ‖f k t‖ ≤ M k)
    (hM : Summable M) :
    ∫ t in a..b, (∑' k : ℕ, f k t) = ∑' k : ℕ, ∫ t in a..b, f k t := by
  have hM_nn : ∀ k, 0 ≤ M k := fun k => le_trans (norm_nonneg (f k a)) (hbound k a ⟨le_rfl, hab⟩)
  have htsum_pt : ∀ t ∈ Set.Icc a b, Summable (fun k => f k t) := fun t ht =>
    Summable.of_norm_bounded hM fun k => hbound k t ht
  have hunif : TendstoUniformlyOn (fun N t => ∑ k ∈ Finset.range N, f k t) (fun t => ∑' k, f k t)
      atTop (Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hrem : Tendsto (fun N : ℕ => ∑' k : ℕ, M (k + N)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (∑' k : ℕ, M k) - ∑ k ∈ Finset.range N, M k) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, M k)).sub hM.hasSum.tendsto_sum_nat
      refine h1.congr fun N => ?_
      have := hM.sum_add_tsum_nat_add N
      linarith
    filter_upwards [hrem.eventually (gt_mem_nhds hε)] with N hN t ht
    rw [dist_eq_norm]
    have hsub : (∑' k : ℕ, f k t) - ∑ k ∈ Finset.range N, f k t = ∑' k : ℕ, f (k + N) t := by
      have := (htsum_pt t ht).sum_add_tsum_nat_add N
      linear_combination -this
    rw [hsub]
    have hs_tail : Summable (fun k : ℕ => ‖f (k + N) t‖) :=
      ((summable_nat_add_iff N).mpr (htsum_pt t ht).norm)
    have hM_tail : Summable (fun k : ℕ => M (k + N)) := (summable_nat_add_iff N).mpr hM
    calc ‖∑' k : ℕ, f (k + N) t‖
        ≤ ∑' k : ℕ, ‖f (k + N) t‖ := norm_tsum_le_tsum_norm hs_tail
      _ ≤ ∑' k : ℕ, M (k + N) := hs_tail.tsum_le_tsum (fun k => hbound (k + N) t ht) hM_tail
      _ < ε := hN
  have hcont_N : ∀ N : ℕ, ContinuousOn (fun t => ∑ k ∈ Finset.range N, f k t) (Set.Icc a b) := fun N => by
    induction N with
    | zero => simpa using continuousOn_const
    | succ N ih =>
      have heq : (fun t => ∑ k ∈ Finset.range (N + 1), f k t) =
          fun t => (∑ k ∈ Finset.range N, f k t) + f N t := by
        ext t; exact Finset.sum_range_succ _ N
      rw [heq]
      exact ih.add (hcont N)
  have hcont_lim : ContinuousOn (fun t => ∑' k : ℕ, f k t) (Set.Icc a b) :=
    hunif.continuousOn (Filter.Frequently.of_forall hcont_N)
  have hint_lim : IntervalIntegrable (fun t => ∑' k : ℕ, f k t) volume a b := by
    rw [← Set.uIcc_of_le hab] at hcont_lim; exact hcont_lim.intervalIntegrable
  have hint_k : ∀ k, IntervalIntegrable (f k) volume a b := fun k => by
    have hk := hcont k; rw [← Set.uIcc_of_le hab] at hk; exact hk.intervalIntegrable
  have hsum_int : Summable (fun k => ∫ t in a..b, f k t) := by
    refine Summable.of_norm_bounded (hM.mul_left (b - a)) fun k => ?_
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := f k) (C := M k)
      fun t ht => hbound k t (by rw [Set.uIoc_of_le hab] at ht; exact Set.Ioc_subset_Icc_self ht)
    simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using h1
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ∫ t in a..b, f k t) atTop
      (𝓝 (∫ t in a..b, ∑' k : ℕ, f k t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrem : Tendsto (fun N : ℕ => (b - a) * ∑' k : ℕ, M (k + N)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => (∑' k : ℕ, M k) - ∑ k ∈ Finset.range N, M k) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, M k)).sub hM.hasSum.tendsto_sum_nat
      have h2 : Tendsto (fun N : ℕ => ∑' k : ℕ, M (k + N)) atTop (𝓝 0) :=
        h1.congr fun N => by linarith [hM.sum_add_tsum_nat_add N]
      simpa using h2.const_mul (b - a)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hrem) ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hint_N : IntervalIntegrable (fun t => ∑ k ∈ Finset.range N, f k t) volume a b := by
      have h := IntervalIntegrable.sum (Finset.range N) fun k _ => hint_k k
      have heq : (∑ i ∈ Finset.range N, f i) = fun t => ∑ k ∈ Finset.range N, f k t := by
        ext t; simp
      rwa [heq] at h
    rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_finsetSum (fun k _ => hint_k k),
      ← intervalIntegral.integral_sub hint_lim hint_N]
    have hpt : ∀ t ∈ Set.uIoc a b,
        ‖(∑' k : ℕ, f k t) - ∑ k ∈ Finset.range N, f k t‖ ≤ ∑' k : ℕ, M (k + N) := fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      have ht' := Set.Ioc_subset_Icc_self ht
      have hsub : (∑' k : ℕ, f k t) - ∑ k ∈ Finset.range N, f k t = ∑' k : ℕ, f (k + N) t := by
        have := (htsum_pt t ht').sum_add_tsum_nat_add N
        linear_combination -this
      rw [hsub]
      have hs_tail : Summable (fun k : ℕ => ‖f (k + N) t‖) :=
        ((summable_nat_add_iff N).mpr (htsum_pt t ht').norm)
      exact le_trans (norm_tsum_le_tsum_norm hs_tail)
        (hs_tail.tsum_le_tsum (fun k => hbound (k + N) t ht') ((summable_nat_add_iff N).mpr hM))
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at hle
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hab)
      (tsum_nonneg fun k => hM_nn (k + N)))] at hlt
    exact lt_of_le_of_lt hle hlt
  exact (tendsto_nhds_unique htend hsum_int.hasSum.tendsto_sum_nat)

lemma exp_eq_tsum_div_factorial (z : ℂ) :
    Complex.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℂ) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

lemma rectIntegral_eq_circInt_F_main (n : ℕ) {y r : ℝ} (hy : 0 < y) (hr : 0 < r) :
    rectIntegral y (F_main n) = circInt r (F_main n) := by
  let c0 : ℝ := min (min y (1 / 2)) r
  have hc0_pos : 0 < c0 := lt_min (lt_min hy (by norm_num)) hr
  let c1 : ℝ := max (1 / 2 + y) r
  have hc1_pos : 0 < c1 := lt_of_lt_of_le hr (le_max_right _ _)
  have hterm_eq : ∀ τ : ℂ, τ ≠ 0 →
      F_main n τ = ∑' k : ℕ, ((2 * π * I) ^ k / (k.factorial : ℂ)) *
        (τ ^ (-(k : ℤ)) * Complex.exp (-2 * π * I * (n : ℂ) * τ)) := fun τ hτ => by
    unfold F_main
    rw [sub_eq_add_neg, Complex.exp_add, exp_eq_tsum_div_factorial (2 * π * I / τ), ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [div_pow, zpow_neg, zpow_natCast]
    ring
  have hinner_eq : ∀ (k : ℕ) (τ : ℂ), τ ≠ 0 →
      τ ^ (-(k : ℤ)) * Complex.exp (-2 * π * I * (n : ℂ) * τ) =
        ∑' m : ℕ, ((-2 * π * I * (n : ℂ)) ^ m / (m.factorial : ℂ)) * τ ^ ((m : ℤ) - (k : ℤ)) := fun k τ hτ => by
    rw [exp_eq_tsum_div_factorial (-2 * π * I * (n : ℂ) * τ), ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [mul_pow, sub_eq_add_neg, zpow_add₀ hτ, zpow_natCast]
    ring
  -- Swap helper for any curve `γ : ℝ → ℂ` with `c0 ≤ ‖γ t‖ ≤ c1` on `[a, b]` and weight `w : ℝ → ℂ` with `‖w t‖ ≤ W`
  have hcurve : ∀ {a b : ℝ} (hab : a ≤ b) (γ w : ℝ → ℂ) (W : ℝ),
      ContinuousOn γ (Set.Icc a b) → ContinuousOn w (Set.Icc a b) →
      (∀ t ∈ Set.Icc a b, c0 ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ c1) →
      (∀ t ∈ Set.Icc a b, ‖w t‖ ≤ W) →
      ∫ t in a..b, F_main n (γ t) * w t =
        ∑' k : ℕ, ((2 * π * I) ^ k / (k.factorial : ℂ)) *
          ∑' m : ℕ, ((-2 * π * I * (n : ℂ)) ^ m / (m.factorial : ℂ)) *
            ∫ t in a..b, (γ t) ^ ((m : ℤ) - (k : ℤ)) * w t := by
    intro a b hab γ w W hγc hwc hγb hwb
    have hW_nn : 0 ≤ W := le_trans (norm_nonneg (w a)) (hwb a ⟨le_rfl, hab⟩)
    have hγne : ∀ t ∈ Set.Icc a b, γ t ≠ 0 := fun t ht h0 => by
      have := (hγb t ht).1; rw [h0, norm_zero] at this; linarith
    have h1 : ∫ t in a..b, F_main n (γ t) * w t =
        ∫ t in a..b, ∑' k : ℕ, ((2 * π * I) ^ k / (k.factorial : ℂ)) *
          ((γ t) ^ (-(k : ℤ)) * Complex.exp (-2 * π * I * (n : ℂ) * γ t) * w t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht
      rw [hterm_eq (γ t) (hγne t ht), ← tsum_mul_right]
      refine tsum_congr fun k => by ring
    rw [h1]
    have hM1 : Summable (fun k : ℕ => ((2 * π / c0) ^ k / (k.factorial : ℝ)) * (Real.exp (2 * π * (n : ℝ) * c1) * W)) :=
      (Real.summable_pow_div_factorial (2 * π / c0)).mul_right _
    rw [intervalIntegral_tsum_of_norm_le hab
      (fun k t => ((2 * π * I) ^ k / (k.factorial : ℂ)) *
        ((γ t) ^ (-(k : ℤ)) * Complex.exp (-2 * π * I * (n : ℂ) * γ t) * w t))
      (fun k => ((2 * π / c0) ^ k / (k.factorial : ℝ)) * (Real.exp (2 * π * (n : ℝ) * c1) * W))
      (fun k => continuousOn_const.mul ((((hγc.zpow₀ _ fun t ht => Or.inl (hγne t ht)).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hγc)))).mul hwc))
      (fun k t ht => by
        rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast,
          norm_mul, norm_mul, norm_zpow, zpow_neg, zpow_natCast]
        have hlo : ‖γ t‖⁻¹ ^ k ≤ c0⁻¹ ^ k := pow_le_pow_left₀ (by positivity)
          (inv_anti₀ hc0_pos (hγb t ht).1) k
        have hexp : ‖Complex.exp (-2 * π * I * (n : ℂ) * γ t)‖ ≤ Real.exp (2 * π * (n : ℝ) * c1) := by
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          have hre : (-2 * π * I * (n : ℂ) * γ t).re = 2 * π * (n : ℝ) * (γ t).im := by
            simp [Complex.mul_re, Complex.mul_im]
          rw [hre]
          have him : (γ t).im ≤ c1 := le_trans (Complex.im_le_norm (γ t)) (hγb t ht).2
          exact mul_le_mul_of_nonneg_left him (by positivity)
        have hinv : (2 * π) ^ k / (k.factorial : ℝ) * (‖γ t‖ ^ k)⁻¹ ≤ (2 * π / c0) ^ k / (k.factorial : ℝ) := by
          rw [div_pow]
          rw [inv_pow, inv_pow] at hlo
          calc (2 * π) ^ k / (k.factorial : ℝ) * (‖γ t‖ ^ k)⁻¹
              ≤ (2 * π) ^ k / (k.factorial : ℝ) * (c0 ^ k)⁻¹ := by gcongr
            _ = (2 * π) ^ k / c0 ^ k / (k.factorial : ℝ) := by ring
        calc (2 * π) ^ k / (k.factorial : ℝ) * ((‖γ t‖ ^ k)⁻¹ * ‖Complex.exp (-2 * π * I * (n : ℂ) * γ t)‖ * ‖w t‖)
            = ((2 * π) ^ k / (k.factorial : ℝ) * (‖γ t‖ ^ k)⁻¹) * (‖Complex.exp (-2 * π * I * (n : ℂ) * γ t)‖ * ‖w t‖) := by ring
          _ ≤ ((2 * π / c0) ^ k / (k.factorial : ℝ)) * (Real.exp (2 * π * (n : ℝ) * c1) * W) :=
              mul_le_mul hinv (mul_le_mul hexp (hwb t ht) (norm_nonneg _) (Real.exp_pos _).le)
                (by positivity) (by positivity))
      hM1]
    refine tsum_congr fun k => ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have h2 : ∫ t in a..b, (γ t) ^ (-(k : ℤ)) * Complex.exp (-2 * π * I * (n : ℂ) * γ t) * w t =
        ∫ t in a..b, ∑' m : ℕ, ((-2 * π * I * (n : ℂ)) ^ m / (m.factorial : ℂ)) *
          ((γ t) ^ ((m : ℤ) - (k : ℤ)) * w t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht
      rw [hinner_eq k (γ t) (hγne t ht), ← tsum_mul_right]
      refine tsum_congr fun m => by ring
    rw [h2]
    have hM2 : Summable (fun m : ℕ => ((2 * π * (n : ℝ) * c1) ^ m / (m.factorial : ℝ)) * (c0⁻¹ ^ k * W)) :=
      (Real.summable_pow_div_factorial (2 * π * (n : ℝ) * c1)).mul_right _
    rw [intervalIntegral_tsum_of_norm_le hab
      (fun m t => ((-2 * π * I * (n : ℂ)) ^ m / (m.factorial : ℂ)) * ((γ t) ^ ((m : ℤ) - (k : ℤ)) * w t))
      (fun m => ((2 * π * (n : ℝ) * c1) ^ m / (m.factorial : ℝ)) * (c0⁻¹ ^ k * W))
      (fun m => continuousOn_const.mul ((hγc.zpow₀ _ fun t ht => Or.inl (hγne t ht)).mul hwc))
      (fun m t ht => by
        rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, norm_mul, norm_neg,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
          mul_one, Complex.norm_natCast, Complex.norm_natCast, norm_mul, norm_zpow, sub_eq_add_neg,
          zpow_add₀ (lt_of_lt_of_le hc0_pos (hγb t ht).1).ne', zpow_natCast, zpow_neg, zpow_natCast]
        have hhi : ‖γ t‖ ^ m ≤ c1 ^ m := pow_le_pow_left₀ (norm_nonneg _) (hγb t ht).2 m
        have hlo : (‖γ t‖ ^ k)⁻¹ ≤ c0⁻¹ ^ k := by
          rw [inv_pow]; exact inv_anti₀ (pow_pos hc0_pos k) (pow_le_pow_left₀ hc0_pos.le (hγb t ht).1 k)
        calc (2 * π * (n : ℝ)) ^ m / (m.factorial : ℝ) * (‖γ t‖ ^ m * (‖γ t‖ ^ k)⁻¹ * ‖w t‖)
            = ((2 * π * (n : ℝ)) ^ m * ‖γ t‖ ^ m / (m.factorial : ℝ)) * ((‖γ t‖ ^ k)⁻¹ * ‖w t‖) := by ring
          _ ≤ ((2 * π * (n : ℝ)) ^ m * c1 ^ m / (m.factorial : ℝ)) * (c0⁻¹ ^ k * W) := by
              gcongr; exact hwb t ht
          _ = ((2 * π * (n : ℝ) * c1) ^ m / (m.factorial : ℝ)) * (c0⁻¹ ^ k * W) := by
              rw [mul_pow, mul_pow]; ring)
      hM2]
    refine tsum_congr fun m => ?_
    rw [intervalIntegral.integral_const_mul]
  -- Apply `hcurve` to the 4 edges of the rectangle and to the circle!
  have hbot := hcurve (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
    (fun x => (x : ℂ) - (y : ℂ) * I) (fun _ => 1) 1
    (Complex.continuous_ofReal.sub continuous_const).continuousOn continuousOn_const
    (fun x hx => ⟨by
        have h1 : y ≤ ‖(x : ℂ) - (y : ℂ) * I‖ := by
          have : |((x : ℂ) - (y : ℂ) * I).im| ≤ ‖(x : ℂ) - (y : ℂ) * I‖ := Complex.abs_im_le_norm _
          simpa [abs_of_pos hy] using this
        exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) h1,
      by
        have hx' : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        have h1 : ‖(x : ℂ) - (y : ℂ) * I‖ ≤ 1 / 2 + y := by
          calc ‖(x : ℂ) - (y : ℂ) * I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_sub_le _ _
            _ = |x| + y := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
            _ ≤ 1 / 2 + y := by linarith
        exact le_trans h1 (le_max_left _ _)⟩)
    (fun _ _ => by simp)
  have htop := hcurve (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
    (fun x => (x : ℂ) + (y : ℂ) * I) (fun _ => 1) 1
    (Complex.continuous_ofReal.add continuous_const).continuousOn continuousOn_const
    (fun x hx => ⟨by
        have h1 : y ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
          have : |((x : ℂ) + (y : ℂ) * I).im| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := Complex.abs_im_le_norm _
          simpa [abs_of_pos hy] using this
        exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) h1,
      by
        have hx' : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        have h1 : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ 1 / 2 + y := by
          calc ‖(x : ℂ) + (y : ℂ) * I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
            _ = |x| + y := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
            _ ≤ 1 / 2 + y := by linarith
        exact le_trans h1 (le_max_left _ _)⟩)
    (fun _ _ => by simp)
  have hright := hcurve (show -y ≤ y by linarith)
    (fun t => (1 / 2 : ℂ) + (t : ℂ) * I) (fun _ => I) 1
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn continuousOn_const
    (fun t ht => ⟨by
        have h1 : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
          have : |((1 / 2 : ℂ) + (t : ℂ) * I).re| ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := Complex.abs_re_le_norm _
          simpa using this
        exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) h1,
      by
        have ht' : |t| ≤ y := abs_le.mpr ht
        have h1 : ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ ≤ 1 / 2 + y := by
          calc ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
            _ = 1 / 2 + |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 1 / 2 + y := by linarith
        exact le_trans h1 (le_max_left _ _)⟩)
    (fun _ _ => by simp)
  have hleft := hcurve (show -y ≤ y by linarith)
    (fun t => (-1 / 2 : ℂ) + (t : ℂ) * I) (fun _ => I) 1
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn continuousOn_const
    (fun t ht => ⟨by
        have h1 : (1 / 2 : ℝ) ≤ ‖(-1 / 2 : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm ((-1 / 2 : ℂ) + (t : ℂ) * I)
          have hre : |((-1 / 2 : ℂ) + (t : ℂ) * I).re| = 1 / 2 := by simp; norm_num
          linarith
        exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) h1,
      by
        have ht' : |t| ≤ y := abs_le.mpr ht
        have h1 : ‖(-1 / 2 : ℂ) + (t : ℂ) * I‖ ≤ 1 / 2 + y := by
          calc ‖(-1 / 2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(-1 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
            _ = 1 / 2 + |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 1 / 2 + y := by linarith
        exact le_trans h1 (le_max_left _ _)⟩)
    (fun _ _ => by simp)
  have hcirc := hcurve (show (0 : ℝ) ≤ 2 * π by positivity)
    (fun φ => (r : ℂ) * Complex.exp ((φ : ℂ) * I))
    (fun φ => I * (r : ℂ) * Complex.exp ((φ : ℂ) * I)) r
    (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn
    (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn
    (fun φ _ => by
      have hnrm : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnrm]; exact ⟨min_le_right _ _, le_max_right _ _⟩)
    (fun φ _ => by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one])
  -- Each of the 4 outer and inner sums is summable, so we combine the 4 rectangle edges term-by-term!
  have hrect_term : ∀ p : ℤ, rectIntegral y (fun τ => τ ^ p) = circInt r (fun τ => τ ^ p) := fun p => by
    rw [circInt_zpow hr]
    split_ifs with hp
    · subst hp; exact rectIntegral_zpow_neg_one hy
    · exact rectIntegral_zpow_of_ne_neg_one hp hy
  -- Notice for any `k`, the inner sum over `m` has ONLY ONE nonzero term (`m = k - 1` when `1 ≤ k`) after combining!
  -- Rather than proving summability of 4 separate tsums, just prove summability of each of the 4 edges' double sums:
  have hS_inner : ∀ {a b : ℝ} (hab : a ≤ b) (γ w : ℝ → ℂ) (W : ℝ),
      (∀ t ∈ Set.Icc a b, c0 ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ c1) → (∀ t ∈ Set.Icc a b, ‖w t‖ ≤ W) →
      ∀ k : ℕ, Summable (fun m : ℕ => ((-2 * π * I * (n : ℂ)) ^ m / (m.factorial : ℂ)) *
        ∫ t in a..b, (γ t) ^ ((m : ℤ) - (k : ℤ)) * w t) := fun {a b} hab γ w W hγb hwb k => by
    have hW_nn : 0 ≤ W := le_trans (norm_nonneg (w a)) (hwb a ⟨le_rfl, hab⟩)
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (2 * π * (n : ℝ) * c1)).mul_right ((b - a) * (c0⁻¹ ^ k * W))) fun m => ?_
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, norm_mul, norm_neg,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, Complex.norm_natCast, Complex.norm_natCast]
    have hint : ‖∫ t in a..b, (γ t) ^ ((m : ℤ) - (k : ℤ)) * w t‖ ≤ (c1 ^ m * c0⁻¹ ^ k * W) * (b - a) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (f := fun t => (γ t) ^ ((m : ℤ) - (k : ℤ)) * w t)
        (C := c1 ^ m * c0⁻¹ ^ k * W) fun t ht => by
          rw [Set.uIoc_of_le hab] at ht
          have ht' := Set.Ioc_subset_Icc_self ht
          rw [norm_mul, norm_zpow, sub_eq_add_neg,
            zpow_add₀ (lt_of_lt_of_le hc0_pos (hγb t ht').1).ne', zpow_natCast, zpow_neg, zpow_natCast]
          have hhi : ‖γ t‖ ^ m ≤ c1 ^ m := pow_le_pow_left₀ (norm_nonneg _) (hγb t ht').2 m
          have hlo : (‖γ t‖ ^ k)⁻¹ ≤ c0⁻¹ ^ k := by
            rw [inv_pow]; exact inv_anti₀ (pow_pos hc0_pos k) (pow_le_pow_left₀ hc0_pos.le (hγb t ht').1 k)
          gcongr; exact hwb t ht'
      simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h1
    calc (2 * π * (n : ℝ)) ^ m / (m.factorial : ℝ) * ‖∫ t in a..b, (γ t) ^ ((m : ℤ) - (k : ℤ)) * w t‖
        ≤ (2 * π * (n : ℝ)) ^ m / (m.factorial : ℝ) * ((c1 ^ m * c0⁻¹ ^ k * W) * (b - a)) := by gcongr
      _ = ((2 * π * (n : ℝ) * c1) ^ m / (m.factorial : ℝ)) * ((b - a) * (c0⁻¹ ^ k * W)) := by
          rw [mul_pow]; ring
  have hS_outer : ∀ {a b : ℝ} (hab : a ≤ b) (γ w : ℝ → ℂ) (W : ℝ),
      (∀ t ∈ Set.Icc a b, c0 ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ c1) → (∀ t ∈ Set.Icc a b, ‖w t‖ ≤ W) →
      Summable (fun k : ℕ => ((2 * π * I) ^ k / (k.factorial : ℂ)) *
        ∑' m : ℕ, ((-2 * π * I * (n : ℂ)) ^ m / (m.factorial : ℂ)) *
          ∫ t in a..b, (γ t) ^ ((m : ℤ) - (k : ℤ)) * w t) := fun {a b} hab γ w W hγb hwb => by
    have hW_nn : 0 ≤ W := le_trans (norm_nonneg (w a)) (hwb a ⟨le_rfl, hab⟩)
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (2 * π / c0)).mul_right (Real.exp (2 * π * (n : ℝ) * c1) * ((b - a) * W))) fun k => ?_
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
    have hsum_m := hS_inner hab γ w W hγb hwb k
    have hdom_m : Summable (fun m : ℕ => ((2 * π * (n : ℝ) * c1) ^ m / (m.factorial : ℝ)) * ((b - a) * (c0⁻¹ ^ k * W))) :=
      (Real.summable_pow_div_factorial (2 * π * (n : ℝ) * c1)).mul_right _
    have hm_le : ‖∑' m : ℕ, ((-2 * π * I * (n : ℂ)) ^ m / (m.factorial : ℂ)) *
        ∫ t in a..b, (γ t) ^ ((m : ℤ) - (k : ℤ)) * w t‖ ≤
        Real.exp (2 * π * (n : ℝ) * c1) * ((b - a) * (c0⁻¹ ^ k * W)) := by
      calc ‖∑' m : ℕ, _‖
          ≤ ∑' m : ℕ, ‖((-2 * π * I * (n : ℂ)) ^ m / (m.factorial : ℂ)) *
              ∫ t in a..b, (γ t) ^ ((m : ℤ) - (k : ℤ)) * w t‖ := norm_tsum_le_tsum_norm hsum_m.norm
        _ ≤ ∑' m : ℕ, ((2 * π * (n : ℝ) * c1) ^ m / (m.factorial : ℝ)) * ((b - a) * (c0⁻¹ ^ k * W)) := by
            refine hsum_m.norm.tsum_le_tsum (fun m => ?_) hdom_m
            rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, norm_mul, norm_neg,
              Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
              mul_one, Complex.norm_natCast, Complex.norm_natCast]
            have hint : ‖∫ t in a..b, (γ t) ^ ((m : ℤ) - (k : ℤ)) * w t‖ ≤ (c1 ^ m * c0⁻¹ ^ k * W) * (b - a) := by
              have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
                (f := fun t => (γ t) ^ ((m : ℤ) - (k : ℤ)) * w t)
                (C := c1 ^ m * c0⁻¹ ^ k * W) fun t ht => by
                  rw [Set.uIoc_of_le hab] at ht
                  have ht' := Set.Ioc_subset_Icc_self ht
                  rw [norm_mul, norm_zpow, sub_eq_add_neg,
                    zpow_add₀ (lt_of_lt_of_le hc0_pos (hγb t ht').1).ne', zpow_natCast, zpow_neg, zpow_natCast]
                  have hhi : ‖γ t‖ ^ m ≤ c1 ^ m := pow_le_pow_left₀ (norm_nonneg _) (hγb t ht').2 m
                  have hlo : (‖γ t‖ ^ k)⁻¹ ≤ c0⁻¹ ^ k := by
                    rw [inv_pow]; exact inv_anti₀ (pow_pos hc0_pos k) (pow_le_pow_left₀ hc0_pos.le (hγb t ht').1 k)
                  gcongr; exact hwb t ht'
              simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h1
            calc (2 * π * (n : ℝ)) ^ m / (m.factorial : ℝ) * ‖∫ t in a..b, (γ t) ^ ((m : ℤ) - (k : ℤ)) * w t‖
                ≤ (2 * π * (n : ℝ)) ^ m / (m.factorial : ℝ) * ((c1 ^ m * c0⁻¹ ^ k * W) * (b - a)) := by gcongr
              _ = ((2 * π * (n : ℝ) * c1) ^ m / (m.factorial : ℝ)) * ((b - a) * (c0⁻¹ ^ k * W)) := by
                  rw [mul_pow]; ring
        _ = Real.exp (2 * π * (n : ℝ) * c1) * ((b - a) * (c0⁻¹ ^ k * W)) := by
            rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    calc (2 * π) ^ k / (k.factorial : ℝ) * ‖∑' m : ℕ, _‖
        ≤ (2 * π) ^ k / (k.factorial : ℝ) * (Real.exp (2 * π * (n : ℝ) * c1) * ((b - a) * (c0⁻¹ ^ k * W))) := by
          gcongr
      _ = ((2 * π / c0) ^ k / (k.factorial : ℝ)) * (Real.exp (2 * π * (n : ℝ) * c1) * ((b - a) * W)) := by
          rw [div_pow, inv_pow]; ring
  -- Now unfold `rectIntegral` and `circInt`, rewrite each of the 5 pieces with `hbot/hright/htop/hleft/hcirc`, and combine!
  have hright' : I * ∫ t in (-y)..y, F_main n (1 / 2 + (t : ℂ) * I) =
      ∫ t in (-y)..y, F_main n (1 / 2 + (t : ℂ) * I) * I := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
  have hleft' : I * ∫ t in (-y)..y, F_main n (-1 / 2 + (t : ℂ) * I) =
      ∫ t in (-y)..y, F_main n (-1 / 2 + (t : ℂ) * I) * I := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
  have hb_o := hS_outer (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num) (fun x => (x : ℂ) - (y : ℂ) * I) (fun _ => 1) 1
    (fun x hx => ⟨le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (by
      have := Complex.abs_im_le_norm ((x : ℂ) - (y : ℂ) * I); simpa [abs_of_pos hy] using this),
      le_trans (le_trans (norm_sub_le _ _) (by
        have hx' : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]; linarith)) (le_max_left _ _)⟩)
    (fun _ _ => by simp)
  have ht_o := hS_outer (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num) (fun x => (x : ℂ) + (y : ℂ) * I) (fun _ => 1) 1
    (fun x hx => ⟨le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (by
      have := Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I); simpa [abs_of_pos hy] using this),
      le_trans (le_trans (norm_add_le _ _) (by
        have hx' : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]; linarith)) (le_max_left _ _)⟩)
    (fun _ _ => by simp)
  have hr_o := hS_outer (show -y ≤ y by linarith) (fun t => (1 / 2 : ℂ) + (t : ℂ) * I) (fun _ => I) 1
    (fun t ht => ⟨le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (by
      have := Complex.abs_re_le_norm ((1 / 2 : ℂ) + (t : ℂ) * I); simpa using this),
      le_trans (le_trans (norm_add_le _ _) (by
        have ht' := abs_le.mpr ht; simp [Complex.norm_real, Real.norm_eq_abs]; linarith)) (le_max_left _ _)⟩)
    (fun _ _ => by simp)
  have hl_o := hS_outer (show -y ≤ y by linarith) (fun t => (-1 / 2 : ℂ) + (t : ℂ) * I) (fun _ => I) 1
    (fun t ht => ⟨le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (by
      have := Complex.abs_re_le_norm ((-1 / 2 : ℂ) + (t : ℂ) * I)
      have hre : |((-1 / 2 : ℂ) + (t : ℂ) * I).re| = 1 / 2 := by simp; norm_num
      linarith),
      le_trans (le_trans (norm_add_le _ _) (by
        have ht' := abs_le.mpr ht; simp [Complex.norm_real, Real.norm_eq_abs]; linarith)) (le_max_left _ _)⟩)
    (fun _ _ => by simp)
  simp only [mul_one] at hbot htop hb_o ht_o
  unfold rectIntegral circInt
  rw [hright', hleft', hbot, hright, htop, hleft, hcirc]
  rw [← hb_o.tsum_add hr_o, ← (hb_o.add hr_o).tsum_sub ht_o, ← ((hb_o.add hr_o).sub ht_o).tsum_sub hl_o]
  refine tsum_congr fun k => ?_
  have hb_i := hS_inner (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num) (fun x => (x : ℂ) - (y : ℂ) * I) (fun _ => 1) 1
    (fun x hx => ⟨le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (by
      have := Complex.abs_im_le_norm ((x : ℂ) - (y : ℂ) * I); simpa [abs_of_pos hy] using this),
      le_trans (le_trans (norm_sub_le _ _) (by
        have hx' : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]; linarith)) (le_max_left _ _)⟩)
    (fun _ _ => by simp) k
  have ht_i := hS_inner (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num) (fun x => (x : ℂ) + (y : ℂ) * I) (fun _ => 1) 1
    (fun x hx => ⟨le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (by
      have := Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I); simpa [abs_of_pos hy] using this),
      le_trans (le_trans (norm_add_le _ _) (by
        have hx' : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]; linarith)) (le_max_left _ _)⟩)
    (fun _ _ => by simp) k
  have hr_i := hS_inner (show -y ≤ y by linarith) (fun t => (1 / 2 : ℂ) + (t : ℂ) * I) (fun _ => I) 1
    (fun t ht => ⟨le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (by
      have := Complex.abs_re_le_norm ((1 / 2 : ℂ) + (t : ℂ) * I); simpa using this),
      le_trans (le_trans (norm_add_le _ _) (by
        have ht' := abs_le.mpr ht; simp [Complex.norm_real, Real.norm_eq_abs]; linarith)) (le_max_left _ _)⟩)
    (fun _ _ => by simp) k
  have hl_i := hS_inner (show -y ≤ y by linarith) (fun t => (-1 / 2 : ℂ) + (t : ℂ) * I) (fun _ => I) 1
    (fun t ht => ⟨le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (by
      have := Complex.abs_re_le_norm ((-1 / 2 : ℂ) + (t : ℂ) * I)
      have hre : |((-1 / 2 : ℂ) + (t : ℂ) * I).re| = 1 / 2 := by simp; norm_num
      linarith),
      le_trans (le_trans (norm_add_le _ _) (by
        have ht' := abs_le.mpr ht; simp [Complex.norm_real, Real.norm_eq_abs]; linarith)) (le_max_left _ _)⟩)
    (fun _ _ => by simp) k
  simp only [mul_one] at hb_i ht_i
  have hfac : ∀ A B C D E : ℂ, A * B + A * C - A * D - A * E = A * (B + C - D - E) := fun _ _ _ _ _ => by ring
  rw [hfac]
  congr 1
  rw [← hb_i.tsum_add hr_i, ← (hb_i.add hr_i).tsum_sub ht_i, ← ((hb_i.add hr_i).sub ht_i).tsum_sub hl_i]
  refine tsum_congr fun m => ?_
  rw [hfac]
  congr 1
  have hrm := hrect_term ((m : ℤ) - (k : ℤ))
  unfold rectIntegral circInt at hrm
  simp only [intervalIntegral.integral_mul_const] at hrm ⊢
  linear_combination hrm

lemma circInt_F_main_eq_neg_besselMain (n : ℕ) (hn : 1 ≤ n) :
    circInt (1 / Real.sqrt (n : ℝ)) (F_main n) = -(besselMain n : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  let z : ℝ := 4 * π * Real.sqrt (n : ℝ)
  have hz_pos : 0 < z := by positivity
  have hcongr : circInt (1 / Real.sqrt (n : ℝ)) (F_main n) =
      ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        ∫ φ in (0 : ℝ)..(2 * π),
          ((-(Real.exp (z * Real.sin φ) * Real.sin φ) : ℝ) : ℂ) +
          I * ((Real.exp (z * Real.sin φ) * Real.cos φ : ℝ) : ℂ) := by
    unfold circInt
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    unfold F_main
    have hexp_arg : 2 * π * I / (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I)) -
        2 * π * I * (n : ℂ) * (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I)) =
        ((z * Real.sin φ : ℝ) : ℂ) := by
      have hs0 : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hsqc : (n : ℂ) = (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) := by
        exact_mod_cast (by rw [← sq, hsq] : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))
      have heinv : (Complex.exp ((φ : ℂ) * I))⁻¹ = Complex.exp (-((φ : ℂ) * I)) :=
        (Complex.exp_neg _).symm
      have hsin : Complex.exp (-((φ : ℂ) * I)) - Complex.exp ((φ : ℂ) * I) =
          -2 * I * (Real.sin φ : ℂ) := by
        rw [show -((φ : ℂ) * I) = -(φ : ℂ) * I by ring, Complex.exp_mul_I, Complex.exp_mul_I]
        simp [Complex.cos_neg, Complex.sin_neg]; ring
      calc 2 * π * I / (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I)) -
            2 * π * I * (n : ℂ) * (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * I))
          = 2 * π * I * (Real.sqrt (n : ℝ) : ℂ) * ((Complex.exp ((φ : ℂ) * I))⁻¹ - Complex.exp ((φ : ℂ) * I)) := by
            rw [hsqc]; push_cast; field_simp [hs0, Complex.exp_ne_zero]
        _ = 2 * π * I * (Real.sqrt (n : ℝ) : ℂ) * (-2 * I * (Real.sin φ : ℂ)) := by
            rw [heinv, hsin]
        _ = ((z * Real.sin φ : ℝ) : ℂ) := by
            dsimp [z]; push_cast; ring_nf; simp [Complex.I_sq]
    rw [hexp_arg, ← Complex.ofReal_exp, Complex.exp_mul_I]
    push_cast; ring_nf; simp [Complex.I_sq]
  rw [hcongr]
  have hint1 : IntervalIntegrable (fun φ : ℝ => ((-(Real.exp (z * Real.sin φ) * Real.sin φ) : ℝ) : ℂ))
      volume 0 (2 * π) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_sin)).mul
      Real.continuous_sin).neg).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun φ : ℝ => I * ((Real.exp (z * Real.sin φ) * Real.cos φ : ℝ) : ℂ))
      volume 0 (2 * π) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_sin)).mul Real.continuous_cos))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have him0 : ∫ φ in (0 : ℝ)..(2 * π), Real.exp (z * Real.sin φ) * Real.cos φ = 0 := by
    have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t : ℝ => Real.exp (z * Real.sin t) / z) (Real.exp (z * Real.sin φ) * Real.cos φ) φ := fun φ _ => by
      have h1 := ((Real.hasDerivAt_exp (z * Real.sin φ)).comp φ
        ((Real.hasDerivAt_sin φ).const_mul z)).div_const z
      refine h1.congr_deriv ?_
      field_simp [hz_pos.ne']
    have hint : IntervalIntegrable (fun φ : ℝ => Real.exp (z * Real.sin φ) * Real.cos φ) volume 0 (2 * π) :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_sin)).mul Real.continuous_cos).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp [Real.sin_two_pi, Real.sin_zero]
  have hre : ∫ φ in (0 : ℝ)..(2 * π), -(Real.exp (z * Real.sin φ) * Real.sin φ) =
      -2 * ∫ θ in (0 : ℝ)..π, Real.exp (z * Real.cos θ) * Real.cos θ := by
    rw [intervalIntegral.integral_neg]
    have hper : Function.Periodic (fun φ : ℝ => Real.exp (z * Real.sin φ) * Real.sin φ) (2 * π) := fun φ => by
      simp [Real.sin_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-π / 2) 0
    simp only [zero_add] at hshift
    rw [show (-π / 2 : ℝ) + 2 * π = 3 * π / 2 by ring] at hshift
    rw [← hshift]
    have hsub : ∫ φ in (-π / 2 : ℝ)..(3 * π / 2), Real.exp (z * Real.sin φ) * Real.sin φ =
        ∫ θ in (-π : ℝ)..π, Real.exp (z * Real.cos θ) * Real.cos θ := by
      have hc := intervalIntegral.integral_comp_sub_left (fun φ => Real.exp (z * Real.sin φ) * Real.sin φ) (π / 2)
        (a := -π) (b := π)
      have h1 : π / 2 - π = -π / 2 := by ring
      have h2 : π / 2 - (-π) = 3 * π / 2 := by ring
      rw [h1, h2] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [Real.sin_pi_div_two_sub]
    rw [hsub]
    have heven : ∫ θ in (-π : ℝ)..π, Real.exp (z * Real.cos θ) * Real.cos θ =
        2 * ∫ θ in (0 : ℝ)..π, Real.exp (z * Real.cos θ) * Real.cos θ := by
      have hint_e : IntervalIntegrable (fun θ : ℝ => Real.exp (z * Real.cos θ) * Real.cos θ) volume (-π) 0 :=
        ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul Real.continuous_cos).intervalIntegrable _ _
      have hint_p : IntervalIntegrable (fun θ : ℝ => Real.exp (z * Real.cos θ) * Real.cos θ) volume 0 π :=
        ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul Real.continuous_cos).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_e hint_p]
      have hneg : ∫ θ in (-π : ℝ)..0, Real.exp (z * Real.cos θ) * Real.cos θ =
          ∫ θ in (0 : ℝ)..π, Real.exp (z * Real.cos θ) * Real.cos θ := by
        have h := intervalIntegral.integral_comp_neg
          (fun θ => Real.exp (z * Real.cos θ) * Real.cos θ) (a := (-π : ℝ)) (b := (0 : ℝ))
        simpa [Real.cos_neg] using h
      linarith
    linarith
  rw [him0, hre]
  unfold besselMain
  push_cast; ring

theorem horizontal_F_main_eq_besselMain (n : ℕ) (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2), F_main n ((x : ℂ) + (y : ℂ) * I)) =
      (besselMain n : ℂ)
        + (∫ x in (-1 / 2 : ℝ)..(1 / 2), F_main n ((x : ℂ) - (y : ℂ) * I))
        + I * (∫ t in (-y)..y, F_main n (1 / 2 + (t : ℂ) * I))
        - I * (∫ t in (-y)..y, F_main n (-1 / 2 + (t : ℂ) * I)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 := rectIntegral_eq_circInt_F_main n hy (show 0 < 1 / Real.sqrt (n : ℝ) by positivity)
  rw [circInt_F_main_eq_neg_besselMain n hn] at h1
  unfold rectIntegral at h1
  linear_combination -h1

/-! ### 2.2 Gaussian Moments on `(0, ∞)` and Elementary Bessel `I₁` Asymptotic Bound -/

lemma integrableOn_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-b * u ^ 2)) (Set.Ioi (0 : ℝ)) volume := by
  have hint_g : IntegrableOn (fun u : ℝ => Real.exp (-(b / 2) * u ^ 2)) (Set.Ioi (0 : ℝ)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).integrableOn
  let C : ℝ := ((k.factorial : ℝ) / (b / 2) ^ k) + 1
  refine (hint_g.const_mul C).mono'
    ((continuous_pow k |>.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu => ?_
  have hu0 : 0 ≤ u := le_of_lt hu
  rw [Real.norm_of_nonneg (by positivity)]
  have hbound : u ^ k ≤ C * Real.exp ((b / 2) * u ^ 2) := by
    by_cases hu1 : u ≤ 1
    · have h1 : u ^ k ≤ 1 := pow_le_one₀ hu0 hu1
      have h2 : 1 ≤ C := by dsimp [C]; linarith [show (0 : ℝ) ≤ (k.factorial : ℝ) / (b / 2) ^ k by positivity]
      have h3 : 1 ≤ Real.exp ((b / 2) * u ^ 2) := Real.one_le_exp (by positivity)
      nlinarith
    · push Not at hu1
      have hpow : u ^ k ≤ (u ^ 2) ^ k := by
        refine pow_le_pow_left₀ hu0 ?_ k
        nlinarith
      have hexp := Real.pow_div_factorial_le_exp ((b / 2) * u ^ 2) (by positivity) k
      have h1 : (u ^ 2) ^ k ≤ ((k.factorial : ℝ) / (b / 2) ^ k) * Real.exp ((b / 2) * u ^ 2) := by
        rw [mul_pow] at hexp
        have hpos : 0 < (b / 2) ^ k := by positivity
        have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        rw [div_le_iff₀ hfac] at hexp
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        nlinarith
      have h2 : ((k.factorial : ℝ) / (b / 2) ^ k) ≤ C := by dsimp [C]; linarith
      exact le_trans hpow (le_trans h1 (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le))
  calc u ^ k * Real.exp (-b * u ^ 2)
      ≤ (C * Real.exp ((b / 2) * u ^ 2)) * Real.exp (-b * u ^ 2) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = C * Real.exp (-(b / 2) * u ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma tendsto_pow_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Tendsto (fun R : ℝ => R ^ k * Real.exp (-b * R ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ k * Real.exp (-x)) atTop (𝓝 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun R : ℝ => b * R ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hb
  have hcomp : Tendsto (fun R : ℝ => (b * R ^ 2) ^ k * Real.exp (-(b * R ^ 2))) atTop (𝓝 0) :=
    h1.comp h2
  have hdom : Tendsto (fun R : ℝ => b⁻¹ ^ k * ((b * R ^ 2) ^ k * Real.exp (-(b * R ^ 2)))) atTop (𝓝 0) := by
    simpa using hcomp.const_mul (b⁻¹ ^ k)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hpow : R ^ k ≤ (R ^ 2) ^ k := pow_le_pow_left₀ (by linarith) (by nlinarith) k
    have hmul : b⁻¹ ^ k * (b * R ^ 2) ^ k = (R ^ 2) ^ k := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb.ne', one_pow, one_mul]
    rw [← mul_assoc, hmul, neg_mul]
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

lemma gaussian_moment_step {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k + 2) * Real.exp (-b * u ^ 2) =
      ((2 * (k : ℝ) + 1) / (2 * b)) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Real.exp (-b * u ^ 2) := by
  have hftc : ∀ R : ℝ, 0 ≤ R →
      2 * b * (∫ u in (0 : ℝ)..R, u ^ (2 * k + 2) * Real.exp (-b * u ^ 2)) =
        (2 * (k : ℝ) + 1) * (∫ u in (0 : ℝ)..R, u ^ (2 * k) * Real.exp (-b * u ^ 2)) -
          R ^ (2 * k + 1) * Real.exp (-b * R ^ 2) := fun R _ => by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun x : ℝ => x ^ (2 * k + 1) * Real.exp (-b * x ^ 2))
          ((2 * (k : ℝ) + 1) * (u ^ (2 * k) * Real.exp (-b * u ^ 2)) -
            2 * b * (u ^ (2 * k + 2) * Real.exp (-b * u ^ 2))) u := fun u _ => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) u := by
        simpa using hasDerivAt_pow (2 * k + 1) u
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-b * x ^ 2))
          (Real.exp (-b * u ^ 2) * (-b * (2 * u))) u := by
        have hsq : HasDerivAt (fun x : ℝ => -b * x ^ 2) (-b * (2 * u)) u := by
          simpa using (hasDerivAt_pow 2 u).const_mul (-b)
        exact (Real.hasDerivAt_exp _).comp u hsq
      refine (h1.mul h2).congr_deriv ?_
      push_cast; ring
    have hint1 : IntervalIntegrable (fun u : ℝ => (2 * (k : ℝ) + 1) * (u ^ (2 * k) * Real.exp (-b * u ^ 2)))
        volume 0 R :=
      (continuous_const.mul ((continuous_pow (2 * k)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u : ℝ => 2 * b * (u ^ (2 * k + 2) * Real.exp (-b * u ^ 2)))
        volume 0 R :=
      (continuous_const.mul ((continuous_pow (2 * k + 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))))).intervalIntegrable _ _
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero] at heq
    linarith
  have ht_lhs : Tendsto (fun R : ℝ => 2 * b * ∫ u in (0 : ℝ)..R, u ^ (2 * k + 2) * Real.exp (-b * u ^ 2))
      atTop (𝓝 (2 * b * ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k + 2) * Real.exp (-b * u ^ 2))) :=
    (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_pow_mul_exp_neg_mul_sq hb (2 * k + 2))
      tendsto_id).const_mul (2 * b)
  have ht_rhs : Tendsto (fun R : ℝ => (2 * (k : ℝ) + 1) * (∫ u in (0 : ℝ)..R, u ^ (2 * k) * Real.exp (-b * u ^ 2)) -
      R ^ (2 * k + 1) * Real.exp (-b * R ^ 2)) atTop
      (𝓝 ((2 * (k : ℝ) + 1) * (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * Real.exp (-b * u ^ 2)) - 0)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_pow_mul_exp_neg_mul_sq hb (2 * k))
      tendsto_id).const_mul (2 * (k : ℝ) + 1)).sub (tendsto_pow_mul_exp_neg_mul_sq_atTop hb (2 * k + 1))
  have heq_lim := tendsto_nhds_unique (ht_lhs.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; exact hftc R hR)) ht_rhs
  rw [sub_zero] at heq_lim
  have h2b : (2 * b : ℝ) ≠ 0 := by positivity
  rw [← mul_right_inj' h2b, heq_lim]
  rw [← mul_assoc, mul_div_cancel₀ _ h2b]

lemma gaussian_moments {b : ℝ} (hb : 0 < b) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u ^ 2) = Real.sqrt (π / b) / 2) ∧
    (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-b * u ^ 2) = Real.sqrt (π / b) / (4 * b)) ∧
    (∫ u in Set.Ioi (0 : ℝ), u ^ 4 * Real.exp (-b * u ^ 2) = 3 * Real.sqrt (π / b) / (8 * b ^ 2)) ∧
    (∫ u in Set.Ioi (0 : ℝ), u ^ 6 * Real.exp (-b * u ^ 2) = 15 * Real.sqrt (π / b) / (16 * b ^ 3)) := by
  have h0 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u ^ 2) = Real.sqrt (π / b) / 2 :=
    integral_gaussian_Ioi b
  have h2 : ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-b * u ^ 2) = Real.sqrt (π / b) / (4 * b) := by
    have hs := gaussian_moment_step hb 0
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, one_mul] at hs
    rw [hs, h0]; ring
  have h4 : ∫ u in Set.Ioi (0 : ℝ), u ^ 4 * Real.exp (-b * u ^ 2) = 3 * Real.sqrt (π / b) / (8 * b ^ 2) := by
    have hs := gaussian_moment_step hb 1
    simp only [Nat.cast_one] at hs
    rw [hs, h2]; ring
  have h6 : ∫ u in Set.Ioi (0 : ℝ), u ^ 6 * Real.exp (-b * u ^ 2) = 15 * Real.sqrt (π / b) / (16 * b ^ 3) := by
    have hs := gaussian_moment_step hb 2
    simp only [Nat.cast_ofNat] at hs
    rw [hs, h4]; ring
  exact ⟨h0, h2, h4, h6⟩

lemma poly_approx_bessel_kernel {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    0 ≤ (1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2) - (1 - 2 * w) / Real.sqrt (1 - w) ∧
    (1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2) - (1 - 2 * w) / Real.sqrt (1 - w) ≤ w ^ 3 := by
  have h1w : 0 < 1 - w := by linarith
  have hsq : 0 < Real.sqrt (1 - w) := Real.sqrt_pos.mpr h1w
  have hsq2 : Real.sqrt (1 - w) ^ 2 = 1 - w := Real.sq_sqrt h1w.le
  constructor
  · rw [sub_nonneg, div_le_iff₀ hsq]
    have hP : 0 ≤ 1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2 := by nlinarith
    have h12 : 0 ≤ 1 - 2 * w := by linarith
    have hsq_ineq : (1 - 2 * w) ^ 2 ≤ (1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2) ^ 2 * (1 - w) := by
      have hid : (1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2) ^ 2 * (1 - w) - (1 - 2 * w) ^ 2 =
          w ^ 3 * (7 / 8 - 95 / 64 * w - 25 / 64 * w ^ 2) := by ring
      have hfac : 0 ≤ 7 / 8 - 95 / 64 * w - 25 / 64 * w ^ 2 := by nlinarith
      nlinarith [pow_nonneg hw0 3]
    have hmul_sq : ((1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2) * Real.sqrt (1 - w)) ^ 2 =
        (1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2) ^ 2 * (1 - w) := by rw [mul_pow, hsq2]
    nlinarith [mul_nonneg hP hsq.le]
  · have h34 : (1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2) - (1 - 2 * w) / Real.sqrt (1 - w) ≤ (3 / 4 : ℝ) * w ^ 3 := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hsq]
      have hq : 0 ≤ 1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2 - (3 / 4 : ℝ) * w ^ 3 := by
        have hfac : 1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2 - (3 / 4 : ℝ) * w ^ 3 =
            (1 - 2 * w) * (1 + (1 / 2 : ℝ) * w + (3 / 8 : ℝ) * w ^ 2) := by ring
        rw [hfac]
        exact mul_nonneg (by linarith) (by positivity)
      have hsq_ineq : (1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2 - (3 / 4 : ℝ) * w ^ 3) ^ 2 * (1 - w) ≤
          (1 - 2 * w) ^ 2 := by
        have hid : (1 - 2 * w) ^ 2 -
            (1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2 - (3 / 4 : ℝ) * w ^ 3) ^ 2 * (1 - w) =
            w ^ 3 * (1 - 2 * w) ^ 2 * (5 / 8 + (15 / 64 : ℝ) * w + (9 / 64 : ℝ) * w ^ 2) := by ring
        have hpos : 0 ≤ w ^ 3 * (1 - 2 * w) ^ 2 * (5 / 8 + (15 / 64 : ℝ) * w + (9 / 64 : ℝ) * w ^ 2) := by
          positivity
        linarith
      have hmul_sq : ((1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2 - (3 / 4 : ℝ) * w ^ 3) * Real.sqrt (1 - w)) ^ 2 =
          (1 - (3 / 2 : ℝ) * w - (5 / 8 : ℝ) * w ^ 2 - (3 / 4 : ℝ) * w ^ 3) ^ 2 * (1 - w) := by
        rw [mul_pow, hsq2]
      have h12 : 0 ≤ 1 - 2 * w := by linarith
      nlinarith [mul_nonneg hq hsq.le]
    have hw3 : 0 ≤ w ^ 3 := pow_nonneg hw0 3
    linarith


private noncomputable def besselK (b u : ℝ) : ℝ :=
  Real.exp (-b * u ^ 2) * ((1 - 2 * u ^ 2) / Real.sqrt (1 - u ^ 2))

private noncomputable def besselP (u : ℝ) : ℝ :=
  1 - (3 / 2 : ℝ) * u ^ 2 - (5 / 8 : ℝ) * u ^ 4

lemma besselMain_subst (z : ℝ) :
    ∫ θ in (0 : ℝ)..(π / 2), Real.exp (z * Real.cos θ) * Real.cos θ =
      2 * Real.exp z * ∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselK (2 * z) u := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (θ / 2) / 2) θ := fun θ _ => by
    have h1 := (Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
    exact h1.congr_deriv (by ring)
  have hcont_d : ContinuousOn (fun θ : ℝ => Real.cos (θ / 2) / 2) (Set.uIcc 0 (π / 2)) :=
    (Real.continuous_cos.comp (continuous_id.div_const 2)).div_const 2 |>.continuousOn
  have hcont_K : ContinuousOn (besselK (2 * z))
      (Set.image (fun t : ℝ => Real.sin (t / 2)) (Set.uIcc 0 (π / 2))) := by
    have hK_Icc : ContinuousOn (besselK (2 * z)) (Set.Icc (0 : ℝ) (1 / Real.sqrt 2)) := by
      intro u hu
      have hu1 : 0 < 1 - u ^ 2 := by
        have : u ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
        linarith
      exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousAt.mul
        ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt.div
          (Real.continuous_sqrt.continuousAt.comp (continuous_const.sub (continuous_pow 2)).continuousAt)
          (Real.sqrt_pos.mpr hu1).ne')).continuousWithinAt
    refine hK_Icc.mono ?_
    rintro _ ⟨θ, hθ, rfl⟩
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hθ
    refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]), ?_⟩
    calc Real.sin (θ / 2) ≤ Real.sin (π / 4) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos])
            (by linarith [hθ.2, Real.pi_pos]) (by linarith [hθ.2])
      _ = 1 / Real.sqrt 2 := by
          rw [Real.sin_pi_div_four]
          have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
          field_simp [hsq2]
          rw [Real.sq_sqrt (by norm_num)]
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_d hcont_K
  have hsin0 : Real.sin ((0 : ℝ) / 2) = 0 := by simp
  have hsinpi4 : Real.sin ((π / 2) / 2) = 1 / Real.sqrt 2 := by
    rw [show (π / 2 : ℝ) / 2 = π / 4 by ring, Real.sin_pi_div_four]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hsq2]; rw [Real.sq_sqrt (by norm_num)]
  rw [hsin0, hsinpi4] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hθ
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hsqrt_cos : Real.sqrt (1 - Real.sin (θ / 2) ^ 2) = Real.cos (θ / 2) := by
    rw [← Real.cos_sq', Real.sqrt_sq hcos_pos.le]
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at this
    linarith
  dsimp only [Function.comp_apply, besselK]
  rw [hsqrt_cos, ← hcos2]
  have hexp_eq : Real.exp z * Real.exp (-(2 * z) * Real.sin (θ / 2) ^ 2) = Real.exp (z * Real.cos θ) := by
    rw [← Real.exp_add, hcos2]; congr 1; ring
  have hmul_eq : 2 * Real.exp z * (Real.exp (-(2 * z) * Real.sin (θ / 2) ^ 2) *
      (Real.cos θ / Real.cos (θ / 2)) * (Real.cos (θ / 2) / 2)) =
      (Real.exp z * Real.exp (-(2 * z) * Real.sin (θ / 2) ^ 2)) * Real.cos θ := by
    field_simp [hcos_pos.ne']
  rw [hmul_eq, hexp_eq]

lemma besselMain_P_integral (n : ℕ) (hn : 2 ≤ n) :
    let s : ℝ := Real.sqrt (n : ℝ)
    let b : ℝ := 8 * π * s
    IntegrableOn (fun u : ℝ => besselP u * Real.exp (-b * u ^ 2)) (Set.Ioi (0 : ℝ)) volume ∧
    (2 / Real.sqrt (π / b)) * (∫ u in Set.Ioi (0 : ℝ), besselP u * Real.exp (-b * u ^ 2)) = dMain n := by
  intro s b
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have h0 := integrableOn_pow_mul_exp_neg_mul_sq hb_pos 0
  have h2 := integrableOn_pow_mul_exp_neg_mul_sq hb_pos 2
  have h4 := integrableOn_pow_mul_exp_neg_mul_sq hb_pos 4
  have hP_int : IntegrableOn (fun u : ℝ => besselP u * Real.exp (-b * u ^ 2)) (Set.Ioi (0 : ℝ)) volume := by
    have hsub := (h0.sub (h2.const_mul (3 / 2))).sub (h4.const_mul (5 / 8))
    refine hsub.congr_fun (fun u _ => by dsimp [besselP]; ring) measurableSet_Ioi
  refine ⟨hP_int, ?_⟩
  obtain ⟨hm0, hm2, hm4, _⟩ := gaussian_moments hb_pos
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), besselP u * Real.exp (-b * u ^ 2) =
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u ^ 2))
      - (3 / 2 : ℝ) * (∫ u in Set.Ioi (0 : ℝ), u ^ 2 * Real.exp (-b * u ^ 2))
      - (5 / 8 : ℝ) * (∫ u in Set.Ioi (0 : ℝ), u ^ 4 * Real.exp (-b * u ^ 2)) := by
    have hfun : ∀ u : ℝ, besselP u * Real.exp (-b * u ^ 2) =
        (u ^ 0 * Real.exp (-b * u ^ 2) - (3 / 2 : ℝ) * (u ^ 2 * Real.exp (-b * u ^ 2))) -
          (5 / 8 : ℝ) * (u ^ 4 * Real.exp (-b * u ^ 2)) := fun u => by dsimp [besselP]; ring
    simp_rw [hfun]
    have h02 : IntegrableOn (fun u : ℝ => u ^ 0 * Real.exp (-b * u ^ 2) - (3 / 2 : ℝ) * (u ^ 2 * Real.exp (-b * u ^ 2)))
        (Set.Ioi (0 : ℝ)) volume := h0.sub (h2.const_mul (3 / 2))
    rw [integral_sub h02 (h4.const_mul (5 / 8)), integral_sub h0 (h2.const_mul (3 / 2)),
      integral_const_mul, integral_const_mul]
    simp only [pow_zero, one_mul]
  rw [hsplit, hm0, hm2, hm4]
  have hsq_ne : Real.sqrt (π / b) ≠ 0 := (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb_pos)).ne'
  dsimp [dMain, b, s]
  field_simp [hsq_ne, Real.pi_ne_zero, hs_pos.ne', hn_pos.ne']
  have hsq' : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := hs_sq
  ring_nf; rw [hsq']

lemma besselMain_piece1 (n : ℕ) (hn : 2 ≤ n) :
    let s : ℝ := Real.sqrt (n : ℝ)
    let b : ℝ := 8 * π * s
    |(2 / Real.sqrt (π / b)) *
      ((∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselK b u) -
       (∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2)))| ≤
      (105 / (128 * Real.sqrt 2 * (4 * π) ^ 3)) / ((n : ℝ) * s) := by
  intro s b
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hpos_c : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  have hint_K : IntervalIntegrable (besselK b) volume 0 (1 / Real.sqrt 2) := by
    refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [Set.uIcc_of_le hpos_c] at hu
    have hu1 : 0 < 1 - u ^ 2 := by
      have : u ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hu.1 hu.2 2
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this; linarith
    exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousAt.mul
      ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt.div
        (Real.continuous_sqrt.continuousAt.comp (continuous_const.sub (continuous_pow 2)).continuousAt)
        (Real.sqrt_pos.mpr hu1).ne')).continuousWithinAt
  have hint_P : IntervalIntegrable (fun u : ℝ => besselP u * Real.exp (-b * u ^ 2)) volume 0 (1 / Real.sqrt 2) :=
    (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).sub
      (continuous_const.mul (continuous_pow 4))).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).intervalIntegrable _ _
  have hint_u6 : IntervalIntegrable (fun u : ℝ => u ^ 6 * Real.exp (-b * u ^ 2)) volume 0 (1 / Real.sqrt 2) :=
    ((continuous_pow 6).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).intervalIntegrable _ _
  have hdiff_le : |(∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselK b u) -
      (∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2))| ≤
      ∫ u in Set.Ioi (0 : ℝ), u ^ 6 * Real.exp (-b * u ^ 2) := by
    rw [abs_sub_comm, ← intervalIntegral.integral_sub hint_P hint_K]
    have hnn : ∀ u ∈ Set.Icc (0 : ℝ) (1 / Real.sqrt 2),
        0 ≤ besselP u * Real.exp (-b * u ^ 2) - besselK b u ∧
        besselP u * Real.exp (-b * u ^ 2) - besselK b u ≤ u ^ 6 * Real.exp (-b * u ^ 2) := fun u hu => by
      have hw0 : 0 ≤ u ^ 2 := sq_nonneg u
      have hw1 : u ^ 2 ≤ 1 / 2 := by
        have := pow_le_pow_left₀ hu.1 hu.2 2
        rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
      obtain ⟨hlo, hhi⟩ := poly_approx_bessel_kernel hw0 hw1
      have hfac : besselP u * Real.exp (-b * u ^ 2) - besselK b u =
          ((1 - (3 / 2 : ℝ) * u ^ 2 - (5 / 8 : ℝ) * (u ^ 2) ^ 2) -
            (1 - 2 * u ^ 2) / Real.sqrt (1 - u ^ 2)) * Real.exp (-b * u ^ 2) := by
        dsimp [besselP, besselK]; ring
      rw [hfac]
      exact ⟨mul_nonneg hlo (Real.exp_pos _).le, by
        calc _ ≤ (u ^ 2) ^ 3 * Real.exp (-b * u ^ 2) := mul_le_mul_of_nonneg_right hhi (Real.exp_pos _).le
          _ = u ^ 6 * Real.exp (-b * u ^ 2) := by ring⟩
    have hge0 : 0 ≤ ∫ u in (0 : ℝ)..(1 / Real.sqrt 2), (besselP u * Real.exp (-b * u ^ 2) - besselK b u) :=
      intervalIntegral.integral_nonneg hpos_c fun u hu => (hnn u hu).1
    rw [abs_of_nonneg hge0]
    have hle1 : ∫ u in (0 : ℝ)..(1 / Real.sqrt 2), (besselP u * Real.exp (-b * u ^ 2) - besselK b u) ≤
        ∫ u in (0 : ℝ)..(1 / Real.sqrt 2), u ^ 6 * Real.exp (-b * u ^ 2) :=
      intervalIntegral.integral_mono_on hpos_c (hint_P.sub hint_K) hint_u6 fun u hu => (hnn u hu).2
    refine le_trans hle1 ?_
    rw [intervalIntegral.integral_of_le hpos_c]
    exact setIntegral_mono_set (integrableOn_pow_mul_exp_neg_mul_sq hb_pos 6)
      (Eventually.of_forall fun u => by positivity) (Set.Ioc_subset_Ioi_self.eventuallyLE)
  obtain ⟨_, _, _, hm6⟩ := gaussian_moments hb_pos
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt (π / b))]
  have hcalc : (2 / Real.sqrt (π / b)) * (∫ u in Set.Ioi (0 : ℝ), u ^ 6 * Real.exp (-b * u ^ 2)) =
      (15 / (64 * (4 * π) ^ 3)) / ((n : ℝ) * s) := by
    rw [hm6]
    have hsq_ne : Real.sqrt (π / b) ≠ 0 := (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb_pos)).ne'
    dsimp [b, s]
    field_simp [hsq_ne, Real.pi_ne_zero, hs_pos.ne', hn_pos.ne']
    have hsq' : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := hs_sq
    rw [hsq']; ring
  calc (2 / Real.sqrt (π / b)) * |(∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselK b u) -
        (∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2))|
      ≤ (2 / Real.sqrt (π / b)) * (∫ u in Set.Ioi (0 : ℝ), u ^ 6 * Real.exp (-b * u ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ = (15 / (64 * (4 * π) ^ 3)) / ((n : ℝ) * s) := hcalc
    _ ≤ (105 / (128 * Real.sqrt 2 * (4 * π) ^ 3)) / ((n : ℝ) * s) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < (4 * π) ^ 3 by positivity]

lemma besselMain_piece2 (n : ℕ) (hn : 2 ≤ n) :
    let s : ℝ := Real.sqrt (n : ℝ)
    let b : ℝ := 8 * π * s
    |(2 / Real.sqrt (π / b)) * (∫ u in Set.Ioi (1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2))| ≤
      (1 / 2 : ℝ) * Real.sqrt 2 * Real.exp (-(2 * π * s)) := by
  intro s b
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hs_ge1 : (1 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hnorm_P : ∀ u ∈ Set.Ioi (1 / Real.sqrt 2),
      ‖besselP u * Real.exp (-b * u ^ 2)‖ ≤ 2 * Real.exp (-(3 * π * s)) * Real.exp (-2 * u ^ 2) := fun u hu => by
    have hu_gt : 1 / Real.sqrt 2 < u := hu
    have hu2 : 1 / 2 ≤ u ^ 2 := by
      have h1 : (1 / Real.sqrt 2) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu_gt.le 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have hP_le : |besselP u| ≤ 2 * Real.exp (2 * u ^ 2) := by
      have hexp2 : 1 + 2 * u ^ 2 + 2 * u ^ 4 ≤ Real.exp (2 * u ^ 2) := by
        have h := Real.sum_le_exp_of_nonneg (x := 2 * u ^ 2) (by positivity) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hP_abs : |besselP u| ≤ 1 + (3 / 2 : ℝ) * u ^ 2 + (5 / 8 : ℝ) * u ^ 4 := by
        dsimp [besselP]
        calc |1 - (3 / 2 : ℝ) * u ^ 2 - (5 / 8 : ℝ) * u ^ 4|
            ≤ |1 - (3 / 2 : ℝ) * u ^ 2| + |(5 / 8 : ℝ) * u ^ 4| := abs_sub _ _
          _ ≤ |1| + |(3 / 2 : ℝ) * u ^ 2| + |(5 / 8 : ℝ) * u ^ 4| := by gcongr; exact abs_sub _ _
          _ = 1 + (3 / 2 : ℝ) * u ^ 2 + (5 / 8 : ℝ) * u ^ 4 := by
              rw [abs_of_pos one_pos, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
    have hexp_split : Real.exp (-b * u ^ 2) ≤ Real.exp (-(3 * π * s)) * Real.exp (-4 * u ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp [b]
      have hpi := Real.pi_gt_three
      have h1 : 3 * π * s ≤ 6 * π * s * u ^ 2 := by nlinarith [Real.pi_pos]
      have h2 : (4 : ℝ) ≤ 2 * π * s := by nlinarith
      have h3 : 4 * u ^ 2 ≤ 2 * π * s * u ^ 2 := by nlinarith [sq_nonneg u]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |besselP u| * Real.exp (-b * u ^ 2)
        ≤ (2 * Real.exp (2 * u ^ 2)) * (Real.exp (-(3 * π * s)) * Real.exp (-4 * u ^ 2)) :=
          mul_le_mul hP_le hexp_split (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.exp (-(3 * π * s)) * (Real.exp (2 * u ^ 2) * Real.exp (-4 * u ^ 2)) := by ring
      _ = 2 * Real.exp (-(3 * π * s)) * Real.exp (-2 * u ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  have hint_rhs : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(3 * π * s)) * Real.exp (-2 * u ^ 2))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).integrableOn.const_mul _
  have htail_le : |∫ u in Set.Ioi (1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2)| ≤
      2 * Real.exp (-(3 * π * s)) := by
    have h1 : ‖∫ u in Set.Ioi (1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2)‖ ≤
        ∫ u in Set.Ioi (1 / Real.sqrt 2), 2 * Real.exp (-(3 * π * s)) * Real.exp (-2 * u ^ 2) :=
      norm_integral_le_of_norm_le (hint_rhs.mono_set (Set.Ioi_subset_Ioi (by positivity)))
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnorm_P))
    rw [Real.norm_eq_abs] at h1
    refine le_trans h1 ?_
    have h2 : ∫ u in Set.Ioi (1 / Real.sqrt 2), 2 * Real.exp (-(3 * π * s)) * Real.exp (-2 * u ^ 2) ≤
        ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-(3 * π * s)) * Real.exp (-2 * u ^ 2) :=
      setIntegral_mono_set hint_rhs (Eventually.of_forall fun _ => by positivity)
        (Set.Ioi_subset_Ioi (by positivity)).eventuallyLE
    refine le_trans h2 ?_
    rw [integral_const_mul, integral_gaussian_Ioi 2]
    have hsq : Real.sqrt (π / 2) / 2 ≤ 1 := by
      have hpi : π < 4 := Real.pi_lt_four
      have : Real.sqrt (π / 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      linarith
    nlinarith [Real.exp_pos (-(3 * π * s))]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.sqrt (π / b))]
  have hfac : 2 / Real.sqrt (π / b) = 4 * Real.sqrt 2 * Real.sqrt s := by
    have h1 : π / b = 1 / (8 * s) := by dsimp [b]; field_simp [Real.pi_ne_zero]
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one,
      show (8 : ℝ) * s = (4 * 2) * s by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_mul (by norm_num), hsq4]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (Real.sqrt_pos.mpr hs_pos).ne']
    norm_num
  rw [hfac]
  have hkill : 8 * Real.sqrt s * Real.exp (-(3 * π * s)) ≤ (1 / 2 : ℝ) * Real.exp (-(2 * π * s)) := by
    have hexp_s : 16 * Real.sqrt s ≤ Real.exp (π * s) := by
      have h1 : Real.sqrt s ≤ s := Real.sqrt_le_iff.mpr ⟨hs_pos.le, by nlinarith⟩
      have hpi := Real.pi_gt_three
      have h2 : (3 : ℝ) * s ≤ π * s := by nlinarith
      have h3 : 1 + 3 * s + (3 * s) ^ 2 / 2 + (3 * s) ^ 3 / 6 ≤ Real.exp (3 * s) := by
        have h := Real.sum_le_exp_of_nonneg (x := 3 * s) (by positivity) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have h4 : Real.exp (3 * s) ≤ Real.exp (π * s) := Real.exp_le_exp.mpr h2
      have hs2 : 2 ≤ s ^ 2 := by linarith
      have hs3 : 2 * s ≤ s ^ 3 := by nlinarith
      have hpoly : 16 * s ≤ 1 + 3 * s + (3 * s) ^ 2 / 2 + (3 * s) ^ 3 / 6 := by nlinarith
      linarith
    have hprod : Real.exp (-(3 * π * s)) * Real.exp (π * s) = Real.exp (-(2 * π * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have := mul_le_mul_of_nonneg_left hexp_s (Real.exp_pos (-(3 * π * s))).le
    linarith
  calc 4 * Real.sqrt 2 * Real.sqrt s * |∫ u in Set.Ioi (1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2)|
      ≤ 4 * Real.sqrt 2 * Real.sqrt s * (2 * Real.exp (-(3 * π * s))) := by gcongr
    _ = Real.sqrt 2 * (8 * Real.sqrt s * Real.exp (-(3 * π * s))) := by ring
    _ ≤ Real.sqrt 2 * ((1 / 2 : ℝ) * Real.exp (-(2 * π * s))) := by gcongr
    _ = (1 / 2 : ℝ) * Real.sqrt 2 * Real.exp (-(2 * π * s)) := by ring

lemma besselMain_piece3 (n : ℕ) (hn : 2 ≤ n) :
    let s : ℝ := Real.sqrt (n : ℝ)
    let z : ℝ := 4 * π * s
    |((2 / s) * ∫ θ in (π / 2)..π, Real.exp (z * Real.cos θ) * Real.cos θ) / scaleOf n| ≤
      (1 / 2 : ℝ) * Real.sqrt 2 * Real.exp (-(2 * π * s)) := by
  intro s z
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hs_ge1 : (1 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hz_pos : 0 < z := by dsimp [z]; positivity
  have hint_le : |∫ θ in (π / 2)..π, Real.exp (z * Real.cos θ) * Real.cos θ| ≤ π / 2 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := π / 2) (b := π)
      (f := fun θ => Real.exp (z * Real.cos θ) * Real.cos θ) (C := 1)
      fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hcos_le0 : Real.cos θ ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1.le (by linarith [hθ.2, Real.pi_pos])
        have hexp1 : Real.exp (z * Real.cos θ) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hz_pos.le hcos_le0)
        have hcos1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        nlinarith [Real.exp_pos (z * Real.cos θ), abs_nonneg (Real.cos θ)]
    rw [Real.norm_eq_abs, one_mul,
      show |π - π / 2| = π / 2 by rw [show π - π / 2 = π / 2 by ring, abs_of_pos (by positivity)]] at h1
    exact h1
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 / s), abs_of_pos (scaleOf_pos n),
    scaleOf_eq n (by omega), div_div_eq_mul_div]
  have hpi4 : π < 4 := Real.pi_lt_four
  have hkill : 4 * Real.sqrt s ≤ (1 / 2 : ℝ) * Real.exp (2 * π * s) := by
    have h1 : Real.sqrt s ≤ s := Real.sqrt_le_iff.mpr ⟨hs_pos.le, by nlinarith⟩
    have hpi := Real.pi_gt_three
    have h2 : 1 + 6 * s + (6 * s) ^ 2 / 2 ≤ Real.exp (6 * s) := by
      have h := Real.sum_le_exp_of_nonneg (x := 6 * s) (by positivity) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have h3 : Real.exp (6 * s) ≤ Real.exp (2 * π * s) := Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  have hprod : Real.exp (4 * π * s) = Real.exp (2 * π * s) * Real.exp (2 * π * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnum_le : 2 / s * |∫ θ in (π / 2)..π, Real.exp (z * Real.cos θ) * Real.cos θ| *
      (Real.sqrt 2 * s * Real.sqrt s) ≤ Real.sqrt 2 * (4 * Real.sqrt s) := by
    have hcancel : 2 / s * (Real.sqrt 2 * s * Real.sqrt s) = 2 * Real.sqrt 2 * Real.sqrt s := by
      field_simp [hs_pos.ne']
    calc 2 / s * |∫ θ in (π / 2)..π, Real.exp (z * Real.cos θ) * Real.cos θ| * (Real.sqrt 2 * s * Real.sqrt s)
        = (2 / s * (Real.sqrt 2 * s * Real.sqrt s)) * |∫ θ in (π / 2)..π, Real.exp (z * Real.cos θ) * Real.cos θ| := by ring
      _ ≤ (2 * Real.sqrt 2 * Real.sqrt s) * (π / 2) := by rw [hcancel]; gcongr
      _ = (Real.sqrt 2 * Real.sqrt s) * π := by ring
      _ ≤ (Real.sqrt 2 * Real.sqrt s) * 4 := by gcongr
      _ = Real.sqrt 2 * (4 * Real.sqrt s) := by ring
  rw [div_le_iff₀ (Real.exp_pos _)]
  calc 2 / s * |∫ θ in (π / 2)..π, Real.exp (z * Real.cos θ) * Real.cos θ| * (Real.sqrt 2 * s * Real.sqrt s)
      ≤ Real.sqrt 2 * (4 * Real.sqrt s) := hnum_le
    _ ≤ Real.sqrt 2 * ((1 / 2 : ℝ) * Real.exp (2 * π * s)) := by gcongr
    _ = (1 / 2 : ℝ) * Real.sqrt 2 * Real.exp (-(2 * π * s)) * Real.exp (4 * π * s) := by
        rw [hprod, Real.exp_neg]; field_simp [(Real.exp_pos (2 * π * s)).ne']

theorem besselMain_approx (n : ℕ) (hn : 2 ≤ n) :
    |besselMain n / scaleOf n - dMain n| ≤
      (105 / (128 * Real.sqrt 2 * (4 * π) ^ 3)) / ((n : ℝ) * Real.sqrt (n : ℝ)) +
        Real.sqrt 2 * Real.exp (-(2 * π * Real.sqrt (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let s : ℝ := Real.sqrt (n : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  let z : ℝ := 4 * π * s
  let b : ℝ := 8 * π * s
  have hb_eq : 2 * z = b := by dsimp [z, b]; ring
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hpref : (4 / s) * Real.exp z * (Real.sqrt (π / b) / 2) = scaleOf n := by
    rw [scaleOf_eq n (by omega)]
    have hsqrt_pb : Real.sqrt (π / b) = 1 / (2 * Real.sqrt 2 * Real.sqrt s) := by
      have h1 : π / b = 1 / (8 * s) := by dsimp [b]; field_simp [Real.pi_ne_zero]
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one,
        show (8 : ℝ) * s = (4 * 2) * s by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_mul (by norm_num), hsq4]
    rw [hsqrt_pb]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    dsimp only [z, s]
    field_simp [hs_pos.ne', hs2, hss]
    ring
  have hC_eq : (4 / s) * Real.exp z / scaleOf n = 2 / Real.sqrt (π / b) := by
    have hsc := (scaleOf_pos n).ne'
    have hsq := (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb_pos)).ne'
    rw [div_eq_div_iff hsc hsq]; linarith
  have hint_01 : IntervalIntegrable (fun θ : ℝ => Real.exp (z * Real.cos θ) * Real.cos θ) volume 0 (π / 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul Real.continuous_cos).intervalIntegrable _ _
  have hint_12 : IntervalIntegrable (fun θ : ℝ => Real.exp (z * Real.cos θ) * Real.cos θ) volume (π / 2) π :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul Real.continuous_cos).intervalIntegrable _ _
  have hbessel_split : besselMain n =
      (2 / s) * (∫ θ in (0 : ℝ)..(π / 2), Real.exp (z * Real.cos θ) * Real.cos θ) +
      (2 / s) * (∫ θ in (π / 2)..π, Real.exp (z * Real.cos θ) * Real.cos θ) := by
    unfold besselMain
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_12, mul_add]
  have hsubst : ∫ θ in (0 : ℝ)..(π / 2), Real.exp (z * Real.cos θ) * Real.cos θ =
      2 * Real.exp z * ∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselK b u := by
    simpa [hb_eq] using besselMain_subst z
  obtain ⟨hP_int, hP_val⟩ := besselMain_P_integral n hn
  have hP_split : ∫ u in Set.Ioi (0 : ℝ), besselP u * Real.exp (-b * u ^ 2) =
      (∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2)) +
      (∫ u in Set.Ioi (1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2)) := by
    have hpos_c : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    rw [intervalIntegral.integral_of_le hpos_c]
    have hunion : Set.Ioc (0 : ℝ) (1 / Real.sqrt 2) ∪ Set.Ioi (1 / Real.sqrt 2) = Set.Ioi (0 : ℝ) :=
      Set.Ioc_union_Ioi_eq_Ioi hpos_c
    rw [← hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hP_int.mono_set Set.Ioc_subset_Ioi_self)
      (hP_int.mono_set (Set.Ioi_subset_Ioi hpos_c))]
  have hE1 := besselMain_piece1 n hn
  have hE2 := besselMain_piece2 n hn
  have hE3 := besselMain_piece3 n hn
  have hmain_id : besselMain n / scaleOf n - dMain n =
      (2 / Real.sqrt (π / b)) *
        ((∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselK b u) -
         (∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2)))
      - (2 / Real.sqrt (π / b)) * (∫ u in Set.Ioi (1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2))
      + ((2 / s) * ∫ θ in (π / 2)..π, Real.exp (z * Real.cos θ) * Real.cos θ) / scaleOf n := by
    rw [hbessel_split, add_div, hsubst, ← hP_val, hP_split]
    have hmul_eq : 2 / s * (2 * Real.exp z * ∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselK b u) / scaleOf n =
        (2 / Real.sqrt (π / b)) * ∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselK b u := by
      rw [← hC_eq]; ring
    rw [hmul_eq]; ring
  rw [hmain_id]
  have h1 := abs_add_le
    ((2 / Real.sqrt (π / b)) * ((∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselK b u) -
      (∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2)))
    - (2 / Real.sqrt (π / b)) * (∫ u in Set.Ioi (1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2)))
    (((2 / s) * ∫ θ in (π / 2)..π, Real.exp (z * Real.cos θ) * Real.cos θ) / scaleOf n)
  have h2 := abs_sub
    ((2 / Real.sqrt (π / b)) * ((∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselK b u) -
      (∫ u in (0 : ℝ)..(1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2))))
    ((2 / Real.sqrt (π / b)) * (∫ u in Set.Ioi (1 / Real.sqrt 2), besselP u * Real.exp (-b * u ^ 2)))
  linarith
end Part2

section Part3
/-!
# Part 3: Horizontal contour error bound on `Im τ = 1 / (2 √n)` for all `n ≥ 5`
-/


open Complex Real Filter Topology MeasureTheory ModularGroup
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups

/-- Algebraic case split on `(c, d)` bounding `Im(γ • τ)` on the minor arc `2y < |x| ≤ 1/2`. -/
private lemma minor_arc_im_bound {x y s w_im : ℝ} {c d : ℤ}
    (hy : 0 < y) (hx : |x| ≤ 1 / 2) (hx2_gt : 4 * y ^ 2 < x ^ 2)
    (h1_div_5y : 1 / (5 * y) = (2 / 5 : ℝ) * s) (h4y_le : 4 * y ≤ (2 / 5 : ℝ) * s)
    (hy_lt : y < Real.sqrt 3 / 2) (hcop : IsCoprime c d)
    (hw_im_ge : Real.sqrt 3 / 2 ≤ w_im)
    (hw_im_eq : w_im = y / (((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2)) :
    w_im ≤ (2 / 5 : ℝ) * s ∨ w_im ≤ y / ((1 - 2 * |x|) ^ 2 + 4 * y ^ 2) := by
  by_cases hc0 : c = 0
  · exfalso
    have hd1 : d = 1 ∨ d = -1 := by
      rw [hc0] at hcop
      exact Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop)
    have hden1 : ((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2 = 1 := by
      rcases hd1 with h | h <;> simp [hc0, h]
    rw [hw_im_eq, hden1, div_one] at hw_im_ge
    linarith
  · by_cases hc1 : |c| = 1
    · left
      have hc_sq : (c : ℝ) ^ 2 = 1 := by
        have : c = 1 ∨ c = -1 := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hc1
        rcases this with h | h <;> simp [h]
      by_cases hd0 : d = 0
      · rw [hw_im_eq, hd0, Int.cast_zero, add_zero, mul_pow, mul_pow, hc_sq, one_mul, one_mul]
        have hden : 5 * y ^ 2 ≤ x ^ 2 + y ^ 2 := by linarith
        calc y / (x ^ 2 + y ^ 2) ≤ y / (5 * y ^ 2) :=
              div_le_div_of_nonneg_left hy.le (by positivity) hden
          _ = 1 / (5 * y) := by field_simp [hy.ne']
          _ = (2 / 5 : ℝ) * s := h1_div_5y
      · have hd_ge1 : (1 : ℝ) ≤ |(d : ℝ)| := by
          have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd0
          exact_mod_cast this
        have hcx_le : |(c : ℝ) * x| ≤ 1 / 2 := by
          rw [abs_mul]
          have hc_abs : |(c : ℝ)| = 1 := by exact_mod_cast hc1
          rw [hc_abs, one_mul]; exact hx
        have hsum_ge : (1 / 2 : ℝ) ≤ |(c : ℝ) * x + (d : ℝ)| := by
          have htri := abs_sub_abs_le_abs_sub (d : ℝ) (-((c : ℝ) * x))
          rw [sub_neg_eq_add, abs_neg, add_comm] at htri
          linarith
        have hsq_ge : (1 / 4 : ℝ) ≤ ((c : ℝ) * x + (d : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num) hsum_ge 2
          rw [sq_abs] at this; linarith
        have hden : (1 / 4 : ℝ) ≤ ((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2 := by
          linarith [sq_nonneg ((c : ℝ) * y)]
        rw [hw_im_eq]
        calc y / (((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2)
            ≤ y / (1 / 4) := div_le_div_of_nonneg_left hy.le (by norm_num) hden
          _ = 4 * y := by ring
          _ ≤ (2 / 5 : ℝ) * s := h4y_le
    · by_cases hc2 : |c| = 2
      · have hc_sq : (c : ℝ) ^ 2 = 4 := by
          have : c = 2 ∨ c = -2 := abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp hc2
          rcases this with h | h <;> (simp [h]; norm_num)
        have hc_abs : |(c : ℝ)| = 2 := by exact_mod_cast hc2
        by_cases hd1 : |d| = 1
        · right
          have hd_abs : |(d : ℝ)| = 1 := by exact_mod_cast hd1
          have htri : 1 - 2 * |x| ≤ |(c : ℝ) * x + (d : ℝ)| := by
            have h1 := abs_sub_abs_le_abs_sub (d : ℝ) (-((c : ℝ) * x))
            rw [sub_neg_eq_add, abs_neg, abs_mul, hc_abs, hd_abs, add_comm] at h1
            linarith
          have hsq_ge : (1 - 2 * |x|) ^ 2 ≤ ((c : ℝ) * x + (d : ℝ)) ^ 2 := by
            have := pow_le_pow_left₀ (by linarith) htri 2
            rw [sq_abs] at this; exact this
          rw [hw_im_eq, mul_pow, hc_sq]
          exact div_le_div_of_nonneg_left hy.le (by positivity) (by linarith)
        · left
          have hd_ne0 : d ≠ 0 := by
            intro hd0
            rw [hd0] at hcop
            have hu : IsUnit c := isCoprime_zero_right.mp hcop
            rcases Int.isUnit_iff.mp hu with h | h <;> simp [h] at hc2
          have hd_ge2 : (2 : ℝ) ≤ |(d : ℝ)| := by
            have h1 : (1 : ℤ) ≤ |d| := Int.one_le_abs hd_ne0
            have h2 : (2 : ℤ) ≤ |d| := by omega
            exact_mod_cast h2
          have htri : (1 : ℝ) ≤ |(c : ℝ) * x + (d : ℝ)| := by
            have h1 := abs_sub_abs_le_abs_sub (d : ℝ) (-((c : ℝ) * x))
            rw [sub_neg_eq_add, abs_neg, abs_mul, hc_abs, add_comm] at h1
            linarith
          have hsq_ge : (1 : ℝ) ≤ ((c : ℝ) * x + (d : ℝ)) ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num) htri 2
            rw [sq_abs] at this; linarith
          have hden : (1 : ℝ) ≤ ((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2 := by
            linarith [sq_nonneg ((c : ℝ) * y)]
          rw [hw_im_eq]
          calc y / (((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2)
              ≤ y / 1 := div_le_div_of_nonneg_left hy.le one_pos hden
            _ = y := div_one y
            _ ≤ 4 * y := by linarith
            _ ≤ (2 / 5 : ℝ) * s := h4y_le
      · left
        have hc_ge3 : (3 : ℝ) ≤ |(c : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
          have h3 : (3 : ℤ) ≤ |c| := by omega
          exact_mod_cast h3
        have hc_sq : (9 : ℝ) ≤ (c : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num) hc_ge3 2
          rw [sq_abs] at this; linarith
        have hden : 5 * y ^ 2 ≤ ((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2 := by
          rw [mul_pow]
          have h9 : 9 * y ^ 2 ≤ (c : ℝ) ^ 2 * y ^ 2 :=
            mul_le_mul_of_nonneg_right hc_sq (sq_nonneg y)
          linarith [sq_nonneg ((c : ℝ) * x + (d : ℝ)), sq_nonneg y]
        rw [hw_im_eq]
        calc y / (((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2)
            ≤ y / (5 * y ^ 2) := div_le_div_of_nonneg_left hy.le (by positivity) hden
          _ = 1 / (5 * y) := by field_simp [hy.ne']
          _ = (2 / 5 : ℝ) * s := h1_div_5y

/-- Pointwise bound on the horizontal line `Im τ = y = 1 / (2 √n)` for all `x ∈ [-1/2, 1/2]`. -/
lemma pointwise_contour_bound {n : ℕ} (hn : 5 ≤ n) {x : ℝ} (hx : |x| ≤ 1 / 2)
    (hy : 0 < 1 / (2 * Real.sqrt (n : ℝ))) :
    let s : ℝ := Real.sqrt (n : ℝ)
    let y : ℝ := 1 / (2 * s)
    ‖jFun ⟨(x : ℂ) + (y : ℂ) * I, by
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero, zero_add]; exact hy⟩ -
        Complex.exp (2 * π * I / ((x : ℂ) + (y : ℂ) * I))‖ ≤
      2500 + 2 * Real.exp ((4 / 5 : ℝ) * π * s) +
        Real.exp (2 * π * y / ((1 - 2 * |x|) ^ 2 + 4 * y ^ 2)) := by
  intro s y
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have h1_div_5y : 1 / (5 * y) = (2 / 5 : ℝ) * s := by dsimp [y]; field_simp [hs_pos.ne']
  have hsqrt3_le : Real.sqrt 3 / 2 ≤ (2 / 5 : ℝ) * s := by
    have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ ((2 / 5 : ℝ) * s) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_pow, hs_sq]
      nlinarith
    have h2 : 0 ≤ (2 / 5 : ℝ) * s := by positivity
    nlinarith [sq_nonneg ((2 / 5 : ℝ) * s - Real.sqrt 3 / 2), Real.sqrt_nonneg 3]
  have h4y_le : 4 * y ≤ (2 / 5 : ℝ) * s := by
    dsimp [y]; rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [hs_sq]
  let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add]; exact hy⟩
  have hτ_re : (τ : ℂ).re = x := by simp [τ]
  have hτ_im : τ.im = y := by simp [τ]
  have hnormSq_τ : Complex.normSq (τ : ℂ) = x ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply, hτ_re, show (τ : ℂ).im = y from hτ_im]; ring
  have hexp_inv_norm : ‖Complex.exp (2 * π * I / (τ : ℂ))‖ =
      Real.exp (2 * π * y / (x ^ 2 + y ^ 2)) := by
    rw [Complex.norm_exp]
    congr 1
    have hre : (2 * π * I / (τ : ℂ)).re = 2 * π * y / (x ^ 2 + y ^ 2) := by
      rw [Complex.div_re, hnormSq_τ, hτ_re, show (τ : ℂ).im = y from hτ_im]
      simp [Complex.mul_re, Complex.mul_im]
    exact hre
  by_cases hmaj : |x| ≤ 2 * y
  · -- Major arc: apply `S • τ`!
    let w : ℍ := ModularGroup.S • τ
    have hw_coe : (w : ℂ) = -(τ : ℂ)⁻¹ := by
      dsimp only [w]
      rw [UpperHalfPlane.modular_S_smul]
      simp [inv_neg]
    have hw_im : w.im = y / (x ^ 2 + y ^ 2) := by
      change (w : ℂ).im = _
      rw [hw_coe, Complex.neg_im, Complex.inv_im, hnormSq_τ, show (τ : ℂ).im = y from hτ_im]
      ring
    have hw_im_ge : Real.sqrt 3 / 2 ≤ w.im := by
      have hx2 : x ^ 2 ≤ 4 * y ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg x) hmaj 2
        rw [sq_abs] at this; linarith
      have hge1 : 1 / (5 * y) ≤ y / (x ^ 2 + y ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [hw_im]; linarith
    have hj_eq : jFun τ = jFun w := (jFun_sl2_inv ModularGroup.S τ).symm
    have he_eq : Complex.exp (2 * π * I / (τ : ℂ)) = Complex.exp (-2 * π * I * (w : ℂ)) := by
      rw [hw_coe]; congr 1; rw [div_eq_mul_inv]; ring
    have hbound := norm_jFun_sub_inv_q_le hw_im_ge
    rw [hj_eq, he_eq]
    linarith [Real.exp_pos ((4 / 5 : ℝ) * π * s),
      Real.exp_pos (2 * π * y / ((1 - 2 * |x|) ^ 2 + 4 * y ^ 2))]
  · -- Minor arc: `2 * y < |x| ≤ 1/2`
    push Not at hmaj
    have hx2_gt : 4 * y ^ 2 < x ^ 2 := by
      have := pow_lt_pow_left₀ hmaj (by positivity) (by norm_num : 2 ≠ 0)
      rw [sq_abs] at this; linarith
    have he_le : ‖Complex.exp (2 * π * I / (τ : ℂ))‖ ≤ Real.exp ((4 / 5 : ℝ) * π * s) := by
      rw [hexp_inv_norm]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : y / (x ^ 2 + y ^ 2) ≤ (2 / 5 : ℝ) * s := by
        rw [← h1_div_5y, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 2 * π by positivity)
      rw [← mul_div_assoc] at hmul
      linarith
    obtain ⟨γ, hγfd⟩ := ModularGroup.exists_smul_mem_fd τ
    let w : ℍ := γ • τ
    have hw_im_ge : Real.sqrt 3 / 2 ≤ w.im := by
      have h1 : 1 ≤ Complex.normSq (w : ℂ) := hγfd.1
      have h2 : |(w : ℂ).re| ≤ 1 / 2 := hγfd.2
      have hre2 : (w : ℂ).re ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs] at this; linarith
      have him2 : 3 / 4 ≤ w.im ^ 2 := by
        rw [Complex.normSq_apply] at h1
        change 1 ≤ (w : ℂ).re * (w : ℂ).re + w.im * w.im at h1
        nlinarith
      have h3 : (Real.sqrt 3 / 2) ^ 2 ≤ w.im ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith
      have hw0 : 0 < w.im := w.2
      nlinarith [sq_nonneg (w.im - Real.sqrt 3 / 2), Real.sqrt_nonneg 3]
    have hj_le : ‖jFun τ‖ ≤ 2500 + Real.exp (2 * π * w.im) := by
      have hj_eq : jFun τ = jFun w := (jFun_sl2_inv γ τ).symm
      rw [hj_eq]
      have htri : ‖jFun w‖ ≤ ‖jFun w - Complex.exp (-2 * π * I * (w : ℂ))‖ +
          ‖Complex.exp (-2 * π * I * (w : ℂ))‖ := by
        simpa using norm_add_le (jFun w - Complex.exp (-2 * π * I * (w : ℂ)))
          (Complex.exp (-2 * π * I * (w : ℂ)))
      have hqinv : ‖Complex.exp (-2 * π * I * (w : ℂ))‖ = Real.exp (2 * π * w.im) := by
        rw [Complex.norm_exp]; congr 1
        simp [Complex.mul_re, Complex.mul_im]
      linarith [norm_jFun_sub_inv_q_le hw_im_ge]
    let a : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
    let b : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    let c : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
    let d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
    have hdetZ : a * d - b * c = 1 := by
      have h1 : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.prop
      rw [Matrix.det_fin_two] at h1
      exact h1
    have hcop : IsCoprime c d := ⟨-b, a, by linarith⟩
    have hw_im_eq : w.im = y / (((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2) := by
      have hdet : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdetZ
      have hcoe : (w : ℂ) = (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / ((c : ℂ) * (τ : ℂ) + (d : ℂ))) := by
        simpa [w, a, b, c, d] using UpperHalfPlane.coe_specialLinearGroup_apply γ τ
      change (w : ℂ).im = _
      rw [hcoe, Complex.div_im, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero, hτ_re,
        show (τ : ℂ).im = y from hτ_im]
      have hnum : ((a : ℝ) * y) * ((c : ℝ) * x + (d : ℝ)) -
          ((a : ℝ) * x + (b : ℝ)) * ((c : ℝ) * y) = y := by
        linear_combination y * hdet
      have hden : ((c : ℝ) * x + (d : ℝ)) * ((c : ℝ) * x + (d : ℝ)) +
          ((c : ℝ) * y) * ((c : ℝ) * y) = ((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2 := by
        ring
      rw [← sub_div, hnum, hden]
    have hy_lt : y < Real.sqrt 3 / 2 := by
      dsimp [y]
      have hsq3 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 3)
      have hs2 : (2 : ℝ) < s := Real.lt_sqrt_of_sq_lt (by linarith)
      rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
    have hw_im_bound := minor_arc_im_bound hy hx hx2_gt h1_div_5y h4y_le hy_lt hcop hw_im_ge hw_im_eq
    have hexp_w : Real.exp (2 * π * w.im) ≤ Real.exp ((4 / 5 : ℝ) * π * s) +
        Real.exp (2 * π * y / ((1 - 2 * |x|) ^ 2 + 4 * y ^ 2)) := by
      rcases hw_im_bound with h1 | h2
      · have hle : Real.exp (2 * π * w.im) ≤ Real.exp ((4 / 5 : ℝ) * π * s) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        linarith [Real.exp_pos (2 * π * y / ((1 - 2 * |x|) ^ 2 + 4 * y ^ 2))]
      · have hle : Real.exp (2 * π * w.im) ≤ Real.exp (2 * π * y / ((1 - 2 * |x|) ^ 2 + 4 * y ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * π by positivity)
          rwa [← mul_div_assoc] at hm
        linarith [Real.exp_pos ((4 / 5 : ℝ) * π * s)]
    have htri : ‖jFun τ - Complex.exp (2 * π * I / (τ : ℂ))‖ ≤
        ‖jFun τ‖ + ‖Complex.exp (2 * π * I / (τ : ℂ))‖ := norm_sub_le _ _
    linarith

/-- Gaussian bound for the `|c| = 2` peak integral on `[-1/2, 1/2]`. -/
lemma c2_peak_integral_le {n : ℕ} (hn : 5 ≤ n) :
    let s : ℝ := Real.sqrt (n : ℝ)
    let y : ℝ := 1 / (2 * s)
    ∫ x in (-1 / 2 : ℝ)..(1 / 2), Real.exp (2 * π * y / ((1 - 2 * |x|) ^ 2 + 4 * y ^ 2)) ≤
      (1 / Real.sqrt 2) / (s * Real.sqrt s) * Real.exp (π * s) + Real.exp ((1 / 2 : ℝ) * π * s) := by
  intro s y
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hy : 0 < y := by dsimp [y]; positivity
  have h2y_lt1 : 2 * y < 1 := by
    dsimp [y]; rw [show 2 * (1 / (2 * s)) = 1 / s by ring, div_lt_one hs_pos]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  let f : ℝ → ℝ := fun x => Real.exp (2 * π * y / ((1 - 2 * |x|) ^ 2 + 4 * y ^ 2))
  have hf_cont : Continuous f := by
    refine Real.continuous_exp.comp (continuous_const.div ?_ fun x => by positivity)
    exact ((continuous_const.sub (continuous_const.mul continuous_abs)).pow 2).add continuous_const
  -- Split `[-1/2, 1/2]` into `[-1/2, 0]` and `[0, 1/2]` by evenness
  have heven : ∫ x in (-1 / 2 : ℝ)..(1 / 2), f x = 2 * ∫ x in (0 : ℝ)..(1 / 2), f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable (-1 / 2) 0)
      (hf_cont.intervalIntegrable 0 (1 / 2))]
    have hneg : ∫ x in (-1 / 2 : ℝ)..0, f x = ∫ x in (0 : ℝ)..(1 / 2), f x := by
      have h := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 1 / 2)
      simp only [neg_zero] at h
      have hfev : ∀ x : ℝ, f (-x) = f x := fun x => by simp [f, abs_neg]
      simpa only [hfev, neg_div] using h.symm
    linarith
  -- Change variables `t = 1 - 2 * x` on `[0, 1/2]` -> `t ∈ [0, 1]`
  let g : ℝ → ℝ := fun t => Real.exp (2 * π * y / (t ^ 2 + 4 * y ^ 2))
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp (continuous_const.div ((continuous_pow 2).add continuous_const) fun t => by positivity)
  have hsubst : 2 * ∫ x in (0 : ℝ)..(1 / 2), f x = ∫ t in (0 : ℝ)..1, g t := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / 2), f x = ∫ x in (0 : ℝ)..(1 / 2), g (1 - 2 * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      simp [f, g, abs_of_nonneg hx.1]
    rw [hcongr]
    have h1 := intervalIntegral.integral_comp_sub_left (fun u => g u) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    have h2 := intervalIntegral.integral_comp_mul_left (fun x => g (1 - x))
      (a := (0 : ℝ)) (b := 1 / 2) (c := (2 : ℝ)) (by norm_num)
    simp only [mul_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num, smul_eq_mul] at h2
    simp only [sub_zero, sub_self] at h1
    rw [h2, h1]; field_simp
  rw [heven, hsubst]
  -- Split `[0, 1]` at `2 * y`
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable 0 (2 * y))
    (hg_cont.intervalIntegrable (2 * y) 1)]
  -- Part A: `[2 * y, 1]`
  have hpartB : ∫ t in (2 * y)..1, g t ≤ Real.exp ((1 / 2 : ℝ) * π * s) := by
    have hle : ∫ t in (2 * y)..1, g t ≤ ∫ _t in (2 * y)..1, Real.exp ((1 / 2 : ℝ) * π * s) := by
      refine intervalIntegral.integral_mono_on h2y_lt1.le (hg_cont.intervalIntegrable _ _)
        intervalIntegrable_const fun t ht => ?_
      dsimp [g]
      refine Real.exp_le_exp.mpr ?_
      have ht2 : 4 * y ^ 2 ≤ t ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) ht.1 2; linarith
      have hdiv : 2 * π * y / (t ^ 2 + 4 * y ^ 2) ≤ π / (4 * y) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
      have hpy : π / (4 * y) = (1 / 2 : ℝ) * π * s := by dsimp [y]; field_simp [hs_pos.ne']; ring
      linarith
    refine le_trans hle ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : 1 - 2 * y ≤ 1 := by linarith
    nlinarith [Real.exp_pos ((1 / 2 : ℝ) * π * s)]
  -- Part B: `[0, 2 * y]` via Gaussian bound `2πy/(t^2 + 4y^2) ≤ πs - (π/(16 y^3)) t^2`
  have hpartA : ∫ t in (0 : ℝ)..(2 * y), g t ≤
      (1 / Real.sqrt 2) / (s * Real.sqrt s) * Real.exp (π * s) := by
    let α : ℝ := π / (16 * y ^ 3)
    have hα_pos : 0 < α := by positivity
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (2 * y),
        g t ≤ Real.exp (π * s) * Real.exp (-α * t ^ 2) := fun t ht => by
      dsimp [g]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have ht2 : t ^ 2 ≤ 4 * y ^ 2 := by
        have := pow_le_pow_left₀ ht.1 ht.2 2; linarith
      have hpy : π / (2 * y) = π * s := by dsimp [y]; field_simp [hs_pos.ne']
      rw [← hpy]
      have hdiff : π / (2 * y) - 2 * π * y / (t ^ 2 + 4 * y ^ 2) =
          π * t ^ 2 / (2 * y * (t ^ 2 + 4 * y ^ 2)) := by
        field_simp [hy.ne', (show t ^ 2 + 4 * y ^ 2 ≠ 0 by positivity)]; ring
      have hge : α * t ^ 2 ≤ π * t ^ 2 / (2 * y * (t ^ 2 + 4 * y ^ 2)) := by
        dsimp [α]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hden : 2 * y * (t ^ 2 + 4 * y ^ 2) ≤ 16 * y ^ 3 := by nlinarith [hy]
        exact mul_le_mul_of_nonneg_left hden (by positivity)
      linarith
    have hle1 : ∫ t in (0 : ℝ)..(2 * y), g t ≤
        ∫ t in (0 : ℝ)..(2 * y), Real.exp (π * s) * Real.exp (-α * t ^ 2) :=
      intervalIntegral.integral_mono_on (by positivity) (hg_cont.intervalIntegrable _ _)
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).intervalIntegrable _ _)
        hpt
    have hle2 : ∫ t in (0 : ℝ)..(2 * y), Real.exp (π * s) * Real.exp (-α * t ^ 2) ≤
        Real.exp (π * s) * (Real.sqrt (π / α) / 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity),
        ← integral_gaussian_Ioi α]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact setIntegral_mono_set (integrable_exp_neg_mul_sq hα_pos).integrableOn
        (Eventually.of_forall fun _ => (Real.exp_pos _).le) Set.Ioc_subset_Ioi_self.eventuallyLE
    have hsqrt_val : Real.sqrt (π / α) / 2 = (1 / Real.sqrt 2) / (s * Real.sqrt s) := by
      have h1 : π / α = 16 * y ^ 3 := by dsimp [α]; field_simp [Real.pi_ne_zero]
      rw [h1, show (16 : ℝ) * y ^ 3 = (4 * y) ^ 2 * y by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * y)]
      have hsqy : Real.sqrt y = 1 / (Real.sqrt 2 * Real.sqrt s) := by
        dsimp [y]; rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num)]
      rw [hsqy]; dsimp [y]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hsqs : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      field_simp [hs_pos.ne', hsq2, hsqs]
      norm_num
    calc ∫ t in (0 : ℝ)..(2 * y), g t
        ≤ Real.exp (π * s) * (Real.sqrt (π / α) / 2) := le_trans hle1 hle2
      _ = (1 / Real.sqrt 2) / (s * Real.sqrt s) * Real.exp (π * s) := by rw [hsqrt_val, mul_comm]
  linarith

/-- Elementary exponential dominance bounds used in `contour_error_le`. -/
lemma contour_exp_kill {s : ℝ} (hs2 : 5 ≤ s ^ 2) (hs_pos : 0 < s) :
    2500 * (s * Real.sqrt s) ≤ 25 * Real.exp (π * s) ∧
    3 * (s * Real.sqrt s) ≤ 30 * Real.exp ((1 / 5 : ℝ) * π * s) ∧
    s * Real.sqrt s ≤ 4 * Real.exp ((1 / 2 : ℝ) * π * s) ∧
    s * Real.sqrt s ≤ Real.exp (2 * π * s) := by
  have hs_gt2 : 2 < s := by nlinarith
  have hs_ss : s * Real.sqrt s ≤ s ^ 2 := by
    have : Real.sqrt s ≤ s := Real.sqrt_le_iff.mpr ⟨hs_pos.le, by nlinarith⟩
    nlinarith
  have hpi := Real.pi_gt_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hexp := Real.sum_le_exp_of_nonneg (x := 3 * s) (by positivity) 9
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have h3s : Real.exp (3 * s) ≤ Real.exp (π * s) := Real.exp_le_exp.mpr (by nlinarith)
    have hs3 : 2 * s ^ 2 ≤ s ^ 3 := by nlinarith
    have hs4 : 5 * s ^ 2 ≤ s ^ 4 := by nlinarith
    have hs5 : 10 * s ^ 2 ≤ s ^ 5 := by nlinarith
    have hs6 : 25 * s ^ 2 ≤ s ^ 6 := by nlinarith
    have hs7 : 50 * s ^ 2 ≤ s ^ 7 := by nlinarith
    have hs8 : 125 * s ^ 2 ≤ s ^ 8 := by nlinarith
    have hpoly : 100 * s ^ 2 ≤ Real.exp (3 * s) := by
      have hexp' : 1 + 3 * s + (3 * s) ^ 2 / 2 + (3 * s) ^ 3 / 6 + (3 * s) ^ 4 / 24 +
          (3 * s) ^ 5 / 120 + (3 * s) ^ 6 / 720 + (3 * s) ^ 7 / 5040 + (3 * s) ^ 8 / 40320 ≤
          Real.exp (3 * s) := by linarith
      have hring : (3 * s) ^ 2 / 2 + (3 * s) ^ 3 / 6 + (3 * s) ^ 4 / 24 +
          (3 * s) ^ 5 / 120 + (3 * s) ^ 6 / 720 + (3 * s) ^ 7 / 5040 + (3 * s) ^ 8 / 40320 =
          9 / 2 * s ^ 2 + 9 / 2 * s ^ 3 + 27 / 8 * s ^ 4 + 81 / 40 * s ^ 5 +
          243 / 240 * s ^ 6 + 729 / 1680 * s ^ 7 + 2187 / 13440 * s ^ 8 := by ring
      linarith
    nlinarith
  · have hexp := Real.sum_le_exp_of_nonneg (x := (3 / 5 : ℝ) * s) (by positivity) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have hle : Real.exp ((3 / 5 : ℝ) * s) ≤ Real.exp ((1 / 5 : ℝ) * π * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  · have hexp := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ) * s) (by positivity) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have hle : Real.exp ((3 / 2 : ℝ) * s) ≤ Real.exp ((1 / 2 : ℝ) * π * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  · have hexp := Real.sum_le_exp_of_nonneg (x := 6 * s) (by positivity) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
    have hle : Real.exp (6 * s) ≤ Real.exp (2 * π * s) := Real.exp_le_exp.mpr (by nlinarith)
    nlinarith

/-- Total horizontal contour error `|a(n) - besselMain(n)| / scale(n) ≤ 61 √2 exp(-2π√n)` for all `n ≥ 5`. -/
theorem contour_error_le {n : ℕ} (hn : 5 ≤ n) :
    |(OMA.S_oeis_a000521.a n : ℝ) - besselMain n| / scaleOf n ≤
      61 * Real.sqrt 2 * Real.exp (-(2 * π * Real.sqrt (n : ℝ))) := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let s : ℝ := Real.sqrt (n : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hn_pos
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hs_gt2 : (2 : ℝ) < s := Real.lt_sqrt_of_sq_lt (by linarith)
  let y : ℝ := 1 / (2 * s)
  have hy : 0 < y := by dsimp [y]; positivity
  have hny : 2 * π * (n : ℝ) * y = π * s := by
    dsimp [y]; field_simp [hs_pos.ne']; rw [← hs_sq]
  have h8piy : 8 * π * y ≤ (4 / 5 : ℝ) * π * s := by
    dsimp [y]; rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, hs_sq]
  -- Continuity of `jFun (x + y * I)` on `ℝ`
  have hj_cont : Continuous (fun x : ℝ => jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩) := by
    have hE4_c : ContinuousOn (E4Fun ∘ ofComplex) upperHalfPlaneSet :=
      (UpperHalfPlane.mdifferentiable_iff.mp E4Fun.holo').continuousOn
    have hD_c : ContinuousOn (ModularForm.discriminant ∘ ofComplex) upperHalfPlaneSet :=
      (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo').continuousOn
    have hline : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hmem : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) ∈ upperHalfPlaneSet := fun x => by
      change 0 < ((x : ℂ) + (y : ℂ) * I).im; simpa using hy
    have hj_c : Continuous (fun x : ℝ =>
        (E4Fun (ofComplex ((x : ℂ) + (y : ℂ) * I))) ^ 3 /
          ModularForm.discriminant (ofComplex ((x : ℂ) + (y : ℂ) * I))) := by
      refine ((hE4_c.comp_continuous hline hmem).pow 3).div (hD_c.comp_continuous hline hmem) fun x => ?_
      rw [ofComplex_apply_of_im_pos (hmem x)]
      exact ModularForm.discriminant_ne_zero _
    refine hj_c.congr fun x => ?_
    simp only [ofComplex_apply_of_im_pos (hmem x), jFun]
  have he_inv_cont : Continuous (fun x : ℝ => Complex.exp (2 * π * I / ((x : ℂ) + (y : ℂ) * I))) := by
    refine Complex.continuous_exp.comp (continuous_const.div (Complex.continuous_ofReal.add continuous_const) fun x h => ?_)
    have := congrArg Complex.im h; simp at this; linarith
  have he_n_cont : Continuous (fun x : ℝ => Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))
  -- Exact decomposition of `(a n : ℂ) - besselMain n`
  have hdiff_eq : ((OMA.S_oeis_a000521.a n : ℂ) - (besselMain n : ℂ)) =
      (∫ x in (-1 / 2 : ℝ)..(1 / 2),
        (jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ -
          Complex.exp (2 * π * I / ((x : ℂ) + (y : ℂ) * I))) *
          Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I)))
      + (∫ x in (-1 / 2 : ℝ)..(1 / 2), F_main n ((x : ℂ) - (y : ℂ) * I))
      + I * (∫ t in (-y)..y, F_main n (1 / 2 + (t : ℂ) * I))
      - I * (∫ t in (-y)..y, F_main n (-1 / 2 + (t : ℂ) * I)) := by
    rw [a_eq_horizontal_integral n hy]
    have hF := horizontal_F_main_eq_besselMain n (by omega) hy
    have hsplit : ∫ x in (-1 / 2 : ℝ)..(1 / 2),
        (jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ -
          Complex.exp (2 * π * I / ((x : ℂ) + (y : ℂ) * I))) *
          Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I)) =
        (∫ x in (-1 / 2 : ℝ)..(1 / 2),
          jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ *
            Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I))) -
        (∫ x in (-1 / 2 : ℝ)..(1 / 2), F_main n ((x : ℂ) + (y : ℂ) * I)) := by
      have hcongr : ∀ x : ℝ,
          (jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ -
            Complex.exp (2 * π * I / ((x : ℂ) + (y : ℂ) * I))) *
            Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I)) =
          jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ *
            Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I)) -
          F_main n ((x : ℂ) + (y : ℂ) * I) := fun x => by
        rw [sub_mul]; congr 1
        unfold F_main; rw [← Complex.exp_add]; congr 1; ring
      simp_rw [hcongr]
      refine intervalIntegral.integral_sub ((hj_cont.mul he_n_cont).intervalIntegrable _ _) ?_
      have hFc : Continuous (fun x : ℝ => F_main n ((x : ℂ) + (y : ℂ) * I)) := by
        unfold F_main
        refine Complex.continuous_exp.comp ((continuous_const.div (Complex.continuous_ofReal.add continuous_const)
          fun x h => by have := congrArg Complex.im h; simp at this; linarith).sub
          (continuous_const.mul (Complex.continuous_ofReal.add continuous_const)))
      exact hFc.intervalIntegrable _ _
    rw [hsplit, hF]; ring
  -- Bound the 4 pieces!
  -- Piece 1: main horizontal difference integral
  have hP1 : ‖∫ x in (-1 / 2 : ℝ)..(1 / 2),
      (jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ -
        Complex.exp (2 * π * I / ((x : ℂ) + (y : ℂ) * I))) *
        Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ ≤
      (2500 + 2 * Real.exp ((4 / 5 : ℝ) * π * s) +
        (1 / Real.sqrt 2) / (s * Real.sqrt s) * Real.exp (π * s) +
        Real.exp ((1 / 2 : ℝ) * π * s)) * Real.exp (π * s) := by
    let B : ℝ → ℝ := fun x =>
      (2500 + 2 * Real.exp ((4 / 5 : ℝ) * π * s) +
        Real.exp (2 * π * y / ((1 - 2 * |x|) ^ 2 + 4 * y ^ 2))) * Real.exp (π * s)
    have hB_cont : Continuous B :=
      ((continuous_const.add (Real.continuous_exp.comp (continuous_const.div
        (((continuous_const.sub (continuous_const.mul continuous_abs)).pow 2).add continuous_const)
        fun x => (show (1 - 2 * |x|) ^ 2 + 4 * y ^ 2 ≠ 0 by positivity)))).mul continuous_const)
    have hpt : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        ‖(jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ -
          Complex.exp (2 * π * I / ((x : ℂ) + (y : ℂ) * I))) *
          Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ ≤ B x := fun x hx => by
      rw [norm_mul]
      have hen : ‖Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ = Real.exp (π * s) := by
        rw [Complex.norm_exp]; congr 1
        have hre : (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re = 2 * π * (n : ℝ) * y := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre, hny]
      rw [hen]
      exact mul_le_mul_of_nonneg_right
        (pointwise_contour_bound hn (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) hy) (Real.exp_pos _).le
    have hle1 : ‖∫ x in (-1 / 2 : ℝ)..(1 / 2),
        (jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ -
          Complex.exp (2 * π * I / ((x : ℂ) + (y : ℂ) * I))) *
          Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖ ≤
        ∫ x in (-1 / 2 : ℝ)..(1 / 2), B x :=
      intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
        (Eventually.of_forall fun x hx => hpt x (Set.Ioc_subset_Icc_self hx))
        (hB_cont.intervalIntegrable _ _)
    refine le_trans hle1 ?_
    have hB_int : ∫ x in (-1 / 2 : ℝ)..(1 / 2), B x =
        ((2500 + 2 * Real.exp ((4 / 5 : ℝ) * π * s)) +
          ∫ x in (-1 / 2 : ℝ)..(1 / 2),
            Real.exp (2 * π * y / ((1 - 2 * |x|) ^ 2 + 4 * y ^ 2))) * Real.exp (π * s) := by
      dsimp [B]
      rw [intervalIntegral.integral_mul_const]
      congr 1
      have hpeak_c : Continuous (fun x : ℝ => Real.exp (2 * π * y / ((1 - 2 * |x|) ^ 2 + 4 * y ^ 2))) :=
        Real.continuous_exp.comp (continuous_const.div
          (((continuous_const.sub (continuous_const.mul continuous_abs)).pow 2).add continuous_const)
          fun x => (show (1 - 2 * |x|) ^ 2 + 4 * y ^ 2 ≠ 0 by positivity))
      rw [intervalIntegral.integral_add intervalIntegrable_const (hpeak_c.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [hB_int]
    have hpk := c2_peak_integral_le hn
    nlinarith [Real.exp_pos (π * s)]
  -- Piece 2: bottom edge `≤ 1`
  have hP2 : ‖∫ x in (-1 / 2 : ℝ)..(1 / 2), F_main n ((x : ℂ) - (y : ℂ) * I)‖ ≤ 1 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 / 2 : ℝ)) (b := 1 / 2)
      (f := fun x => F_main n ((x : ℂ) - (y : ℂ) * I)) (C := 1) fun x _ => by
        unfold F_main
        rw [Complex.norm_exp]
        refine Real.exp_le_one_iff.mpr ?_
        have hre1 : (2 * π * I / ((x : ℂ) - (y : ℂ) * I)).re = -(2 * π * y / (x ^ 2 + y ^ 2)) := by
          have hns : Complex.normSq ((x : ℂ) - (y : ℂ) * I) = x ^ 2 + y ^ 2 := by
            rw [Complex.normSq_apply]; simp; ring
          rw [Complex.div_re, hns]
          simp [Complex.mul_re, Complex.mul_im]; ring
        have hre2 : (2 * π * I * (n : ℂ) * ((x : ℂ) - (y : ℂ) * I)).re = 2 * π * (n : ℝ) * y := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [Complex.sub_re, hre1, hre2]
        have hpos1 : 0 ≤ 2 * π * y / (x ^ 2 + y ^ 2) := by positivity
        have hpos2 : 0 ≤ 2 * π * (n : ℝ) * y := by positivity
        linarith
    have hlen : |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| = 1 := by norm_num
    rw [one_mul, hlen] at h1
    exact h1
  -- Pieces 3 & 4: right & left edges, each `≤ 2 * y * exp((9/5) * π * s)`
  have hPside : ∀ σ : ℝ, |σ| = 1 / 2 →
      ‖∫ t in (-y)..y, F_main n ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        2 * y * Real.exp ((9 / 5 : ℝ) * π * s) := fun σ hσ => by
    have hσ2 : σ ^ 2 = 1 / 4 := by
      have := congrArg (· ^ 2) hσ
      rw [sq_abs] at this; linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -y) (b := y)
      (f := fun t => F_main n ((σ : ℂ) + (t : ℂ) * I))
      (C := Real.exp ((9 / 5 : ℝ) * π * s)) fun t ht => by
        rw [Set.uIoc_of_le (by linarith)] at ht
        have ht_le : t ≤ y := ht.2
        unfold F_main
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        have hre1 : (2 * π * I / ((σ : ℂ) + (t : ℂ) * I)).re = 2 * π * t / (1 / 4 + t ^ 2) := by
          have hns : Complex.normSq ((σ : ℂ) + (t : ℂ) * I) = 1 / 4 + t ^ 2 := by
            rw [Complex.normSq_apply]; simp; linear_combination hσ2
          rw [Complex.div_re, hns]
          simp [Complex.mul_re, Complex.mul_im]
        have hre2 : (2 * π * I * (n : ℂ) * ((σ : ℂ) + (t : ℂ) * I)).re = -(2 * π * (n : ℝ) * t) := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [Complex.sub_re, hre1, hre2, sub_neg_eq_add]
        have hb1 : 2 * π * t / (1 / 4 + t ^ 2) ≤ 8 * π * y := by
          by_cases ht0 : t ≤ 0
          · have hnonpos : 2 * π * t / (1 / 4 + t ^ 2) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht0) (by positivity)
            linarith [show (0 : ℝ) ≤ 8 * π * y by positivity]
          · push Not at ht0
            rw [div_le_iff₀ (by positivity)]
            have hle1 : 2 * π * t ≤ 2 * π * y := mul_le_mul_of_nonneg_left ht_le (by positivity)
            have hnn2 : 0 ≤ 8 * π * y * t ^ 2 := by positivity
            linarith
        have hb2 : 2 * π * (n : ℝ) * t ≤ π * s := by
          rw [← hny]; exact mul_le_mul_of_nonneg_left ht_le (by positivity)
        linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ y - (-y)), show y - (-y) = 2 * y by ring, mul_comm] at h1
    exact h1
  have hP3 : ‖I * ∫ t in (-y)..y, F_main n (1 / 2 + (t : ℂ) * I)‖ ≤
      2 * y * Real.exp ((9 / 5 : ℝ) * π * s) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    simpa using hPside (1 / 2) (by norm_num)
  have hP4 : ‖I * ∫ t in (-y)..y, F_main n (-1 / 2 + (t : ℂ) * I)‖ ≤
      2 * y * Real.exp ((9 / 5 : ℝ) * π * s) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    simpa [show ((-1 / 2 : ℝ) : ℂ) = -1 / 2 by norm_num] using hPside (-1 / 2) (by norm_num)
  -- Combine all 4 pieces!
  have hnorm_total : |(OMA.S_oeis_a000521.a n : ℝ) - besselMain n| ≤
      (1 / Real.sqrt 2) / (s * Real.sqrt s) * Real.exp (2 * π * s) +
      2500 * Real.exp (π * s) + 3 * Real.exp ((9 / 5 : ℝ) * π * s) +
      Real.exp ((3 / 2 : ℝ) * π * s) + 1 := by
    have hlhs : |(OMA.S_oeis_a000521.a n : ℝ) - besselMain n| =
        ‖(OMA.S_oeis_a000521.a n : ℂ) - (besselMain n : ℂ)‖ := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs, hdiff_eq]
    have htri : ‖(∫ x in (-1 / 2 : ℝ)..(1 / 2),
          (jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ -
            Complex.exp (2 * π * I / ((x : ℂ) + (y : ℂ) * I))) *
            Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I)))
        + (∫ x in (-1 / 2 : ℝ)..(1 / 2), F_main n ((x : ℂ) - (y : ℂ) * I))
        + I * (∫ t in (-y)..y, F_main n (1 / 2 + (t : ℂ) * I))
        - I * (∫ t in (-y)..y, F_main n (-1 / 2 + (t : ℂ) * I))‖ ≤
        ‖∫ x in (-1 / 2 : ℝ)..(1 / 2),
          (jFun ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ -
            Complex.exp (2 * π * I / ((x : ℂ) + (y : ℂ) * I))) *
            Complex.exp (-2 * π * I * (n : ℂ) * ((x : ℂ) + (y : ℂ) * I))‖
        + ‖∫ x in (-1 / 2 : ℝ)..(1 / 2), F_main n ((x : ℂ) - (y : ℂ) * I)‖
        + ‖I * ∫ t in (-y)..y, F_main n (1 / 2 + (t : ℂ) * I)‖
        + ‖I * ∫ t in (-y)..y, F_main n (-1 / 2 + (t : ℂ) * I)‖ := by
      calc _ ≤ ‖_ + _ + _‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ ‖_ + _‖ + ‖_‖ + ‖_‖ := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    have h4y1 : 4 * y ≤ 1 := by dsimp [y]; rw [mul_one_div, div_le_one (by positivity)]; linarith
    have hexp_1 : Real.exp ((4 / 5 : ℝ) * π * s) * Real.exp (π * s) = Real.exp ((9 / 5 : ℝ) * π * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_2 : Real.exp (π * s) * Real.exp (π * s) = Real.exp (2 * π * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_3 : Real.exp ((1 / 2 : ℝ) * π * s) * Real.exp (π * s) = Real.exp ((3 / 2 : ℝ) * π * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hP1' : (2500 + 2 * Real.exp ((4 / 5 : ℝ) * π * s) +
        (1 / Real.sqrt 2) / (s * Real.sqrt s) * Real.exp (π * s) +
        Real.exp ((1 / 2 : ℝ) * π * s)) * Real.exp (π * s) =
        (1 / Real.sqrt 2) / (s * Real.sqrt s) * Real.exp (2 * π * s) +
        2500 * Real.exp (π * s) + 2 * Real.exp ((9 / 5 : ℝ) * π * s) +
        Real.exp ((3 / 2 : ℝ) * π * s) := by
      calc _ = 2500 * Real.exp (π * s) + 2 * (Real.exp ((4 / 5 : ℝ) * π * s) * Real.exp (π * s)) +
            (1 / Real.sqrt 2) / (s * Real.sqrt s) * (Real.exp (π * s) * Real.exp (π * s)) +
            (Real.exp ((1 / 2 : ℝ) * π * s) * Real.exp (π * s)) := by ring
        _ = _ := by rw [hexp_1, hexp_2, hexp_3]; ring
    nlinarith [Real.exp_pos ((9 / 5 : ℝ) * π * s)]
  -- Divide by `scaleOf n` and kill the exponential lower-order terms!
  rw [div_le_iff₀ (scaleOf_pos n), scaleOf_eq n (by omega)]
  have htarget_eq : 61 * Real.sqrt 2 * Real.exp (-(2 * π * s)) *
      (Real.exp (4 * π * s) / (Real.sqrt 2 * s * Real.sqrt s)) =
      61 / (s * Real.sqrt s) * Real.exp (2 * π * s) := by
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsqs : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hexp_m : Real.exp (-(2 * π * s)) * Real.exp (4 * π * s) = Real.exp (2 * π * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 61 * Real.sqrt 2 * Real.exp (-(2 * π * s)) *
          (Real.exp (4 * π * s) / (Real.sqrt 2 * s * Real.sqrt s))
        = (61 * Real.sqrt 2 / (Real.sqrt 2 * s * Real.sqrt s)) *
          (Real.exp (-(2 * π * s)) * Real.exp (4 * π * s)) := by ring
      _ = 61 / (s * Real.sqrt s) * Real.exp (2 * π * s) := by
          rw [hexp_m]; field_simp [hsq2, hs_pos.ne', hsqs]
  rw [htarget_eq]
  -- Bound each of the 4 lower-order terms relative to `1 / (s * √s) * exp(2 * π * s)`!
  obtain ⟨hkill1, hkill2, hkill3, hkill4⟩ := contour_exp_kill (by linarith : 5 ≤ s ^ 2) hs_pos
  have hss_pos : 0 < s * Real.sqrt s := by positivity
  have h1 : 2500 * Real.exp (π * s) ≤ 25 / (s * Real.sqrt s) * Real.exp (2 * π * s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hss_pos]
    have := mul_le_mul_of_nonneg_right hkill1 (Real.exp_pos (π * s)).le
    have hexp : Real.exp (π * s) * Real.exp (π * s) = Real.exp (2 * π * s) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have h2 : 3 * Real.exp ((9 / 5 : ℝ) * π * s) ≤ 30 / (s * Real.sqrt s) * Real.exp (2 * π * s) := by
    have hrhs : 30 / (s * Real.sqrt s) * Real.exp (2 * π * s) =
        (30 * Real.exp (2 * π * s)) / (s * Real.sqrt s) := by ring
    rw [hrhs, le_div_iff₀ hss_pos]
    have := mul_le_mul_of_nonneg_right hkill2 (Real.exp_pos ((9 / 5 : ℝ) * π * s)).le
    have hexp : Real.exp ((1 / 5 : ℝ) * π * s) * Real.exp ((9 / 5 : ℝ) * π * s) = Real.exp (2 * π * s) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have h3 : Real.exp ((3 / 2 : ℝ) * π * s) ≤ 4 / (s * Real.sqrt s) * Real.exp (2 * π * s) := by
    have hrhs : 4 / (s * Real.sqrt s) * Real.exp (2 * π * s) =
        (4 * Real.exp (2 * π * s)) / (s * Real.sqrt s) := by ring
    rw [hrhs, le_div_iff₀ hss_pos]
    have := mul_le_mul_of_nonneg_right hkill3 (Real.exp_pos ((3 / 2 : ℝ) * π * s)).le
    have hexp : Real.exp ((1 / 2 : ℝ) * π * s) * Real.exp ((3 / 2 : ℝ) * π * s) = Real.exp (2 * π * s) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have h4 : (1 : ℝ) ≤ 1 / (s * Real.sqrt s) * Real.exp (2 * π * s) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hss_pos]; linarith
  have h0 : (1 / Real.sqrt 2) / (s * Real.sqrt s) * Real.exp (2 * π * s) ≤
      1 / (s * Real.sqrt s) * Real.exp (2 * π * s) := by
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_lt_sqrt_two.le
    have hinv : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (by positivity)).mpr hsq2
    gcongr
  have hsum_all : (1 / Real.sqrt 2) / (s * Real.sqrt s) * Real.exp (2 * π * s) +
      2500 * Real.exp (π * s) + 3 * Real.exp ((9 / 5 : ℝ) * π * s) +
      Real.exp ((3 / 2 : ℝ) * π * s) + 1 ≤
      61 / (s * Real.sqrt s) * Real.exp (2 * π * s) := by
    have : (1 / (s * Real.sqrt s) + 25 / (s * Real.sqrt s) + 30 / (s * Real.sqrt s) +
        4 / (s * Real.sqrt s) + 1 / (s * Real.sqrt s)) * Real.exp (2 * π * s) =
        61 / (s * Real.sqrt s) * Real.exp (2 * π * s) := by ring
    linarith
  exact le_trans hnorm_total hsum_all
end Part3

section Part4
/-!
# Part 4: Small-n certification (`n = 2, 3, 4`) and final assembly of `OMA.R_oeis_a000521_R1.H2`
-/


open Complex Real PowerSeries
open scoped Real

/-! ### 4.1 Exact certification of `a 4 = 20245856256` -/

section CertifyA4

private def conv (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

private noncomputable def seriesCoeffs (f : PowerSeries ℤ) (n : ℕ) :=
  PowerSeries.coeff (R := ℤ) n f

private theorem seriesCoeffs_mul (f g : PowerSeries ℤ) :
    seriesCoeffs (f * g) = conv (seriesCoeffs f) (seriesCoeffs g) := by
  funext n
  rw [seriesCoeffs, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

private def cubeSeq (f : ℕ → ℤ) := conv (conv f f) f
private def sqSeq (f : ℕ → ℤ) := conv f f
private def pow24Seq (f : ℕ → ℤ) := cubeSeq (sqSeq (sqSeq (sqSeq f)))

private theorem seriesCoeffs_cube (f : PowerSeries ℤ) :
    seriesCoeffs (f ^ 3) = cubeSeq (seriesCoeffs f) := by
  rw [show f ^ 3 = f * f * f by ring, seriesCoeffs_mul, seriesCoeffs_mul, cubeSeq]

private theorem seriesCoeffs_sq (f : PowerSeries ℤ) :
    seriesCoeffs (f ^ 2) = sqSeq (seriesCoeffs f) := by
  rw [pow_two, seriesCoeffs_mul, sqSeq]

private theorem seriesCoeffs_pow24 (f : PowerSeries ℤ) :
    seriesCoeffs (f ^ 24) = pow24Seq (seriesCoeffs f) := by
  rw [show f ^ 24 = (((f ^ 2) ^ 2) ^ 2) ^ 3 by ring, seriesCoeffs_cube,
    seriesCoeffs_sq, seriesCoeffs_sq, seriesCoeffs_sq, pow24Seq]

private def unitSeq (n : ℕ) : ℤ := if n = 0 then 1 else 0

private def eulerPrefix : ℕ → ℕ → ℤ
  | 0 => unitSeq
  | r + 1 => conv (eulerPrefix r)
      (pow24Seq fun n => unitSeq n - if n = r + 1 then 1 else 0)

private theorem eulerPrefix_spec (r : ℕ) :
    seriesCoeffs (∏ k ∈ Finset.range r, (1 - PowerSeries.X ^ (k + 1) : PowerSeries ℤ) ^ 24) =
      eulerPrefix r := by
  induction r with
  | zero =>
    funext n
    simp [seriesCoeffs, eulerPrefix, unitSeq, PowerSeries.coeff_one]
  | succ r ih =>
    rw [Finset.prod_range_succ, seriesCoeffs_mul, ih, seriesCoeffs_pow24, eulerPrefix]
    congr 2
    funext n
    simp [seriesCoeffs, map_sub, unitSeq, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]

private def denSeq (n : ℕ) := eulerPrefix n n

private theorem denSeq_spec : seriesCoeffs OMA.S_oeis_a000521.D = denSeq := by
  funext n
  simpa [OMA.S_oeis_a000521.D, seriesCoeffs, denSeq] using congrFun (eulerPrefix_spec n) n

private def e4Seq (n : ℕ) : ℤ :=
  if n = 0 then 1 else 240 * (∑ d ∈ n.divisors, d ^ 3 : ℕ)

private theorem e4Seq_spec : seriesCoeffs OMA.S_oeis_a000521.E4 = e4Seq := by
  funext n
  simp [OMA.S_oeis_a000521.E4, seriesCoeffs, e4Seq, ArithmeticFunction.sigma_apply]

private theorem coefficient_identity (n : ℕ) :
    conv (seriesCoeffs OMA.S_oeis_a000521.qj) denSeq n = cubeSeq e4Seq n := by
  have h0 : PowerSeries.constantCoeff OMA.S_oeis_a000521.D = (↑(1 : ℤˣ) : ℤ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change seriesCoeffs OMA.S_oeis_a000521.D 0 = _
    rw [denSeq_spec]
    decide
  have h : OMA.S_oeis_a000521.qj * OMA.S_oeis_a000521.D = OMA.S_oeis_a000521.E4 ^ 3 := by
    rw [OMA.S_oeis_a000521.qj, mul_assoc,
      mul_comm (PowerSeries.invOfUnit OMA.S_oeis_a000521.D 1) OMA.S_oeis_a000521.D,
      PowerSeries.mul_invOfUnit OMA.S_oeis_a000521.D 1 h0, mul_one]
  have heq := congrArg seriesCoeffs h
  rw [seriesCoeffs_mul, denSeq_spec, seriesCoeffs_cube, e4Seq_spec] at heq
  exact congrFun heq n

private theorem certify_prefix {N : ℕ} (v : ℕ → ℤ)
    (h : ∀ i : Fin N, conv v denSeq i = cubeSeq e4Seq i) :
    ∀ n < N, seriesCoeffs OMA.S_oeis_a000521.qj n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have he := (coefficient_identity n).trans (h ⟨n, hn⟩).symm
    have hs : ∑ i ∈ Finset.range n, seriesCoeffs OMA.S_oeis_a000521.qj i * denSeq (n - i) =
        ∑ i ∈ Finset.range n, v i * denSeq (n - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [ih i hi' (hi'.trans hn)]
    have hd : denSeq 0 = 1 := by decide
    simpa only [conv, Finset.sum_range_succ, Nat.sub_self, hd, mul_one, hs,
      add_right_inj] using he

private def firstCoeffs6 : ℕ → ℤ
  | 0 => 1
  | 1 => 744
  | 2 => 196884
  | 3 => 21493760
  | 4 => 864299970
  | 5 => 20245856256
  | _ => 0

lemma a_four_eq : OMA.S_oeis_a000521.a 4 = 20245856256 := by
  have h := certify_prefix (N := 6) firstCoeffs6 (by decide)
  exact h 5 (by decide)

end CertifyA4

/-! ### 4.2 Rational Taylor/squaring bounds for `n = 2, 3, 4` -/

lemma exp_taylor8_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∑ m ∈ Finset.range 8, u ^ m / (m.factorial : ℝ)) - u ^ 8 * (9 / 322560) ≤ Real.exp u ∧
    Real.exp u ≤ (∑ m ∈ Finset.range 8, u ^ m / (m.factorial : ℝ)) + u ^ 8 * (9 / 322560) := by
  have h := Real.exp_bound (x := u) (by rw [abs_of_nonneg hu0]; exact hu1) (n := 8) (by norm_num)
  have hnum : |u| ^ 8 * (((Nat.succ 8 : ℕ) : ℝ) / ((Nat.factorial 8 : ℕ) * (8 : ℕ))) =
      u ^ 8 * (9 / 322560) := by
    rw [abs_of_nonneg hu0]
    norm_num [Nat.factorial]
  rw [hnum] at h
  have habs := abs_le.mp h
  constructor <;> linarith

lemma pow32_lower {x a0 a1 a2 a3 a4 a5 : ℝ}
    (h0p : 0 ≤ a0) (h0 : a0 ≤ x)
    (h1p : 0 ≤ a1) (h1 : a1 ≤ a0 ^ 2)
    (h2p : 0 ≤ a2) (h2 : a2 ≤ a1 ^ 2)
    (h3p : 0 ≤ a3) (h3 : a3 ≤ a2 ^ 2)
    (h4p : 0 ≤ a4) (h4 : a4 ≤ a3 ^ 2)
    (h5 : a5 ≤ a4 ^ 2) :
    a5 ≤ x ^ 32 := by
  have hx0 : 0 ≤ x := le_trans h0p h0
  have s1 : a1 ≤ x ^ 2 := le_trans h1 (pow_le_pow_left₀ h0p h0 2)
  have s2 : a2 ≤ x ^ 4 := by
    have := pow_le_pow_left₀ h1p s1 2
    rw [← pow_mul] at this
    exact le_trans h2 this
  have s3 : a3 ≤ x ^ 8 := by
    have := pow_le_pow_left₀ h2p s2 2
    rw [← pow_mul] at this
    exact le_trans h3 this
  have s4 : a4 ≤ x ^ 16 := by
    have := pow_le_pow_left₀ h3p s3 2
    rw [← pow_mul] at this
    exact le_trans h4 this
  have s5 : a5 ≤ x ^ 32 := by
    have := pow_le_pow_left₀ h4p s4 2
    rw [← pow_mul] at this
    exact le_trans h5 this
  exact s5

lemma pow16_and_32_upper {x b0 b1 b2 b3 b4 b5 : ℝ}
    (hx0 : 0 ≤ x) (h0 : x ≤ b0)
    (h1 : b0 ^ 2 ≤ b1) (h2 : b1 ^ 2 ≤ b2)
    (h3 : b2 ^ 2 ≤ b3) (h4 : b3 ^ 2 ≤ b4) (h5 : b4 ^ 2 ≤ b5) :
    x ^ 16 ≤ b4 ∧ x ^ 32 ≤ b5 := by
  have s1 : x ^ 2 ≤ b1 := le_trans (pow_le_pow_left₀ hx0 h0 2) h1
  have s2 : x ^ 4 ≤ b2 := by
    have := pow_le_pow_left₀ (by positivity) s1 2
    rw [← pow_mul] at this
    exact le_trans this h2
  have s3 : x ^ 8 ≤ b3 := by
    have := pow_le_pow_left₀ (by positivity) s2 2
    rw [← pow_mul] at this
    exact le_trans this h3
  have s4 : x ^ 16 ≤ b4 := by
    have := pow_le_pow_left₀ (by positivity) s3 2
    rw [← pow_mul] at this
    exact le_trans this h4
  have s5 : x ^ 32 ≤ b5 := by
    have := pow_le_pow_left₀ (by positivity) s4 2
    rw [← pow_mul] at this
    exact le_trans this h5
  exact ⟨s4, s5⟩

lemma h2_of_brackets {n : ℕ} (hn : 2 ≤ n) {an_val : ℤ} (ha : OMA.S_oeis_a000521.a n = an_val)
    {sl sh ssl ssh e_lo e_hi e2_hi : ℝ}
    (hsl_pos : 0 < sl) (hsl : sl ≤ Real.sqrt (n : ℝ)) (hsh : Real.sqrt (n : ℝ) ≤ sh)
    (hssl_pos : 0 < ssl) (hssl : ssl ≤ Real.sqrt (Real.sqrt (n : ℝ)))
    (hssh : Real.sqrt (Real.sqrt (n : ℝ)) ≤ ssh)
    (he_lo_pos : 0 < e_lo) (he_lo : e_lo ≤ Real.exp (4 * π * Real.sqrt (n : ℝ)))
    (he_hi : Real.exp (4 * π * Real.sqrt (n : ℝ)) ≤ e_hi)
    (he2_hi : Real.exp (2 * π * Real.sqrt (n : ℝ)) ≤ e2_hi)
    (han_nn : 0 ≤ (an_val : ℝ))
    (hupper :
      (an_val : ℝ) / (e_lo / ((1414214 / 1000000 : ℝ) * sh * ssh)) -
        (1 - (3 / (32 * (3141592 / 1000000 : ℝ))) / sl -
          (15 / (2048 * (3141592 / 1000000 : ℝ) ^ 2)) / (n : ℝ)) ≤
      62 * (1414213 / 1000000 : ℝ) / e2_hi)
    (hlower :
      (1 - (3 / (32 * (3141593 / 1000000 : ℝ))) / sh -
          (15 / (2048 * (3141593 / 1000000 : ℝ) ^ 2)) / (n : ℝ)) -
        (an_val : ℝ) / (e_hi / ((1414213 / 1000000 : ℝ) * sl * ssl)) ≤
      62 * (1414213 / 1000000 : ℝ) / e2_hi) :
    let x := (n : ℝ)
    let s := Real.sqrt x
    let scale := Real.exp (4 * π * s - (3 / 4) * Real.log x - Real.log 2 / 2)
    let d := 1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / x
    |(OMA.S_oeis_a000521.a n : ℝ) / scale - d| ≤
      (105 / (128 * Real.sqrt 2 * (4 * π) ^ 3)) / (x * s) +
        62 * Real.sqrt 2 * Real.exp (-(2 * π * s)) := by
  dsimp only
  have hpi_lo : (3141592 / 1000000 : ℝ) ≤ π := by linarith [Real.pi_gt_d6]
  have hpi_hi : π ≤ (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hs2_lo : (1414213 / 1000000 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hs2_hi : Real.sqrt 2 ≤ (1414214 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hss_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hs_pos
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsh_pos : 0 < sh := lt_of_lt_of_le hsl_pos (le_trans hsl hsh)
  have hssh_pos : 0 < ssh := lt_of_lt_of_le hssl_pos (le_trans hssl hssh)
  have he_hi_pos : 0 < e_hi := lt_of_lt_of_le (Real.exp_pos _) he_hi
  have he2_hi_pos : 0 < e2_hi := lt_of_lt_of_le (Real.exp_pos _) he2_hi
  have hsc_eq : Real.exp (4 * π * Real.sqrt (n : ℝ) - (3 / 4) * Real.log (n : ℝ) - Real.log 2 / 2) =
      Real.exp (4 * π * Real.sqrt (n : ℝ)) / (Real.sqrt 2 * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ))) :=
    scaleOf_eq n (by omega)
  rw [hsc_eq, ha]
  set s := Real.sqrt (n : ℝ)
  set sc := Real.exp (4 * π * s) / (Real.sqrt 2 * s * Real.sqrt s)
  have hden_lo : (1414213 / 1000000 : ℝ) * sl * ssl ≤ Real.sqrt 2 * s * Real.sqrt s := by gcongr
  have hden_hi : Real.sqrt 2 * s * Real.sqrt s ≤ (1414214 / 1000000 : ℝ) * sh * ssh := by gcongr
  have hsc_lo : e_lo / ((1414214 / 1000000 : ℝ) * sh * ssh) ≤ sc := by
    dsimp [sc]; gcongr
  have hsc_hi : sc ≤ e_hi / ((1414213 / 1000000 : ℝ) * sl * ssl) := by
    dsimp [sc]; gcongr
  have hrat_hi : (an_val : ℝ) / sc ≤ (an_val : ℝ) / (e_lo / ((1414214 / 1000000 : ℝ) * sh * ssh)) := by
    gcongr
  have hrat_lo : (an_val : ℝ) / (e_hi / ((1414213 / 1000000 : ℝ) * sl * ssl)) ≤ (an_val : ℝ) / sc := by
    gcongr
  have hd_lo : 1 - (3 / (32 * (3141592 / 1000000 : ℝ))) / sl -
      (15 / (2048 * (3141592 / 1000000 : ℝ) ^ 2)) / (n : ℝ) ≤
      1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / (n : ℝ) := by
    have h1 : (3 / (32 * π)) / s ≤ (3 / (32 * (3141592 / 1000000 : ℝ))) / sl := by gcongr
    have h2 : (15 / (2048 * π ^ 2)) / (n : ℝ) ≤ (15 / (2048 * (3141592 / 1000000 : ℝ) ^ 2)) / (n : ℝ) := by gcongr
    linarith
  have hd_hi : 1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / (n : ℝ) ≤
      1 - (3 / (32 * (3141593 / 1000000 : ℝ))) / sh -
      (15 / (2048 * (3141593 / 1000000 : ℝ) ^ 2)) / (n : ℝ) := by
    have h1 : (3 / (32 * (3141593 / 1000000 : ℝ))) / sh ≤ (3 / (32 * π)) / s := by gcongr
    have h2 : (15 / (2048 * (3141593 / 1000000 : ℝ) ^ 2)) / (n : ℝ) ≤ (15 / (2048 * π ^ 2)) / (n : ℝ) := by gcongr
    linarith
  have ht2_lo : 62 * (1414213 / 1000000 : ℝ) / e2_hi ≤ 62 * Real.sqrt 2 * Real.exp (-(2 * π * s)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]; gcongr
  have ht1_nn : 0 ≤ (105 / (128 * Real.sqrt 2 * (4 * π) ^ 3)) / ((n : ℝ) * s) := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma h2_small_2 :
    let x := ((2 : ℕ) : ℝ)
    let s := Real.sqrt x
    let scale := Real.exp (4 * π * s - (3 / 4) * Real.log x - Real.log 2 / 2)
    let d := 1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / x
    |(OMA.S_oeis_a000521.a 2 : ℝ) / scale - d| ≤
      (105 / (128 * Real.sqrt 2 * (4 * π) ^ 3)) / (x * s) +
        62 * Real.sqrt 2 * Real.exp (-(2 * π * s)) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) ≤ π := by linarith [Real.pi_gt_d6]
  have hpi_hi : π ≤ (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsl : (1414213 / 1000000 : ℝ) ≤ Real.sqrt ((2 : ℕ) : ℝ) := by
    norm_num; exact Real.le_sqrt_of_sq_le (by norm_num)
  have hsh : Real.sqrt ((2 : ℕ) : ℝ) ≤ (1414214 / 1000000 : ℝ) := by
    norm_num; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hssl : (1189206 / 1000000 : ℝ) ≤ Real.sqrt (Real.sqrt ((2 : ℕ) : ℝ)) :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) hsl)
  have hssh : Real.sqrt (Real.sqrt ((2 : ℕ) : ℝ)) ≤ (1189208 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, le_trans hsh (by norm_num)⟩
  have hul : (3471 / 6250 : ℝ) ≤ 4 * π * Real.sqrt ((2 : ℕ) : ℝ) / 32 := by nlinarith
  have huh : 4 * π * Real.sqrt ((2 : ℕ) : ℝ) / 32 ≤ (555361 / 1000000 : ℝ) := by nlinarith
  have htl := (exp_taylor8_bounds (u := 3471 / 6250) (by norm_num) (by norm_num)).1
  have hth := (exp_taylor8_bounds (u := 555361 / 1000000) (by norm_num) (by norm_num)).2
  have hv_lo : (1742567 / 1000000 : ℝ) ≤ Real.exp (3471 / 6250) := by
    refine le_trans ?_ htl; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hv_hi : Real.exp (555361 / 1000000) ≤ (174257 / 100000 : ℝ) := by
    refine le_trans hth ?_; norm_num [Finset.sum_range_succ, Nat.factorial]
  have he_lo : (32646735862 / 625 : ℝ) ≤ Real.exp (4 * π * Real.sqrt ((2 : ℕ) : ℝ)) := by
    have hpow := pow32_lower (x := Real.exp (4 * π * Real.sqrt ((2 : ℕ) : ℝ) / 32))
      (a0 := 1742567 / 1000000) (a1 := 6073 / 2000) (a2 := 92203 / 10000)
      (a3 := 850139 / 10000) (a4 := 72273631 / 10000) (a5 := 32646735862 / 625)
      (by norm_num) (le_trans hv_lo (Real.exp_le_exp.mpr hul))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h32 : Real.exp (4 * π * Real.sqrt ((2 : ℕ) : ℝ) / 32) ^ 32 =
        Real.exp (4 * π * Real.sqrt ((2 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rwa [h32] at hpow
  have hup := pow16_and_32_upper (x := Real.exp (4 * π * Real.sqrt ((2 : ℕ) : ℝ) / 32))
    (b0 := 174257 / 100000) (b1 := 15183 / 5000) (b2 := 9221 / 1000)
    (b3 := 850269 / 10000) (b4 := 36147869 / 5000) (b5 := 522667373297 / 10000)
    (Real.exp_pos _).le (le_trans (Real.exp_le_exp.mpr huh) hv_hi)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Real.exp (4 * π * Real.sqrt ((2 : ℕ) : ℝ) / 32) ^ 16 =
      Real.exp (2 * π * Real.sqrt ((2 : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h32 : Real.exp (4 * π * Real.sqrt ((2 : ℕ) : ℝ) / 32) ^ 32 =
      Real.exp (4 * π * Real.sqrt ((2 : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h16, h32] at hup
  exact h2_of_brackets (n := 2) (by decide) OMA.R_oeis_a000521_R1.first_values.2.2.1
    (by norm_num) hsl hsh (by norm_num) hssl hssh (by norm_num) he_lo hup.2 hup.1
    (by norm_num) (by norm_num) (by norm_num)

lemma h2_small_3 :
    let x := ((3 : ℕ) : ℝ)
    let s := Real.sqrt x
    let scale := Real.exp (4 * π * s - (3 / 4) * Real.log x - Real.log 2 / 2)
    let d := 1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / x
    |(OMA.S_oeis_a000521.a 3 : ℝ) / scale - d| ≤
      (105 / (128 * Real.sqrt 2 * (4 * π) ^ 3)) / (x * s) +
        62 * Real.sqrt 2 * Real.exp (-(2 * π * s)) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) ≤ π := by linarith [Real.pi_gt_d6]
  have hpi_hi : π ≤ (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsl : (1732050 / 1000000 : ℝ) ≤ Real.sqrt ((3 : ℕ) : ℝ) := by
    norm_num; exact Real.le_sqrt_of_sq_le (by norm_num)
  have hsh : Real.sqrt ((3 : ℕ) : ℝ) ≤ (1732051 / 1000000 : ℝ) := by
    norm_num; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hssl : (1316073 / 1000000 : ℝ) ≤ Real.sqrt (Real.sqrt ((3 : ℕ) : ℝ)) :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) hsl)
  have hssh : Real.sqrt (Real.sqrt ((3 : ℕ) : ℝ)) ≤ (1316075 / 1000000 : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, le_trans hsh (by norm_num)⟩
  have hul : (340087 / 500000 : ℝ) ≤ 4 * π * Real.sqrt ((3 : ℕ) : ℝ) / 32 := by nlinarith
  have huh : 4 * π * Real.sqrt ((3 : ℕ) : ℝ) / 32 ≤ (27207 / 40000 : ℝ) := by nlinarith
  have htl := (exp_taylor8_bounds (u := 340087 / 500000) (by norm_num) (by norm_num)).1
  have hth := (exp_taylor8_bounds (u := 27207 / 40000) (by norm_num) (by norm_num)).2
  have hv_lo : (987109 / 500000 : ℝ) ≤ Real.exp (340087 / 500000) := by
    refine le_trans ?_ htl; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hv_hi : Real.exp (27207 / 40000) ≤ (123389 / 62500 : ℝ) := by
    refine le_trans hth ?_; norm_num [Finset.sum_range_succ, Nat.factorial]
  have he_lo : (28351489010331 / 10000 : ℝ) ≤ Real.exp (4 * π * Real.sqrt ((3 : ℕ) : ℝ)) := by
    have hpow := pow32_lower (x := Real.exp (4 * π * Real.sqrt ((3 : ℕ) : ℝ) / 32))
      (a0 := 987109 / 500000) (a1 := 1559 / 400) (a2 := 30381 / 2000)
      (a3 := 288439 / 1250) (a4 := 532461163 / 10000) (a5 := 28351489010331 / 10000)
      (by norm_num) (le_trans hv_lo (Real.exp_le_exp.mpr hul))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h32 : Real.exp (4 * π * Real.sqrt ((3 : ℕ) : ℝ) / 32) ^ 32 =
        Real.exp (4 * π * Real.sqrt ((3 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rwa [h32] at hpow
  have hup := pow16_and_32_upper (x := Real.exp (4 * π * Real.sqrt ((3 : ℕ) : ℝ) / 32))
    (b0 := 123389 / 62500) (b1 := 2436 / 625) (b2 := 151913 / 10000)
    (b3 := 576939 / 2500) (b4 := 33285861 / 625) (b5 := 2836348268829 / 1000)
    (Real.exp_pos _).le (le_trans (Real.exp_le_exp.mpr huh) hv_hi)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Real.exp (4 * π * Real.sqrt ((3 : ℕ) : ℝ) / 32) ^ 16 =
      Real.exp (2 * π * Real.sqrt ((3 : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h32 : Real.exp (4 * π * Real.sqrt ((3 : ℕ) : ℝ) / 32) ^ 32 =
      Real.exp (4 * π * Real.sqrt ((3 : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h16, h32] at hup
  exact h2_of_brackets (n := 3) (by decide) OMA.R_oeis_a000521_R1.first_values.2.2.2
    (by norm_num) hsl hsh (by norm_num) hssl hssh (by norm_num) he_lo hup.2 hup.1
    (by norm_num) (by norm_num) (by norm_num)

lemma h2_small_4 :
    let x := ((4 : ℕ) : ℝ)
    let s := Real.sqrt x
    let scale := Real.exp (4 * π * s - (3 / 4) * Real.log x - Real.log 2 / 2)
    let d := 1 - (3 / (32 * π)) / s - (15 / (2048 * π ^ 2)) / x
    |(OMA.S_oeis_a000521.a 4 : ℝ) / scale - d| ≤
      (105 / (128 * Real.sqrt 2 * (4 * π) ^ 3)) / (x * s) +
        62 * Real.sqrt 2 * Real.exp (-(2 * π * s)) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) ≤ π := by linarith [Real.pi_gt_d6]
  have hpi_hi : π ≤ (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hs4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    norm_num
  have hsl : (2 : ℝ) ≤ Real.sqrt ((4 : ℕ) : ℝ) := by rw [hs4]
  have hsh : Real.sqrt ((4 : ℕ) : ℝ) ≤ 2 := by rw [hs4]
  have hssl : (1414213 / 1000000 : ℝ) ≤ Real.sqrt (Real.sqrt ((4 : ℕ) : ℝ)) := by
    rw [hs4]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have hssh : Real.sqrt (Real.sqrt ((4 : ℕ) : ℝ)) ≤ (1414214 / 1000000 : ℝ) := by
    rw [hs4]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hul : (392699 / 500000 : ℝ) ≤ 4 * π * Real.sqrt ((4 : ℕ) : ℝ) / 32 := by rw [hs4]; linarith
  have huh : 4 * π * Real.sqrt ((4 : ℕ) : ℝ) / 32 ≤ (785399 / 1000000 : ℝ) := by rw [hs4]; linarith
  have htl := (exp_taylor8_bounds (u := 392699 / 500000) (by norm_num) (by norm_num)).1
  have hth := (exp_taylor8_bounds (u := 785399 / 1000000) (by norm_num) (by norm_num)).2
  have hv_lo : (2193271 / 1000000 : ℝ) ≤ Real.exp (392699 / 500000) := by
    refine le_trans ?_ htl; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hv_hi : Real.exp (785399 / 1000000) ≤ (1096641 / 500000 : ℝ) := by
    refine le_trans hth ?_; norm_num [Finset.sum_range_succ, Nat.factorial]
  have he_lo : (822037422154601 / 10000 : ℝ) ≤ Real.exp (4 * π * Real.sqrt ((4 : ℕ) : ℝ)) := by
    have hpow := pow32_lower (x := Real.exp (4 * π * Real.sqrt ((4 : ℕ) : ℝ) / 32))
      (a0 := 2193271 / 1000000) (a1 := 6013 / 1250) (a2 := 231399 / 10000)
      (a3 := 5354549 / 10000) (a4 := 2867119499 / 10000) (a5 := 822037422154601 / 10000)
      (by norm_num) (le_trans hv_lo (Real.exp_le_exp.mpr hul))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h32 : Real.exp (4 * π * Real.sqrt ((4 : ℕ) : ℝ) / 32) ^ 32 =
        Real.exp (4 * π * Real.sqrt ((4 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rwa [h32] at hpow
  have hup := pow16_and_32_upper (x := Real.exp (4 * π * Real.sqrt ((4 : ℕ) : ℝ) / 32))
    (b0 := 1096641 / 500000) (b1 := 9621 / 2000) (b2 := 23141 / 1000)
    (b3 := 5355059 / 10000) (b4 := 286766569 / 1000) (b5 := 411175325480159 / 5000)
    (Real.exp_pos _).le (le_trans (Real.exp_le_exp.mpr huh) hv_hi)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Real.exp (4 * π * Real.sqrt ((4 : ℕ) : ℝ) / 32) ^ 16 =
      Real.exp (2 * π * Real.sqrt ((4 : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h32 : Real.exp (4 * π * Real.sqrt ((4 : ℕ) : ℝ) / 32) ^ 32 =
      Real.exp (4 * π * Real.sqrt ((4 : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h16, h32] at hup
  exact h2_of_brackets (n := 4) (by decide) a_four_eq
    (by norm_num) hsl hsh (by norm_num) hssl hssh (by norm_num) he_lo hup.2 hup.1
    (by norm_num) (by norm_num) (by norm_num)

/-! ### 4.3 Final assembly of `OMA.R_oeis_a000521_R1.H2` -/

theorem h2_main : OMA.R_oeis_a000521_R1.H2 := by
  intro n hn
  by_cases h5 : 5 ≤ n
  · dsimp only
    change |(OMA.S_oeis_a000521.a n : ℝ) / scaleOf n - dMain n| ≤
      (105 / (128 * Real.sqrt 2 * (4 * π) ^ 3)) / ((n : ℝ) * Real.sqrt (n : ℝ)) +
        62 * Real.sqrt 2 * Real.exp (-(2 * π * Real.sqrt (n : ℝ)))
    have hsplit : (OMA.S_oeis_a000521.a n : ℝ) / scaleOf n - dMain n =
        ((OMA.S_oeis_a000521.a n : ℝ) - besselMain n) / scaleOf n +
          (besselMain n / scaleOf n - dMain n) := by ring
    rw [hsplit]
    have htri := abs_add_le
      (((OMA.S_oeis_a000521.a n : ℝ) - besselMain n) / scaleOf n)
      (besselMain n / scaleOf n - dMain n)
    rw [abs_div, abs_of_pos (scaleOf_pos n)] at htri
    have h1 := contour_error_le h5
    have h2 := besselMain_approx n hn
    linarith
  · have hle4 : n ≤ 4 := by omega
    interval_cases n
    · exact h2_small_2
    · exact h2_small_3
    · exact h2_small_4
end Part4
end Oeisa000521H2

theorem OMA.solution : OMA.R_oeis_a000521_R1.H2 :=
  Oeisa000521H2.h2_main
