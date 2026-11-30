import OMAStatements.S_mo_477970
import Mathlib

namespace P_mo_477970

open MeasureTheory Set Filter
open OMA.S_mo_477970

private lemma mu_univ : μ Set.univ = 1 := by
  simp [μ, Measure.restrict_apply_univ, Real.volume_Icc]

private instance : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  rw [mu_univ]
  exact ENNReal.one_lt_top

private lemma mu_eq_restrict_Ioc : μ = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  unfold μ
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

private lemma ae_mem_Ioc : ∀ᵐ x ∂μ, x ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [mu_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun _ hx => hx

private lemma phi_nonneg (t : ℝ) : 0 ≤ Φ t := by
  unfold Φ
  linarith [Real.one_le_exp (abs_nonneg t)]

private lemma phi_convex {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : ℝ) :
    Φ (a * x + b * y) ≤ a * Φ x + b * Φ y := by
  unfold Φ
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
      _ = a * |x| + b * |y| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hexp1 : Real.exp |a * x + b * y| ≤ Real.exp (a * |x| + b * |y|) :=
    Real.exp_le_exp.mpr habs
  have hexp2 : Real.exp (a * |x| + b * |y|) ≤ a * Real.exp |x| + b * Real.exp |y| :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  linarith

private lemma lux_zero_mem {k : ℝ} (hk : 0 < k) : k ∈ lux 0 := by
  refine ⟨hk, ?_⟩
  have hae : ∀ᵐ x ∂μ, ENNReal.ofReal (Φ (((0 : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) = 0 := by
    filter_upwards [AEEqFun.coeFn_zero (α := ℝ) (β := ℝ) (μ := μ)] with x hx
    simp [hx, Φ]
  rw [lintegral_congr_ae hae, lintegral_zero]
  exact zero_le_one

private lemma lux_bddBelow (f : ℝ →ₘ[μ] ℝ) : BddBelow (lux f) :=
  ⟨0, fun _ hk => le_of_lt hk.1⟩

private lemma lnorm_nonneg (f : ℝ →ₘ[μ] ℝ) : 0 ≤ lnorm f :=
  Real.sInf_nonneg fun _ hk => le_of_lt hk.1

private lemma lnorm_zero : lnorm 0 = 0 := by
  apply le_antisymm _ (lnorm_nonneg 0)
  by_contra h
  push Not at h
  have hmem : lnorm 0 / 2 ∈ lux 0 := lux_zero_mem (by linarith)
  have hle : lnorm 0 ≤ lnorm 0 / 2 := csInf_le (lux_bddBelow 0) hmem
  linarith

private lemma lux_smul_mem {c k : ℝ} {f : ℝ →ₘ[μ] ℝ} (hc : c ≠ 0) (hk : k ∈ lux f) :
    |c| * k ∈ lux (c • f) := by
  have habsc : 0 < |c| := abs_pos.mpr hc
  refine ⟨mul_pos habsc hk.1, ?_⟩
  have hae : ∀ᵐ x ∂μ,
      ENNReal.ofReal (Φ (((c • f : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (|c| * k))) =
      ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) := by
    filter_upwards [AEEqFun.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply]
    congr 1
    unfold Φ
    congr 2
    rw [smul_eq_mul, abs_div, abs_mul, abs_mul, abs_abs, abs_of_pos hk.1, abs_div,
      abs_of_pos hk.1, mul_div_mul_left _ _ (ne_of_gt habsc)]
  rw [lintegral_congr_ae hae]
  exact hk.2

private lemma lux_smul_nonempty (c : ℝ) {f : ℝ →ₘ[μ] ℝ} (hf : (lux f).Nonempty) :
    (lux (c • f)).Nonempty := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul]
    exact ⟨1, lux_zero_mem one_pos⟩
  · rcases hf with ⟨k, hk⟩
    exact ⟨|c| * k, lux_smul_mem hc hk⟩

private lemma lnorm_smul (c : ℝ) {f : ℝ →ₘ[μ] ℝ} (hf : (lux f).Nonempty) :
    lnorm (c • f) = |c| * lnorm f := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, abs_zero, zero_mul, lnorm_zero]
  · have habsc : 0 < |c| := abs_pos.mpr hc
    apply le_antisymm
    · have h1 : lnorm (c • f) / |c| ≤ lnorm f := by
        apply le_csInf hf
        intro k hk
        rw [div_le_iff₀ habsc]
        calc lnorm (c • f) ≤ |c| * k := csInf_le (lux_bddBelow _) (lux_smul_mem hc hk)
          _ = k * |c| := mul_comm _ _
      exact (div_le_iff₀ habsc).mp h1 |>.trans_eq (mul_comm _ _)
    · apply le_csInf (lux_smul_nonempty c hf)
      intro k hk
      have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
      have hmem : |c⁻¹| * k ∈ lux (c⁻¹ • (c • f)) := lux_smul_mem hcinv hk
      rw [inv_smul_smul₀ hc] at hmem
      have hle : lnorm f ≤ |c⁻¹| * k := csInf_le (lux_bddBelow f) hmem
      rw [abs_inv] at hle
      calc |c| * lnorm f ≤ |c| * (|c|⁻¹ * k) := mul_le_mul_of_nonneg_left hle (le_of_lt habsc)
        _ = k := by field_simp [ne_of_gt habsc]

private lemma lux_add_mem {f g : ℝ →ₘ[μ] ℝ} {k₁ k₂ : ℝ} (h1 : k₁ ∈ lux f) (h2 : k₂ ∈ lux g) :
    k₁ + k₂ ∈ lux (f + g) := by
  have hkpos : 0 < k₁ + k₂ := add_pos h1.1 h2.1
  refine ⟨hkpos, ?_⟩
  set a : ℝ := k₁ / (k₁ + k₂)
  set b : ℝ := k₂ / (k₁ + k₂)
  have ha : 0 ≤ a := div_nonneg (le_of_lt h1.1) (le_of_lt hkpos)
  have hb : 0 ≤ b := div_nonneg (le_of_lt h2.1) (le_of_lt hkpos)
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_self (ne_of_gt hkpos)]
  have hae : ∀ᵐ x ∂μ,
      ENNReal.ofReal (Φ (((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (k₁ + k₂))) ≤
      ENNReal.ofReal a * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) +
      ENNReal.ofReal b * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂)) := by
    filter_upwards [AEEqFun.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply]
    have hsplit : ((f : ℝ → ℝ) x + (g : ℝ → ℝ) x) / (k₁ + k₂) =
        a * ((f : ℝ → ℝ) x / k₁) + b * ((g : ℝ → ℝ) x / k₂) := by
      dsimp [a, b]
      have hk1 : k₁ ≠ 0 := ne_of_gt h1.1
      have hk2 : k₂ ≠ 0 := ne_of_gt h2.1
      have hk12 : k₁ + k₂ ≠ 0 := ne_of_gt hkpos
      field_simp [hk1, hk2, hk12]
    rw [hsplit]
    calc ENNReal.ofReal (Φ (a * ((f : ℝ → ℝ) x / k₁) + b * ((g : ℝ → ℝ) x / k₂)))
        ≤ ENNReal.ofReal (a * Φ ((f : ℝ → ℝ) x / k₁) + b * Φ ((g : ℝ → ℝ) x / k₂)) :=
          ENNReal.ofReal_le_ofReal (phi_convex ha hb hab _ _)
      _ = ENNReal.ofReal (a * Φ ((f : ℝ → ℝ) x / k₁)) +
          ENNReal.ofReal (b * Φ ((g : ℝ → ℝ) x / k₂)) :=
          ENNReal.ofReal_add (mul_nonneg ha (phi_nonneg _)) (mul_nonneg hb (phi_nonneg _))
      _ = ENNReal.ofReal a * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) +
          ENNReal.ofReal b * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂)) := by
          rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  have hmf : AEMeasurable (fun x => ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁))) μ := by
    have hf' : AEMeasurable (fun x => (f : ℝ → ℝ) x) μ := f.aemeasurable
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((Real.measurable_exp.comp_aemeasurable
        (continuous_abs.measurable.comp_aemeasurable (hf'.div_const k₁))).sub_const 1)
  have hmg : AEMeasurable (fun x => ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂))) μ := by
    have hg' : AEMeasurable (fun x => (g : ℝ → ℝ) x) μ := g.aemeasurable
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((Real.measurable_exp.comp_aemeasurable
        (continuous_abs.measurable.comp_aemeasurable (hg'.div_const k₂))).sub_const 1)
  calc ∫⁻ x, ENNReal.ofReal (Φ (((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (k₁ + k₂))) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) +
               ENNReal.ofReal b * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂))) ∂μ :=
        lintegral_mono_ae hae
    _ = (∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) ∂μ) +
        (∫⁻ x, ENNReal.ofReal b * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂)) ∂μ) :=
        lintegral_add_left' (hmf.const_mul _) _
    _ = ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k₁)) ∂μ) +
        ENNReal.ofReal b * (∫⁻ x, ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / k₂)) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal a * 1 + ENNReal.ofReal b * 1 := by
        gcongr
        · exact h1.2
        · exact h2.2
    _ = ENNReal.ofReal (a + b) := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add ha hb]
    _ = 1 := by rw [hab, ENNReal.ofReal_one]

private lemma lux_add_nonempty {f g : ℝ →ₘ[μ] ℝ}
    (hf : (lux f).Nonempty) (hg : (lux g).Nonempty) : (lux (f + g)).Nonempty := by
  rcases hf with ⟨k₁, h1⟩
  rcases hg with ⟨k₂, h2⟩
  exact ⟨k₁ + k₂, lux_add_mem h1 h2⟩

private lemma lnorm_add {f g : ℝ →ₘ[μ] ℝ}
    (hf : (lux f).Nonempty) (hg : (lux g).Nonempty) :
    lnorm (f + g) ≤ lnorm f + lnorm g := by
  have h1 : ∀ k₂ ∈ lux g, lnorm (f + g) - k₂ ≤ lnorm f := by
    intro k₂ h2
    apply le_csInf hf
    intro k₁ h1
    have hle : lnorm (f + g) ≤ k₁ + k₂ := csInf_le (lux_bddBelow (f + g)) (lux_add_mem h1 h2)
    linarith
  have h2 : lnorm (f + g) - lnorm f ≤ lnorm g := by
    apply le_csInf hg
    intro k₂ h2
    have := h1 k₂ h2
    linarith
  linarith

private def LPhi : Submodule ℝ (ℝ →ₘ[μ] ℝ) where
  carrier := {f | (lux f).Nonempty}
  add_mem' hf hg := lux_add_nonempty hf hg
  zero_mem' := ⟨1, lux_zero_mem one_pos⟩
  smul_mem' c _ hf := lux_smul_nonempty c hf

private def isBoundedAE (h : ℝ →ₘ[μ] ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, |(h : ℝ → ℝ) x| ≤ M

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
    linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma mem_LPhi_of_isBoundedAE {h : ℝ →ₘ[μ] ℝ} (hh : isBoundedAE h) : h ∈ LPhi := by
  rcases hh with ⟨M, hM, hae⟩
  refine ⟨2 * (M + 1), by linarith, ?_⟩
  have hle : ∀ᵐ x ∂μ, ENNReal.ofReal (Φ ((h : ℝ → ℝ) x / (2 * (M + 1)))) ≤ 1 := by
    filter_upwards [hae] with x hx
    have hdiv : |(h : ℝ → ℝ) x / (2 * (M + 1))| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (M + 1))]
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hphi : Φ ((h : ℝ → ℝ) x / (2 * (M + 1))) ≤ 1 := by
      unfold Φ
      have := (Real.exp_le_exp.mpr hdiv).trans exp_half_le_two
      linarith
    calc ENNReal.ofReal (Φ ((h : ℝ → ℝ) x / (2 * (M + 1))))
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hphi
      _ = 1 := ENNReal.ofReal_one
  calc ∫⁻ x, ENNReal.ofReal (Φ ((h : ℝ → ℝ) x / (2 * (M + 1)))) ∂μ
      ≤ ∫⁻ _x, (1 : ENNReal) ∂μ := lintegral_mono_ae hle
    _ = μ Set.univ := by simp
    _ = 1 := mu_univ

private def LInfSub : Submodule ℝ LPhi where
  carrier := {h | isBoundedAE h.1}
  add_mem' := by
    rintro ⟨f, _⟩ ⟨g, _⟩ ⟨M₁, hM₁, hf⟩ ⟨M₂, hM₂, hg⟩
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, ?_⟩
    filter_upwards [AEEqFun.coeFn_add f g, hf, hg] with x hadd hfx hgx
    change |((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x| ≤ M₁ + M₂
    rw [hadd, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add hfx hgx)
  zero_mem' := by
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards [AEEqFun.coeFn_zero (α := ℝ) (β := ℝ) (μ := μ)] with x hx
    simp [hx]
  smul_mem' := by
    rintro c ⟨f, _⟩ ⟨M, hM, hf⟩
    refine ⟨|c| * M, mul_nonneg (abs_nonneg c) hM, ?_⟩
    filter_upwards [AEEqFun.coeFn_smul c f, hf] with x hsmul hfx
    change |((c • f : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x| ≤ |c| * M
    rw [hsmul, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hfx (abs_nonneg c)

private noncomputable def f0Fun (x : ℝ) : ℝ :=
  if 0 < x then -Real.log x else 0

private lemma f0Fun_aestronglyMeasurable : AEStronglyMeasurable f0Fun μ := by
  have hm : Measurable f0Fun :=
    Measurable.ite measurableSet_Ioi Real.measurable_log.neg measurable_const
  exact hm.aestronglyMeasurable

private noncomputable def f0 : ℝ →ₘ[μ] ℝ :=
  AEEqFun.mk f0Fun f0Fun_aestronglyMeasurable

private lemma two_mem_lux_f0 : (2 : ℝ) ∈ lux f0 := by
  refine ⟨by norm_num, ?_⟩
  have hcoe : (f0 : ℝ → ℝ) =ᵐ[μ] f0Fun := AEEqFun.coeFn_mk f0Fun f0Fun_aestronglyMeasurable
  have hae : ∀ᵐ x ∂μ,
      ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / 2)) =
      ENNReal.ofReal (x ^ (-(1 / 2 : ℝ)) - 1) := by
    filter_upwards [hcoe, ae_mem_Ioc] with x hx hIoc
    rw [hx]
    rcases hIoc with ⟨hx0, hx1⟩
    congr 1
    unfold Φ f0Fun
    rw [if_pos hx0]
    have hlog : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hx0) hx1
    have hpos : 0 ≤ -Real.log x / 2 := by linarith
    rw [abs_of_nonneg hpos]
    have hrpow : x ^ (-(1 / 2 : ℝ)) = Real.exp (-Real.log x / 2) := by
      rw [Real.rpow_def_of_pos hx0]
      congr 1
      ring
    rw [hrpow]
  rw [lintegral_congr_ae hae, mu_eq_restrict_Ioc]
  have hint_rpow : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) - 1) (Set.Ioc 0 1) volume := by
    have hsub := hint_rpow.sub (intervalIntegrable_const (c := (1 : ℝ)))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hsub
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), 0 ≤ x ^ (-(1 / 2 : ℝ)) - 1 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun x hx => ?_
    have h1 : (1 : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) := by
      simpa using Real.rpow_le_rpow_of_nonpos hx.1 hx.2 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hval : ∫ x in Set.Ioc (0 : ℝ) 1, (x ^ (-(1 / 2 : ℝ)) - 1) = 1 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_sub hint_rpow intervalIntegrable_const]
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    norm_num
  rw [hval, ENNReal.ofReal_one]

private lemma f0_mem_LPhi : f0 ∈ LPhi := ⟨2, two_mem_lux_f0⟩

private noncomputable def f0L : LPhi := ⟨f0, f0_mem_LPhi⟩

private lemma one_le_lnorm_f0_sub {h : ℝ →ₘ[μ] ℝ} (hh : isBoundedAE h) :
    1 ≤ lnorm (f0 - h) := by
  have hne : (lux (f0 - h)).Nonempty := by
    have hmem : f0 - h ∈ LPhi := LPhi.sub_mem f0_mem_LPhi (mem_LPhi_of_isBoundedAE hh)
    exact hmem
  apply le_csInf hne
  intro k hk
  by_contra hlt
  push Not at hlt
  rcases hh with ⟨M, hM, hM_ae⟩
  set c : ℝ := Real.exp (-M / k)
  have hc : 0 < c := Real.exp_pos _
  set b : ℝ := min 1 (c / 2)
  have hb_pos : 0 < b := lt_min one_pos (half_pos hc)
  have hb_le1 : b ≤ 1 := min_le_left _ _
  have hb_lec : b ≤ c / 2 := min_le_right _ _
  set a : ℝ := b * Real.exp (-4 / c)
  have ha_pos : 0 < a := mul_pos hb_pos (Real.exp_pos _)
  have ha_lt_b : a < b := by
    have hexp : Real.exp (-4 / c) < 1 := Real.exp_lt_one_iff.mpr (by
      exact div_neg_of_neg_of_pos (by norm_num) hc)
    nlinarith
  have hsub_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)),
      ENNReal.ofReal ((c / 2) * x⁻¹) ≤
      ENNReal.ofReal (Φ (((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) := by
    have hrestrict : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)),
        ((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x = (f0 : ℝ → ℝ) x - (h : ℝ → ℝ) x ∧
        (f0 : ℝ → ℝ) x = f0Fun x ∧
        |(h : ℝ → ℝ) x| ≤ M := by
      have h1 : ∀ᵐ x ∂μ,
          ((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x = (f0 : ℝ → ℝ) x - (h : ℝ → ℝ) x ∧
          (f0 : ℝ → ℝ) x = f0Fun x ∧
          |(h : ℝ → ℝ) x| ≤ M := by
        filter_upwards [AEEqFun.coeFn_sub f0 h, AEEqFun.coeFn_mk f0Fun f0Fun_aestronglyMeasurable,
          hM_ae] with x h1 h2 h3
        exact ⟨h1, h2, h3⟩
      have hsub_set : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
        ⟨le_of_lt (lt_trans ha_pos hx.1), le_trans hx.2 hb_le1⟩
      exact ae_restrict_of_ae_restrict_of_subset hsub_set h1
    rw [ae_restrict_iff' measurableSet_Ioc] at hrestrict ⊢
    filter_upwards [hrestrict] with x hx hIoc
    rcases hx hIoc with ⟨hsub, hf0x, hhx⟩
    rcases hIoc with ⟨hax, hxb⟩
    have hx0 : 0 < x := lt_trans ha_pos hax
    have hx1 : x ≤ 1 := le_trans hxb hb_le1
    apply ENNReal.ofReal_le_ofReal
    rw [hsub, hf0x]
    unfold Φ f0Fun
    rw [if_pos hx0]
    have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hx0) hx1
    have habs_lb : (-Real.log x - M) / k ≤ |(-Real.log x - (h : ℝ → ℝ) x) / k| := by
      rw [abs_div, abs_of_pos hk.1]
      apply div_le_div_of_nonneg_right _ (le_of_lt hk.1)
      have h1 : -Real.log x - |(h : ℝ → ℝ) x| ≤ |-Real.log x - (h : ℝ → ℝ) x| := by
        have htri := abs_sub_abs_le_abs_sub (-Real.log x) ((h : ℝ → ℝ) x)
        rw [abs_of_nonneg (by linarith : 0 ≤ -Real.log x)] at htri
        exact htri
      linarith
    have hinv_le : -Real.log x - M / k ≤ (-Real.log x - M) / k := by
      have hk1 : 1 ≤ 1 / k := (one_le_div hk.1).mpr (le_of_lt hlt)
      have hneg : 0 ≤ -Real.log x := by linarith
      have : -Real.log x ≤ (1 / k) * (-Real.log x) := le_mul_of_one_le_left hneg hk1
      have hrw : (-Real.log x - M) / k = (1 / k) * (-Real.log x) - M / k := by ring
      linarith
    have hexp_lb : c * x⁻¹ ≤ Real.exp |(-Real.log x - (h : ℝ → ℝ) x) / k| := by
      calc c * x⁻¹ = Real.exp (-M / k) * Real.exp (-Real.log x) := by
            rw [Real.exp_neg, Real.exp_log hx0]
        _ = Real.exp (-Real.log x - M / k) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp |(-Real.log x - (h : ℝ → ℝ) x) / k| :=
            Real.exp_le_exp.mpr (le_trans hinv_le habs_lb)
    have hcx : 2 ≤ c * x⁻¹ := by
      rw [le_mul_inv_iff₀ hx0]
      have : x ≤ c / 2 := le_trans hxb hb_lec
      linarith
    linarith
  have hle_lint : ∫⁻ x in Set.Ioc a b, ENNReal.ofReal ((c / 2) * x⁻¹) ∂volume ≤ 1 := by
    have hsub_set : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
      ⟨le_of_lt (lt_trans ha_pos hx.1), le_trans hx.2 hb_le1⟩
    calc ∫⁻ x in Set.Ioc a b, ENNReal.ofReal ((c / 2) * x⁻¹) ∂volume
        ≤ ∫⁻ x in Set.Ioc a b,
            ENNReal.ofReal (Φ (((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) ∂volume :=
          lintegral_mono_ae hsub_ae
      _ ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1,
            ENNReal.ofReal (Φ (((f0 - h : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) ∂volume :=
          lintegral_mono_set hsub_set
      _ ≤ 1 := hk.2
  have hint_inv : IntervalIntegrable (fun x : ℝ => (c / 2) * x⁻¹) volume a b := by
    have h0not : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
      intro x hx
      rw [Set.uIcc_of_le (le_of_lt ha_lt_b)] at hx
      linarith [hx.1]
    exact (intervalIntegral.intervalIntegrable_inv h0not continuousOn_id).const_mul (c / 2)
  have hint_on : IntegrableOn (fun x : ℝ => (c / 2) * x⁻¹) (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ha_lt_b)).mp hint_inv
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), 0 ≤ (c / 2) * x⁻¹ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun x hx => ?_
    exact mul_nonneg (by linarith) (inv_nonneg.mpr (le_of_lt (lt_trans ha_pos hx.1)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn] at hle_lint
  have hval : ∫ x in Set.Ioc a b, (c / 2) * x⁻¹ = 2 := by
    rw [← intervalIntegral.integral_of_le (le_of_lt ha_lt_b)]
    rw [intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos ha_pos hb_pos]
    have hba : b / a = Real.exp (4 / c) := by
      dsimp [a]
      rw [div_mul_eq_div_div, div_self (ne_of_gt hb_pos), one_div, ← Real.exp_neg]
      congr 1
      ring
    rw [hba, Real.log_exp]
    field_simp [ne_of_gt hc]
    ring
  rw [hval] at hle_lint
  have h2le1 : (2 : ℝ) ≤ 1 := by
    have := ENNReal.ofReal_le_ofReal_iff (p := 2) (by norm_num : (0 : ℝ) ≤ 1)
    rw [ENNReal.ofReal_one] at this
    exact this.mp hle_lint
  linarith

private lemma f0L_notMem_LInfSub : f0L ∉ LInfSub := by
  intro hmem
  have h1 : 1 ≤ lnorm (f0 - f0) := one_le_lnorm_f0_sub hmem
  rw [sub_self, lnorm_zero] at h1
  linarith

private lemma exists_bad_functional :
    ∃ φ : (ℝ →ₘ[μ] ℝ) →ₗ[ℝ] ℝ,
      (∀ f : ℝ →ₘ[μ] ℝ, (lux f).Nonempty → |φ f| ≤ 1 * lnorm f) ∧
      φ f0 = 1 ∧
      (∀ h : ℝ →ₘ[μ] ℝ, isBoundedAE h → φ h = 0) := by
  let V : Submodule ℝ LPhi := LInfSub ⊔ Submodule.span ℝ {f0L}
  have hdecomp : ∀ v : V, ∃ t : ℝ, ∃ h ∈ LInfSub, (v : LPhi) = h + t • f0L := by
    intro v
    rcases Submodule.mem_sup.mp v.2 with ⟨h, hh, y, hy, hsum⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨t, rfl⟩
    exact ⟨t, h, hh, hsum.symm⟩
  have huniq : ∀ {t₁ t₂ : ℝ} {h₁ h₂ : LPhi},
      h₁ ∈ LInfSub → h₂ ∈ LInfSub → h₁ + t₁ • f0L = h₂ + t₂ • f0L → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ hh₁ hh₂ heq
    by_contra hne
    have hsub : (t₁ - t₂) ≠ 0 := sub_ne_zero.mpr hne
    have h1 : (t₁ - t₂) • f0L = h₂ - h₁ := by
      rw [sub_eq_add_neg, add_smul, neg_smul]
      have : h₁ + t₁ • f0L - h₁ - t₂ • f0L = h₂ + t₂ • f0L - h₁ - t₂ • f0L := by rw [heq]
      have h2 : t₁ • f0L - t₂ • f0L = h₂ - h₁ := by
        calc t₁ • f0L - t₂ • f0L = h₁ + t₁ • f0L - h₁ - t₂ • f0L := by abel
          _ = h₂ + t₂ • f0L - h₁ - t₂ • f0L := this
          _ = h₂ - h₁ := by abel
      rw [← sub_eq_add_neg]
      exact h2
    have hmem : f0L ∈ LInfSub := by
      have : f0L = (t₁ - t₂)⁻¹ • (h₂ - h₁) := by
        rw [← h1, inv_smul_smul₀ hsub]
      rw [this]
      exact LInfSub.smul_mem _ (LInfSub.sub_mem hh₂ hh₁)
    exact f0L_notMem_LInfSub hmem
  let coeff : V → ℝ := fun v => Classical.choose (hdecomp v)
  have hcoeff_spec : ∀ v : V, ∃ h ∈ LInfSub, (v : LPhi) = h + coeff v • f0L :=
    fun v => Classical.choose_spec (hdecomp v)
  have hcoeff_eq : ∀ (v : V) (t : ℝ) (h : LPhi),
      h ∈ LInfSub → (v : LPhi) = h + t • f0L → coeff v = t := by
    intro v t h hh hv
    rcases hcoeff_spec v with ⟨h', hh', hv'⟩
    exact huniq hh' hh (hv'.symm.trans hv)
  let ψ : V →ₗ[ℝ] ℝ :=
    { toFun := coeff
      map_add' := fun u v => by
        rcases hcoeff_spec u with ⟨hu, hhu, hvu⟩
        rcases hcoeff_spec v with ⟨hv, hhv, hvv⟩
        apply hcoeff_eq (u + v) (coeff u + coeff v) (hu + hv) (LInfSub.add_mem hhu hhv)
        change (u : LPhi) + (v : LPhi) = (hu + hv) + (coeff u + coeff v) • f0L
        rw [hvu, hvv, add_smul]
        abel
      map_smul' := fun c u => by
        rcases hcoeff_spec u with ⟨hu, hhu, hvu⟩
        simp only [RingHom.id_apply, smul_eq_mul]
        apply hcoeff_eq (c • u) (c * coeff u) (c • hu) (LInfSub.smul_mem c hhu)
        change c • (u : LPhi) = c • hu + (c * coeff u) • f0L
        rw [hvu, smul_add, mul_smul] }
  let p : LPhi → ℝ := fun f => lnorm f.1
  have hp_smul : ∀ (c : ℝ), 0 < c → ∀ x : LPhi, p (c • x) = c * p x := by
    intro c hc x
    dsimp [p]
    change lnorm (c • x.1) = c * lnorm x.1
    rw [lnorm_smul c x.2, abs_of_pos hc]
  have hp_add : ∀ x y : LPhi, p (x + y) ≤ p x + p y := by
    intro x y
    exact lnorm_add x.2 y.2
  have hψ_le : ∀ v : V, ψ v ≤ p v := by
    intro v
    rcases hcoeff_spec v with ⟨h, hh, hv⟩
    change coeff v ≤ lnorm (v : LPhi).1
    by_cases ht : coeff v ≤ 0
    · exact le_trans ht (lnorm_nonneg _)
    · push Not at ht
      have hscale : (v : LPhi).1 = coeff v • (f0 - (-(coeff v)⁻¹) • h.1) := by
        have hv1 : (v : LPhi).1 = h.1 + coeff v • f0 := congrArg Subtype.val hv
        rw [hv1, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ (ne_of_gt ht), neg_smul, one_smul,
          sub_neg_eq_add, add_comm]
      have hneg_bdd : isBoundedAE ((-(coeff v)⁻¹) • h.1) := by
        have : (-(coeff v)⁻¹) • h ∈ LInfSub := LInfSub.smul_mem _ hh
        exact this
      have hne_sub : (lux (f0 - (-(coeff v)⁻¹) • h.1)).Nonempty :=
        LPhi.sub_mem f0_mem_LPhi (mem_LPhi_of_isBoundedAE hneg_bdd)
      rw [hscale, lnorm_smul (coeff v) hne_sub, abs_of_pos ht]
      have h1 := one_le_lnorm_f0_sub hneg_bdd
      nlinarith
  let ψP : LPhi →ₗ.[ℝ] ℝ := { domain := V, toFun := ψ }
  obtain ⟨φ₀, hφ₀_ext, hφ₀_le⟩ :=
    exists_extension_of_le_sublinear ψP p hp_smul hp_add hψ_le
  obtain ⟨φ, hφ_ext⟩ := LinearMap.exists_extend φ₀
  have hφ_on : ∀ f : LPhi, φ f.1 = φ₀ f := fun f => by
    have := LinearMap.congr_fun hφ_ext f
    exact this
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro f hf
    rw [one_mul]
    let fL : LPhi := ⟨f, hf⟩
    rw [show φ f = φ₀ fL from hφ_on fL]
    rw [abs_le]
    refine ⟨?_, hφ₀_le fL⟩
    have hneg := hφ₀_le (-fL)
    rw [map_neg] at hneg
    have hln : p (-fL) = lnorm f := by
      change lnorm (-f) = lnorm f
      rw [← neg_one_smul ℝ f, lnorm_smul (-1) hf]
      simp
    linarith
  · have hf0_mem : f0L ∈ V := Submodule.mem_sup_right (Submodule.mem_span_singleton_self f0L)
    rw [show φ f0 = φ₀ f0L from hφ_on f0L]
    have h1 := hφ₀_ext ⟨f0L, hf0_mem⟩
    rw [h1]
    exact hcoeff_eq ⟨f0L, hf0_mem⟩ 1 0 LInfSub.zero_mem (by simp)
  · intro h hh
    let hL : LPhi := ⟨h, mem_LPhi_of_isBoundedAE hh⟩
    have hh_mem : hL ∈ V := Submodule.mem_sup_left hh
    rw [show φ h = φ₀ hL from hφ_on hL]
    have h1 := hφ₀_ext ⟨hL, hh_mem⟩
    rw [h1]
    exact hcoeff_eq ⟨hL, hh_mem⟩ 0 hL hh (by simp)

private lemma abs_le_exp_one_add_psi (t : ℝ) : |t| ≤ Real.exp 1 + Ψ t := by
  unfold Ψ
  by_cases h : |t| ≤ Real.exp 1
  · have hnn : 0 ≤ |t| * max 0 (Real.log |t|) := mul_nonneg (abs_nonneg t) (le_max_left _ _)
    linarith
  · push Not at h
    have hlog : 1 ≤ Real.log |t| := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (le_of_lt h)
    have hmax : 1 ≤ max 0 (Real.log |t|) := le_trans hlog (le_max_right _ _)
    have hmul : |t| ≤ |t| * max 0 (Real.log |t|) := le_mul_of_one_le_right (abs_nonneg t) hmax
    linarith [Real.exp_pos 1]

private lemma integrable_of_psi_lt_top (g : ℝ →ₘ[μ] ℝ)
    (hg : ∫⁻ x, ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x)) ∂μ < ⊤) :
    Integrable (g : ℝ → ℝ) μ := by
  refine ⟨g.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have hle : ∀ x : ℝ,
      ‖(g : ℝ → ℝ) x‖ₑ ≤
      ENNReal.ofReal (Real.exp 1) + ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x)) := by
    intro x
    rw [Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |(g : ℝ → ℝ) x|
        ≤ ENNReal.ofReal (Real.exp 1 + Ψ ((g : ℝ → ℝ) x)) :=
          ENNReal.ofReal_le_ofReal (abs_le_exp_one_add_psi _)
      _ = ENNReal.ofReal (Real.exp 1) + ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x)) :=
          ENNReal.ofReal_add (le_of_lt (Real.exp_pos 1))
            (mul_nonneg (abs_nonneg _) (le_max_left _ _))
  calc ∫⁻ x, ‖(g : ℝ → ℝ) x‖ₑ ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp 1) + ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x))) ∂μ :=
        lintegral_mono hle
    _ = (∫⁻ _x, ENNReal.ofReal (Real.exp 1) ∂μ) +
        (∫⁻ x, ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x)) ∂μ) :=
        lintegral_add_left measurable_const _
    _ = ENNReal.ofReal (Real.exp 1) * μ Set.univ +
        (∫⁻ x, ENNReal.ofReal (Ψ ((g : ℝ → ℝ) x)) ∂μ) := by
        rw [lintegral_const]
    _ < ⊤ := by
        rw [mu_univ, mul_one]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hg⟩

end P_mo_477970

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477970.main) := by
  intro hmain
  obtain ⟨φ, hφ_bdd, hφ_f0, hφ_inf⟩ := P_mo_477970.exists_bad_functional
  obtain ⟨g, hg_psi, hg_rep⟩ := hmain φ ⟨1, hφ_bdd⟩
  have hg_int : MeasureTheory.Integrable (g : ℝ → ℝ) OMA.S_mo_477970.μ :=
    P_mo_477970.integrable_of_psi_lt_top g hg_psi
  let g' : ℝ → ℝ := g.aemeasurable.mk (g : ℝ → ℝ)
  have hg'_meas : Measurable g' := g.aemeasurable.measurable_mk
  have hg'_ae : (g : ℝ → ℝ) =ᵐ[OMA.S_mo_477970.μ] g' := g.aemeasurable.ae_eq_mk
  let sgnFun : ℝ → ℝ := fun x => if 0 ≤ g' x then 1 else -1
  have hsgn_meas : Measurable sgnFun :=
    Measurable.ite (measurableSet_Ici.preimage hg'_meas) measurable_const measurable_const
  let h : ℝ →ₘ[OMA.S_mo_477970.μ] ℝ :=
    MeasureTheory.AEEqFun.mk sgnFun hsgn_meas.aestronglyMeasurable
  have hh_bdd : P_mo_477970.isBoundedAE h := by
    refine ⟨1, by norm_num, ?_⟩
    filter_upwards [MeasureTheory.AEEqFun.coeFn_mk sgnFun hsgn_meas.aestronglyMeasurable] with x hx
    rw [hx]
    dsimp [sgnFun]
    split_ifs <;> norm_num
  have hzero : ∫ x, |(g : ℝ → ℝ) x| ∂OMA.S_mo_477970.μ = 0 := by
    have h1 := hφ_inf h hh_bdd
    have h2 := hg_rep h (P_mo_477970.mem_LPhi_of_isBoundedAE hh_bdd)
    have hmul_ae : (fun x => (h : ℝ → ℝ) x * (g : ℝ → ℝ) x) =ᵐ[OMA.S_mo_477970.μ]
        (fun x => |(g : ℝ → ℝ) x|) := by
      filter_upwards [MeasureTheory.AEEqFun.coeFn_mk sgnFun hsgn_meas.aestronglyMeasurable,
        hg'_ae] with x hhx hgx
      rw [hhx, hgx]
      dsimp [sgnFun]
      split_ifs with hge
      · rw [one_mul, abs_of_nonneg hge]
      · push Not at hge
        rw [neg_one_mul, abs_of_neg hge]
    rw [← MeasureTheory.integral_congr_ae hmul_ae, ← h2, h1]
  have hg_zero_ae : (g : ℝ → ℝ) =ᵐ[OMA.S_mo_477970.μ] 0 := by
    have habs_zero : (fun x => |(g : ℝ → ℝ) x|) =ᵐ[OMA.S_mo_477970.μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => abs_nonneg _) hg_int.abs).mp hzero
    filter_upwards [habs_zero] with x hx
    exact abs_eq_zero.mp hx
  have hf0_eq := hg_rep P_mo_477970.f0 P_mo_477970.f0_mem_LPhi
  have hprod_zero : (fun x => (P_mo_477970.f0 : ℝ → ℝ) x * (g : ℝ → ℝ) x) =ᵐ[OMA.S_mo_477970.μ]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hg_zero_ae] with x hx
    simp [hx]
  rw [MeasureTheory.integral_congr_ae hprod_zero, MeasureTheory.integral_zero, hφ_f0] at hf0_eq
  norm_num at hf0_eq
