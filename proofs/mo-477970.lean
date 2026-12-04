import OMAStatements.S_mo_477970
open MeasureTheory Set
open OMA.S_mo_477970

namespace OMA.X_mo_477970

lemma Φ_nonneg (t : ℝ) : 0 ≤ Φ t := by
  unfold Φ; linarith [Real.add_one_le_exp |t|, abs_nonneg t]

lemma Φ_neg (t : ℝ) : Φ (-t) = Φ t := by simp [Φ]

lemma Φ_mono {s t : ℝ} (h : |s| ≤ |t|) : Φ s ≤ Φ t := by
  unfold Φ; linarith [Real.exp_le_exp.2 h]

lemma Φ_convex (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Φ (a * u + b * v) ≤ a * Φ u + b * Φ v := by
  unfold Φ
  have h1 : |a * u + b * v| ≤ a * |u| + b * |v| := by
    calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 := convexOn_exp.2 (mem_univ |u|) (mem_univ |v|) ha hb hab
  simp only [smul_eq_mul] at h2
  have h3 := Real.exp_le_exp.2 h1
  nlinarith

lemma μ_univ : μ univ = 1 := by simp [μ]

instance : IsFiniteMeasure μ := by unfold μ; infer_instance

lemma mem_lux {f : ℝ →ₘ[μ] ℝ} {k : ℝ} :
    k ∈ lux f ↔ 0 < k ∧ ∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) ∂μ ≤ 1 := Iff.rfl

lemma Φ_cont : Continuous Φ := by unfold Φ; fun_prop

lemma aem (f : ℝ →ₘ[μ] ℝ) (a : ℝ) :
    AEMeasurable (fun x => ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / a))) μ :=
  ENNReal.measurable_ofReal.comp_aemeasurable (Φ_cont.measurable.comp_aemeasurable
    (f.aestronglyMeasurable.aemeasurable.div_const a))

lemma lux_add {f g : ℝ →ₘ[μ] ℝ} {a b : ℝ} (ha : a ∈ lux f) (hb : b ∈ lux g) :
    a + b ∈ lux (f + g) := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  refine ⟨add_pos ha0 hb0, ?_⟩
  have hab : 0 < a + b := add_pos ha0 hb0
  have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal (Φ (((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (a + b))) ≤
      ENNReal.ofReal (a / (a + b)) * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / a)) +
      ENNReal.ofReal (b / (a + b)) * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / b)) := by
    filter_upwards [AEEqFun.coeFn_add f g] with x hx
    rw [hx, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Φ_nonneg _)) (mul_nonneg (by positivity) (Φ_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have e : (f x + g x) / (a + b) = a / (a + b) * (f x / a) + b / (a + b) * (g x / b) := by
      field_simp
    rw [Pi.add_apply, e]
    exact Φ_convex _ _ _ _ (by positivity) (by positivity) (by field_simp)
  calc ∫⁻ x, ENNReal.ofReal (Φ (((f + g : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / (a + b))) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (a / (a + b)) * ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / a)) +
          ENNReal.ofReal (b / (a + b)) * ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / b))) ∂μ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (a / (a + b)) * ∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / a)) ∂μ +
          ENNReal.ofReal (b / (a + b)) * ∫⁻ x, ENNReal.ofReal (Φ ((g : ℝ → ℝ) x / b)) ∂μ := by
        rw [lintegral_add_left' ((aem f a).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (a / (a + b)) * 1 + ENNReal.ofReal (b / (a + b)) * 1 := by gcongr
    _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [show a / (a + b) + b / (a + b) = 1 by field_simp]; simp


lemma Φ_congr {s t : ℝ} (h : |s| = |t|) : Φ s = Φ t := by unfold Φ; rw [h]

lemma lux_smul {f : ℝ →ₘ[μ] ℝ} {k c : ℝ} (hk : k ∈ lux f) (hc : c ≠ 0) :
    |c| * k ∈ lux (c • f) := by
  obtain ⟨hk0, hk1⟩ := hk
  refine ⟨mul_pos (abs_pos.2 hc) hk0, le_trans (le_of_eq ?_) hk1⟩
  refine lintegral_congr_ae ?_
  filter_upwards [AEEqFun.coeFn_smul c f] with x hx
  rw [hx]
  congr 1
  apply Φ_congr
  simp only [Pi.smul_apply, smul_eq_mul, abs_div, abs_mul, abs_abs]
  field_simp

lemma lux_zero {k : ℝ} (hk : 0 < k) : k ∈ lux (0 : ℝ →ₘ[μ] ℝ) := by
  refine ⟨hk, le_trans (le_of_eq ?_) zero_le_one⟩
  rw [← lintegral_zero (μ := μ)]
  refine lintegral_congr_ae ?_
  filter_upwards [AEEqFun.coeFn_zero (μ := μ) (β := ℝ)] with x hx
  rw [hx]; simp [Φ]

def E : Submodule ℝ (ℝ →ₘ[μ] ℝ) where
  carrier := {f | (lux f).Nonempty}
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, lux_add ha hb⟩
  zero_mem' := ⟨1, lux_zero one_pos⟩
  smul_mem' := by
    rintro c f ⟨k, hk⟩
    by_cases hc : c = 0
    · subst hc; rw [zero_smul]; exact ⟨1, lux_zero one_pos⟩
    · exact ⟨_, lux_smul hk hc⟩

lemma mem_E {f : ℝ →ₘ[μ] ℝ} : f ∈ E ↔ (lux f).Nonempty := Iff.rfl

lemma lux_bdd (f : ℝ →ₘ[μ] ℝ) : BddBelow (lux f) := ⟨0, fun _ hk => hk.1.le⟩

lemma lnorm_nonneg (f : ℝ →ₘ[μ] ℝ) : 0 ≤ lnorm f := Real.sInf_nonneg fun _ hk => hk.1.le

lemma lnorm_le {f : ℝ →ₘ[μ] ℝ} {k : ℝ} (hk : k ∈ lux f) : lnorm f ≤ k := csInf_le (lux_bdd f) hk

lemma lnorm_add {f g : ℝ →ₘ[μ] ℝ} (hf : (lux f).Nonempty) (hg : (lux g).Nonempty) :
    lnorm (f + g) ≤ lnorm f + lnorm g := by
  have h1 : ∀ a ∈ lux f, lnorm (f + g) - a ≤ lnorm g := fun a ha =>
    le_csInf hg fun b hb => by linarith [lnorm_le (lux_add ha hb)]
  have h2 : lnorm (f + g) - lnorm g ≤ lnorm f :=
    le_csInf hf fun a ha => by linarith [h1 a ha]
  linarith

lemma lnorm_smul {f : ℝ →ₘ[μ] ℝ} (hf : (lux f).Nonempty) {c : ℝ} (hc : 0 < c) :
    lnorm (c • f) = c * lnorm f := by
  apply le_antisymm
  · have : lnorm (c • f) / c ≤ lnorm f := le_csInf hf fun k hk => by
      have := lnorm_le (lux_smul hk hc.ne')
      rw [abs_of_pos hc] at this
      rw [div_le_iff₀ hc]; linarith
    rw [div_le_iff₀ hc] at this; linarith
  · obtain ⟨k0, hk0⟩ := hf
    have hne : (lux (c • f)).Nonempty := ⟨_, lux_smul hk0 hc.ne'⟩
    refine le_csInf hne fun k hk => ?_
    have h := lux_smul hk (inv_ne_zero hc.ne')
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, abs_of_pos (inv_pos.2 hc)] at h
    have := lnorm_le h
    rw [← le_div_iff₀' hc, div_eq_inv_mul]; exact this

lemma lux_neg (f : ℝ →ₘ[μ] ℝ) : lux (-f) = lux f := by
  ext k
  constructor
  · intro hk
    have := lux_smul hk (show (-1 : ℝ) ≠ 0 by norm_num)
    rwa [neg_one_smul, neg_neg, abs_neg, abs_one, one_mul] at this
  · intro hk
    have := lux_smul hk (show (-1 : ℝ) ≠ 0 by norm_num)
    rwa [neg_one_smul, abs_neg, abs_one, one_mul] at this

lemma lnorm_neg (f : ℝ →ₘ[μ] ℝ) : lnorm (-f) = lnorm f := by
  unfold lnorm; rw [lux_neg]


lemma hμ : μ = volume.restrict (Ioc (0:ℝ) 1) := (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm

lemma ae_Ioc : ∀ᵐ x ∂μ, x ∈ Ioc (0:ℝ) 1 := by rw [hμ]; exact ae_restrict_mem measurableSet_Ioc

lemma lint_eq (F : ℝ → ENNReal) : ∫⁻ x, F x ∂μ = ∫⁻ x in Ioc (0:ℝ) 1, F x := by rw [hμ]

lemma ae_tr (P : ℝ → Prop) (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) 1)), P x := by
  rwa [hμ] at h

noncomputable def f₀ : ℝ →ₘ[μ] ℝ :=
  AEEqFun.mk (fun x : ℝ => -Real.log x) Real.measurable_log.neg.aestronglyMeasurable

lemma f₀_ae : ∀ᵐ x ∂μ, (f₀ : ℝ → ℝ) x = -Real.log x := AEEqFun.coeFn_mk _ _

lemma f₀_mem : f₀ ∈ E := by
  refine ⟨3, by norm_num, ?_⟩
  have hF : ∀ x ∈ Ioc (0:ℝ) 1, Φ (-Real.log x / 3) = x ^ (-(1:ℝ)/3) - 1 := by
    intro x hx
    have hl : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
    unfold Φ
    rw [abs_of_nonneg (by linarith), Real.rpow_def_of_pos hx.1]
    congr 2; ring
  have hnn : ∀ x ∈ Ioc (0:ℝ) 1, 0 ≤ x ^ (-(1:ℝ)/3) - 1 := fun x hx => by
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx.1 hx.2 (by norm_num : -(1:ℝ)/3 ≤ 0)
    linarith
  have hint : IntegrableOn (fun x : ℝ => x ^ (-(1:ℝ)/3) - 1) (Ioc 0 1) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num : -1 < -(1:ℝ)/3)).sub
      (intervalIntegrable_const (c := (1:ℝ)))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
  have hI : ∫ x in Ioc (0:ℝ) 1, (x ^ (-(1:ℝ)/3) - 1) = 1/2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)) intervalIntegrable_const,
      integral_rpow (Or.inl (by norm_num))]
    norm_num
  calc ∫⁻ x, ENNReal.ofReal (Φ ((f₀ : ℝ → ℝ) x / 3)) ∂μ
      = ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal (x ^ (-(1:ℝ)/3) - 1) := by
        rw [lint_eq (fun x => ENNReal.ofReal (Φ ((f₀ : ℝ → ℝ) x / 3)))]
        refine lintegral_congr_ae ?_
        have h1 := ae_tr _ f₀_ae
        filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with x hx hx2
        rw [hx, hF x hx2]
    _ = ENNReal.ofReal (∫ x in Ioc (0:ℝ) 1, (x ^ (-(1:ℝ)/3) - 1)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hnn x hx
    _ ≤ 1 := by rw [hI]; norm_num

def W0 : Submodule ℝ (ℝ →ₘ[μ] ℝ) where
  carrier := {f | ∃ M : ℝ, ∀ᵐ x ∂μ, |(f : ℝ → ℝ) x| ≤ M}
  add_mem' := by
    rintro f g ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M + N, ?_⟩
    filter_upwards [hM, hN, AEEqFun.coeFn_add f g] with x h1 h2 h3
    rw [h3, Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  zero_mem' := ⟨0, by filter_upwards [AEEqFun.coeFn_zero (μ := μ) (β := ℝ)] with x hx; simp [hx]⟩
  smul_mem' := by
    rintro c f ⟨M, hM⟩
    refine ⟨|c| * M, ?_⟩
    filter_upwards [hM, AEEqFun.coeFn_smul c f] with x h1 h2
    rw [h2, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

lemma W0_le_E : W0 ≤ E := by
  rintro w ⟨M, hM⟩
  set M' := max M 0
  refine ⟨2 * (M' + 1), by positivity, ?_⟩
  have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal (Φ ((w : ℝ → ℝ) x / (2 * (M' + 1)))) ≤ 1 := by
    filter_upwards [hM] with x hx
    rw [ENNReal.ofReal_le_one]
    have h1 : |(w : ℝ → ℝ) x / (2 * (M' + 1))| ≤ 1/2 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * (M' + 1)), div_le_iff₀ (by positivity)]
      have : M ≤ M' := le_max_left _ _
      linarith
    have h2 := Real.exp_le_exp.2 h1
    have h3 : Real.exp (1/2) ≤ 2 := by
      have := Real.log_two_gt_d9
      calc Real.exp (1/2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 2 := Real.exp_log (by norm_num)
    unfold Φ; linarith
  calc ∫⁻ x, ENNReal.ofReal (Φ ((w : ℝ → ℝ) x / (2 * (M' + 1)))) ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono_ae hpt
    _ = 1 := by rw [lintegral_one, μ_univ]

lemma inv_lintegral_top : ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal x⁻¹ = ⊤ := by
  by_contra h
  have hint : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) := by
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x in Ioc (0:ℝ) 1, ‖x⁻¹‖ₑ = ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal x⁻¹ := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
          exact Real.enorm_eq_ofReal (inv_nonneg.2 hx.1.le)
      _ < ⊤ := lt_top_iff_ne_top.2 h
  have := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint
  rw [intervalIntegrable_inv_iff] at this
  rcases this with h1 | h1
  · norm_num at h1
  · exact h1 (by simp)

lemma lower {w : ℝ →ₘ[μ] ℝ} (hw : w ∈ W0) {c k : ℝ} (hc : 0 < c) (hk : k ∈ lux (w + c • f₀)) :
    c < k := by
  obtain ⟨M, hM⟩ := hw
  obtain ⟨hk0, hk1⟩ := hk
  by_contra hck
  replace hck : k ≤ c := not_lt.mp hck
  set A := Real.exp (-(M / k))
  have hA : 0 < A := Real.exp_pos _
  have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal (A * x⁻¹) - 1 ≤
      ENNReal.ofReal (Φ (((w + c • f₀ : ℝ →ₘ[μ] ℝ) : ℝ → ℝ) x / k)) := by
    filter_upwards [hM, f₀_ae, ae_Ioc, AEEqFun.coeFn_add w (c • f₀), AEEqFun.coeFn_smul c f₀]
      with x h1 h2 h3 h4 h5
    rw [h4, Pi.add_apply, h5, Pi.smul_apply, h2, smul_eq_mul]
    have hl : Real.log x ≤ 0 := Real.log_nonpos h3.1.le h3.2
    have hwx : -M ≤ (w : ℝ → ℝ) x := by linarith [neg_abs_le ((w : ℝ → ℝ) x)]
    have hck' : 1 ≤ c / k := by rw [le_div_iff₀ hk0]; linarith
    have ht : -(M / k) + -Real.log x ≤ ((w : ℝ → ℝ) x + c * -Real.log x) / k := by
      rw [add_div]
      have e1 : -M / k ≤ (w : ℝ → ℝ) x / k := div_le_div_of_nonneg_right hwx hk0.le
      have e2 : -Real.log x ≤ c * -Real.log x / k := by
        rw [mul_div_right_comm]
        nlinarith
      rw [neg_div] at e1
      linarith [e1, e2]
    have hexp : A * x⁻¹ ≤ Real.exp (((w : ℝ → ℝ) x + c * -Real.log x) / k) := by
      calc A * x⁻¹ = Real.exp (-(M / k) + -Real.log x) := by
            rw [Real.exp_add, Real.exp_neg (Real.log x), Real.exp_log h3.1]
        _ ≤ _ := Real.exp_le_exp.2 ht
    have hΦ : Real.exp (((w : ℝ → ℝ) x + c * -Real.log x) / k) - 1 ≤
        Φ (((w : ℝ → ℝ) x + c * -Real.log x) / k) := by
      unfold Φ; linarith [Real.exp_le_exp.2 (le_abs_self (((w : ℝ → ℝ) x + c * -Real.log x) / k))]
    calc ENNReal.ofReal (A * x⁻¹) - 1 = ENNReal.ofReal (A * x⁻¹ - 1) := by
          rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  have htop : ∫⁻ x, ENNReal.ofReal (A * x⁻¹) ∂μ = ⊤ := by
    rw [hμ]
    have : ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal (A * x⁻¹) =
        ENNReal.ofReal A * ∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal x⁻¹ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [ENNReal.ofReal_mul hA.le]
    rw [this, inv_lintegral_top, ENNReal.mul_top (by simpa using hA)]
  have h2 : ∫⁻ x, ENNReal.ofReal (A * x⁻¹) ∂μ - ∫⁻ _, (1 : ENNReal) ∂μ ≤
      ∫⁻ x, (ENNReal.ofReal (A * x⁻¹) - 1) ∂μ :=
    lintegral_sub_le _ _ measurable_const
  rw [htop, lintegral_one, μ_univ, ENNReal.top_sub ENNReal.one_ne_top] at h2
  have h3 := (h2.trans (lintegral_mono_ae hpt)).trans hk1
  exact absurd h3 (by simp)


lemma lnorm_ge {w : ℝ →ₘ[μ] ℝ} (hw : w ∈ W0) (c : ℝ) : c ≤ lnorm (w + c • f₀) := by
  rcases le_or_gt c 0 with hc | hc
  · exact hc.trans (lnorm_nonneg _)
  · have hmem : w + c • f₀ ∈ E := E.add_mem (W0_le_E hw) (E.smul_mem c f₀_mem)
    exact le_csInf hmem fun k hk => (lower hw hc hk).le

noncomputable def N (x : ↥E) : ℝ := lnorm (x : ℝ →ₘ[μ] ℝ)

noncomputable def W' : Submodule ℝ ↥E := W0.comap E.subtype

noncomputable def f₀E : ↥E := ⟨f₀, f₀_mem⟩

noncomputable def ψ0 : ↥E →ₗ.[ℝ] ℝ := ⟨W', 0⟩

lemma f₀E_not : f₀E ∉ ψ0.domain := by
  intro h
  change f₀E ∈ W' at h
  have hw : -f₀ ∈ W0 := W0.neg_mem h
  have h1 := lower hw one_pos (k := 1 / 2) (by
    rw [one_smul, neg_add_cancel]; exact lux_zero (by norm_num))
  norm_num at h1

noncomputable def ψ : ↥E →ₗ.[ℝ] ℝ := ψ0.supSpanSingleton f₀E 1 f₀E_not

lemma exists_g : ∃ g : ↥E →ₗ[ℝ] ℝ, (∀ x : ψ.domain, g x = ψ x) ∧ ∀ x, g x ≤ N x := by
  refine exists_extension_of_le_sublinear ψ N ?_ ?_ ?_
  · intro c hc x
    exact lnorm_smul x.2 hc
  · intro x y
    exact lnorm_add x.2 y.2
  · rintro ⟨x, hx⟩
    have hx' := hx
    rw [ψ, LinearPMap.domain_supSpanSingleton] at hx'
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have key := LinearPMap.supSpanSingleton_apply_mk ψ0 f₀E 1 f₀E_not y hy c
    have e : ψ ⟨y + c • f₀E, hx⟩ = c := by
      calc ψ ⟨y + c • f₀E, hx⟩ = ψ0 ⟨y, hy⟩ + (RingHom.id ℝ) c • (1:ℝ) := key
        _ = c := by simp [ψ0]
    rw [e]
    exact lnorm_ge (w := (y : ℝ →ₘ[μ] ℝ)) hy c

lemma Ψ_bound (t : ℝ) : |t| ≤ Ψ t + Real.exp 1 := by
  unfold Ψ
  rcases le_or_gt |t| (Real.exp 1) with h | h
  · nlinarith [abs_nonneg t, le_max_left 0 (Real.log |t|)]
  · have hl : 1 ≤ Real.log |t| := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h.le
    have : 1 ≤ max 0 (Real.log |t|) := hl.trans (le_max_right _ _)
    nlinarith [abs_nonneg t, Real.exp_pos 1]

end OMA.X_mo_477970

open OMA.X_mo_477970

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477970.main) := by
  intro hmain
  obtain ⟨g, hg1, hg2⟩ := exists_g
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend g
  have hφE : ∀ f (hf : f ∈ E), φ f = g ⟨f, hf⟩ := fun f hf => by
    rw [← hφ]; rfl
  have hbound : ∀ f : ℝ →ₘ[μ] ℝ, (lux f).Nonempty → |φ f| ≤ 1 * lnorm f := by
    intro f hf
    rw [hφE f hf, one_mul, abs_le]
    constructor
    · have := hg2 (-⟨f, hf⟩)
      rw [map_neg] at this
      have e : N (-⟨f, hf⟩) = lnorm f := lnorm_neg f
      linarith
    · exact hg2 ⟨f, hf⟩
  have hφ0 : φ f₀ = 1 := by
    rw [hφE f₀ f₀_mem]
    have hmem : f₀E ∈ ψ.domain := by
      rw [ψ, LinearPMap.domain_supSpanSingleton]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have := hg1 ⟨f₀E, hmem⟩
    rw [show (⟨f₀, f₀_mem⟩ : ↥E) = f₀E from rfl]
    exact this.trans (LinearPMap.supSpanSingleton_apply_self (f := ψ0) (x := f₀E) (y := (1:ℝ)) f₀E_not)
  have hφW : ∀ w (hw : w ∈ W0), φ w = 0 := by
    intro w hw
    rw [hφE w (W0_le_E hw)]
    have hy : (⟨w, W0_le_E hw⟩ : ↥E) ∈ W' := hw
    have hmem : (⟨w, W0_le_E hw⟩ : ↥E) + (0:ℝ) • f₀E ∈ ψ.domain := by
      rw [ψ, LinearPMap.domain_supSpanSingleton]
      exact Submodule.mem_sup.2 ⟨_, hy, _, Submodule.mem_span_singleton.2 ⟨0, rfl⟩, rfl⟩
    have := hg1 ⟨_, hmem⟩
    have key := LinearPMap.supSpanSingleton_apply_mk ψ0 f₀E 1 f₀E_not _ hy 0
    have e1 : (⟨w, W0_le_E hw⟩ : ↥E) = ⟨w, W0_le_E hw⟩ + (0:ℝ) • f₀E := by simp
    rw [e1]
    exact this.trans (key.trans (by simp [ψ0]))
  obtain ⟨g', hΨ, hrep⟩ := hmain φ ⟨1, hbound⟩
  have hint : Integrable (g' : ℝ → ℝ) μ := by
    refine ⟨g'.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ x, ‖(g' : ℝ → ℝ) x‖ₑ ∂μ ≤ ∫⁻ x, (ENNReal.ofReal (Ψ ((g' : ℝ → ℝ) x)) + ENNReal.ofReal (Real.exp 1)) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add ?_ (Real.exp_pos 1).le]
          · exact ENNReal.ofReal_le_ofReal (Ψ_bound _)
          · unfold Ψ; exact mul_nonneg (abs_nonneg _) (le_max_left _ _)
      _ = ∫⁻ x, ENNReal.ofReal (Ψ ((g' : ℝ → ℝ) x)) ∂μ + ENNReal.ofReal (Real.exp 1) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, μ_univ, mul_one]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hΨ, ENNReal.ofReal_lt_top⟩
  have hzero : (g' : ℝ → ℝ) =ᵐ[μ] 0 := by
    refine hint.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
    set w : ℝ →ₘ[μ] ℝ := AEEqFun.mk (s.indicator (fun _ => (1:ℝ)))
      ((measurable_const.indicator hs).aestronglyMeasurable)
    have hw : w ∈ W0 := ⟨1, by
      filter_upwards [AEEqFun.coeFn_mk (μ := μ) (s.indicator (fun _ => (1:ℝ)))
        ((measurable_const.indicator hs).aestronglyMeasurable)] with x hx
      rw [hx]; by_cases h : x ∈ s <;> simp [h]⟩
    have h1 := hrep w (W0_le_E hw)
    rw [hφW w hw] at h1
    rw [← integral_indicator hs, h1]
    refine integral_congr_ae ?_
    filter_upwards [AEEqFun.coeFn_mk (μ := μ) (s.indicator (fun _ => (1:ℝ)))
        ((measurable_const.indicator hs).aestronglyMeasurable)] with x hx
    rw [hx]; by_cases h : x ∈ s <;> simp [h]
  have h2 := hrep f₀ f₀_mem
  rw [hφ0] at h2
  have h3 : ∫ x, (f₀ : ℝ → ℝ) x * (g' : ℝ → ℝ) x ∂μ = 0 := by
    rw [← integral_zero ℝ ℝ (μ := μ)]
    refine integral_congr_ae ?_
    filter_upwards [hzero] with x hx
    rw [hx]; simp
  rw [h3] at h2
  norm_num at h2
