import OMAStatements.S_mo_81118
import Mathlib

namespace Mo81118Proof

open OMA.S_mo_81118 MeasureTheory Matrix Filter Topology
open scoped Matrix Matrix.Norms.Frobenius FourierTransform Real ComplexConjugate ENNReal

/-! ### Section 1: Spherical unitary principal series of `GL_2(ℝ)` on `L²(ℝ)` -/

private abbrev H2 : Type := Lp ℂ 2 (volume : Measure ℝ)

private noncomputable def mob (g : GLR 2) (t : ℝ) : ℝ :=
  (g.1 0 1 + g.1 1 1 * t) / (g.1 0 0 + g.1 1 0 * t)

private noncomputable def jac (g : GLR 2) (t : ℝ) : ℝ :=
  |g.1.det| / (g.1 0 0 + g.1 1 0 * t) ^ 2

private noncomputable def rawAct (g : GLR 2) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((Real.sqrt |g.1.det| / |g.1 0 0 + g.1 1 0 * t| : ℝ) : ℂ) * f (mob g t)

private theorem gl2_det (g : GLR 2) : g.1.det = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 :=
  Matrix.det_fin_two g.1

private theorem gl2_det_ne (g : GLR 2) : g.1.det ≠ 0 :=
  g.det.ne_zero

private theorem denom_ae_ne (g : GLR 2) : ∀ᵐ t : ℝ, g.1 0 0 + g.1 1 0 * t ≠ 0 := by
  by_cases hc : g.1 1 0 = 0
  · have ha : g.1 0 0 ≠ 0 := fun ha => gl2_det_ne g (by simp [gl2_det, ha, hc])
    exact Eventually.of_forall fun t => by simp [hc, ha]
  · rw [ae_iff]
    refine measure_mono_null (t := {-g.1 0 0 / g.1 1 0}) (fun t ht => ?_) Real.volume_singleton
    have h0 : g.1 0 0 + g.1 1 0 * t = 0 := not_not.mp ht
    rw [Set.mem_singleton_iff, eq_div_iff hc]; linarith

private theorem hasDerivAt_mob (g : GLR 2) {t : ℝ} (ht : g.1 0 0 + g.1 1 0 * t ≠ 0) :
    HasDerivAt (mob g) (g.1.det / (g.1 0 0 + g.1 1 0 * t) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => g.1 0 1 + g.1 1 1 * s) (g.1 1 1) t := by
    simpa using (hasDerivAt_id t).const_mul (g.1 1 1) |>.const_add (g.1 0 1)
  have h2 : HasDerivAt (fun s : ℝ => g.1 0 0 + g.1 1 0 * s) (g.1 1 0) t := by
    simpa using (hasDerivAt_id t).const_mul (g.1 1 0) |>.const_add (g.1 0 0)
  have hq := h1.div h2 ht
  have heq : (g.1 1 1 * (g.1 0 0 + g.1 1 0 * t) - (g.1 0 1 + g.1 1 1 * t) * g.1 1 0) /
      (g.1 0 0 + g.1 1 0 * t) ^ 2 = g.1.det / (g.1 0 0 + g.1 1 0 * t) ^ 2 := by
    rw [gl2_det]; ring
  rwa [heq] at hq

private theorem mob_inv_apply (g : GLR 2) {t : ℝ} (ht : g.1 0 0 + g.1 1 0 * t ≠ 0) :
    g⁻¹.1 0 0 + g⁻¹.1 1 0 * mob g t ≠ 0 ∧ mob g⁻¹ (mob g t) = t := by
  have hmul : g.1 * g⁻¹.1 = 1 := by
    simp
  have e00 : g.1 0 0 * g⁻¹.1 0 0 + g.1 0 1 * g⁻¹.1 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 0) 0
  have e10 : g.1 1 0 * g⁻¹.1 0 0 + g.1 1 1 * g⁻¹.1 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 1) 0
  have e01 : g.1 0 0 * g⁻¹.1 0 1 + g.1 0 1 * g⁻¹.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 0) 1
  have e11 : g.1 1 0 * g⁻¹.1 0 1 + g.1 1 1 * g⁻¹.1 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hmul 1) 1
  have hd : g⁻¹.1 0 0 + g⁻¹.1 1 0 * mob g t = (g.1 0 0 + g.1 1 0 * t)⁻¹ := by
    refine mul_right_cancel₀ ht ?_
    rw [inv_mul_cancel₀ ht, mob, add_mul, mul_div_assoc', div_mul_cancel₀ _ ht]
    linear_combination e00 + t * e10
  have hn : g⁻¹.1 0 1 + g⁻¹.1 1 1 * mob g t = t * (g.1 0 0 + g.1 1 0 * t)⁻¹ := by
    refine mul_right_cancel₀ ht ?_
    rw [mul_assoc, inv_mul_cancel₀ ht, mul_one, mob, add_mul, mul_div_assoc', div_mul_cancel₀ _ ht]
    linear_combination e01 + t * e11
  exact ⟨by rw [hd]; exact inv_ne_zero ht,
    by rw [mob, hn, hd, mul_div_cancel_right₀ _ (inv_ne_zero ht)]⟩

private theorem map_mob_jac (g : GLR 2) :
    Measure.map (mob g) (volume.withDensity (fun t => ENNReal.ofReal (jac g t))) = volume := by
  have hm_mob : Measurable (mob g) := by
    unfold mob; fun_prop
  have hm_jac : Measurable (fun t => ENNReal.ofReal (jac g t)) := by
    unfold jac; fun_prop
  ext s hs
  rw [Measure.map_apply hm_mob hs, withDensity_apply _ (hm_mob hs)]
  let U : Set ℝ := {t | g.1 0 0 + g.1 1 0 * t ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (by fun_prop)
  have hU0 : volume Uᶜ = 0 := ae_iff.mp (denom_ae_ne g)
  have hV0 : volume ({u : ℝ | g⁻¹.1 0 0 + g⁻¹.1 1 0 * u ≠ 0}ᶜ) = 0 :=
    ae_iff.mp (denom_ae_ne g⁻¹)
  have himg : mob g '' (U ∩ mob g ⁻¹' s) = {u | g⁻¹.1 0 0 + g⁻¹.1 1 0 * u ≠ 0} ∩ s := by
    ext u; constructor
    · rintro ⟨t, ⟨ht, hts⟩, rfl⟩; exact ⟨(mob_inv_apply g ht).1, hts⟩
    · rintro ⟨hu, hus⟩
      have hinv := mob_inv_apply g⁻¹ hu; rw [inv_inv] at hinv
      exact ⟨mob g⁻¹ u, ⟨hinv.1, by change mob g (mob g⁻¹ u) ∈ s; rwa [hinv.2]⟩, hinv.2⟩
  have hinj : Set.InjOn (mob g) (U ∩ mob g ⁻¹' s) := fun t₁ ht₁ t₂ ht₂ heq => by
    have := congr_arg (mob g⁻¹) heq
    rwa [(mob_inv_apply g ht₁.1).2, (mob_inv_apply g ht₂.1).2] at this
  have hsub : ∀ t ∈ U ∩ mob g ⁻¹' s,
      HasDerivWithinAt (mob g) (g.1.det / (g.1 0 0 + g.1 1 0 * t) ^ 2) (U ∩ mob g ⁻¹' s) t :=
    fun t ht => (hasDerivAt_mob g ht.1).hasDerivWithinAt
  have hlhs : ∫⁻ t in mob g ⁻¹' s, ENNReal.ofReal (jac g t) =
      ∫⁻ t in U ∩ mob g ⁻¹' s, ENNReal.ofReal |g.1.det / (g.1 0 0 + g.1 1 0 * t) ^ 2| := by
    calc ∫⁻ t in mob g ⁻¹' s, ENNReal.ofReal (jac g t)
        = ∫⁻ t in U ∩ mob g ⁻¹' s, ENNReal.ofReal (jac g t) := by
          symm; apply setLIntegral_congr
          rw [ae_eq_set]
          exact ⟨measure_mono_null (fun t (ht : t ∈ U ∩ mob g ⁻¹' s ∧ t ∉ mob g ⁻¹' s) =>
              (ht.2 ht.1.2).elim) measure_empty,
            measure_mono_null (fun t (ht : t ∈ mob g ⁻¹' s ∧ t ∉ U ∩ mob g ⁻¹' s) =>
              show t ∈ Uᶜ from fun h => ht.2 ⟨h, ht.1⟩) hU0⟩
      _ = _ := setLIntegral_congr_fun (hU_open.measurableSet.inter (hm_mob hs))
          fun t _ => by simp [jac, abs_div]
  have hli := lintegral_image_eq_lintegral_abs_deriv_mul
    (hU_open.measurableSet.inter (hm_mob hs)) hsub hinj (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, MeasureTheory.setLIntegral_one, himg] at hli
  rw [hlhs, ← hli]
  refine measure_congr (ae_eq_set.mpr
    ⟨measure_mono_null (fun u hu => (hu.2 hu.1.2).elim) measure_empty,
     measure_mono_null (fun u hu => fun h => hu.2 ⟨h, hu.1⟩) hV0⟩)

private theorem lintegral_mob_jac (g : GLR 2) {F : ℝ → ℝ≥0∞} (hF : AEMeasurable F volume) :
    ∫⁻ t, ENNReal.ofReal (jac g t) * F (mob g t) = ∫⁻ u, F u := by
  have hm_mob : Measurable (mob g) := by unfold mob; fun_prop
  have hm_jac : Measurable (fun t => ENNReal.ofReal (jac g t)) := by unfold jac; fun_prop
  have hF' : AEMeasurable F
      (Measure.map (mob g) (volume.withDensity fun t => ENNReal.ofReal (jac g t))) := by
    rwa [map_mob_jac g]
  calc ∫⁻ t, ENNReal.ofReal (jac g t) * F (mob g t)
      = ∫⁻ t, F (mob g t) ∂(volume.withDensity fun t => ENNReal.ofReal (jac g t)) :=
        (lintegral_withDensity_eq_lintegral_mul₀' hm_jac.aemeasurable (hF'.comp_measurable hm_mob)).symm
    _ = ∫⁻ u, F u ∂(Measure.map (mob g) (volume.withDensity fun t => ENNReal.ofReal (jac g t))) :=
        (lintegral_map' hF' hm_mob.aemeasurable).symm
    _ = ∫⁻ u, F u := by rw [map_mob_jac g]

private theorem quasiMeasurePreserving_mob (g : GLR 2) :
    Measure.QuasiMeasurePreserving (mob g) volume volume := by
  have hm : Measurable (mob g) := by unfold mob; fun_prop
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
  rw [Measure.map_apply hm hs]
  have h0 : ∫⁻ t in mob g ⁻¹' s, ENNReal.ofReal (jac g t) = 0 := by
    have := congr_arg (fun ν : Measure ℝ => ν s) (map_mob_jac g)
    rwa [Measure.map_apply hm hs, withDensity_apply _ (hm hs), hs0] at this
  have hpos : ∀ᵐ t : ℝ, 0 < ENNReal.ofReal (jac g t) :=
    (denom_ae_ne g).mono fun t ht => ENNReal.ofReal_pos.mpr
      (div_pos (abs_pos.mpr (gl2_det_ne g)) (sq_pos_of_ne_zero ht))
  have hae0 : ∀ᵐ t ∂(volume.restrict (mob g ⁻¹' s)), ENNReal.ofReal (jac g t) = 0 :=
    (lintegral_eq_zero_iff (by unfold jac; fun_prop)).mp h0
  rw [ae_restrict_iff' (hm hs)] at hae0
  rw [← compl_compl (mob g ⁻¹' s), ← compl_mem_ae_iff, compl_compl]
  filter_upwards [hpos, hae0] with t hp h0t ht using hp.ne' (h0t ht)

private theorem memLp_rawAct (g : GLR 2) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (rawAct g f) 2 volume ∧ eLpNorm (rawAct g f) 2 volume = eLpNorm f 2 volume := by
  have hasm : AEStronglyMeasurable (rawAct g f) volume := by
    refine AEStronglyMeasurable.mul ?_ (hf.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_mob g))
    exact (Complex.continuous_ofReal.measurable.comp (by fun_prop)).aestronglyMeasurable
  have hsn : eLpNorm (rawAct g f) 2 volume = eLpNorm f 2 volume := by
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, one_div]
    congr 1
    have hcongr : (fun t => ‖rawAct g f t‖ₑ ^ (2 : ℝ)) =ᵐ[volume]
        fun t => ENNReal.ofReal (jac g t) * ‖f (mob g t)‖ₑ ^ (2 : ℝ) := by
      filter_upwards [denom_ae_ne g] with t ht
      rw [rawAct, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      congr 1
      have hnn : 0 ≤ Real.sqrt |g.1.det| / |g.1 0 0 + g.1 1 0 * t| := by positivity
      have hen : ‖((Real.sqrt |g.1.det| / |g.1 0 0 + g.1 1 0 * t| : ℝ) : ℂ)‖ₑ =
          ENNReal.ofReal (Real.sqrt |g.1.det| / |g.1 0 0 + g.1 1 0 * t|) := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [hen, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow hnn 2, div_pow, Real.sq_sqrt (abs_nonneg _), sq_abs, jac]
    rw [lintegral_congr_ae hcongr]
    exact lintegral_mob_jac g (hf.1.enorm.pow_const (2 : ℝ))
  exact ⟨⟨hasm, hsn.symm ▸ hf.2⟩, hsn⟩

private theorem rawAct_ae_congr (g : GLR 2) {f₁ f₂ : ℝ → ℂ} (h : f₁ =ᵐ[volume] f₂) :
    rawAct g f₁ =ᵐ[volume] rawAct g f₂ :=
  ((quasiMeasurePreserving_mob g).ae_eq_comp h).mono fun t ht => by
    have ht' : f₁ (mob g t) = f₂ (mob g t) := ht
    simp only [rawAct, ht']

private theorem integral_rawAct_mul (g : GLR 2) (v₁ v₂ : H2) :
    ∫ t : ℝ, rawAct g v₁ t * rawAct g v₂ t = ∫ u : ℝ, (v₁ : ℝ → ℂ) u * (v₂ : ℝ → ℂ) u := by
  have hm_mob : Measurable (mob g) := by unfold mob; fun_prop
  have hm_jac : Measurable (fun t => ENNReal.ofReal (jac g t)) := by unfold jac; fun_prop
  have hF : AEStronglyMeasurable (fun u => (v₁ : ℝ → ℂ) u * (v₂ : ℝ → ℂ) u)
      (Measure.map (mob g) (volume.withDensity fun t => ENNReal.ofReal (jac g t))) := by
    rw [map_mob_jac g]; exact (Lp.aestronglyMeasurable v₁).mul (Lp.aestronglyMeasurable v₂)
  calc ∫ t : ℝ, rawAct g v₁ t * rawAct g v₂ t
      = ∫ t : ℝ, jac g t • ((v₁ : ℝ → ℂ) (mob g t) * (v₂ : ℝ → ℂ) (mob g t)) := by
        refine integral_congr_ae ((denom_ae_ne g).mono fun t _ => ?_)
        simp only [rawAct, jac, Complex.real_smul]
        push_cast
        have h1 : ((Real.sqrt |g.1.det| : ℝ) : ℂ) * ((Real.sqrt |g.1.det| : ℝ) : ℂ) =
            ((|g.1.det| : ℝ) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (abs_nonneg g.1.det)
        have h2 : ((|g.1 0 0 + g.1 1 0 * t| : ℝ) : ℂ) ^ 2 =
            (((g.1 0 0 + g.1 1 0 * t) ^ 2 : ℝ) : ℂ) := by
          exact_mod_cast sq_abs (g.1 0 0 + g.1 1 0 * t)
        calc ((((Real.sqrt |g.1.det| : ℝ) : ℂ) / ((|g.1 0 0 + g.1 1 0 * t| : ℝ) : ℂ)) * v₁ (mob g t)) *
              ((((Real.sqrt |g.1.det| : ℝ) : ℂ) / ((|g.1 0 0 + g.1 1 0 * t| : ℝ) : ℂ)) * v₂ (mob g t))
            = ((((Real.sqrt |g.1.det| : ℝ) : ℂ) * ((Real.sqrt |g.1.det| : ℝ) : ℂ)) /
                (((|g.1 0 0 + g.1 1 0 * t| : ℝ) : ℂ) ^ 2)) * (v₁ (mob g t) * v₂ (mob g t)) := by ring
          _ = _ := by rw [h1, h2]; push_cast; ring
    _ = ∫ t : ℝ, (v₁ : ℝ → ℂ) (mob g t) * (v₂ : ℝ → ℂ) (mob g t)
          ∂(volume.withDensity fun t => ENNReal.ofReal (jac g t)) := by
        symm
        refine (integral_withDensity_eq_integral_toReal_smul₀ hm_jac.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
          (fun t => (v₁ : ℝ → ℂ) (mob g t) * (v₂ : ℝ → ℂ) (mob g t))).trans
          (integral_congr_ae (Eventually.of_forall fun t => ?_))
        dsimp only; rw [ENNReal.toReal_ofReal (by unfold jac; positivity)]
    _ = ∫ u : ℝ, (v₁ : ℝ → ℂ) u * (v₂ : ℝ → ℂ) u := by
        rw [← integral_map hm_mob.aemeasurable hF, map_mob_jac g]

private noncomputable def actGL (g : GLR 2) : H2 →ₗᵢ[ℂ] H2 where
  toFun v := (memLp_rawAct g (Lp.memLp v)).1.toLp (rawAct g v)
  map_add' u v := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_rawAct g (Lp.memLp (u + v))).1.coeFn_toLp,
      Lp.coeFn_add ((memLp_rawAct g (Lp.memLp u)).1.toLp _) ((memLp_rawAct g (Lp.memLp v)).1.toLp _),
      (memLp_rawAct g (Lp.memLp u)).1.coeFn_toLp,
      (memLp_rawAct g (Lp.memLp v)).1.coeFn_toLp,
      rawAct_ae_congr g (Lp.coeFn_add u v)] with t h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5]; simp only [rawAct, Pi.add_apply, mul_add]
  map_smul' c v := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_rawAct g (Lp.memLp (c • v))).1.coeFn_toLp,
      Lp.coeFn_smul c ((memLp_rawAct g (Lp.memLp v)).1.toLp _),
      (memLp_rawAct g (Lp.memLp v)).1.coeFn_toLp,
      rawAct_ae_congr g (Lp.coeFn_smul c v)] with t h1 h2 h3 h4
    simp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, h3, h4]
    simp only [rawAct, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' v := by
    change ‖(memLp_rawAct g (Lp.memLp v)).1.toLp (rawAct g v)‖ = ‖v‖
    rw [Lp.norm_toLp, (memLp_rawAct g (Lp.memLp v)).2, ← Lp.norm_def]

private theorem actGL_coeFn (g : GLR 2) (v : H2) :
    (actGL g v : ℝ → ℂ) =ᵐ[volume] rawAct g v :=
  (memLp_rawAct g (Lp.memLp v)).1.coeFn_toLp

private theorem actGL_one : actGL 1 = LinearIsometry.id := by
  ext v : 1; rw [Lp.ext_iff]
  filter_upwards [actGL_coeFn 1 v] with t ht
  simp [ht, rawAct, mob]

private theorem actGL_mul (g₁ g₂ : GLR 2) : actGL (g₁ * g₂) = (actGL g₁).comp (actGL g₂) := by
  ext v : 1; rw [Lp.ext_iff]
  filter_upwards [actGL_coeFn (g₁ * g₂) v, actGL_coeFn g₁ (actGL g₂ v),
    rawAct_ae_congr g₁ (actGL_coeFn g₂ v), denom_ae_ne g₁, denom_ae_ne (g₁ * g₂)] with
    t h12 h1 h2 hd1 hd12
  change actGL (g₁ * g₂) v t = actGL g₁ (actGL g₂ v) t
  rw [h12, h1, h2]
  simp only [rawAct, mob, Units.val_mul, Matrix.det_mul, abs_mul,
    Real.sqrt_mul (abs_nonneg _)]
  have hm00 : (g₁.1 * g₂.1) 0 0 + (g₁.1 * g₂.1) 1 0 * t =
      (g₁.1 0 0 + g₁.1 1 0 * t) * (g₂.1 0 0 + g₂.1 1 0 * mob g₁ t) := by
    simp only [mob, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hd1]; ring
  have hm01 : (g₁.1 * g₂.1) 0 1 + (g₁.1 * g₂.1) 1 1 * t =
      (g₁.1 0 0 + g₁.1 1 0 * t) * (g₂.1 0 1 + g₂.1 1 1 * mob g₁ t) := by
    simp only [mob, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hd1]; ring
  have hd2 : g₂.1 0 0 + g₂.1 1 0 * mob g₁ t ≠ 0 :=
    fun e => hd12 (by rw [Units.val_mul, hm00, e, mul_zero])
  have hmob : ((g₁.1 * g₂.1) 0 1 + (g₁.1 * g₂.1) 1 1 * t) /
      ((g₁.1 * g₂.1) 0 0 + (g₁.1 * g₂.1) 1 0 * t) =
      (g₂.1 0 1 + g₂.1 1 1 * mob g₁ t) / (g₂.1 0 0 + g₂.1 1 0 * mob g₁ t) := by
    rw [hm00, hm01, mul_div_mul_left _ _ hd1]
  change (((Real.sqrt |g₁.1.det| * Real.sqrt |g₂.1.det|) /
      |(g₁.1 * g₂.1) 0 0 + (g₁.1 * g₂.1) 1 0 * t| : ℝ) : ℂ) * v _ = _
  rw [hmob, hm00, abs_mul]
  have e1 : mob g₁ t = (g₁.1 0 1 + g₁.1 1 1 * t) / (g₁.1 0 0 + g₁.1 1 0 * t) := rfl
  rw [← e1]; push_cast; ring

private theorem h2_norm_sq (v : H2) : ‖v‖ ^ 2 = ∫ t : ℝ, ‖(v : ℝ → ℂ) t‖ ^ 2 := by
  have h := congr_arg Complex.re (L2.inner_def (𝕜 := ℂ) v v)
  have hre : (inner ℂ v v).re = ‖v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hcomm : (∫ a : ℝ, inner ℂ (v a) (v a)).re = ∫ a : ℝ, (inner ℂ (v a) (v a)).re :=
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) v v)).symm
  rw [← hre, h, hcomm]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only; rw [inner_self_eq_norm_sq_to_K]; norm_cast

private theorem h2_norm_eq_sqrt (v : H2) :
    ‖v‖ = Real.sqrt (∫ t : ℝ, ‖(v : ℝ → ℂ) t‖ ^ 2) := by
  rw [← h2_norm_sq, Real.sqrt_sq (norm_nonneg v)]

private theorem actGL_continuous_orbit (v : H2) : Continuous (fun g : GLR 2 => actGL g v) := by
  -- Suffices to check ContinuousAt at 1, then translate by g₀
  suffices h1 : ∀ w : H2, ContinuousAt (fun g : GLR 2 => actGL g w) 1 by
    rw [continuous_iff_continuousAt]; intro g₀
    have heq : (fun g : GLR 2 => actGL g v) =
        (fun g : GLR 2 => actGL g₀ (actGL (g₀⁻¹ * g) v)) := by
      ext1 g; have := congr_arg (fun T : H2 →ₗᵢ[ℂ] H2 => T v) (actGL_mul g₀ (g₀⁻¹ * g))
      simpa [mul_inv_cancel_left] using this
    rw [heq]
    have hc : ContinuousAt (fun g : GLR 2 => g₀⁻¹ * g) g₀ :=
      (continuous_const.mul continuous_id).continuousAt
    have h1v : ContinuousAt (fun h : GLR 2 => actGL h v) (g₀⁻¹ * g₀) := by
      rw [inv_mul_cancel]; exact h1 v
    exact (actGL g₀).continuous.continuousAt.comp (h1v.comp hc)
  -- The set of w continuous at 1 is closed and contains all compactly supported continuous functions
  have hcc : ∀ (f : ℝ → ℂ) (R : ℝ), 0 ≤ R → Continuous f →
      (∀ t, R < |t| → f t = 0) → (hf : MemLp f 2 volume) →
      ContinuousAt (fun g : GLR 2 => actGL g (hf.toLp f)) 1 := by
    intro f R hR hfc hsupp hf
    obtain ⟨M, hM0, hMf⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖f t‖ ≤ M := by
      rcases isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R) R) hfc.continuousOn with ⟨M, hM⟩
      refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
      by_cases ht : |t| ≤ R
      · exact (hM t (abs_le.mp ht)).trans (le_max_left _ _)
      · rw [hsupp t (lt_of_not_ge ht), norm_zero]; exact le_max_right _ _
    let B : ℝ := 4 * (R + 1)
    have hnear : ∀ᶠ g : GLR 2 in 𝓝 (1 : GLR 2),
        |g.1 0 0 - 1| < 1 / 4 ∧ |g.1 0 1| < 1 / 4 ∧ |g.1 1 0| < 1 / (4 * (B + 1)) ∧
        |g.1 1 1 - 1| < 1 / 4 ∧ Real.sqrt |g.1.det| < 2 := by
      have hcval : Continuous (fun g : GLR 2 => (g.1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
        Units.continuous_val
      have hce : ∀ i j : Fin 2, Continuous (fun g : GLR 2 => g.1 i j) := fun i j =>
        (continuous_apply j).comp ((continuous_apply i).comp hcval)
      have hcd : Continuous (fun g : GLR 2 => Real.sqrt |g.1.det|) :=
        Real.continuous_sqrt.comp (continuous_abs.comp hcval.matrix_det)
      have e00 : |(1 : GLR 2).1 0 0 - 1| < 1 / 4 := by simp
      have e01 : |(1 : GLR 2).1 0 1| < 1 / 4 := by simp
      have e10 : |(1 : GLR 2).1 1 0| < 1 / (4 * (B + 1)) := by
        have : (1 : GLR 2).1 1 0 = 0 := rfl; rw [this, abs_zero]; positivity
      have e11 : |(1 : GLR 2).1 1 1 - 1| < 1 / 4 := by simp
      have ed : Real.sqrt |(1 : GLR 2).1.det| < 2 := by norm_num
      filter_upwards [((hce 0 0).sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds e00),
        (hce 0 1).abs.continuousAt.eventually (gt_mem_nhds e01),
        (hce 1 0).abs.continuousAt.eventually (gt_mem_nhds e10),
        ((hce 1 1).sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds e11),
        hcd.continuousAt.eventually (gt_mem_nhds ed)] with g h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    have : FirstCountableTopology (GLR 2) := by
      have hi1 := (Units.isEmbedding_embedProduct (M := Matrix (Fin 2) (Fin 2) ℝ)).isInducing
      let eM : Matrix (Fin 2) (Fin 2) ℝ ≃ₜ (Fin 2 → Fin 2 → ℝ) := Homeomorph.refl _
      have hi2 : Topology.IsInducing
          (fun p : Matrix (Fin 2) (Fin 2) ℝ × (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ =>
            (eM p.1, eM (MulOpposite.unop p.2))) :=
        eM.isInducing.prodMap (eM.isInducing.comp MulOpposite.opHomeomorph.symm.isInducing)
      exact (hi2.comp hi1).firstCountableTopology
    change Tendsto (fun g : GLR 2 => actGL g (hf.toLp f)) (𝓝 1) (𝓝 (actGL 1 (hf.toLp f)))
    rw [actGL_one, LinearIsometry.id_apply, tendsto_iff_seq_tendsto]
    intro gs hgs
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k => ∫ t : ℝ, ‖rawAct (gs k) f t - f t‖ ^ 2) atTop (𝓝 0) := by
      let bound : ℝ → ℝ := Set.indicator (Set.Icc (-B) B) (fun _ => (5 * M) ^ 2)
      have hbi : Integrable bound volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      have hdom : ∀ᶠ k in atTop, ∀ᵐ t : ℝ, ‖‖rawAct (gs k) f t - f t‖ ^ 2‖ ≤ bound t := by
        filter_upwards [hgs.eventually hnear] with k ⟨ha, hb, hc, hd, hdet⟩
        refine Eventually.of_forall fun t => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases htB : |t| ≤ B
        · have htI : t ∈ Set.Icc (-B) B := abs_le.mp htB
          simp only [bound, Set.indicator_of_mem htI]
          have hBp : 0 < B + 1 := by dsimp [B]; linarith
          have hct : |(gs k).1 1 0 * t| < 1 / 4 := by
            rw [abs_mul]
            calc |(gs k).1 1 0| * |t| ≤ |(gs k).1 1 0| * B :=
                  mul_le_mul_of_nonneg_left htB (abs_nonneg _)
              _ < (1 / (4 * (B + 1))) * (B + 1) :=
                  mul_lt_mul'' hc (by linarith) (abs_nonneg _) (by dsimp [B]; linarith)
              _ = 1 / 4 := by field_simp [hBp.ne']
          have hden : 1 / 2 < |(gs k).1 0 0 + (gs k).1 1 0 * t| := by
            have h1 := (abs_lt.mp ha).1; have h2 := (abs_lt.mp hct).1
            exact lt_of_lt_of_le (by linarith) (le_abs_self _)
          have hr : ‖rawAct (gs k) f t - f t‖ ≤ 5 * M := by
            have hq : Real.sqrt |(gs k).1.det| / |(gs k).1 0 0 + (gs k).1 1 0 * t| ≤ 4 := by
              rw [div_le_iff₀ (by linarith)]; linarith [hdet.le]
            have hra : ‖rawAct (gs k) f t‖ ≤ 4 * M := by
              rw [rawAct, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul hq (hMf _) (norm_nonneg _) (by norm_num)
            linarith [norm_sub_le (rawAct (gs k) f t) (f t), hMf t]
          exact pow_le_pow_left₀ (norm_nonneg _) hr 2
        · push Not at htB
          have htR : R < |t| := lt_of_le_of_lt (by dsimp [B]; linarith) htB
          have hft : f t = 0 := hsupp t htR
          have hrf : rawAct (gs k) f t = 0 := by
            by_cases hdz : (gs k).1 0 0 + (gs k).1 1 0 * t = 0
            · simp [rawAct, hdz]
            · suffices R < |mob (gs k) t| by simp [rawAct, hsupp _ this]
              have hnum : (3 / 4) * |t| - 1 / 4 ≤ |(gs k).1 0 1 + (gs k).1 1 1 * t| := by
                have hd1 : 3 / 4 < |(gs k).1 1 1| := by
                  have := (abs_lt.mp hd).1; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
                have h1 : |(gs k).1 1 1 * t| - |(gs k).1 0 1| ≤ |(gs k).1 0 1 + (gs k).1 1 1 * t| := by
                  have h0 := abs_sub_abs_le_abs_sub ((gs k).1 1 1 * t) (-(gs k).1 0 1)
                  rw [abs_neg, show (gs k).1 1 1 * t - -(gs k).1 0 1 =
                    (gs k).1 0 1 + (gs k).1 1 1 * t by ring] at h0
                  exact h0
                rw [abs_mul] at h1
                have h3 : (3 / 4) * |t| ≤ |(gs k).1 1 1| * |t| :=
                  mul_le_mul_of_nonneg_right hd1.le (abs_nonneg t)
                linarith [hb.le]
              have hden : |(gs k).1 0 0 + (gs k).1 1 0 * t| ≤ 5 / 4 + |t| / (4 * (B + 1)) := by
                calc |(gs k).1 0 0 + (gs k).1 1 0 * t|
                    ≤ |(gs k).1 0 0| + |(gs k).1 1 0| * |t| := by
                      simpa [abs_mul] using abs_add_le ((gs k).1 0 0) ((gs k).1 1 0 * t)
                  _ ≤ 5 / 4 + (1 / (4 * (B + 1))) * |t| := by
                      have : |(gs k).1 0 0| ≤ 5 / 4 := by
                        rw [abs_le]; have := abs_lt.mp ha; constructor <;> linarith
                      gcongr
                  _ = _ := by ring
              rw [mob, abs_div, lt_div_iff₀ (abs_pos.mpr hdz)]
              have hRB : R / (4 * (B + 1)) ≤ 1 / 16 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; dsimp [B]; linarith
              have : R * (|t| / (4 * (B + 1))) ≤ (1 / 16) * |t| := by
                calc R * (|t| / (4 * (B + 1))) = (R / (4 * (B + 1))) * |t| := by ring
                  _ ≤ (1 / 16) * |t| := by gcongr
              have hBt : 4 * R + 4 < |t| := by dsimp [B] at htB; linarith
              nlinarith
          have hntI : t ∉ Set.Icc (-B) B := fun h => htB.not_ge (abs_le.mpr h)
          simp only [bound, Set.indicator_of_notMem hntI, hft, hrf, sub_zero, norm_zero]; norm_num
      have hpt : ∀ᵐ t : ℝ, Tendsto (fun k => ‖rawAct (gs k) f t - f t‖ ^ 2) atTop (𝓝 0) := by
        refine Eventually.of_forall fun t => ?_
        have hcval : Continuous (fun g : GLR 2 => (g.1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
          Units.continuous_val
        have hce : ∀ i j : Fin 2, Tendsto (fun k => (gs k).1 i j) atTop (𝓝 ((1 : GLR 2).1 i j)) :=
          fun i j => ((continuous_apply j).comp ((continuous_apply i).comp hcval)).continuousAt.tendsto.comp hgs
        have o00 : (1 : GLR 2).1 0 0 = 1 := rfl
        have o01 : (1 : GLR 2).1 0 1 = 0 := rfl
        have o10 : (1 : GLR 2).1 1 0 = 0 := rfl
        have o11 : (1 : GLR 2).1 1 1 = 1 := rfl
        have hden : Tendsto (fun k => (gs k).1 0 0 + (gs k).1 1 0 * t) atTop (𝓝 1) := by
          have := (hce 0 0).add ((hce 1 0).mul_const t); rwa [o00, o10, zero_mul, add_zero] at this
        have hnum : Tendsto (fun k => (gs k).1 0 1 + (gs k).1 1 1 * t) atTop (𝓝 t) := by
          have := (hce 0 1).add ((hce 1 1).mul_const t); rwa [o01, o11, one_mul, zero_add] at this
        have hdet : Tendsto (fun k => Real.sqrt |(gs k).1.det|) atTop (𝓝 1) := by
          have := (Real.continuous_sqrt.comp
            (continuous_abs.comp hcval.matrix_det)).continuousAt.tendsto.comp hgs
          simpa [Function.comp_def] using this
        have hraw : Tendsto (fun k => rawAct (gs k) f t) atTop (𝓝 (f t)) := by
          have h1 : Tendsto (fun k => ((Real.sqrt |(gs k).1.det| /
              |(gs k).1 0 0 + (gs k).1 1 0 * t| : ℝ) : ℂ)) atTop (𝓝 1) := by
            have := Complex.continuous_ofReal.continuousAt.tendsto.comp
              (hdet.div hden.abs (by norm_num))
            simpa [Function.comp_def] using this
          have h2 : Tendsto (fun k => f (mob (gs k) t)) atTop (𝓝 (f t)) := by
            have hm : Tendsto (fun k => mob (gs k) t) atTop (𝓝 (t / 1)) :=
              hnum.div hden one_ne_zero
            rw [div_one] at hm; exact (hfc.tendsto t).comp hm
          simpa [rawAct] using h1.mul h2
        simpa using ((hraw.sub_const (f t)).norm.pow 2)
      simpa using tendsto_integral_filter_of_dominated_convergence bound
        (Eventually.of_forall fun k =>
          (((memLp_rawAct (gs k) hf).1.sub hf).1.norm.pow 2)) hdom hbi hpt
    have hnorm_eq : ∀ k, ‖actGL (gs k) (hf.toLp f) - hf.toLp f‖ =
        Real.sqrt (∫ t : ℝ, ‖rawAct (gs k) f t - f t‖ ^ 2) := fun k => by
      rw [h2_norm_eq_sqrt]; congr 1
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (actGL (gs k) (hf.toLp f)) (hf.toLp f),
        actGL_coeFn (gs k) (hf.toLp f), rawAct_ae_congr (gs k) hf.coeFn_toLp,
        hf.coeFn_toLp] with t h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
    have hfeq : (fun k => ‖((fun g => actGL g (hf.toLp f)) ∘ gs) k - hf.toLp f‖) =
        fun k => Real.sqrt (∫ t : ℝ, ‖rawAct (gs k) f t - f t‖ ^ 2) := funext hnorm_eq
    rw [hfeq]
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def] using this
  -- Approximate arbitrary w ∈ H2 by compactly supported continuous function
  intro w; rw [Metric.continuousAt_iff']; intro ε hε
  rcases (Lp.memLp w).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
    (ε := ENNReal.ofReal (ε / 4)) (ENNReal.ofReal_pos.mpr (by positivity)).ne' with
    ⟨f, hcs, hdist, hfc, hmf⟩
  rcases Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hcs.isCompact.isBounded with ⟨R, hR⟩
  have hR' : ∀ t, max R 0 < |t| → f t = 0 := fun t ht =>
    by_contra fun hne => (lt_of_le_of_lt (le_max_left R 0) ht).not_ge (by
      simpa [Real.dist_eq] using hR (subset_tsupport f hne))
  have hwu : dist w (hmf.toLp f) < ε / 3 := by
    rw [dist_eq_norm, Lp.norm_def]
    have hsub : eLpNorm ((w - hmf.toLp f : H2) : ℝ → ℂ) 2 volume ≤ ENNReal.ofReal (ε / 4) := by
      refine (eLpNorm_congr_ae ?_).trans_le hdist
      filter_upwards [Lp.coeFn_sub w (hmf.toLp f), hmf.coeFn_toLp] with t h1 h2
      rw [h1, Pi.sub_apply, h2]; rfl
    calc (eLpNorm ((w - hmf.toLp f : H2) : ℝ → ℂ) 2 volume).toReal
        ≤ (ENNReal.ofReal (ε / 4)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub
      _ = ε / 4 := ENNReal.toReal_ofReal (by positivity)
      _ < ε / 3 := by linarith
  have hc1 : ∀ᶠ g : GLR 2 in 𝓝 1, dist (actGL g (hmf.toLp f)) (hmf.toLp f) < ε / 3 := by
    have := (hcc f (max R 0) (le_max_right _ _) hfc hR' hmf).eventually
      (Metric.ball_mem_nhds (actGL 1 (hmf.toLp f)) (by positivity : 0 < ε / 3))
    simpa [actGL_one] using this
  filter_upwards [hc1] with g hg
  simp only [actGL_one, LinearIsometry.id_apply]
  calc dist (actGL g w) w
      ≤ dist (actGL g w) (actGL g (hmf.toLp f)) + dist (actGL g (hmf.toLp f)) (hmf.toLp f) +
          dist (hmf.toLp f) w := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [show dist (actGL g w) (actGL g (hmf.toLp f)) = dist w (hmf.toLp f) by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub, (actGL g).norm_map],
          dist_comm (hmf.toLp f) w]
        exact add_lt_add (add_lt_add hwu hg) hwu
    _ = ε := by ring

/-! ### Section 2: Topological irreducibility of `(actGL, L²(ℝ))` -/

private noncomputable def unipGL (x : ℝ) : GLR 2 :=
  Matrix.GeneralLinearGroup.mk'' !![1, x; 0, 1] (by simp [Matrix.det_fin_two])

private noncomputable def diagGL (a : ℝ) (ha : a ≠ 0) : GLR 2 :=
  Matrix.GeneralLinearGroup.mk'' !![a, 0; 0, 1] (by simp [Matrix.det_fin_two, ha])

private theorem unipGL_isUpper (x : ℝ) : IsUpperUnipotent (unipGL x) :=
  ⟨fun i => by fin_cases i <;> rfl, fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [unipGL]⟩

private theorem rawAct_unip (x : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    rawAct (unipGL x) f t = f (t + x) := by
  simp [rawAct, mob, unipGL, Matrix.det_fin_two, add_comm x t]

private theorem rawAct_diag {a : ℝ} (ha : a ≠ 0) (f : ℝ → ℂ) (t : ℝ) :
    rawAct (diagGL a ha) f t = ((Real.sqrt |a| / |a| : ℝ) : ℂ) * f (t / a) := by
  simp [rawAct, mob, diagGL, Matrix.det_fin_two]

private theorem exists_FT2 : ∃ T : H2 ≃ₗᵢ[ℂ] H2,
    (∀ φ : SchwartzMap ℝ ℂ, T (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume) ∧
    (∀ ψ : SchwartzMap ℝ ℂ, T.symm (ψ.toLp 2 volume) = (𝓕⁻ ψ).toLp 2 volume) :=
  ⟨Lp.fourierTransformₗᵢ ℝ ℂ, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourierInv_eq⟩

private noncomputable def FT2 : H2 ≃ₗᵢ[ℂ] H2 := exists_FT2.choose

private theorem FT2_schwartz (φ : SchwartzMap ℝ ℂ) : FT2 (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume :=
  exists_FT2.choose_spec.1 φ

private theorem FT2_symm_schwartz (ψ : SchwartzMap ℝ ℂ) :
    FT2.symm (ψ.toLp 2 volume) = (𝓕⁻ ψ).toLp 2 volume :=
  exists_FT2.choose_spec.2 ψ

private theorem qmp_mul_left {a : ℝ} (ha : a ≠ 0) :
    Measure.QuasiMeasurePreserving (fun ξ : ℝ => a * ξ) volume volume := by
  refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
  rw [Measure.map_apply (by fun_prop) hs, Real.volume_preimage_mul_left ha, hs0, mul_zero]

private theorem eq_on_H2_of_schwartz {f g : H2 → H2} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ φ : SchwartzMap ℝ ℂ, f (φ.toLp 2) = g (φ.toLp 2)) (w : H2) : f w = g w :=
  (isClosed_eq hf hg).closure_subset_iff.mpr (by rintro _ ⟨φ, rfl⟩; exact h φ)
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top w)

private theorem eq_H2_of_inner_schwartz {u v : H2}
    (h : ∀ ψ : SchwartzMap ℝ ℂ, inner ℂ u (ψ.toLp 2) = inner ℂ v (ψ.toLp 2)) : u = v :=
  ext_inner_right ℂ fun z =>
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)).closure_subset_iff.mpr
      (by rintro _ ⟨ψ, rfl⟩; exact h ψ)
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
        ENNReal.ofNat_ne_top z)

private theorem schwartz_fubini_unip (x : ℝ) (φ ψ : SchwartzMap ℝ ℂ) :
    ∫ u : ℝ, inner ℂ (φ u) ((𝓕⁻ ψ) (u - x)) =
      ∫ ξ : ℝ, (starRingEnd ℂ) (𝓕 (φ : ℝ → ℂ) ξ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * ψ ξ) := by
  have hstep0 : (∫ u : ℝ, inner ℂ (φ u) ((𝓕⁻ ψ) (u - x))) =
      ∫ u : ℝ, (starRingEnd ℂ) (φ u) *
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((u - x : ℝ) : ℂ))) * ψ ξ := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only; rw [RCLike.inner_apply, mul_comm, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul]; congr 1
    simp only [RCLike.inner_apply, conj_trivial, Real.fourierChar_apply]; congr 1; push_cast; ring
  have hstep1 : (∫ ξ : ℝ, (starRingEnd ℂ) (𝓕 (φ : ℝ → ℂ) ξ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * ψ ξ)) =
      ∫ ξ : ℝ, (starRingEnd ℂ) (∫ u : ℝ,
        Complex.exp (-2 * Real.pi * Complex.I * ((u : ℂ) * (ξ : ℂ))) * φ u) *
        (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * ψ ξ) := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Real.fourier_eq]; congr 2
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul]; congr 1
    simp only [RCLike.inner_apply, conj_trivial, Real.fourierChar_apply]
    congr 1; push_cast; ring
  rw [hstep0, hstep1]
  calc ∫ u : ℝ, (starRingEnd ℂ) (φ u) *
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((u - x : ℝ) : ℂ))) * ψ ξ
      = ∫ u : ℝ, ∫ ξ : ℝ, (starRingEnd ℂ) (φ u) *
          (Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((u - x : ℝ) : ℂ))) * ψ ξ) := by
        congr 1; ext u; rw [← integral_const_mul]
    _ = ∫ ξ : ℝ, ∫ u : ℝ, (starRingEnd ℂ) (φ u) *
          (Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((u - x : ℝ) : ℂ))) * ψ ξ) := by
        refine integral_integral_swap ?_
        have hdom : Integrable (fun p : ℝ × ℝ => ‖φ p.1‖ * ‖ψ p.2‖) (volume.prod volume) :=
          φ.integrable.norm.mul_prod ψ.integrable.norm
        refine ⟨(Complex.continuous_conj.comp (φ.continuous.comp continuous_fst)).aestronglyMeasurable.mul
          ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
            (ψ.continuous.comp continuous_snd).aestronglyMeasurable),
          hdom.hasFiniteIntegral.mono (Eventually.of_forall fun ⟨u, ξ⟩ => ?_)⟩
        have hn : ‖Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((u - x : ℝ) : ℂ)))‖ = 1 := by
          have : 2 * Real.pi * Complex.I * ((ξ : ℂ) * ((u - x : ℝ) : ℂ)) =
              ((2 * Real.pi * (ξ * (u - x)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        dsimp only [Function.uncurry]
        rw [norm_mul, RCLike.norm_conj, norm_mul, hn, one_mul,
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ = _ := by
        congr 1; ext ξ
        have hcj : (starRingEnd ℂ) (∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((u : ℂ) * (ξ : ℂ))) * φ u) = ∫ u : ℝ, (starRingEnd ℂ) (Complex.exp (-2 * Real.pi * Complex.I * ((u : ℂ) * (ξ : ℂ))) * φ u) := integral_conj.symm
        rw [hcj, ← integral_mul_const]; congr 1; ext u
        rw [map_mul, ← Complex.exp_conj]
        have he : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * ((u : ℂ) * (ξ : ℂ))) +
            (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
            2 * Real.pi * Complex.I * ((ξ : ℂ) * ((u - x : ℝ) : ℂ)) := by
          simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        rw [show Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((u - x : ℝ) : ℂ))) =
          Complex.exp ((starRingEnd ℂ) (-2 * Real.pi * Complex.I * ((u : ℂ) * (ξ : ℂ)))) *
            Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) by
          rw [← Complex.exp_add, he]]; ring

private theorem schwartz_fubini_diag (a : ℝ) (φ ψ : SchwartzMap ℝ ℂ) :
    ∫ u : ℝ, ((Real.sqrt |a| : ℝ) : ℂ) * (starRingEnd ℂ) (φ u) * (𝓕⁻ ψ) (a * u) =
      ∫ ξ : ℝ, ((Real.sqrt |a| : ℝ) : ℂ) * (starRingEnd ℂ) (𝓕 (φ : ℝ → ℂ) (a * ξ)) * ψ ξ := by
  have hstep0 : (∫ u : ℝ, ((Real.sqrt |a| : ℝ) : ℂ) * (starRingEnd ℂ) (φ u) * (𝓕⁻ ψ) (a * u)) =
      ∫ u : ℝ, ((Real.sqrt |a| : ℝ) : ℂ) * (starRingEnd ℂ) (φ u) *
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((a * u : ℝ) : ℂ))) * ψ ξ := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only; rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul]; congr 1
    simp only [RCLike.inner_apply, conj_trivial, Real.fourierChar_apply]; congr 1; push_cast; ring
  have hstep1 : (∫ ξ : ℝ, ((Real.sqrt |a| : ℝ) : ℂ) * (starRingEnd ℂ) (𝓕 (φ : ℝ → ℂ) (a * ξ)) * ψ ξ) =
      ∫ ξ : ℝ, ((Real.sqrt |a| : ℝ) : ℂ) * (starRingEnd ℂ) (∫ u : ℝ,
        Complex.exp (-2 * Real.pi * Complex.I * ((u : ℂ) * ((a * ξ : ℝ) : ℂ))) * φ u) * ψ ξ := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Real.fourier_eq]; congr 3
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul]; congr 1
    simp only [RCLike.inner_apply, conj_trivial, Real.fourierChar_apply]
    congr 1; push_cast; ring
  rw [hstep0, hstep1]
  calc ∫ u : ℝ, ((Real.sqrt |a| : ℝ) : ℂ) * (starRingEnd ℂ) (φ u) *
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((a * u : ℝ) : ℂ))) * ψ ξ
      = ∫ u : ℝ, ∫ ξ : ℝ, ((Real.sqrt |a| : ℝ) : ℂ) * (starRingEnd ℂ) (φ u) *
          (Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((a * u : ℝ) : ℂ))) * ψ ξ) := by
        congr 1; ext u; rw [← integral_const_mul]
    _ = ∫ ξ : ℝ, ∫ u : ℝ, ((Real.sqrt |a| : ℝ) : ℂ) * (starRingEnd ℂ) (φ u) *
          (Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((a * u : ℝ) : ℂ))) * ψ ξ) := by
        refine integral_integral_swap ?_
        have hdom : Integrable (fun p : ℝ × ℝ => (Real.sqrt |a| * ‖φ p.1‖) * ‖ψ p.2‖)
            (volume.prod volume) := (φ.integrable.norm.const_mul _).mul_prod ψ.integrable.norm
        refine ⟨(continuous_const.mul (Complex.continuous_conj.comp
          (φ.continuous.comp continuous_fst))).aestronglyMeasurable.mul
            ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
              (ψ.continuous.comp continuous_snd).aestronglyMeasurable),
          hdom.hasFiniteIntegral.mono (Eventually.of_forall fun ⟨u, ξ⟩ => ?_)⟩
        have hn : ‖Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((a * u : ℝ) : ℂ)))‖ = 1 := by
          have : 2 * Real.pi * Complex.I * ((ξ : ℂ) * ((a * u : ℝ) : ℂ)) =
              ((2 * Real.pi * (ξ * (a * u)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          RCLike.norm_conj, norm_mul, hn, one_mul,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
    _ = _ := by
        congr 1; ext ξ
        have hcj : (starRingEnd ℂ) (∫ u : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((u : ℂ) * ((a * ξ : ℝ) : ℂ))) * φ u) = ∫ u : ℝ, (starRingEnd ℂ) (Complex.exp (-2 * Real.pi * Complex.I * ((u : ℂ) * ((a * ξ : ℝ) : ℂ))) * φ u) := integral_conj.symm
        rw [hcj, mul_assoc, ← integral_const_mul, ← integral_mul_const]
        congr 1; ext u; rw [map_mul, ← Complex.exp_conj]
        have he : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * ((u : ℂ) * ((a * ξ : ℝ) : ℂ))) =
            2 * Real.pi * Complex.I * ((ξ : ℂ) * ((a * u : ℝ) : ℂ)) := by
          simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        rw [he]; ring

private theorem norm_exp_phase (x ξ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := by
  have : 2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) =
      ((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private theorem memLp_mulPhase (x : ℝ) (w : H2) :
    MemLp (fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (w : ℝ → ℂ) ξ) 2 volume := by
  refine ⟨(Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable w), ?_⟩
  have hsn : eLpNorm (fun ξ : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * (w : ℝ → ℂ) ξ) 2 volume =
      eLpNorm (w : ℝ → ℂ) 2 volume :=
    eLpNorm_congr_norm_ae (Eventually.of_forall fun ξ => by
      rw [norm_mul, norm_exp_phase x ξ, one_mul])
  exact hsn.symm ▸ (Lp.memLp w).2

private noncomputable def mulPhaseLI (x : ℝ) : H2 →ₗᵢ[ℂ] H2 where
  toFun w := (memLp_mulPhase x w).toLp _
  map_add' u w := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_mulPhase x (u + w)).coeFn_toLp,
      Lp.coeFn_add ((memLp_mulPhase x u).toLp _) ((memLp_mulPhase x w).toLp _),
      (memLp_mulPhase x u).coeFn_toLp, (memLp_mulPhase x w).coeFn_toLp,
      Lp.coeFn_add u w] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c w := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_mulPhase x (c • w)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mulPhase x w).toLp _),
      (memLp_mulPhase x w).coeFn_toLp, Lp.coeFn_smul c w] with ξ h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  norm_map' w := by
    change ‖(memLp_mulPhase x w).toLp _‖ = ‖w‖; rw [Lp.norm_toLp, Lp.norm_def]
    exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae
      (Eventually.of_forall fun ξ => by rw [norm_mul, norm_exp_phase x ξ, one_mul]))

private theorem fourier_actGL_unip_schwartz (x : ℝ) (φ ψ : SchwartzMap ℝ ℂ) :
    inner ℂ (FT2 (actGL (unipGL x) (φ.toLp 2 volume))) (ψ.toLp 2 volume) =
      inner ℂ (mulPhaseLI x (FT2 (φ.toLp 2 volume))) (ψ.toLp 2 volume) := by
  let u1 : H2 := actGL (unipGL x) (φ.toLp 2 volume)
  let p2 : H2 := (𝓕⁻ ψ).toLp 2 volume
  let q1 : H2 := (𝓕 φ).toLp 2 volume
  let q2 : H2 := ψ.toLp 2 volume
  have hlhs0 : inner ℂ (FT2 u1) q2 = inner ℂ u1 p2 := by
    have him := FT2.inner_map_map u1 (FT2.symm q2)
    rw [FT2.apply_symm_apply, show FT2.symm q2 = p2 from FT2_symm_schwartz ψ] at him
    exact him
  have hrhs0 : inner ℂ (mulPhaseLI x (FT2 (φ.toLp 2 volume))) q2 =
      inner ℂ (mulPhaseLI x q1) q2 :=
    congr_arg (fun z => inner ℂ (mulPhaseLI x z) q2) (FT2_schwartz φ)
  rw [hlhs0, hrhs0, L2.inner_def, L2.inner_def]
  have hi1 : (∫ t : ℝ, inner ℂ ((u1 : ℝ → ℂ) t) ((p2 : ℝ → ℂ) t)) =
      ∫ u : ℝ, inner ℂ (φ u) ((𝓕⁻ ψ) (u - x)) := by
    have hstep1 : (∫ t : ℝ, inner ℂ ((u1 : ℝ → ℂ) t) ((p2 : ℝ → ℂ) t)) =
        ∫ t : ℝ, inner ℂ (φ (t + x)) ((𝓕⁻ ψ) t) := by
      refine integral_congr_ae ?_
      filter_upwards [actGL_coeFn (unipGL x) (φ.toLp 2 volume),
        rawAct_ae_congr (unipGL x) (φ.coeFn_toLp 2 volume),
        (𝓕⁻ ψ).coeFn_toLp 2 volume] with t h1 h2 h3
      change inner ℂ ((u1 : ℝ → ℂ) t) ((p2 : ℝ → ℂ) t) = _
      rw [h1, h2, rawAct_unip, h3]
    have hstep2 : (∫ t : ℝ, inner ℂ (φ (t + x)) ((𝓕⁻ ψ) t)) =
        ∫ t : ℝ, inner ℂ (φ (t + x)) ((𝓕⁻ ψ) (t + x - x)) :=
      integral_congr_ae (Eventually.of_forall fun t =>
        congr_arg (fun s => inner ℂ (φ (t + x)) ((𝓕⁻ ψ) s))
          (add_sub_cancel_right t x).symm)
    exact hstep1.trans (hstep2.trans
      (integral_add_right_eq_self (fun u : ℝ => inner ℂ (φ u) ((𝓕⁻ ψ) (u - x))) x))
  have hi2 : ∫ ξ : ℝ, inner ℂ ((mulPhaseLI x q1 : ℝ → ℂ) ξ) ((q2 : ℝ → ℂ) ξ) =
      ∫ ξ : ℝ, (starRingEnd ℂ) (𝓕 (φ : ℝ → ℂ) ξ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * ψ ξ) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_mulPhase x q1).coeFn_toLp, (𝓕 φ).coeFn_toLp 2 volume,
      ψ.coeFn_toLp 2 volume] with ξ h1 h2 h3
    have h1' : (mulPhaseLI x q1 : ℝ → ℂ) ξ =
        Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * (q1 : ℝ → ℂ) ξ := h1
    rw [h1', h2, h3, RCLike.inner_apply, map_mul, SchwartzMap.fourier_coe, ← Complex.exp_conj]
    have hc : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
        -2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hc]; ring
  rw [hi1, hi2]; exact schwartz_fubini_unip x φ ψ

private theorem fourier_actGL_unip (x : ℝ) (v : H2) :
    (FT2 (actGL (unipGL x) v) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * (FT2 v : ℝ → ℂ) ξ := by
  have heq : ∀ w : H2, FT2 (actGL (unipGL x) w) = mulPhaseLI x (FT2 w) :=
    eq_on_H2_of_schwartz (FT2.continuous.comp (actGL (unipGL x)).continuous)
      ((mulPhaseLI x).continuous.comp FT2.continuous) fun φ =>
        eq_H2_of_inner_schwartz fun ψ => fourier_actGL_unip_schwartz x φ ψ
  rw [heq v]; exact (memLp_mulPhase x (FT2 v)).coeFn_toLp

private theorem fourier_actGL_diag {a : ℝ} (ha : a ≠ 0) (v : H2) :
    (FT2 (actGL (diagGL a ha) v) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => ((Real.sqrt |a| : ℝ) : ℂ) * (FT2 v : ℝ → ℂ) (a * ξ) := by
  let hg : GLR 2 := diagGL a⁻¹ (inv_ne_zero ha)
  have hraw_eq : ∀ (f : ℝ → ℂ) (ξ : ℝ),
      ((Real.sqrt |a| : ℝ) : ℂ) * f (a * ξ) = rawAct hg f ξ := fun f ξ => by
    simp only [hg, rawAct_diag (inv_ne_zero ha), div_inv_eq_mul, mul_comm ξ a,
      abs_inv, Real.sqrt_inv]
    congr 2
    have hsq : Real.sqrt |a| * Real.sqrt |a| = |a| := Real.mul_self_sqrt (abs_nonneg a)
    have hsne : Real.sqrt |a| ≠ 0 := Real.sqrt_ne_zero'.mpr (abs_pos.mpr ha)
    field_simp [abs_ne_zero.mpr ha, hsne]; linarith
  have hdil : ∀ w : H2,
      MemLp (fun ξ : ℝ => ((Real.sqrt |a| : ℝ) : ℂ) * (w : ℝ → ℂ) (a * ξ)) 2 volume := fun w =>
    (memLp_rawAct hg (Lp.memLp w)).1.ae_eq (Eventually.of_forall fun ξ => (hraw_eq w ξ).symm)
  let _ := hdil
  let Da : H2 →ₗᵢ[ℂ] H2 := actGL hg
  have hDa_coe : ∀ w : H2, (Da w : ℝ → ℂ) =ᵐ[volume]
      fun ξ => ((Real.sqrt |a| : ℝ) : ℂ) * (w : ℝ → ℂ) (a * ξ) := fun w =>
    (actGL_coeFn hg w).trans (Eventually.of_forall fun ξ => (hraw_eq w ξ).symm)
  suffices heq : ∀ w : H2, FT2 (actGL (diagGL a ha) w) = Da (FT2 w) by
    rw [heq v]; exact hDa_coe (FT2 v)
  refine eq_on_H2_of_schwartz (FT2.continuous.comp (actGL (diagGL a ha)).continuous)
    (Da.continuous.comp FT2.continuous) fun φ => eq_H2_of_inner_schwartz fun ψ => ?_
  let u1 : H2 := actGL (diagGL a ha) (φ.toLp 2 volume)
  let p2 : H2 := (𝓕⁻ ψ).toLp 2 volume
  let q1 : H2 := (𝓕 φ).toLp 2 volume
  let q2 : H2 := ψ.toLp 2 volume
  have hlhs0 : inner ℂ (FT2 u1) q2 = inner ℂ u1 p2 := by
    have him := FT2.inner_map_map u1 (FT2.symm q2)
    rw [FT2.apply_symm_apply, show FT2.symm q2 = p2 from FT2_symm_schwartz ψ] at him
    exact him
  have hrhs0 : inner ℂ (Da (FT2 (φ.toLp 2 volume))) q2 = inner ℂ (Da q1) q2 :=
    congr_arg (fun z => inner ℂ (Da z) q2) (FT2_schwartz φ)
  rw [hlhs0, hrhs0, L2.inner_def, L2.inner_def]
  have h1 : ∫ t : ℝ, inner ℂ ((u1 : ℝ → ℂ) t) ((p2 : ℝ → ℂ) t) =
      ∫ u : ℝ, ((Real.sqrt |a| : ℝ) : ℂ) * (starRingEnd ℂ) (φ u) * (𝓕⁻ ψ) (a * u) := by
    calc _ = ∫ t : ℝ, inner ℂ (((Real.sqrt |a| / |a| : ℝ) : ℂ) * φ (t / a)) ((𝓕⁻ ψ) t) := by
          refine integral_congr_ae ?_
          filter_upwards [actGL_coeFn (diagGL a ha) (φ.toLp 2 volume),
            rawAct_ae_congr (diagGL a ha) (φ.coeFn_toLp 2 volume),
            (𝓕⁻ ψ).coeFn_toLp 2 volume] with t e1 e2 e3
          rw [e1, e2, rawAct_diag ha, e3]
      _ = |a| • ∫ u : ℝ, inner ℂ (((Real.sqrt |a| / |a| : ℝ) : ℂ) * φ u) ((𝓕⁻ ψ) (a * u)) := by
          have hcd := Measure.integral_comp_div
            (fun u : ℝ => inner ℂ (((Real.sqrt |a| / |a| : ℝ) : ℂ) * φ u) ((𝓕⁻ ψ) (a * u))) a
          exact (integral_congr_ae (Eventually.of_forall fun t => by rw [mul_div_cancel₀ t ha])).trans hcd
      _ = _ := by
          rw [← integral_smul]; congr 1; ext u
          simp only [RCLike.inner_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
          have hsc : |a| * (Real.sqrt |a| / |a|) = Real.sqrt |a| :=
            mul_div_cancel₀ _ (abs_ne_zero.mpr ha)
          have hscC : ((|a| : ℝ) : ℂ) * ((Real.sqrt |a| / |a| : ℝ) : ℂ) =
              ((Real.sqrt |a| : ℝ) : ℂ) := by exact_mod_cast hsc
          calc _ = (((|a| : ℝ) : ℂ) * ((Real.sqrt |a| / |a| : ℝ) : ℂ)) *
                (starRingEnd ℂ) (φ u) * (𝓕⁻ ψ) (a * u) := by ring
            _ = _ := by rw [hscC]
  have h2 : ∫ ξ : ℝ, inner ℂ ((Da q1 : ℝ → ℂ) ξ) ((q2 : ℝ → ℂ) ξ) =
      ∫ ξ : ℝ, ((Real.sqrt |a| : ℝ) : ℂ) * (starRingEnd ℂ) (𝓕 (φ : ℝ → ℂ) (a * ξ)) * ψ ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hDa_coe q1, (qmp_mul_left ha).ae_eq_comp ((𝓕 φ).coeFn_toLp 2 volume),
      ψ.coeFn_toLp 2 volume] with ξ e1 e2 e3
    have e2' : (q1 : ℝ → ℂ) (a * ξ) = 𝓕 (φ : ℝ → ℂ) (a * ξ) := by
      rw [← SchwartzMap.fourier_coe]; exact e2
    change inner ℂ ((Da q1 : ℝ → ℂ) ξ) ((q2 : ℝ → ℂ) ξ) = _
    rw [e1, e2', e3, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  rw [h1, h2]; exact schwartz_fubini_diag a φ ψ

private theorem ae_eq_zero_of_fourier_eq_zero {G : ℝ → ℂ} (hGi : Integrable G volume)
    (hFG : 𝓕 G = 0) : G =ᵐ[volume] 0 := by
  have hschw : ∀ φ : SchwartzMap ℝ ℂ, ∫ ξ : ℝ, φ ξ * G ξ = 0 := fun φ => by
    let ψ : SchwartzMap ℝ ℂ := 𝓕⁻ φ
    have hinv : ∀ ξ : ℝ, φ ξ = 𝓕 (ψ : ℝ → ℂ) ξ := fun ξ => by
      rw [← SchwartzMap.fourier_coe]; simp [ψ, FourierTransform.fourier_fourierInv_eq]
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner (ψ.integrable (μ := volume)) hGi
    calc ∫ ξ : ℝ, φ ξ * G ξ = ∫ ξ : ℝ, 𝓕 (ψ : ℝ → ℂ) ξ * G ξ := by simp_rw [hinv]
      _ = ∫ x : ℝ, ψ x * 𝓕 G x := by
        have hfl : (innerₗ ℝ).flip = innerₗ ℝ := LinearMap.ext fun u => LinearMap.ext fun v => by change inner ℝ v u = inner ℝ u v; exact real_inner_comm u v
        rw [hfl] at hswap; exact hswap
      _ = 0 := by simp [hFG]
  have hIoc : ∀ a b : ℝ, ∫ ξ in Set.Ioc a b, G ξ = 0 := fun a b => by
    by_cases hab : a < b
    · have hseq : ∀ k : ℕ, ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
          (∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) ∧ (∀ ξ ∈ Set.Icc a b, χ ξ = 1) ∧
          (∀ ξ, ξ ∉ Set.Ioo (a - 1 / ((k : ℝ) + 1)) (b + 1 / ((k : ℝ) + 1)) → χ ξ = 0) :=
        fun k => by
          let B : ContDiffBump ((a + b) / 2) :=
            { rIn := (b - a) / 2
              rOut := (b - a) / 2 + 1 / ((k : ℝ) + 1)
              rIn_pos := by linarith
              rIn_lt_rOut := by
                have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                linarith }
          refine ⟨B, B.contDiff, B.hasCompactSupport, fun ξ => ⟨B.nonneg' ξ, B.le_one⟩,
            fun ξ hξ => B.one_of_mem_closedBall ?_, fun ξ hξ => B.zero_of_le_dist ?_⟩
          · change |ξ - (a + b) / 2| ≤ (b - a) / 2
            rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
          · change (b - a) / 2 + 1 / ((k : ℝ) + 1) ≤ |ξ - (a + b) / 2|
            by_contra hlt; rw [not_le, abs_lt] at hlt; exact hξ ⟨by linarith, by linarith⟩
      choose χ hχd hχc hχb hχ1 hχ0 using hseq
      have hint0 : ∀ k : ℕ, ∫ ξ : ℝ, ((χ k ξ : ℝ) : ℂ) * G ξ = 0 := fun k => by
        let φ : SchwartzMap ℝ ℂ :=
          ((hχc k).comp_left Complex.ofReal_zero).toSchwartzMap
            (Complex.ofRealCLM.contDiff.comp (hχd k))
        exact hschw φ
      have hlim : Tendsto (fun k : ℕ => ∫ ξ : ℝ, ((χ k ξ : ℝ) : ℂ) * G ξ) atTop
          (𝓝 (∫ ξ : ℝ, Set.indicator (Set.Icc a b) G ξ)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖G ξ‖)
          (Eventually.of_forall fun k =>
            (Complex.continuous_ofReal.comp (hχd k).continuous).aestronglyMeasurable.mul hGi.1)
          (Eventually.of_forall fun k => Eventually.of_forall fun ξ => ?_) hGi.norm
          (Eventually.of_forall fun ξ => ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχb k ξ).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχb k ξ).2
        · by_cases hξ : ξ ∈ Set.Icc a b
          · simp [Set.indicator_of_mem hξ, hχ1 _ ξ hξ]
          · rw [Set.indicator_of_notMem hξ]
            have hd : 0 < max (a - ξ) (ξ - b) := by
              rcases not_and_or.mp hξ with h1 | h2
              · exact lt_max_of_lt_left (by linarith)
              · exact lt_max_of_lt_right (by linarith)
            refine tendsto_const_nhds.congr' ?_
            rcases exists_nat_one_div_lt hd with ⟨N, hN⟩
            filter_upwards [eventually_ge_atTop N] with k hk
            have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
            have hlt : 1 / ((k : ℝ) + 1) < max (a - ξ) (ξ - b) := lt_of_le_of_lt hle hN
            have hnot : ξ ∉ Set.Ioo (a - 1 / ((k : ℝ) + 1)) (b + 1 / ((k : ℝ) + 1)) := by
              rintro ⟨hl, hr⟩
              rcases lt_max_iff.mp hlt with h | h <;> linarith
            simp [hχ0 k ξ hnot]
      have hIcc : ∫ ξ in Set.Icc a b, G ξ = 0 := by
        rw [← integral_indicator measurableSet_Icc]
        exact tendsto_nhds_unique hlim (by simp [hint0])
      rw [← hIcc]; symm; exact integral_Icc_eq_integral_Ioc
    · rw [Set.Ioc_eq_empty (by linarith), setIntegral_empty]
  have huniv : ∫ ξ in Set.univ, G ξ = 0 := by
    have := congr_fun hFG 0; simpa [Real.fourier_eq] using this
  refine hGi.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  refine MeasurableSpace.induction_on_inter (borel_eq_generateFrom_Ioc ℝ)
    (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ))
    (by simp) (fun t ht => ?_) (fun t ht ih => ?_) (fun f hfd hfm ih => ?_) s hs
  · rcases ht with ⟨q₁, q₂, _, rfl⟩; exact hIoc q₁ q₂
  · have hsum := integral_add_compl ht hGi
    rw [ih, zero_add] at hsum; rw [hsum, ← setIntegral_univ, huniv]
  · rw [integral_iUnion hfm hfd hGi.integrableOn]; simp [ih]

private theorem actGL_irreducible :
    ∀ S : Submodule ℂ H2, IsClosed (S : Set H2) →
      (∀ g : GLR 2, ∀ v ∈ S, actGL g v ∈ S) → S = ⊥ ∨ S = ⊤ := by
  intro S hSc hSinv
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hbot with ⟨v, hvS, hv0⟩
    have : CompleteSpace S := hSc.completeSpace_coe
    suffices hperp : Sᗮ = ⊥ by
      rw [← S.orthogonal_orthogonal, hperp, Submodule.bot_orthogonal_eq_top]
    rw [Submodule.eq_bot_iff]; intro h hh
    have hprod0 : ∀ w ∈ S, ∀ᵐ ξ : ℝ, ‖(FT2 w : ℝ → ℂ) ξ‖ * ‖(FT2 h : ℝ → ℂ) ξ‖ = 0 := by
      intro w hw
      let G : ℝ → ℂ := fun ξ => (starRingEnd ℂ) ((FT2 w : ℝ → ℂ) ξ) * (FT2 h : ℝ → ℂ) ξ
      have hGi : Integrable G volume := by
        simpa [G, RCLike.inner_apply, mul_comm] using L2.integrable_inner (𝕜 := ℂ) (FT2 w) (FT2 h)
      have hFG : 𝓕 G = 0 := by
        ext x; rw [Pi.zero_apply, Real.fourier_eq]
        have horth : inner ℂ (actGL (unipGL x) w) h = 0 :=
          (Submodule.mem_orthogonal S h).mp hh _ (hSinv _ w hw)
        rw [← FT2.inner_map_map, L2.inner_def] at horth
        rw [← horth]; refine integral_congr_ae ?_
        filter_upwards [fourier_actGL_unip x w] with ξ hξ
        have hξ' : (FT2 (actGL (unipGL x) w) : ℝ → ℂ) ξ =
            Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) * (FT2 w : ℝ → ℂ) ξ := hξ
        rw [Circle.smul_def, smul_eq_mul, hξ', RCLike.inner_apply (x := _ * _), map_mul,
          ← Complex.exp_conj]
        dsimp only [G]
        rw [show (𝐞 (-inner ℝ ξ x) : ℂ) =
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ : ℂ) * (x : ℂ))) by
          simp only [RCLike.inner_apply, conj_trivial, Real.fourierChar_apply]
          congr 1; push_cast; ring]
        have he : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
            -2 * Real.pi * Complex.I * ((ξ : ℂ) * (x : ℂ)) := by
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
        rw [he]; ring
      filter_upwards [ae_eq_zero_of_fourier_eq_zero hGi hFG] with ξ hξ
      simpa [G, norm_mul] using congr_arg norm hξ
    have hmv0 : AEMeasurable (fun u : ℝ => ‖(FT2 v : ℝ → ℂ) u‖ₑ) volume :=
      (Lp.aestronglyMeasurable (FT2 v)).enorm
    have hmh0 : AEMeasurable (fun u : ℝ => ‖(FT2 h : ℝ → ℂ) u‖ₑ) volume :=
      (Lp.aestronglyMeasurable (FT2 h)).enorm
    let nv : ℝ → ℝ≥0∞ := hmv0.mk _
    let nh : ℝ → ℝ≥0∞ := hmh0.mk _
    have hmv : Measurable nv := hmv0.measurable_mk
    have hmh : Measurable nh := hmh0.measurable_mk
    have hev : (fun u => ‖(FT2 v : ℝ → ℂ) u‖ₑ) =ᵐ[volume] nv := hmv0.ae_eq_mk
    have heh : (fun u => ‖(FT2 h : ℝ → ℂ) u‖ₑ) =ᵐ[volume] nh := hmh0.ae_eq_mk
    have hjoint : Measurable (fun p : ℝ × ℝ => nv (p.1 * p.2) * nh p.2) :=
      (hmv.comp measurable_mul).mul (hmh.comp measurable_snd)
    have hne0 : ∀ᵐ a : ℝ, a ≠ 0 := ae_iff.mpr (by simp)
    have hton : ∫⁻ a : ℝ, ∫⁻ ξ : ℝ, nv (a * ξ) * nh ξ = 0 := by
      refine (lintegral_eq_zero_iff hjoint.lintegral_prod_right').mpr ?_
      filter_upwards [hne0] with a ha
      refine (lintegral_eq_zero_iff ((hmv.comp (measurable_const_mul a)).mul hmh)).mpr ?_
      filter_upwards [hprod0 _ (hSinv (diagGL a ha) v hvS), fourier_actGL_diag ha v,
        (qmp_mul_left ha).ae_eq_comp hev, heh] with ξ hp hd ev eh
      change nv (a * ξ) * nh ξ = 0
      have ev' : ‖(FT2 v : ℝ → ℂ) (a * ξ)‖ₑ = nv (a * ξ) := ev
      rw [← ev', ← eh]
      have hd' : (FT2 (actGL (diagGL a ha) v) : ℝ → ℂ) ξ =
          ((Real.sqrt |a| : ℝ) : ℂ) * (FT2 v : ℝ → ℂ) (a * ξ) := hd
      rw [hd', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_assoc, mul_eq_zero] at hp
      rcases mul_eq_zero.mp (hp.resolve_left (Real.sqrt_ne_zero'.mpr (abs_pos.mpr ha))) with h0 | h0
      · simp [norm_eq_zero.mp h0]
      · simp [norm_eq_zero.mp h0]
    rw [lintegral_lintegral_swap hjoint.aemeasurable] at hton
    have hξ0 : ∀ᵐ ξ : ℝ, ∫⁻ a : ℝ, nv (a * ξ) * nh ξ = 0 :=
      (lintegral_eq_zero_iff hjoint.lintegral_prod_left').mp hton
    have hnv_pos : 0 < ∫⁻ u : ℝ, nv u := by
      rw [← lintegral_congr_ae hev]
      by_contra hle; push Not at hle
      have hae0 : (FT2 v : ℝ → ℂ) =ᵐ[volume] 0 := by
        filter_upwards [(lintegral_eq_zero_iff' hmv0).mp (nonpos_iff_eq_zero.mp hle)] with u hu
          using enorm_eq_zero.mp hu
      exact hv0 (FT2.injective (by
        rw [map_zero]; exact Lp.ext_iff.mpr (hae0.trans (Lp.coeFn_zero ℂ 2 volume).symm)))
    have hh_ae : (FT2 h : ℝ → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [hξ0, hne0, heh] with ξ h0 hξ eh
      have hmc : Measurable (fun a : ℝ => nv (a * ξ)) := hmv.comp (measurable_id.mul_const ξ)
      rw [lintegral_mul_const _ hmc] at h0
      have hpos : ∫⁻ a : ℝ, nv (a * ξ) ≠ 0 := by
        have : ∫⁻ a : ℝ, nv (a * ξ) = ENNReal.ofReal |ξ⁻¹| * ∫⁻ u : ℝ, nv u := by
          have hm : Measure.map (fun a : ℝ => a * ξ) volume = ENNReal.ofReal |ξ⁻¹| • volume := by
            ext S hS; rw [Measure.map_apply (by fun_prop) hS, Measure.smul_apply, smul_eq_mul]
            simpa [mul_comm _ ξ] using Real.volume_preimage_mul_left hξ S
          rw [← lintegral_map hmv (by fun_prop), hm, lintegral_smul_measure, smul_eq_mul]
        rw [this]
        exact mul_ne_zero (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hξ))).ne' hnv_pos.ne'
      exact enorm_eq_zero.mp (eh.trans ((mul_eq_zero.mp h0).resolve_left hpos))
    exact FT2.injective (by
      rw [map_zero]; exact Lp.ext_iff.mpr (hh_ae.trans (Lp.coeFn_zero ℂ 2 volume).symm))

/-! ### Section 3: Spherical smooth vector `f₀` and smooth subspace `H^∞` -/

private noncomputable def f0Fun (t : ℝ) : ℂ :=
  (((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ)

private theorem continuous_f0Real : Continuous (fun t : ℝ => (Real.sqrt (1 + t ^ 2))⁻¹) :=
  (Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun t => (Real.sqrt_pos.mpr (by positivity)).ne'

private theorem memLp_f0Fun : MemLp f0Fun 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.comp continuous_f0Real).aestronglyMeasurable).mpr ?_
  refine integrable_inv_one_add_sq.congr (Eventually.of_forall fun t => ?_)
  symm; change ‖(((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 + t ^ 2)⁻¹
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity)]

private noncomputable def f0 : H2 := memLp_f0Fun.toLp f0Fun

private theorem integral_f0_sq : ∫ t : ℝ, (f0 : ℝ → ℂ) t * (f0 : ℝ → ℂ) t = (Real.pi : ℂ) := by
  have hcongr : (fun t : ℝ => (f0 : ℝ → ℂ) t * (f0 : ℝ → ℂ) t) =ᵐ[volume]
      fun t : ℝ => (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) := by
    filter_upwards [memLp_f0Fun.coeFn_toLp] with t ht
    rw [f0, ht, f0Fun]; norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [integral_congr_ae hcongr]
  rw [show (∫ t : ℝ, (((1 + t ^ 2)⁻¹ : ℝ) : ℂ)) = ((∫ t : ℝ, (1 + t ^ 2)⁻¹ : ℝ) : ℂ) from
    integral_ofReal]
  exact congr_arg (fun r : ℝ => (r : ℂ)) integral_univ_inv_one_add_sq

private theorem f0_ne_zero : f0 ≠ 0 := fun h => by
  have hpi := integral_f0_sq
  have h0 : ∫ t : ℝ, (f0 : ℝ → ℂ) t * (f0 : ℝ → ℂ) t = 0 := by
    rw [h]; refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht; rw [ht]; simp
  exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp (hpi.symm.trans h0))

private noncomputable def rep0 : IrredUnitaryRep 2 H2 where
  act := actGL
  act_one := actGL_one
  act_mul := actGL_mul
  continuous_orbit := actGL_continuous_orbit
  nontrivial := ⟨⟨f0, 0, f0_ne_zero⟩⟩
  irreducible := actGL_irreducible

private noncomputable def scalarGL (c : ℝ) (hc : c ≠ 0) : GLR 2 :=
  Matrix.GeneralLinearGroup.mk'' (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (by simp [hc])

private theorem scalarGL_mem_center (c : ℝ) (hc : c ≠ 0) :
    scalarGL c hc ∈ centerSubgroup 2 := by
  rw [centerSubgroup, Subgroup.mem_center_iff]; intro g
  exact Units.ext (by simp [scalarGL])

private theorem actGL_scalar {c : ℝ} (hc : c ≠ 0) (v : H2) :
    actGL (scalarGL c hc) v = v := by
  rw [Lp.ext_iff]
  filter_upwards [actGL_coeFn (scalarGL c hc) v] with t ht
  rw [ht, rawAct, mob]
  have hdet : (scalarGL c hc).1.det = c ^ 2 := by simp [scalarGL, sq]
  have h00 : (scalarGL c hc).1 0 0 = c := by simp [scalarGL]
  have h10 : (scalarGL c hc).1 1 0 = 0 := by simp [scalarGL]
  have h01 : (scalarGL c hc).1 0 1 = 0 := by simp [scalarGL]
  have h11 : (scalarGL c hc).1 1 1 = c := by simp [scalarGL]
  rw [hdet, h00, h10, h01, h11]
  simp [Real.sqrt_sq_eq_abs, abs_ne_zero.mpr hc, mul_div_cancel_left₀ t hc]

private theorem actGL_orth_f0 (k : GLR 2) (hk : k.1 * k.1ᵀ = 1) : actGL k f0 = f0 := by
  have e00 : k.1 0 0 ^ 2 + k.1 0 1 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congr_fun (congr_fun hk 0) 0
  have e01 : k.1 0 0 * k.1 1 0 + k.1 0 1 * k.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hk 0) 1
  have e11 : k.1 1 0 ^ 2 + k.1 1 1 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congr_fun (congr_fun hk 1) 1
  have hdet1 : |k.1.det| = 1 := by
    have : k.1.det ^ 2 = 1 := by
      simpa [sq, Matrix.det_mul, Matrix.det_transpose] using congr_arg Matrix.det hk
    exact sq_eq_one_iff.mp (by rwa [sq_abs]) |>.resolve_right (by linarith [abs_nonneg k.1.det])
  rw [Lp.ext_iff]
  filter_upwards [actGL_coeFn k f0, rawAct_ae_congr k memLp_f0Fun.coeFn_toLp,
    memLp_f0Fun.coeFn_toLp, denom_ae_ne k] with t h1 h2 h3 hd
  rw [h1]; dsimp [f0] at h1 h3 ⊢; rw [h2, h3, rawAct, f0Fun, hdet1, Real.sqrt_one]
  push_cast; norm_cast
  have hq : (k.1 0 0 + k.1 1 0 * t) ^ 2 + (k.1 0 1 + k.1 1 1 * t) ^ 2 = 1 + t ^ 2 := by
    calc (k.1 0 0 + k.1 1 0 * t) ^ 2 + (k.1 0 1 + k.1 1 1 * t) ^ 2
        = (k.1 0 0 ^ 2 + k.1 0 1 ^ 2) + 2 * (k.1 0 0 * k.1 1 0 + k.1 0 1 * k.1 1 1) * t +
            (k.1 1 0 ^ 2 + k.1 1 1 ^ 2) * t ^ 2 := by ring
      _ = 1 + t ^ 2 := by rw [e00, e01, e11]; ring
  have hmob : 1 + mob k t ^ 2 = (1 + t ^ 2) / (k.1 0 0 + k.1 1 0 * t) ^ 2 := by
    rw [mob, div_pow, one_add_div (pow_ne_zero 2 hd), hq]
  have had : |k.1 0 0 + k.1 1 0 * t| ≠ 0 := abs_ne_zero.mpr hd
  rw [hmob, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, one_div, inv_div,
    div_eq_mul_inv, inv_mul_cancel_left₀ had]; rfl

private abbrev Kset : Set ℝ := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
private abbrev CKR : Type := C(Kset, ℝ)

private def Upos : Set CKR := {u | ∀ x : Kset, 0 < u x}

private theorem isOpen_Upos : IsOpen Upos := by
  have : Nonempty Kset := ⟨⟨0, by constructor <;> linarith [Real.pi_pos]⟩⟩
  rw [Metric.isOpen_iff]; intro u hu
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty u.continuous.continuousOn
  refine ⟨u x₀ / 2, half_pos (hu x₀), fun v hv x => ?_⟩
  have hle : |v x - u x| < u x₀ / 2 :=
    lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (v - u) x) (by rwa [← dist_eq_norm])
  have hux : u x₀ ≤ u x := isMinOn_iff.mp hx₀ x (Set.mem_univ x)
  have h1 : -(u x₀ / 2) < v x - u x := (abs_lt.mp hle).1
  have hx0p : 0 < u x₀ := hu x₀
  linarith

private theorem exists_Icc_of_mem_Upos {u : CKR} (hu : u ∈ Upos) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ᶠ v : CKR in 𝓝 u, ∀ x : Kset, v x ∈ Set.Icc a b := by
  have : Nonempty Kset := ⟨⟨0, by constructor <;> linarith [Real.pi_pos]⟩⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty u.continuous.continuousOn
  obtain ⟨x₁, _, hx₁⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty u.continuous.continuousOn
  have h0 : 0 < u x₀ := hu x₀
  refine ⟨u x₀ / 2, u x₁ + u x₀ / 2, half_pos h0,
    by have : u x₀ ≤ u x₁ := isMinOn_iff.mp hx₀ x₁ (Set.mem_univ x₁); linarith, ?_⟩
  filter_upwards [Metric.ball_mem_nhds u (half_pos h0)] with v hv x
  have hle : |v x - u x| < u x₀ / 2 :=
    lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (v - u) x) (by rwa [← dist_eq_norm])
  have hmin : u x₀ ≤ u x := isMinOn_iff.mp hx₀ x (Set.mem_univ x)
  have hmax : u x ≤ u x₁ := isMaxOn_iff.mp hx₁ x (Set.mem_univ x)
  have h1 : -(u x₀ / 2) < v x - u x := (abs_lt.mp hle).1
  have h2 : v x - u x < u x₀ / 2 := (abs_lt.mp hle).2
  constructor
  · calc u x₀ / 2 = u x₀ + -(u x₀ / 2) := by ring
      _ ≤ u x + (v x - u x) := add_le_add hmin h1.le
      _ = v x := by ring
  · calc v x = u x + (v x - u x) := by ring
      _ ≤ u x₁ + u x₀ / 2 := add_le_add hmax h2.le

private noncomputable def postcompCKR (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Set.Ioi 0)) (u : CKR) :
    CKR :=
  open Classical in
  if hu : u ∈ Upos then
    ⟨fun x => φ (u x), hφ.comp_continuous u.continuous fun x => hu x⟩
  else 0

private theorem contDiffOn_postcomp_CKR :
    ∀ (k : ℕ) (φ : ℝ → ℝ) (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ (Set.Ioi 0)),
      ContDiffOn ℝ k (postcompCKR φ hφ.continuousOn) Upos
  | 0, φ, hφ => by
    rw [Nat.cast_zero, contDiffOn_zero]; intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    rcases exists_Icc_of_mem_Upos hu with ⟨a, b, ha, _, hab⟩
    have huc : UniformContinuousOn φ (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (hφ.continuousOn.mono fun y hy => lt_of_lt_of_le ha hy.1)
    rw [Metric.continuousAt_iff]; intro ε hε
    rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with ⟨δ, hδ, hδφ⟩
    rcases Metric.eventually_nhds_iff.mp (hab.and (isOpen_Upos.mem_nhds hu)) with ⟨r, hr, hru⟩
    refine ⟨min δ r, lt_min hδ hr, fun v hv => ?_⟩
    have hvu := hru (lt_of_lt_of_le hv (min_le_right _ _))
    have huu := hru (by rwa [dist_self])
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun x => ?_)
      (half_lt_self hε)
    have e1 : postcompCKR φ hφ.continuousOn v x = φ (v x) := by
      unfold postcompCKR; split_ifs with h
      · rfl
      · exact (h hvu.2).elim
    have e2 : postcompCKR φ hφ.continuousOn u x = φ (u x) := by
      simp [postcompCKR, dif_pos hu]
    change |postcompCKR φ hφ.continuousOn v x - postcompCKR φ hφ.continuousOn u x| ≤ _
    rw [e1, e2, ← Real.dist_eq]
    exact (hδφ (v x) (hvu.1 x) (u x) (huu.1 x) (lt_of_le_of_lt
      (ContinuousMap.norm_coe_le_norm (v - u) x)
      (lt_of_lt_of_le (by rwa [← dist_eq_norm]) (min_le_left _ _)))).le
  | k + 1, φ, hφ => by
    have hdφ : ContDiffOn ℝ (⊤ : ℕ∞) (deriv φ) (Set.Ioi 0) :=
      hφ.deriv_of_isOpen isOpen_Ioi (by simp)
    have hd2φ : ContinuousOn (deriv (deriv φ)) (Set.Ioi 0) :=
      (hdφ.deriv_of_isOpen (m := (⊤ : ℕ∞)) isOpen_Ioi (by simp)).continuousOn
    let mulL : CKR →L[ℝ] (CKR →L[ℝ] CKR) := ContinuousLinearMap.mul ℝ CKR
    have hfderiv : ∀ u ∈ Upos, HasFDerivAt (postcompCKR φ hφ.continuousOn)
        (mulL (postcompCKR (deriv φ) hdφ.continuousOn u)) u := fun u hu => by
      rcases exists_Icc_of_mem_Upos hu with ⟨a, b, ha, hab0, hab⟩
      have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun y hy => lt_of_lt_of_le ha hy.1
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd2φ.mono hsub)
      let C' : ℝ := max C 0
      have hdiff1 : ∀ y ∈ Set.Icc a b, HasDerivAt φ (deriv φ y) y := fun y hy =>
        (hφ.differentiableOn (by simp) y (hsub hy)).differentiableAt
          (isOpen_Ioi.mem_nhds (hsub hy)) |>.hasDerivAt
      have hdiff2 : ∀ y ∈ Set.Icc a b, HasDerivAt (deriv φ) (deriv (deriv φ) y) y := fun y hy =>
        (hdφ.differentiableOn (by simp) y (hsub hy)).differentiableAt
          (isOpen_Ioi.mem_nhds (hsub hy)) |>.hasDerivAt
      have htay : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
          ‖φ y - φ x - deriv φ x * (y - x)‖ ≤ C' * |y - x| ^ 2 := fun x hx y hy => by
        have hI : Set.uIcc x y ⊆ Set.Icc a b :=
          Set.uIcc_subset_Icc hx hy
        have hlip : ∀ z ∈ Set.uIcc x y, ‖deriv φ z - deriv φ x‖ ≤ C' * |y - x| := fun z hz => by
          have hxz : Set.uIcc x z ⊆ Set.Icc a b :=
            Set.uIcc_subset_Icc hx (hI hz)
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := deriv φ) (f' := deriv (deriv φ)) (s := Set.uIcc x z) (C := C')
            (fun w hw => (hdiff2 w (hxz hw)).hasDerivWithinAt)
            (fun w hw => (hC w (hxz hw)).trans (le_max_left _ _))
            (convex_uIcc x z) Set.left_mem_uIcc Set.right_mem_uIcc
          refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
          rw [Real.norm_eq_abs, abs_sub_comm]
          rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (rw [abs_le]; constructor <;> linarith [neg_abs_le (y - x), le_abs_self (y - x)])
        have hmvt1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun z => φ z - deriv φ x * (z - x))
          (f' := fun z => deriv φ z - deriv φ x) (s := Set.uIcc x y) (C := C' * |y - x|)
          (fun z hz => by
            have hd1 : HasDerivAt (fun w => deriv φ x * (w - x)) (deriv φ x) z := by
              simpa using ((hasDerivAt_id z).sub_const x).const_mul (deriv φ x)
            exact ((hdiff1 z (hI hz)).sub hd1).hasDerivWithinAt)
          hlip (convex_uIcc x y) Set.left_mem_uIcc Set.right_mem_uIcc
        have heq1 : (φ y - deriv φ x * (y - x)) - (φ x - deriv φ x * (x - x)) =
            φ y - φ x - deriv φ x * (y - x) := by ring
        rw [heq1] at hmvt1
        simpa only [sq, mul_assoc, Real.norm_eq_abs] using hmvt1
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hlo : (fun h : CKR => ‖h‖ ^ 2) =o[𝓝 (0 : CKR)] (fun h : CKR => h) := by
        rw [Asymptotics.isLittleO_iff]; intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : CKR) hc] with h hh
        rw [Metric.mem_ball, dist_zero_right] at hh
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
      refine Asymptotics.IsBigO.trans_isLittleO ?_ hlo
      rw [Asymptotics.isBigO_iff]; refine ⟨C', ?_⟩
      have hnhds : ∀ᶠ h : CKR in 𝓝 0, (∀ x, (u + h) x ∈ Set.Icc a b) ∧ u + h ∈ Upos := by
        have hc : ContinuousAt (fun h : CKR => u + h) 0 := (continuous_const.add continuous_id).continuousAt
        have : ∀ᶠ v in 𝓝 (u + 0), (∀ x, v x ∈ Set.Icc a b) ∧ v ∈ Upos := by
          rw [add_zero]; exact hab.and (isOpen_Upos.mem_nhds hu)
        exact hc.eventually this
      have huab : ∀ x, u x ∈ Set.Icc a b := (hab.self_of_nhds)
      filter_upwards [hnhds] with h ⟨h1, h2⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
      simp only [postcompCKR, dif_pos h2, dif_pos hu, mulL, ContinuousLinearMap.mul_apply',
        ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.add_apply,
        ContinuousMap.coe_mk]
      calc ‖φ (u x + h x) - φ (u x) - deriv φ (u x) * h x‖
          ≤ C' * |(u x + h x) - u x| ^ 2 := by simpa using htay (u x) (huab x) (u x + h x) (h1 x)
        _ = C' * |h x| ^ 2 := by rw [add_sub_cancel_left]
        _ ≤ C' * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (ContinuousMap.norm_coe_le_norm h x) 2)
            (le_max_right _ _)
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Upos]
    refine ⟨fun u hu => (hfderiv u hu).differentiableAt.differentiableWithinAt, ?_⟩
    have hmulB : IsBoundedLinearMap ℝ (fun w : CKR => mulL w) :=
      ⟨⟨mulL.map_add, mulL.map_smul⟩, 1, zero_lt_one, fun w => by
        rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound (mulL w) (norm_nonneg w)
          fun h => norm_mul_le w h⟩
    have hcd : ContDiffOn ℝ k (fun u => mulL (postcompCKR (deriv φ) hdφ.continuousOn u)) Upos :=
      hmulB.contDiff.comp_contDiffOn (contDiffOn_postcomp_CKR k (deriv φ) hdφ)
    exact ⟨fun hk => by simp at hk, hcd.congr fun u hu => (hfderiv u hu).fderiv⟩

private noncomputable def extCKR (u : CKR) (t : ℝ) : ℂ :=
  ((u ⟨Real.arctan t, ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩⟩ /
    Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)

private theorem continuous_extCKR (u : CKR) : Continuous (extCKR u) := by
  unfold extCKR
  have hc1 : Continuous (fun t : ℝ =>
      u ⟨Real.arctan t, ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩⟩) :=
    u.continuous.comp (Real.continuous_arctan.subtype_mk _)
  exact Complex.continuous_ofReal.comp
    (hc1.div (Real.continuous_sqrt.comp (by fun_prop)) fun t => (Real.sqrt_pos.mpr (by positivity)).ne')

private theorem memLp_extCKR_aux (u : CKR) : MemLp (extCKR u) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_extCKR u).aestronglyMeasurable).mpr ?_
  refine (integrable_inv_one_add_sq.const_mul (‖u‖ ^ 2)).mono'
    ((continuous_extCKR u).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hn : ‖extCKR u t‖ = |u ⟨Real.arctan t,
      ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩⟩| /
      Real.sqrt (1 + t ^ 2) := by
    rw [extCKR, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  rw [Real.norm_of_nonneg (sq_nonneg _), hn, div_pow,
    Real.sq_sqrt (by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (ContinuousMap.norm_coe_le_norm u _) 2) (by positivity)

private theorem memLp_extCKR (u : CKR) :
    MemLp (extCKR u) 2 volume ∧
      ‖(memLp_extCKR_aux u).toLp (extCKR u)‖ ≤ Real.sqrt Real.pi * ‖u‖ := by
  refine ⟨memLp_extCKR_aux u, ?_⟩
  have hrhs : Real.sqrt Real.pi * ‖u‖ = Real.sqrt (Real.pi * ‖u‖ ^ 2) := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (norm_nonneg u)]
  rw [h2_norm_eq_sqrt, hrhs]
  refine Real.sqrt_le_sqrt ?_
  calc ∫ t : ℝ, ‖((memLp_extCKR_aux u).toLp (extCKR u) : ℝ → ℂ) t‖ ^ 2
      = ∫ t : ℝ, ‖extCKR u t‖ ^ 2 :=
        integral_congr_ae ((memLp_extCKR_aux u).coeFn_toLp.mono fun t ht => by dsimp only; rw [ht])
    _ ≤ ∫ t : ℝ, ‖u‖ ^ 2 * (1 + t ^ 2)⁻¹ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall fun t => ?_)
        have hn : ‖extCKR u t‖ = |u ⟨Real.arctan t,
            ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩⟩| /
            Real.sqrt (1 + t ^ 2) := by
          rw [extCKR, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        dsimp only; rw [hn, div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (ContinuousMap.norm_coe_le_norm u _) 2) (by positivity)
    _ = Real.pi * ‖u‖ ^ 2 := by
        rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]

private noncomputable def embedCKR : CKR →L[ℝ] H2 :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_extCKR u).1.toLp (extCKR u)
      map_add' := fun u v => by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_extCKR (u + v)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_extCKR u).1.toLp _) ((memLp_extCKR v).1.toLp _),
          (memLp_extCKR u).1.coeFn_toLp, (memLp_extCKR v).1.coeFn_toLp] with t h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4]; simp [extCKR, add_div]
      map_smul' := fun c u => by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_extCKR_aux (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_extCKR_aux u).toLp _),
          (memLp_extCKR_aux u).coeFn_toLp] with t h1 h2 h3
        simp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, h3]
        simp [extCKR, Complex.real_smul, mul_div_assoc] }
    (Real.sqrt Real.pi) fun u => (memLp_extCKR u).2

private theorem isSmooth_f0 : IsSmoothVector rep0 f0 := by
  let c2 : CKR := ⟨fun x => Real.cos x.1 ^ 2, by fun_prop⟩
  let cs : CKR := ⟨fun x => 2 * Real.cos x.1 * Real.sin x.1, by fun_prop⟩
  let s2 : CKR := ⟨fun x => Real.sin x.1 ^ 2, by fun_prop⟩
  let qMap : Matrix (Fin 2) (Fin 2) ℝ → CKR := fun M =>
    (M 0 0 ^ 2 + M 0 1 ^ 2) • c2 + (M 0 0 * M 1 0 + M 0 1 * M 1 1) • cs +
      (M 1 0 ^ 2 + M 1 1 ^ 2) • s2
  have hq_apply : ∀ M (x : Kset), qMap M x =
      (M 0 0 * Real.cos x.1 + M 1 0 * Real.sin x.1) ^ 2 +
      (M 0 1 * Real.cos x.1 + M 1 1 * Real.sin x.1) ^ 2 := fun M x => by
    simp only [qMap, c2, cs, s2, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.coe_mk, smul_eq_mul]; ring
  let Ω : Set (Matrix (Fin 2) (Fin 2) ℝ) := {M | IsUnit M.det}
  have hq_pos : Set.MapsTo qMap Ω Upos := fun M hM x => by
    rw [hq_apply]
    by_contra hle; push Not at hle
    have h1 : M 0 0 * Real.cos x.1 + M 1 0 * Real.sin x.1 = 0 := by nlinarith [sq_nonneg (M 0 1 * Real.cos x.1 + M 1 1 * Real.sin x.1)]
    have h2 : M 0 1 * Real.cos x.1 + M 1 1 * Real.sin x.1 = 0 := by nlinarith [sq_nonneg (M 0 0 * Real.cos x.1 + M 1 0 * Real.sin x.1)]
    have hd : M.det ≠ 0 := hM.ne_zero
    have hc : Real.cos x.1 = 0 := mul_eq_zero.mp (show M.det * Real.cos x.1 = 0 by
      rw [Matrix.det_fin_two]; linear_combination M 1 1 * h1 - M 1 0 * h2) |>.resolve_left hd
    have hs : Real.sin x.1 = 0 := mul_eq_zero.mp (show M.det * Real.sin x.1 = 0 by
      rw [Matrix.det_fin_two]; linear_combination M 0 0 * h2 - M 0 1 * h1) |>.resolve_left hd
    have := Real.cos_sq_add_sin_sq x.1; simp [hc, hs] at this
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) qMap := by
    have he : ∀ i j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) :=
      fun i j => (LinearMap.toContinuousLinearMap
        ({ toFun := fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ)).contDiff
    exact ((((he 0 0).pow 2).add ((he 0 1).pow 2)).smul contDiff_const).add
      ((((he 0 0).mul (he 1 0)).add ((he 0 1).mul (he 1 1))).smul contDiff_const) |>.add
      ((((he 1 0).pow 2).add ((he 1 1).pow 2)).smul contDiff_const)
  have hisq : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ => (Real.sqrt y)⁻¹) (Set.Ioi 0) := fun y hy =>
    ((contDiffAt_id.sqrt hy.ne').inv (Real.sqrt_ne_zero'.mpr hy)).contDiffWithinAt
  have hpost : ContDiffOn ℝ (⊤ : ℕ∞) (postcompCKR _ hisq.continuousOn) Upos :=
    contDiffOn_infty.mpr fun k => contDiffOn_postcomp_CKR k _ hisq
  have habs_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ => Real.sqrt |y|) {y : ℝ | y ≠ 0} := by
    intro y hy
    rcases lt_or_gt_of_ne (show y ≠ 0 from hy) with hlt | hgt
    · have hy' : -y ≠ 0 := neg_ne_zero.mpr hy
      have : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ => Real.sqrt (-z)) y :=
        contDiffAt_id.neg.sqrt hy'
      exact (this.congr_of_eventuallyEq ((gt_mem_nhds hlt).mono fun z hz =>
        by simp [abs_of_neg hz])).contDiffWithinAt
    · have : ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt y := contDiffAt_id.sqrt hgt.ne'
      exact (this.congr_of_eventuallyEq ((lt_mem_nhds hgt).mono fun z hz =>
        by simp [abs_of_pos hz])).contDiffWithinAt
  have hmdet : ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.det) := by
    have he : ∀ i j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) :=
      fun i j => (LinearMap.toContinuousLinearMap
        ({ toFun := fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ)).contDiff
    simp_rw [Matrix.det_fin_two]
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have hdet_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => ((Real.sqrt |M.det| : ℝ) : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (habs_cd.comp hmdet.contDiffOn fun M hM => hM.ne_zero)
  refine ⟨fun M => ((Real.sqrt |M.det| : ℝ) : ℂ) • embedCKR (postcompCKR _ hisq.continuousOn (qMap M)),
    hdet_cd.smul (embedCKR.contDiff.comp_contDiffOn (hpost.comp hq_smooth.contDiffOn hq_pos)),
    fun g => ?_⟩
  have hgΩ : g.1 ∈ Ω := g.det.isUnit
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_smul ((Real.sqrt |g.1.det| : ℝ) : ℂ)
      (embedCKR (postcompCKR _ hisq.continuousOn (qMap g.1))),
    (memLp_extCKR_aux (postcompCKR _ hisq.continuousOn (qMap g.1))).coeFn_toLp,
    actGL_coeFn g f0, rawAct_ae_congr g memLp_f0Fun.coeFn_toLp, denom_ae_ne g] with
    t h1 h2 h3 h4 hd
  change (((Real.sqrt |g.1.det| : ℝ) : ℂ) • embedCKR _) t = actGL g f0 t
  have hemb : embedCKR (postcompCKR (fun y => (Real.sqrt y)⁻¹) hisq.continuousOn (qMap g.1)) =
      (memLp_extCKR_aux (postcompCKR (fun y => (Real.sqrt y)⁻¹) hisq.continuousOn (qMap g.1))).toLp _ := rfl
  rw [h1, Pi.smul_apply, hemb, h2, h3]; dsimp [f0] at h3 ⊢
  rw [h4, extCKR, rawAct, f0Fun]
  simp only [postcompCKR, dif_pos (hq_pos hgΩ), ContinuousMap.coe_mk, hq_apply,
    Real.cos_arctan, Real.sin_arctan]
  push_cast; norm_cast
  have hspos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hqeq : (g.1 0 0 * (1 / Real.sqrt (1 + t ^ 2)) + g.1 1 0 * (t / Real.sqrt (1 + t ^ 2))) ^ 2 +
      (g.1 0 1 * (1 / Real.sqrt (1 + t ^ 2)) + g.1 1 1 * (t / Real.sqrt (1 + t ^ 2))) ^ 2 =
      ((g.1 0 0 + g.1 1 0 * t) ^ 2 * (1 + mob g t ^ 2)) / (1 + t ^ 2) := by
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    rw [mob, div_pow, one_add_div (pow_ne_zero 2 hd),
      mul_div_cancel₀ _ (pow_ne_zero 2 hd)]
    field_simp [hspos.ne']; nlinarith [hsq]
  rw [hqeq, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [inv_div, div_div]; field_simp [hspos.ne', abs_ne_zero.mpr hd]

private noncomputable def smoothSub0 : Submodule ℂ H2 where
  carrier := {v | IsSmoothVector rep0 v}
  zero_mem' := ⟨0, contDiffOn_const, fun g => by simp [rep0]⟩
  add_mem' := by rintro u v ⟨Φ, hΦ, eΦ⟩ ⟨Ψ, hΨ, eΨ⟩; exact ⟨Φ + Ψ, hΦ.add hΨ, fun g => by simp [eΦ, eΨ]⟩
  smul_mem' := by
    rintro c v ⟨Φ, hΦ, eΦ⟩
    exact ⟨fun M => c • Φ M, (contDiffOn_const (c := c)).smul hΦ, fun g => by simp [eΦ]⟩

private theorem isSmooth_actGL (g : GLR 2) {v : H2} (hv : IsSmoothVector rep0 v) :
    IsSmoothVector rep0 (actGL g v) := by
  rcases hv with ⟨Φ, hΦ, eΦ⟩
  have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix (Fin 2) (Fin 2) ℝ => M * g.1) := by
    let R : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      { toFun := fun M => M * g.1
        map_add' := fun A B => add_mul A B g.1
        map_smul' := fun c A => smul_mul_assoc c A g.1 }
    exact R.toContinuousLinearMap.contDiff
  refine ⟨fun M => Φ (M * g.1), hΦ.comp hmul.contDiffOn fun M hM => by
    change IsUnit (M * g.1).det; rw [Matrix.det_mul]; exact hM.mul g.det.isUnit, fun h => ?_⟩
  change Φ (h * g).1 = actGL h (actGL g v)
  rw [eΦ (h * g)]; simp [rep0, actGL_mul]

/-! ### Section 4: Smooth Whittaker models `W(π₀, ψ)` and `W(π₀, ψ⁻¹)` -/

private def K0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

private noncomputable def rotMat (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, Real.sin φ; -Real.sin φ, Real.cos φ]

private theorem rotMat_det (φ : ℝ) : (rotMat φ).det = 1 := by
  simp [rotMat, Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]

private theorem rotMat_add (φ₁ φ₂ : ℝ) : rotMat (φ₁ + φ₂) = rotMat φ₁ * rotMat φ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMat, Real.cos_add, Real.sin_add] <;> ring

private theorem hasDerivAt_rotMat (φ : ℝ) : HasDerivAt rotMat (K0 * rotMat φ) φ := by
  have heq : rotMat = fun t => Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • K0 := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp [rotMat, K0]
  have hd : HasDerivAt (fun t => Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • K0)
      ((-Real.sin φ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos φ • K0) φ :=
    ((Real.hasDerivAt_cos φ).smul_const _).add ((Real.hasDerivAt_sin φ).smul_const _)
  rw [← heq] at hd; convert hd using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, K0, Matrix.mul_apply, Fin.sum_univ_two]

private theorem exp_smul_K0 (φ : ℝ) : NormedSpace.exp (φ • K0) = rotMat φ := by
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => NormedSpace.exp ((-t) • K0) * rotMat t
  have hGd : ∀ t : ℝ, HasDerivAt G 0 t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • K0))
        (-(NormedSpace.exp ((-t) • K0) * K0)) t := by
      have heq : (fun s : ℝ => NormedSpace.exp ((-s) • K0)) =
          fun s : ℝ => NormedSpace.exp (s • (-K0)) := funext fun s => by rw [neg_smul, smul_neg]
      have hd := hasDerivAt_exp_smul_const (-K0) t
      rw [show t • (-K0) = (-t) • K0 by rw [neg_smul, smul_neg], mul_neg] at hd
      exact heq ▸ hd
    have hmul : HasDerivAt G
        (-(NormedSpace.exp ((-t) • K0) * K0) * rotMat t +
          NormedSpace.exp ((-t) • K0) * (K0 * rotMat t)) t := by
      exact h1.mul (hasDerivAt_rotMat t)
    simpa [mul_assoc] using hmul
  have hGconst : G φ = G 0 :=
    is_const_of_deriv_eq_zero (fun t => (hGd t).differentiableAt) (fun t => (hGd t).deriv) φ 0
  have hG0 : G 0 = 1 := by simp [G, rotMat]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmul1 : NormedSpace.exp (φ • K0) * NormedSpace.exp ((-φ) • K0) = 1 := by
    have hc : Commute (φ • K0) ((-φ) • K0) := (Commute.refl K0).smul_left φ |>.smul_right (-φ)
    have := NormedSpace.exp_add_of_commute hc
    rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero] at this
    exact this.symm
  calc NormedSpace.exp (φ • K0) = NormedSpace.exp (φ • K0) * G φ := by rw [hGconst, hG0, mul_one]
    _ = (NormedSpace.exp (φ • K0) * NormedSpace.exp ((-φ) • K0)) * rotMat φ := by simp [G, mul_assoc]
    _ = rotMat φ := by rw [hmul1, one_mul]

private noncomputable def rotGL (φ : ℝ) : GLR 2 :=
  Matrix.GeneralLinearGroup.mk'' (rotMat φ) (by rw [rotMat_det]; exact isUnit_one)

private theorem rotGL_orth (φ : ℝ) : (rotGL φ).1 * (rotGL φ).1ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotGL, rotMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq φ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq φ

private theorem rotGL_add (φ₁ φ₂ : ℝ) : rotGL (φ₁ + φ₂) = rotGL φ₁ * rotGL φ₂ :=
  Units.ext (rotMat_add φ₁ φ₂)

private theorem hasDerivAt_rotGL_smooth {v : H2} (hv : IsSmoothVector rep0 v) (φ : ℝ) :
    HasDerivAt (fun s : ℝ => actGL (rotGL s) v) (actGL (rotGL φ) (lieAct rep0 K0 v)) φ := by
  have h0 : HasDerivAt (fun t : ℝ => actGL (rotGL t) v) (lieAct rep0 K0 v) 0 := by
    rcases hv with ⟨Φ, hΦ, eΦ⟩
    have hrot_cd : ContDiff ℝ (⊤ : ℕ∞) rotMat := by
      have heq : rotMat = fun t => Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • K0 := by
        ext t i j; fin_cases i <;> fin_cases j <;> simp [rotMat, K0]
      rw [heq]
      exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
    have hopen : IsOpen {M : Matrix (Fin 2) (Fin 2) ℝ | IsUnit M.det} := by
      have : {M : Matrix (Fin 2) (Fin 2) ℝ | IsUnit M.det} = {M | M.det ≠ 0} := by
        ext M; exact isUnit_iff_ne_zero
      rw [this]; exact isOpen_ne.preimage (Continuous.matrix_det continuous_id)
    have hdiff : DifferentiableAt ℝ (fun t : ℝ => Φ (rotMat t)) 0 :=
      ((hΦ.differentiableOn (by simp) (rotMat 0) (by change IsUnit (rotMat 0).det; rw [rotMat_det]; exact isUnit_one)).differentiableAt
        (hopen.mem_nhds (by change IsUnit (rotMat 0).det; rw [rotMat_det]; exact isUnit_one))).comp 0
        (hrot_cd.differentiable (by simp)).differentiableAt
    have heq : (fun t : ℝ => Φ (rotMat t)) = fun t : ℝ => actGL (rotGL t) v :=
      funext fun t => eΦ (rotGL t)
    rw [heq] at hdiff
    have hlie : lieAct rep0 K0 v = deriv (fun t : ℝ => actGL (rotGL t) v) 0 := by
      unfold lieAct; congr 1; ext t
      have hu : IsUnit (NormedSpace.exp (t • K0)).det := by
        rw [exp_smul_K0, rotMat_det]; exact isUnit_one
      rw [dif_pos hu]; simp [rep0, rotGL, exp_smul_K0]
    rw [hlie]; exact hdiff.hasDerivAt
  let L : H2 →L[ℝ] H2 := (actGL (rotGL φ)).toLinearMap.restrictScalars ℝ |>.mkContinuous 1
    fun w => by simp
  have hsubd : HasDerivAt (fun s : ℝ => s - φ) 1 φ := by simpa using (hasDerivAt_id φ).sub_const φ
  have h0' : HasDerivAt (fun t : ℝ => actGL (rotGL t) v) (lieAct rep0 K0 v) (φ - φ) := by
    simpa using h0
  have h0c : HasDerivAt (fun s : ℝ => actGL (rotGL (s - φ)) v) (lieAct rep0 K0 v) φ := by
    have hf1 : HasFDerivAt (fun t : ℝ => actGL (rotGL t) v)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (lieAct rep0 K0 v)) (φ - φ) := h0'.hasFDerivAt
    have hf2 : HasFDerivAt (fun s : ℝ => s - φ) (ContinuousLinearMap.id ℝ ℝ) φ :=
      (hasFDerivAt_id φ).sub_const φ
    simpa [Function.comp_def] using
      (HasFDerivAt.comp (g := fun t : ℝ => actGL (rotGL t) v) (f := fun s : ℝ => s - φ) φ hf1 hf2).hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => L (actGL (rotGL (s - φ)) v)) (L (lieAct rep0 K0 v)) φ := by
    simpa [Function.comp_def] using (L.hasFDerivAt.comp φ h0c.hasFDerivAt).hasDerivAt
  have hfeq : (fun s : ℝ => actGL (rotGL s) v) = fun s : ℝ => L (actGL (rotGL (s - φ)) v) := by
    ext1 s; change actGL (rotGL s) v = actGL (rotGL φ) (actGL (rotGL (s - φ)) v)
    have : actGL (rotGL (φ + (s - φ))) v = actGL (rotGL φ) (actGL (rotGL (s - φ)) v) := by
      rw [rotGL_add, actGL_mul]; rfl
    simpa using this
  rwa [← hfeq] at hcomp

private noncomputable def toCirc (v : H2) (θ : ℝ) : ℂ :=
  ((|Real.cos θ|⁻¹ : ℝ) : ℂ) * (v : ℝ → ℂ) (Real.tan θ)

private theorem toCirc_periodic (v : H2) (θ : ℝ) : toCirc v (θ + Real.pi) = toCirc v θ := by
  simp [toCirc, Real.cos_add_pi, Real.tan_add_pi]

private theorem map_tan_Ioo :
    Measure.map Real.tan (volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))) =
      volume.withDensity (fun t => ENNReal.ofReal ((1 + t ^ 2)⁻¹)) := by
  have hm_tan : Measurable Real.tan := (show Measurable Real.tan from (funext Real.tan_eq_sin_div_cos) ▸ Real.measurable_sin.div Real.measurable_cos)
  ext s hs
  rw [Measure.map_apply hm_tan hs, Measure.restrict_apply (hm_tan hs),
    withDensity_apply _ hs]
  have himg : Real.arctan '' s = Real.tan ⁻¹' s ∩ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    ext θ; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by change Real.tan (Real.arctan t) ∈ s; rwa [Real.tan_arctan],
        Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
    · rintro ⟨hsθ, h1, h2⟩
      exact ⟨Real.tan θ, hsθ, Real.arctan_tan h1 h2⟩
  have hsub : ∀ t ∈ s, HasDerivWithinAt Real.arctan ((1 + t ^ 2)⁻¹) s t :=
    fun t _ => (by simpa only [one_div] using (Real.hasDerivAt_arctan t).hasDerivWithinAt)
  have := lintegral_image_eq_lintegral_abs_deriv_mul hs hsub
    Real.arctan_injective.injOn (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, MeasureTheory.setLIntegral_one, himg] at this
  rw [this]; refine setLIntegral_congr_fun hs fun t _ => by
    rw [abs_of_pos (by positivity)]

private theorem toCirc_sq_integrable (v : H2) :
    IntegrableOn (fun θ => ‖toCirc v θ‖ ^ 2) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) volume ∧
    ∫ θ in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ‖toCirc v θ‖ ^ 2 = ‖v‖ ^ 2 := by
  let F : ℝ → ℝ := fun t => (1 + t ^ 2) * ‖(v : ℝ → ℂ) t‖ ^ 2
  let ν := volume.withDensity (fun t : ℝ => ENNReal.ofReal ((1 + t ^ 2)⁻¹))
  have hm_dens : Measurable (fun t : ℝ => ENNReal.ofReal ((1 + t ^ 2)⁻¹)) := by fun_prop
  have hFi : Integrable F ν := by
    rw [integrable_withDensity_iff hm_dens (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (Lp.memLp v).integrable_norm_pow (by norm_num) |>.congr (Eventually.of_forall fun t => ?_)
    simp only [F, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + t ^ 2)⁻¹)]
    field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]
  have hFmap : Integrable F (Measure.map Real.tan
      (volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))) := by rwa [map_tan_Ioo]
  have hcomp := (integrable_map_measure hFmap.1 (show Measurable Real.tan from (funext Real.tan_eq_sin_div_cos) ▸ Real.measurable_sin.div Real.measurable_cos).aemeasurable).mp hFmap
  have hcongr : ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ‖toCirc v θ‖ ^ 2 = F (Real.tan θ) :=
    fun θ hθ => by
      have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
      simp only [toCirc, F, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
        mul_pow, inv_pow, sq_abs, Real.tan_eq_sin_div_cos]
      congr 1; field_simp [hc]; exact (Real.cos_sq_add_sin_sq θ).symm
  have hint : IntegrableOn (fun θ => ‖toCirc v θ‖ ^ 2)
      (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) volume :=
    IntegrableOn.congr_fun hcomp (fun θ hθ => (hcongr θ hθ).symm) measurableSet_Ioo
  refine ⟨hint, ?_⟩
  calc ∫ θ in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ‖toCirc v θ‖ ^ 2
      = ∫ θ in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), F (Real.tan θ) :=
        setIntegral_congr_fun measurableSet_Ioo hcongr
    _ = ∫ t, F t ∂ν := by
        dsimp only [ν]; rw [← map_tan_Ioo, integral_map
          (show Measurable Real.tan from (funext Real.tan_eq_sin_div_cos) ▸ Real.measurable_sin.div Real.measurable_cos).aemeasurable hFmap.1]
    _ = ∫ t : ℝ, ‖(v : ℝ → ℂ) t‖ ^ 2 := by
        rw [integral_withDensity_eq_integral_toReal_smul₀ hm_dens.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [F, smul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 + t ^ 2)⁻¹)]
        field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]
    _ = ‖v‖ ^ 2 := (h2_norm_sq v).symm

private theorem toCirc_integrable_period (v : H2) (a : ℝ) :
    IntegrableOn (toCirc v) (Set.Ioc a (a + Real.pi)) volume ∧
    ∫ θ in Set.Ioc a (a + Real.pi), ‖toCirc v θ‖ ≤ Real.sqrt Real.pi * ‖v‖ := by
  have haesm_Ioo : AEStronglyMeasurable (toCirc v)
      (volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))) := by
    have hqmp : Measure.QuasiMeasurePreserving Real.tan
        (volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))) volume := by
      refine ⟨(show Measurable Real.tan from (funext Real.tan_eq_sin_div_cos) ▸ Real.measurable_sin.div Real.measurable_cos), Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
      rw [map_tan_Ioo, withDensity_apply _ hs, Measure.restrict_eq_zero.mpr hs0, lintegral_zero_measure]
    exact (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_cos.abs.measurable.inv)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving hqmp)
  have hint_Ioc0 : IntegrableOn (toCirc v) (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) volume ∧
      ∫ θ in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), ‖toCirc v θ‖ ≤ Real.sqrt Real.pi * ‖v‖ := by
    have hsq := toCirc_sq_integrable v
    have hmem2 : MemLp (toCirc v) 2 (volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))) :=
      (memLp_two_iff_integrable_sq_norm haesm_Ioo).mpr hsq.1
    have hmem1 : MemLp (toCirc v) 1 (volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))) :=
      hmem2.mono_exponent (by norm_num)
    have hint0 : IntegrableOn (toCirc v) (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) volume :=
      IntegrableOn.congr_set_ae (memLp_one_iff_integrable.mp hmem1) Ioo_ae_eq_Ioc.symm
    refine ⟨hint0, ?_⟩
    rw [← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioo]
    -- Cauchy-Schwarz via `MemLp.eLpNorm_le_eLpNorm_mul_rpow_measure_univ` or `2ab ≤ a² + b²`:
    by_cases hv : ‖v‖ = 0
    · have h0 : ∫ θ in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ‖toCirc v θ‖ ^ 2 = 0 := by
        simp [hsq.2, hv]
      have hae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))),
          ‖toCirc v θ‖ = 0 := by
        filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun _ => sq_nonneg _) hsq.1).mp h0] with θ hθ
          using sq_eq_zero_iff.mp hθ
      rw [hv, mul_zero, integral_congr_ae hae]; simp
    · have hvp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      let c : ℝ := ‖v‖ / Real.sqrt Real.pi
      have hcp : 0 < c := by positivity
      have hineq : ∀ θ, ‖toCirc v θ‖ ≤ ‖toCirc v θ‖ ^ 2 / (2 * c) + c / 2 := fun θ => by
        have : 0 ≤ (‖toCirc v θ‖ - c) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by positivity)
        have heq : ‖toCirc v θ‖ ^ 2 / (2 * c) + c / 2 - ‖toCirc v θ‖ =
            (‖toCirc v θ‖ - c) ^ 2 / (2 * c) := by field_simp [hcp.ne']; ring
        linarith
      calc ∫ θ in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ‖toCirc v θ‖
          ≤ ∫ θ in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), (‖toCirc v θ‖ ^ 2 / (2 * c) + c / 2) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              ((hsq.1.div_const _).add (integrableOn_const (hs := measure_Ioo_lt_top.ne)))
              (Eventually.of_forall hineq)
        _ = ‖v‖ ^ 2 / (2 * c) + Real.pi * (c / 2) := by
            rw [integral_add (hsq.1.div_const _) (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
              integral_div, hsq.2, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),
              show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, smul_eq_mul]
        _ = Real.sqrt Real.pi * ‖v‖ := by
            dsimp [c]; have hpi := Real.pi_pos
            have hs : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
            field_simp [hvp.ne', (Real.sqrt_pos.mpr hpi).ne']; nlinarith
  have hper : Function.Periodic (toCirc v) Real.pi := toCirc_periodic v
  have hint_all : ∀ k : ℤ, IntegrableOn (toCirc v)
      (Set.Ioc (-(Real.pi / 2) + k * Real.pi) (Real.pi / 2 + k * Real.pi)) volume := fun k => by
    have hmp := ((measurePreserving_add_right volume ((k : ℝ) * Real.pi)).integrable_comp_emb
      (MeasurableEquiv.addRight _).measurableEmbedding
      (g := Set.indicator (Set.Ioc (-(Real.pi / 2) + (k : ℝ) * Real.pi)
        (Real.pi / 2 + (k : ℝ) * Real.pi)) (toCirc v))).mp
    refine (integrable_indicator_iff measurableSet_Ioc).mp (hmp ?_)
    refine (integrable_indicator_iff measurableSet_Ioc |>.mpr hint_Ioc0.1).congr
      (Eventually.of_forall fun θ => ?_)
    by_cases hθ : θ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)
    · have hθ' : θ + k * Real.pi ∈
          Set.Ioc (-(Real.pi / 2) + k * Real.pi) (Real.pi / 2 + k * Real.pi) :=
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      simp only [Function.comp_apply, Set.indicator_of_mem hθ, Set.indicator_of_mem hθ']
      exact ((hper.int_mul k) θ).symm
    · have hθ' : θ + k * Real.pi ∉
          Set.Ioc (-(Real.pi / 2) + k * Real.pi) (Real.pi / 2 + k * Real.pi) :=
        fun h => hθ ⟨by linarith [h.1], by linarith [h.2]⟩
      simp only [Function.comp_apply, Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ']
  have hint_ab : ∀ p q : ℝ, IntegrableOn (toCirc v) (Set.Ioc p q) volume := fun p q => by
    by_cases hpq : p ≤ q
    · obtain ⟨N, hN⟩ := exists_nat_gt (max (|p| / Real.pi + 1) (|q| / Real.pi + 1))
      have hcov : Set.Ioc p q ⊆ ⋃ k ∈ Finset.Icc (-(N : ℤ)) N,
          Set.Ioc (-(Real.pi / 2) + (k : ℝ) * Real.pi) (Real.pi / 2 + (k : ℝ) * Real.pi) := by
        intro θ hθ
        let k : ℤ := ⌈θ / Real.pi - 1 / 2⌉
        refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ?_, ?_⟩
        · have hpi := Real.pi_pos
          have habs : |θ| ≤ max |p| |q| := by
            rw [abs_le]; constructor
            · linarith [neg_abs_le p, hθ.1, le_max_left |p| |q|]
            · linarith [le_abs_self q, hθ.2, le_max_right |p| |q|]
          have hdiv : |θ| / Real.pi + 1 < (N : ℝ) := by
            have hd1 : |θ| / Real.pi ≤ max |p| |q| / Real.pi := div_le_div_of_nonneg_right habs hpi.le
            rcases max_choice |p| |q| with h | h
            · rw [h] at hd1; linarith [lt_of_le_of_lt (le_max_left (|p| / Real.pi + 1) (|q| / Real.pi + 1)) hN]
            · rw [h] at hd1; linarith [lt_of_le_of_lt (le_max_right (|p| / Real.pi + 1) (|q| / Real.pi + 1)) hN]
          have h1 : (k : ℝ) < θ / Real.pi - 1 / 2 + 1 := Int.ceil_lt_add_one (θ / Real.pi - 1 / 2)
          have h2 : θ / Real.pi - 1 / 2 ≤ (k : ℝ) := Int.le_ceil (θ / Real.pi - 1 / 2)
          have hθ1 : -(|θ| / Real.pi) ≤ θ / Real.pi := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le θ) hpi.le
          have hθ2 : θ / Real.pi ≤ |θ| / Real.pi := div_le_div_of_nonneg_right (le_abs_self θ) hpi.le
          constructor
          · exact_mod_cast (show (-(N : ℤ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
          · exact_mod_cast (show (k : ℝ) ≤ ((N : ℤ) : ℝ) by push_cast; linarith)
        · have h1 : (k : ℝ) < θ / Real.pi - 1 / 2 + 1 := Int.ceil_lt_add_one _
          have h2 : θ / Real.pi - 1 / 2 ≤ (k : ℝ) := Int.le_ceil _
          have hpi := Real.pi_pos
          have m1 := mul_lt_mul_of_pos_right h1 hpi
          have m2 := mul_le_mul_of_nonneg_right h2 hpi.le
          rw [add_mul, one_mul] at m1; rw [sub_mul, div_mul_cancel₀ _ hpi.ne', show (1 : ℝ) / 2 * Real.pi = Real.pi / 2 by ring] at m1 m2
          exact ⟨by linarith, by linarith⟩
      exact (integrableOn_finset_iUnion.mpr fun k _ => hint_all k).mono_set hcov
    · rw [Set.Ioc_eq_empty (show ¬ p < q from fun h => hpq h.le)]; exact integrableOn_empty
  refine ⟨hint_ab a (a + Real.pi), ?_⟩
  have heq : ∫ θ in a..(a + Real.pi), ‖toCirc v θ‖ =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), ‖toCirc v θ‖ := by
    simpa [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] using
      (show Function.Periodic (fun θ => ‖toCirc v θ‖) Real.pi from fun θ => congr_arg norm (hper θ)).intervalIntegral_add_eq
        a (-(Real.pi / 2))
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), heq,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact hint_Ioc0.2

private theorem toCirc_rotGL (φ : ℝ) (v : H2) :
    toCirc (actGL (rotGL φ) v) =ᵐ[volume] fun θ => toCirc v (θ + φ) := by
  have hqmp : Measure.QuasiMeasurePreserving Real.tan
      (volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))) volume := by
    refine ⟨(show Measurable Real.tan from (funext Real.tan_eq_sin_div_cos) ▸ Real.measurable_sin.div Real.measurable_cos), Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
    rw [map_tan_Ioo, withDensity_apply _ hs, Measure.restrict_eq_zero.mpr hs0, lintegral_zero_measure]
  have hIoo : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))),
      toCirc (actGL (rotGL φ) v) θ = toCirc v (θ + φ) := by
    have hne : ∀ᵐ θ : ℝ, Real.cos (θ + φ) ≠ 0 := by
      have hcnt : ({θ : ℝ | Real.cos (θ + φ) = 0}).Countable := by
        refine (Set.countable_range fun k : ℤ => (2 * (k : ℝ) + 1) * Real.pi / 2 - φ).mono ?_
        intro θ hθ; rcases Real.cos_eq_zero_iff.mp hθ with ⟨k, hk⟩; exact ⟨k, by linarith⟩
      rw [ae_iff]; simpa only [not_not] using hcnt.measure_zero volume
    filter_upwards [hqmp.ae_eq_comp (actGL_coeFn (rotGL φ) v),
      ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with θ h1 hθ hcφ
    have h1' : (actGL (rotGL φ) v : ℝ → ℂ) (Real.tan θ) = rawAct (rotGL φ) v (Real.tan θ) := h1
    have hcθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    rw [toCirc, h1', rawAct, toCirc]
    have hdet : (rotGL φ).1.det = 1 := rotMat_det φ
    have r00 : (rotGL φ).1 0 0 = Real.cos φ := rfl
    have r01 : (rotGL φ).1 0 1 = Real.sin φ := rfl
    have r10 : (rotGL φ).1 1 0 = -Real.sin φ := rfl
    have r11 : (rotGL φ).1 1 1 = Real.cos φ := rfl
    have hden : (rotGL φ).1 0 0 + (rotGL φ).1 1 0 * Real.tan θ =
        Real.cos (θ + φ) / Real.cos θ := by
      rw [r00, r10, Real.tan_eq_sin_div_cos, Real.cos_add]; field_simp [hcθ.ne']; ring
    have hmob : mob (rotGL φ) (Real.tan θ) = Real.tan (θ + φ) := by
      rw [mob, hden, r01, r11, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_add]
      field_simp [hcθ.ne', hcφ]; ring
    rw [hdet, hden, hmob, abs_one, Real.sqrt_one, abs_div, abs_of_pos hcθ, ← mul_assoc]
    congr 1; norm_cast; field_simp [hcθ.ne', abs_ne_zero.mpr hcφ]
  have hper1 : Function.Periodic (toCirc (actGL (rotGL φ) v)) Real.pi := toCirc_periodic _
  have hper2 : Function.Periodic (fun θ => toCirc v (θ + φ)) Real.pi := fun θ => by
    simpa [add_right_comm] using toCirc_periodic v (θ + φ)
  have hbad0 : volume ({θ | toCirc (actGL (rotGL φ) v) θ ≠ toCirc v (θ + φ)} ∩
      Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) = 0 := by
    have : volume ({θ | toCirc (actGL (rotGL φ) v) θ ≠ toCirc v (θ + φ)} ∩
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Ioo]; exact ae_iff.mp hIoo
    refine measure_mono_null (s := _ ∩ Set.Ioc _ _)
      (t := (_ ∩ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∪ {Real.pi / 2}) (fun θ ⟨h1, h2⟩ => ?_)
      (measure_union_null this Real.volume_singleton)
    rcases lt_or_eq_of_le h2.2 with hlt | rfl
    · exact Or.inl ⟨h1, h2.1, hlt⟩
    · exact Or.inr rfl
  change ∀ᵐ θ : ℝ, _; rw [ae_iff]
  have hcov : {θ | toCirc (actGL (rotGL φ) v) θ ≠ toCirc v (θ + φ)} ⊆
      ⋃ k : ℤ, (fun θ => θ + (k : ℝ) * Real.pi) ''
        ({θ | toCirc (actGL (rotGL φ) v) θ ≠ toCirc v (θ + φ)} ∩
          Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) := fun θ hθ => by
    let k : ℤ := ⌈θ / Real.pi - 1 / 2⌉
    refine Set.mem_iUnion.mpr ⟨k, θ - k * Real.pi, ⟨?_, ?_⟩, by ring⟩
    · intro heq
      have h1 := (hper1.int_mul k) (θ - k * Real.pi)
      have h2 := (hper2.int_mul k) (θ - k * Real.pi)
      simp only [sub_add_cancel] at h1 h2
      exact hθ (h1.trans (heq.trans h2.symm))
    · have h1 : (k : ℝ) < θ / Real.pi - 1 / 2 + 1 := Int.ceil_lt_add_one _
      have h2 : θ / Real.pi - 1 / 2 ≤ (k : ℝ) := Int.le_ceil _
      have hpi := Real.pi_pos
      have m1 := mul_lt_mul_of_pos_right h1 hpi
      have m2 := mul_le_mul_of_nonneg_right h2 hpi.le
      rw [add_mul, one_mul] at m1; rw [sub_mul, div_mul_cancel₀ _ hpi.ne', show (1 : ℝ) / 2 * Real.pi = Real.pi / 2 by ring] at m1 m2
      exact ⟨by linarith, by linarith⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k => ?_)
  have himg : ∀ A : Set ℝ, (fun θ : ℝ => θ + (k : ℝ) * Real.pi) '' A =
        (fun θ : ℝ => θ + -((k : ℝ) * Real.pi)) ⁻¹' A := fun A => by
        ext x; exact ⟨fun ⟨y, hy, e⟩ => by simpa [← e] using hy,
          fun hx => ⟨x + -((k : ℝ) * Real.pi), hx, by ring⟩⟩
  rw [himg, measure_preimage_add_right]; exact hbad0

private theorem toCirc_intervalIntegrable (w : H2) (a b : ℝ) :
    IntervalIntegrable (toCirc w) volume a b := by
  rw [intervalIntegrable_iff]
  obtain ⟨N, hN⟩ := exists_nat_gt ((max a b - min a b) / Real.pi + 1)
  have hun : IntegrableOn (toCirc w) (⋃ j ∈ Finset.range N,
      Set.Ioc (min a b + (j : ℝ) * Real.pi) (min a b + (j : ℝ) * Real.pi + Real.pi)) volume :=
    integrableOn_finset_iUnion.mpr fun j _ => (toCirc_integrable_period w _).1
  refine hun.mono_set fun θ hθ => ?_
  have hpi := Real.pi_pos
  have hnn : 0 ≤ θ - min a b := sub_nonneg.mpr hθ.1.le
  set j : ℕ := ⌊(θ - min a b) / Real.pi⌋₊ with hjdef
  have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hnn hpi.le)) hpi.le
  have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((θ - min a b) / Real.pi)) hpi
  rw [div_mul_cancel₀ _ hpi.ne', ← hjdef] at h1 h2
  have hjN : j < N := by
    have : (j : ℝ) < N := by
      have hle : (θ - min a b) / Real.pi ≤ (max a b - min a b) / Real.pi :=
        div_le_div_of_nonneg_right (by linarith [hθ.2]) hpi.le
      have hfl : (j : ℝ) ≤ (θ - min a b) / Real.pi := Nat.floor_le (div_nonneg hnn hpi.le)
      linarith
    exact_mod_cast this
  rcases eq_or_lt_of_le h1 with heq | hlt
  · rcases j with _ | m
    · simp at heq; linarith [hθ.1]
    · refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
      have heq' : ((m : ℝ) + 1) * Real.pi = θ - min a b := by exact_mod_cast heq
      exact ⟨by linarith, by linarith⟩
  · exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hjN, by linarith [hlt], by linarith [h2, add_one_mul (j : ℝ) Real.pi]⟩

private theorem toCirc_ftc_ae {v : H2} (hv : IsSmoothVector rep0 v) (h : ℝ) :
    ∀ᵐ θ : ℝ, toCirc v (θ + h) - toCirc v θ = ∫ r in θ..(θ + h), toCirc (lieAct rep0 K0 v) r := by
  let w : H2 := lieAct rep0 K0 v
  have hwin : ∀ a b : ℝ, IntervalIntegrable (toCirc w) volume a b := toCirc_intervalIntegrable w
  have hint_set : ∀ E : Set ℝ, MeasurableSet E → E ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      ∫ θ in E, (toCirc v (θ + h) - toCirc v θ) =
        ∫ θ in E, ∫ r in θ..(θ + h), toCirc w r := fun E hEm hEsub => by
    let gFun : ℝ → ℂ := fun t =>
      Set.indicator (Real.arctan ⁻¹' E) f0Fun t
    have hgm : MemLp gFun 2 volume := memLp_f0Fun.indicator (Real.continuous_arctan.measurable hEm)
    let gLp : H2 := hgm.toLp gFun
    have hinner : ∀ u : H2, inner ℂ gLp u = ∫ θ in E, toCirc u θ := fun u => by
      let ν := volume.withDensity (fun t : ℝ => ENNReal.ofReal ((1 + t ^ 2)⁻¹))
      have hm_d : Measurable (fun t : ℝ => ENNReal.ofReal ((1 + t ^ 2)⁻¹)) := by fun_prop
      let H : ℝ → ℂ := Set.indicator (Real.arctan ⁻¹' E)
        (fun t => ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) * (u : ℝ → ℂ) t)
      have hHmap : AEStronglyMeasurable H
          (Measure.map Real.tan (volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))) := by
        rw [map_tan_Ioo]
        have : AEStronglyMeasurable H volume :=
          ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop))).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable u)).indicator (Real.continuous_arctan.measurable hEm)
        exact this.mono_ac (withDensity_absolutelyContinuous _ _)
      calc inner ℂ gLp u
          = ∫ t : ℝ, ((1 + t ^ 2)⁻¹ : ℝ) • H t := by
            rw [L2.inner_def]; refine integral_congr_ae (hgm.coeFn_toLp.mono fun t ht => ?_)
            dsimp only [gLp, gFun, H, f0Fun]; rw [ht]
            by_cases he : t ∈ Real.arctan ⁻¹' E
            · have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
              have hsc : (Real.sqrt (1 + t ^ 2))⁻¹ = (1 + t ^ 2)⁻¹ * Real.sqrt (1 + t ^ 2) := by
                rw [inv_mul_eq_div, inv_eq_one_div, eq_comm,
                  div_eq_div_iff (by positivity) hs.ne', one_mul,
                  Real.mul_self_sqrt (by positivity)]
              have hg' : gFun t = (((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ) := by
                simp only [gFun, Set.indicator_of_mem he, f0Fun]
              simp only [Set.indicator_of_mem he, RCLike.inner_apply, hg', hsc,
                Complex.ofReal_mul, map_mul, Complex.conj_ofReal, Complex.real_smul]; ring
            · simp [gFun, Set.indicator_of_notMem he]
        _ = ∫ t, H t ∂ν := by
            symm
            refine (integral_withDensity_eq_integral_toReal_smul₀ hm_d.aemeasurable
              (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) H).trans
              (integral_congr_ae (Eventually.of_forall fun t => ?_))
            dsimp only; rw [ENNReal.toReal_ofReal (by positivity)]
        _ = ∫ θ in Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), H (Real.tan θ) := by
            dsimp only [ν]
            rw [← map_tan_Ioo, integral_map (show Measurable Real.tan from
              (funext Real.tan_eq_sin_div_cos) ▸ Real.measurable_sin.div Real.measurable_cos).aemeasurable hHmap]
        _ = ∫ θ in E, toCirc u θ := by
            rw [← Set.inter_eq_self_of_subset_right hEsub, ← setIntegral_indicator hEm]
            refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
            have hmem : Real.tan θ ∈ Real.arctan ⁻¹' E ↔ θ ∈ E := by
              change Real.arctan (Real.tan θ) ∈ E ↔ θ ∈ E; rw [Real.arctan_tan hθ.1 hθ.2]
            by_cases he : θ ∈ E
            · simp only [H, Set.indicator_of_mem (hmem.mpr he), Set.indicator_of_mem he, toCirc]
              congr 2
              have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
              have htan : 1 + Real.tan θ ^ 2 = (Real.cos θ ^ 2)⁻¹ := by
                rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hc.ne'),
                  Real.cos_sq_add_sin_sq, one_div]
              rw [htan, Real.sqrt_inv, Real.sqrt_sq_eq_abs]
            · simp [H, Set.indicator_of_notMem (mt hmem.mp he), Set.indicator_of_notMem he]
    have hζ : ∀ s : ℝ, HasDerivAt (fun r => inner ℂ gLp (actGL (rotGL r) v))
        (inner ℂ gLp (actGL (rotGL s) w)) s := fun s => by
      let L : H2 →L[ℝ] ℂ := (innerSL ℂ gLp).restrictScalars ℝ
      simpa [L, Function.comp_def] using
        (L.hasFDerivAt.comp s (hasDerivAt_rotGL_smooth hv s).hasFDerivAt).hasDerivAt
    have hrot_cont : Continuous rotGL :=
      (Units.isEmbedding_embedProduct (M := Matrix (Fin 2) (Fin 2) ℝ)).isInducing.continuous_iff.mpr (by
        have hrc : Continuous rotMat := continuous_matrix fun i j => by
          fin_cases i <;> fin_cases j <;> dsimp [rotMat] <;> fun_prop
        have hinv : ∀ s, (rotGL s)⁻¹ = rotGL (-s) := fun s => mul_eq_one_iff_inv_eq.mp (by
          rw [← rotGL_add, add_neg_cancel]
          exact Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [rotGL, rotMat]))
        refine hrc.prodMk (by
          change Continuous fun s => MulOpposite.op ((rotGL s)⁻¹.1 : Matrix (Fin 2) (Fin 2) ℝ)
          simp_rw [hinv]; exact MulOpposite.continuous_op.comp (hrc.comp continuous_neg)))
    have hζc : Continuous (fun s : ℝ => inner ℂ gLp (actGL (rotGL s) w)) :=
      continuous_const.inner ((actGL_continuous_orbit w).comp hrot_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hζ s) (hζc.intervalIntegrable 0 h)
    have hrot0 : rotGL 0 = 1 :=
      Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [rotGL, rotMat])
    rw [hrot0, actGL_one, LinearIsometry.id_apply] at hftc
    have hlhs : inner ℂ gLp (actGL (rotGL h) v) - inner ℂ gLp v =
        ∫ θ in E, (toCirc v (θ + h) - toCirc v θ) := by
      rw [hinner, hinner, setIntegral_congr_ae hEm ((toCirc_rotGL h v).mono fun θ hθ _ => hθ),
        ← integral_sub ?_
          ((toCirc_integrable_period v (-(Real.pi / 2))).1.mono_set
            (hEsub.trans fun θ hθ => ⟨hθ.1, by linarith [hθ.2]⟩))]
      have h1 : IntegrableOn (toCirc (actGL (rotGL h) v)) E volume :=
        (toCirc_integrable_period (actGL (rotGL h) v) (-(Real.pi / 2))).1.mono_set
          (hEsub.trans fun θ hθ => ⟨hθ.1, by linarith [hθ.2]⟩)
      exact h1.congr ((toCirc_rotGL h v).restrict)
    rw [← hlhs, ← hftc]
    have hrhs : ∀ s : ℝ, inner ℂ gLp (actGL (rotGL s) w) = ∫ θ in E, toCirc w (θ + s) := fun s => by
      rw [hinner]; exact setIntegral_congr_ae hEm ((toCirc_rotGL s w).mono fun θ hθ _ => hθ)
    simp_rw [hrhs]
    -- Swap integral over s ∈ (0)..h and θ ∈ E
    have hswap : ∀ a b : ℝ, a ≤ b →
        ∫ s in Set.Ioc a b, ∫ θ in E, toCirc w (θ + s) =
          ∫ θ in E, ∫ s in Set.Ioc a b, toCirc w (θ + s) := fun a b hab => by
      refine integral_integral_swap ?_
      have hbig : IntegrableOn (toCirc w)
          (Set.Ioc (-(Real.pi / 2) + a) (Real.pi / 2 + b)) volume :=
        intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos]) |>.mp (hwin _ _)
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => toCirc w (p.2 + p.1))
          ((volume.restrict (Set.Ioc a b)).prod (volume.restrict E)) := by
        have hq : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => p.2 + p.1)
            ((volume.restrict (Set.Ioc a b)).prod (volume.restrict E))
            (volume.restrict (Set.Ioc (-(Real.pi / 2) + a) (Real.pi / 2 + b))) := by
          refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun S hS hS0 => ?_⟩
          rw [Measure.map_apply (by fun_prop) hS, Measure.prod_apply ((by fun_prop : Measurable _) hS)]
          have hm_sec : Measurable (fun s : ℝ => (volume.restrict E) (Prod.mk s ⁻¹' ((fun p : ℝ × ℝ => p.2 + p.1) ⁻¹' S))) :=
            measurable_measure_prodMk_left ((by fun_prop : Measurable fun p : ℝ × ℝ => p.2 + p.1) hS)
          refine (lintegral_eq_zero_iff hm_sec).mpr ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_)
          have hsubS : {θ ∈ E | θ + s ∈ S} ⊆ (fun θ => θ + s) ⁻¹'
              (S ∩ Set.Ioc (-(Real.pi / 2) + a) (Real.pi / 2 + b)) := fun θ ⟨hθE, hθS⟩ =>
            ⟨hθS, by linarith [(hEsub hθE).1, hs.1], by linarith [(hEsub hθE).2, hs.2]⟩
          change (volume.restrict E) ((fun θ : ℝ => θ + s) ⁻¹' S) = 0
          rw [Measure.restrict_apply ((measurable_add_const s) hS)]
          refine measure_mono_null (fun θ ⟨h1, h2⟩ => hsubS ⟨h2, h1⟩) ?_
          rw [measure_preimage_add_right]
          rwa [← Measure.restrict_apply hS]
        exact hbig.1.comp_quasiMeasurePreserving hq
      refine integrable_prod_iff hmeas |>.mpr ⟨Eventually.of_forall fun s => ?_, ?_⟩
      · have hi : IntegrableOn (toCirc w) (Set.Ioc (-(Real.pi / 2) + s) (Real.pi / 2 + s)) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp
            (hwin (-(Real.pi / 2) + s) (Real.pi / 2 + s))
        have htr := ((measurePreserving_add_right volume s).integrable_comp_emb
          (MeasurableEquiv.addRight s).measurableEmbedding
          (g := Set.indicator (Set.Ioo (-(Real.pi / 2) + s) (Real.pi / 2 + s)) (toCirc w))).mpr
          ((integrable_indicator_iff measurableSet_Ioo).mpr (hi.mono_set Set.Ioo_subset_Ioc_self))
        have h1 : IntegrableOn (fun θ => toCirc w (θ + s))
            (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) volume := by
          refine (integrable_indicator_iff measurableSet_Ioo).mp (htr.congr (Eventually.of_forall fun θ => ?_))
          by_cases hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
          · have hθ' : θ + s ∈ Set.Ioo (-(Real.pi / 2) + s) (Real.pi / 2 + s) :=
              ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
            simp only [Function.comp_apply, Set.indicator_of_mem hθ, Set.indicator_of_mem hθ']
          · have hθ' : θ + s ∉ Set.Ioo (-(Real.pi / 2) + s) (Real.pi / 2 + s) :=
              fun hh => hθ ⟨by linarith [hh.1], by linarith [hh.2]⟩
            simp only [Function.comp_apply, Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ']
        exact h1.mono_set hEsub
      · have hbound : ∀ s ∈ Set.Ioc a b,
            ∫ θ in E, ‖toCirc w (θ + s)‖ ≤ Real.sqrt Real.pi * ‖w‖ := fun s _ => by
          calc ∫ θ in E, ‖toCirc w (θ + s)‖
              ≤ ∫ θ in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), ‖toCirc w (θ + s)‖ := by
                refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ => norm_nonneg _)
                  (hEsub.trans Set.Ioo_subset_Ioc_self).eventuallyLE
                have hi := (toCirc_integrable_period w (-(Real.pi / 2) + s)).1.norm
                rw [show -(Real.pi / 2) + s + Real.pi = Real.pi / 2 + s by ring] at hi
                have := ((measurePreserving_add_right volume s).integrable_comp_emb (MeasurableEquiv.addRight s).measurableEmbedding (g := Set.indicator
                  (Set.Ioc (-(Real.pi / 2) + s) (Real.pi / 2 + s)) (fun θ => ‖toCirc w θ‖))).mpr
                  ((integrable_indicator_iff measurableSet_Ioc).mpr hi)
                exact (integrable_indicator_iff measurableSet_Ioc).mp (this.congr
                  (Eventually.of_forall fun θ => by
                    by_cases hθ : θ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)
                    · have hθ' : θ + s ∈ Set.Ioc (-(Real.pi / 2) + s) (Real.pi / 2 + s) :=
                        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
                      simp only [Function.comp_apply, Set.indicator_of_mem hθ, Set.indicator_of_mem hθ']
                    · have hθ' : θ + s ∉ Set.Ioc (-(Real.pi / 2) + s) (Real.pi / 2 + s) :=
                        fun hh => hθ ⟨by linarith [hh.1], by linarith [hh.2]⟩
                      simp only [Function.comp_apply, Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ']))
            _ = ∫ r in Set.Ioc (-(Real.pi / 2) + s) (-(Real.pi / 2) + s + Real.pi), ‖toCirc w r‖ := by
                rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
                  intervalIntegral.integral_comp_add_right (fun r => ‖toCirc w r‖) s,
                  intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
                ring_nf
            _ ≤ Real.sqrt Real.pi * ‖w‖ := (toCirc_integrable_period w _).2
        exact (integrableOn_const (C := Real.sqrt Real.pi * ‖w‖)
          (hs := measure_Ioc_lt_top.ne)).mono'
          hmeas.norm.integral_prod_right'
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
            exact hbound s hs)
    rcases le_total 0 h with hh | hh
    · rw [intervalIntegral.integral_of_le hh, hswap 0 h hh]
      refine setIntegral_congr_fun hEm fun θ _ => ?_
      rw [← intervalIntegral.integral_of_le hh,
        intervalIntegral.integral_comp_add_left (toCirc w) θ, add_zero]
    · rw [intervalIntegral.integral_of_ge hh, hswap h 0 hh, ← integral_neg]
      refine setIntegral_congr_fun hEm fun θ _ => ?_
      rw [← intervalIntegral.integral_of_le hh,
        intervalIntegral.integral_comp_add_left (toCirc w) θ, add_zero,
        intervalIntegral.integral_symm (θ + h) θ]
  -- Deduce a.e. equality on Ioo (-π/2, π/2), then extend by π-periodicity
  have h1i : IntegrableOn (fun θ => toCirc v (θ + h) - toCirc v θ)
      (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) volume := by
    refine Integrable.sub ?_ ((toCirc_integrable_period v (-(Real.pi / 2))).1.mono_set
      (fun θ hθ => ⟨hθ.1, by linarith [hθ.2]⟩))
    have h1 := (toCirc_integrable_period (actGL (rotGL h) v) (-(Real.pi / 2))).1.mono_set
      (fun θ (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) =>
        ⟨hθ.1, by linarith [hθ.2]⟩)
    exact h1.congr ((toCirc_rotGL h v).restrict)
  have h2c : Continuous (fun θ : ℝ => ∫ r in θ..(θ + h), toCirc w r) := by
    have heq : (fun θ : ℝ => ∫ r in θ..(θ + h), toCirc w r) =
        fun θ => (∫ r in (0)..(θ + h), toCirc w r) - ∫ r in (0)..θ, toCirc w r := funext fun θ => by
      rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals (hwin 0 θ) (hwin θ (θ + h))]
    rw [heq]
    have hc0 : Continuous (fun θ : ℝ => ∫ r in (0)..θ, toCirc w r) :=
      intervalIntegral.continuous_primitive (fun a b => hwin a b) 0
    exact (hc0.comp (continuous_id.add continuous_const)).sub hc0
  have h2i : IntegrableOn (fun θ : ℝ => ∫ r in θ..(θ + h), toCirc w r)
      (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) volume :=
    (h2c.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hae_Ioo : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))),
      toCirc v (θ + h) - toCirc v θ = ∫ r in θ..(θ + h), toCirc w r := by
    have hzero := (h1i.sub h2i).ae_eq_zero_of_forall_setIntegral_eq_zero fun E hEm _ => by
      have hsubE : E ∩ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        Set.inter_subset_right
      rw [Measure.restrict_restrict hEm]
      change ∫ θ in E ∩ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ((toCirc v (θ + h) - toCirc v θ) - ∫ r in θ..(θ + h), toCirc w r) = 0
      rw [integral_sub (h1i.mono_set hsubE) (h2i.mono_set hsubE),
        hint_set _ (hEm.inter measurableSet_Ioo) hsubE, sub_self]
    filter_upwards [hzero] with θ hθ using sub_eq_zero.mp hθ
  have hperL : Function.Periodic (fun θ => toCirc v (θ + h) - toCirc v θ) Real.pi := fun θ => by
    simp only [show θ + Real.pi + h = (θ + h) + Real.pi by ring, toCirc_periodic]
  have hperR : Function.Periodic (fun θ => ∫ r in θ..(θ + h), toCirc w r) Real.pi := fun θ => by
    change (∫ r in (θ + Real.pi)..(θ + Real.pi + h), toCirc w r) = ∫ r in θ..(θ + h), toCirc w r
    have hc := intervalIntegral.integral_comp_add_right (toCirc w) Real.pi (a := θ) (b := θ + h)
    simp only [toCirc_periodic w] at hc
    rw [show θ + Real.pi + h = θ + h + Real.pi by ring]; exact hc.symm
  have hbad0 : volume ({θ | toCirc v (θ + h) - toCirc v θ ≠ ∫ r in θ..(θ + h), toCirc w r} ∩
      Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) = 0 := by
    have h0 : volume ({θ | toCirc v (θ + h) - toCirc v θ ≠ ∫ r in θ..(θ + h), toCirc w r} ∩
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Ioo]; exact ae_iff.mp hae_Ioo
    refine measure_mono_null (t := (_ ∩ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∪ {Real.pi / 2})
      (fun θ ⟨h1, h2⟩ => (lt_or_eq_of_le h2.2).elim (fun hl => Or.inl ⟨h1, h2.1, hl⟩) Or.inr)
      (measure_union_null h0 Real.volume_singleton)
  change ∀ᵐ θ : ℝ, _; rw [ae_iff]
  refine measure_mono_null (t := ⋃ k : ℤ, (fun θ => θ + (k : ℝ) * Real.pi) ''
      ({θ | toCirc v (θ + h) - toCirc v θ ≠ ∫ r in θ..(θ + h), toCirc w r} ∩
        Set.Ioc (-(Real.pi / 2)) (Real.pi / 2))) (fun θ hθ => ?_)
    (measure_iUnion_null fun k => by
      have himg : ∀ A : Set ℝ, (fun θ : ℝ => θ + (k : ℝ) * Real.pi) '' A =
          (fun θ : ℝ => θ + -((k : ℝ) * Real.pi)) ⁻¹' A := fun A => by
        ext x
        exact ⟨fun ⟨y, hy, e⟩ => by simpa [← e] using hy,
          fun hx => ⟨x + -((k : ℝ) * Real.pi), hx, by ring⟩⟩
      rw [himg, measure_preimage_add_right]; exact hbad0)
  let k : ℤ := ⌈θ / Real.pi - 1 / 2⌉
  refine Set.mem_iUnion.mpr ⟨k, θ - k * Real.pi, ⟨fun heq => hθ ?_, ?_⟩, by ring⟩
  · have e1 := (hperL.int_mul k) (θ - k * Real.pi)
    have e2 := (hperR.int_mul k) (θ - k * Real.pi)
    simp only [sub_add_cancel] at e1 e2; exact e1.trans (heq.trans e2.symm)
  · have h1 : (k : ℝ) < θ / Real.pi - 1 / 2 + 1 := Int.ceil_lt_add_one _
    have h2 : θ / Real.pi - 1 / 2 ≤ (k : ℝ) := Int.le_ceil _
    have hpi := Real.pi_pos
    have m1 := mul_lt_mul_of_pos_right h1 hpi
    have m2 := mul_le_mul_of_nonneg_right h2 hpi.le
    rw [add_mul, one_mul] at m1; rw [sub_mul, div_mul_cancel₀ _ hpi.ne', show (1 : ℝ) / 2 * Real.pi = Real.pi / 2 by ring] at m1 m2
    exact ⟨by linarith, by linarith⟩

private noncomputable def phiCirc (v : H2) (θ : ℝ) : ℂ :=
  ((Real.pi⁻¹ : ℝ) : ℂ) *
    ((∫ s in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), toCirc v s) +
      ∫ s in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2),
        ∫ r in s..θ, toCirc (lieAct rep0 K0 v) r)

private theorem phiCirc_props {v : H2} (hv : IsSmoothVector rep0 v) :
    let w := lieAct rep0 K0 v
    let C : ℝ := (Real.sqrt Real.pi)⁻¹ * ‖v‖ + Real.sqrt Real.pi * ‖w‖
    (∀ θ₁ θ₂ : ℝ, phiCirc v θ₂ - phiCirc v θ₁ = ∫ r in θ₁..θ₂, toCirc w r) ∧
    Continuous (phiCirc v) ∧
    (∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), ‖phiCirc v θ‖ ≤ C) ∧
    (phiCirc v =ᵐ[volume] toCirc v) := by
  intro w C
  have hI : IntegrableOn (toCirc w) (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) volume := by
    simpa [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] using
      (toCirc_integrable_period w (-(Real.pi / 2))).1
  have hwin : ∀ a b : ℝ, IntervalIntegrable (toCirc w) volume a b := toCirc_intervalIntegrable w
  have hcprim : Continuous (fun θ : ℝ => ∫ r in (0)..θ, toCirc w r) :=
    intervalIntegral.continuous_primitive hwin 0
  have hsub : ∀ θ₁ θ₂ : ℝ, phiCirc v θ₂ - phiCirc v θ₁ = ∫ r in θ₁..θ₂, toCirc w r :=
    fun θ₁ θ₂ => by
      have hci : ∀ θ, IntegrableOn (fun s => ∫ r in s..θ, toCirc w r)
          (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) volume := fun θ => by
        have hc : Continuous (fun s => ∫ r in s..θ, toCirc w r) := by
          have : (fun s => ∫ r in s..θ, toCirc w r) = fun s => -(∫ r in θ..s, toCirc w r) :=
            funext fun s => intervalIntegral.integral_symm θ s
          rw [this]; exact (intervalIntegral.continuous_primitive hwin θ).neg
        exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      simp only [phiCirc]
      rw [← mul_sub, add_sub_add_left_eq_sub, ← integral_sub (hci θ₂) (hci θ₁)]
      have hadj : ∀ s, (∫ r in s..θ₂, toCirc w r) - (∫ r in s..θ₁, toCirc w r) =
          ∫ r in θ₁..θ₂, toCirc w r := fun s => by
        rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals (hwin s θ₁) (hwin θ₁ θ₂)]
      simp_rw [hadj]
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos]),
        show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring,
        Complex.real_smul, ← mul_assoc]
      rw [show ((Real.pi⁻¹ : ℝ) : ℂ) * (Real.pi : ℂ) = 1 by norm_cast; exact inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
  have hcont : Continuous (phiCirc v) := by
    have : phiCirc v = fun θ => phiCirc v 0 + ∫ r in (0)..θ, toCirc w r := funext fun θ => by
      rw [← hsub 0 θ]; ring
    rw [this]; exact continuous_const.add hcprim
  have hbd : ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), ‖phiCirc v θ‖ ≤ C := fun θ hθ => by
    have hpi := Real.pi_pos
    have hep : -(Real.pi / 2) + Real.pi = Real.pi / 2 := by ring
    have hv1 : ‖∫ s in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), toCirc v s‖ ≤
        Real.sqrt Real.pi * ‖v‖ :=
      (norm_integral_le_integral_norm _).trans (by simpa [hep] using (toCirc_integrable_period v (-(Real.pi / 2))).2)
    have hw1 : ∀ s ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2),
        ‖∫ r in s..θ, toCirc w r‖ ≤ Real.sqrt Real.pi * ‖w‖ := fun s hs => by
      calc ‖∫ r in s..θ, toCirc w r‖
          ≤ |∫ r in s..θ, ‖toCirc w r‖| := intervalIntegral.norm_integral_le_abs_integral_norm
        _ = ∫ r in Set.uIoc s θ, ‖toCirc w r‖ := by
            rcases le_total s θ with hle | hle
            · rw [Set.uIoc_of_le hle, ← intervalIntegral.integral_of_le hle,
                abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ => norm_nonneg _)]
            · rw [Set.uIoc_of_ge hle, intervalIntegral.integral_symm, abs_neg,
                ← intervalIntegral.integral_of_le hle,
                abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ => norm_nonneg _)]
        _ ≤ ∫ r in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), ‖toCirc w r‖ :=
            setIntegral_mono_set hI.norm (Eventually.of_forall fun _ => norm_nonneg _)
              (show Set.uIoc s θ ⊆ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) from fun r hr =>
                ⟨lt_of_le_of_lt (le_min hs.1.le hθ.1) hr.1, hr.2.trans (max_le hs.2 hθ.2)⟩).eventuallyLE
        _ ≤ Real.sqrt Real.pi * ‖w‖ := by simpa [hep] using (toCirc_integrable_period w (-(Real.pi / 2))).2
    have hw2 : ‖∫ s in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), ∫ r in s..θ, toCirc w r‖ ≤
        Real.pi * (Real.sqrt Real.pi * ‖w‖) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ s in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), ‖∫ r in s..θ, toCirc w r‖
          ≤ ∫ _ in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), Real.sqrt Real.pi * ‖w‖ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              ((ae_restrict_mem measurableSet_Ioc).mono hw1)
        _ = Real.pi * (Real.sqrt Real.pi * ‖w‖) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos]),
              show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, smul_eq_mul]
    rw [phiCirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc Real.pi⁻¹ * ‖_ + _‖
        ≤ Real.pi⁻¹ * (Real.sqrt Real.pi * ‖v‖ + Real.pi * (Real.sqrt Real.pi * ‖w‖)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hv1 hw2)) (by positivity)
      _ = C := by
          dsimp [C]
          have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
          have hs : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
          have hpr : Real.pi⁻¹ * Real.sqrt Real.pi = (Real.sqrt Real.pi)⁻¹ := by
            apply mul_right_cancel₀ hsp
            rw [mul_assoc, hs, inv_mul_cancel₀ hpi.ne', inv_mul_cancel₀ hsp]
          rw [mul_add, ← mul_assoc (Real.pi⁻¹) Real.pi, inv_mul_cancel₀ hpi.ne', one_mul,
            ← mul_assoc, hpr]
  have hae : phiCirc v =ᵐ[volume] toCirc v := by
    let bad : ℝ × ℝ → Prop := fun p =>
      toCirc v p.2 - toCirc v p.1 ≠ ∫ r in p.1..p.2, toCirc w r
    -- Pick a Borel-measurable representative of toCirc v to apply Tonelli cleanly
    have hsm : AEStronglyMeasurable (toCirc v) volume := by
        have hcov : (Set.univ : Set ℝ) = ⋃ k : ℤ, Set.Ioc ((k : ℝ) * Real.pi) ((k : ℝ) * Real.pi + Real.pi) := by
          ext θ; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ioc, true_iff]
          let k : ℤ := ⌊θ / Real.pi⌋
          have hpi := Real.pi_pos
          have m1 := mul_le_mul_of_nonneg_right (Int.floor_le (θ / Real.pi)) hpi.le
          have m2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / Real.pi)) hpi
          rw [div_mul_cancel₀ _ hpi.ne'] at m1 m2
          rcases eq_or_lt_of_le m1 with heq | hlt
          · exact ⟨k - 1, by push_cast; linarith, by push_cast; linarith⟩
          · exact ⟨k, hlt, by linarith⟩
        rw [← Measure.restrict_univ (μ := volume), hcov]
        exact aestronglyMeasurable_iUnion_iff.mpr fun k => (toCirc_integrable_period v _).1.1
    let uM : ℝ → ℂ := hsm.mk (toCirc v)
    have huM_m : Measurable uM := hsm.stronglyMeasurable_mk.measurable
    have huM_ae : toCirc v =ᵐ[volume] uM := hsm.ae_eq_mk
    let fInt : ℝ × ℝ → ℂ := fun p => (∫ r in (0)..p.2, toCirc w r) - ∫ r in (0)..p.1, toCirc w r
    have hfInt_m : Measurable fInt :=
      (hcprim.measurable.comp measurable_snd).sub (hcprim.measurable.comp measurable_fst)
    let E : Set (ℝ × ℝ) := {p | uM p.2 - uM p.1 ≠ fInt p}
    have hEm : MeasurableSet E :=
      isClosed_diagonal.isOpen_compl.measurableSet.preimage
        (((huM_m.comp measurable_snd).sub (huM_m.comp measurable_fst)).prodMk hfInt_m)

    have hE_shear : ∫⁻ h : ℝ, volume {s : ℝ | (s, s + h) ∈ E} = 0 := by
      refine (lintegral_eq_zero_iff ?_).mpr (Eventually.of_forall fun h => ?_)
      · have hm : MeasurableSet {p : ℝ × ℝ | (p.1, p.1 + p.2) ∈ E} :=
          hEm.preimage (measurable_fst.prodMk (measurable_fst.add measurable_snd))
        exact measurable_measure_prodMk_right hm
      · change volume {s : ℝ | (s, s + h) ∈ E} = 0
        rw [← compl_mem_ae_iff]
        have hqadd : Measure.QuasiMeasurePreserving (fun s : ℝ => s + h) volume volume :=
          (measurePreserving_add_right volume h).quasiMeasurePreserving
        filter_upwards [toCirc_ftc_ae hv h, huM_ae, hqadd.ae_eq_comp huM_ae] with s h1 h2 h3
        have h3' : toCirc v (s + h) = uM (s + h) := h3
        exact not_not.mpr (by
          rw [← h3', ← h2, h1]; dsimp [fInt]
          rw [eq_sub_iff_add_eq', intervalIntegral.integral_add_adjacent_intervals (hwin 0 s) (hwin s (s + h))])
    have hE0' : (volume.prod volume) E = 0 := by
      let S : Set (ℝ × ℝ) := {p | (p.1, p.1 + p.2) ∈ E}
      have hSm : MeasurableSet S := hEm.preimage (measurable_fst.prodMk (measurable_fst.add measurable_snd))
      have hS0 : (volume.prod volume) S = 0 := by
        rw [Measure.prod_apply_symm hSm]; exact hE_shear
      rw [Measure.prod_apply hEm, ← hS0, Measure.prod_apply hSm]
      congr 1; ext s
      have hpr : Prod.mk s ⁻¹' S = (fun h => s + h) ⁻¹' (Prod.mk s ⁻¹' E) := rfl
      rw [hpr, measure_preimage_add]
    rw [Measure.prod_apply_symm hEm] at hE0'
    have haeθ : ∀ᵐ θ : ℝ, volume {s : ℝ | (s, θ) ∈ E} = 0 :=
      (lintegral_eq_zero_iff (measurable_measure_prodMk_right hEm)).mp hE0'
    filter_upwards [haeθ, huM_ae] with θ hθ0 hθu
    have hsae : ∀ᵐ s : ℝ, toCirc v s + ∫ r in s..θ, toCirc w r = toCirc v θ := by
      filter_upwards [compl_mem_ae_iff.mpr hθ0, huM_ae] with s hs hsu
      have heq : uM θ - uM s = fInt (s, θ) := not_not.mp hs
      rw [hsu, hθu, show (∫ r in s..θ, toCirc w r) = fInt (s, θ) by
        dsimp [fInt]; rw [eq_sub_iff_add_eq',
          intervalIntegral.integral_add_adjacent_intervals (hwin 0 s) (hwin s θ)], ← heq]; ring
    have hint1 : IntegrableOn (toCirc v) (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) volume := by
      simpa [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] using
        (toCirc_integrable_period v (-(Real.pi / 2))).1
    have hint2 : IntegrableOn (fun s => ∫ r in s..θ, toCirc w r)
        (Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) volume := by
      have hc : Continuous (fun s => ∫ r in s..θ, toCirc w r) := by
        have hce : (fun s => ∫ r in s..θ, toCirc w r) = fun s => -(∫ r in θ..s, toCirc w r) :=
          funext fun s => intervalIntegral.integral_symm θ s
        rw [hce]; exact (intervalIntegral.continuous_primitive hwin θ).neg
      exact hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [phiCirc, ← integral_add hint1 hint2, setIntegral_congr_ae measurableSet_Ioc (hsae.mono fun s hs _ => hs),
      setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos]),
      show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, Complex.real_smul, ← mul_assoc]
    rw [show ((Real.pi⁻¹ : ℝ) : ℂ) * (Real.pi : ℂ) = 1 by norm_cast; exact inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
  exact ⟨hsub, hcont, hbd, hae⟩

private theorem ibp_interval {a b : ℝ} (hab : a ≤ b) {A A' B b' : ℝ → ℂ}
    (hAd : ∀ t ∈ Set.Icc a b, HasDerivAt A (A' t) t)
    (hA'c : ContinuousOn A' (Set.Icc a b))
    (hb'i : IntegrableOn b' (Set.Ioc a b) volume)
    (hB : ∀ t ∈ Set.Icc a b, B t = B a + ∫ s in a..t, b' s) :
    ∫ t in a..b, (A' t * B t + A t * b' t) = A b * B b - A a * B a := by
  have hAc : ContinuousOn A (Set.Icc a b) := fun t ht =>
    (hAd t ht).continuousAt.continuousWithinAt
  have hBc : ContinuousOn B (Set.Icc a b) := by
    have hprim : ContinuousOn (fun u => B a + ∫ s in a..u, b' s) (Set.Icc a b) :=
      continuousOn_const.add (by
        have hc := intervalIntegral.continuousOn_primitive_interval'
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hb'i) Set.left_mem_uIcc
        rwa [Set.uIcc_of_le hab] at hc)
    exact hprim.congr hB
  have hi1 : IntegrableOn (fun t => A' t * B t) (Set.Ioc a b) volume :=
    (hA'c.mul hBc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun t => A t * b' t) (Set.Ioc a b) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
    exact (hb'i.norm.const_mul M).mono'
      ((hAc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mul hb'i.1)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2⟩) (norm_nonneg _))
  have hftcA : ∀ s ∈ Set.Icc a b, ∫ t in Set.Ioc s b, A' t = A b - A s := fun s hs => by
    rw [← intervalIntegral.integral_of_le hs.2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hAd t (by rw [Set.uIcc_of_le hs.2] at ht; exact ⟨hs.1.trans ht.1, ht.2⟩))
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2 |>.mpr
        ((hA'c.integrableOn_Icc).mono_set fun t ht => ⟨hs.1.trans ht.1.le, ht.2⟩))
  let K : ℝ × ℝ → ℂ := fun p => if p.2 ≤ p.1 then A' p.1 * b' p.2 else 0
  let μI := volume.restrict (Set.Ioc a b)
  have hKi : Integrable K (μI.prod μI) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA'c
    have hdom : Integrable (fun p : ℝ × ℝ => (max M 0) * ‖b' p.2‖) (μI.prod μI) :=
      (integrableOn_const (C := max M 0) (hs := measure_Ioc_lt_top.ne)).mul_prod hb'i.norm
    have hasm : AEStronglyMeasurable K (μI.prod μI) :=
      (((hA'c.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).comp_fst.mul
        hb'i.1.comp_snd).indicator (measurableSet_le measurable_snd measurable_fst)
    refine hdom.mono' hasm ?_
    have hmem : ∀ᵐ p ∂(μI.prod μI), p.1 ∈ Set.Ioc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    dsimp [K]; split_ifs
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right
        ((hM p.1 ⟨hp.1.le, hp.2⟩).trans (le_max_left _ _)) (norm_nonneg _)
    · simp; positivity
  have hswap : ∫ t in Set.Ioc a b, A' t * (∫ s in a..t, b' s) =
      ∫ s in Set.Ioc a b, (A b - A s) * b' s := by
    calc ∫ t in Set.Ioc a b, A' t * (∫ s in a..t, b' s)
        = ∫ t, (∫ s, K (t, s) ∂μI) ∂μI := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          rw [intervalIntegral.integral_of_le ht.1.le, ← integral_const_mul]
          have heqI : Set.Ioc a t = Set.Ioc a b ∩ Set.Iic t := by
            ext s; exact ⟨fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
          rw [heqI, ← setIntegral_indicator measurableSet_Iic]
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
          by_cases hst : s ≤ t <;> simp [K, Set.mem_Iic, hst]
      _ = ∫ s, (∫ t, K (t, s) ∂μI) ∂μI := integral_integral_swap hKi
      _ = ∫ s in Set.Ioc a b, (A b - A s) * b' s := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          have : ∫ t, K (t, s) ∂μI = ∫ t in Set.Ioc s b, A' t * b' s := by
            have heq : Set.Ioc a b ∩ Set.Ici s = Set.Icc s b := by
              ext t; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨lt_of_lt_of_le hs.1 h.1, h.2⟩, h.1⟩⟩
            calc ∫ t, K (t, s) ∂μI
                = ∫ t in Set.Ioc a b ∩ Set.Ici s, A' t * b' s := by
                  rw [← setIntegral_indicator measurableSet_Ici]; rfl
              _ = ∫ t in Set.Ioc s b, A' t * b' s := by
                  rw [heq, integral_Icc_eq_integral_Ioc]
          rw [this, integral_mul_const, hftcA s ⟨hs.1.le, hs.2⟩]
  rw [intervalIntegral.integral_of_le hab, integral_add hi1 hi2]
  have hsplit1 : ∫ t in Set.Ioc a b, A' t * B t =
      (∫ t in Set.Ioc a b, A' t) * B a + ∫ t in Set.Ioc a b, A' t * (∫ s in a..t, b' s) := by
    have : ∫ t in Set.Ioc a b, A' t * B t =
        ∫ t in Set.Ioc a b, (A' t * B a + A' t * (∫ s in a..t, b' s)) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [hB t ⟨ht.1.le, ht.2⟩, mul_add]
    have hc1 : IntegrableOn (fun t => A' t * B a) (Set.Ioc a b) volume :=
      (hA'c.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mul_const _
    rw [this, integral_add hc1 ((hi1.sub hc1).congr_fun (fun t ht => by show A' t * B t - A' t * B a = _; rw [hB t ⟨ht.1.le, ht.2⟩]; ring) measurableSet_Ioc), integral_mul_const]
  rw [hsplit1, hftcA a ⟨le_refl a, hab⟩, hswap]
  have hsplit2 : ∫ s in Set.Ioc a b, (A b - A s) * b' s =
      A b * (∫ s in Set.Ioc a b, b' s) - ∫ s in Set.Ioc a b, A s * b' s := by
    simp_rw [sub_mul]
    rw [integral_sub (hb'i.const_mul _) hi2, integral_const_mul]
  rw [hsplit2, ← intervalIntegral.integral_of_le hab]
  have hBb := hB b ⟨hab, le_refl b⟩
  linear_combination A b * hBb.symm

private noncomputable def smoothRepF (v : H2) (t : ℝ) : ℂ :=
  (((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ) * phiCirc v (Real.arctan t)

private noncomputable def smoothRepDF (v : H2) (t : ℝ) : ℂ :=
  ((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) *
    (toCirc (lieAct rep0 K0 v) (Real.arctan t) - (t : ℂ) * phiCirc v (Real.arctan t))

private theorem continuous_inv_sqrt_cube :
    Continuous (fun t : ℝ => ((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹) :=
  ((Real.continuous_sqrt.comp (by fun_prop)).pow 3).inv₀ fun t =>
    pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'

private theorem hasDerivAt_inv_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹)
      (-t * ((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹) t := by
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have h2 := (h1.sqrt (by positivity)).inv hs.ne'
  have heq : -(2 * t / (2 * Real.sqrt (1 + t ^ 2))) / Real.sqrt (1 + t ^ 2) ^ 2 =
      -t * (Real.sqrt (1 + t ^ 2) ^ 3)⁻¹ := by
    have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := hs.ne'
    field_simp [hne]
  rwa [heq] at h2

private theorem smoothRep_props {v : H2} (hv : IsSmoothVector rep0 v) :
    let w := lieAct rep0 K0 v
    let C : ℝ := (Real.sqrt Real.pi)⁻¹ * ‖v‖ + Real.sqrt Real.pi * ‖w‖
    (smoothRepF v =ᵐ[volume] (v : ℝ → ℂ)) ∧
    (∀ t : ℝ, ‖smoothRepF v t‖ ≤ C * (Real.sqrt (1 + t ^ 2))⁻¹) ∧
    (∀ a b : ℝ, a ≤ b → smoothRepF v b - smoothRepF v a = ∫ t in a..b, smoothRepDF v t) ∧
    Integrable (smoothRepDF v) volume ∧
    ∫ t : ℝ, ‖smoothRepDF v t‖ ≤
      Real.sqrt Real.pi * ‖v‖ + (Real.sqrt Real.pi + Real.pi * Real.sqrt Real.pi) * ‖w‖ := by
  intro w C
  rcases phiCirc_props hv with ⟨hsub, hcont, hbd, hae⟩
  have h1 : smoothRepF v =ᵐ[volume] (v : ℝ → ℂ) := by
    have hqmp : Measure.QuasiMeasurePreserving Real.arctan volume volume := by
      refine ⟨Real.continuous_arctan.measurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
      rw [Measure.map_apply Real.continuous_arctan.measurable hs]
      have h0 : ∫⁻ θ in s ∩ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), (1 : ℝ≥0∞) = 0 := by
        simp [measure_mono_null Set.inter_subset_left hs0]
      have himg : Real.arctan '' (Real.arctan ⁻¹' s) =
          s ∩ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        ext θ; constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨ht, Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
        · rintro ⟨hθs, h1, h2⟩
          exact ⟨Real.tan θ, by change Real.arctan (Real.tan θ) ∈ s; rwa [Real.arctan_tan h1 h2],
            Real.arctan_tan h1 h2⟩
      have hli := lintegral_image_eq_lintegral_abs_deriv_mul
        (Real.continuous_arctan.measurable hs)
        (fun t _ => (Real.hasDerivAt_arctan t).hasDerivWithinAt)
        Real.arctan_injective.injOn (fun _ => (1 : ℝ≥0∞))
      simp only [mul_one, himg] at hli; rw [hli] at h0
      have hm_ad : Measurable (fun t : ℝ => ENNReal.ofReal |1 / (1 + t ^ 2)|) := by fun_prop
      have hae0 : ∀ᵐ t ∂(volume.restrict (Real.arctan ⁻¹' s)),
          ENNReal.ofReal |1 / (1 + t ^ 2)| = 0 := (lintegral_eq_zero_iff hm_ad).mp h0
      rw [ae_restrict_iff' (Real.continuous_arctan.measurable hs)] at hae0
      rw [← compl_compl (Real.arctan ⁻¹' s), ← compl_mem_ae_iff, compl_compl]
      filter_upwards [hae0] with t ht hts
      exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (by positivity))).ne' (ht hts)
    filter_upwards [hqmp.ae_eq_comp hae] with t ht
    have ht' : phiCirc v (Real.arctan t) = toCirc v (Real.arctan t) := ht
    rw [smoothRepF, ht', toCirc, Real.cos_arctan, Real.tan_arctan,
      abs_of_pos (by positivity), one_div, inv_inv, ← mul_assoc]
    norm_cast
    rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', Complex.ofReal_one, one_mul]
  have h2 : ∀ t : ℝ, ‖smoothRepF v t‖ ≤ C * (Real.sqrt (1 + t ^ 2))⁻¹ := fun t => by
    rw [smoothRepF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hbd _ ⟨(Real.neg_pi_div_two_lt_arctan t).le, (Real.arctan_lt_pi_div_two t).le⟩) (by positivity)
  have hterm1 : Integrable (fun t : ℝ =>
      ((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) * toCirc w (Real.arctan t)) volume ∧
      ∫ t : ℝ, ‖((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) * toCirc w (Real.arctan t)‖ ≤
        Real.sqrt Real.pi * ‖w‖ := by
    let g : ℝ → ℂ := fun t => (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) * (w : ℝ → ℂ) t
    have heq : ∀ t : ℝ,
        ((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) * toCirc w (Real.arctan t) = g t := fun t => by
      have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      simp only [g, toCirc, Real.cos_arctan, Real.tan_arctan, one_div,
        abs_of_pos (inv_pos.mpr hs), inv_inv, ← mul_assoc]
      congr 1; norm_cast
      have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := hs.ne'
      have h1ne : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      have h3 : Real.sqrt (1 + t ^ 2) ^ 3 = (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := by rw [pow_succ, hsq]
      rw [h3]; field_simp [hne, h1ne]
    simp_rw [heq]
    have hdom : ∀ t : ℝ, ‖g t‖ ≤ ‖f0Fun t‖ * ‖(w : ℝ → ℂ) t‖ := fun t => by
      simp only [g, f0Fun, norm_mul, Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      calc Real.sqrt (1 + t ^ 2) ≤ Real.sqrt ((1 + t ^ 2) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
        _ = 1 + t ^ 2 := Real.sqrt_sq (by positivity)
    have hprod_i : Integrable (fun t : ℝ => ‖f0Fun t‖ * ‖(w : ℝ → ℂ) t‖) volume :=
      memLp_f0Fun.norm.integrable_mul (Lp.memLp w).norm
    have hgi : Integrable g volume :=
      hprod_i.mono' ((Complex.continuous_ofReal.comp
        ((by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).inv₀ fun t => by positivity)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable w)) (Eventually.of_forall hdom)
    refine ⟨hgi, (integral_mono hgi.norm hprod_i hdom).trans ?_⟩
    have hcs : ∫ t : ℝ, ‖f0Fun t‖ * ‖(w : ℝ → ℂ) t‖ =
        inner ℝ (memLp_f0Fun.norm.toLp _) ((Lp.memLp w).norm.toLp _) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [memLp_f0Fun.norm.coeFn_toLp, (Lp.memLp w).norm.coeFn_toLp] with t e1 e2
      simp [e1, e2, mul_comm]
    rw [hcs]
    refine (real_inner_le_norm _ _).trans ?_
    have hn1 : ‖memLp_f0Fun.norm.toLp _‖ = ‖f0‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      refine congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (memLp_f0Fun.coeFn_toLp.mono fun t ht => ?_))
      change ‖‖f0Fun t‖‖ = ‖f0 t‖; rw [f0, ht, Real.norm_of_nonneg (norm_nonneg _)]
    have hf0n : ‖f0‖ = Real.sqrt Real.pi := by
      rw [h2_norm_eq_sqrt]; congr 1
      calc ∫ t : ℝ, ‖(f0 : ℝ → ℂ) t‖ ^ 2
          = ∫ t : ℝ, (1 + t ^ 2)⁻¹ := integral_congr_ae (memLp_f0Fun.coeFn_toLp.mono fun t ht => by
              change ‖f0 t‖ ^ 2 = _; rw [f0, ht]; dsimp only [f0Fun]
              rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
                Real.sq_sqrt (by positivity)])
        _ = Real.pi := integral_univ_inv_one_add_sq
    rw [hf0n] at hn1
    have hn2 : ‖(Lp.memLp w).norm.toLp _‖ = ‖w‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (Eventually.of_forall fun t =>
        Real.norm_of_nonneg (norm_nonneg _)))
    rw [hn1, hn2]
  have hterm2 : Integrable (fun t : ℝ =>
      ((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) * ((t : ℂ) * phiCirc v (Real.arctan t))) volume ∧
      ∫ t : ℝ, ‖((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) *
        ((t : ℂ) * phiCirc v (Real.arctan t))‖ ≤ Real.pi * C := by
    have hpt : ∀ t : ℝ, ‖((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) *
        ((t : ℂ) * phiCirc v (Real.arctan t))‖ ≤ C * (1 + t ^ 2)⁻¹ := fun t => by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, ← mul_assoc, mul_comm _ ‖_‖]
      have ht : |t| * ((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
        have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hts : |t| ≤ Real.sqrt (1 + t ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
        calc |t| * (Real.sqrt (1 + t ^ 2) ^ 3)⁻¹
            ≤ Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + t ^ 2) ^ 3)⁻¹ := by gcongr
          _ = (Real.sqrt (1 + t ^ 2) ^ 2)⁻¹ := by field_simp [hs.ne']
          _ = (1 + t ^ 2)⁻¹ := by rw [Real.sq_sqrt (by positivity)]
      rw [mul_comm ((Real.sqrt (1 + t ^ 2) ^ 3)⁻¹) |t|]
      exact mul_le_mul (hbd _ ⟨(Real.neg_pi_div_two_lt_arctan t).le,
        (Real.arctan_lt_pi_div_two t).le⟩) ht (by positivity) (by positivity)
    have hci : Continuous (fun t : ℝ =>
        ((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) * ((t : ℂ) * phiCirc v (Real.arctan t))) :=
      (Complex.continuous_ofReal.comp continuous_inv_sqrt_cube).mul
        (Complex.continuous_ofReal.mul (hcont.comp Real.continuous_arctan))
    have hi : Integrable _ volume :=
      (integrable_inv_one_add_sq.const_mul C).mono' hci.aestronglyMeasurable
        (Eventually.of_forall hpt)
    refine ⟨hi, (integral_mono hi.norm (integrable_inv_one_add_sq.const_mul C) hpt).trans ?_⟩
    rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]
  have hdfi : Integrable (smoothRepDF v) volume :=
    (hterm1.1.sub hterm2.1).congr (Eventually.of_forall fun t => by
      change _ - _ = (((Real.sqrt (1 + t ^ 2) ^ 3)⁻¹ : ℝ) : ℂ) *
        (toCirc w (Real.arctan t) - (t : ℂ) * phiCirc v (Real.arctan t))
      rw [mul_sub])
  have hdfb : ∫ t : ℝ, ‖smoothRepDF v t‖ ≤
      Real.sqrt Real.pi * ‖v‖ + (Real.sqrt Real.pi + Real.pi * Real.sqrt Real.pi) * ‖w‖ := by
    calc ∫ t : ℝ, ‖smoothRepDF v t‖
        ≤ (∫ t : ℝ, ‖((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) * toCirc w (Real.arctan t)‖) +
          ∫ t : ℝ, ‖((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) *
            ((t : ℂ) * phiCirc v (Real.arctan t))‖ := by
          rw [← integral_add hterm1.1.norm hterm2.1.norm]
          refine integral_mono hdfi.norm (hterm1.1.norm.add hterm2.1.norm) fun t => ?_
          have hsd : smoothRepDF v t =
              ((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) * toCirc w (Real.arctan t) -
              ((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) * ((t : ℂ) * phiCirc v (Real.arctan t)) := by
            change (((Real.sqrt (1 + t ^ 2) ^ 3)⁻¹ : ℝ) : ℂ) *
              (toCirc w (Real.arctan t) - (t : ℂ) * phiCirc v (Real.arctan t)) = _
            rw [mul_sub]
          dsimp only; rw [hsd]; exact norm_sub_le _ _
      _ ≤ Real.sqrt Real.pi * ‖w‖ + Real.pi * C := add_le_add hterm1.2 hterm2.2
      _ = _ := by
          change Real.sqrt Real.pi * ‖w‖ + Real.pi * ((Real.sqrt Real.pi)⁻¹ * ‖v‖ + Real.sqrt Real.pi * ‖w‖) =
            Real.sqrt Real.pi * ‖v‖ + (Real.sqrt Real.pi + Real.pi * Real.sqrt Real.pi) * ‖w‖
          have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have hpr : Real.pi * (Real.sqrt Real.pi)⁻¹ = Real.sqrt Real.pi := by
            rw [mul_inv_eq_iff_eq_mul₀ hsp, Real.mul_self_sqrt Real.pi_pos.le]
          rw [mul_add, ← mul_assoc Real.pi _ ‖v‖, hpr]; ring
  have h3 : ∀ a b : ℝ, a ≤ b → smoothRepF v b - smoothRepF v a =
      ∫ t in a..b, smoothRepDF v t := fun a b hab => by
    let b' : ℝ → ℂ := fun t => (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) * toCirc w (Real.arctan t)

    have hb'on : IntegrableOn b' (Set.Ioc a b) volume := by
      let M : ℝ := Real.sqrt (1 + max (|a|) (|b|) ^ 2)
      refine (hterm1.1.integrableOn.norm.const_mul M).mono' ?_ ?_
      · have heq : ∀ t, b' t = ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) *
            (((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) * toCirc w (Real.arctan t)) := fun t => by
          rw [← mul_assoc]; refine congr_arg (· * toCirc w (Real.arctan t)) ?_; norm_cast
          have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
          have h1p : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
          have h3 : Real.sqrt (1 + t ^ 2) ^ 3 = (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := by rw [pow_succ, hsq]
          rw [h3, mul_inv, mul_comm ((1 + t ^ 2)⁻¹), ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
        have hbfn : b' = fun t => ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) *
            (((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) * toCirc w (Real.arctan t)) := funext heq
        rw [hbfn]
        exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop))).aestronglyMeasurable.mul
          hterm1.1.integrableOn.1
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have heq : b' t = ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) *
            (((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) * toCirc w (Real.arctan t)) := by
          rw [← mul_assoc]; refine congr_arg (· * toCirc w (Real.arctan t)) ?_; norm_cast
          have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
          have h1p : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
          have h3 : Real.sqrt (1 + t ^ 2) ^ 3 = (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := by rw [pow_succ, hsq]
          rw [h3, mul_inv, mul_comm ((1 + t ^ 2)⁻¹), ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
        have : |t| ≤ max |a| |b| := abs_le.mpr
          ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
           by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
        have hsqle : t ^ 2 ≤ max |a| |b| ^ 2 := by
          rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) this 2
        linarith
    have hB : ∀ t ∈ Set.Icc a b, phiCirc v (Real.arctan t) =
        phiCirc v (Real.arctan a) + ∫ s in a..t, b' s := fun t ht => by
      suffices phiCirc v (Real.arctan t) - phiCirc v (Real.arctan a) = ∫ s in a..t, b' s by
        rw [← this, add_sub_cancel]
      rw [hsub]
      have hwi : IntegrableOn (toCirc w)
          (Set.uIcc (Real.arctan a) (Real.arctan t)) volume := by
        refine ((toCirc_integrable_period w (-(Real.pi / 2))).1).mono_set fun θ hθ => ?_
        rw [Set.uIcc_of_le (Real.arctan_mono ht.1)] at hθ
        exact ⟨lt_of_lt_of_le (Real.neg_pi_div_two_lt_arctan a) hθ.1,
          by linarith [hθ.2, Real.arctan_lt_pi_div_two t]⟩
      have _ := hwi
      have hsubi := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
        (f := Real.arctan) (f' := fun s => (1 + s ^ 2)⁻¹) (g := toCirc w) (a := a) (b := t)
        Real.continuous_arctan.continuousOn
        (fun s _ => by simpa only [one_div] using Real.hasDerivAt_arctan s)
        (fun s _ => by positivity)
      simpa only [b', Function.comp_apply, Complex.real_smul] using hsubi.symm
    have hibp := ibp_interval hab
      (A := fun t => (((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ))
      (A' := fun t => ((-t * ((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ))
      (B := fun t => phiCirc v (Real.arctan t)) (b' := b')
      (fun t _ => (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_inv_sqrt_one_add_sq t)))
      (Complex.continuous_ofReal.comp ((continuous_id.neg).mul continuous_inv_sqrt_cube)).continuousOn hb'on hB
    unfold smoothRepF; rw [← hibp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [smoothRepDF, b']
    have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h1 : (((Real.sqrt (1 + t ^ 2))⁻¹ : ℝ) : ℂ) * (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) =
        ((((Real.sqrt (1 + t ^ 2)) ^ 3)⁻¹ : ℝ) : ℂ) := by
      norm_cast
      let r : ℝ := Real.sqrt (1 + t ^ 2)
      have hsq : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      change r⁻¹ * (1 + t ^ 2)⁻¹ = (r ^ 3)⁻¹
      rw [← mul_inv]; congr 1; nlinarith [hsq]
    rw [← mul_assoc, h1]; push_cast; ring
  exact ⟨h1, h2, h3, hdfi, hdfb⟩

private noncomputable def whittakerInt (ε : ℝ) (v : H2) (R : ℝ) : ℂ :=
  ∫ t in (-R)..R, (v : ℝ → ℂ) t * Complex.exp (-2 * Real.pi * Complex.I * (ε : ℂ) * (t : ℂ))

private noncomputable def whittakerRaw (ε : ℝ) (v : H2) : ℂ :=
  limUnder atTop (whittakerInt ε v)

private theorem tendsto_whittakerRaw {ε : ℝ} (hε : ε ≠ 0) {v : H2} (hv : IsSmoothVector rep0 v) :
    Tendsto (whittakerInt ε v) atTop (𝓝 (whittakerRaw ε v)) ∧
    ‖whittakerRaw ε v‖ ≤ (2 * Real.pi * |ε|)⁻¹ *
      (Real.sqrt Real.pi * ‖v‖ +
        (Real.sqrt Real.pi + Real.pi * Real.sqrt Real.pi) * ‖lieAct rep0 K0 v‖) := by
  rcases smoothRep_props hv with ⟨hae, hbd, hftc, hdfi, hdfb⟩
  let c : ℂ := -2 * Real.pi * Complex.I * (ε : ℂ)
  have hc0 : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hε]
  have hnorm_e : ∀ t : ℝ, ‖Complex.exp (c * (t : ℂ))‖ = 1 := fun t => by
    have : c * (t : ℂ) = ((-2 * Real.pi * ε * t : ℝ) : ℂ) * Complex.I := by
      simp [c]; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  let Lval : ℂ := (-c)⁻¹ * ∫ t : ℝ, smoothRepDF v t * Complex.exp (c * (t : ℂ))
  have hg_int : Integrable (fun t : ℝ => smoothRepDF v t * Complex.exp (c * (t : ℂ))) volume :=
    hdfi.norm.mono' (hdfi.1.mul (by fun_prop))
      (Eventually.of_forall fun t => by rw [norm_mul, hnorm_e t, mul_one])
  have htend : Tendsto (whittakerInt ε v) atTop (𝓝 Lval) := by
    have hibp : ∀ R : ℝ, 0 < R → whittakerInt ε v R =
        c⁻¹ * (Complex.exp (c * (R : ℂ)) * smoothRepF v R -
          Complex.exp (c * ((-R : ℝ) : ℂ)) * smoothRepF v (-R)) +
          (-c)⁻¹ * ∫ t in (-R)..R, smoothRepDF v t * Complex.exp (c * (t : ℂ)) := fun R hR => by
      have hcongr : whittakerInt ε v R =
          ∫ t in (-R)..R, (c⁻¹ * (c * Complex.exp (c * (t : ℂ)))) * smoothRepF v t := by
        unfold whittakerInt
        have : ∀ᵐ t : ℝ, (v : ℝ → ℂ) t * Complex.exp (c * (t : ℂ)) =
            (c⁻¹ * (c * Complex.exp (c * (t : ℂ)))) * smoothRepF v t :=
          hae.mono fun t ht => by rw [← ht, inv_mul_cancel_left₀ hc0, mul_comm]
        exact intervalIntegral.integral_congr_ae (this.mono fun t ht _ => by simpa [c, mul_assoc] using ht)
      have he := ibp_interval (show -R ≤ R by linarith)
        (A := fun t => Complex.exp (c * (t : ℂ)))
        (A' := fun t => c * Complex.exp (c * (t : ℂ)))
        (B := smoothRepF v) (b' := smoothRepDF v)
        (fun t _ => by
          simpa [mul_comm c] using
            ((hasDerivAt_id (t : ℂ)).const_mul c |>.cexp).comp_ofReal)
        (by fun_prop) hdfi.integrableOn
        (fun t ht => eq_add_of_sub_eq' (hftc (-R) t ht.1))
      rw [hcongr]
      have hsplit : (∫ t in (-R)..R, (c * Complex.exp (c * (t : ℂ))) * smoothRepF v t) =
          (Complex.exp (c * (R : ℂ)) * smoothRepF v R -
            Complex.exp (c * ((-R : ℝ) : ℂ)) * smoothRepF v (-R)) -
          ∫ t in (-R)..R, smoothRepDF v t * Complex.exp (c * (t : ℂ)) := by
        rw [← he, intervalIntegral.integral_add]
        · simp [mul_comm (Complex.exp _)]
        · have hFc : Continuous (smoothRepF v) :=
            (Complex.continuous_ofReal.comp continuous_f0Real).mul
              ((phiCirc_props hv).2.1.comp Real.continuous_arctan)
          exact ((by fun_prop : Continuous fun t : ℝ => c * Complex.exp (c * t)).mul hFc).intervalIntegrable _ _
        · exact intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith) |>.mpr
            (by simpa [mul_comm] using hg_int.integrableOn (s := Set.Ioc (-R) R))
      have hpull : (∫ t in (-R)..R, c⁻¹ * (c * Complex.exp (c * (t : ℂ))) * smoothRepF v t) =
          c⁻¹ * ∫ t in (-R)..R, (c * Complex.exp (c * (t : ℂ))) * smoothRepF v t := by
        simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      rw [hpull, hsplit, mul_sub, inv_neg]; ring
    have hbd0 : Tendsto (fun R : ℝ =>
        Complex.exp (c * (R : ℂ)) * smoothRepF v R) atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun R : ℝ => ((Real.sqrt Real.pi)⁻¹ * ‖v‖ + Real.sqrt Real.pi * ‖lieAct rep0 K0 v‖) * R⁻¹)
        (Filter.eventually_gt_atTop 0 |>.mono fun R hR => ?_) ?_
      · rw [norm_mul, hnorm_e R, one_mul]
        exact (hbd R).trans (mul_le_mul_of_nonneg_left
          (inv_anti₀ hR (Real.sqrt_le_sqrt (by linarith) |>
            (Real.sqrt_sq hR.le).symm.trans_le)) (by positivity))
      · simpa using (tendsto_inv_atTop_zero.const_mul
          ((Real.sqrt Real.pi)⁻¹ * ‖v‖ + Real.sqrt Real.pi * ‖lieAct rep0 K0 v‖))
    have hbd1 : Tendsto (fun R : ℝ =>
        Complex.exp (c * ((-R : ℝ) : ℂ)) * smoothRepF v (-R)) atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun R : ℝ => ((Real.sqrt Real.pi)⁻¹ * ‖v‖ + Real.sqrt Real.pi * ‖lieAct rep0 K0 v‖) * R⁻¹)
        (Filter.eventually_gt_atTop 0 |>.mono fun R hR => ?_) ?_
      · rw [norm_mul, hnorm_e (-R), one_mul]
        exact (hbd (-R)).trans (by
          rw [neg_sq]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ hR ((Real.sqrt_sq hR.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))))
            (by positivity))
      · simpa using (tendsto_inv_atTop_zero.const_mul
          ((Real.sqrt Real.pi)⁻¹ * ‖v‖ + Real.sqrt Real.pi * ‖lieAct rep0 K0 v‖))
    have hint_lim : Tendsto (fun R : ℝ =>
        ∫ t in (-R)..R, smoothRepDF v t * Complex.exp (c * (t : ℂ))) atTop
        (𝓝 (∫ t : ℝ, smoothRepDF v t * Complex.exp (c * (t : ℂ)))) :=
      intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id
    have hsum : Tendsto (fun R : ℝ =>
        c⁻¹ * (Complex.exp (c * (R : ℂ)) * smoothRepF v R -
          Complex.exp (c * ((-R : ℝ) : ℂ)) * smoothRepF v (-R)) +
          (-c)⁻¹ * ∫ t in (-R)..R, smoothRepDF v t * Complex.exp (c * (t : ℂ)))
        atTop (𝓝 Lval) := by
      simpa [Lval] using ((hbd0.sub hbd1).const_mul c⁻¹).add (hint_lim.const_mul (-c)⁻¹)
    exact hsum.congr' ((eventually_gt_atTop 0).mono fun R hR => (hibp R hR).symm)
  have heq : whittakerRaw ε v = Lval := htend.limUnder_eq
  refine ⟨heq ▸ htend, ?_⟩
  rw [heq]; dsimp [Lval]
  rw [norm_mul, norm_inv, norm_neg]
  have hnc : ‖c‖ = 2 * Real.pi * |ε| := by
    simp [c, abs_of_pos Real.pi_pos, mul_assoc]
  rw [hnc]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
  simpa [norm_mul, hnorm_e] using hdfb

private theorem whittakerInt_add (ε : ℝ) (u v : H2) (R : ℝ) :
    whittakerInt ε (u + v) R = whittakerInt ε u R + whittakerInt ε v R := by
  have hi : ∀ w : H2, IntervalIntegrable
      (fun t : ℝ => (w : ℝ → ℂ) t * Complex.exp (-2 * Real.pi * Complex.I * ε * t))
      volume (-R) R := fun w => by
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (Set.uIoc (-R) R)) := ⟨by simp⟩
    have h2 : MemLp (fun t : ℝ => (w : ℝ → ℂ) t) 2 (volume.restrict (Set.uIoc (-R) R)) :=
      (Lp.memLp w).restrict _
    have h1 : Integrable (fun t : ℝ => (w : ℝ → ℂ) t) (volume.restrict (Set.uIoc (-R) R)) :=
      memLp_one_iff_integrable.mp (h2.mono_exponent (by norm_num))
    exact h1.norm.mono' (h1.1.mul (by fun_prop)) (Eventually.of_forall fun t => by
      have : -2 * Real.pi * Complex.I * (ε : ℂ) * (t : ℂ) =
          ((-2 * Real.pi * ε * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one])
  unfold whittakerInt
  rw [← intervalIntegral.integral_add (hi u) (hi v)]
  exact intervalIntegral.integral_congr_ae ((Lp.coeFn_add u v).mono fun t ht _ => by
    rw [ht, Pi.add_apply, add_mul])

private theorem whittakerInt_smul (ε : ℝ) (c : ℂ) (v : H2) (R : ℝ) :
    whittakerInt ε (c • v) R = c * whittakerInt ε v R := by
  unfold whittakerInt
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_ae ((Lp.coeFn_smul c v).mono fun t ht _ => by
    rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc])

private noncomputable def whittakerFuncEps (ε : ℝ) (hε : ε ≠ 0) : smoothSub0 →ₗ[ℂ] ℂ where
  toFun v := whittakerRaw ε v.1
  map_add' u v := tendsto_nhds_unique
    (tendsto_whittakerRaw hε (u + v).2).1
    (by simpa [← whittakerInt_add] using
      (tendsto_whittakerRaw hε u.2).1.add (tendsto_whittakerRaw hε v.2).1)
  map_smul' c v := tendsto_nhds_unique
    (tendsto_whittakerRaw hε (c • v).2).1
    (by simpa [← whittakerInt_smul] using (tendsto_whittakerRaw hε v.2).1.const_mul c)

private theorem continuous_whittakerFuncEps (ε : ℝ) (hε : ε ≠ 0) :
    @Continuous smoothSub0 ℂ (smoothTopology rep0 smoothSub0) _ (whittakerFuncEps ε hε) := by
  let _ : TopologicalSpace smoothSub0 := smoothTopology rep0 smoothSub0
  have hc0 : Continuous (fun v : smoothSub0 => v.1) :=
    continuous_iInf_dom (i := ([] : List (Matrix (Fin 2) (Fin 2) ℝ))) continuous_induced_dom
  have hc1 : Continuous (fun v : smoothSub0 => lieAct rep0 K0 v.1) :=
    continuous_iInf_dom (i := [K0]) continuous_induced_dom

  rw [continuous_iff_continuousAt]; intro v₀
  have hbound : ∀ v : smoothSub0, ‖whittakerFuncEps ε hε v - whittakerFuncEps ε hε v₀‖ ≤
      (2 * Real.pi * |ε|)⁻¹ *
        (Real.sqrt Real.pi * ‖v.1 - v₀.1‖ +
          (Real.sqrt Real.pi + Real.pi * Real.sqrt Real.pi) *
            ‖lieAct rep0 K0 v.1 - lieAct rep0 K0 v₀.1‖) := fun v => by
    rw [← map_sub]
    have hlie_sub : lieAct rep0 K0 (v - v₀).1 = lieAct rep0 K0 v.1 - lieAct rep0 K0 v₀.1 := by
      have hv1 := hasDerivAt_rotGL_smooth v.2 0
      have hv2 := hasDerivAt_rotGL_smooth v₀.2 0
      have hv12 := hasDerivAt_rotGL_smooth (v - v₀).2 0
      have hrot0 : rotGL 0 = 1 := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [rotGL, rotMat])
      simp only [hrot0, actGL_one, LinearIsometry.id_apply] at hv1 hv2 hv12
      have hsub12 : HasDerivAt (fun s => actGL (rotGL s) (v - v₀).1)
          (lieAct rep0 K0 v.1 - lieAct rep0 K0 v₀.1) 0 := by
        have hsub' : HasDerivAt (fun s => actGL (rotGL s) v.1 - actGL (rotGL s) v₀.1)
            (lieAct rep0 K0 v.1 - lieAct rep0 K0 v₀.1) 0 := hv1.sub hv2
        simpa only [Submodule.coe_sub, map_sub] using hsub'
      exact hv12.unique hsub12
    have hb0 := (tendsto_whittakerRaw hε (v - v₀).2).2
    rw [hlie_sub, Submodule.coe_sub] at hb0
    exact hb0
  have hrhs : Tendsto (fun v : smoothSub0 =>
      (2 * Real.pi * |ε|)⁻¹ *
        (Real.sqrt Real.pi * ‖v.1 - v₀.1‖ +
          (Real.sqrt Real.pi + Real.pi * Real.sqrt Real.pi) *
            ‖lieAct rep0 K0 v.1 - lieAct rep0 K0 v₀.1‖)) (𝓝 v₀) (𝓝 0) := by
    have t1 : Tendsto (fun v : smoothSub0 => ‖v.1 - v₀.1‖) (𝓝 v₀) (𝓝 0) := by
      simpa using ((hc0.sub (continuous_const (y := v₀.1))).norm.tendsto v₀)
    have t2 : Tendsto (fun v : smoothSub0 => ‖lieAct rep0 K0 v.1 - lieAct rep0 K0 v₀.1‖)
        (𝓝 v₀) (𝓝 0) := by
      simpa using ((hc1.sub (continuous_const (y := lieAct rep0 K0 v₀.1))).norm.tendsto v₀)
    simpa using ((t1.const_mul _).add (t2.const_mul _)).const_mul _
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hbound hrhs

private theorem upperUnipotent_eq_unipGL {u : GLR 2} (hu : IsUpperUnipotent u) :
    u = unipGL (u.1 0 1) := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j
  · simpa [unipGL] using hu.1 0
  · simp [unipGL]
  · simpa [unipGL] using hu.2 1 0 (by omega)
  · simpa [unipGL] using hu.1 1

private theorem whittakerRaw_unip {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) {v : H2}
    (hv : IsSmoothVector rep0 v) :
    whittakerRaw ε (actGL (unipGL x) v) =
      Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (x : ℂ)) * whittakerRaw ε v := by
  rcases smoothRep_props hv with ⟨hae, hbd, _, _, _⟩
  let C : ℝ := (Real.sqrt Real.pi)⁻¹ * ‖v‖ + Real.sqrt Real.pi * ‖lieAct rep0 K0 v‖
  let e : ℝ → ℂ := fun t => Complex.exp (-2 * Real.pi * Complex.I * (ε : ℂ) * (t : ℂ))
  have hne : ∀ t, ‖e t‖ = 1 := fun t => by
    dsimp only [e]; rw [show -2 * Real.pi * Complex.I * (ε : ℂ) * (t : ℂ) =
      ((-2 * Real.pi * ε * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hshift : ∀ R : ℝ, whittakerInt ε (actGL (unipGL x) v) R =
      Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (x : ℂ)) *
        ∫ s in (-R + x)..(R + x), smoothRepF v s * e s := fun R => by
    have hae1 : ∀ᵐ t : ℝ, (actGL (unipGL x) v : ℝ → ℂ) t * e t =
        Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (x : ℂ)) *
          (smoothRepF v (t + x) * e (t + x)) := by
      filter_upwards [actGL_coeFn (unipGL x) v,
        (measurePreserving_add_right volume x).quasiMeasurePreserving.ae_eq_comp hae] with t h1 h2
      have h2' : smoothRepF v (t + x) = (v : ℝ → ℂ) (t + x) := h2
      rw [h1, rawAct_unip, ← h2']
      have hexp : e t = Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (x : ℂ)) * e (t + x) := by
        dsimp [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    unfold whittakerInt
    rw [intervalIntegral.integral_congr_ae (hae1.mono fun t ht _ => ht),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun s => smoothRepF v s * e s) x]
  have htail : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ s in (sgn * R)..(sgn * R + x), smoothRepF v s * e s ∂volume) atTop (𝓝 0) :=
    fun sgn hsgn => by
      refine squeeze_zero_norm' (a := fun R : ℝ => C * (R - |x|)⁻¹ * |x|)
        ((eventually_gt_atTop (|x| + 1)).mono fun R hR => ?_) ?_
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * (R - |x|)⁻¹)
          fun s hs => ?_).trans_eq (by rw [add_sub_cancel_left])
        rw [norm_mul, hne s, mul_one]
        have hRp : 0 < R - |x| := by linarith
        refine (hbd s).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hRp ?_) (add_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))))
        have habs : R - |x| ≤ |s| := by
          have hs' : |s - sgn * R| ≤ |x| := by
            rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              (rw [abs_le]; constructor <;> linarith [neg_abs_le x, le_abs_self x])
          have hsr : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith [abs_nonneg x])]
          have := abs_sub_abs_le_abs_sub (sgn * R) s
          rw [abs_sub_comm, hsr] at this; linarith
        exact habs.trans ((Real.sqrt_sq_eq_abs s).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
      · have htr : Tendsto (fun R : ℝ => R - |x|) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-|x|) tendsto_id
        have hinv : Tendsto (fun R : ℝ => (R - |x|)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp htr
        have h0 : Tendsto (fun R : ℝ => C * (R - |x|)⁻¹ * |x|) atTop (𝓝 (C * 0 * |x|)) :=
          (hinv.const_mul C).mul_const |x|
        simpa using h0
  have hFc : Continuous (fun s => smoothRepF v s * e s) :=
    ((Complex.continuous_ofReal.comp continuous_f0Real).mul
      ((phiCirc_props hv).2.1.comp Real.continuous_arctan)).mul (by fun_prop)
  have hdiff : ∀ R : ℝ, (∫ s in (-R + x)..(R + x), smoothRepF v s * e s) =
      whittakerInt ε v R + (∫ s in R..(R + x), smoothRepF v s * e s) -
        (∫ s in (-R)..(-R + x), smoothRepF v s * e s) := fun R => by
    have hw : whittakerInt ε v R = ∫ s in (-R)..R, smoothRepF v s * e s :=
      intervalIntegral.integral_congr_ae (hae.mono fun s hs _ => by
        change (v : ℝ → ℂ) s * e s = smoothRepF v s * e s; rw [← hs])
    rw [hw]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable (μ := volume) (-R) (-R + x))
      (hFc.intervalIntegrable (μ := volume) (-R + x) (R + x))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable (μ := volume) (-R) R)
      (hFc.intervalIntegrable (μ := volume) R (R + x))
    exact eq_sub_of_add_eq' (h1.trans h2.symm)
  have ht1 : Tendsto (fun R : ℝ => ∫ s in R..(R + x), smoothRepF v s * e s ∂volume)
      atTop (𝓝 0) := (htail (1 : ℝ) (by norm_num)).congr fun R =>
        congr_arg (fun a => ∫ s in a..(a + x), smoothRepF v s * e s ∂volume) (one_mul R)
  have ht2 : Tendsto (fun R : ℝ => ∫ s in (-R)..(-R + x), smoothRepF v s * e s ∂volume)
      atTop (𝓝 0) := (htail (-1 : ℝ) (by norm_num)).congr fun R =>
        congr_arg (fun a => ∫ s in a..(a + x), smoothRepF v s * e s ∂volume) (neg_one_mul R)
  have hlim0 : Tendsto (fun R : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (x : ℂ)) *
          (whittakerInt ε v R + (∫ s in R..(R + x), smoothRepF v s * e s ∂volume) -
            ∫ s in (-R)..(-R + x), smoothRepF v s * e s ∂volume)) atTop
      (𝓝 (Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (x : ℂ)) *
        (whittakerRaw ε v + 0 - 0))) :=
    (((tendsto_whittakerRaw hε hv).1.add ht1).sub ht2).const_mul _
  rw [add_zero, sub_zero] at hlim0
  have hlim : Tendsto (fun R : ℝ => whittakerInt ε (actGL (unipGL x) v) R) atTop
      (𝓝 (Complex.exp (2 * Real.pi * Complex.I * (ε : ℂ) * (x : ℂ)) * whittakerRaw ε v)) :=
    hlim0.congr fun R => (hshift R).symm ▸ congr_arg _ (hdiff R).symm
  exact tendsto_nhds_unique (tendsto_whittakerRaw hε (isSmooth_actGL (unipGL x) hv)).1 hlim

private theorem whittakerRaw_diag {ε a : ℝ} (hε : ε ≠ 0) (ha : a ≠ 0) {v : H2}
    (hv : IsSmoothVector rep0 v) :
    whittakerRaw ε (actGL (diagGL a ha) v) =
      ((Real.sqrt |a| : ℝ) : ℂ) * whittakerRaw (ε * a) v := by
  have hsc : ∀ R : ℝ, whittakerInt ε (actGL (diagGL a ha) v) R =
      ((Real.sqrt |a| : ℝ) : ℂ) * whittakerInt (ε * a) v (R / |a|) := fun R => by
    unfold whittakerInt
    have hae : ∀ᵐ t : ℝ, (actGL (diagGL a ha) v : ℝ → ℂ) t *
        Complex.exp (-2 * Real.pi * Complex.I * (ε : ℂ) * (t : ℂ)) =
        ((Real.sqrt |a| / |a| : ℝ) : ℂ) * ((v : ℝ → ℂ) (t / a) *
          Complex.exp (-2 * Real.pi * Complex.I * ((ε * a : ℝ) : ℂ) * ((t / a : ℝ) : ℂ))) := by
      filter_upwards [actGL_coeFn (diagGL a ha) v] with t ht
      rw [ht, rawAct_diag ha, mul_assoc]; congr 2
      push_cast; congr 1; field_simp [show (a : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr ha]
    rw [intervalIntegral.integral_congr_ae (hae.mono fun t ht _ => ht),
      intervalIntegral.integral_const_mul]
    let g : ℝ → ℂ := fun u =>
      (v : ℝ → ℂ) u * Complex.exp (-2 * Real.pi * Complex.I * ((ε * a : ℝ) : ℂ) * (u : ℂ))
    have hcomp := intervalIntegral.integral_comp_div g ha (a := -R) (b := R)
    change _ * ∫ t in (-R)..R, g (t / a) = _ * ∫ u in (-(R / |a|))..(R / |a|), g u
    rw [hcomp, Complex.real_smul, ← mul_assoc]
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · have habs : |a| = -a := abs_of_neg hlt
      have hflip : ∫ u in (-R / a)..(R / a), g u = -(∫ u in (-(R / |a|))..(R / |a|), g u) := by
        rw [habs, neg_div, div_neg,
          neg_neg, intervalIntegral.integral_symm]
      rw [hflip]
      have hsc : ((Real.sqrt |a| / |a| : ℝ) : ℂ) * (a : ℂ) = -((Real.sqrt |a| : ℝ) : ℂ) := by
        have hsr : Real.sqrt |a| / |a| * a = -Real.sqrt |a| := by
          rw [habs, div_eq_mul_inv]; field_simp [show -a ≠ 0 by linarith]
        exact_mod_cast hsr
      rw [hsc]; ring
    · have habs : |a| = a := abs_of_pos hgt
      rw [habs, neg_div]; congr 1; norm_cast; field_simp [hgt.ne']
  have hlim : Tendsto (fun R => whittakerInt ε (actGL (diagGL a ha) v) R) atTop
      (𝓝 (((Real.sqrt |a| : ℝ) : ℂ) * whittakerRaw (ε * a) v)) :=
    (((tendsto_whittakerRaw (mul_ne_zero hε ha) hv).1.comp
      (tendsto_id.atTop_div_const (abs_pos.mpr ha))).const_mul _).congr fun R => (hsc R).symm
  exact tendsto_nhds_unique (tendsto_whittakerRaw hε (isSmooth_actGL (diagGL a ha) hv)).1 hlim

private noncomputable def psiStd (u : GLR 2) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((u.1 0 1 : ℝ) : ℂ))

private theorem isGeneric_psiStd : IsGenericUnipotentChar psiStd := by
  refine ⟨fun _ => 1, fun _ => one_ne_zero, fun u _ => ?_⟩
  have huniv : (Finset.univ : Finset {k : Fin 2 // k.1 + 1 < 2}) = {⟨0, by omega⟩} := by
    ext ⟨k, hk⟩; have hk0 : k.1 = 0 := by omega
    have : k = 0 := Fin.ext hk0
    subst this; simp
  rw [huniv, Finset.sum_singleton]; simp [psiStd]

private theorem whittakerRaw_f0_lower {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ Real.exp (-24)) :
    1 ≤ (whittakerRaw a f0).re := by
  let U : ℝ := 1 / (8 * a)
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num)
          (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hU1 : 1 < U := by
    dsimp [U]; rw [one_lt_div (by positivity)]
    have h1 : 8 * a < 8 * Real.exp (-3) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt ha1 (Real.exp_lt_exp.mpr (by norm_num))) (by norm_num)
    have h2 : 8 * Real.exp (-3) ≤ 1 := by
      rw [Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos 3)).mpr (by linarith)
    linarith
  have hre_ge : ∀ R : ℝ, U < R → 1 ≤ (whittakerInt a f0 R).re := fun R hR => by
    let g : ℝ → ℝ := fun t => Real.cos (2 * Real.pi * a * t) / Real.sqrt (1 + t ^ 2)
    have hgc : Continuous g := (Real.continuous_cos.comp (by fun_prop)).div (Real.continuous_sqrt.comp (by fun_prop)) fun t => (Real.sqrt_pos.mpr (by positivity)).ne'
    have hre : (whittakerInt a f0 R).re = 2 * ∫ t in (0)..R, g t := by
      have hae : ∀ᵐ t : ℝ, ((f0 : ℝ → ℂ) t *
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ))) =
          ((g t : ℝ) : ℂ) + Complex.I *
            ((Real.sin (-2 * Real.pi * a * t) / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) :=
        memLp_f0Fun.coeFn_toLp.mono fun t ht => by
          dsimp only [f0]; rw [ht, f0Fun, show -2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ) =
            ((-2 * Real.pi * a * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
          have hcn : Complex.cos (((-2 * Real.pi * a * t : ℝ) : ℂ)) =
              ((Real.cos (2 * Real.pi * a * t) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_cos, show -2 * Real.pi * a * t = -(2 * Real.pi * a * t) by ring, Real.cos_neg]
          have hsn : Complex.sin (((-2 * Real.pi * a * t : ℝ) : ℂ)) =
              ((Real.sin (-2 * Real.pi * a * t) : ℝ) : ℂ) := (Complex.ofReal_sin _).symm
          rw [hcn, hsn]; simp only [g]; push_cast; ring
      have hint : (whittakerInt a f0 R).re = ∫ t in (-R)..R, g t := by
        unfold whittakerInt
        have hsc2 : Continuous (fun t : ℝ => Real.sin (-2 * Real.pi * a * t) / Real.sqrt (1 + t ^ 2)) :=
          (Real.continuous_sin.comp (by fun_prop)).div
            (Real.continuous_sqrt.comp (by fun_prop))
            fun t => (Real.sqrt_pos.mpr (by positivity)).ne'
        have hi1 : IntervalIntegrable (fun t : ℝ => ((g t : ℝ) : ℂ)) volume (-R) R :=
          (Complex.continuous_ofReal.comp hgc).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun t : ℝ =>
            Complex.I * ((Real.sin (-2 * Real.pi * a * t) / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ))
            volume (-R) R :=
          (continuous_const.mul (Complex.continuous_ofReal.comp hsc2)).intervalIntegrable _ _
        rw [intervalIntegral.integral_congr_ae (hae.mono fun t ht _ => ht),
          intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
        simp
      rw [hint, ← intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable (-R) 0) (hgc.intervalIntegrable 0 R),
        show ∫ t in (-R)..0, g t = ∫ t in (0)..R, g t by
          simpa [g] using intervalIntegral.integral_comp_neg g (a := -R) (b := 0), two_mul]
    have hlow : (21 : ℝ) / 4 ≤ ∫ t in (0)..U, g t := by
      have hcos : ∀ t ∈ Set.Icc 0 U, 1 / 2 ≤ Real.cos (2 * Real.pi * a * t) := fun t ht => by
        rw [← Real.cos_pi_div_three]
        refine Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) ht.1) (by linarith [Real.pi_pos]) ?_
        calc 2 * Real.pi * a * t ≤ 2 * Real.pi * a * (1 / (8 * a)) := mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ = Real.pi / 4 := by field_simp [ha0.ne']; ring
          _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable 0 1) (hgc.intervalIntegrable 1 U)]
      have h01 : 0 ≤ ∫ t in (0)..1, g t :=
        intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
          div_nonneg (by linarith [hcos t ⟨ht.1, ht.2.trans hU1.le⟩]) (by positivity)
      have h1U : (1 / 4) * Real.log U ≤ ∫ t in (1)..U, g t := by
        have : ∫ t in (1)..U, (1 / 4 : ℝ) * t⁻¹ ≤ ∫ t in (1)..U, g t := by
          refine intervalIntegral.integral_mono_on hU1.le
            (((continuousOn_inv₀.mono fun (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) U) =>
              show t ≠ 0 by linarith [ht.1]).const_mul (1 / 4 : ℝ)).intervalIntegrable_of_Icc hU1.le)
            (hgc.intervalIntegrable 1 U) fun t ht => ?_
          have hs : Real.sqrt (1 + t ^ 2) ≤ 2 * t := by
            rw [← Real.sqrt_sq (by linarith [ht.1] : 0 ≤ 2 * t)]
            exact Real.sqrt_le_sqrt (by nlinarith [ht.1])
          calc (1 / 4 : ℝ) * t⁻¹ = (1 / 2) / (2 * t) := by ring
            _ ≤ _ := div_le_div₀ (by linarith [hcos t ⟨by linarith [ht.1], ht.2⟩])
                (hcos t ⟨by linarith [ht.1], ht.2⟩) (by positivity) hs
        rwa [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) (by linarith),
          div_one] at this
      have hl8 : Real.log 8 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).mpr he3
      have hla : Real.log a ≤ -24 := (Real.log_le_iff_le_exp ha0).mpr ha1
      have hlogU : 21 ≤ Real.log U := by
        change 21 ≤ Real.log (1 / (8 * a)); rw [one_div, Real.log_inv, Real.log_mul (by norm_num) ha0.ne']; linarith
      linarith
    have htail : |∫ t in U..R, g t| ≤ 4 := by
      let c : ℝ := 2 * Real.pi * a
      have hcp : 0 < c := by dsimp [c]; positivity
      let H : ℝ → ℝ := fun t => c⁻¹ * (Real.sin (c * t) * (Real.sqrt (1 + t ^ 2))⁻¹)
      let rem : ℝ → ℝ := fun t => c⁻¹ * (Real.sin (c * t) * (t * (Real.sqrt (1 + t ^ 2) ^ 3)⁻¹))
      have hHd : ∀ t : ℝ, HasDerivAt H (g t - rem t) t := fun t => by
        have h1 : HasDerivAt (fun s => Real.sin (c * s)) (c * Real.cos (c * t)) t := by
          simpa [mul_comm c] using ((hasDerivAt_id t).const_mul c).sin
        have hpr := (h1.mul (hasDerivAt_inv_sqrt_one_add_sq t)).const_mul c⁻¹
        have heq' : c⁻¹ * (c * Real.cos (c * t) * (Real.sqrt (1 + t ^ 2))⁻¹ +
            Real.sin (c * t) * (-t * (Real.sqrt (1 + t ^ 2) ^ 3)⁻¹)) = g t - rem t := by
          have hsn : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hcn : c ≠ 0 := hcp.ne'
          dsimp only [g, rem]
          rw [show 2 * Real.pi * a * t = c * t from rfl, div_eq_mul_inv]
          field_simp [hcn, hsn]; ring
        rwa [heq'] at hpr
      have hremc : Continuous rem := continuous_const.mul
        ((Real.continuous_sin.comp (by fun_prop)).mul (continuous_id.mul continuous_inv_sqrt_cube))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hHd t) ((hgc.sub hremc).intervalIntegrable U R)
      rw [intervalIntegral.integral_sub (hgc.intervalIntegrable U R) (hremc.intervalIntegrable U R)] at hftc
      have hHb : ∀ t : ℝ, U ≤ t → |H t| ≤ (c * U)⁻¹ := fun t ht => by
        have hs0 : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hU0 : 0 < U := by linarith
        dsimp [H]; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hcp),
          abs_of_pos (inv_pos.mpr hs0), mul_inv (a := c) (b := U)]
        have hst : U ≤ Real.sqrt (1 + t ^ 2) :=
          ht.trans ((Real.sqrt_sq (hU0.le.trans ht)).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
        have hmid : |Real.sin (c * t)| * (Real.sqrt (1 + t ^ 2))⁻¹ ≤ U⁻¹ :=
          (mul_le_mul (Real.abs_sin_le_one _) (inv_anti₀ hU0 hst)
            (inv_nonneg.mpr hs0.le) zero_le_one).trans_eq (one_mul _)
        exact mul_le_mul_of_nonneg_left hmid (inv_nonneg.mpr hcp.le)
      have hrb : |∫ t in U..R, rem t| ≤ (c * U)⁻¹ := by
        have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => -(Real.sqrt (1 + t ^ 2))⁻¹)
          (f' := fun t => t * (Real.sqrt (1 + t ^ 2) ^ 3)⁻¹) (a := U) (b := R)
          (fun t _ => by
            have hd : HasDerivAt (fun s : ℝ => -(Real.sqrt (1 + s ^ 2))⁻¹)
                (-(-t * (Real.sqrt (1 + t ^ 2) ^ 3)⁻¹)) t := (hasDerivAt_inv_sqrt_one_add_sq t).neg
            simpa using hd)
          ((continuous_id.mul continuous_inv_sqrt_cube).intervalIntegrable U R)
        calc |∫ t in U..R, rem t|
            ≤ ∫ t in U..R, |rem t| := intervalIntegral.abs_integral_le_integral_abs hR.le
          _ ≤ ∫ t in U..R, c⁻¹ * (t * (Real.sqrt (1 + t ^ 2) ^ 3)⁻¹) :=
              intervalIntegral.integral_mono_on hR.le (hremc.abs.intervalIntegrable U R)
                ((continuous_const.mul (continuous_id.mul continuous_inv_sqrt_cube)).intervalIntegrable U R)
                fun t ht => by
                have ht0 : 0 ≤ t := by linarith [ht.1]
                have hq0 : 0 ≤ t * (Real.sqrt (1 + t ^ 2) ^ 3)⁻¹ :=
                  mul_nonneg ht0 (inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) 3))
                dsimp [rem]; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hcp), abs_of_nonneg hq0]
                exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hq0 (Real.abs_sin_le_one _))
                  (inv_nonneg.mpr hcp.le)
          _ = c⁻¹ * ((Real.sqrt (1 + U ^ 2))⁻¹ - (Real.sqrt (1 + R ^ 2))⁻¹) := by
              rw [intervalIntegral.integral_const_mul, hftc2]; ring
          _ ≤ (c * U)⁻¹ := by
              have hU0 : 0 < U := by linarith
              have hst : U ≤ Real.sqrt (1 + U ^ 2) :=
                (Real.sqrt_sq hU0.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
              have hle : (Real.sqrt (1 + U ^ 2))⁻¹ - (Real.sqrt (1 + R ^ 2))⁻¹ ≤ U⁻¹ := by
                linarith [inv_anti₀ hU0 hst,
                  inv_nonneg.mpr (Real.sqrt_nonneg (1 + R ^ 2))]
              rw [mul_inv (a := c) (b := U)]; exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcp.le)
      have htri : |∫ t in U..R, g t| ≤ 3 * (c * U)⁻¹ := by
        rw [show ∫ t in U..R, g t = H R - H U + ∫ t in U..R, rem t by linarith]
        linarith [abs_add_le (H R - H U) (∫ t in U..R, rem t), abs_sub (H R) (H U),
          hHb R hR.le, hHb U (le_refl U), hrb]
      refine htri.trans ?_
      rw [show 3 * (c * U)⁻¹ = 12 / Real.pi by
        dsimp [c, U]; field_simp [ha0.ne', Real.pi_ne_zero]; ring, div_le_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]
    rw [hre, ← intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable 0 U) (hgc.intervalIntegrable U R)]
    linarith [(abs_le.mp htail).1]
  exact ge_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_whittakerRaw ha0.ne' isSmooth_f0).1)
    ((eventually_gt_atTop U).mono hre_ge)

private noncomputable def model1 : SmoothWhittakerModel rep0 psiStd where
  smoothSub := smoothSub0
  mem_smoothSub _ := Iff.rfl
  whittakerFunc := whittakerFuncEps 1 one_ne_zero
  whittakerFunc_ne_zero := fun h0 => by
    let a : ℝ := Real.exp (-24)
    have ha : 0 < a := Real.exp_pos _
    have hz : whittakerRaw 1 (actGL (diagGL a ha.ne') f0) = 0 :=
      LinearMap.congr_fun h0 ⟨_, isSmooth_actGL _ isSmooth_f0⟩
    rw [whittakerRaw_diag one_ne_zero ha.ne' isSmooth_f0, one_mul] at hz
    have h1 := whittakerRaw_f0_lower ha le_rfl
    rw [(mul_eq_zero.mp hz).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr ha.ne')))] at h1
    simp at h1; linarith
  continuous_whittakerFunc := continuous_whittakerFuncEps 1 one_ne_zero
  whittakerFunc_unipotent := fun u hu v w hw => by
    change whittakerRaw 1 w.1 = psiStd u * whittakerRaw 1 v.1
    rw [hw, upperUnipotent_eq_unipGL hu]
    simpa [rep0, psiStd, unipGL] using whittakerRaw_unip one_ne_zero (u.1 0 1) v.2

private theorem whittakerRaw_f0_conj (g : GLR 2) :
    whittakerRaw (-1) (actGL g f0) = star (whittakerRaw 1 (actGL g f0)) := by
  have hconj : ∀ R : ℝ, whittakerInt (-1) (actGL g f0) R = star (whittakerInt 1 (actGL g f0) R) :=
    fun R => by
      unfold whittakerInt
      symm
      change (starRingEnd ℂ) (∫ t in (-R)..R, (actGL g f0 : ℝ → ℂ) t *
        Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) * (t : ℂ))) = _
      refine (((RCLike.conjLIE (K := ℂ)).toLinearIsometry.intervalIntegral_comp_comm
        (μ := volume) (a := -R) (b := R)
        (fun t : ℝ => (actGL g f0 : ℝ → ℂ) t *
          Complex.exp (-2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ) * (t : ℂ)))).symm).trans ?_
      have hae : ∀ᵐ t : ℝ, (actGL g f0 : ℝ → ℂ) t = (starRingEnd ℂ) ((actGL g f0 : ℝ → ℂ) t) := by
        filter_upwards [actGL_coeFn g f0, rawAct_ae_congr g memLp_f0Fun.coeFn_toLp] with t h1 h2
        have h2' : rawAct g (f0 : ℝ → ℂ) t = rawAct g f0Fun t := h2
        rw [h1, h2']; simp [rawAct, f0Fun]
      refine intervalIntegral.integral_congr_ae (hae.mono fun t ht _ => ?_)
      change (starRingEnd ℂ) _ = _
      rw [map_mul, ← ht, ← Complex.exp_conj]; congr 2
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
  have hlim : Tendsto (fun R => whittakerInt (-1) (actGL g f0) R) atTop
      (𝓝 (star (whittakerRaw 1 (actGL g f0)))) :=
    (continuous_star.continuousAt.tendsto.comp
      (tendsto_whittakerRaw one_ne_zero (isSmooth_actGL g isSmooth_f0)).1).congr fun R => (hconj R).symm
  exact tendsto_nhds_unique (tendsto_whittakerRaw (by norm_num) (isSmooth_actGL g isSmooth_f0)).1 hlim

private noncomputable def model2 : SmoothWhittakerModel rep0 (fun u => star (psiStd u)) where
  smoothSub := smoothSub0
  mem_smoothSub _ := Iff.rfl
  whittakerFunc := whittakerFuncEps (-1) (by norm_num)
  whittakerFunc_ne_zero := fun h0 => by
    let a : ℝ := Real.exp (-24)
    have ha : 0 < a := Real.exp_pos _
    have hz : whittakerRaw (-1) (actGL (diagGL a ha.ne') f0) = 0 :=
      LinearMap.congr_fun h0 ⟨_, isSmooth_actGL _ isSmooth_f0⟩
    rw [whittakerRaw_f0_conj, star_eq_zero,
      whittakerRaw_diag one_ne_zero ha.ne' isSmooth_f0, one_mul] at hz
    have h1 := whittakerRaw_f0_lower ha le_rfl
    rw [(mul_eq_zero.mp hz).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr ha.ne')))] at h1
    simp at h1; linarith
  continuous_whittakerFunc := continuous_whittakerFuncEps (-1) (by norm_num)
  whittakerFunc_unipotent := fun u hu v w hw => by
    change whittakerRaw (-1) w.1 = star (psiStd u) * whittakerRaw (-1) v.1
    rw [hw, upperUnipotent_eq_unipGL hu]
    have hst : star (psiStd (unipGL (u.1 0 1))) =
        Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℝ) : ℂ) * ((u.1 0 1 : ℝ) : ℂ)) := by
      have hu01 : (unipGL (u.1 0 1)).1 0 1 = u.1 0 1 := rfl
      rw [psiStd, hu01, RCLike.star_def, ← Complex.exp_conj]
      congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have hwu := whittakerRaw_unip (ε := -1) (by norm_num) (u.1 0 1) v.2
    change whittakerRaw (-1) (actGL (unipGL (u.1 0 1)) v.1) = _
    rw [hst, hwu]

private theorem whittakerFn_eq_raw (v : smoothSub0) (g : GLR 2) :
    whittakerFn model1 v g = whittakerRaw 1 (actGL g v.1) ∧
    whittakerFn model2 v g = whittakerRaw (-1) (actGL g v.1) :=
  ⟨by
    have hs : rep0.act g v.1 ∈ model1.smoothSub := isSmooth_actGL g v.2
    unfold whittakerFn; rw [dif_pos hs]; rfl,
   by
    have hs : rep0.act g v.1 ∈ model2.smoothSub := isSmooth_actGL g v.2
    unfold whittakerFn; rw [dif_pos hs]; rfl⟩

private theorem whittakerRaw_injective {ε : ℝ} (hε : ε ≠ 0) {v : H2} (hv : IsSmoothVector rep0 v)
    (h0 : ∀ g : GLR 2, whittakerRaw ε (actGL g v) = 0) : v = 0 := by
  have hraw0 : ∀ ξ : ℝ, ξ ≠ 0 → whittakerRaw ξ v = 0 := fun ξ hξ => by
    have ha : ξ / ε ≠ 0 := div_ne_zero hξ hε
    have := h0 (diagGL (ξ / ε) ha)
    rw [whittakerRaw_diag hε ha hv, mul_div_cancel₀ ξ hε] at this
    exact (mul_eq_zero.mp this).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr ha)))
  -- Truncate v to Ioc (-k, k): v_k → v in L², so FT2 v_k → FT2 v in L², while FT2 v_k ξ = whittakerInt ξ v k → 0.
  let vkFun : ℕ → ℝ → ℂ := fun k => Set.indicator (Set.Ioc (-(k : ℝ)) k) (v : ℝ → ℂ)
  have hvk2 : ∀ k, MemLp (vkFun k) 2 volume := fun k => (Lp.memLp v).indicator measurableSet_Ioc
  have hvk1 : ∀ k, Integrable (vkFun k) volume := fun k => by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact memLp_one_iff_integrable.mp (by have : IsFiniteMeasure (volume.restrict (Set.Ioc (-(k : ℝ)) k)) := ⟨by simp⟩; exact ((Lp.memLp v).restrict _).mono_exponent (by norm_num))
  have hvk_ft : ∀ k, (FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => whittakerInt ξ v k := fun k => by
    have hF : ∀ ξ, 𝓕 (vkFun k) ξ = whittakerInt ξ v k := fun ξ => by
      rw [Real.fourier_eq]
      have hind : (fun t : ℝ => 𝐞 (-inner ℝ t ξ) • vkFun k t) =
          (Set.Ioc (-(k : ℝ)) k).indicator fun t => 𝐞 (-inner ℝ t ξ) • (v : ℝ → ℂ) t := by
        ext t; by_cases ht : t ∈ Set.Ioc (-(k : ℝ)) k <;> simp [vkFun, ht]
      rw [hind, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) k] : -(k : ℝ) ≤ k)]
      unfold whittakerInt
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.fourierChar_apply,
        mul_comm ((v : ℝ → ℂ) t)]; congr 2; push_cast; ring
    -- Show FT2 (vk.toLp) = 𝓕 vk by pairing against any Schwartz ψ.
    have hdiff_zero : ∀ ψ : SchwartzMap ℝ ℂ,
        ∫ ξ : ℝ, (FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ * ψ ξ =
          ∫ ξ : ℝ, 𝓕 (vkFun k) ξ * ψ ξ := fun ψ => by
      have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner (hvk1 k) (ψ.integrable (μ := volume))
      have hrhs : ∫ ξ : ℝ, 𝓕 (vkFun k) ξ * ψ ξ = ∫ t : ℝ, vkFun k t * 𝓕 (ψ : ℝ → ℂ) t := by
        have hfl : (innerₗ ℝ).flip = innerₗ ℝ := LinearMap.ext fun u => LinearMap.ext fun v => by change inner ℝ v u = inner ℝ u v; exact real_inner_comm u v
        rw [hfl] at hswap; exact hswap
      rw [hrhs]
      -- Express LHS via inner product with conj(ψ) ∈ Schwartz.
      let ψc : SchwartzMap ℝ ℂ :=
        { toFun := fun ξ => (starRingEnd ℂ) (ψ ξ)
          smooth' := Complex.conjCLE.contDiff.comp ψ.smooth'
          decay' := fun m n => by
            rcases ψ.decay' m n with ⟨C, hC⟩
            refine ⟨C, fun x => ?_⟩
            have hni : ‖iteratedFDeriv ℝ n (fun ξ => (starRingEnd ℂ) (ψ ξ)) x‖ =
                ‖iteratedFDeriv ℝ n (ψ : ℝ → ℂ) x‖ :=
              Complex.conjLIE.norm_iteratedFDeriv_comp_left (ψ : ℝ → ℂ) x n
            rw [hni]; exact hC x }
      have hlhs : ∫ ξ : ℝ, (FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ * ψ ξ =
          inner ℂ (FT2.symm (ψc.toLp 2)) ((hvk2 k).toLp (vkFun k)) := by
        have him := FT2.inner_map_map (FT2.symm (ψc.toLp 2)) ((hvk2 k).toLp (vkFun k))
        rw [FT2.apply_symm_apply] at him; rw [← him, L2.inner_def]
        refine integral_congr_ae ((ψc.coeFn_toLp 2 volume).mono fun ξ hξ => ?_)
        dsimp only; rw [hξ, RCLike.inner_apply]; change _ = _ * (starRingEnd ℂ) ((starRingEnd ℂ) (ψ ξ)); rw [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [hlhs, FT2_symm_schwartz, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hvk2 k).coeFn_toLp, (𝓕⁻ ψc).coeFn_toLp 2 volume] with t e1 e2
      rw [e1, e2, RCLike.inner_apply, SchwartzMap.fourierInv_coe,
        Real.fourierInv_eq, Real.fourier_eq, ← integral_conj]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have hψc : ψc ξ = (starRingEnd ℂ) (ψ ξ) := rfl
      dsimp only
      rw [hψc, Circle.smul_def, smul_eq_mul, Circle.smul_def, smul_eq_mul,
        map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      congr 1
      simp only [RCLike.inner_apply, conj_trivial, Real.fourierChar_apply, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; push_cast; ring
    -- Deduce a.e. equality on every Schwartz test function (hence FT2 v = 0 when limit is 0.)
    -- Actually prove AE eq via inner product: pick any bounded compactly supported test.
    have hloc : ∀ a b : ℝ, ∫ ξ in Set.Ioc a b,
        ((FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ - 𝓕 (vkFun k) ξ) = 0 := fun a b => by
      by_cases hab : a < b
      · have hgi : IntegrableOn
            (fun ξ => (FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ - 𝓕 (vkFun k) ξ)
            (Set.Ioo (a - 2) (b + 2)) volume := by
          refine Integrable.sub ?_ ?_
          · have : IsFiniteMeasure (volume.restrict (Set.Ioo (a - 2) (b + 2))) := ⟨by simp⟩
            exact memLp_one_iff_integrable.mp
              (((Lp.memLp (FT2 ((hvk2 k).toLp (vkFun k)))).restrict _).mono_exponent (by norm_num))
          · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
              (L := innerₗ ℝ) continuous_inner (hvk1 k)).continuousOn.integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self
        have hseq : ∀ m : ℕ, ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
            (∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) ∧ (∀ ξ ∈ Set.Icc a b, χ ξ = 1) ∧
            (∀ ξ, ξ ∉ Set.Ioo (a - 1 / ((m : ℝ) + 1)) (b + 1 / ((m : ℝ) + 1)) → χ ξ = 0) :=
          fun m => by
            let B : ContDiffBump ((a + b) / 2) :=
              ⟨(b - a) / 2, (b - a) / 2 + 1 / ((m : ℝ) + 1), by linarith,
                by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]⟩
            refine ⟨B, B.contDiff, B.hasCompactSupport, fun ξ => ⟨B.nonneg' ξ, B.le_one⟩,
              fun ξ hξ => B.one_of_mem_closedBall (by
                change |ξ - (a + b) / 2| ≤ (b - a) / 2
                rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]),
              fun ξ hξ => B.zero_of_le_dist (by
                change (b - a) / 2 + 1 / ((m : ℝ) + 1) ≤ |ξ - (a + b) / 2|
                by_contra hlt; rw [not_le, abs_lt] at hlt
                exact hξ ⟨by linarith, by linarith⟩)⟩
        choose χ hχd hχc hχb hχ1 hχ0 using hseq
        have hm0 : ∀ m, ∫ ξ : ℝ,
            ((FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ - 𝓕 (vkFun k) ξ) * ((χ m ξ : ℝ) : ℂ) = 0 :=
          fun m => by
            let ψ : SchwartzMap ℝ ℂ := ((hχc m).comp_left Complex.ofReal_zero).toSchwartzMap
              (Complex.ofRealCLM.contDiff.comp (hχd m))
            have hiA : Integrable (fun ξ => (FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ * ψ ξ) :=
              (Lp.memLp _).integrable_mul (ψ.memLp 2 volume)
            have hiB : Integrable (fun ξ => 𝓕 (vkFun k) ξ * ψ ξ) := by
              refine (ψ.integrable.norm.const_mul (∫ t, ‖vkFun k t‖)).mono'
                ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
                  (by exact continuous_snd.mul continuous_fst) (hvk1 k)).aestronglyMeasurable.mul
                  ψ.continuous.aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right
                (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) (norm_nonneg _)
            change ∫ ξ, (_ - _) * ψ ξ = 0
            simp_rw [sub_mul]; rw [integral_sub hiA hiB, hdiff_zero ψ, sub_self]
        have hlim : Tendsto (fun m => ∫ ξ : ℝ,
            ((FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ - 𝓕 (vkFun k) ξ) * ((χ m ξ : ℝ) : ℂ))
            atTop (𝓝 (∫ ξ : ℝ, Set.indicator (Set.Icc a b)
              (fun ξ => (FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ - 𝓕 (vkFun k) ξ) ξ)) := by
          let dom : ℝ → ℝ := Set.indicator (Set.Ioo (a - 2) (b + 2))
            (fun ξ => ‖(FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ - 𝓕 (vkFun k) ξ‖)
          refine tendsto_integral_filter_of_dominated_convergence dom
            (Eventually.of_forall fun m =>
              ((Lp.aestronglyMeasurable _).sub
                (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
                  (L := innerₗ ℝ) continuous_inner (hvk1 k)).aestronglyMeasurable).mul
                (Complex.continuous_ofReal.comp (hχd m).continuous).aestronglyMeasurable)
            (Eventually.of_forall fun m => Eventually.of_forall fun ξ => ?_)
            ((integrable_indicator_iff measurableSet_Ioo).mpr hgi.norm)
            (Eventually.of_forall fun ξ => ?_)
          · by_cases hξ : ξ ∈ Set.Ioo (a - 1 / ((m : ℝ) + 1)) (b + 1 / ((m : ℝ) + 1))
            · have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
              have hξ' : ξ ∈ Set.Ioo (a - 2) (b + 2) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
              simp only [dom, Set.indicator_of_mem hξ', norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hχb m ξ).1]
              exact mul_le_of_le_one_right (norm_nonneg _) (hχb m ξ).2
            · simp only [hχ0 m ξ hξ, Complex.ofReal_zero, mul_zero, norm_zero]
              exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
          · by_cases hξ : ξ ∈ Set.Icc a b
            · simp [Set.indicator_of_mem hξ, hχ1 _ ξ hξ]
            · rw [Set.indicator_of_notMem hξ]
              have hd : 0 < max (a - ξ) (ξ - b) := (not_and_or.mp hξ).elim
                (fun h => lt_max_of_lt_left (by linarith)) (fun h => lt_max_of_lt_right (by linarith))
              rcases exists_nat_one_div_lt hd with ⟨N, hN⟩
              refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun m hm => ?_)
              have hlt : 1 / ((m : ℝ) + 1) < max (a - ξ) (ξ - b) :=
                lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) hN
              have hnot : ξ ∉ Set.Ioo (a - 1 / ((m : ℝ) + 1)) (b + 1 / ((m : ℝ) + 1)) :=
                fun ⟨hl, hr⟩ => (lt_max_iff.mp hlt).elim (fun _ => by linarith) (fun _ => by linarith)
              simp [hχ0 m ξ hnot]
        rw [← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
        exact tendsto_nhds_unique hlim (by simp [hm0])
      · rw [Set.Ioc_eq_empty (by linarith), setIntegral_empty]
    -- Conclude a.e. zero on every (-N, N], hence everywhere
    have haeN : ∀ N : ℕ, ∀ᵐ ξ ∂(volume.restrict (Set.Ioc (-(N : ℝ)) N)),
        (FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ - 𝓕 (vkFun k) ξ = 0 := fun N => by
      have hgi1 : IntegrableOn (fun ξ => (FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ)
          (Set.Ioc (-(N : ℝ)) N) volume := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (-(N : ℝ)) N)) := ⟨by simp⟩
        exact memLp_one_iff_integrable.mp
          (((Lp.memLp (FT2 ((hvk2 k).toLp (vkFun k)))).restrict _).mono_exponent (by norm_num))
      have hgi : IntegrableOn
          (fun ξ => (FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ - 𝓕 (vkFun k) ξ)
          (Set.Ioc (-(N : ℝ)) N) volume :=
        hgi1.sub ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (L := innerₗ ℝ) continuous_inner (hvk1 k)).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self)
      refine hgi.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
      refine MeasurableSpace.induction_on_inter (borel_eq_generateFrom_Ioc ℝ)
        (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ))
        (by simp)
        (fun t ht => by
          rcases ht with ⟨q₁, q₂, _, rfl⟩
          rw [Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc]; exact hloc _ _)
        (fun t ht ih => by
          have hsum := integral_add_compl ht hgi
          rw [ih, zero_add] at hsum
          rw [hsum, ← setIntegral_univ, Measure.restrict_restrict MeasurableSet.univ,
            Set.univ_inter, hloc])
        (fun f hfd hfm ih => by rw [integral_iUnion hfm hfd hgi.integrableOn]; simp [ih]) s hs
    have hall : ∀ᵐ ξ : ℝ, ∀ N : ℕ, ξ ∈ Set.Ioc (-(N : ℝ)) N →
        (FT2 ((hvk2 k).toLp (vkFun k)) : ℝ → ℂ) ξ = 𝓕 (vkFun k) ξ :=
      ae_all_iff.mpr fun N => (ae_restrict_iff' measurableSet_Ioc).mp
        ((haeN N).mono fun ξ hξ => sub_eq_zero.mp hξ)
    filter_upwards [hall] with ξ hξ
    obtain ⟨N, hN⟩ := exists_nat_gt |ξ|
    rw [← hF ξ]; exact hξ N ⟨by linarith [neg_abs_le ξ], by linarith [le_abs_self ξ]⟩
  have hvk_tend : Tendsto (fun k => (hvk2 k).toLp (vkFun k)) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun k : ℕ => ∫ t : ℝ, ‖vkFun k t - (v : ℝ → ℂ) t‖ ^ 2) atTop (𝓝 0) := by
      have hbd_k : ∀ k : ℕ, ∀ᵐ t : ℝ, ‖‖vkFun k t - (v : ℝ → ℂ) t‖ ^ 2‖ ≤ ‖(v : ℝ → ℂ) t‖ ^ 2 :=
        fun k => Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases ht : t ∈ Set.Ioc (-(k : ℝ)) k <;> simp [vkFun, ht]
      have hpt_t : ∀ᵐ t : ℝ, Tendsto (fun k : ℕ => ‖vkFun k t - (v : ℝ → ℂ) t‖ ^ 2) atTop (𝓝 0) :=
        Eventually.of_forall fun t => by
          obtain ⟨N, hN⟩ := exists_nat_gt |t|
          refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun k hk => ?_)
          have ht : t ∈ Set.Ioc (-(k : ℝ)) k := by
            have : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
            exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
          simp [vkFun, Set.indicator_of_mem ht]
      have hdom0 := tendsto_integral_filter_of_dominated_convergence
        (F := fun k (t : ℝ) => ‖vkFun k t - (v : ℝ → ℂ) t‖ ^ 2)
        (fun t => ‖(v : ℝ → ℂ) t‖ ^ 2)
        (Eventually.of_forall fun k => (((hvk2 k).1.sub (Lp.memLp v).1).norm.pow 2))
        (Eventually.of_forall hbd_k)
        ((Lp.memLp v).integrable_norm_pow (by norm_num)) hpt_t
      simpa only [integral_zero] using hdom0
    have hne : ∀ k, ‖(hvk2 k).toLp (vkFun k) - v‖ =
        Real.sqrt (∫ t : ℝ, ‖vkFun k t - (v : ℝ → ℂ) t‖ ^ 2) := fun k => by
      rw [h2_norm_eq_sqrt]; congr 1; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hvk2 k).toLp (vkFun k)) v, (hvk2 k).coeFn_toLp] with t e1 e2
      rw [e1, Pi.sub_apply, e2]
    have hfn : (fun k => ‖(hvk2 k).toLp (vkFun k) - v‖) = fun k => Real.sqrt (∫ t : ℝ, ‖vkFun k t - (v : ℝ → ℂ) t‖ ^ 2) := funext hne
    rw [hfn]; simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq
  have hft_tend : Tendsto (fun k => FT2 ((hvk2 k).toLp (vkFun k))) atTop (𝓝 (FT2 v)) :=
    FT2.continuous.continuousAt.tendsto.comp hvk_tend
  rcases (tendstoInMeasure_of_tendsto_Lp hft_tend).exists_seq_tendsto_ae with
    ⟨ns, hns, hae_sub⟩
  have hft0 : (FT2 v : ℝ → ℂ) =ᵐ[volume] 0 := by
    have hne0 : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by
      rw [ae_iff]; have h0 : {ξ : ℝ | ¬ ξ ≠ 0} = {(0 : ℝ)} := by ext ξ; simp
      rw [h0]; exact Real.volume_singleton
    filter_upwards [hae_sub, hne0, ae_all_iff.mpr fun j => hvk_ft (ns j)] with ξ h1 hξ h2
    have hpt : Tendsto (fun j => whittakerInt ξ v (ns j)) atTop (𝓝 0) := by
      rw [← hraw0 ξ hξ]
      exact (tendsto_whittakerRaw hξ hv).1.comp
        (tendsto_natCast_atTop_atTop.comp hns.tendsto_atTop)
    exact tendsto_nhds_unique h1 (hpt.congr fun j => (h2 j).symm)
  exact FT2.injective (by
    rw [map_zero]; exact Lp.ext_iff.mpr (hft0.trans (Lp.coeFn_zero ℂ 2 volume).symm))

/-! ### Section 5: Continuous `GL_2(ℝ)`-invariant trilinear form at `n = 2, m = 0, s₀ = 0` -/

private noncomputable def wfnLM {ψ : GLR 2 → ℂ} (M : SmoothWhittakerModel rep0 ψ) :
    M.smoothSub →ₗ[ℂ] (GLR 2 → ℂ) where
  toFun := whittakerFn M
  map_add' u v := funext fun g => by
    unfold whittakerFn
    have hu : rep0.act g u.1 ∈ M.smoothSub := (M.mem_smoothSub _).mpr (isSmooth_actGL g ((M.mem_smoothSub _).mp u.2))
    have hv : rep0.act g v.1 ∈ M.smoothSub := (M.mem_smoothSub _).mpr (isSmooth_actGL g ((M.mem_smoothSub _).mp v.2))
    have huv : rep0.act g (u + v).1 ∈ M.smoothSub := by simpa [map_add] using M.smoothSub.add_mem hu hv
    simp only [Pi.add_apply, dif_pos huv, dif_pos hu, dif_pos hv, ← map_add]; congr 1; ext; simp
  map_smul' c v := funext fun g => by
    unfold whittakerFn
    have hv : rep0.act g v.1 ∈ M.smoothSub := (M.mem_smoothSub _).mpr (isSmooth_actGL g ((M.mem_smoothSub _).mp v.2))
    have hcv : rep0.act g (c • v).1 ∈ M.smoothSub := by simpa [map_smul] using M.smoothSub.smul_mem c hv
    simp only [Pi.smul_apply, smul_eq_mul, dif_pos hcv, dif_pos hv, RingHom.id_apply]
    have hms := M.whittakerFunc.map_smul c ⟨rep0.act g v.1, hv⟩
    rw [smul_eq_mul] at hms; rw [← hms]; congr 1; ext; simp

private noncomputable def wspace1 : WhittakerSpace model1 where
  space := LinearMap.range (wfnLM model1)
  mem_space _ := LinearMap.mem_range

private noncomputable def wspace2 : WhittakerSpace model2 where
  space := LinearMap.range (wfnLM model2)
  mem_space _ := LinearMap.mem_range

private theorem wfnLM1_inj : Function.Injective (wfnLM model1) := fun u v h => by
  rw [← sub_eq_zero, ← map_sub] at h
  exact sub_eq_zero.mp (Subtype.ext (whittakerRaw_injective one_ne_zero (u - v).2 fun g => by
    have := congr_fun h g; rwa [wfnLM, LinearMap.coe_mk, AddHom.coe_mk, (whittakerFn_eq_raw (u - v) g).1] at this))

private theorem wfnLM2_inj : Function.Injective (wfnLM model2) := fun u v h => by
  rw [← sub_eq_zero, ← map_sub] at h
  exact sub_eq_zero.mp (Subtype.ext (whittakerRaw_injective (by norm_num : (-1 : ℝ) ≠ 0) (u - v).2 fun g => by
    have := congr_fun h g; rwa [wfnLM, LinearMap.coe_mk, AddHom.coe_mk, (whittakerFn_eq_raw (u - v) g).2] at this))

private noncomputable def equiv1 : model1.smoothSub ≃ₗ[ℂ] wspace1.space :=
  LinearEquiv.ofInjective (wfnLM model1) wfnLM1_inj

private noncomputable def equiv2 : model2.smoothSub ≃ₗ[ℂ] wspace2.space :=
  LinearEquiv.ofInjective (wfnLM model2) wfnLM2_inj

private theorem memLp_conjH2 (v : H2) :
    MemLp (fun t : ℝ => (starRingEnd ℂ) ((v : ℝ → ℂ) t)) 2 volume :=
  ⟨Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v),
    by simpa [eLpNorm_congr_norm_ae (Eventually.of_forall fun t => Complex.norm_conj _)] using
      (Lp.memLp v).2⟩

private noncomputable def conjH2 (v : H2) : H2 :=
  (memLp_conjH2 v).toLp (fun t : ℝ => (starRingEnd ℂ) ((v : ℝ → ℂ) t))

private theorem conjH2_coeFn (v : H2) :
    (conjH2 v : ℝ → ℂ) =ᵐ[volume] fun t => (starRingEnd ℂ) ((v : ℝ → ℂ) t) :=
  (memLp_conjH2 v).coeFn_toLp

private theorem conjH2_continuous : Continuous conjH2 := by
  refine continuous_iff_continuousAt.mpr fun v₀ => ?_
  rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨ε, hε, fun v hv => ?_⟩
  have heq : dist (conjH2 v) (conjH2 v₀) = dist v v₀ := by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    congr 1; refine eLpNorm_congr_norm_ae ?_
    filter_upwards [Lp.coeFn_sub (conjH2 v) (conjH2 v₀), Lp.coeFn_sub v v₀,
      conjH2_coeFn v, conjH2_coeFn v₀] with t h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, ← map_sub, Complex.norm_conj]
  rwa [heq]

private noncomputable def pairH2 (v₁ v₂ : H2) : ℂ :=
  ∫ t : ℝ, (v₁ : ℝ → ℂ) t * (v₂ : ℝ → ℂ) t

private theorem pairH2_eq_inner (v₁ v₂ : H2) : pairH2 v₁ v₂ = inner ℂ (conjH2 v₁) v₂ := by
  rw [pairH2, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [conjH2_coeFn v₁] with t ht
  rw [ht, RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private theorem conjH2_add (u₁ u₂ : H2) : conjH2 (u₁ + u₂) = conjH2 u₁ + conjH2 u₂ := by
  rw [Lp.ext_iff]
  filter_upwards [conjH2_coeFn (u₁ + u₂), Lp.coeFn_add u₁ u₂,
    Lp.coeFn_add (conjH2 u₁) (conjH2 u₂), conjH2_coeFn u₁, conjH2_coeFn u₂] with t e1 e2 e3 e4 e5
  rw [e1, e2, Pi.add_apply, map_add, e3, Pi.add_apply, e4, e5]

private theorem conjH2_smul (c : ℂ) (u : H2) : conjH2 (c • u) = (starRingEnd ℂ) c • conjH2 u := by
  rw [Lp.ext_iff]
  filter_upwards [conjH2_coeFn (c • u), Lp.coeFn_smul c u,
    Lp.coeFn_smul ((starRingEnd ℂ) c) (conjH2 u), conjH2_coeFn u] with t e1 e2 e3 e4
  rw [e1, e2, Pi.smul_apply, smul_eq_mul, map_mul, e3, Pi.smul_apply, smul_eq_mul, e4]

private theorem pairH2_add_left (u₁ u₂ w : H2) :
    pairH2 (u₁ + u₂) w = pairH2 u₁ w + pairH2 u₂ w := by
  simp only [pairH2_eq_inner, conjH2_add, inner_add_left]

private theorem pairH2_smul_left (c : ℂ) (u w : H2) :
    pairH2 (c • u) w = c * pairH2 u w := by
  simp only [pairH2_eq_inner, conjH2_smul, inner_smul_left, RingHomCompTriple.comp_apply,
    RingHom.id_apply]

private noncomputable def evalLastLM : homogPolySub 2 0 →ₗ[ℂ] ℂ where
  toFun P := evalRealVec P.1 (lastBasisVec 2)
  map_add' P Q := by simp [evalRealVec]
  map_smul' c P := by simp [evalRealVec]

private noncomputable def trilinearL :
    wspace1.space →ₗ[ℂ] wspace2.space →ₗ[ℂ] homogPolySub 2 0 →ₗ[ℂ] ℂ where
  toFun W₁ :=
    { toFun := fun W₂ => pairH2 (equiv1.symm W₁).1 (equiv2.symm W₂).1 • evalLastLM
      map_add' := fun W₂ W₂' => by
        ext P; dsimp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
        simp only [equiv2.symm.map_add, Submodule.coe_add, pairH2_eq_inner, inner_add_right, add_mul]
      map_smul' := fun c W₂ => by
        ext P; dsimp only [LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        simp only [equiv2.symm.map_smul, Submodule.coe_smul, pairH2_eq_inner, inner_smul_right]; ring }
  map_add' W₁ W₁' := by
    ext W₂ P
    change pairH2 (equiv1.symm (W₁ + W₁')).1 (equiv2.symm W₂).1 * evalLastLM P =
      pairH2 (equiv1.symm W₁).1 (equiv2.symm W₂).1 * evalLastLM P +
        pairH2 (equiv1.symm W₁').1 (equiv2.symm W₂).1 * evalLastLM P
    rw [equiv1.symm.map_add, Submodule.coe_add, pairH2_add_left, add_mul]
  map_smul' c W₁ := by
    ext W₂ P
    change pairH2 (equiv1.symm (c • W₁)).1 (equiv2.symm W₂).1 * evalLastLM P =
      c * (pairH2 (equiv1.symm W₁).1 (equiv2.symm W₂).1 * evalLastLM P)
    rw [equiv1.symm.map_smul, Submodule.coe_smul, pairH2_smul_left, mul_assoc]

private theorem trilinearL_apply (W₁ : wspace1.space) (W₂ : wspace2.space)
    (P : homogPolySub 2 0) :
    trilinearL W₁ W₂ P =
      evalRealVec P.1 (lastBasisVec 2) * pairH2 (equiv1.symm W₁).1 (equiv2.symm W₂).1 :=
  mul_comm _ _

private theorem isEquivariant_trilinearL :
    IsEquivariantTrilinear (n := 2) (m := 0) wspace1 wspace2 (0 : ℂ) trilinearL := by
  refine ⟨?_, ?_, ?_⟩
  · let P0 : homogPolySub 2 0 := ⟨1, MvPolynomial.isHomogeneous_one (Fin 2) ℂ⟩
    refine ⟨equiv1 ⟨f0, isSmooth_f0⟩, equiv2 ⟨f0, isSmooth_f0⟩, P0, ?_⟩
    rw [trilinearL_apply]
    rw [equiv1.symm_apply_apply, equiv2.symm_apply_apply]
    simp only [P0, evalRealVec, map_one, one_mul, pairH2, integral_f0_sq]
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  · let _ : TopologicalSpace wspace1.space := whittakerTopology wspace1
    let _ : TopologicalSpace wspace2.space := whittakerTopology wspace2
    let _ : TopologicalSpace (homogPolySub 2 0) := homogPolyTopology 2 0
    have hc1 : Continuous (fun W₁ : wspace1.space => (equiv1.symm W₁).1) := by
      let _ : TopologicalSpace model1.smoothSub := smoothTopology rep0 model1.smoothSub
      rw [continuous_coinduced_dom]
      have : (fun W₁ : wspace1.space => (equiv1.symm W₁).1) ∘
          (fun v : model1.smoothSub => (⟨whittakerFn model1 v, (wspace1.mem_space _).mpr ⟨v, rfl⟩⟩ : wspace1.space)) =
          fun v : model1.smoothSub => v.1 := funext fun v => congr_arg Subtype.val (equiv1.symm_apply_apply v)
      rw [this]
      exact continuous_iInf_dom (i := ([] : List (Matrix (Fin 2) (Fin 2) ℝ))) continuous_induced_dom
    have hc2 : Continuous (fun W₂ : wspace2.space => (equiv2.symm W₂).1) := by
      let _ : TopologicalSpace model2.smoothSub := smoothTopology rep0 model2.smoothSub
      rw [continuous_coinduced_dom]
      have : (fun W₂ : wspace2.space => (equiv2.symm W₂).1) ∘
          (fun v : model2.smoothSub => (⟨whittakerFn model2 v, (wspace2.mem_space _).mpr ⟨v, rfl⟩⟩ : wspace2.space)) =
          fun v : model2.smoothSub => v.1 := funext fun v => congr_arg Subtype.val (equiv2.symm_apply_apply v)
      rw [this]
      exact continuous_iInf_dom (i := ([] : List (Matrix (Fin 2) (Fin 2) ℝ))) continuous_induced_dom
    have hc3 : Continuous (fun P : homogPolySub 2 0 => evalRealVec P.1 (lastBasisVec 2)) :=
      (continuous_apply (lastBasisVec 2)).comp
        (continuous_induced_dom (f := fun P : homogPolySub 2 0 => fun x : Fin 2 → ℝ => evalRealVec P.1 x))
    have hfeq : (fun p : wspace1.space × wspace2.space × homogPolySub 2 0 =>
          trilinearL p.1 p.2.1 p.2.2) =
        fun p => evalRealVec p.2.2.1 (lastBasisVec 2) *
          inner ℂ (conjH2 (equiv1.symm p.1).1) (equiv2.symm p.2.1).1 :=
      funext fun p => by rw [trilinearL_apply, pairH2_eq_inner]
    rw [hfeq]
    exact (hc3.comp (continuous_snd.comp continuous_snd)).mul
      ((conjH2_continuous.comp (hc1.comp continuous_fst)).inner
        (hc2.comp (continuous_fst.comp continuous_snd)))
  · intro g W₁ W₁' W₂ W₂' P P' hW₁ hW₂ hP
    have hrt1 : (equiv1.symm W₁').1 = actGL g (equiv1.symm W₁).1 := by
      let v₁ := equiv1.symm W₁
      let v₁' : model1.smoothSub := ⟨actGL g v₁.1, isSmooth_actGL g v₁.2⟩
      suffices equiv1.symm W₁' = v₁' from congr_arg Subtype.val this
      apply equiv1.injective; rw [equiv1.apply_symm_apply]; apply Subtype.ext
      rw [hW₁, show W₁.1 = whittakerFn model1 v₁ from congr_arg Subtype.val (equiv1.apply_symm_apply W₁).symm]
      ext h
      change rightTransGL g (whittakerFn model1 v₁) h = whittakerFn model1 v₁' h
      rw [rightTransGL, (whittakerFn_eq_raw v₁ (h * g)).1, (whittakerFn_eq_raw v₁' h).1,
        actGL_mul]; rfl
    have hrt2 : (equiv2.symm W₂').1 = actGL g (equiv2.symm W₂).1 := by
      let v₂ := equiv2.symm W₂
      let v₂' : model2.smoothSub := ⟨actGL g v₂.1, isSmooth_actGL g v₂.2⟩
      suffices equiv2.symm W₂' = v₂' from congr_arg Subtype.val this
      apply equiv2.injective; rw [equiv2.apply_symm_apply]; apply Subtype.ext
      rw [hW₂, show W₂.1 = whittakerFn model2 v₂ from congr_arg Subtype.val (equiv2.apply_symm_apply W₂).symm]
      ext h
      change rightTransGL g (whittakerFn model2 v₂) h = whittakerFn model2 v₂' h
      rw [rightTransGL, (whittakerFn_eq_raw v₂ (h * g)).2, (whittakerFn_eq_raw v₂' h).2,
        actGL_mul]; rfl
    have hPeq : evalRealVec P'.1 (lastBasisVec 2) = evalRealVec P.1 (lastBasisVec 2) := by
      have hC : P.1 = MvPolynomial.C (MvPolynomial.coeff 0 P.1) := by
        ext d; by_cases hd : d = 0
        · subst hd; simp
        · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
          by_contra hne
          have hdeg : ∑ i ∈ d.support, d i = 0 := by
            have hp2 : (Finsupp.weight (fun _ : Fin 2 => (1 : ℕ))) d = 0 := P.2 hne
            simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum] using hp2
          rcases Finsupp.ne_iff.mp hd with ⟨i, hi⟩
          exact hi (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j => d j)
            (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)).trans hdeg.le))
      rw [hP, hC]; simp [actPoly, evalRealVec]
    have hpair : pairH2 (actGL g (equiv1.symm W₁).1) (actGL g (equiv2.symm W₂).1) =
        pairH2 (equiv1.symm W₁).1 (equiv2.symm W₂).1 := by
      unfold pairH2
      rw [← integral_rawAct_mul g (equiv1.symm W₁).1 (equiv2.symm W₂).1]
      refine integral_congr_ae ?_
      filter_upwards [actGL_coeFn g (equiv1.symm W₁).1, actGL_coeFn g (equiv2.symm W₂).1] with t e1 e2
      rw [e1, e2]
    rw [trilinearL_apply, trilinearL_apply, hrt1, hrt2, hPeq, hpair, neg_zero,
      Complex.cpow_zero, one_mul]

/-! ### Section 6: Right-invariant Radon measure on `Z N \ GL_2(ℝ)` and divergence -/

private theorem center_gl2_eq {z : GLR 2} (hz : z ∈ centerSubgroup 2) :
    ∃ c : ℝ, c ≠ 0 ∧ z.1 = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [centerSubgroup, Subgroup.mem_center_iff] at hz
  have h1 := congr_arg Units.val (hz (unipGL 1))
  let low : GLR 2 := Matrix.GeneralLinearGroup.mk'' !![1, 0; 1, 1] (by simp [Matrix.det_fin_two])
  have h2 := congr_arg Units.val (hz low)
  have e10 : z.1 1 0 = 0 := by
    have := congr_fun (congr_fun h1 1) 1
    simp [unipGL, Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
  have ed : z.1 0 0 = z.1 1 1 := by
    have := congr_fun (congr_fun h1 0) 1
    simp [unipGL, Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
  have e01 : z.1 0 1 = 0 := by
    have := congr_fun (congr_fun h2 0) 0
    simp [low, Matrix.mul_apply, Fin.sum_univ_two] at this; linarith
  refine ⟨z.1 0 0, fun h0 => gl2_det_ne z (by simp [gl2_det, h0, e10]), ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [e10, e01, ed]

private theorem mkZN_eq_of_row_det {g₁ g₂ : GLR 2} {c : ℝ} (hc : c ≠ 0)
    (hrow : g₁.1 1 0 = c * g₂.1 1 0 ∧ g₁.1 1 1 = c * g₂.1 1 1)
    (hdet : g₁.1.det = c ^ 2 * g₂.1.det) : mkZN g₁ = mkZN g₂ := by
  apply Quot.sound
  let q : GLR 2 := g₁ * g₂⁻¹
  have hqg : q * g₂ = g₁ := inv_mul_cancel_right g₁ g₂
  have hqval : q.1 * g₂.1 = g₁.1 := congr_arg Units.val hqg
  have h10 : q.1 1 0 * g₂.1 0 0 + q.1 1 1 * g₂.1 1 0 = c * g₂.1 1 0 := by
    rw [← hrow.1]; simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hqval 1) 0
  have h11 : q.1 1 0 * g₂.1 0 1 + q.1 1 1 * g₂.1 1 1 = c * g₂.1 1 1 := by
    rw [← hrow.2]; simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hqval 1) 1
  have hq10 : q.1 1 0 = 0 := mul_eq_zero.mp (show q.1 1 0 * g₂.1.det = 0 by
    rw [gl2_det]; linear_combination g₂.1 1 1 * h10 - g₂.1 1 0 * h11) |>.resolve_right (gl2_det_ne g₂)
  have hq11 : q.1 1 1 = c := by
    have : (q.1 1 1 - c) * g₂.1.det = 0 := by
      rw [gl2_det]; linear_combination g₂.1 0 0 * h11 - g₂.1 0 1 * h10
    linarith [(mul_eq_zero.mp this).resolve_right (gl2_det_ne g₂)]
  have hqdet : q.1.det = c ^ 2 := by
    have : q.1.det * g₂.1.det = c ^ 2 * g₂.1.det := by
      rw [← Matrix.det_mul, hqval, hdet]
    exact mul_right_cancel₀ (gl2_det_ne g₂) this
  have hq00 : q.1 0 0 = c := by
    rw [gl2_det, hq10, hq11, mul_zero, sub_zero, sq] at hqdet
    exact mul_right_cancel₀ hc hqdet
  refine ⟨q, ⟨scalarGL c hc, unipGL (q.1 0 1 / c), scalarGL_mem_center c hc,
    unipGL_isUpper _, ?_⟩, hqg.symm⟩
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarGL, unipGL, hq00, hq10, hq11, mul_div_cancel₀ _ hc]

private noncomputable def invAlpha : ZNQuot 2 → ℝ :=
  Quot.lift (fun g : GLR 2 => (g.1 1 0 ^ 2 + g.1 1 1 ^ 2) / |g.1.det|) fun g₁ g₂ h => by
    rcases h with ⟨_, ⟨z, u, hz, hu, rfl⟩, rfl⟩
    rcases center_gl2_eq hz with ⟨c, hc, hzc⟩
    rw [upperUnipotent_eq_unipGL hu]
    have hm : (z * unipGL (u.1 0 1) * g₂).1 = c • (unipGL (u.1 0 1)).1 * g₂.1 := by
      simp [Units.val_mul, hzc]
    have e10 : (z * unipGL (u.1 0 1) * g₂).1 1 0 = c * g₂.1 1 0 := by
      rw [hm]; simp [unipGL, Matrix.mul_apply, Fin.sum_univ_two]
    have e11 : (z * unipGL (u.1 0 1) * g₂).1 1 1 = c * g₂.1 1 1 := by
      rw [hm]; simp [unipGL, Matrix.mul_apply, Fin.sum_univ_two]
    have ed : |(z * unipGL (u.1 0 1) * g₂).1.det| = c ^ 2 * |g₂.1.det| := by
      rw [Units.val_mul, Units.val_mul, hzc, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
        show (unipGL (u.1 0 1)).1.det = 1 by simp [unipGL, Matrix.det_fin_two], mul_one,
        abs_mul, abs_sq]
    rw [e10, e11, ed, show (c * g₂.1 1 0) ^ 2 + (c * g₂.1 1 1) ^ 2 =
      c ^ 2 * (g₂.1 1 0 ^ 2 + g₂.1 1 1 ^ 2) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

private theorem continuous_invAlpha : Continuous invAlpha := by
  refine continuous_quot_lift _ ?_
  have hcval : Continuous (fun g : GLR 2 => (g.1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    Units.continuous_val
  have he : ∀ i j : Fin 2, Continuous (fun g : GLR 2 => g.1 i j) := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hcval)
  exact (((he 1 0).pow 2).add ((he 1 1).pow 2)).div
    (continuous_abs.comp hcval.matrix_det) fun g => abs_ne_zero.mpr (gl2_det_ne g)

private noncomputable def bSign (b : Bool) : ℝ := if b then 1 else -1

private theorem bSign_ne_zero (b : Bool) : bSign b ≠ 0 := by cases b <;> norm_num [bSign]
private theorem abs_bSign (b : Bool) : |bSign b| = 1 := by cases b <;> norm_num [bSign]

private noncomputable def liftRaw (b : Bool) (w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r2 : ℝ := w 0 ^ 2 + w 1 ^ 2
  !![bSign b * w 1 / r2, -(bSign b * w 0) / r2; w 0, w 1]

private theorem liftRaw_det (b : Bool) {w : Fin 2 → ℝ} (hw : w ≠ 0) :
    (liftRaw b w).det = bSign b := by
  have hr2 : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := fun h => hw (by
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    ext i; fin_cases i <;> [exact h0; exact h1])
  simp only [liftRaw, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hr2]; ring

private noncomputable def liftGL (b : Bool) (w : Fin 2 → ℝ) : GLR 2 :=
  open Classical in
  if hw : w = 0 then 1
  else Matrix.GeneralLinearGroup.mk'' (liftRaw b w)
    (by rw [liftRaw_det b hw]; exact (bSign_ne_zero b).isUnit)

private noncomputable def sigmaZN (p : Bool × (Fin 2 → ℝ)) : ZNQuot 2 :=
  mkZN (liftGL p.1 p.2)

private theorem measurable_sigmaZN :
    @Measurable (Bool × (Fin 2 → ℝ)) (ZNQuot 2) _ (borel (ZNQuot 2)) sigmaZN := by
  let _ : MeasurableSpace (ZNQuot 2) := borel (ZNQuot 2)
  have : BorelSpace (ZNQuot 2) := ⟨rfl⟩
  have hS : MeasurableSet {p : Bool × (Fin 2 → ℝ) | p.2 = 0} :=
    (isClosed_eq continuous_snd continuous_const).measurableSet
  have hcont_off : ContinuousOn sigmaZN {p : Bool × (Fin 2 → ℝ) | p.2 = 0}ᶜ := by
    intro p hp
    have hopen : IsOpen {q : Bool × (Fin 2 → ℝ) | q.2 ≠ 0} :=
      isOpen_ne.preimage continuous_snd
    have hlift_c : ContinuousOn (fun q : Bool × (Fin 2 → ℝ) => liftGL q.1 q.2)
        {q | q.2 ≠ 0} := by
      refine (Units.isEmbedding_embedProduct (M := Matrix (Fin 2) (Fin 2) ℝ)).isInducing.continuousOn_iff.mpr ?_
      -- Rewrite both val and inv via liftRaw and its explicit 2x2 inverse.
      suffices hval_c : ContinuousOn (fun q : Bool × (Fin 2 → ℝ) => (liftGL q.1 q.2).1) {q | q.2 ≠ 0} by
        have hinv_c : ContinuousOn (fun q : Bool × (Fin 2 → ℝ) => ((liftGL q.1 q.2)⁻¹).1) {q | q.2 ≠ 0} := by
          have hform : ∀ q : Bool × (Fin 2 → ℝ), q.2 ≠ 0 → ((liftGL q.1 q.2)⁻¹).1 =
              bSign q.1 • !![q.2 1, bSign q.1 * q.2 0 / (q.2 0 ^ 2 + q.2 1 ^ 2);
                             -q.2 0, bSign q.1 * q.2 1 / (q.2 0 ^ 2 + q.2 1 ^ 2)] := fun q hq => by
            have hmul : (liftGL q.1 q.2).1 *
                (bSign q.1 • !![q.2 1, bSign q.1 * q.2 0 / (q.2 0 ^ 2 + q.2 1 ^ 2);
                                -q.2 0, bSign q.1 * q.2 1 / (q.2 0 ^ 2 + q.2 1 ^ 2)]) = 1 := by
              have hr2 : q.2 0 ^ 2 + q.2 1 ^ 2 ≠ 0 := fun h0 => hq (by
                have e0 : q.2 0 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
                have e1 : q.2 1 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
                ext k; fin_cases k <;> [exact e0; exact e1])
              have hbs2 : bSign q.1 ^ 2 = 1 := by cases q.1 <;> simp [bSign]
              have hval : (liftGL q.1 q.2).1 = liftRaw q.1 q.2 := by unfold liftGL; rw [dif_neg hq]; rfl
              rw [hval]; ext i j; fin_cases i <;> fin_cases j <;>
                simp [liftRaw, Matrix.mul_apply, Fin.sum_univ_two] <;>
                (field_simp [hr2]; nlinarith [hbs2])
            have h1 := congr_arg (((liftGL q.1 q.2)⁻¹).1 * ·) hmul
            simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              Matrix.one_mul, Matrix.mul_one] at h1
            exact h1.symm
          refine ContinuousOn.congr ?_ fun q hq => hform q hq
          have hbs : Continuous (fun q : Bool × (Fin 2 → ℝ) => bSign q.1) :=
            (continuous_of_discreteTopology (f := bSign)).comp continuous_fst
          refine hbs.continuousOn.smul (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_)
          fin_cases i <;> fin_cases j <;> dsimp
          · exact ((continuous_apply 1).comp continuous_snd).continuousOn
          · exact (hbs.mul ((continuous_apply 0).comp continuous_snd)).continuousOn.div
                ((((continuous_apply 0).comp continuous_snd).pow 2).add
                  (((continuous_apply 1).comp continuous_snd).pow 2)).continuousOn
                fun q hq h0 => hq (by
                  have e0 : q.2 0 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
                  have e1 : q.2 1 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
                  ext k; fin_cases k <;> [exact e0; exact e1])
          · exact ((continuous_apply 0).comp continuous_snd).neg.continuousOn
          · exact (hbs.mul ((continuous_apply 1).comp continuous_snd)).continuousOn.div
                ((((continuous_apply 0).comp continuous_snd).pow 2).add
                  (((continuous_apply 1).comp continuous_snd).pow 2)).continuousOn
                fun q hq h0 => hq (by
                  have e0 : q.2 0 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
                  have e1 : q.2 1 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
                  ext k; fin_cases k <;> [exact e0; exact e1])
        exact hval_c.prodMk (MulOpposite.continuous_op.comp_continuousOn hinv_c)
      have hraw_c : ContinuousOn (fun q : Bool × (Fin 2 → ℝ) => liftRaw q.1 q.2)
          {q | q.2 ≠ 0} := by
        refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
        have hw0 : Continuous (fun q : Bool × (Fin 2 → ℝ) => q.2 0) :=
          (continuous_apply 0).comp continuous_snd
        have hw1 : Continuous (fun q : Bool × (Fin 2 → ℝ) => q.2 1) :=
          (continuous_apply 1).comp continuous_snd
        have hbs : Continuous (fun q : Bool × (Fin 2 → ℝ) => bSign q.1) :=
          (continuous_of_discreteTopology (f := bSign)).comp continuous_fst
        have hr2 : ∀ q ∈ ({q : Bool × (Fin 2 → ℝ) | q.2 ≠ 0} : Set _),
            q.2 0 ^ 2 + q.2 1 ^ 2 ≠ 0 := fun q hq h0 => hq (by
          have e0 : q.2 0 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
          have e1 : q.2 1 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
          ext k; fin_cases k <;> [exact e0; exact e1])
        fin_cases i <;> fin_cases j <;> dsimp [liftRaw]
        · exact (hbs.mul hw1).continuousOn.div ((hw0.pow 2).add (hw1.pow 2)).continuousOn hr2
        · exact (hbs.mul hw0).neg.continuousOn.div ((hw0.pow 2).add (hw1.pow 2)).continuousOn hr2
        · exact hw0.continuousOn
        · exact hw1.continuousOn
      exact hraw_c.congr fun q hq => by have hne : q.2 ≠ 0 := hq; unfold liftGL; rw [dif_neg hne]; rfl
    exact (continuous_quot_mk.comp_continuousOn hlift_c) p hp
  intro T hT
  open Classical in
  have h1 : sigmaZN ⁻¹' T ∩ {p : Bool × (Fin 2 → ℝ) | p.2 = 0} =
      if mkZN (1 : GLR 2) ∈ T then {p : Bool × (Fin 2 → ℝ) | p.2 = 0} else ∅ := by
    by_cases hm : mkZN (1 : GLR 2) ∈ T
    · rw [if_pos hm]; ext p; simp only [Set.mem_inter_iff, Set.mem_preimage,
        sigmaZN, liftGL]
      exact ⟨fun h => h.2, fun h => ⟨by have h0 : p.2 = 0 := h; rwa [dif_pos h0], h⟩⟩
    · rw [if_neg hm]; ext p; simp only [Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, sigmaZN, liftGL]
      rintro ⟨h1, h2⟩; have h0 : p.2 = 0 := h2; rw [dif_pos h0] at h1; exact hm h1
  have h2 : MeasurableSet (sigmaZN ⁻¹' T ∩ {p | p.2 = 0}ᶜ) := by
      -- ContinuousOn on open U implies preimage of Borel set intersected with U is Borel.
      let U : Set (Bool × (Fin 2 → ℝ)) := {p | p.2 = 0}ᶜ
      have hUo : IsOpen U := (isClosed_eq continuous_snd continuous_const).isOpen_compl
      let fU : U → ZNQuot 2 := fun x => sigmaZN x.1
      have hfUc : Continuous fU := continuousOn_iff_continuous_domRestrict.mp hcont_off
      have hpre : MeasurableSet (fU ⁻¹' T) := hfUc.measurable hT
      have himg : Subtype.val '' (fU ⁻¹' T) = sigmaZN ⁻¹' T ∩ U := by
        ext p; constructor
        · rintro ⟨⟨q, hq⟩, hqT, rfl⟩; exact ⟨hqT, hq⟩
        · rintro ⟨hpT, hpU⟩; exact ⟨⟨p, hpU⟩, hpT, rfl⟩
      rw [← himg]; exact hUo.measurableSet.subtype_image hpre
  have h1m : MeasurableSet (sigmaZN ⁻¹' T ∩ {p : Bool × (Fin 2 → ℝ) | p.2 = 0}) := by
    open Classical in
    by_cases hm : mkZN (1 : GLR 2) ∈ T
    · have : sigmaZN ⁻¹' T ∩ {p : Bool × (Fin 2 → ℝ) | p.2 = 0} = {p | p.2 = 0} := by
        rw [h1, if_pos hm]
      rw [this]; exact hS
    · have : sigmaZN ⁻¹' T ∩ {p : Bool × (Fin 2 → ℝ) | p.2 = 0} = ∅ := by
        rw [h1, if_neg hm]
      rw [this]; exact MeasurableSet.empty
  rw [show sigmaZN ⁻¹' T = (sigmaZN ⁻¹' T ∩ {p | p.2 = 0}) ∪ (sigmaZN ⁻¹' T ∩ {p | p.2 = 0}ᶜ)
    from (Set.inter_union_compl _ _).symm]
  exact h1m.union h2

private noncomputable def nuMeas : Measure (Bool × (Fin 2 → ℝ)) :=
  (Measure.count : Measure Bool).prod (volume : Measure (Fin 2 → ℝ))

private noncomputable def quotMeas : @Measure (ZNQuot 2) (borel (ZNQuot 2)) :=
  let _ : MeasurableSpace (ZNQuot 2) := borel (ZNQuot 2)
  Measure.map sigmaZN nuMeas

private theorem nuMeas_zero_snd : nuMeas {p : Bool × (Fin 2 → ℝ) | p.2 = 0} = 0 := by
  have : {p : Bool × (Fin 2 → ℝ) | p.2 = 0} = (Set.univ : Set Bool) ×ˢ ({0} : Set (Fin 2 → ℝ)) := by
    ext p; simp
  rw [this, nuMeas, Measure.prod_prod, MeasureTheory.measure_singleton, mul_zero]

private theorem isRightInvariant_quotMeas : IsRightInvariantQuotMeasure quotMeas := by
  let _ : MeasurableSpace (ZNQuot 2) := borel (ZNQuot 2)
  have : BorelSpace (ZNQuot 2) := ⟨rfl⟩
  have : SFinite (Measure.count : Measure Bool) := inferInstance
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congr_arg (fun m : Measure (ZNQuot 2) => m Set.univ) h0
    rw [quotMeas, Measure.map_apply measurable_sigmaZN MeasurableSet.univ, Set.preimage_univ,
      Measure.coe_zero, Pi.zero_apply] at this
    let box : Set (Bool × (Fin 2 → ℝ)) :=
      ({true} : Set Bool) ×ˢ (Set.univ.pi fun _ : Fin 2 => Set.Ioc (0 : ℝ) 1)
    have hpos : 0 < nuMeas box := by
      simp [box, nuMeas, Measure.prod_prod, MeasureTheory.volume_pi_pi]
    exact hpos.ne' (measure_mono_null (Set.subset_univ box) this)
  · refine ⟨fun K hK => ?_⟩
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨q₀, hq₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_invAlpha.continuousOn
      let M : ℝ := max (invAlpha q₀) 0
      let B : Set (ZNQuot 2) := invAlpha ⁻¹' Set.Iic M
      have hBm : MeasurableSet B := (isClosed_Iic.preimage continuous_invAlpha).measurableSet
      have hKB : K ⊆ B := fun q hq => (isMaxOn_iff.mp hmax q hq).trans (le_max_left _ _)
      let box : Set (Bool × (Fin 2 → ℝ)) :=
        (Set.univ : Set Bool) ×ˢ (Set.univ.pi fun _ : Fin 2 => Set.Icc (-Real.sqrt M) (Real.sqrt M))
      have hpre : sigmaZN ⁻¹' B ⊆ box := fun ⟨b, w⟩ hbw => by
        refine ⟨trivial, fun i _ => ?_⟩
        by_cases hw : w = 0
        · simp [hw, Real.sqrt_nonneg]
        · have hia : invAlpha (sigmaZN (b, w)) = w 0 ^ 2 + w 1 ^ 2 := by
            have hlval : (liftGL b w).1 = liftRaw b w := by unfold liftGL; rw [dif_neg hw]; rfl
            change ((liftGL b w).1 1 0 ^ 2 + (liftGL b w).1 1 1 ^ 2) / |(liftGL b w).1.det| = _
            rw [hlval, liftRaw_det b hw, abs_bSign, div_one]; simp [liftRaw]
          have hle : w i ^ 2 ≤ M := by
            have h1 : w 0 ^ 2 + w 1 ^ 2 ≤ M := by rw [← hia]; exact hbw
            fin_cases i
            · change w 0 ^ 2 ≤ M; nlinarith [sq_nonneg (w 1)]
            · change w 1 ^ 2 ≤ M; nlinarith [sq_nonneg (w 0)]
          exact abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle)
      calc quotMeas K ≤ quotMeas B := measure_mono hKB
        _ = nuMeas (sigmaZN ⁻¹' B) := Measure.map_apply measurable_sigmaZN hBm
        _ ≤ nuMeas box := measure_mono hpre
        _ < ⊤ := by
            simp only [box, nuMeas, Measure.prod_prod, Measure.count_univ, MeasureTheory.volume_pi_pi]
            exact ENNReal.mul_lt_top (by simp) (ENNReal.prod_lt_top fun _ _ => measure_Icc_lt_top)
  · intro h r hr
    have hrc : Continuous r := by
      rw [continuous_def]; intro U hU
      change IsOpen (mkZN ⁻¹' (r ⁻¹' U))
      have : mkZN ⁻¹' (r ⁻¹' U) = (fun g : GLR 2 => mkZN (g * h)) ⁻¹' U := by
        ext g; simp [hr g]
      rw [this]; exact hU.preimage (continuous_quot_mk.comp (continuous_id.mul continuous_const))
    let negB : Bool := open Classical in if h.1.det < 0 then true else false
    let fB : Bool → Bool := fun b => xor b negB
    let s : ℝ := (Real.sqrt |h.1.det|)⁻¹
    have hsp : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (gl2_det_ne h)))
    let Th : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      s • Matrix.vecMulLinear h.1
    have hTh_det : |LinearMap.det Th| = 1 := by
      have hvecdet : LinearMap.det (Matrix.vecMulLinear h.1) = h.1.det := by
        rw [← LinearMap.det_toMatrix' (Matrix.vecMulLinear h.1)]
        have : LinearMap.toMatrix' (Matrix.vecMulLinear h.1) = h.1ᵀ := by
          ext i j; simp [LinearMap.toMatrix'_apply, Matrix.vecMul]
        rw [this, Matrix.det_transpose]
      rw [show LinearMap.det Th = s ^ 2 * h.1.det by
        simp [Th, LinearMap.det_smul, hvecdet]]
      rw [abs_mul, abs_of_pos (pow_pos hsp 2)]
      simp only [s, inv_pow, Real.sq_sqrt (abs_nonneg _),
        inv_mul_cancel₀ (abs_ne_zero.mpr (gl2_det_ne h))]
    have hmapB : Measure.map fB Measure.count = (Measure.count : Measure Bool) := by
      have hbij : Function.Bijective fB := by
        refine ⟨fun a b e => ?_, fun b => ⟨xor b (negB), ?_⟩⟩
        · dsimp only [fB] at e
          cases negB <;> cases a <;> cases b <;> simp_all
        · dsimp only [fB]; cases negB <;> cases b <;> rfl
      ext S hSm; rw [Measure.map_apply Measurable.of_discrete hSm,
        Measure.count_apply_finite _ (Set.toFinite _),
        Measure.count_apply_finite _ (Set.toFinite _)]
      congr 1
      exact Finset.card_bij (fun a _ => fB a) (fun a ha => by simpa using ha)
        (fun _ _ _ _ e => hbij.1 e) fun b hb =>
          let ⟨a, ha⟩ := hbij.2 b; ⟨a, by simpa [ha] using hb, ha⟩
    have hThm : Measurable (Th : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :=
      (LinearMap.toContinuousLinearMap Th).measurable
    have hmapW : Measure.map (Th : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (volume : Measure (Fin 2 → ℝ)) = volume := by
      have hdet0 : LinearMap.det Th ≠ 0 := fun e => by simp [e] at hTh_det
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet0, abs_inv, hTh_det, inv_one,
        ENNReal.ofReal_one, one_smul]
    have hmapProd : Measure.map (Prod.map fB (Th : (Fin 2 → ℝ) → (Fin 2 → ℝ))) nuMeas = nuMeas := by
      dsimp [nuMeas]
      rw [← Measure.map_prod_map Measure.count volume Measurable.of_discrete hThm, hmapB, hmapW]
    have hae_comm : (r ∘ sigmaZN) =ᵐ[nuMeas] (sigmaZN ∘ Prod.map fB Th) := by
      filter_upwards [compl_mem_ae_iff.mpr nuMeas_zero_snd] with ⟨b, w⟩ hw
      change r (mkZN (liftGL b w)) = mkZN (liftGL (fB b) (Th w))
      have hw' : w ≠ 0 := hw
      have hTw : Th w ≠ 0 := fun h0 => hw' (by
        have heq : s • (w ᵥ* h.1) = 0 := h0
        have hwh : w ᵥ* h.1 = 0 := (smul_eq_zero.mp heq).resolve_left hsp.ne'
        have : w = 0 := by
          calc w = w ᵥ* (h.1 * h⁻¹.1) := by
                rw [show h.1 * h⁻¹.1 = 1 from congr_arg Units.val (mul_inv_cancel h), Matrix.vecMul_one]
            _ = (w ᵥ* h.1) ᵥ* h⁻¹.1 := (Matrix.vecMul_vecMul _ _ _).symm
            _ = 0 := by simp [hwh]
        exact this)
      rw [hr]
      refine mkZN_eq_of_row_det (c := Real.sqrt |h.1.det|)
        (Real.sqrt_pos.mpr (abs_pos.mpr (gl2_det_ne h))).ne' ?_ ?_
      · have hv1 : (liftGL b w).1 = liftRaw b w := by unfold liftGL; rw [dif_neg hw']; rfl
        have hv2 : (liftGL (fB b) (Th w)).1 = liftRaw (fB b) (Th w) := by
          unfold liftGL; rw [dif_neg hTw]; rfl
        rw [Units.val_mul, hv1, hv2]
        have hrow : ∀ j : Fin 2, (liftRaw b w * h.1) 1 j = (w ᵥ* h.1) j := fun j => by
          simp [liftRaw, Matrix.mul_apply, Matrix.vecMul, Fin.sum_univ_two]
        have hrow2 : ∀ j : Fin 2, (liftRaw (fB b) (Th w)) 1 j = s * (w ᵥ* h.1) j := fun j => by
          fin_cases j <;> simp [liftRaw, Th]
        have hs' : Real.sqrt |h.1.det| * s = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (abs_pos.mpr (gl2_det_ne h))).ne'
        rw [hrow 0, hrow 1, hrow2 0, hrow2 1, ← mul_assoc, ← mul_assoc, hs', one_mul, one_mul]
        exact ⟨rfl, rfl⟩
      · have hv1 : (liftGL b w).1 = liftRaw b w := by unfold liftGL; rw [dif_neg hw']; rfl
        have hv2 : (liftGL (fB b) (Th w)).1 = liftRaw (fB b) (Th w) := by
          unfold liftGL; rw [dif_neg hTw]; rfl
        rw [Units.val_mul, Matrix.det_mul, hv1, hv2, liftRaw_det b hw', liftRaw_det (fB b) hTw,
          Real.sq_sqrt (abs_nonneg _)]
        rcases lt_or_gt_of_ne (gl2_det_ne h) with hlt | hgt
        · have hd : negB = true := if_pos hlt
          rw [abs_of_neg hlt]; cases b <;> simp [fB, hd, bSign]
        · have hd : negB = false := if_neg hgt.not_gt
          rw [abs_of_pos hgt]; cases b <;> simp [fB, hd, bSign]
    dsimp [quotMeas]
    rw [Measure.map_map hrc.measurable measurable_sigmaZN, Measure.map_congr hae_comm,
      ← Measure.map_map measurable_sigmaZN (Measurable.of_discrete.prodMap hThm), hmapProd]

theorem not_mo81118Prop : ¬ (type_of% @OMA.S_mo_81118.main) := by
  let _ : MeasurableSpace (ZNQuot 2) := borel (ZNQuot 2)
  intro hmo
  let W₁ : wspace1.space := equiv1 ⟨f0, isSmooth_f0⟩
  let W₂ : wspace2.space := equiv2 ⟨f0, isSmooth_f0⟩
  let P₀ : homogPolySub 2 0 := ⟨1, MvPolynomial.isHomogeneous_one (Fin 2) ℂ⟩
  rcases hmo 2 0 (by omega) H2 H2 rep0 rep0 psiStd isGeneric_psiStd model1 model2
    wspace1 wspace2 (0 : ℂ) trilinearL isEquivariant_trilinearL quotMeas
    isRightInvariant_quotMeas W₁ W₂ P₀ with ⟨F, hF, hFint⟩
  have hfin : ∫⁻ p, ‖F (sigmaZN p)‖ₑ ∂nuMeas < ⊤ := by
    have heq : ∫⁻ p, ‖F (sigmaZN p)‖ₑ ∂nuMeas = ∫⁻ q, ‖F q‖ₑ ∂quotMeas :=
      (lintegral_map' hFint.aestronglyMeasurable.enorm measurable_sigmaZN.aemeasurable).symm
    rw [heq]; exact hFint.2
  have hval_true : ∀ w : Fin 2 → ℝ, Real.exp 24 ≤ w 0 ^ 2 + w 1 ^ 2 →
      ENNReal.ofReal ((w 0 ^ 2 + w 1 ^ 2)⁻¹) ≤ ‖F (sigmaZN (true, w))‖ₑ := fun w hR2 => by
    let r2 : ℝ := w 0 ^ 2 + w 1 ^ 2
    have hr2p : 0 < r2 := lt_of_lt_of_le (Real.exp_pos 24) hR2
    have hw : w ≠ 0 := fun h0 => by simp [r2, h0] at hr2p
    let R : ℝ := Real.sqrt r2
    have hRp : 0 < R := Real.sqrt_pos.mpr hr2p
    let a : ℝ := r2⁻¹
    have hap : 0 < a := inv_pos.mpr hr2p
    have hale : a ≤ Real.exp (-24) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 24) hR2
    let kwMat : Matrix (Fin 2) (Fin 2) ℝ := !![w 1 / R, -(w 0 / R); w 0 / R, w 1 / R]
    have hkw_orth : kwMat * kwMatᵀ = 1 := by
      have hsq : R ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt hr2p.le
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [kwMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
        (field_simp [hRp.ne']; linarith)
    have hkw_u : IsUnit kwMat.det := by
      have : kwMat.det ^ 2 = 1 := by
        simpa [sq, Matrix.det_mul, Matrix.det_transpose] using congr_arg Matrix.det hkw_orth
      exact isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at this
    let kw : GLR 2 := Matrix.GeneralLinearGroup.mk'' kwMat hkw_u
    have hdecomp : liftGL true w = scalarGL R hRp.ne' * (diagGL a hap.ne' * kw) := by
      have hsq : R ^ 2 = r2 := Real.sq_sqrt hr2p.le
      apply Units.ext
      have hlval : (liftGL true w).1 = liftRaw true w := by unfold liftGL; rw [dif_neg hw]; rfl
      have hkwv : kw.1 = kwMat := rfl
      have hscv : (scalarGL R hRp.ne').1 = !![R, 0; 0, R] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL]
      have hdgv : (diagGL a hap.ne').1 = !![a, 0; 0, 1] := rfl
      rw [hlval, Units.val_mul, Units.val_mul, hscv, hdgv, hkwv]
      have hr2d : r2 = w 0 ^ 2 + w 1 ^ 2 := rfl
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [liftRaw, bSign, kwMat, a, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [hRp.ne', hr2p.ne']; rw [← hr2d, mul_div_cancel_right₀ _ hr2p.ne']
      · field_simp [hRp.ne', hr2p.ne']; rw [← hr2d, mul_div_cancel_right₀ _ hr2p.ne']
      · field_simp [hRp.ne']
      · field_simp [hRp.ne']
    have hact_eq : actGL (liftGL true w) f0 = actGL (diagGL a hap.ne') f0 := by
      have e1 : actGL (liftGL true w) f0 = actGL (scalarGL R hRp.ne') (actGL (diagGL a hap.ne' * kw) f0) := by
        rw [hdecomp, actGL_mul]; rfl
      have e2 : actGL (diagGL a hap.ne' * kw) f0 = actGL (diagGL a hap.ne') (actGL kw f0) := by
        rw [actGL_mul]; rfl
      rw [e1, actGL_scalar hRp.ne', e2, actGL_orth_f0 kw hkw_orth]
    let f0s : smoothSub0 := ⟨f0, isSmooth_f0⟩
    have hW1 : W₁.1 (liftGL true w) = ((Real.sqrt a : ℝ) : ℂ) * whittakerRaw a f0 := by
      have e := (whittakerFn_eq_raw f0s (liftGL true w)).1
      change whittakerFn model1 f0s (liftGL true w) = _
      rw [e, hact_eq, whittakerRaw_diag one_ne_zero hap.ne' isSmooth_f0, abs_of_pos hap, one_mul]
    have hW2 : W₂.1 (liftGL true w) = star (W₁.1 (liftGL true w)) := by
      change whittakerFn model2 f0s (liftGL true w) = star (whittakerFn model1 f0s (liftGL true w))
      rw [(whittakerFn_eq_raw f0s _).2, (whittakerFn_eq_raw f0s _).1, whittakerRaw_f0_conj]
    have hFeq : F (sigmaZN (true, w)) = W₁.1 (liftGL true w) * star (W₁.1 (liftGL true w)) := by
      simpa [sigmaZN, P₀, evalRealVec, hW2] using hF (liftGL true w)
    have hlow1 : Real.sqrt a ≤ ‖W₁.1 (liftGL true w)‖ := by
      rw [hW1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg a)]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg a)
        ((whittakerRaw_f0_lower hap hale).trans (Complex.re_le_norm _))
    rw [← ofReal_norm, hFeq, norm_mul, norm_star]
    refine ENNReal.ofReal_le_ofReal ?_
    calc r2⁻¹ = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt hap.le).symm
      _ ≤ ‖W₁.1 (liftGL true w)‖ * ‖W₁.1 (liftGL true w)‖ :=
          mul_le_mul hlow1 hlow1 (Real.sqrt_nonneg a) (norm_nonneg _)
  let ck : ℕ → ℝ := fun k => (2 : ℝ) ^ k * Real.exp 12
  let Bk : ℕ → Set (Bool × (Fin 2 → ℝ)) := fun k =>
    ({true} : Set Bool) ×ˢ (Set.univ.pi fun _ : Fin 2 => Set.Ioc (ck k) (2 * ck k))
  have hBm : ∀ k, MeasurableSet (Bk k) := fun k =>
    MeasurableSet.prod (by trivial : MeasurableSet ({true} : Set Bool))
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
  have hBdisj : Pairwise (Function.onFun Disjoint Bk) := fun i j hij => by
    change Disjoint (Bk i) (Bk j); rw [Set.disjoint_left]
    rintro ⟨_, w⟩ hi hj
    have hi0 : w 0 ∈ Set.Ioc (ck i) (2 * ck i) := hi.2 0 trivial
    have hj0 : w 0 ∈ Set.Ioc (ck j) (2 * ck j) := hj.2 0 trivial
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : 2 * ck i ≤ ck j := by
        dsimp [ck]; rw [show 2 * ((2 : ℝ) ^ i * Real.exp 12) = (2 : ℝ) ^ (i + 1) * Real.exp 12 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) (by positivity)
      linarith [hi0.2, hj0.1]
    · have : 2 * ck j ≤ ck i := by
        dsimp [ck]; rw [show 2 * ((2 : ℝ) ^ j * Real.exp 12) = (2 : ℝ) ^ (j + 1) * Real.exp 12 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hgt) (by positivity)
      linarith [hj0.2, hi0.1]
  have hBlow : ∀ k : ℕ, ENNReal.ofReal (1 / 8) ≤ ∫⁻ p in Bk k, ‖F (sigmaZN p)‖ₑ ∂nuMeas := fun k => by
    have hckp : 0 < ck k := by dsimp [ck]; positivity
    have hpt : ∀ p ∈ Bk k, ENNReal.ofReal ((8 * ck k ^ 2)⁻¹) ≤ ‖F (sigmaZN p)‖ₑ := by
      rintro ⟨b, w⟩ ⟨hb, hw⟩
      simp only [Set.mem_singleton_iff] at hb; subst hb
      have hw0 := hw 0 trivial; have hw1 := hw 1 trivial
      have hge : Real.exp 24 ≤ w 0 ^ 2 + w 1 ^ 2 := by
        have h1 : Real.exp 12 ≤ ck k := by
          dsimp [ck]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        have h2 : Real.exp 24 = Real.exp 12 ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith [hw0.1, hw1.1, Real.exp_pos 12]
      have hle : w 0 ^ 2 + w 1 ^ 2 ≤ 8 * ck k ^ 2 := by nlinarith [hw0.1, hw0.2, hw1.1, hw1.2]
      exact (ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith [Real.exp_pos 24]) hle)).trans
        (hval_true w hge)
    have hvol : nuMeas (Bk k) = ENNReal.ofReal (ck k ^ 2) := by
      simp only [Bk, nuMeas, Measure.prod_prod, Measure.count_singleton, one_mul,
        MeasureTheory.volume_pi_pi, Fin.prod_univ_two, Real.volume_Ioc,
        show 2 * ck k - ck k = ck k by ring, ← ENNReal.ofReal_mul hckp.le, sq]
    calc ENNReal.ofReal (1 / 8)
        = ENNReal.ofReal ((8 * ck k ^ 2)⁻¹) * nuMeas (Bk k) := by
          rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hckp.ne']
      _ = ∫⁻ _ in Bk k, ENNReal.ofReal ((8 * ck k ^ 2)⁻¹) ∂nuMeas := by simp
      _ ≤ ∫⁻ p in Bk k, ‖F (sigmaZN p)‖ₑ ∂nuMeas := setLIntegral_mono' (hBm k) hpt
  have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ p, ‖F (sigmaZN p)‖ₑ ∂nuMeas := by
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (1 / 8) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne').symm
      _ ≤ ∑' k : ℕ, ∫⁻ p in Bk k, ‖F (sigmaZN p)‖ₑ ∂nuMeas := ENNReal.tsum_le_tsum hBlow
      _ = ∫⁻ p in ⋃ k, Bk k, ‖F (sigmaZN p)‖ₑ ∂nuMeas :=
          (lintegral_iUnion hBm hBdisj _).symm
      _ ≤ ∫⁻ p, ‖F (sigmaZN p)‖ₑ ∂nuMeas := setLIntegral_le_lintegral _ _
  exact hfin.not_ge htop

end Mo81118Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81118.main) :=
  Mo81118Proof.not_mo81118Prop
