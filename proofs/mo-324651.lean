import OMAStatements.S_mo_324651

open OMA.S_mo_324651
open MeasureTheory Set Filter Topology
open scoped unitInterval ENNReal InnerProductSpace BoundedContinuousFunction

namespace OMA.P_mo_324651

noncomputable section

-- Section 1: Basic measure theory on unitInterval and properties of cut and primitive

lemma image_subtype_val_Icc (x y : I) :
    Subtype.val '' Icc x y = Icc (x : ℝ) (y : ℝ) := by
  ext r
  simp only [mem_image, mem_Icc, Subtype.exists]
  constructor
  · rintro ⟨t, _, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨r, ⟨x.2.1.trans h1, h2.trans y.2.2⟩, ⟨h1, h2⟩, rfl⟩

lemma image_subtype_val_Ioc (x y : I) :
    Subtype.val '' Ioc x y = Ioc (x : ℝ) (y : ℝ) := by
  ext r
  simp only [mem_image, mem_Ioc, Subtype.exists]
  constructor
  · rintro ⟨t, _, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨r, ⟨x.2.1.trans h1.le, h2.trans y.2.2⟩, ⟨h1, h2⟩, rfl⟩

lemma setIntegral_subtype_eq {s : Set I} (f : ℝ → ℂ) :
    ∫ t in s, f (t : ℝ) = ∫ r in Subtype.val '' s, f r := by
  have hmeas : MeasurableEmbedding ((↑) : I → ℝ) := unitInterval.measurableEmbedding_coe
  have hmp := unitInterval.measurePreserving_coe
  have hpre : ((↑) : I → ℝ) ⁻¹' (Subtype.val '' s) = s :=
    Set.preimage_image_eq s Subtype.val_injective
  calc ∫ t in s, f (t : ℝ)
      = ∫ t in ((↑) : I → ℝ) ⁻¹' (Subtype.val '' s), f (t : ℝ) := by rw [hpre]
    _ = ∫ r in Subtype.val '' s, f r ∂(Measure.map Subtype.val volume) :=
        (hmeas.setIntegral_map (μ := volume) (s := Subtype.val '' s) f).symm
    _ = ∫ r in Subtype.val '' s, f r ∂(volume.restrict I) := by rw [hmp.map_eq]
    _ = ∫ r in Subtype.val '' s, f r := by
        rw [Measure.restrict_restrict_of_subset]
        rintro r ⟨t, _, rfl⟩
        exact t.2

lemma isOpenPosMeasure_unitInterval : Measure.IsOpenPosMeasure (volume : Measure I) := by
  refine ⟨fun U hU hne => ?_⟩
  rcases hne with ⟨x, hx⟩
  rw [Metric.isOpen_iff] at hU
  rcases hU x hx with ⟨ε, hε, hball⟩
  have h1 : (0 : ℝ) < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  set δ := min (ε / 2) (1 / 2)
  have hsub : ∃ p q : I, (p : ℝ) < (q : ℝ) ∧ Icc p q ⊆ U := by
    by_cases hx_le : (x : ℝ) ≤ 1 / 2
    · refine ⟨x, ⟨(x : ℝ) + δ, by linarith [x.2.1], by linarith [min_le_right (ε / 2) (1 / 2)]⟩,
        by simp [h1], fun y hy => hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ (y : ℝ) from hy.1))]
      have hy2 : (y : ℝ) ≤ (x : ℝ) + δ := hy.2
      linarith [min_le_left (ε / 2) (1 / 2)]
    · push Not at hx_le
      refine ⟨⟨(x : ℝ) - δ, by linarith [min_le_right (ε / 2) (1 / 2)], by linarith [x.2.2]⟩, x,
        by simp [h1], fun y hy => hball ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr (show (y : ℝ) ≤ (x : ℝ) from hy.2))]
      have hy1 : (x : ℝ) - δ ≤ (y : ℝ) := hy.1
      linarith [min_le_left (ε / 2) (1 / 2)]
  rcases hsub with ⟨p, q, hpq, hIcc⟩
  have hpos : (0 : ℝ≥0∞) < volume (Icc p q) := by
    rw [unitInterval.volume_apply, image_subtype_val_Icc, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hpq)
  exact ne_of_gt (lt_of_lt_of_le hpos (measure_mono hIcc))

lemma cut_coe_ae (x : I) :
    (cut x : I → ℂ) =ᵐ[volume] (Iic x).indicator (fun _ => (1 : ℂ)) := by
  simpa [cut] using indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := (volume : Measure I))
    (hs := measurableSet_Iic) (hμs := by finiteness) (c := (1 : ℂ))

lemma cut_inner_eq_setIntegral (x : I) (g : L2I) :
    ⟪cut x, g⟫_ℂ = ∫ t in Iic x, g t := by
  rw [L2.inner_def]
  have h_ae : (fun t : I => ⟪(cut x : I → ℂ) t, (g : I → ℂ) t⟫_ℂ) =ᵐ[volume]
      (Iic x).indicator (fun t : I => (g : I → ℂ) t) := by
    filter_upwards [cut_coe_ae x] with t ht
    rw [ht]
    by_cases htx : t ∈ Iic x
    · simp [htx]
    · simp [htx]
  rw [integral_congr_ae h_ae, integral_indicator measurableSet_Iic]

lemma primitive_eq_setIntegral (g : L2I) (x : I) :
    primitive g x = ∫ t in Iic x, g t :=
  cut_inner_eq_setIntegral x g

lemma primitive_zero (g : L2I) : primitive g 0 = 0 := by
  rw [primitive_eq_setIntegral]
  have hIic : Iic (0 : I) = {0} := by
    ext t
    exact ⟨fun h => le_antisymm h t.2.1, fun h => le_of_eq h⟩
  rw [hIic, Measure.restrict_eq_zero.mpr (measure_singleton 0), integral_zero_measure]

lemma primitive_one_of_mem_dirichlet (u : Dirichlet) : primitive u 1 = 0 := by
  simpa [primitive, Dirichlet] using u.2

lemma primitive_add (g h : L2I) (x : I) :
    primitive (g + h) x = primitive g x + primitive h x := by
  simp [primitive, inner_add_right]

lemma primitive_smul (c : ℂ) (g : L2I) (x : I) :
    primitive (c • g) x = c * primitive g x := by
  simp [primitive, inner_smul_right]

lemma norm_cut_le_one (x : I) : ‖cut x‖ ≤ 1 := by
  rw [cut, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [norm_one, one_mul, mul_one, ENNReal.toReal_ofNat, Measure.real]
  have hvol : volume (Iic x) ≤ 1 := by
    calc volume (Iic x) ≤ volume (univ : Set I) := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hle : (volume (Iic x)).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hvol
  calc (volume (Iic x)).toReal ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hle (by positivity)
    _ = 1 := Real.one_rpow _

lemma norm_cut_sub_le (x y : I) :
    ‖cut x - cut y‖ ≤ Real.sqrt |(x : ℝ) - (y : ℝ)| := by
  have hsq : ‖cut x - cut y‖ ^ 2 ≤ |(x : ℝ) - (y : ℝ)| := by
    have hnorm : ‖cut x - cut y‖ ^ 2 = RCLike.re ⟪cut x - cut y, cut x - cut y⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]
    rw [hnorm, L2.inner_def]
    have h_ae2 : (fun t : I => ⟪(cut x - cut y : L2I) t, (cut x - cut y : L2I) t⟫_ℂ) =ᵐ[volume]
        (fun t : I => (symmDiff (Iic x) (Iic y)).indicator (fun _ => (1 : ℂ)) t) := by
      filter_upwards [Lp.coeFn_sub (cut x) (cut y), cut_coe_ae x, cut_coe_ae y] with t hsub hx hy
      rw [hsub, Pi.sub_apply, hx, hy]
      by_cases htx : t ∈ Iic x <;> by_cases hty : t ∈ Iic y
      · have hnot : t ∉ symmDiff (Iic x) (Iic y) := by
          rw [Set.mem_symmDiff]; tauto
        simp [htx, hty, hnot]
      · have hmem : t ∈ symmDiff (Iic x) (Iic y) := Or.inl ⟨htx, hty⟩
        simp [htx, hty, hmem]
      · have hmem : t ∈ symmDiff (Iic x) (Iic y) := Or.inr ⟨hty, htx⟩
        simp [htx, hty, hmem]
      · have hnot : t ∉ symmDiff (Iic x) (Iic y) := by
          rw [Set.mem_symmDiff]; tauto
        simp [htx, hty, hnot]
    rw [integral_congr_ae h_ae2,
      integral_indicator (measurableSet_Iic.symmDiff measurableSet_Iic),
      setIntegral_const]
    simp only [Complex.real_smul, mul_one, RCLike.re_to_complex, Complex.ofReal_re, Measure.real]
    have hvol : volume (symmDiff (Iic x) (Iic y)) = ENNReal.ofReal |(x : ℝ) - (y : ℝ)| := by
      rcases le_total x y with hxy | hyx
      · have hsd : symmDiff (Iic x) (Iic y) = Ioc x y := by
          ext t
          simp only [symmDiff, mem_union, mem_diff, mem_Iic, mem_Ioc]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact absurd (h1.trans hxy) h2
            · exact ⟨not_le.mp h2, h1⟩
          · rintro ⟨h1, h2⟩
            exact Or.inr ⟨h2, not_le.mpr h1⟩
        rw [hsd, unitInterval.volume_apply, image_subtype_val_Ioc, Real.volume_Ioc,
          abs_of_nonpos (sub_nonpos.mpr (show (x : ℝ) ≤ (y : ℝ) from hxy)), neg_sub]
      · have hsd : symmDiff (Iic x) (Iic y) = Ioc y x := by
          ext t
          simp only [symmDiff, mem_union, mem_diff, mem_Iic, mem_Ioc]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨not_le.mp h2, h1⟩
            · exact absurd (h1.trans hyx) h2
          · rintro ⟨h1, h2⟩
            exact Or.inl ⟨h2, not_le.mpr h1⟩
        rw [hsd, unitInterval.volume_apply, image_subtype_val_Ioc, Real.volume_Ioc,
          abs_of_nonneg (sub_nonneg.mpr (show (y : ℝ) ≤ (x : ℝ) from hyx))]
    rw [hvol, ENNReal.toReal_ofReal (abs_nonneg _)]
  calc ‖cut x - cut y‖ = Real.sqrt (‖cut x - cut y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt |(x : ℝ) - (y : ℝ)| := Real.sqrt_le_sqrt hsq

lemma norm_primitive_sub_le (g : L2I) (x y : I) :
    ‖primitive g x - primitive g y‖ ≤ Real.sqrt |(x : ℝ) - (y : ℝ)| * ‖g‖ := by
  have hsub : primitive g x - primitive g y = ⟪cut x - cut y, g⟫_ℂ := by
    simp [primitive, inner_sub_left]
  rw [hsub]
  calc ‖⟪cut x - cut y, g⟫_ℂ‖ ≤ ‖cut x - cut y‖ * ‖g‖ := norm_inner_le_norm _ _
    _ ≤ Real.sqrt |(x : ℝ) - (y : ℝ)| * ‖g‖ :=
        mul_le_mul_of_nonneg_right (norm_cut_sub_le x y) (norm_nonneg g)

lemma norm_primitive_le (g : L2I) (x : I) : ‖primitive g x‖ ≤ ‖g‖ := by
  calc ‖primitive g x‖ = ‖⟪cut x, g⟫_ℂ‖ := rfl
    _ ≤ ‖cut x‖ * ‖g‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (norm_cut_le_one x) (norm_nonneg g)
    _ = ‖g‖ := one_mul _

lemma continuous_primitive (g : L2I) : Continuous (primitive g) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hg : ‖g‖ = 0
  · refine ⟨1, zero_lt_one, fun y _ => ?_⟩
    have h0 : ‖primitive g y - primitive g x‖ ≤ 0 := by
      simpa [hg] using norm_primitive_sub_le g y x
    have h1 : dist (primitive g y) (primitive g x) = 0 := by
      rw [dist_eq_norm]
      exact le_antisymm h0 (norm_nonneg _)
    linarith
  · have hgpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg)
    refine ⟨(ε / (2 * ‖g‖)) ^ 2, by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm]
    have hdist : |(y : ℝ) - (x : ℝ)| < (ε / (2 * ‖g‖)) ^ 2 := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hy
    have hsqrt : Real.sqrt |(y : ℝ) - (x : ℝ)| < ε / (2 * ‖g‖) := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hdist
    calc ‖primitive g y - primitive g x‖
        ≤ Real.sqrt |(y : ℝ) - (x : ℝ)| * ‖g‖ := norm_primitive_sub_le g y x
      _ < (ε / (2 * ‖g‖)) * ‖g‖ := mul_lt_mul_of_pos_right hsqrt hgpos
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

lemma primitive_injective : Function.Injective primitive := by
  intro g₁ g₂ h
  suffices h0 : g₁ - g₂ = 0 from sub_eq_zero.mp h0
  set g : L2I := g₁ - g₂
  have hprim : ∀ x : I, ∫ t in Iic x, g t = 0 := by
    intro x
    have hx : ⟪cut x, g₁⟫_ℂ = ⟪cut x, g₂⟫_ℂ := congr_fun h x
    rw [← primitive_eq_setIntegral, show g = g₁ - g₂ from rfl]
    simp [primitive, inner_sub_right, hx]
  have hint : Integrable (g : I → ℂ) (volume : Measure I) := (Lp.memLp g).integrable one_le_two
  have hset : ∀ s : Set I, MeasurableSet s → ∫ t in s, g t = 0 := by
    intro s hs
    have hgen : (inferInstance : MeasurableSpace I) = MeasurableSpace.generateFrom (range Iic) := by
      rw [BorelSpace.measurable_eq (α := I), borel_eq_generateFrom_Iic]
    refine MeasurableSpace.induction_on_inter hgen isPiSystem_Iic ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro _ ⟨x, rfl⟩
      exact hprim x
    · intro t ht hti
      have huniv : ∫ x : I, g x = 0 := by
        have h1 : (Iic (1 : I)) = univ := by
          ext x
          simp only [mem_Iic, mem_univ, iff_true]
          exact x.2.2
        simpa [h1] using hprim 1
      have hsplit : (∫ x in t, g x) + (∫ x in tᶜ, g x) = ∫ x : I, g x := by
        rw [← setIntegral_union disjoint_compl_right ht.compl hint.integrableOn hint.integrableOn,
          union_compl_self, setIntegral_univ]
      linear_combination hsplit + huniv - hti
    · intro f hdisj hmeas hfi
      rw [integral_iUnion hmeas hdisj hint.integrableOn]
      simp [hfi]
  have hae : (g : I → ℂ) =ᵐ[volume] 0 :=
    hint.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ => hset s hs)
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℂ 2 (volume : Measure I)).symm)

-- Section 2: The compact operator J : Dirichlet →L[ℂ] L2I

def primBCFLinear : L2I →ₗ[ℂ] (I →ᵇ ℂ) where
  toFun g := BoundedContinuousFunction.mkOfBound
    ⟨primitive g, continuous_primitive g⟩ (2 * ‖g‖) (fun x y => by
      rw [dist_eq_norm]
      calc ‖primitive g x - primitive g y‖
          ≤ ‖primitive g x‖ + ‖primitive g y‖ := norm_sub_le _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add (norm_primitive_le g x) (norm_primitive_le g y)
        _ = 2 * ‖g‖ := by ring)
  map_add' g h := by
    ext x
    exact primitive_add g h x
  map_smul' c g := by
    ext x
    exact primitive_smul c g x

def primBCF : L2I →L[ℂ] (I →ᵇ ℂ) :=
  primBCFLinear.mkContinuous 1 (fun g => by
    rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg g)]
    intro x
    exact norm_primitive_le g x)

lemma primBCF_apply (g : L2I) (x : I) : primBCF g x = primitive g x := rfl

lemma isCompactOperator_primBCF : IsCompactOperator primBCF := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall primBCF.toLinearMap zero_lt_one).mpr ?_
  refine BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : ℂ) 1) (isCompact_closedBall (0 : ℂ) 1) _ ?_ ?_
  · rintro _ x ⟨g, hg, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖primitive g x‖ ≤ 1
    have hg1 : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hg
    exact (norm_primitive_le g x).trans hg1
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨(ε / 2) ^ 2, by positivity, fun y hy ⟨f, hf⟩ => ?_⟩
    rcases hf with ⟨g, hg, rfl⟩
    have hg1 : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hg
    have hdist : |(x : ℝ) - (y : ℝ)| < (ε / 2) ^ 2 := by
      rw [abs_sub_comm]
      simpa [Subtype.dist_eq, Real.dist_eq] using hy
    have hsqrt : Real.sqrt |(x : ℝ) - (y : ℝ)| < ε / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hdist
    rw [dist_eq_norm]
    change ‖primitive g x - primitive g y‖ < ε
    calc ‖primitive g x - primitive g y‖
        ≤ Real.sqrt |(x : ℝ) - (y : ℝ)| * ‖g‖ := norm_primitive_sub_le g x y
      _ ≤ Real.sqrt |(x : ℝ) - (y : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left hg1 (Real.sqrt_nonneg _)
      _ = Real.sqrt |(x : ℝ) - (y : ℝ)| := mul_one _
      _ < ε / 2 := hsqrt
      _ < ε := half_lt_self hε

def J_all : L2I →L[ℂ] L2I :=
  (BoundedContinuousFunction.toLp 2 (volume : Measure I) ℂ).comp primBCF

def J_op : Dirichlet →L[ℂ] L2I :=
  J_all.comp Dirichlet.subtypeL

lemma J_all_ae_eq (g : L2I) :
    ∀ᵐ x ∂(volume : Measure I), J_all g x = primitive g x :=
  BoundedContinuousFunction.coeFn_toLp 2 (volume : Measure I) ℂ (primBCF g)

lemma J_op_ae_eq (u : Dirichlet) :
    ∀ᵐ x ∂(volume : Measure I), J_op u x = primitive u x :=
  J_all_ae_eq (u : L2I)

lemma isCompactOperator_J_op : IsCompactOperator J_op :=
  (isCompactOperator_primBCF.clm_comp (BoundedContinuousFunction.toLp 2 (volume : Measure I) ℂ)).comp_clm
    Dirichlet.subtypeL

lemma J_all_injective : Function.Injective J_all := by
  intro g₁ g₂ h
  have : Measure.IsOpenPosMeasure (volume : Measure I) := isOpenPosMeasure_unitInterval
  have hbcf : primBCF g₁ = primBCF g₂ :=
    BoundedContinuousFunction.toLp_injective (p := 2) (μ := (volume : Measure I)) (𝕜 := ℂ) h
  apply primitive_injective
  ext x
  exact congr_fun (congr_arg DFunLike.coe hbcf) x

lemma J_op_injective : Function.Injective J_op := by
  intro u₁ u₂ h
  exact Subtype.ext (J_all_injective h)

-- Section 3: Tail integral, Fubini identity, Dirichlet orthogonal complement, density of range J

def tailIntegral (h : I → ℂ) (t : I) : ℂ :=
  ∫ x in Ici t, h x

lemma tailIntegral_eq_sub_primitive (h : L2I) (t : I) :
    tailIntegral (h : I → ℂ) t = primitive h 1 - primitive h t := by
  have hint : Integrable (h : I → ℂ) (volume : Measure I) := (Lp.memLp h).integrable one_le_two
  have h1 : (Iic (1 : I)) = univ := by
    ext x
    simp only [mem_Iic, mem_univ, iff_true]
    exact x.2.2
  have hdisj : Disjoint (Iic t) (Ioi t) := Set.Iic_disjoint_Ioi le_rfl
  have hunion : Iic t ∪ Ioi t = univ := Iic_union_Ioi
  have hci : (Ici t : Set I) =ᵐ[volume] Ioi t := by
    rw [ae_eq_set]
    refine ⟨?_, by simp⟩
    have hsub : Ici t \ Ioi t ⊆ {t} := by
      intro x hx
      exact le_antisymm (not_lt.mp hx.2) hx.1
    exact measure_mono_null hsub (measure_singleton t)
  rw [tailIntegral, setIntegral_congr_set hci, primitive_eq_setIntegral, primitive_eq_setIntegral,
    h1, setIntegral_univ]
  have hsplit : ∫ x : I, h x = (∫ x in Iic t, h x) + ∫ x in Ioi t, h x := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  linear_combination -hsplit

lemma continuous_tailIntegral_L2 (h : L2I) : Continuous (tailIntegral (h : I → ℂ)) := by
  have heq : tailIntegral (h : I → ℂ) = fun t => primitive h 1 - primitive h t :=
    funext (tailIntegral_eq_sub_primitive h)
  rw [heq]
  exact continuous_const.sub (continuous_primitive h)

def tailBCF (h : L2I) : I →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact ⟨tailIntegral (h : I → ℂ), continuous_tailIntegral_L2 h⟩

def tailL2 (h : L2I) : L2I :=
  BoundedContinuousFunction.toLp 2 (volume : Measure I) ℂ (tailBCF h)

lemma tailL2_ae_eq (h : L2I) :
    ∀ᵐ t ∂(volume : Measure I), tailL2 h t = tailIntegral (h : I → ℂ) t :=
  BoundedContinuousFunction.coeFn_toLp 2 (volume : Measure I) ℂ (tailBCF h)

lemma inner_J_all_eq (g h : L2I) :
    ⟪J_all g, h⟫_ℂ = ⟪g, tailL2 h⟫_ℂ := by
  have hg_int : Integrable (g : I → ℂ) (volume : Measure I) := (Lp.memLp g).integrable one_le_two
  have hh_int : Integrable (h : I → ℂ) (volume : Measure I) := (Lp.memLp h).integrable one_le_two
  rw [L2.inner_def, L2.inner_def]
  have hlhs : ∫ x : I, ⟪(J_all g : I → ℂ) x, (h : I → ℂ) x⟫_ℂ =
      ∫ x : I, ∫ t : I, (Iic x).indicator (fun t => star (g t) * h x) t := by
    refine integral_congr_ae ?_
    filter_upwards [J_all_ae_eq g] with x hx
    rw [hx, RCLike.inner_apply, primitive_eq_setIntegral, ← integral_conj, mul_comm,
      ← integral_mul_const, ← integral_indicator measurableSet_Iic]
    rfl
  have hrhs : ∫ t : I, ⟪(g : I → ℂ) t, (tailL2 h : I → ℂ) t⟫_ℂ =
      ∫ t : I, ∫ x : I, (Ici t).indicator (fun x => star (g t) * h x) x := by
    refine integral_congr_ae ?_
    filter_upwards [tailL2_ae_eq h] with t ht
    rw [ht, RCLike.inner_apply, tailIntegral, mul_comm, ← integral_const_mul,
      ← integral_indicator measurableSet_Ici]
    rfl
  rw [hlhs, hrhs]
  have hprod_int : Integrable (Function.uncurry fun x t : I =>
      (Iic x).indicator (fun t => star (g t) * h x) t) (volume.prod volume) := by
    have hmul : Integrable (fun p : I × I => star (g p.2) * h p.1) (volume.prod volume) := by
      have h1 : Integrable (fun x : I => h x) volume := hh_int
      have h2 : Integrable (fun t : I => star (g t)) volume :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp hg_int
      simpa [mul_comm] using h1.mul_prod h2
    have hmeas : MeasurableSet {p : I × I | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have heq : (Function.uncurry fun x t : I => (Iic x).indicator (fun t => star (g t) * h x) t) =
        {p : I × I | p.2 ≤ p.1}.indicator (fun p : I × I => star (g p.2) * h p.1) := by
      ext ⟨x, t⟩
      by_cases htx : t ≤ x <;> simp [Function.uncurry, htx]
    rw [heq]
    exact hmul.indicator hmeas
  rw [MeasureTheory.integral_integral_swap hprod_int]
  refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun x => ?_))
  by_cases htx : t ≤ x <;> simp [htx]

lemma inner_J_op_J_op_eq (u v : Dirichlet) :
    ⟪J_op u, J_op v⟫_ℂ = ⟪tailL2 (J_op u), (v : L2I)⟫_ℂ := by
  calc ⟪J_op u, J_op v⟫_ℂ
      = star ⟪J_op v, J_op u⟫_ℂ := (inner_conj_symm (J_op u) (J_op v)).symm
    _ = star ⟪(v : L2I), tailL2 (J_op u)⟫_ℂ := by
        rw [show J_op v = J_all (v : L2I) from rfl, inner_J_all_eq]
    _ = ⟪tailL2 (J_op u), (v : L2I)⟫_ℂ := inner_conj_symm _ _

lemma dirichlet_eq_orthogonal :
    Dirichlet = (Submodule.span ℂ ({cut 1} : Set L2I))ᗮ := by
  ext u
  simp only [Dirichlet, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    Submodule.mem_orthogonal, Submodule.mem_span_singleton]
  constructor
  · rintro hu _ ⟨c, rfl⟩
    rw [inner_smul_left, hu, mul_zero]
  · intro hu
    exact hu (cut 1) ⟨1, one_smul _ _⟩

lemma dirichlet_orthogonal_eq :
    Dirichletᗮ = Submodule.span ℂ ({cut 1} : Set L2I) := by
  rw [dirichlet_eq_orthogonal]
  have : FiniteDimensional ℂ (Submodule.span ℂ ({cut 1} : Set L2I)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  exact Submodule.orthogonal_orthogonal _

lemma dense_range_J_op :
    (LinearMap.range J_op.toLinearMap).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  rw [Submodule.eq_bot_iff]
  intro h hh
  have h1 : ∀ u : Dirichlet, ⟪(u : L2I), tailL2 h⟫_ℂ = 0 := by
    intro u
    rw [← inner_J_all_eq]
    exact hh (J_op u) (Submodule.le_topologicalClosure _ ⟨u, rfl⟩)
  have hmem : tailL2 h ∈ Dirichletᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    exact h1 ⟨u, hu⟩
  rw [dirichlet_orthogonal_eq, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have : Measure.IsOpenPosMeasure (volume : Measure I) := isOpenPosMeasure_unitInterval
  have hae : (tailIntegral (h : I → ℂ)) =ᵐ[volume] (fun _ : I => c) := by
    filter_upwards [tailL2_ae_eq h, Lp.coeFn_smul c (cut 1), cut_coe_ae 1] with t ht hsmul hcut
    rw [← ht, ← hc, hsmul, Pi.smul_apply, hcut]
    have ht1 : t ∈ Iic (1 : I) := t.2.2
    simp [ht1]
  have hconst : ∀ t : I, tailIntegral (h : I → ℂ) t = c :=
    congr_fun ((continuous_tailIntegral_L2 h).ae_eq_iff_eq volume continuous_const |>.mp hae)
  have hc0 : c = 0 := by
    have h1eq := hconst 1
    rw [tailIntegral_eq_sub_primitive, sub_self] at h1eq
    exact h1eq.symm
  have hprim0 : primitive h = 0 := by
    ext t
    have ht := hconst t
    rw [hc0, tailIntegral_eq_sub_primitive] at ht
    have h0 := hconst 0
    rw [hc0, tailIntegral_eq_sub_primitive, primitive_zero, sub_zero] at h0
    rw [h0, zero_sub, neg_eq_zero] at ht
    exact ht
  exact primitive_injective (by rw [hprim0]; ext x; simp [primitive])

-- Section 4: Relating integrals on unitInterval to intervalIntegral on ℝ and extend

lemma extend_coe (f : I → ℂ) (x : I) : extend f (x : ℝ) = f x :=
  Set.IccExtend_of_mem zero_le_one f x.2

lemma continuous_extend {f : I → ℂ} (hf : Continuous f) : Continuous (extend f) :=
  hf.comp continuous_projIcc

lemma setIntegral_Iic_eq_intervalIntegral {f : I → ℂ} (x : I) :
    ∫ t in Iic x, f t = ∫ r in (0 : ℝ)..(x : ℝ), extend f r := by
  have h1 : ∫ t in Iic x, f t = ∫ r in Subtype.val '' Iic x, extend f r := by
    rw [← setIntegral_subtype_eq (extend f)]
    congr 1
    ext t
    exact (extend_coe f t).symm
  rw [h1, Set.image_subtype_val_Icc_Iic,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le x.2.1]

lemma setIntegral_Ici_eq_intervalIntegral {f : I → ℂ} (x : I) :
    ∫ t in Ici x, f t = ∫ r in (x : ℝ)..(1 : ℝ), extend f r := by
  have h1 : ∫ t in Ici x, f t = ∫ r in Subtype.val '' Ici x, extend f r := by
    rw [← setIntegral_subtype_eq (extend f)]
    congr 1
    ext t
    exact (extend_coe f t).symm
  rw [h1, Set.image_subtype_val_Icc_Ici,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le x.2.2]

-- Section 5: Equivalence of formEquation and interfaceEquation

lemma tailIntegral_J_op_eq (u : Dirichlet) (t : I) :
    tailIntegral (J_op u : I → ℂ) t = ∫ r in (t : ℝ)..(1 : ℝ), extend (primitive u) r := by
  rw [tailIntegral]
  have hae : (J_op u : I → ℂ) =ᵐ[volume.restrict (Ici t)] primitive u :=
    ae_restrict_of_ae (J_op_ae_eq u)
  rw [integral_congr_ae hae, setIntegral_Ici_eq_intervalIntegral]

lemma formEquation_imp_interfaceEquation {a : I} {b : ℝ} (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1)
    {lam : ℝ} {u : Dirichlet} (hform : formEquation a b J_op lam u) :
    interfaceEquation a b lam (primitive u) := by
  set f : I → ℂ := primitive u
  have hf_cont : Continuous f := continuous_primitive u
  have hF_cont : Continuous (extend f) := continuous_extend hf_cont
  -- Rewrite formEquation as orthogonality to Dirichlet
  set w : L2I := (u : L2I) + ((b : ℂ) * f a) • cut a - (lam : ℂ) • tailL2 (J_op u)
  have hw_orth : w ∈ Dirichletᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv' : formEquation a b J_op lam u := hform
    have hEq := hv' ⟨v, hv⟩
    rw [inner_J_op_J_op_eq] at hEq
    rw [← inner_conj_symm, map_eq_zero]
    change ⟪(u : L2I) + ((b : ℂ) * f a) • cut a - (lam : ℂ) • tailL2 (J_op u), v⟫_ℂ = 0
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [map_mul, Complex.conj_ofReal]
    have hcuta : ⟪cut a, v⟫_ℂ = primitive v a := rfl
    rw [hcuta, mul_assoc]
    exact sub_eq_zero.mpr hEq
  rw [dirichlet_orthogonal_eq, Submodule.mem_span_singleton] at hw_orth
  rcases hw_orth with ⟨C, hC⟩
  -- Define continuous left and right derivative candidates on ℝ
  set Phi : ℝ → ℂ := fun r => ∫ s in r..(1 : ℝ), extend f s
  have hPhi_deriv : ∀ r : ℝ, HasDerivAt Phi (-(extend f r)) r := by
    intro r
    have hint : ∀ c d : ℝ, IntervalIntegrable (extend f) volume c d :=
      fun c d => hF_cont.intervalIntegrable c d
    simpa using intervalIntegral.integral_hasDerivAt_left (hint r 1)
      (hF_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hF_cont.continuousAt
  have hPhi_cont : Continuous Phi :=
    continuous_iff_continuousAt.mpr (fun r => (hPhi_deriv r).continuousAt)
  set gL : ℝ → ℂ := fun r => C - (b : ℂ) * f a + (lam : ℂ) * Phi r
  set gR : ℝ → ℂ := fun r => C + (lam : ℂ) * Phi r
  have hgL_cont : Continuous gL := by fun_prop
  have hgR_cont : Continuous gR := by fun_prop
  -- Express u a.e. in terms of gL on Iic a and gR on Ioi a
  have hu_eq : (u : L2I) = C • cut 1 + (lam : ℂ) • tailL2 (J_op u) - ((b : ℂ) * f a) • cut a := by
    have : w = C • cut 1 := hC.symm
    change (u : L2I) + ((b : ℂ) * f a) • cut a - (lam : ℂ) • tailL2 (J_op u) = C • cut 1 at this
    calc (u : L2I)
        = ((u : L2I) + ((b : ℂ) * f a) • cut a - (lam : ℂ) • tailL2 (J_op u)) +
            (lam : ℂ) • tailL2 (J_op u) - ((b : ℂ) * f a) • cut a := by abel
      _ = C • cut 1 + (lam : ℂ) • tailL2 (J_op u) - ((b : ℂ) * f a) • cut a := by rw [this]
  have hu_ae : ∀ᵐ t ∂(volume : Measure I),
      (u : I → ℂ) t = if t ≤ a then gL (t : ℝ) else gR (t : ℝ) := by
    filter_upwards [
      show (u : I → ℂ) =ᵐ[volume]
          ((C • cut 1 + (lam : ℂ) • tailL2 (J_op u) - ((b : ℂ) * f a) • cut a : L2I) : I → ℂ) by
        rw [hu_eq],
      Lp.coeFn_sub (C • cut 1 + (lam : ℂ) • tailL2 (J_op u)) (((b : ℂ) * f a) • cut a),
      Lp.coeFn_add (C • cut 1) ((lam : ℂ) • tailL2 (J_op u)),
      Lp.coeFn_smul C (cut 1),
      Lp.coeFn_smul (lam : ℂ) (tailL2 (J_op u)),
      Lp.coeFn_smul ((b : ℂ) * f a) (cut a),
      cut_coe_ae 1, cut_coe_ae a, tailL2_ae_eq (J_op u)]
      with t h0 h1 h2 h3 h4 h5 h6 h7 h8
    rw [h0, h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, h5,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, h6, h7, h8, tailIntegral_J_op_eq]
    have ht1 : t ∈ Iic (1 : I) := t.2.2
    by_cases hta : t ≤ a
    · have hta_mem : t ∈ Iic a := hta
      simp only [ht1, hta, hta_mem, indicator_of_mem, smul_eq_mul, mul_one, ↓reduceIte, gL, Phi]
      change C + (lam : ℂ) * (∫ r in (t : ℝ)..(1 : ℝ), extend f r) - (b : ℂ) * f a =
        C - (b : ℂ) * f a + (lam : ℂ) * (∫ s in (t : ℝ)..(1 : ℝ), extend f s)
      ring
    · simp only [ht1, hta, indicator_of_mem, mem_Iic, not_false_eq_true, indicator_of_notMem,
        smul_eq_mul, mul_one, mul_zero, sub_zero, ↓reduceIte, gR, Phi]
      rfl
  -- Integral formulas for extend f on [0, a] and [a, 1]
  have hf_left : ∀ x ∈ Icc (0 : ℝ) (a : ℝ), extend f x = ∫ r in (0 : ℝ)..x, gL r := by
    intro x hx
    set xi : I := ⟨x, hx.1, hx.2.trans a.2.2⟩
    have hxa : xi ≤ a := hx.2
    rw [show x = (xi : ℝ) from rfl, extend_coe]
    change primitive u xi = _
    rw [primitive_eq_setIntegral]
    have hae_le : (u : I → ℂ) =ᵐ[volume.restrict (Iic xi)] (fun t : I => gL (t : ℝ)) := by
      filter_upwards [ae_restrict_of_ae hu_ae, ae_restrict_mem measurableSet_Iic] with t ht htx
      rw [ht, if_pos (htx.trans hxa)]
    rw [integral_congr_ae hae_le]
    have heq := setIntegral_Iic_eq_intervalIntegral (f := fun t : I => gL (t : ℝ)) xi
    rw [heq]
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    rw [Set.uIcc_of_le xi.2.1] at hr
    exact extend_coe (fun t : I => gL (t : ℝ)) ⟨r, hr.1, hr.2.trans xi.2.2⟩
  have hf_right : ∀ x ∈ Icc (a : ℝ) 1, extend f x = f a + ∫ r in (a : ℝ)..x, gR r := by
    intro x hx
    set xi : I := ⟨x, a.2.1.trans hx.1, hx.2⟩
    have hax : a ≤ xi := hx.1
    rw [show x = (xi : ℝ) from rfl, extend_coe]
    change primitive u xi = f a + _
    rw [primitive_eq_setIntegral, show f a = ∫ t in Iic a, (u : I → ℂ) t from primitive_eq_setIntegral u a]
    have hint : Integrable (u : I → ℂ) (volume : Measure I) := (Lp.memLp (u : L2I)).integrable one_le_two
    have hunion : Iic xi = Iic a ∪ Ioc a xi := (Set.Iic_union_Ioc_eq_Iic hax).symm
    have hdisj : Disjoint (Iic a) (Ioc a xi) :=
      Set.disjoint_left.mpr (fun _ h1 h2 => not_lt.mpr h1 h2.1)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
    congr 1
    have hae_gt : (u : I → ℂ) =ᵐ[volume.restrict (Ioc a xi)] (fun t : I => gR (t : ℝ)) := by
      filter_upwards [ae_restrict_of_ae hu_ae, ae_restrict_mem measurableSet_Ioc] with t ht htx
      rw [ht, if_neg (not_le.mpr htx.1)]
    rw [integral_congr_ae hae_gt, setIntegral_subtype_eq gR, image_subtype_val_Ioc,
      intervalIntegral.integral_of_le hax]
  -- Now assemble all parts of interfaceEquation
  refine ⟨hf_cont, primitive_zero u, primitive_one_of_mem_dirichlet u, ?_, ?_⟩
  · intro x hx
    rcases hx with hxL | hxR
    · have hderiv_on : ∀ y ∈ Ioo (0 : ℝ) (a : ℝ), HasDerivAt (extend f) (gL y) y := by
        intro y hy
        have hI : HasDerivAt (fun z => ∫ r in (0 : ℝ)..z, gL r) (gL y) y :=
          intervalIntegral.integral_hasDerivAt_right (hgL_cont.intervalIntegrable 0 y)
            (hgL_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hgL_cont.continuousAt
        refine hI.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact hf_left z ⟨hz.1.le, hz.2.le⟩
      have hdx : HasDerivAt (extend f) (gL x) x := hderiv_on x hxL
      refine ⟨hdx.differentiableAt, ?_⟩
      have hgL_deriv : HasDerivAt gL (-(lam : ℂ) * extend f x) x := by
        have h1 : HasDerivAt (fun r => (lam : ℂ) * Phi r) ((lam : ℂ) * (-(extend f x))) x :=
          (hPhi_deriv x).const_mul (lam : ℂ)
        have h2 : HasDerivAt (fun r => C - (b : ℂ) * f a + (lam : ℂ) * Phi r)
            ((lam : ℂ) * (-(extend f x))) x := h1.const_add _
        simpa [gL, mul_neg, neg_mul] using h2
      refine hgL_deriv.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hxL] with y hy
      exact (hderiv_on y hy).deriv
    · have hderiv_on : ∀ y ∈ Ioo (a : ℝ) 1, HasDerivAt (extend f) (gR y) y := by
        intro y hy
        have hI : HasDerivAt (fun z => f a + ∫ r in (a : ℝ)..z, gR r) (gR y) y :=
          (intervalIntegral.integral_hasDerivAt_right (hgR_cont.intervalIntegrable a y)
            (hgR_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hgR_cont.continuousAt).const_add _
        refine hI.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact hf_right z ⟨hz.1.le, hz.2.le⟩
      have hdx : HasDerivAt (extend f) (gR x) x := hderiv_on x hxR
      refine ⟨hdx.differentiableAt, ?_⟩
      have hgR_deriv : HasDerivAt gR (-(lam : ℂ) * extend f x) x := by
        have h1 : HasDerivAt (fun r => (lam : ℂ) * Phi r) ((lam : ℂ) * (-(extend f x))) x :=
          (hPhi_deriv x).const_mul (lam : ℂ)
        have h2 : HasDerivAt (fun r => C + (lam : ℂ) * Phi r)
            ((lam : ℂ) * (-(extend f x))) x := h1.const_add _
        simpa [gR, mul_neg, neg_mul] using h2
      refine hgR_deriv.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hxR] with y hy
      exact (hderiv_on y hy).deriv
  · refine ⟨gL a, gR a, ?_, ?_, ?_⟩
    · have hI : HasDerivWithinAt (fun z => ∫ r in (0 : ℝ)..z, gL r) (gL a) (Iic (a : ℝ)) a :=
        (intervalIntegral.integral_hasDerivAt_right (hgL_cont.intervalIntegrable 0 a)
          (hgL_cont.stronglyMeasurableAtFilter volume (𝓝 (a : ℝ)))
          hgL_cont.continuousAt).hasDerivWithinAt
      refine hI.congr_of_eventuallyEq ?_ (hf_left a ⟨a.2.1, le_rfl⟩)
      have hmem : Ioc (0 : ℝ) (a : ℝ) ∈ 𝓝[Iic (a : ℝ)] (a : ℝ) :=
        Ioc_mem_nhdsLE ha0
      filter_upwards [hmem] with z hz
      exact hf_left z ⟨hz.1.le, hz.2⟩
    · have hI : HasDerivWithinAt (fun z => f a + ∫ r in (a : ℝ)..z, gR r) (gR a) (Ici (a : ℝ)) a :=
        ((intervalIntegral.integral_hasDerivAt_right (hgR_cont.intervalIntegrable a a)
          (hgR_cont.stronglyMeasurableAtFilter volume (𝓝 (a : ℝ)))
          hgR_cont.continuousAt).const_add _).hasDerivWithinAt
      refine hI.congr_of_eventuallyEq ?_ (hf_right a ⟨le_rfl, a.2.2⟩)
      have hmem : Ico (a : ℝ) 1 ∈ 𝓝[Ici (a : ℝ)] (a : ℝ) :=
        Ico_mem_nhdsGE ha1
      filter_upwards [hmem] with z hz
      exact hf_right z ⟨hz.1, hz.2.le⟩
    · simp only [gL, gR]
      ring

lemma interfaceEquation_imp_exists_formEquation {a : I} {b : ℝ} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) {lam : ℝ} {f : I → ℂ} (hif : interfaceEquation a b lam f) :
    ∃ u : Dirichlet, primitive u = f ∧ formEquation a b J_op lam u := by
  rcases hif with ⟨hf_cont, hf0, hf1, hode, dl, dr, hdl, hdr, hjump⟩
  have hF_cont : Continuous (extend f) := continuous_extend hf_cont
  -- Construct continuous extensions gL on [0, a] and gR on [a, 1] of deriv (extend f)
  set cL : ℝ := (a : ℝ) / 2
  have hcL : cL ∈ Ioo (0 : ℝ) (a : ℝ) := ⟨by simp only [cL]; linarith, by simp only [cL]; linarith⟩
  set cR : ℝ := ((a : ℝ) + 1) / 2
  have hcR : cR ∈ Ioo (a : ℝ) 1 := ⟨by simp only [cR]; linarith, by simp only [cR]; linarith⟩
  set gL : ℝ → ℂ := fun r => deriv (extend f) cL + ∫ s in cL..r, (-(lam : ℂ) * extend f s)
  set gR : ℝ → ℂ := fun r => deriv (extend f) cR + ∫ s in cR..r, (-(lam : ℂ) * extend f s)
  have hneg_cont : Continuous (fun s => -(lam : ℂ) * extend f s) := by fun_prop
  have hgL_cont : Continuous gL := by
    have hderiv : ∀ r, HasDerivAt gL (-(lam : ℂ) * extend f r) r := fun r =>
      (intervalIntegral.integral_hasDerivAt_right (hneg_cont.intervalIntegrable cL r)
        (hneg_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hneg_cont.continuousAt).const_add _
    exact continuous_iff_continuousAt.mpr (fun r => (hderiv r).continuousAt)
  have hgR_cont : Continuous gR := by
    have hderiv : ∀ r, HasDerivAt gR (-(lam : ℂ) * extend f r) r := fun r =>
      (intervalIntegral.integral_hasDerivAt_right (hneg_cont.intervalIntegrable cR r)
        (hneg_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hneg_cont.continuousAt).const_add _
    exact continuous_iff_continuousAt.mpr (fun r => (hderiv r).continuousAt)
  -- gL agrees with deriv (extend f) on (0, a)
  have hgL_eq : ∀ x ∈ Ioo (0 : ℝ) (a : ℝ), deriv (extend f) x = gL x := by
    intro x hx
    have hsub : uIcc cL x ⊆ Ioo (0 : ℝ) (a : ℝ) := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hcL.1 h1, lt_of_le_of_lt h2 hx.2⟩
      · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 hcL.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := deriv (extend f)) (f' := fun s => -(lam : ℂ) * extend f s) (a := cL) (b := x)
      (fun s hs => (hode s (Or.inl (hsub hs))).2)
      (hneg_cont.intervalIntegrable cL x)
    simp only [gL]
    linear_combination -hftc
  -- gR agrees with deriv (extend f) on (a, 1)
  have hgR_eq : ∀ x ∈ Ioo (a : ℝ) 1, deriv (extend f) x = gR x := by
    intro x hx
    have hsub : uIcc cR x ⊆ Ioo (a : ℝ) 1 := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨lt_of_lt_of_le hcR.1 h1, lt_of_le_of_lt h2 hx.2⟩
      · exact ⟨lt_of_lt_of_le hx.1 h1, lt_of_le_of_lt h2 hcR.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := deriv (extend f)) (f' := fun s => -(lam : ℂ) * extend f s) (a := cR) (b := x)
      (fun s hs => (hode s (Or.inr (hsub hs))).2)
      (hneg_cont.intervalIntegrable cR x)
    simp only [gR]
    linear_combination -hftc
  -- FTC for extend f on [0, a] and [a, 1]
  have hf_left : ∀ x ∈ Icc (0 : ℝ) (a : ℝ), extend f x = ∫ r in (0 : ℝ)..x, gL r := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      hF_cont.continuousOn
      (fun r hr => by
        have hra : r ∈ Ioo (0 : ℝ) (a : ℝ) := ⟨hr.1, lt_of_lt_of_le hr.2 hx.2⟩
        rw [← hgL_eq r hra]
        exact (hode r (Or.inl hra)).1.hasDerivAt)
      (hgL_cont.intervalIntegrable 0 x)
    have h0 : extend f 0 = 0 := by
      rw [show (0 : ℝ) = ((0 : I) : ℝ) from rfl, extend_coe, hf0]
    rw [h0, sub_zero] at hftc
    exact hftc.symm
  have hf_right : ∀ x ∈ Icc (a : ℝ) 1, extend f x - extend f a = ∫ r in (a : ℝ)..x, gR r := by
    intro x hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      hF_cont.continuousOn
      (fun r hr => by
        have hra : r ∈ Ioo (a : ℝ) 1 := ⟨hr.1, lt_of_lt_of_le hr.2 hx.2⟩
        rw [← hgR_eq r hra]
        exact (hode r (Or.inr hra)).1.hasDerivAt)
      (hgR_cont.intervalIntegrable a x)
    exact hftc.symm
  -- Identify gL a = dl and gR a = dr via uniqueness of one-sided derivative
  have hgL_a : gL a = dl := by
    have hI : HasDerivWithinAt (extend f) (gL a) (Iic (a : ℝ)) a := by
      have h1 : HasDerivWithinAt (fun z => ∫ r in (0 : ℝ)..z, gL r) (gL a) (Iic (a : ℝ)) a :=
        (intervalIntegral.integral_hasDerivAt_right (hgL_cont.intervalIntegrable 0 a)
          (hgL_cont.stronglyMeasurableAtFilter volume (𝓝 (a : ℝ)))
          hgL_cont.continuousAt).hasDerivWithinAt
      refine h1.congr_of_eventuallyEq ?_ (hf_left a ⟨a.2.1, le_rfl⟩)
      filter_upwards [Ioc_mem_nhdsLE ha0] with z hz
      exact hf_left z ⟨hz.1.le, hz.2⟩
    exact (HasDerivWithinAt.derivWithin hI (uniqueDiffWithinAt_Iic (a : ℝ))).symm.trans
      (HasDerivWithinAt.derivWithin hdl (uniqueDiffWithinAt_Iic (a : ℝ)))
  have hgR_a : gR a = dr := by
    have hI : HasDerivWithinAt (extend f) (gR a) (Ici (a : ℝ)) a := by
      have h1 : HasDerivWithinAt (fun z => extend f a + ∫ r in (a : ℝ)..z, gR r)
          (gR a) (Ici (a : ℝ)) a :=
        ((intervalIntegral.integral_hasDerivAt_right (hgR_cont.intervalIntegrable a a)
          (hgR_cont.stronglyMeasurableAtFilter volume (𝓝 (a : ℝ)))
          hgR_cont.continuousAt).const_add _).hasDerivWithinAt
      refine h1.congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [Ico_mem_nhdsGE ha1] with z hz
      have := hf_right z ⟨hz.1, hz.2.le⟩
      linear_combination this
    exact (HasDerivWithinAt.derivWithin hI (uniqueDiffWithinAt_Ici (a : ℝ))).symm.trans
      (HasDerivWithinAt.derivWithin hdr (uniqueDiffWithinAt_Ici (a : ℝ)))
  -- Define g_fn : I → ℂ and lift to L2I
  set g_fn : I → ℂ := fun t => if t ≤ a then gL (t : ℝ) else gR (t : ℝ)
  have hg_memLp : MemLp g_fn 2 (volume : Measure I) := by
    have hmeas : AEStronglyMeasurable g_fn (volume : Measure I) :=
      (Measurable.ite measurableSet_Iic
        (hgL_cont.comp continuous_subtype_val).measurable
        (hgR_cont.comp continuous_subtype_val).measurable).aestronglyMeasurable
    have hbddL : ∃ CL : ℝ, ∀ t : I, ‖gL (t : ℝ)‖ ≤ CL := by
      rcases ((isCompact_univ (X := I)).image (hgL_cont.comp continuous_subtype_val).norm).isBounded.exists_norm_le
        with ⟨CL, hCL⟩
      exact ⟨CL, fun t => by simpa using hCL _ ⟨t, mem_univ _, rfl⟩⟩
    have hbddR : ∃ CR : ℝ, ∀ t : I, ‖gR (t : ℝ)‖ ≤ CR := by
      rcases ((isCompact_univ (X := I)).image (hgR_cont.comp continuous_subtype_val).norm).isBounded.exists_norm_le
        with ⟨CR, hCR⟩
      exact ⟨CR, fun t => by simpa using hCR _ ⟨t, mem_univ _, rfl⟩⟩
    rcases hbddL with ⟨CL, hCL⟩
    rcases hbddR with ⟨CR, hCR⟩
    refine MemLp.of_bound hmeas (max CL CR) (ae_of_all _ fun t => ?_)
    by_cases hta : t ≤ a
    · simp only [g_fn, hta, ↓reduceIte]
      exact (hCL t).trans (le_max_left _ _)
    · simp only [g_fn, hta, ↓reduceIte]
      exact (hCR t).trans (le_max_right _ _)
  set u0 : L2I := hg_memLp.toLp g_fn
  have hu0_ae : (u0 : I → ℂ) =ᵐ[volume] g_fn := hg_memLp.coeFn_toLp
  -- Verify primitive u0 = f
  have hprim_u0 : primitive u0 = f := by
    ext x
    rw [primitive_eq_setIntegral, integral_congr_ae (ae_restrict_of_ae hu0_ae)]
    by_cases hxa : x ≤ a
    · have hae : g_fn =ᵐ[volume.restrict (Iic x)] (fun t : I => gL (t : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        have htx : t ≤ x := ht
        simp [g_fn, htx.trans hxa]
      rw [integral_congr_ae hae, setIntegral_Iic_eq_intervalIntegral]
      have heq : ∫ r in (0 : ℝ)..(x : ℝ), extend (fun t : I => gL (t : ℝ)) r =
          ∫ r in (0 : ℝ)..(x : ℝ), gL r := by
        refine intervalIntegral.integral_congr (fun r hr => ?_)
        rw [Set.uIcc_of_le x.2.1] at hr
        exact extend_coe (fun t : I => gL (t : ℝ)) ⟨r, hr.1, hr.2.trans x.2.2⟩
      rw [heq, ← hf_left (x : ℝ) ⟨x.2.1, hxa⟩, extend_coe]
    · push Not at hxa
      have hint : Integrable g_fn (volume : Measure I) := hg_memLp.integrable one_le_two
      have hunion : Iic x = Iic a ∪ Ioc a x := (Set.Iic_union_Ioc_eq_Iic hxa.le).symm
      have hdisj : Disjoint (Iic a) (Ioc a x) :=
        Set.disjoint_left.mpr (fun _ h1 h2 => not_lt.mpr h1 h2.1)
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
      have hL : ∫ t in Iic a, g_fn t = extend f a := by
        have hae : g_fn =ᵐ[volume.restrict (Iic a)] (fun t : I => gL (t : ℝ)) := by
          filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
          have hta : t ≤ a := ht
          simp [g_fn, hta]
        rw [integral_congr_ae hae, setIntegral_Iic_eq_intervalIntegral]
        have heq : ∫ r in (0 : ℝ)..(a : ℝ), extend (fun t : I => gL (t : ℝ)) r =
            ∫ r in (0 : ℝ)..(a : ℝ), gL r := by
          refine intervalIntegral.integral_congr (fun r hr => ?_)
          rw [Set.uIcc_of_le a.2.1] at hr
          exact extend_coe (fun t : I => gL (t : ℝ)) ⟨r, hr.1, hr.2.trans a.2.2⟩
        rw [heq, ← hf_left (a : ℝ) ⟨a.2.1, le_rfl⟩]
      have hR : ∫ t in Ioc a x, g_fn t = extend f x - extend f a := by
        have hae : g_fn =ᵐ[volume.restrict (Ioc a x)] (fun t : I => gR (t : ℝ)) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simp [g_fn, not_le.mpr ht.1]
        rw [integral_congr_ae hae, setIntegral_subtype_eq gR, image_subtype_val_Ioc,
          ← intervalIntegral.integral_of_le hxa.le, ← hf_right (x : ℝ) ⟨hxa.le, x.2.2⟩]
      rw [hL, hR, add_sub_cancel, extend_coe]
  have hu0_dir : u0 ∈ Dirichlet := by
    change primitive u0 1 = 0
    rw [hprim_u0, hf1]
  set u : Dirichlet := ⟨u0, hu0_dir⟩
  refine ⟨u, hprim_u0, ?_⟩
  -- Prove formEquation a b J_op lam u by comparing g_fn with lam * Phi
  set Phi : ℝ → ℂ := fun r => ∫ s in r..(1 : ℝ), extend f s
  have hgL_Phi : ∀ r ∈ Icc (0 : ℝ) (a : ℝ), gL r - (lam : ℂ) * Phi r = dl - (lam : ℂ) * Phi a := by
    intro r hr
    have hgL_sub : gL a - gL r = ∫ s in r..(a : ℝ), (-(lam : ℂ) * extend f s) := by
      simp only [gL]
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        (hneg_cont.intervalIntegrable cL a) (hneg_cont.intervalIntegrable cL r)]
    have hPhi_add := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) r a) (hF_cont.intervalIntegrable (μ := volume) a 1)
    have hPhi_sub : Phi r - Phi a = ∫ s in r..(a : ℝ), extend f s := by
      simp only [Phi]
      linear_combination -hPhi_add
    rw [intervalIntegral.integral_const_mul] at hgL_sub
    rw [← hgL_a]
    linear_combination -hgL_sub - (lam : ℂ) * hPhi_sub
  have hgR_Phi : ∀ r ∈ Icc (a : ℝ) 1, gR r - (lam : ℂ) * Phi r = dr - (lam : ℂ) * Phi a := by
    intro r hr
    have hgR_sub : gR r - gR a = ∫ s in (a : ℝ)..r, (-(lam : ℂ) * extend f s) := by
      simp only [gR]
      rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left
        (hneg_cont.intervalIntegrable cR r) (hneg_cont.intervalIntegrable cR a)]
    have hPhi_add := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) a r) (hF_cont.intervalIntegrable (μ := volume) r 1)
    have hPhi_sub : Phi a - Phi r = ∫ s in (a : ℝ)..r, extend f s := by
      simp only [Phi]
      linear_combination -hPhi_add
    rw [intervalIntegral.integral_const_mul] at hgR_sub
    rw [← hgR_a]
    linear_combination hgR_sub + (lam : ℂ) * hPhi_sub
  -- So u0 + (b * f a) • cut a - lam • tailL2 (J_op u) = (dr - lam * Phi a) • cut 1
  set C : ℂ := dr - (lam : ℂ) * Phi a
  have hL2_eq : (u0 : L2I) + ((b : ℂ) * f a) • cut a - (lam : ℂ) • tailL2 (J_op u) = C • cut 1 := by
    refine Lp.ext ?_
    filter_upwards [
      Lp.coeFn_sub (u0 + ((b : ℂ) * f a) • cut a) ((lam : ℂ) • tailL2 (J_op u)),
      Lp.coeFn_add u0 (((b : ℂ) * f a) • cut a),
      Lp.coeFn_smul ((b : ℂ) * f a) (cut a),
      Lp.coeFn_smul (lam : ℂ) (tailL2 (J_op u)),
      Lp.coeFn_smul C (cut 1),
      hu0_ae, cut_coe_ae a, cut_coe_ae 1, tailL2_ae_eq (J_op u)]
      with t h1 h2 h3 h4 h5 hu_t hca hc1 htail
    rw [h1, Pi.sub_apply, h2, Pi.add_apply, h3, h4, h5,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hu_t, hca, hc1, htail,
      tailIntegral_J_op_eq, show primitive u = f from hprim_u0]
    have ht1 : t ∈ Iic (1 : I) := t.2.2
    by_cases hta : t ≤ a
    · have hta_mem : t ∈ Iic a := hta
      simp only [g_fn, hta, hta_mem, ht1, indicator_of_mem, smul_eq_mul, mul_one, ↓reduceIte]
      have hgl := hgL_Phi (t : ℝ) ⟨t.2.1, hta⟩
      change gL (t : ℝ) + (b : ℂ) * f a - (lam : ℂ) * Phi (t : ℝ) = C
      have hC_def : C = dr - (lam : ℂ) * Phi a := rfl
      linear_combination hgl - hjump - hC_def
    · simp only [g_fn, hta, ht1, indicator_of_mem, mem_Iic, not_false_eq_true,
        indicator_of_notMem, smul_eq_mul, mul_one, mul_zero, add_zero, ↓reduceIte]
      have hgr := hgR_Phi (t : ℝ) ⟨le_of_not_ge hta, t.2.2⟩
      exact hgr
  intro v
  have hv_orth : ⟪C • cut 1, (v : L2I)⟫_ℂ = 0 := by
    rw [inner_smul_left]
    have hv1 : ⟪cut 1, (v : L2I)⟫_ℂ = 0 := primitive_one_of_mem_dirichlet v
    rw [hv1, mul_zero]
  rw [← hL2_eq, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left] at hv_orth
  simp only [map_mul, Complex.conj_ofReal] at hv_orth
  have hcuta : ⟪cut a, (v : L2I)⟫_ℂ = primitive v a := rfl
  rw [hcuta, mul_assoc] at hv_orth
  rw [inner_J_op_J_op_eq]
  have hfa : primitive u a = f a := congr_fun hprim_u0 a
  rw [hfa]
  exact sub_eq_zero.mp hv_orth

-- Section 6: Form Hilbert space via graph in WithLp 2 (Dirichlet × ℂ) and spectral completeness

abbrev ProdH := WithLp 2 (Dirichlet × ℂ)

def formEvalCLM (a : I) : Dirichlet →L[ℂ] ℂ :=
  (innerSL ℂ (cut a)).comp Dirichlet.subtypeL

lemma formEvalCLM_apply (a : I) (u : Dirichlet) : formEvalCLM a u = primitive u a := rfl

def prodFstCLM : ProdH →L[ℂ] Dirichlet :=
  LinearMap.mkContinuous
    { toFun := fun p => p.ofLp.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun p => by
      rw [one_mul]
      change ‖p.ofLp.1‖ ≤ ‖p‖
      have hsq : ‖p.ofLp.1‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have h1 : WithLp.fst p = p.ofLp.1 := rfl
        rw [h1]
        linarith [sq_nonneg ‖WithLp.snd p‖]
      nlinarith [norm_nonneg p.ofLp.1, norm_nonneg p])

def prodSndCLM : ProdH →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun p => p.ofLp.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun p => by
      rw [one_mul]
      change ‖p.ofLp.2‖ ≤ ‖p‖
      have hsq : ‖p.ofLp.2‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have h2 : WithLp.snd p = p.ofLp.2 := rfl
        rw [h2]
        linarith [sq_nonneg ‖WithLp.fst p‖]
      nlinarith [norm_nonneg p.ofLp.2, norm_nonneg p])

def formSubmodule (a : I) (b : ℝ) : Submodule ℂ ProdH :=
  (prodSndCLM - ((Real.sqrt b : ℂ) • formEvalCLM a).comp prodFstCLM).ker

lemma isClosed_formSubmodule (a : I) (b : ℝ) : IsClosed (formSubmodule a b : Set ProdH) :=
  ContinuousLinearMap.isClosed_ker _

lemma formSubmodule_inner (a : I) {b : ℝ} (hb : 0 < b) (x y : formSubmodule a b) :
    ⟪x, y⟫_ℂ = ⟪(x.1.ofLp.1 : L2I), (y.1.ofLp.1 : L2I)⟫_ℂ +
      (b : ℂ) * (star (primitive x.1.ofLp.1 a) * primitive y.1.ofLp.1 a) := by
  have hx : x.1.ofLp.2 = (Real.sqrt b : ℂ) * primitive x.1.ofLp.1 a := by
    have h := x.2
    simp only [formSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, prodSndCLM, prodFstCLM, formEvalCLM_apply] at h
    exact sub_eq_zero.mp h
  have hy : y.1.ofLp.2 = (Real.sqrt b : ℂ) * primitive y.1.ofLp.1 a := by
    have h := y.2
    simp only [formSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, prodSndCLM, prodFstCLM, formEvalCLM_apply] at h
    exact sub_eq_zero.mp h
  change ⟪x.1, y.1⟫_ℂ = _
  rw [WithLp.prod_inner_apply, hx, hy]
  congr 1
  rw [RCLike.inner_apply]
  simp only [map_mul, Complex.conj_ofReal, RCLike.star_def]
  have hsq : (Real.sqrt b : ℂ) * (Real.sqrt b : ℂ) = (b : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hb.le]
  calc (Real.sqrt b : ℂ) * primitive y.1.ofLp.1 a *
        ((Real.sqrt b : ℂ) * (starRingEnd ℂ) (primitive x.1.ofLp.1 a))
      = ((Real.sqrt b : ℂ) * (Real.sqrt b : ℂ)) *
          ((starRingEnd ℂ) (primitive x.1.ofLp.1 a) * primitive y.1.ofLp.1 a) := by ring
    _ = (b : ℂ) * ((starRingEnd ℂ) (primitive x.1.ofLp.1 a) * primitive y.1.ofLp.1 a) := by rw [hsq]

def formProj (a : I) (b : ℝ) : formSubmodule a b →L[ℂ] Dirichlet :=
  prodFstCLM.comp (formSubmodule a b).subtypeL

def formEmbed (a : I) (b : ℝ) : Dirichlet →L[ℂ] formSubmodule a b :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨WithLp.toLp 2 (u, (Real.sqrt b : ℂ) * primitive u a), by
        simp [formSubmodule, prodSndCLM, prodFstCLM, formEvalCLM_apply]⟩
      map_add' := fun u v => by
        apply Subtype.ext
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · rfl
        · simp [primitive_add, mul_add]
      map_smul' := fun c u => by
        apply Subtype.ext
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · rfl
        · simp [primitive_smul]; ring }
    (Real.sqrt (1 + max b 0)) (fun u => by
      have hsq : ‖(WithLp.toLp 2 (u, (Real.sqrt b : ℂ) * primitive u a) : ProdH)‖ ^ 2 ≤
          (1 + max b 0) * ‖u‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hfst : WithLp.fst (WithLp.toLp 2 (u, (Real.sqrt b : ℂ) * primitive u a) : ProdH) = u := rfl
        have hsnd : WithLp.snd (WithLp.toLp 2 (u, (Real.sqrt b : ℂ) * primitive u a) : ProdH) =
            (Real.sqrt b : ℂ) * primitive u a := rfl
        rw [hfst, hsnd]
        have hprim : ‖primitive u a‖ ≤ ‖u‖ := norm_primitive_le (u : L2I) a
        have h2 : ‖(Real.sqrt b : ℂ) * primitive u a‖ ^ 2 ≤ max b 0 * ‖u‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg b), mul_pow]
          by_cases hb0 : 0 ≤ b
          · rw [Real.sq_sqrt hb0, max_eq_left hb0]
            exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (primitive u a), norm_nonneg u]) hprim) hb0
          · push Not at hb0
            rw [Real.sqrt_eq_zero_of_nonpos hb0.le, zero_pow two_ne_zero, zero_mul, max_eq_right hb0.le, zero_mul]
        nlinarith
      have hnn : 0 ≤ 1 + max b 0 := by linarith [le_max_right b 0]
      calc ‖(WithLp.toLp 2 (u, (Real.sqrt b : ℂ) * primitive u a) : ProdH)‖
          = Real.sqrt (‖(WithLp.toLp 2 (u, (Real.sqrt b : ℂ) * primitive u a) : ProdH)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((1 + max b 0) * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (1 + max b 0) * ‖u‖ := by
            rw [Real.sqrt_mul hnn, Real.sqrt_sq (norm_nonneg u)])

lemma formProj_formEmbed (a : I) (b : ℝ) (u : Dirichlet) :
    formProj a b (formEmbed a b u) = u := rfl

lemma formEmbed_formProj (a : I) (b : ℝ) (x : formSubmodule a b) :
    formEmbed a b (formProj a b x) = x := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · have hx := x.2
    simp only [formSubmodule, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      sub_apply, ContinuousLinearMap.comp_apply,
      smul_apply, prodSndCLM, prodFstCLM, formEvalCLM_apply] at hx
    exact (sub_eq_zero.mp hx).symm

lemma spectral_completeness_of_compact_injective
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) (hA_compact : IsCompactOperator A) (hA_inj : Function.Injective A) :
    (Submodule.span ℂ
      {x : E | x ≠ 0 ∧ ∃ lam : ℝ, ∀ y : E, ⟪x, y⟫_ℂ = (lam : ℂ) * ⟪A x, A y⟫_ℂ}).topologicalClosure = ⊤ := by
  let T : E →L[ℂ] E := (ContinuousLinearMap.adjoint A).comp A
  have hT_compact : IsCompactOperator T := hA_compact.clm_comp (ContinuousLinearMap.adjoint A)
  have hT_symm : T.IsSymmetric := by
    intro x y
    change ⟪(ContinuousLinearMap.adjoint A) (A x), y⟫_ℂ = ⟪x, (ContinuousLinearMap.adjoint A) (A y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hT_inner : ∀ x y : E, ⟪T x, y⟫_ℂ = ⟪A x, A y⟫_ℂ := fun x y =>
    ContinuousLinearMap.adjoint_inner_left A y (A x)
  have hspec : (⨆ μ, Module.End.eigenspace (T : Module.End ℂ E) μ)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT_compact hT_symm
  have hle : (⨆ μ, Module.End.eigenspace (T : Module.End ℂ E) μ) ≤
      Submodule.span ℂ {x : E | x ≠ 0 ∧ ∃ lam : ℝ, ∀ y : E, ⟪x, y⟫_ℂ = (lam : ℂ) * ⟪A x, A y⟫_ℂ} := by
    refine iSup_le fun μ x hx => ?_
    by_cases hx0 : x = 0
    · simp [hx0]
    have hTx : T x = μ • x := Module.End.mem_eigenspace_iff.mp hx
    have hAx : A x ≠ 0 := fun h0 => hx0 (hA_inj (by rw [h0, map_zero]))
    have hpos : 0 < ‖A x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hAx)
    have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have hμ_eq : μ = ((‖A x‖ ^ 2 / ‖x‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ⟪x, T x⟫_ℂ = ⟪A x, A x⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right A x (A x)
      rw [hTx, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      have hne : ((‖x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos)
      rw [Complex.ofReal_div]
      exact eq_div_of_mul_eq hne (by simpa [mul_comm] using h1)
    set r : ℝ := ‖A x‖ ^ 2 / ‖x‖ ^ 2
    have hr_pos : 0 < r := div_pos hpos hxpos
    refine Submodule.subset_span ⟨hx0, r⁻¹, fun y => ?_⟩
    rw [← hT_inner, hTx, hμ_eq, inner_smul_left]
    simp only [Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hr_pos), Complex.ofReal_one,
      one_mul]
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro z hz
  have hz' : z ∈ (⨆ μ, Module.End.eigenspace (T : Module.End ℂ E) μ)ᗮ :=
    Submodule.orthogonal_le (hle.trans (Submodule.le_topologicalClosure _)) hz
  rw [hspec] at hz'
  exact hz'

lemma spectral_completeness_submodule
    {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (K : Submodule ℂ H) [CompleteSpace K]
    (A : K →L[ℂ] F) (hA_compact : IsCompactOperator A) (hA_inj : Function.Injective A) :
    (Submodule.span ℂ
      {x : K | x ≠ 0 ∧ ∃ lam : ℝ, ∀ y : K, ⟪x, y⟫_ℂ = (lam : ℂ) * ⟪A x, A y⟫_ℂ}).topologicalClosure = ⊤ :=
  spectral_completeness_of_compact_injective A hA_compact hA_inj

lemma completeness_proof : Completeness := by
  intro a b ha0 ha1 hb
  refine ⟨J_op, J_op_ae_eq, ?_, ?_, ?_⟩
  · -- Condition (2): formEquation ↔ interfaceEquation
    intro lam u
    refine ⟨formEquation_imp_interfaceEquation ha0 ha1, fun hif => ?_⟩
    rcases interfaceEquation_imp_exists_formEquation ha0 ha1 hif with ⟨u', hu', hform'⟩
    have heq : u' = u := Subtype.ext (primitive_injective hu')
    rwa [← heq]
  · -- Condition (3): interfaceEquation → ∃ u, primitive u = f ∧ formEquation
    intro lam f hif
    exact interfaceEquation_imp_exists_formEquation ha0 ha1 hif
  -- Now apply abstract spectral completeness to JM : formSubmodule a b →L[ℂ] L2I
  let M := formSubmodule a b
  have : CompleteSpace M := (isClosed_formSubmodule a b).completeSpace_coe
  let JM : M →L[ℂ] L2I := J_op.comp (formProj a b)
  have hJM_compact : IsCompactOperator JM := isCompactOperator_J_op.comp_clm (formProj a b)
  have hJM_inj : Function.Injective JM := by
    intro x y hxy
    have hproj : formProj a b x = formProj a b y := J_op_injective hxy
    rw [← formEmbed_formProj a b x, ← formEmbed_formProj a b y, hproj]
  let modesM : Set M :=
    {x : M | x ≠ 0 ∧ ∃ lam : ℝ, ∀ y : M, ⟪x, y⟫_ℂ = (lam : ℂ) * ⟪JM x, JM y⟫_ℂ}
  have hdense_M : (Submodule.span ℂ modesM).topologicalClosure = ⊤ :=
    spectral_completeness_submodule (formSubmodule a b) JM hJM_compact hJM_inj
  have hspan_image : ∀ x ∈ Submodule.span ℂ modesM,
      formProj a b x ∈ Submodule.span ℂ (interfaceModes a b) := by
    intro x hx
    have hle : Submodule.span ℂ modesM ≤
        (Submodule.span ℂ (interfaceModes a b)).comap (formProj a b).toLinearMap := by
      rw [Submodule.span_le]
      rintro y ⟨hy0, lam, hyeq⟩
      have hform_y : formEquation a b J_op lam (formProj a b y) := by
        intro v
        have h1 := hyeq (formEmbed a b v)
        have h2 : ⟪y, formEmbed a b v⟫_ℂ = ⟪(formProj a b y : L2I), (v : L2I)⟫_ℂ +
            (b : ℂ) * (star (primitive (formProj a b y) a) * primitive v a) :=
          formSubmodule_inner a hb y (formEmbed a b v)
        rw [← h2]
        exact h1
      have hif_y : interfaceEquation a b lam (primitive (formProj a b y)) :=
        formEquation_imp_interfaceEquation ha0 ha1 hform_y
      have hproj_ne : formProj a b y ≠ 0 := by
        intro h0
        exact hy0 (by rw [← formEmbed_formProj a b y, h0, map_zero])
      exact Submodule.subset_span ⟨hproj_ne, lam, hif_y⟩
    exact hle hx
  -- Condition (5) helper
  have hdense_dir : ∀ u : Dirichlet, ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ Submodule.span ℂ (interfaceModes a b),
        Real.sqrt (‖J_op (u - v)‖ ^ 2 + ‖(u - v : Dirichlet)‖ ^ 2) < ε := by
    intro u ε hε
    set x : M := formEmbed a b u
    set C : ℝ := Real.sqrt (‖J_op‖ ^ 2 + 1)
    have hCpos : 0 < C := Real.sqrt_pos.mpr (by positivity)
    have hx_cl : x ∈ closure ((Submodule.span ℂ modesM : Submodule ℂ M) : Set M) := by
      change x ∈ (Submodule.span ℂ modesM).topologicalClosure
      rw [hdense_M]; trivial
    rw [mem_closure_iff] at hx_cl
    rcases hx_cl (Metric.ball x (ε / C)) Metric.isOpen_ball (Metric.mem_ball_self (div_pos hε hCpos))
      with ⟨y, hy_ball, hy_mem⟩
    refine ⟨formProj a b y, hspan_image y hy_mem, ?_⟩
    have hdist : ‖x - y‖ < ε / C := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy_ball
      exact hy_ball
    have hproj_norm : ‖u - formProj a b y‖ ≤ ‖x - y‖ := by
      have h1 : u - formProj a b y = formProj a b (x - y) := by
        rw [map_sub, formProj_formEmbed]
      rw [h1]
      calc ‖formProj a b (x - y)‖ = ‖prodFstCLM ((x - y : M) : ProdH)‖ := rfl
        _ ≤ ‖prodFstCLM‖ * ‖((x - y : M) : ProdH)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖x - y‖ := by
            have hnorm1 : ‖prodFstCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
            exact mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)
        _ = ‖x - y‖ := one_mul _
    have hJnorm : ‖J_op (u - formProj a b y)‖ ≤ ‖J_op‖ * ‖u - formProj a b y‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hsq : ‖J_op (u - formProj a b y)‖ ^ 2 + ‖u - formProj a b y‖ ^ 2 ≤
        (‖J_op‖ ^ 2 + 1) * ‖x - y‖ ^ 2 := by
      have h1 : ‖J_op (u - formProj a b y)‖ ^ 2 ≤ (‖J_op‖ * ‖u - formProj a b y‖) ^ 2 := by
        have hnn1 : 0 ≤ ‖J_op (u - formProj a b y)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖J_op‖ * ‖u - formProj a b y‖ :=
          mul_nonneg (ContinuousLinearMap.opNorm_nonneg J_op) (norm_nonneg _)
        exact sq_le_sq' (by linarith) hJnorm
      have h2 : ‖u - formProj a b y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u - formProj a b y), norm_nonneg (x - y)]) hproj_norm
      nlinarith [sq_nonneg ‖J_op‖]
    calc Real.sqrt (‖J_op (u - formProj a b y)‖ ^ 2 + ‖u - formProj a b y‖ ^ 2)
        ≤ Real.sqrt ((‖J_op‖ ^ 2 + 1) * ‖x - y‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = C * ‖x - y‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hCpos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hCpos)
  refine ⟨?_, hdense_dir⟩
  -- Condition (4): (Submodule.span ℂ (interfaceL2 a b)).topologicalClosure = ⊤
  rw [eq_top_iff]
  intro h _
  change h ∈ closure ((Submodule.span ℂ (interfaceL2 a b) : Submodule ℂ L2I) : Set L2I)
  rw [mem_closure_iff]
  intro U hU hhU
  rw [Metric.isOpen_iff] at hU
  rcases hU h hhU with ⟨ε, hε, hball⟩
  -- First approximate h by J_op u using density of range J_op
  have hh_cl : h ∈ closure ((LinearMap.range J_op.toLinearMap : Submodule ℂ L2I) : Set L2I) := by
    change h ∈ (LinearMap.range J_op.toLinearMap).topologicalClosure
    rw [dense_range_J_op]; trivial
  rw [mem_closure_iff] at hh_cl
  rcases hh_cl (Metric.ball h (ε / 2)) Metric.isOpen_ball (Metric.mem_ball_self (half_pos hε))
    with ⟨_, hu_ball, ⟨u, rfl⟩⟩
  -- Now approximate u by v ∈ span (interfaceModes a b)
  rcases hdense_dir u (ε / 2) (half_pos hε) with ⟨v, hv_mem, hv_close⟩
  have hJv_mem : J_op v ∈ Submodule.span ℂ (interfaceL2 a b) := by
    have hle : Submodule.span ℂ (interfaceModes a b) ≤
        (Submodule.span ℂ (interfaceL2 a b)).comap J_op.toLinearMap := by
      rw [Submodule.span_le]
      rintro w ⟨hw0, lam, hif⟩
      apply Submodule.subset_span
      refine ⟨primitive w, lam, ?_, hif, J_op_ae_eq w⟩
      intro hp0
      have hw0' : (w : L2I) = 0 := primitive_injective (by rw [hp0]; ext x; simp [primitive])
      exact hw0 (Subtype.ext hw0')
    exact hle hv_mem
  refine ⟨J_op v, hball ?_, hJv_mem⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ‖J_op u - h‖ < ε / 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hu_ball
    exact hu_ball
  have h2 : ‖J_op (u - v)‖ < ε / 2 := by
    calc ‖J_op (u - v)‖ = Real.sqrt (‖J_op (u - v)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖J_op (u - v)‖ ^ 2 + ‖(u - v : Dirichlet)‖ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖(u - v : Dirichlet)‖])
      _ < ε / 2 := hv_close
  have h3 : J_op v - h = (J_op u - h) - J_op (u - v) := by
    rw [map_sub]; abel
  rw [h3]
  calc ‖(J_op u - h) - J_op (u - v)‖
      ≤ ‖J_op u - h‖ + ‖J_op (u - v)‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end

end OMA.P_mo_324651

theorem OMA.solution : type_of% @OMA.S_mo_324651.main :=
  OMA.P_mo_324651.completeness_proof
