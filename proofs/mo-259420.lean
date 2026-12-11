import OMAStatements.S_mo_259420

open OMA.S_mo_259420 MeasureTheory Filter Manifold Bundle Set
open scoped ENNReal ContDiff Topology Bundle Matrix

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private noncomputable abbrev I (d : ℕ) := 𝓘(ℝ, E d)

section
variable {d k : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (E d) M]
  [RiemannianBundle (fun x : M => TangentSpace (I d) x)]

private noncomputable def onb (x : M) : OrthonormalBasis (Fin d) ℝ (TangentSpace (I d) x) :=
  letI : FiniteDimensional ℝ (TangentSpace (I d) x) := inferInstanceAs (FiniteDimensional ℝ (E d))
  (stdOrthonormalBasis ℝ (TangentSpace (I d) x)).reindex
    (finCongr (by change Module.finrank ℝ (E d) = d; simp))

private noncomputable def iso (k : ℕ) (x : M) :
    MultilinearMap ℝ (fun _ : Fin k => TangentSpace (I d) x) ℝ ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin k → Fin d) :=
  let e := onb (d := d) x
  { toFun := fun S => WithLp.toLp 2 fun idx => S fun r => e (idx r)
    map_add' := fun _ _ => by ext; simp
    map_smul' := fun _ _ => by ext; simp
    invFun := fun c =>
      ∑ idx, (MultilinearMap.mkPiRing ℝ (Fin k) (c idx)).compLinearMap
        fun r => (innerSL ℝ (e (idx r))).toLinearMap
    left_inv := fun S => by
      ext w
      conv_rhs => rw [show w = fun r => ∑ a, inner ℝ (e a) (w r) • e a from
        funext fun r => (e.sum_repr' (w r)).symm]
      rw [S.map_sum]; simp [S.map_smul_univ]
    right_inv := fun c => by
      ext jdx
      have h : ∀ idx : Fin k → Fin d,
          (∏ r, inner ℝ (e (idx r)) (e (jdx r))) = if idx = jdx then 1 else 0 := fun idx => by
        split_ifs with he
        · subst he; simp
        · obtain ⟨r, hr⟩ := Function.ne_iff.mp he
          exact Finset.prod_eq_zero (Finset.mem_univ r)
            (by simp [orthonormal_iff_ite.mp e.orthonormal, hr])
      simp [h] }

private lemma norm_iso (T : TensorField d k M) (x : M) :
    tensorNorm T x = ‖iso k x (T x)‖ := by
  let _ : FiniteDimensional ℝ (TangentSpace (I d) x) := inferInstanceAs (FiniteDimensional ℝ (E d))
  have hdim : Module.finrank ℝ (TangentSpace (I d) x) = d := by
    change Module.finrank ℝ (E d) = d; simp
  rw [tensorNorm, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt <| Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (finCongr hdim))
    _ _ fun idx => by simp [iso, onb, Real.norm_eq_abs, sq_abs]

private lemma tnorm_nn (T : TensorField d k M) (x : M) : 0 ≤ tensorNorm T x :=
  norm_iso T x ▸ norm_nonneg _

variable [IsManifold (I d) ∞ M]

private lemma chart_metric_norm (φ : atlas (E d) M) {x : M} (hx : x ∈ φ.1.source) :
    0 < (metricMatrix φ x).det ∧
    ∀ T : TensorField d k M, (tensorNorm T x) ^ 2 =
      ∑ idx : Fin k → Fin d, ∑ jdx : Fin k → Fin d,
        T x (fun r => coordBasis φ x (idx r)) *
        T x (fun r => coordBasis φ x (jdx r)) *
        ∏ r, (metricMatrix φ x)⁻¹ (idx r) (jdx r) := by
  let L : TangentSpace (I d) x ≃ₗ[ℝ] E d :=
    ((tangentBundleCore (I d) M).localTriv φ).linearEquivAt ℝ x hx
  let e := onb (d := d) x
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i a => L (e a) i
  let C : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a i => inner ℝ (e a) (coordBasis φ x i)
  have hLcb : ∀ i, L (coordBasis φ x i) = EuclideanSpace.single i (1 : ℝ) := fun i => by
    rw [show coordBasis φ x i = L.symm (EuclideanSpace.single i (1 : ℝ)) from
      (((tangentBundleCore (I d) M).localTriv φ).linearEquivAt_symm_apply x hx _).symm,
      L.apply_symm_apply]
  have hv : ∀ v : TangentSpace (I d) x, ∑ i, L v i • coordBasis φ x i = v := fun v =>
    L.injective <| by ext j; simp [map_sum, map_smul, hLcb, Finset.sum_apply, Pi.single_apply]
  have hCA : C * A = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, C, A]
    calc ∑ i, inner ℝ (e a) (coordBasis φ x i) * L (e b) i
        = inner ℝ (e a) (∑ i, L (e b) i • coordBasis φ x i) := by
          rw [inner_sum]; simp [inner_smul_right, mul_comm]
      _ = if a = b then 1 else 0 := by rw [hv]; exact orthonormal_iff_ite.mp e.orthonormal a b
  have hG : metricMatrix φ x = Cᵀ * C := by
    ext i j
    simpa [metricMatrix, Matrix.mul_apply, C, real_inner_comm (coordBasis φ x i)] using
      (e.sum_inner_mul_inner (coordBasis φ x i) (coordBasis φ x j)).symm
  have hGdet : 0 < (metricMatrix φ x).det := by
    rw [hG, Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_pos.mpr fun h => by have := congrArg Matrix.det hCA; simp [h] at this
  have hGinv : (metricMatrix φ x)⁻¹ = A * Aᵀ := Matrix.inv_eq_right_inv <| by
    calc metricMatrix φ x * (A * Aᵀ) = Cᵀ * (C * A) * Aᵀ := by simp [hG, Matrix.mul_assoc]
      _ = (A * C)ᵀ := by rw [hCA, Matrix.mul_one, Matrix.transpose_mul]
      _ = 1 := by rw [mul_eq_one_comm.mp hCA, Matrix.transpose_one]
  refine ⟨hGdet, fun T => ?_⟩
  rw [norm_iso, EuclideanSpace.norm_sq_eq]
  let t : (Fin k → Fin d) → ℝ := fun idx => T x fun r => coordBasis φ x (idx r)
  have hTe : ∀ α : Fin k → Fin d, iso k x (T x) α =
      ∑ idx, (∏ r, A (idx r) (α r)) * t idx := fun α => by
    change T x (fun r => e (α r)) = _
    conv_lhs => rw [show (fun r => e (α r)) =
      fun r => ∑ i, A i (α r) • coordBasis φ x i from funext fun r => (hv _).symm]
    simp [(T x).map_sum, (T x).map_smul_univ, t]
  calc ∑ α : Fin k → Fin d, ‖iso k x (T x) α‖ ^ 2
      = ∑ α : Fin k → Fin d, ∑ idx, ∑ jdx,
          t idx * t jdx * ∏ r, (A (idx r) (α r) * A (jdx r) (α r)) :=
        Finset.sum_congr rfl fun α _ => by
          rw [Real.norm_eq_abs, sq_abs, hTe, sq]
          simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.prod_mul_distrib]
          exact Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun jdx _ => by ring
    _ = ∑ idx, ∑ jdx, t idx * t jdx * ∏ r, (metricMatrix φ x)⁻¹ (idx r) (jdx r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun jdx _ => ?_
        rw [← Finset.mul_sum, ← Fintype.prod_sum fun r a => A (idx r) a * A (jdx r) a]
        congr 2; ext r; simp [hGinv, Matrix.mul_apply]

variable [IsContinuousRiemannianBundle (E d) (fun x : M => TangentSpace (I d) x)]

private lemma metric_contOn (φ : atlas (E d) M) :
    ContinuousOn (fun y => metricMatrix φ (φ.1.symm y)) φ.1.target := by
  let tr := (tangentBundleCore (I d) M).localTriv φ
  have hcb : ∀ i, ContinuousOn (fun x => TotalSpace.mk' (E d) x (coordBasis φ x i)) φ.1.source :=
    fun i =>
      (tr.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuousOn_id.prodMk continuousOn_const) fun x hx => by
          change (x, EuclideanSpace.single i (1 : ℝ)) ∈ tr.target
          rw [tr.target_eq]; exact ⟨hx, trivial⟩).congr fun x hx => tr.mk_symm hx _
  exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
    ((hcb i).inner_bundle (hcb j)).comp φ.1.continuousOn_symm φ.1.mapsTo_symm

private lemma preimage_inter_meas {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {f : α → β} {s : Set α} {t : Set β}
    (hf : ContinuousOn f s) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) :=
  (show s ∩ f ⁻¹' t = Subtype.val '' (s.domRestrict f ⁻¹' t) by ext; aesop) ▸
    (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hf).measurable ht)

variable [MeasurableSpace M] [BorelSpace M]

private lemma chart_measure {μ : Measure M} (hμ : IsRiemannianVolumeMeasure d μ)
    (φ : atlas (E d) M) :
    (μ.restrict φ.1.source).map φ.1 ≪ volume.restrict φ.1.target ∧
    ∀ {P : M → Prop}, (∀ᵐ x ∂μ, P x) → ∀ᵐ y ∂volume.restrict φ.1.target, P (φ.1.symm y) := by
  let ν := volume.restrict φ.1.target
  let ρ : E d → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt (metricMatrix φ (φ.1.symm y)).det)
  let νρ := ν.withDensity ρ
  have hρ_cont : ContinuousOn ρ φ.1.target :=
    (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).comp_continuousOn
      (continuous_id.matrix_det.comp_continuousOn (metric_contOn φ))
  have hsymm_aem : AEMeasurable φ.1.symm νρ :=
    (φ.1.continuousOn_symm.aemeasurable φ.1.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hmap' : νρ.map φ.1.symm = μ.restrict φ.1.source := by
    ext B hB
    rw [Measure.map_apply_of_aemeasurable hsymm_aem hB, Measure.restrict_apply hB,
      hμ φ (B ∩ φ.1.source) (hB.inter φ.1.open_source.measurableSet) inter_subset_right,
      φ.1.image_eq_target_inter_inv_preimage inter_subset_right]
    have hset : (φ.1.symm ⁻¹' B : Set (E d)) =ᵐ[νρ]
        (φ.1.target ∩ φ.1.symm ⁻¹' (B ∩ φ.1.source) : Set (E d)) := by
      filter_upwards [(withDensity_absolutelyContinuous ν ρ).ae_le
        (ae_restrict_mem φ.1.open_target.measurableSet)] with y hy
      exact propext ⟨fun h => ⟨hy, h, φ.1.map_target hy⟩, fun h => h.2.1⟩
    rw [measure_congr hset, withDensity_apply _
      (preimage_inter_meas φ.1.continuousOn_symm φ.1.open_target.measurableSet
        (hB.inter φ.1.open_source.measurableSet)),
      Measure.restrict_restrict_of_subset inter_subset_left]
  have hac1 : (μ.restrict φ.1.source).map φ.1 ≪ ν := Measure.AbsolutelyContinuous.mk fun B hB h0 => by
    rw [Measure.map_apply_of_aemeasurable
      (φ.1.continuousOn.aemeasurable φ.1.open_source.measurableSet) hB,
      Measure.restrict_apply' φ.1.open_source.measurableSet, inter_comm,
      hμ φ (φ.1.source ∩ φ.1 ⁻¹' B)
        (preimage_inter_meas φ.1.continuousOn φ.1.open_source.measurableSet hB) inter_subset_left,
      Set.image_inter_preimage, φ.1.image_source_eq_target, inter_comm]
    exact setLIntegral_measure_zero _ _ (by rwa [Measure.restrict_apply hB] at h0)
  have hac2 : ν ≪ νρ := Measure.AbsolutelyContinuous.mk fun s hs h0 => by
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff'
      ((hρ_cont.aemeasurable φ.1.open_target.measurableSet).restrict)] at h0
    have hfalse : ∀ᵐ y ∂(ν.restrict s), False := by
      filter_upwards [h0, ae_restrict_of_ae (ae_restrict_mem φ.1.open_target.measurableSet)] with y hy0 hy
      exact (ENNReal.ofReal_pos.mpr
        (Real.sqrt_pos.mpr (chart_metric_norm (k := 0) φ (φ.1.map_target hy)).1)).ne' hy0
    simpa [ae_iff] using hfalse
  exact ⟨hac1, fun hP => hac2.ae_le (ae_of_ae_map hsymm_aem (hmap'.symm ▸ ae_restrict_of_ae hP))⟩

variable [SecondCountableTopology M]

private lemma aemeasurable_tensorNorm {μ : Measure M} (hμ : IsRiemannianVolumeMeasure d μ)
    {T : TensorField d k M} (hT : IsMeasurableTensor T) :
    AEMeasurable (tensorNorm T) μ := by
  obtain ⟨s, hs_count, hs_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun φ : atlas (E d) M => φ.1.source)
      fun φ => φ.1.open_source
  have : Countable s := hs_count.to_subtype
  rw [← Measure.restrict_univ (μ := μ),
    ← show (⋃ φ : s, φ.1.1.source) = univ by
      rw [iUnion_subtype, hs_eq]
      exact eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨achart (E d) x, mem_chart_source _ x⟩,
    aemeasurable_iUnion_iff]
  rintro ⟨φ, _⟩
  let ν := volume.restrict φ.1.target
  let G := fun y => metricMatrix φ (φ.1.symm y)
  have hM : ContinuousOn G φ.1.target := metric_contOn φ
  have hinv : ∀ a b, AEMeasurable (fun y => (G y)⁻¹ a b) ν := fun a b => by
    have hupd : ContinuousOn (fun y => (G y).updateRow b (Pi.single a 1)) φ.1.target :=
      continuousOn_pi.mpr fun r => by
        by_cases hr : r = b
        · subst hr; exact continuousOn_const.congr fun y _ => Matrix.updateRow_self ..
        · exact ((continuous_apply r).comp_continuousOn hM).congr fun y _ => Matrix.updateRow_ne hr ..
    exact ((((continuous_id.matrix_det.comp_continuousOn hM).inv₀ fun y hy =>
      (chart_metric_norm (k := 0) φ (φ.1.map_target hy)).1.ne').mul
        ((continuous_id.matrix_det.comp_continuousOn hupd).congr
          fun y _ => Matrix.adjugate_apply ..)).congr fun y _ => by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']; rfl).aemeasurable
      φ.1.open_target.measurableSet
  have hnorm_ν : AEMeasurable (fun y => tensorNorm T (φ.1.symm y)) ν := by
    refine (Real.continuous_sqrt.measurable.comp_aemeasurable
      (Finset.aemeasurable_fun_sum Finset.univ fun idx _ =>
        Finset.aemeasurable_fun_sum Finset.univ fun jdx _ =>
          (((hT φ idx).aemeasurable.mul (hT φ jdx).aemeasurable).mul
            (Finset.aemeasurable_fun_prod Finset.univ fun r _ => hinv (idx r) (jdx r))))).congr ?_
    filter_upwards [ae_restrict_mem φ.1.open_target.measurableSet] with y hy
    simp only [Function.comp_apply, Pi.mul_apply, tensorCoordComponent]
    rw [← (chart_metric_norm (k := k) φ (φ.1.map_target hy)).2 T, Real.sqrt_sq (tnorm_nn _ _)]
  have hnorm_map := hnorm_ν.mono_ac (chart_measure hμ φ).1
  have hφ_aem : AEMeasurable φ.1 (μ.restrict φ.1.source) :=
    φ.1.continuousOn.aemeasurable φ.1.open_source.measurableSet
  refine (hnorm_map.measurable_mk.comp_aemeasurable hφ_aem).congr ?_
  filter_upwards [ae_of_ae_map hφ_aem hnorm_map.ae_eq_mk,
    ae_restrict_mem φ.1.open_source.measurableSet] with x hx1 hx2
  simpa [φ.1.left_inv hx2] using hx1.symm

end

theorem OMA.solution : type_of% @OMA.S_mo_259420.main := by
  intro d k p hp M _ _ _ _ _ _ _ _ _ μ hμ T hT hcauchy
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let fNorm : TensorField d k M → M → ℝ≥0∞ := fun A x => ENNReal.ofReal (tensorNorm A x)
  have hfAem : ∀ {A : TensorField d k M}, IsMeasurableTensor A → AEMeasurable (fNorm A) μ :=
    fun hA => ENNReal.continuous_ofReal.measurable.comp_aemeasurable (aemeasurable_tensorNorm hμ hA)
  have hsub_meas : ∀ {A B : TensorField d k M},
      IsMeasurableTensor A → IsMeasurableTensor B → IsMeasurableTensor (A - B) :=
    fun hA hB φ idx => ((hA φ idx).aemeasurable.sub (hB φ idx).aemeasurable).nullMeasurable
  choose N hN using fun m : ℕ => hcauchy ((1 / 2 : ℝ≥0∞) ^ m)
    (ENNReal.pow_pos (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top) m)
  let sub : ℕ → ℕ := Nat.rec (N 0) fun m prev => max (prev + 1) (N (m + 1))
  have hmono : StrictMono sub := strictMono_nat_of_lt_succ fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hge : ∀ m, N m ≤ sub m := fun m => by cases m <;> [exact le_rfl; exact le_max_right _ _]
  let S : ℕ → TensorField d k M := fun m => T (sub m)
  let g : ℕ → M → ℝ≥0∞ := fun m => fNorm (S (m + 1) - S m)
  have hg_aem : ∀ m, AEMeasurable (g m) μ := fun m =>
    hfAem (hsub_meas (hT (sub (m + 1))).1 (hT (sub m)).1)
  have hsum_aem : ∀ K, AEMeasurable (fun x => ∑ m ∈ Finset.range K, g m x) μ := fun K =>
    Finset.aemeasurable_fun_sum _ fun m _ => hg_aem m
  let G : M → ℝ≥0∞ := fun x => ∑' m, g m x
  have hG_int : ∫⁻ x, G x ^ p ∂μ ≤ 2 ^ p := by
    rw [show (fun x => G x ^ p) = fun x => ⨆ K, (∑ m ∈ Finset.range K, g m x) ^ p by
        ext x; rw [show G x = ⨆ K, ∑ m ∈ Finset.range K, g m x from ENNReal.tsum_eq_iSup_nat]
        exact ((ENNReal.strictMono_rpow_of_pos hp_pos).orderIsoOfSurjective _
          (ENNReal.rpow_left_bijective hp_pos.ne').2).map_iSup _,
      lintegral_iSup' (fun K => (hsum_aem K).pow_const p)
        (Eventually.of_forall fun x a b hab =>
          ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hab)) hp_pos.le)]
    refine iSup_le fun K => (ENNReal.rpow_inv_le_iff hp_pos).mp ?_
    have hind : ∀ K, (∫⁻ x, (∑ m ∈ Finset.range K, g m x) ^ p ∂μ) ^ (1 / p) ≤
        ∑ m ∈ Finset.range K, tensorLpENorm μ p (S (m + 1) - S m) := fun K => by
      induction K with
      | zero => simp [ENNReal.zero_rpow_of_pos hp_pos, hp_pos]
      | succ K ih =>
        simpa only [Finset.sum_range_succ, Pi.add_apply, tensorLpENorm, g, fNorm] using
          (ENNReal.lintegral_Lp_add_le (hsum_aem K) (hg_aem K) hp).trans (add_le_add ih le_rfl)
    simpa only [one_div] using (hind K).trans <| (Finset.sum_le_sum fun m _ =>
      (hN m (sub (m + 1)) (sub m) ((hge m).trans (hmono (Nat.lt_succ_self m)).le) (hge m)).le).trans <|
      (ENNReal.sum_le_tsum _).trans_eq (by simp [one_div])
  have hG_ne_top : ∀ᵐ x ∂μ, G x ≠ ⊤ :=
    (ae_lt_top' ((AEMeasurable.tsum hg_aem).pow_const p)
      (ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofNat_ne_top) hG_int)).mono
      fun x hx htop => by
        change G x ^ p < ⊤ at hx; rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hx; exact lt_irrefl ⊤ hx
  have hex : ∀ x, G x ≠ ⊤ → ∃ c, Tendsto (fun m => iso k x (S m x)) atTop (𝓝 c) := fun x hx =>
    cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist (f := fun m => iso k x (S m x)) <|
      (ENNReal.summable_toReal hx).congr fun m => by
        rw [dist_eq_norm, norm_sub_rev, ← map_sub, ← Pi.sub_apply, ← norm_iso,
          ENNReal.toReal_ofReal (tnorm_nn _ _)]
  classical
  let T_lim : TensorField d k M := fun x =>
    if hx : G x ≠ ⊤ then (iso k x).symm (Classical.choose (hex x hx)) else 0
  have hlim : ∀ x, G x ≠ ⊤ → Tendsto (fun m => iso k x (S m x)) atTop (𝓝 (iso k x (T_lim x))) :=
    fun x hx => by
      simp only [T_lim, dif_pos hx, LinearEquiv.apply_symm_apply]
      exact Classical.choose_spec (hex x hx)
  have hT_lim_meas : IsMeasurableTensor T_lim := fun φ idx => by
    refine (aemeasurable_of_tendsto_metrizable_ae' (fun m => (hT (sub m)).1 φ idx |>.aemeasurable)
      ?_).nullMeasurable
    filter_upwards [(chart_measure hμ φ).2 hG_ne_top] with y hy
    let ev : EuclideanSpace ℝ (Fin k → Fin d) →ₗ[ℝ] ℝ :=
      ⟨⟨fun c => (iso k _).symm c fun r => coordBasis φ (φ.1.symm y) (idx r), fun _ _ => by simp⟩,
        fun _ _ => by simp⟩
    simpa [ev, tensorCoordComponent, Function.comp_def, S] using
      (ev.continuous_of_finiteDimensional.tendsto _).comp (hlim (φ.1.symm y) hy)
  have hbound : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N₀, ∀ a, N₀ ≤ a → tensorLpENorm μ p (T a - T_lim) ≤ ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hcauchy ε hε
    refine ⟨N₀, fun a ha => ?_⟩
    rw [tensorLpENorm, one_div, ENNReal.rpow_inv_le_iff hp_pos]
    refine (?_ : ∫⁻ x, fNorm (T a - T_lim) x ^ p ∂μ ≤
        atTop.liminf fun j => ∫⁻ x, fNorm (T a - S j) x ^ p ∂μ).trans ?_
    · refine (lintegral_congr_ae (hG_ne_top.mono fun x hx =>
        (((ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).tendsto _).comp
          (show Tendsto (fun j => tensorNorm (T a - S j) x) atTop (𝓝 (tensorNorm (T a - T_lim) x)) by
            simpa [norm_iso, Pi.sub_apply, map_sub] using
              (tendsto_const_nhds.sub (hlim x hx)).norm)).liminf_eq.symm)).trans_le
        (lintegral_liminf_le' fun j => (hfAem (hsub_meas (hT a).1 (hT (sub j)).1)).pow_const p)
    · refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
      obtain ⟨j, hj1, hj2⟩ := (hb.and (eventually_ge_atTop N₀)).exists
      exact hj1.trans <| (ENNReal.rpow_inv_le_iff hp_pos).mp <| by
        simpa [one_div, tensorLpENorm] using (hN₀ a (sub j) ha (hj2.trans (hmono.id_le j))).le
  obtain ⟨N₀, hN₀⟩ := hbound 1 zero_lt_one
  have hT_lim_fin : tensorLpENorm μ p T_lim ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨(hT N₀).2, ne_top_of_le_ne_top ENNReal.one_ne_top (hN₀ N₀ le_rfl)⟩)
    ((ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (by
        dsimp only [Pi.add_apply]
        rw [← ENNReal.ofReal_add (tnorm_nn _ _) (tnorm_nn _ _)]
        exact ENNReal.ofReal_le_ofReal (by
          simpa [norm_iso, Pi.sub_apply, map_sub] using
            norm_le_norm_add_norm_sub (iso k x (T N₀ x)) (iso k x (T_lim x)))) hp_pos.le)
      (by positivity)).trans (ENNReal.lintegral_Lp_add_le
        (hfAem (hT N₀).1) (hfAem (hsub_meas (hT N₀).1 hT_lim_meas)) hp))
  exact ⟨T_lim, ⟨hT_lim_meas, hT_lim_fin⟩, ENNReal.tendsto_atTop_zero.mpr hbound⟩
