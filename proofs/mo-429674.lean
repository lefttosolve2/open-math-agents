import OMAStatements.S_mo_429674
import Mathlib

-- Problem: mo-429674
-- Upstream: https://mathoverflow.net/questions/429674
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory Set Metric
open scoped ENNReal


namespace OMA.Aux_mo_429674

open OMA.S_mo_429674
open WithLp
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev E (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι
abbrev S (ι : Type) [Fintype ι] := sphere (0 : E ι) 1

noncomputable def actLin (U : Unitary ι) : E ι →ₗ[ℂ] E ι :=
  Matrix.toEuclideanLin (U : Matrix ι ι ℂ)

theorem actLin_mul (U V : Unitary ι) (x : E ι) :
    actLin (U * V) x = actLin U (actLin V x) := by
  simp [actLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

theorem actLin_one (x : E ι) : actLin (1 : Unitary ι) x = x := by
  simp [actLin]

theorem actLin_norm (U : Unitary ι) (x : E ι) : ‖actLin U x‖ = ‖x‖ := by
  let L := (actLin U).toContinuousLinearMap
  apply L.norm_map_iff_adjoint_comp_self.mpr _ x
  have hh : LinearMap.adjoint (actLin U) = actLin U⁻¹ := by
    exact (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (U : Matrix ι ι ℂ)).symm
  ext1 y
  change (ContinuousLinearMap.adjoint L) (actLin U y) = y
  rw [← LinearMap.adjoint_toContinuousLinearMap]
  change (LinearMap.adjoint (actLin U)) (actLin U y) = y
  rw [hh, ← actLin_mul, inv_mul_cancel, actLin_one]

noncomputable def act (U : Unitary ι) (x : S ι) : S ι :=
  ⟨actLin U x.val, by rw [mem_sphere_iff_norm, sub_zero, actLin_norm]; exact (sub_zero x.val) ▸ mem_sphere_iff_norm.mp x.property⟩

theorem act_mul (U V : Unitary ι) (x : S ι) : act (U * V) x = act U (act V x) :=
  Subtype.ext (actLin_mul U V x)

theorem act_one (x : S ι) : act (1 : Unitary ι) x = x :=
  by
  apply Subtype.ext
  exact actLin_one x.val

noncomputable def actIso (U : Unitary ι) : E ι ≃ₗᵢ[ℂ] E ι where
  toLinearMap := actLin U
  invFun := actLin U⁻¹
  left_inv x := by
    change actLin U⁻¹ (actLin U x) = x
    rw [← actLin_mul, inv_mul_cancel, actLin_one]
  right_inv x := by
    change actLin U (actLin U⁻¹ x) = x
    rw [← actLin_mul, mul_inv_cancel, actLin_one]
  norm_map' := actLin_norm U

theorem act_transitive (b : ι) (x : S ι) :
    ∃ U : Unitary ι, act U ⟨EuclideanSpace.single b 1, by simp [mem_sphere_iff_norm]⟩ = x := by
  classical
  have hnorm : ‖x.val‖ = 1 := (sub_zero x.val) ▸ mem_sphere_iff_norm.mp x.property
  have hv : Orthonormal ℂ (({b} : Set ι).domRestrict (fun _ => x.val)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    simp [hij, inner_self_eq_norm_sq_to_K, hnorm]
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (E ι) = Fintype.card ι)
  let A := EuclideanSpace.basisFun ι ℂ
  use ⟨A.toBasis.toMatrix B, A.toMatrix_orthonormalBasis_mem_unitary B⟩
  apply Subtype.ext
  change Matrix.toEuclideanLin (A.toBasis.toMatrix B) (EuclideanSpace.single b 1) = x.val
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [← EuclideanSpace.basisFun_apply]
  change Matrix.toLin A.toBasis A.toBasis (A.toBasis.toMatrix B) (A.toBasis b) = x.val
  rw [Matrix.toLin_self]
  change (∑ j, A.toBasis.repr (B b) j • A.toBasis j) = x.val
  rw [A.toBasis.sum_repr]
  exact hB b (by simp)

theorem unitary_entry_measurable (i j : ι) : Measurable fun U : Unitary ι => U i j := by
  have h : Measurable (fun U : Unitary ι => fun i j => U i j) :=
    Measurable.of_comap_le le_rfl
  exact ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp h

theorem act_measurable_of {α : Type*} [MeasurableSpace α] {u : α → Unitary ι}
    {v : α → S ι} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => act (u x) (v x)) := by
  apply Measurable.subtype_mk
  simp only [actLin, Matrix.toLpLin_apply]
  apply (MeasurableEquiv.toLp 2 (ι → ℂ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.measurable_sum
  intro j hj
  apply ((unitary_entry_measurable i j).comp hu).mul
  exact (((measurable_pi_apply j).comp (MeasurableEquiv.toLp 2 (ι → ℂ)).symm.measurable).comp
    measurable_subtype_coe).comp hv

theorem act_fixed_measurable (U : Unitary ι) : Measurable (act U) := by
  apply Measurable.subtype_mk
  have hm : Measurable (actLin U) := (actLin U).toContinuousLinearMap.continuous.measurable
  exact hm.comp measurable_subtype_coe

theorem orbit_measurable (x : S ι) : Measurable (fun U : Unitary ι => act U x) := by
  apply Measurable.subtype_mk
  change Measurable (fun U : Unitary ι => actLin U x.val)
  simp only [actLin, Matrix.toLpLin_apply]
  apply (MeasurableEquiv.toLp 2 (ι → ℂ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => (unitary_entry_measurable i j).mul_const _

theorem inv_measurable : Measurable (Inv.inv : Unitary ι → Unitary ι) := by
  apply Measurable.of_comap_le
  change (MeasurableSpace.comap (fun U : Unitary ι => fun i j => U i j)
    (inferInstance : MeasurableSpace (ι → ι → ℂ))).comap Inv.inv ≤ _
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  change Measurable fun U : Unitary ι => star (U j i)
  exact Complex.continuous_conj.measurable.comp (unitary_entry_measurable j i)

omit [DecidableEq ι] in
theorem coordinate_haar : (coordinateVolume ι).IsAddHaarMeasure :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => ℂ)).symm.isAddHaarMeasure_map volume

theorem coordinate_invariant (U : Unitary ι) :
    (coordinateVolume ι).map (actLin U) = coordinateVolume ι := by
  let e : E ι ≃ₗᵢ[ℝ] E ι :=
    { (actIso U).toLinearEquiv.restrictScalars ℝ with norm_map' := actLin_norm U }
  let _ : (coordinateVolume ι).IsAddHaarMeasure := coordinate_haar
  have h := Measure.isAddLeftInvariant_eq_smul (coordinateVolume ι) (volume : Measure (E ι))
  rw [h, Measure.map_smul]
  congr 1
  exact e.measurePreserving.map_eq

theorem sector_preimage (U : Unitary ι) (t : Set (S ι)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (act U ⁻¹' t)) =
      actLin U ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' t)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩
    change actLin U (r • z.val) ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' t)
    refine ⟨r, hr, (act U z).val, ⟨act U z, hz, rfl⟩, ?_⟩
    exact ((actLin U).map_smul_of_tower r z.val).symm
  · intro hx
    change actLin U x ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' t) at hx
    obtain ⟨r, hr, _, ⟨z, hz, rfl⟩, heq⟩ := hx
    refine ⟨r, hr, (act U⁻¹ z).val, ⟨act U⁻¹ z, ?_, rfl⟩, ?_⟩
    · change act U (act U⁻¹ z) ∈ t
      rwa [← act_mul, mul_inv_cancel, act_one]
    · apply (actIso U).injective
      change actLin U (r • actLin U⁻¹ z.val) = actLin U x
      rwa [(actLin U).map_smul_of_tower, ← actLin_mul, mul_inv_cancel, actLin_one]

theorem angular_invariant (U : Unitary ι) :
    (coordinateVolume ι).toSphere.map (act U) = (coordinateVolume ι).toSphere := by
  have hm : Measurable (act U) :=
    act_fixed_measurable _
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs, sector_preimage]
  congr 1
  have hs' : MeasurableSet (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    let e := (homeomorphUnitSphereProd (E ι)).symm
    have h := (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E ι)).compl).comp
      e.measurableEmbedding
    have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' s) =
        (fun p : S ι × Ioi (0 : ℝ) => (e p).val) ''
          (s ×ˢ Iio (⟨1, mem_Ioi.mpr one_pos⟩ : Ioi (0 : ℝ))) := by
      ext y
      simp only [Set.mem_smul, Set.mem_image, Set.mem_Ioo, Set.mem_prod, Set.mem_Iio,
        Prod.exists, e, homeomorphUnitSphereProd_symm_apply_coe]
      constructor
      · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, ⟨r, hr.1⟩, ⟨hx, hr.2⟩, rfl⟩
      · rintro ⟨x, r, ⟨hx, hr⟩, rfl⟩
        exact ⟨r, ⟨r.property, hr⟩, x.val, ⟨x, hx, rfl⟩, rfl⟩
    rw [hset]
    exact h.measurableSet_image' (hs.prod measurableSet_Iio)
  have hu : Measurable (actLin U) := (actLin U).toContinuousLinearMap.continuous.measurable
  rw [← Measure.map_apply hu hs', coordinate_invariant]

theorem sphere_invariant (U : Unitary ι) :
    (sphereProbability ι).map (act U) = sphereProbability ι := by
  unfold sphereProbability
  rw [Measure.map_smul, angular_invariant]

omit [DecidableEq ι] in
theorem sphere_isProbability [Nonempty ι] : IsProbabilityMeasure (sphereProbability ι) := by
  let _ : (coordinateVolume ι).IsAddHaarMeasure := coordinate_haar
  have hn : (coordinateVolume ι).toSphere univ ≠ 0 :=
    (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
  refine ⟨?_⟩
  exact ENNReal.inv_mul_cancel hn (measure_ne_top _ _)

noncomputable def base (b : ι) : S ι :=
  ⟨EuclideanSpace.single b 1, by simp [mem_sphere_iff_norm]⟩

theorem measurePreserving_left (μ : Measure (Unitary ι)) [μ.IsMulLeftInvariant]
    (V : Unitary ι) : MeasurePreserving (fun U => V * U) μ μ := by
  refine ⟨?_, MeasureTheory.map_mul_left_eq_self μ V⟩
  apply Measurable.of_comap_le
  change (MeasurableSpace.comap (fun U : Unitary ι => fun i j => U i j)
    (inferInstance : MeasurableSpace (ι → ι → ℂ))).comap (fun U => V * U) ≤ _
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  change Measurable fun U : Unitary ι => ∑ k, V i k * U k j
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul (unitary_entry_measurable k j)

theorem orbit_invariant (μ : Measure (Unitary ι)) [μ.IsMulLeftInvariant]
    (b : ι) (V : Unitary ι) :
    (μ.map (fun U => act U (base b))).map (act V) = μ.map (fun U => act U (base b)) := by
  have hm : Measurable (fun U : Unitary ι => act U (base b)) :=
    orbit_measurable _
  have hv : Measurable (act V) :=
    act_fixed_measurable _
  conv_rhs => rw [← (measurePreserving_left μ V).map_eq,
    Measure.map_map hm (measurePreserving_left μ V).measurable]
  rw [Measure.map_map hv hm]
  congr 1
  funext U
  exact (act_mul V U (base b)).symm

theorem orbit_unique (μ : Measure (Unitary ι)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (b : ι) (ν : Measure (S ι)) [IsProbabilityMeasure ν]
    (hν : ∀ U : Unitary ι, ν.map (act U) = ν) :
    ν = μ.map (fun U => act U⁻¹ (base b)) := by
  ext s hs
  let f : S ι → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hs
  have hact : Measurable (fun p : Unitary ι × S ι => act p.1⁻¹ p.2) :=
    act_measurable_of ((inv_measurable (ι := ι)).comp measurable_fst) measurable_snd
  have hm : Measurable (fun U : Unitary ι => act U⁻¹ (base b)) :=
    (orbit_measurable (base b)).comp inv_measurable
  have hleft (U : Unitary ι) : ∫⁻ x, f (act U⁻¹ x) ∂ν = ν s := by
    have hu : Measurable (act U⁻¹) :=
      act_fixed_measurable _
    rw [← lintegral_map hf hu, hν, lintegral_indicator hs]
    simp
  have hright (x : S ι) : (∫⁻ U, f (act U⁻¹ x) ∂μ) = ∫⁻ U, f (act U⁻¹ (base b)) ∂μ := by
    obtain ⟨V, hV⟩ := act_transitive b x
    rw [← hV]
    change (∫⁻ U, f (act U⁻¹ (act V (base b))) ∂μ) = _
    have hh (U : Unitary ι) : act U⁻¹ (act V (base b)) = act (V⁻¹ * U)⁻¹ (base b) := by
      rw [← act_mul, mul_inv_rev, inv_inv]
    simp_rw [hh]
    exact (measurePreserving_left μ V⁻¹).lintegral_comp (hf.comp hm)
  calc
    ν s = ∫⁻ U : Unitary ι, ∫⁻ x, f (act U⁻¹ x) ∂ν ∂μ := by simp [hleft]
    _ = ∫⁻ x, ∫⁻ U, f (act U⁻¹ x) ∂μ ∂ν :=
      lintegral_lintegral_swap (hf.comp hact).aemeasurable
    _ = (μ.map (fun U => act U⁻¹ (base b))) s := by
      simp only [hright, lintegral_const, measure_univ, mul_one]
      rw [← lintegral_map hf hm, lintegral_indicator hs]
      simp

theorem orbit_law (μ : Measure (Unitary ι)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (b : ι) : μ.map (fun U => act U (base b)) = sphereProbability ι := by
  let _ : Nonempty ι := ⟨b⟩
  let _ := sphere_isProbability (ι := ι)
  have hm : Measurable (fun U : Unitary ι => act U (base b)) :=
    orbit_measurable _
  let _ := Measure.isProbabilityMeasure_map hm.aemeasurable (μ := μ)
  exact (orbit_unique μ b _ (orbit_invariant μ b)).trans
    (orbit_unique μ b _ sphere_invariant).symm

omit [DecidableEq ι] in
theorem real_dimension : Module.finrank ℝ (E ι) = 2 * Fintype.card ι := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (E ι), Complex.finrank_real_complex, finrank_euclideanSpace]

noncomputable def normMoment (a : ι → ℕ) (x : E ι) : ℝ :=
  ∏ i, ‖x i‖ ^ (2 * a i)

omit [DecidableEq ι] in
theorem normMoment_smul (a : ι → ℕ) (r : ℝ) (hr : 0 ≤ r) (x : E ι) :
    normMoment a (r • x) = r ^ (2 * ∑ i, a i) * normMoment a x := by
  simp only [normMoment, PiLp.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

theorem gamma_radial (k : ℕ) :
    (∫ r in Ioi (0 : ℝ), r ^ (2 * k + 1) * Real.exp (-r ^ (2 : ℕ))) =
      (k.factorial : ℝ) / 2 := by
  have hq : (-1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (by norm_num) hq
  have harg : (((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 := by push_cast; ring
  have hm : (1 / (2 : ℝ)) * (k.factorial : ℝ) = (k.factorial : ℝ) / 2 := by ring
  simpa only [Real.rpow_natCast, Real.rpow_two, harg, Real.Gamma_nat_eq_factorial, hm] using h

theorem gamma_coordinate (k : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ (2 : ℕ))) =
      Real.pi * (k.factorial : ℝ) := by
  have hq : (-2 : ℝ) < ((2 * k : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (by norm_num) hq
  have harg : (((2 * k : ℕ) : ℝ) + 2) / 2 = (k : ℝ) + 1 := by push_cast; ring
  have hm : 2 * Real.pi / 2 = Real.pi := by ring
  simpa only [Real.rpow_natCast, Real.rpow_two, harg, Real.Gamma_nat_eq_factorial, hm] using h

omit [DecidableEq ι] in
theorem gaussian_coordinates (a : ι → ℕ) :
    (∫ x, normMoment a x * Real.exp (-‖x‖ ^ (2 : ℕ)) ∂coordinateVolume ι) =
      Real.pi ^ Fintype.card ι * ∏ i, ((a i).factorial : ℝ) := by
  rw [coordinateVolume, (MeasurableEquiv.toLp 2 (ι → ℂ)).measurableEmbedding.integral_map]
  have h (x : ι → ℂ) :
      normMoment a (toLp 2 x) * Real.exp (-‖toLp 2 x‖ ^ (2 : ℕ)) =
        ∏ i, ‖x i‖ ^ (2 * a i) * Real.exp (-‖x i‖ ^ (2 : ℕ)) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
    rfl
  change (∫ x : ι → ℂ, normMoment a (toLp 2 x) * Real.exp (-‖toLp 2 x‖ ^ (2 : ℕ))) = _
  simp_rw [h]
  rw [volume_pi, integral_fintype_prod_eq_prod (fun i (z : ℂ) =>
    ‖z‖ ^ (2 * a i) * Real.exp (-‖z‖ ^ (2 : ℕ)))]
  simp_rw [gamma_coordinate, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem radial_density (n m : ℕ) :
    (∫ r : Ioi (0 : ℝ), r.val ^ m * Real.exp (-r.val ^ (2 : ℕ)) ∂Measure.volumeIoiPow n) =
      ∫ r in Ioi (0 : ℝ), r ^ (n + m) * Real.exp (-r ^ (2 : ℕ)) := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => (r ^ n).toNNReal • (r ^ m * Real.exp (-r ^ (2 : ℕ))))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul, pow_add, mul_assoc]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

omit [DecidableEq ι] in
theorem gaussian_polar [Nonempty ι] (a : ι → ℕ) :
    (∫ x, normMoment a x * Real.exp (-‖x‖ ^ (2 : ℕ)) ∂coordinateVolume ι) =
      (∫ x : S ι, normMoment a x.val ∂(coordinateVolume ι).toSphere) *
        (((Fintype.card ι - 1 + ∑ i, a i).factorial : ℝ) / 2) := by
  let μ := coordinateVolume ι
  let _ : μ.IsAddHaarMeasure := coordinate_haar
  let e := homeomorphUnitSphereProd (E ι)
  let f : E ι → ℝ := fun x => normMoment a x * Real.exp (-‖x‖ ^ (2 : ℕ))
  let p := Module.finrank ℝ (E ι) - 1
  let k := ∑ i, a i
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hexp : p + 2 * k = 2 * (Fintype.card ι - 1 + k) + 1 := by
    dsimp [p]
    rw [real_dimension]
    omega
  change (∫ x, f x ∂μ) = _
  calc
    _ = ∫ x : ({0}ᶜ : Set (E ι)), f x.val ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫ y : S ι × Ioi (0 : ℝ), f (y.2.val • y.1.val) ∂μ.toSphere.prod (.volumeIoiPow p) := by
      have h := (μ.measurePreserving_homeomorphUnitSphereProd).integral_comp e.measurableEmbedding
        (fun y => f (e.symm y).val)
      simpa only [e, Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe] using h
    _ = ∫ y : S ι × Ioi (0 : ℝ), normMoment a y.1.val *
        (y.2.val ^ (2 * k) * Real.exp (-y.2.val ^ (2 : ℕ))) ∂μ.toSphere.prod (.volumeIoiPow p) := by
      apply integral_congr_ae
      filter_upwards with y
      have hy : ‖y.1.val‖ = 1 := by
        simpa only [mem_sphere_iff_norm, sub_zero] using y.1.property
      rw [show f (y.2.val • y.1.val) = normMoment a (y.2.val • y.1.val) *
        Real.exp (-‖y.2.val • y.1.val‖ ^ (2 : ℕ)) from rfl,
        normMoment_smul a _ y.2.property.le, norm_smul, hy, mul_one, Real.norm_eq_abs,
        abs_of_pos y.2.property]
      ring
    _ = _ := by
      rw [integral_prod_mul (fun x : S ι => normMoment a x.val)
        (fun r : Ioi (0 : ℝ) => r.val ^ (2 * k) * Real.exp (-r.val ^ (2 : ℕ))),
        radial_density, hexp, gamma_radial]

omit [DecidableEq ι] in
theorem sphere_normMoment [Nonempty ι] (a : ι → ℕ) :
    (∫ x : S ι, normMoment a x.val ∂sphereProbability ι) =
      (∏ i, ((a i).factorial : ℝ)) * ((Fintype.card ι - 1).factorial : ℝ) /
        ((Fintype.card ι - 1 + ∑ i, a i).factorial : ℝ) := by
  let σ := (coordinateVolume ι).toSphere
  have hz : (∫ x : S ι, normMoment (fun _ => 0) x.val ∂σ) = σ.real univ := by
    simp [normMoment, integral_const, smul_eq_mul]
  have h0 := (gaussian_polar (ι := ι) (fun _ => 0)).symm.trans (gaussian_coordinates (ι := ι) (fun _ => 0))
  change (∫ x : S ι, normMoment (fun _ => 0) x.val ∂σ) * _ = _ at h0
  simp only [hz, Finset.sum_const_zero, add_zero, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, mul_one] at h0
  have h := (gaussian_polar a).symm.trans (gaussian_coordinates a)
  change (∫ x : S ι, normMoment a x.val ∂σ) * _ = _ at h
  rw [← h0] at h
  have hσ : σ.real univ ≠ 0 := by
    intro hn
    rw [hn, zero_mul] at h0
    exact (pow_ne_zero _ Real.pi_ne_zero) h0.symm
  have hfac : (((Fintype.card ι - 1 + ∑ i, a i).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  change (∫ x : S ι, normMoment a x.val ∂(σ univ)⁻¹ • σ) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change (σ.real univ)⁻¹ * _ = _
  apply (inv_mul_eq_div ..).trans
  apply (div_eq_iff hσ).mpr
  field_simp [hfac]
  linear_combination 2 * h


def monomial (a b : ι → ℕ) (x : E ι) : ℂ :=
  ∏ i, x i ^ a i * (star (x i)) ^ b i

omit [DecidableEq ι] in
theorem entry_measurable (i : ι) : Measurable (fun x : E ι => x i) :=
  (measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (ι → ℂ)).symm.measurable

omit [DecidableEq ι] in
theorem monomial_measurable (a b : ι → ℕ) : Measurable (monomial a b) := by
  apply Finset.measurable_prod
  intro i hi
  exact ((entry_measurable i).pow_const _).mul
    ((Complex.continuous_conj.measurable.comp (entry_measurable i)).pow_const _)

omit [DecidableEq ι] in
theorem monomial_balanced (a : ι → ℕ) (x : E ι) : monomial a a x = (normMoment a x : ℂ) := by
  unfold monomial normMoment
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← mul_pow]
  change ((x i) * (starRingEnd ℂ) (x i)) ^ a i = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]

theorem diagonal_unitary (d : ι → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Matrix.diagonal d * (Matrix.diagonal d).conjTranspose = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change d i * (starRingEnd ℂ) (d i) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]
  norm_num

theorem diagonal_act (d : ι → ℂ) (hd : ∀ i, ‖d i‖ = 1) (x : S ι) (i : ι) :
    (act ⟨Matrix.diagonal d, diagonal_unitary d hd⟩ x).val i = d i * x.val i := by
  change (Matrix.diagonal d).mulVec x.val.ofLp i = _
  exact Matrix.mulVec_diagonal d _ i

theorem sphere_monomial_zero (a b : ι → ℕ) (hab : a ≠ b) :
    (∫ x : S ι, monomial a b x.val ∂sphereProbability ι) = 0 := by
  classical
  have hex : ∃ j, a j ≠ b j := by
    by_contra h
    apply hab
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hex
  let n := a j + b j + 1
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / (n : ℂ))
  have hz : ‖z‖ = 1 := by
    rw [show ‖z‖ = Real.exp (2 * ↑Real.pi * Complex.I / (n : ℂ)).re from Complex.norm_exp _]
    simp [Complex.mul_re]
  have hprim : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp _ (by dsimp [n]; omega)
  let c := z ^ a j * (star z) ^ b j
  have hc : c ≠ 1 := by
    intro he
    have hne : z ≠ 0 := Complex.exp_ne_zero _
    have hs : star z = z⁻¹ := (Complex.inv_eq_conj hz).symm
    change z ^ a j * (star z) ^ b j = 1 at he
    rw [hs, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hne), one_mul] at he
    exact hj (hprim.pow_inj (by dsimp [n]; omega) (by dsimp [n]; omega) he)
  let d : ι → ℂ := fun i => if i = j then z else 1
  have hd (i : ι) : ‖d i‖ = 1 := by by_cases hi : i = j <;> simp [d, hi, hz]
  let U : Unitary ι := ⟨Matrix.diagonal d, diagonal_unitary d hd⟩
  have hact (x : S ι) : monomial a b (act U x).val = c * monomial a b x.val := by
    unfold monomial
    have hU (i : ι) : (act U x).val i = d i * x.val i := diagonal_act d hd x i
    simp_rw [hU, mul_pow, star_mul]
    have hprod :
        (∏ i, (d i ^ a i * (star (d i)) ^ b i)) = c := by
      rw [Finset.prod_eq_single j]
      · simp [c, d]
      · intro i hi hij
        simp [d, hij]
      · simp
    rw [← hprod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    ring
  let ν := sphereProbability ι
  let f : S ι → ℂ := fun x => monomial a b x.val
  have hf : Measurable f := (monomial_measurable a b).comp measurable_subtype_coe
  have hv := integral_map (μ := ν) (act_fixed_measurable U).aemeasurable hf.aestronglyMeasurable
  change (∫ x, f x ∂ν.map (act U)) = ∫ x, f (act U x) ∂ν at hv
  rw [sphere_invariant] at hv
  have hfcomp (x : S ι) : f (act U x) = c * f x := hact x
  simp_rw [hfcomp, integral_const_mul] at hv
  change (∫ x, f x ∂ν) = 0
  by_contra hn
  apply hc
  apply mul_right_cancel₀ hn
  simpa only [one_mul] using hv.symm

omit [DecidableEq ι] in
theorem sphere_monomial_balanced [Nonempty ι] (a : ι → ℕ) :
    (∫ x : S ι, monomial a a x.val ∂sphereProbability ι) =
      ((∏ i, (a i).factorial : ℕ) : ℂ) * ((Fintype.card ι - 1).factorial : ℂ) /
        ((Fintype.card ι - 1 + ∑ i, a i).factorial : ℂ) := by
  simp_rw [monomial_balanced]
  rw [integral_complex_ofReal (f := fun x : S ι => normMoment a x.val), sphere_normMoment]
  push_cast
  rfl

theorem firstColumn_eq (d₁ d₂ : ℕ) (U : Unitary (Index d₁ d₂)) :
    firstColumn d₁ d₂ U = reshape (act U (base (0, 0))).val := by
  funext i j
  change U (i, j) (0, 0) = (U : Matrix (Index d₁ d₂) (Index d₁ d₂) ℂ).mulVec
    (EuclideanSpace.single (0, 0) 1).ofLp (i, j)
  simp [PiLp.ofLp_single]

theorem reshape_measurable (d₁ d₂ : ℕ) :
    Measurable (fun x : S (Index d₁ d₂) => reshape x.val) := by
  change Measurable (fun (x : S (Index d₁ d₂)) (i : Fin (d₁ + 1)) (j : Fin (d₂ + 1)) => x.val (i, j))
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    (entry_measurable (i, j)).comp measurable_subtype_coe

end OMA.Aux_mo_429674

open OMA.S_mo_429674 OMA.Aux_mo_429674

theorem OMA.solution : type_of% @OMA.S_mo_429674.main := by
  classical
  intro d₁ d₂ μ hprob hinv
  let ι := Index d₁ d₂
  let t : Unitary ι → S ι := fun U => act U (base (0, 0))
  have ht : Measurable t := orbit_measurable _
  have hlam : μ.map t = sphereProbability ι := orbit_law μ (0, 0)
  constructor
  · have heq : firstColumn d₁ d₂ = (fun x : S ι => reshape x.val) ∘ t :=
      funext (firstColumn_eq d₁ d₂)
    rw [heq, ← Measure.map_map (reshape_measurable d₁ d₂) ht, hlam]
  · intro a b
    have hf : Measurable (fun x : S ι => monomial a b x.val) :=
      (monomial_measurable a b).comp measurable_subtype_coe
    simp_rw [firstColumn_eq]
    change (∫ U, monomial a b (t U).val ∂μ) = _
    rw [← integral_map ht.aemeasurable hf.aestronglyMeasurable, hlam]
    by_cases h : a = b
    · subst b
      rw [if_pos rfl]
      simpa only [ι, Index, Fintype.card_prod, Fintype.card_fin] using sphere_monomial_balanced a
    · rw [if_neg h]
      exact sphere_monomial_zero a b h
