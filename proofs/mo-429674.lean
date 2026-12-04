import OMAStatements.S_mo_429674

open Matrix MeasureTheory Set Metric Function
open scoped ENNReal Pointwise InnerProductSpace

namespace OMA.S_mo_429674
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
private abbrev CoordSpace (ι : Type) := EuclideanSpace ℂ ι
private abbrev UnitSphere (ι : Type) [Fintype ι] := sphere (0 : CoordSpace ι) 1

private def liftUnitary (U : Unitary ι) : (CoordSpace ι) ≃ₗ[ℂ] (CoordSpace ι) :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => ℂ)).toLinearEquiv.trans
    (Matrix.UnitaryGroup.toLinearEquiv U)).trans (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : ι => ℂ)).symm.toLinearEquiv

private theorem liftUnitary_apply (U : Unitary ι) (x : (CoordSpace ι)) :
    liftUnitary U x = WithLp.toLp 2 (U.1 *ᵥ x.ofLp) := rfl

private def unitaryIsometry (U : Unitary ι) : (CoordSpace ι) ≃ₗᵢ[ℂ] (CoordSpace ι) :=
  (liftUnitary U).isometryOfInner fun x y => by
    simp only [liftUnitary_apply, EuclideanSpace.inner_eq_star_dotProduct]
    rw [dotProduct_comm, ← star_star x.ofLp, ← vecMul_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
      ← star_eq_conjTranspose, U.2.1, one_mulVec, dotProduct_comm, star_star]

private theorem unitaryIsometry_apply (U : Unitary ι) (x : (CoordSpace ι)) :
    unitaryIsometry U x = WithLp.toLp 2 (U.1 *ᵥ x.ofLp) := rfl

private def sphereAction (U : Unitary ι) (x : (UnitSphere ι)) : (UnitSphere ι) :=
  ⟨unitaryIsometry U x.1, by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using x.2⟩

private theorem sphereAction_mul (U V : Unitary ι) (x : (UnitSphere ι)) :
    sphereAction (U * V) x = sphereAction U (sphereAction V x) := by
  apply Subtype.ext
  simp only [sphereAction, unitaryIsometry_apply,
    Matrix.UnitaryGroup.mul_val, mulVec_mulVec]

private theorem continuous_sphereAction :
    Continuous (fun p : Unitary ι × (UnitSphere ι) => sphereAction p.1 p.2) := by
  apply Continuous.subtype_mk
  simp only [unitaryIsometry_apply]
  apply (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp
  apply continuous_pi
  intro i
  change Continuous (fun p : Unitary ι × (UnitSphere ι) =>
    ∑ j, p.1.1 i j * p.2.1 j)
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_subtype_val.comp continuous_fst :
      Continuous (fun p : Unitary ι × (UnitSphere ι) => (p.1.1 : Matrix ι ι ℂ))).matrix_elem i j).mul
        ((PiLp.continuous_apply 2 (fun _ : ι => ℂ) j).comp (continuous_subtype_val.comp continuous_snd))

private def basisPoint (k : ι) : (UnitSphere ι) :=
  ⟨EuclideanSpace.single k 1, by simp [EuclideanSpace.single]⟩

private theorem sphereAction_basisPoint (U : Unitary ι) (k i : ι) :
    (sphereAction U (basisPoint k)).1 i = U i k := by
  simp [sphereAction, basisPoint, unitaryIsometry_apply, EuclideanSpace.single,
    Matrix.col_apply]

private theorem sphereAction_transitive (k : ι) (x : (UnitSphere ι)) :
    ∃ U : Unitary ι, sphereAction U (basisPoint k) = x := by
  have h : Orthonormal ℂ (({k} : Set ι).domRestrict (fun _ : ι => x.1)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.2.trans j.2.symm)
    subst j
    simp [Set.domRestrict, inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp x.2]
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (CoordSpace ι) = Fintype.card ι)
  let e := EuclideanSpace.basisFun ι ℂ
  let U : Unitary ι := ⟨e.toBasis.toMatrix b, e.toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U, Subtype.ext ?_⟩
  ext i
  change (sphereAction U (basisPoint k)).1 i = x.1 i
  rw [sphereAction_basisPoint]
  change e.toBasis.toMatrix b i k = x.1 i
  rw [Module.Basis.toMatrix_apply, e.coe_toBasis_repr_apply, hb k (by simp)]
  rfl

omit [DecidableEq ι] in
private theorem coordinateVolume_haar : (coordinateVolume ι).IsAddHaarMeasure :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).symm.isAddHaarMeasure_map _


private theorem continuous_unitary_mul :
    Continuous (fun p : Unitary ι × Unitary ι => p.1 * p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

local instance : ContinuousMul (Unitary ι) := ⟨continuous_unitary_mul⟩

local instance : BorelSpace (Unitary ι) where
  measurable_eq := by
    change MeasurableSpace.comap (fun U : Unitary ι => (U.1 : ι → ι → ℂ)) _ = _
    rw [BorelSpace.measurable_eq (α := ι → ι → ℂ)]
    exact (borel_comap (f := fun U : Unitary ι => (U.1 : ι → ι → ℂ))).symm

local instance : (coordinateVolume ι).IsAddHaarMeasure := coordinateVolume_haar

omit [DecidableEq ι] in
private theorem coordinateVolume_isometry (e : (CoordSpace ι) ≃ₗᵢ[ℝ] (CoordSpace ι)) :
    MeasurePreserving e (coordinateVolume ι) (coordinateVolume ι) := by
  let ν := coordinateVolume ι
  let K : TopologicalSpace.PositiveCompacts (CoordSpace ι) :=
    ⟨⟨closedBall 0 1, isCompact_closedBall _ _⟩, by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0, mem_ball_self one_pos⟩⟩
  have hm : Measurable e := e.continuous.measurable
  have : (ν.map e).IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map ν
  refine ⟨hm, ?_⟩
  have hK : (ν.map e) K = ν K := by
    change (ν.map e) (closedBall 0 1) = ν (closedBall 0 1)
    rw [Measure.map_apply hm isClosed_closedBall.measurableSet]
    congr 1
    ext x
    simp
  calc
    ν.map e = (ν.map e) K • Measure.addHaarMeasure K := Measure.addHaarMeasure_unique _ K
    _ = ν := hK ▸ (Measure.addHaarMeasure_unique ν K).symm

private theorem sphereAction_preserving (U : Unitary ι) :
    MeasurePreserving (sphereAction U) (sphereProbability ι) (sphereProbability ι) := by
  let e : (CoordSpace ι) ≃ₗᵢ[ℝ] (CoordSpace ι) :=
    ⟨(unitaryIsometry U).toLinearEquiv.restrictScalars ℝ, (unitaryIsometry U).norm_map⟩
  let ν := coordinateVolume ι
  have hm : Measurable (sphereAction U) :=
    (continuous_sphereAction.comp (continuous_const.prodMk continuous_id)).measurable
  have he : ∀ x : (UnitSphere ι), e x.1 = (sphereAction U x).1 := fun _ => rfl
  have hsurj : Surjective (sphereAction U) := by
    intro y
    let x : (UnitSphere ι) := ⟨e.symm y.1, by simpa only [mem_sphere_zero_iff_norm, e.symm.norm_map]
      using y.2⟩
    exact ⟨x, Subtype.ext (e.apply_symm_apply y.1)⟩
  have hmσ : ν.toSphere.map (sphereAction U) = ν.toSphere := by
    ext s hs
    rw [Measure.map_apply hm hs, ν.toSphere_apply' (hm hs), ν.toSphere_apply' hs]
    congr 1
    let t := Ioo (0 : ℝ) 1 • ((Subtype.val : (UnitSphere ι) → (CoordSpace ι)) '' (sphereAction U ⁻¹' s))
    have himage : e '' t = Ioo (0 : ℝ) 1 • ((Subtype.val : (UnitSphere ι) → (CoordSpace ι)) '' s) := by
      change e '' (Set.image2 (· • ·) (Ioo (0 : ℝ) 1)
        (Subtype.val '' (sphereAction U ⁻¹' s))) = _
      rw [Set.image_image2_distrib_right (fun r x => e.map_smul r x), image_image]
      change (Ioo (0 : ℝ) 1) • ((e ∘ (Subtype.val : (UnitSphere ι) → (CoordSpace ι))) '' _) = _
      have hcomp : (e : (CoordSpace ι) → (CoordSpace ι)) ∘ (Subtype.val : (UnitSphere ι) → (CoordSpace ι)) = Subtype.val ∘ sphereAction U :=
        funext he
      rw [hcomp]
      congr 1
      calc
        (Subtype.val ∘ sphereAction U) '' (sphereAction U ⁻¹' s) =
            Subtype.val '' (sphereAction U '' (sphereAction U ⁻¹' s)) := by
          simp only [image_image, Function.comp_def]
        _ = Subtype.val '' s := by rw [image_preimage_eq s hsurj]
    rw [← himage]
    calc
      ν t = (ν.map e) (e '' t) := by
        have hemb : MeasurableEmbedding (e : (CoordSpace ι) → (CoordSpace ι)) := e.toHomeomorph.measurableEmbedding
        rw [hemb.map_apply, Set.preimage_image_eq _ e.injective]
      _ = _ := by rw [(coordinateVolume_isometry e).map_eq]
  refine ⟨hm, ?_⟩
  unfold sphereProbability
  rw [Measure.map_smul, hmσ]

omit [DecidableEq ι] in
private theorem sphereProbability_probability [Nonempty ι] :
    IsProbabilityMeasure (sphereProbability ι) := by
  constructor
  let ν := coordinateVolume ι
  have hzero : ν.toSphere univ ≠ 0 := by
    intro hz
    exact ν.toSphere_ne_zero (Measure.measure_univ_eq_zero.mp hz)
  have htop := measure_ne_top ν.toSphere (univ : Set (UnitSphere ι))
  exact ENNReal.inv_mul_cancel hzero htop

private theorem sphereColumnLaw (k : ι) (μ : Measure (Unitary ι))
    [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] :
    μ.map (fun U => sphereAction U (basisPoint k)) = sphereProbability ι := by
  have : Nonempty ι := ⟨k⟩
  let P := sphereProbability ι
  have : IsProbabilityMeasure P := sphereProbability_probability
  have hmeas (x : (UnitSphere ι)) : Measurable (fun U : Unitary ι => sphereAction U x) :=
    (continuous_sphereAction.comp (continuous_id.prodMk continuous_const)).measurable
  ext s hs
  let f : (UnitSphere ι) → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have horbit (x : (UnitSphere ι)) :
      (∫⁻ U, f (sphereAction U x) ∂μ) = μ ((fun U => sphereAction U (basisPoint k)) ⁻¹' s) := by
    obtain ⟨V, rfl⟩ := sphereAction_transitive k x
    simp_rw [← sphereAction_mul]
    calc
      _ = ∫⁻ U, f (sphereAction U (basisPoint k)) ∂μ :=
        (measurePreserving_mul_right μ V).lintegral_comp (hf.comp (hmeas _))
      _ = _ := by
        rw [← lintegral_indicator_one (μ := μ) (hmeas (basisPoint k) hs)]
        apply lintegral_congr
        intro U
        exact (indicator_comp_right (fun V : Unitary ι => sphereAction V (basisPoint k))
          (s := s) (g := fun _ => (1 : ℝ≥0∞)) (x := U)).symm
  have hside (U : Unitary ι) : (∫⁻ x, f (sphereAction U x) ∂P) = P s := by
    rw [(sphereAction_preserving U).lintegral_comp hf, lintegral_indicator_one hs]
  rw [Measure.map_apply (hmeas _) hs]
  calc
    _ = ∫⁻ x, ∫⁻ U, f (sphereAction U x) ∂μ ∂P := by simp_rw [horbit]; simp
    _ = ∫⁻ U, ∫⁻ x, f (sphereAction U x) ∂P ∂μ := by
      apply lintegral_lintegral_swap
      exact (hf.comp (continuous_sphereAction.comp continuous_swap).measurable).aemeasurable
    _ = _ := by simp_rw [hside]; simp [P]


private def gaussianFactor (a b : ℕ) (z : ℂ) : ℂ :=
  z ^ a * star z ^ b * (Real.exp (-‖z‖ ^ 2) : ℂ)

private theorem gaussianFactor_integral (a b : ℕ) :
    (∫ z : ℂ, gaussianFactor a b z) =
      if a = b then (Real.pi : ℂ) * (a.factorial : ℂ) else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    have h (z : ℂ) :
        gaussianFactor a a z = ((‖z‖ ^ (2 * a) * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
      rw [gaussianFactor, ← mul_pow, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
        ← Complex.ofReal_pow, ← pow_mul, Complex.ofReal_mul]
    simp_rw [h, integral_complex_ofReal]
    have hg := Complex.integral_rpow_mul_exp_neg_rpow (p := 2)
      (q := ↑(2 * a : ℕ)) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * a)])
    rw [show ((↑(2 * a : ℕ) : ℝ) + 2) / 2 = (a : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial] at hg
    rw [show 2 * Real.pi / 2 = Real.pi by ring] at hg
    simp only [Real.rpow_natCast] at hg
    exact_mod_cast hg
  · rw [if_neg hab]
    let N := a + b + 1
    let z₀ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / N)
    have hroot : IsPrimitiveRoot z₀ N := Complex.isPrimitiveRoot_exp N (by dsimp [N]; omega)
    have hn : ‖z₀‖ = 1 := by
      have hz : 2 * (Real.pi : ℂ) * Complex.I / N =
          (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      change ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I / N)‖ = 1
      rw [hz, Complex.norm_exp_ofReal_mul_I]
    have hunit : z₀ * star z₀ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hn]
      norm_num
    have hphase : z₀ ^ a * star z₀ ^ b ≠ 1 := by
      intro h
      apply hab
      apply hroot.pow_inj (show a < N by dsimp [N]; omega) (show b < N by dsimp [N]; omega)
      calc
        z₀ ^ a = z₀ ^ a * (z₀ * star z₀) ^ b := by rw [hunit, one_pow, mul_one]
        _ = (z₀ ^ a * star z₀ ^ b) * z₀ ^ b := by rw [mul_pow]; ring
        _ = z₀ ^ b := by rw [h, one_mul]
    let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
      ⟨(Units.mk0 z₀ (by intro h; simp [h] at hn)).mulLeftLinearEquiv ℝ ℂ,
        fun z => by change ‖z₀ * z‖ = ‖z‖; simp [hn]⟩
    have hchange : (∫ z, gaussianFactor a b (e z)) = ∫ z, gaussianFactor a b z :=
      e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding _
    have he (z : ℂ) : gaussianFactor a b (e z) =
        (z₀ ^ a * star z₀ ^ b) * gaussianFactor a b z := by
      have ha : e z = z₀ * z := rfl
      simp only [gaussianFactor, ha, norm_mul, hn, one_mul, mul_pow, star_mul]
      ring
    simp_rw [he, integral_const_mul] at hchange
    exact (mul_eq_zero.mp (show (z₀ ^ a * star z₀ ^ b - 1) *
      (∫ z : ℂ, gaussianFactor a b z) = 0 by rw [sub_mul, one_mul, hchange, sub_self])).resolve_left
        (sub_ne_zero.mpr hphase)

private def monomial (a b : ι → ℕ) (x : (CoordSpace ι)) : ℂ :=
  ∏ i, x i ^ a i * star (x i) ^ b i

private def degree (a b : ι → ℕ) : ℕ :=
  ∑ i, (a i + b i)

omit [DecidableEq ι] in
private theorem monomial_smul (a b : ι → ℕ) (r : ℝ) (x : (CoordSpace ι)) :
    monomial a b (r • x) = monomial a b x * (r : ℂ) ^ degree a b := by
  rw [monomial, monomial, degree, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change ((r : ℂ) * x i) ^ a i * star ((r : ℂ) * x i) ^ b i = _
  simp only [mul_pow, star_mul, Complex.star_def, Complex.conj_ofReal, pow_add]
  ring

private def gaussianIntegral (a b : ι → ℕ) : ℂ :=
  ∫ x : (CoordSpace ι), monomial a b x * (Real.exp (-‖x‖ ^ 2) : ℂ) ∂coordinateVolume ι

omit [DecidableEq ι] in
private theorem gaussianIntegral_product (a b : ι → ℕ) :
    gaussianIntegral a b =
      ∏ i, if a i = b i then (Real.pi : ℂ) * ((a i).factorial : ℂ) else 0 := by
  unfold gaussianIntegral coordinateVolume
  rw [integral_map_equiv]
  calc
    _ = ∫ x : ι → ℂ, ∏ i, gaussianFactor (a i) (b i) (x i) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [EuclideanSpace.norm_sq_eq]
      change (∏ i, x i ^ a i * star (x i) ^ b i) *
        (Real.exp (-∑ i, ‖x i‖ ^ 2) : ℂ) = _
      rw [← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      rfl
    _ = _ := by
      rw [integral_fintype_prod_volume_eq_prod (fun i => gaussianFactor (a i) (b i))]
      simp_rw [gaussianFactor_integral]

private def radialWeight (d k : ℕ) : ℝ :=
  Real.Gamma (((k : ℝ) + d) / 2) / 2

private theorem radialIntegral (d k : ℕ) (hd : 0 < d) :
    (∫ r : Ioi (0 : ℝ), (((r.1 ^ k * Real.exp (-r.1 ^ 2) : ℝ)) : ℂ)
      ∂Measure.volumeIoiPow (d - 1)) = (radialWeight d k : ℂ) := by
  rw [integral_complex_ofReal]
  congr 1
  unfold Measure.volumeIoiPow radialWeight
  rw [show (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (d - 1))) =
      (fun r : Ioi (0 : ℝ) => (Real.toNNReal (r.1 ^ (d - 1)) : ℝ≥0∞)) by rfl,
    integral_withDensity_eq_integral_smul
      (measurable_subtype_coe.pow_const (d - 1)).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi
      (fun x : ℝ => Real.toNNReal (x ^ (d - 1)) • (x ^ k * Real.exp (-x ^ 2)))]
  calc
    _ = ∫ r in Ioi (0 : ℝ), r ^ (k + (d - 1)) * Real.exp (-r ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _), smul_eq_mul, pow_add]
      ring
    _ = _ := by
      have hi := integral_rpow_mul_exp_neg_rpow (p := 2) (q := ↑(k + (d - 1) : ℕ))
        (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
      have hnat : k + (d - 1) + 1 = k + d := by omega
      have hreal : (↑(k + (d - 1) : ℕ) : ℝ) + 1 = (k : ℝ) + d := by exact_mod_cast hnat
      simp only [Real.rpow_natCast, hreal] at hi
      simpa [div_eq_mul_inv, mul_comm] using hi

omit [DecidableEq ι] in
private theorem gaussianIntegral_polar [Nonempty ι] (a b : ι → ℕ) :
    gaussianIntegral a b =
      (∫ x : (UnitSphere ι), monomial a b x.1 ∂(coordinateVolume ι).toSphere) *
      (radialWeight (Module.finrank ℝ (CoordSpace ι)) (degree a b) : ℂ) := by
  let ν := coordinateVolume ι
  let F : (CoordSpace ι) → ℂ := fun x => monomial a b x * (Real.exp (-‖x‖ ^ 2) : ℂ)
  let h := homeomorphUnitSphereProd (CoordSpace ι)
  have hd : 0 < Module.finrank ℝ (CoordSpace ι) := Module.finrank_pos
  calc
    gaussianIntegral a b = ∫ x : ({0}ᶜ : Set (CoordSpace ι)), F x.1 ∂(ν.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
      rfl
    _ = ∫ z : (UnitSphere ι) × Ioi (0 : ℝ), F (h.symm z).1
        ∂ν.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (CoordSpace ι) - 1)) := by
      symm
      rw [← ν.measurePreserving_homeomorphUnitSphereProd.integral_comp h.measurableEmbedding]
      simp [h]
    _ = _ := by
      rw [← radialIntegral _ _ hd, ← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards with z
      have hr := z.2.2
      have hnorm : ‖(z.2.1 : ℝ) • z.1.1‖ = z.2.1 := by
        rw [norm_smul, mem_sphere_zero_iff_norm.mp z.1.2, mul_one, Real.norm_of_nonneg hr.le]
      simp only [F, h, homeomorphUnitSphereProd_symm_apply_coe, monomial_smul, hnorm,
        Complex.ofReal_mul, Complex.ofReal_pow]
      ring

omit [DecidableEq ι] in
private theorem real_finrank : Module.finrank ℝ (CoordSpace ι) = 2 * Fintype.card ι := by
  rw [(PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

omit [DecidableEq ι] in
private theorem radialWeight_even [Nonempty ι] (k : ℕ) :
    radialWeight (Module.finrank ℝ (CoordSpace ι)) (2 * k) =
      (((Fintype.card ι - 1 + k).factorial : ℕ) : ℝ) / 2 := by
  rw [radialWeight, real_finrank]
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  rw [show (((↑(2 * k : ℕ) : ℝ) + ↑(2 * Fintype.card ι : ℕ)) / 2) =
    ((Fintype.card ι - 1 + k : ℕ) : ℝ) + 1 by
      push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι)]
      ring, Real.Gamma_nat_eq_factorial]

omit [DecidableEq ι] in
private theorem sphereMoments [Nonempty ι] (a b : ι → ℕ) :
    (∫ x : (UnitSphere ι), monomial a b x.1 ∂sphereProbability ι) =
      if a = b then
        (∏ i, (a i).factorial : ℕ) * ((Fintype.card ι - 1).factorial : ℂ) /
          ((Fintype.card ι - 1 + ∑ i, a i).factorial : ℂ)
      else 0 := by
  classical
  let ν := coordinateVolume ι
  have hzero : ν.toSphere univ ≠ 0 := by
    intro hz
    exact ν.toSphere_ne_zero (Measure.measure_univ_eq_zero.mp hz)
  have htop := measure_ne_top ν.toSphere (univ : Set (UnitSphere ι))
  have hs : (ν.toSphere univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos hzero htop).ne'
  have hr (k : ℕ) : radialWeight (Module.finrank ℝ (CoordSpace ι)) k ≠ 0 := by
    unfold radialWeight
    have hd : 0 < Module.finrank ℝ (CoordSpace ι) := Module.finrank_pos
    exact (div_pos (Real.Gamma_pos_of_pos (by positivity)) (by norm_num)).ne'
  have hbase := gaussianIntegral_polar (ι := ι) (fun _ => 0) (fun _ => 0)
  rw [gaussianIntegral_product] at hbase
  simp only [if_true, Nat.factorial_zero, Nat.cast_one, mul_one, Finset.prod_const,
    Finset.card_univ, monomial, pow_zero, one_pow, integral_const,
    Measure.real, Complex.real_smul, mul_one, degree, add_zero, Finset.sum_const_zero] at hbase
  rw [show (0 : ℕ) = 2 * 0 by rfl, radialWeight_even] at hbase
  simp only [add_zero, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat] at hbase
  unfold sphereProbability
  rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv]
  have hmain := gaussianIntegral_polar a b
  rw [gaussianIntegral_product] at hmain
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    have hd : degree a a = 2 * (∑ i, a i) := by simp [degree, two_mul, Finset.sum_add_distrib]
    rw [hd, radialWeight_even] at hmain
    simp only [if_true, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat] at hmain
    rw [hbase] at hmain
    push_cast
    have h₁ : ((ν.toSphere univ).toReal : ℂ) ≠ 0 := by exact_mod_cast hs
    have h₂ : (((Fintype.card ι - 1 + ∑ i, a i).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    change ((ν.toSphere univ).toReal : ℂ)⁻¹ * _ = _
    field_simp [h₁, h₂]
    linear_combination -2 * hmain
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    have hz : (∏ j, if a j = b j then (Real.pi : ℂ) * ((a j).factorial : ℂ) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    rw [hz] at hmain
    rw [(mul_eq_zero.mp hmain.symm).resolve_right (by exact_mod_cast hr _), mul_zero]

local instance : IsTopologicalGroup (Unitary ι) where
  continuous_mul := continuous_unitary_mul
  continuous_inv := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val :
      Continuous (fun U : Unitary ι => (U.1 : Matrix ι ι ℂ))).matrix_conjTranspose

local instance : CompactSpace (Unitary ι) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {A : ι → ι → ℂ | (A : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ}
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · let asMatrix : (ι → ι → ℂ) → Matrix ι ι ℂ := fun A => A
    have hc : Continuous asMatrix := continuous_id
    have heq : {A : ι → ι → ℂ | A ∈ Matrix.unitaryGroup ι ℂ} =
        {A : ι → ι → ℂ | asMatrix A * (asMatrix A)ᴴ = (1 : Matrix ι ι ℂ)} :=
      Set.ext fun A => Matrix.mem_unitaryGroup_iff
    rw [heq]
    exact isClosed_eq (hc.matrix_mul hc.matrix_conjTranspose) continuous_const
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, fun A hA => ?_⟩
    let U : Unitary ι := ⟨A, hA⟩
    simp only [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i j
    let v := sphereAction U (basisPoint j)
    have hv : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    rw [show A i j = v.1 i from (sphereAction_basisPoint U j i).symm]
    exact (PiLp.norm_apply_le v.1 i).trans_eq hv

local instance : SecondCountableTopology (Unitary ι) :=
  (show Topology.IsInducing (fun U : Unitary ι => fun i j => U i j) from ⟨rfl⟩).secondCountableTopology

private theorem rightInvariant_of_probability (μ : Measure (Unitary ι))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ.IsMulRightInvariant := by
  constructor
  intro V
  let K : TopologicalSpace.PositiveCompacts (Unitary ι) :=
    ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let ν := μ.map (· * V)
  have hν : ν univ = 1 := by
    rw [Measure.map_apply (measurable_mul_const V) MeasurableSet.univ, preimage_univ,
      measure_univ]
  have : IsProbabilityMeasure ν := ⟨hν⟩
  calc
    ν = ν K • Measure.haarMeasure K := Measure.haarMeasure_unique ν K
    _ = μ K • Measure.haarMeasure K := by
      change ν univ • _ = μ univ • _
      rw [hν, measure_univ]
    _ = μ := (Measure.haarMeasure_unique μ K).symm

private theorem measurable_sphereColumn (k : ι) :
    Measurable (fun U : Unitary ι => sphereAction U (basisPoint k)) :=
  (continuous_sphereAction.comp (continuous_id.prodMk continuous_const)).measurable

private theorem measurable_reshape {m n : Type} [Fintype (m × n)] :
    Measurable (fun x : sphere (0 : EuclideanSpace ℂ (m × n)) 1 => reshape x.1) := by
  change Measurable (fun (x : sphere (0 : EuclideanSpace ℂ (m × n)) 1) (i : m) (j : n) =>
    x.1 (i, j))
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    ((PiLp.continuous_apply 2 (fun _ : m × n => ℂ) (i, j)).comp
      continuous_subtype_val).measurable

private theorem measurable_mixedMonomial {m n : Type} [Fintype m] [Fintype n]
    (a b : m × n → ℕ) : Measurable (mixedMonomial a b) := by
  change Measurable (fun V : m → n → ℂ => ∏ i, V i.1 i.2 ^ a i * star (V i.1 i.2) ^ b i)
  apply Continuous.measurable
  refine continuous_finsetProd _ fun i _ => ?_
  have h : Continuous (fun V : m → n → ℂ => V i.1 i.2) :=
    (continuous_apply i.2).comp
      (continuous_apply i.1 : Continuous (fun V : m → n → ℂ => V i.1))
  exact (h.pow (a i)).mul (h.star.pow (b i))

end
end OMA.S_mo_429674

open OMA.S_mo_429674 in
theorem OMA.solution : type_of% @OMA.S_mo_429674.main := by
  classical
  intro d₁ d₂ μ hprob hleft
  have : μ.IsMulRightInvariant := rightInvariant_of_probability μ
  let k : Index d₁ d₂ := (0, 0)
  let col := fun U : Unitary (Index d₁ d₂) => sphereAction U (basisPoint k)
  let shape := fun x : sphere (0 : EuclideanSpace ℂ (Index d₁ d₂)) 1 => reshape x.1
  have hcol : Measurable col := measurable_sphereColumn k
  have hshape : Measurable shape := measurable_reshape
  have hcomp : firstColumn d₁ d₂ = shape ∘ col := by
    funext U i j
    exact (sphereAction_basisPoint U k (i, j)).symm
  have hlaw : μ.map (firstColumn d₁ d₂) = (sphereProbability (Index d₁ d₂)).map shape := by
    rw [hcomp, ← Measure.map_map hshape hcol, sphereColumnLaw k μ]
  refine ⟨hlaw, fun a b => ?_⟩
  have hm := measurable_mixedMonomial a b
  have hfirst : Measurable (firstColumn d₁ d₂) := hcomp.symm ▸ hshape.comp hcol
  rw [← integral_map hfirst.aemeasurable hm.aestronglyMeasurable, hlaw,
    integral_map hshape.aemeasurable hm.aestronglyMeasurable]
  simpa only [shape, mixedMonomial, reshape, monomial, Prod.eta, Fintype.card_prod, Fintype.card_fin] using (sphereMoments a b)
