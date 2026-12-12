import OMAStatements.S_mo_429674
import Mathlib.MeasureTheory.Group.Prod

open MeasureTheory Set Metric
open scoped ENNReal Pointwise
namespace OMA.S_mo_429674
variable {ι : Type} [Fintype ι]
abbrev E (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι
abbrev S (ι : Type) [Fintype ι] := sphere (0 : E ι) 1

noncomputable instance coordHaar : (coordinateVolume ι).IsAddHaarMeasure := by
  change (Measure.map (⇑(PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => ℂ)).symm) volume).IsAddHaarMeasure
  infer_instance

noncomputable instance sphereProb [Nonempty ι] : IsProbabilityMeasure (sphereProbability ι) := by
  constructor
  let σ := (coordinateVolume ι).toSphere
  change (σ univ)⁻¹ * σ univ = 1
  exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) (measure_ne_top σ _)

lemma iso_coord (T : E ι ≃ₗᵢ[ℝ] E ι) : MeasurePreserving T (coordinateVolume ι) (coordinateVolume ι) := by
  let m := coordinateVolume ι
  refine ⟨T.continuous.measurable, ?_⟩
  let L : E ι →ₗ[ℝ] E ι := T.toLinearEquiv
  have he := Measure.map_linearMap_addHaar_eq_smul_addHaar m (f := L) (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  change m.map T = _ at he
  have hb : T ⁻¹' ball 0 1 = ball 0 1 := by ext x; simp [dist_eq_norm]
  have h := congrArg (fun ν : Measure (E ι) => ν (ball 0 1)) he
  simp only [Measure.map_apply T.continuous.measurable measurableSet_ball, hb, Measure.smul_apply, smul_eq_mul] at h
  have h0 : m (ball 0 1) ≠ 0 := (measure_ball_pos m _ zero_lt_one).ne'
  have ht : m (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hc : ENNReal.ofReal |(LinearMap.det L)⁻¹| = 1 := (ENNReal.mul_eq_right h0 ht).mp h.symm
  rw [he, hc, one_smul]

noncomputable def onSphere (T : E ι ≃ₗᵢ[ℝ] E ι) (x : S ι) : S ι :=
  ⟨T x.val, by rw [mem_sphere_zero_iff_norm, T.norm_map]; exact mem_sphere_zero_iff_norm.mp x.property⟩

lemma onSphere_meas (T : E ι ≃ₗᵢ[ℝ] E ι) : Measurable (onSphere T) :=
  (T.continuous.measurable.comp measurable_subtype_coe).subtype_mk

lemma measurable_cone (s : Set (S ι)) (hs : MeasurableSet s) :
    MeasurableSet (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  let e := homeomorphUnitSphereProd (E ι)
  let t : Set (Ioi (0 : ℝ)) := Iio ⟨1, mem_Ioi.mpr zero_lt_one⟩
  have hme : MeasurableEmbedding ((Subtype.val : ({(0 : E ι)}ᶜ : Set (E ι)) → E ι) ∘ e.symm) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comp e.symm.measurableEmbedding
  have hset : (Subtype.val ∘ e.symm) '' (s ×ˢ t) = Ioo (0 : ℝ) 1 • (Subtype.val '' s) := by
    ext x
    constructor
    · rintro ⟨⟨y,r⟩, ⟨hy,hr⟩, rfl⟩
      exact ⟨r.val, ⟨r.property, hr⟩, y.val, ⟨y,hy,rfl⟩, rfl⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨(y, ⟨r,hr.1⟩), ⟨hy,hr.2⟩, rfl⟩
  rw [← hset]
  exact hme.measurableSet_image.mpr (hs.prod measurableSet_Iio)

lemma sphere_inv (T : E ι ≃ₗᵢ[ℝ] E ι) : MeasurePreserving (onSphere T) (sphereProbability ι) (sphereProbability ι) := by
  refine ⟨onSphere_meas T, ?_⟩
  unfold sphereProbability
  rw [Measure.map_smul]
  congr 1
  ext s hs
  rw [Measure.map_apply (onSphere_meas T) hs, Measure.toSphere_apply' _ (onSphere_meas T hs), Measure.toSphere_apply' _ hs]
  have hc : Ioo (0 : ℝ) 1 • (Subtype.val '' (onSphere T ⁻¹' s)) = T ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, v, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨r, hr, T y.val, ⟨onSphere T y, hy, rfl⟩, (T.map_smul r y.val).symm⟩
    · rintro ⟨r, hr, v, ⟨y, hy, rfl⟩, hv⟩
      let z := onSphere T.symm y
      have hz : onSphere T z = y := Subtype.ext (T.apply_symm_apply y.val)
      refine ⟨r, hr, z.val, ⟨z, show onSphere T z ∈ s from hz ▸ hy, rfl⟩, T.injective ?_⟩
      rw [T.map_smul, show T z.val = y.val from congrArg Subtype.val hz]
      exact hv
  rw [hc, (iso_coord T).measure_preimage (measurable_cone s hs).nullMeasurableSet]

lemma orbit_unique {G X : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] [MeasurableSpace X] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (ν : Measure X) [IsProbabilityMeasure ν]
    (f : G → X) (hf : Measurable f) (hsurj : Function.Surjective f)
    (A : G → X → X) (hA : Measurable (Function.uncurry A))
    (hAf : ∀ g h, A g (f h) = f (g * h))
    (hν : ∀ g, MeasurePreserving (A g) ν ν) : μ.map f = ν := by
  let ρ := μ.map f
  have hprob : IsProbabilityMeasure ρ := ⟨by rw [show ρ = μ.map f from rfl, Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hρ (g : G) : MeasurePreserving (A g) ρ ρ := by
    have hm := (hν g).measurable
    refine ⟨hm, ?_⟩
    have hc : A g ∘ f = f ∘ (fun h => g * h) := funext (hAf g)
    rw [show ρ = μ.map f from rfl, Measure.map_map hm hf, hc,
      ← Measure.map_map hf (measurePreserving_mul_left μ g).measurable,
      (measurePreserving_mul_left μ g).map_eq]
  ext s hs
  let w : X → ℝ≥0∞ := s.indicator 1
  have hw : Measurable w := measurable_const.indicator hs
  let F := fun (g : G) (x : X) => w (A g⁻¹ x)
  have hF : Measurable (Function.uncurry F) := hw.comp (hA.comp (measurable_fst.inv.prodMk measurable_snd))
  let C := ∫⁻ g, w (f g⁻¹) ∂μ
  have hC (x : X) : (∫⁻ g, F g x ∂μ) = C := by
    obtain ⟨v, rfl⟩ := hsurj x
    simpa only [F, C, hAf, Function.comp_apply, mul_inv_rev, inv_inv] using
      (measurePreserving_mul_left μ v⁻¹).lintegral_comp (hw.comp (hf.comp measurable_inv))
  have calcInt (η : Measure X) [IsProbabilityMeasure η]
      (hη : ∀ g, MeasurePreserving (A g) η η) : η s = C := by
    calc
      η s = ∫⁻ g, ∫⁻ x, F g x ∂η ∂μ := by
        simp_rw [F, fun g => (hη g⁻¹).lintegral_comp hw]
        simp [w, lintegral_indicator_one hs]
      _ = ∫⁻ x, ∫⁻ g, F g x ∂μ ∂η := lintegral_lintegral_swap hF.aemeasurable
      _ = C := by simp [hC]
  exact (calcInt ρ hρ).trans (calcInt ν hν).symm

lemma component_meas (i : ι) : Measurable (fun x : E ι => x i) :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.measurable

section
variable [DecidableEq ι]

def col (U : Unitary ι) (j : ι) : E ι := WithLp.toLp 2 (fun i => U i j)

lemma colsOn (U : Unitary ι) : Orthonormal ℂ (col U) := by
  rw [orthonormal_iff_ite]
  intro i j
  change inner ℂ (WithLp.toLp 2 (U.val.transpose i) : E ι) (WithLp.toLp 2 (U.val.transpose j)) = _
  rw [inner_matrix_col_col]
  have h := Matrix.UnitaryGroup.star_mul_self U
  change U.val.conjTranspose * U.val = 1 at h
  rw [h, Matrix.one_apply]

lemma col_surj (j : ι) (x : S ι) : ∃ U : Unitary ι, col U j = x.val := by
  have h : Orthonormal ℂ (({j} : Set ι).domRestrict (fun _ => x.val)) := by
    constructor
    · intro i
      exact mem_sphere_zero_iff_norm.mp x.property
    · intro i k hik
      exfalso
      exact hik (Subtype.ext ((Set.mem_singleton_iff.mp i.property).trans (Set.mem_singleton_iff.mp k.property).symm))
  obtain ⟨B,hB⟩ := h.exists_orthonormalBasis_extension_of_card_eq (finrank_euclideanSpace : Module.finrank ℂ (E ι) = Fintype.card ι)
  let A := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix B
  refine ⟨⟨A, (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary B⟩, ?_⟩
  ext i
  change A i j = _
  simp [A, Module.Basis.toMatrix_apply, hB j (mem_singleton j)]

noncomputable def unitIso (U : Unitary ι) : E ι ≃ₗᵢ[ℂ] E ι := by
  let A := Matrix.toEuclideanLin (𝕜 := ℂ) U.val
  let B := EuclideanSpace.basisFun ι ℂ
  have h : ∀ j, A (B.toBasis j) = col U j := by
    intro j
    ext i
    simp [A, B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, col]
  have ho : Orthonormal ℂ (A ∘ B.toBasis) := by
    simpa only [Function.comp_def, h] using colsOn U
  have hb : Orthonormal ℂ (⇑B.toBasis) := B.orthonormal
  exact (A.isometryOfOrthonormal hb ho).toLinearIsometryEquiv rfl

noncomputable def realIso (U : Unitary ι) : E ι ≃ₗᵢ[ℝ] E ι :=
  { (unitIso U).toLinearEquiv.restrictScalars ℝ with norm_map' := (unitIso U).norm_map }

lemma iso_apply (U : Unitary ι) (x : E ι) : realIso U x = WithLp.toLp 2 (U.val.mulVec x.ofLp) := rfl

lemma eval_meas (i j : ι) : Measurable (fun U : Unitary ι => U i j) := by
  let F := (fun U : Unitary ι => fun a b => U a b)
  have h : Measurable F := by
    intro s hs
    exact ⟨s, hs, rfl⟩
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h)

instance unitMeasMul : MeasurableMul₂ (Unitary ι) := by
  constructor
  apply measurable_comap_iff.mpr
  apply measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  change Measurable (fun p : Unitary ι × Unitary ι => ∑ k, p.1 i k * p.2 k j)
  exact Finset.measurable_sum _ fun k _ => ((eval_meas i k).comp measurable_fst).mul ((eval_meas k j).comp measurable_snd)

instance unitMeasInv : MeasurableInv (Unitary ι) := by
  constructor
  apply measurable_comap_iff.mpr
  apply measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  change Measurable (fun U : Unitary ι => star (U j i))
  exact Complex.continuous_conj.measurable.comp (eval_meas j i)

noncomputable def sphereCol (j : ι) (U : Unitary ι) : S ι :=
  ⟨col U j, mem_sphere_zero_iff_norm.mpr ((colsOn U).norm_eq_one j)⟩

lemma sphereCol_meas (j : ι) : Measurable (sphereCol j) := by
  apply Measurable.subtype_mk
  exact (MeasurableEquiv.toLp 2 (ι → ℂ)).measurable.comp (measurable_pi_lambda _ fun i => eval_meas i j)

lemma action_meas : Measurable (Function.uncurry (fun (g : Unitary ι) => onSphere (realIso g))) := by
  apply Measurable.subtype_mk
  change Measurable (fun p : Unitary ι × S ι => realIso p.1 p.2.val)
  simp_rw [iso_apply]
  apply (MeasurableEquiv.toLp 2 (ι → ℂ)).measurable.comp
  apply measurable_pi_lambda _ fun i => ?_
  change Measurable (fun p : Unitary ι × S ι => ∑ k, p.1 i k * p.2.val k)
  exact Finset.measurable_sum _ fun k _ => ((eval_meas i k).comp measurable_fst).mul ((component_meas k).comp (measurable_subtype_coe.comp measurable_snd))

lemma action_col (j : ι) (g h : Unitary ι) : onSphere (realIso g) (sphereCol j h) = sphereCol j (g * h) := by
  apply Subtype.ext
  rw [show (onSphere (realIso g) (sphereCol j h)).val = realIso g (col h j) from rfl, iso_apply]
  rfl

lemma sphereCol_law [Nonempty ι] (j : ι) (μ : Measure (Unitary ι)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ.map (sphereCol j) = sphereProbability ι :=
  orbit_unique μ _ _ (sphereCol_meas j)
    (fun x => let ⟨U, hU⟩ := col_surj j x; ⟨U, Subtype.ext hU⟩)
    (fun g => onSphere (realIso g)) action_meas (action_col j) (fun g => sphere_inv (realIso g))
end

noncomputable def cg (a b : ℕ) (z : ℂ) : ℂ := z ^ a * (star z) ^ b * (Real.exp (-‖z‖ ^ 2) : ℂ)
noncomputable def mon (a b : ι → ℕ) (x : E ι) : ℂ := ∏ i, x i ^ a i * (star (x i)) ^ b i
noncomputable def rad (d k : ℕ) : ℂ := ((Real.Gamma ((((d+k : ℕ) : ℝ)+1)/2) / 2 : ℝ) : ℂ)

lemma znorm (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by
  rw [pow_two, Complex.norm_mul_self_eq_normSq]
  exact Complex.mul_conj z

lemma cg_diag (k : ℕ) : (∫ z, cg k k z) = (Real.pi : ℂ) * (k.factorial : ℂ) := by
  have H := Complex.integral_rpow_mul_exp_neg_rpow (p := (2 : ℕ)) (q := ((2 * k : ℕ) : ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
  have h : (((2 * k : ℕ) : ℝ) + 2) / (2 : ℕ) = (k : ℝ) + 1 := by push_cast; ring
  rw [h, Real.Gamma_nat_eq_factorial] at H
  simp only [Real.rpow_natCast] at H
  have hg (z : ℂ) : cg k k z = ((‖z‖ ^ (2*k) * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [cg, ← mul_pow, znorm, Complex.ofReal_mul, Complex.ofReal_pow, ← pow_mul, Complex.ofReal_pow]
  simp_rw [hg, integral_complex_ofReal]
  rw [H]
  push_cast
  ring

lemma cg_off (a b : ℕ) (hab : a ≠ b) : (∫ z, cg a b z) = 0 := by
  let n := a + b + 1
  have hn : n ≠ 0 := by dsimp [n]; omega
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / (n : ℂ))
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  have hz := hζ.ne_zero hn
  have hnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hn
  have hstar : ζ * star ζ = 1 := by rw [znorm, hnorm]; norm_num
  have hne : ζ ^ a * (star ζ) ^ b ≠ 1 := by
    intro h
    have hh := congrArg (fun z : ℂ => z * ζ ^ b) h
    simp only [one_mul, mul_assoc] at hh
    rw [mul_comm ((star ζ) ^ b), ← mul_pow, hstar, one_pow, mul_one] at hh
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have he : ζ ^ a * ζ ^ (b - a) = ζ ^ a * 1 := by rw [← pow_add, Nat.add_sub_of_le hlt.le, hh, mul_one]
      have hd := hζ.dvd_of_pow_eq_one _ (mul_left_cancel₀ (pow_ne_zero _ hz) he)
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
      dsimp [n] at this
      omega
    · have he : ζ ^ b * ζ ^ (a - b) = ζ ^ b * 1 := by rw [← pow_add, Nat.add_sub_of_le hlt.le, ← hh, mul_one]
      have hd := hζ.dvd_of_pow_eq_one _ (mul_left_cancel₀ (pow_ne_zero _ hz) he)
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
      dsimp [n] at this
      omega
  let T : ℂ ≃ₗᵢ[ℝ] ℂ := {
    toFun := fun z => ζ * z
    invFun := fun z => ζ⁻¹ * z
    left_inv := fun z => by simp [hz]
    right_inv := fun z => by simp [hz]
    map_add' := fun x y => mul_add _ _ _
    map_smul' := fun r z => by simp [Complex.real_smul]; ring
    norm_map' := fun x => by change ‖ζ * x‖ = ‖x‖; rw [norm_mul, hnorm, one_mul] }
  have hchange := T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding (cg a b)
  have hp (z : ℂ) : cg a b (T z) = (ζ ^ a * (star ζ) ^ b) * cg a b z := by
    have he : T z = ζ * z := rfl
    conv_lhs => unfold cg; rw [T.norm_map, he, mul_pow, star_mul, mul_pow]
    unfold cg
    ring
  simp_rw [hp, integral_const_mul] at hchange
  exact (mul_eq_zero.mp (show (ζ ^ a * (star ζ) ^ b - 1) * (∫ z, cg a b z) = 0 by rw [sub_mul, one_mul, hchange, sub_self])).resolve_left (sub_ne_zero.mpr hne)

lemma radGamma (k : ℕ) : (∫ r : ℝ in Ioi 0, r ^ k * Real.exp (-r ^ 2)) = Real.Gamma (((k : ℝ) + 1) / 2) / 2 := by
  have H := integral_rpow_mul_exp_neg_rpow (p := (2 : ℕ)) (q := (k : ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  simp only [Real.rpow_natCast] at H
  convert H using 1 <;> ring

lemma rad_int (d k : ℕ) :
    (∫ r : Ioi (0 : ℝ), (((r.val ^ k * Real.exp (-r.val ^ 2)) : ℝ) : ℂ) ∂Measure.volumeIoiPow d) = rad d k := by
  simp only [rad, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ => (r ^ d).toNNReal • ((r ^ k * Real.exp (-r ^ 2) : ℝ) : ℂ))]
    have H := congrArg (fun t : ℝ => (t : ℂ)) (radGamma (d+k))
    rw [← integral_complex_ofReal] at H
    rw [← H]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← mul_assoc, ← pow_add]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

lemma finrank_real : Module.finrank ℝ (E ι) = 2 * Fintype.card ι := by
  rw [← Complex.finrank_real_complex, ← finrank_euclideanSpace (𝕜 := ℂ) (ι := ι), Module.finrank_mul_finrank ℝ ℂ]

lemma polar_aux [Nonempty ι] (m : Measure (E ι)) [m.IsAddHaarMeasure]
    (f : E ι → ℂ) (k : ℕ) (hf : ∀ (r : ℝ) (x : E ι), f (r • x) = (r : ℂ) ^ k * f x) :
    (∫ x, f x * (Real.exp (-‖x‖ ^ 2) : ℂ) ∂m) =
      (∫ x : S ι, f x.val ∂m.toSphere) * rad (2 * Fintype.card ι - 1) k := by
  rw [← finrank_real, ← rad_int]
  let F : E ι → ℂ := fun x => f x * (Real.exp (-‖x‖ ^ 2) : ℂ)
  let e := homeomorphUnitSphereProd (E ι)
  let mr := Measure.volumeIoiPow (Module.finrank ℝ (E ι) - 1)
  let ν := m.toSphere.prod mr
  let P : S ι × Ioi (0 : ℝ) → ℂ := fun p => F (e.symm p).val
  let R : Ioi (0 : ℝ) → ℂ := fun r => (((r.val ^ k * Real.exp (-r.val ^ 2)) : ℝ) : ℂ)
  calc
    (∫ x, F x ∂m) = ∫ x : ({(0 : E ι)}ᶜ : Set (E ι)), F x.val ∂(m.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ p, P p ∂ν := by
      convert m.measurePreserving_homeomorphUnitSphereProd.integral_comp e.measurableEmbedding P using 2
      change (fun x => F x.val) = fun x => F (e.symm (e x)).val
      simp only [Homeomorph.symm_apply_apply]
    _ = ∫ p : S ι × Ioi (0 : ℝ), f p.1.val * R p.2 ∂ν := by
      apply integral_congr_ae
      filter_upwards with p
      have hn : ‖p.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
      have hr : 0 ≤ p.2.val := p.2.property.out.le
      simp only [P, F, e, homeomorphUnitSphereProd_symm_apply_coe, hf, norm_smul,
        Real.norm_of_nonneg hr, hn, mul_one, R, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    _ = _ := by
      simpa only [smul_eq_mul] using integral_prod_smul (𝕜 := ℂ) (μ := m.toSphere) (ν := mr) (fun x : S ι => f x.val) R

lemma rawInt [Nonempty ι] (a b : ι → ℕ) :
    (∏ i, ∫ z, cg (a i) (b i) z) =
      (∫ x : S ι, mon a b x.val ∂(coordinateVolume ι).toSphere) * rad (2 * Fintype.card ι - 1) (∑ i, (a i + b i)) := by
  rw [← polar_aux (coordinateVolume ι) (mon a b)]
  · let e := MeasurableEquiv.toLp 2 (ι → ℂ)
    have he : MeasurePreserving e volume (coordinateVolume ι) := ⟨e.measurable,rfl⟩
    rw [← he.integral_comp e.measurableEmbedding]
    symm
    trans ∫ x : ι → ℂ, ∏ i, cg (a i) (b i) (x i)
    · apply integral_congr_ae
      filter_upwards with x
      have hn : ‖(e x : E ι)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      simp only [mon, cg, hn, ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
      rfl
    · exact integral_fintype_prod_volume_eq_prod (fun i => cg (a i) (b i))
  · intro r x
    unfold mon
    rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    change ((r : ℂ) * x i) ^ a i * (star ((r : ℂ) * x i)) ^ b i = _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, mul_pow, pow_add]
    ring

lemma rad_pos (d k : ℕ) : rad d k ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact ne_of_gt (div_pos (Real.Gamma_pos_of_pos (by positivity)) (by norm_num))

lemma rad_diag (N k : ℕ) (hN : 0 < N) : rad (2 * N - 1) (2*k) = ((N - 1 + k).factorial : ℂ) / 2 := by
  have he : (2*N-1)+(2*k) = 2*(N-1+k)+1 := by omega
  have h : (((((2 * N - 1) + (2 * k) : ℕ) : ℝ) + 1) / 2) = ((N-1+k : ℕ) : ℝ) + 1 := by rw [he]; push_cast; ring
  rw [rad, h, Real.Gamma_nat_eq_factorial]
  push_cast
  rfl

lemma moment_calc [Nonempty ι] (a b : ι → ℕ) :
    (∫ x : S ι, mon a b x.val ∂sphereProbability ι) =
      if a = b then ((∏ i, (a i).factorial : ℕ) : ℂ) *
          (Nat.factorial (Fintype.card ι - 1) : ℂ) /
          (Nat.factorial (Fintype.card ι - 1 + ∑ i, a i) : ℂ) else 0 := by
  classical
  let σ := (coordinateVolume ι).toSphere
  let N := Fintype.card ι
  have hN : 0 < N := Fintype.card_pos
  let W := (Real.pi : ℂ)^N
  have hz : (∫ x : S ι, mon (0 : ι → ℕ) 0 x.val ∂σ) = (σ.real univ : ℂ) := by
    simp [mon, integral_const, Complex.real_smul]
  have hW : W = (σ.real univ : ℂ) * ((N-1).factorial : ℂ) / 2 := by
    have H := rawInt (0 : ι → ℕ) 0
    simp only [Pi.zero_apply, cg_diag, Nat.factorial_zero, Nat.cast_one, mul_one,
      Finset.prod_const, Finset.card_univ, Nat.zero_add, Finset.sum_const_zero] at H
    change W = (∫ x : S ι, mon (0 : ι → ℕ) 0 x.val ∂σ) * rad (2*N-1) (2*0) at H
    rw [hz, rad_diag _ _ hN, add_zero, ← mul_div_assoc] at H
    exact H
  have hmass : (σ.real univ : ℂ) ≠ 0 := by
    intro h
    have hw0 : W ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    apply hw0
    rw [hW, h, zero_mul, zero_div]
  change (∫ x : S ι, mon a b x.val ∂(σ univ)⁻¹ • σ) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv]
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    have H := rawInt a a
    simp_rw [cg_diag, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at H
    have hs : (∑ i, (a i + a i)) = 2 * ∑ i, a i := by rw [Finset.sum_add_distrib, two_mul]
    rw [hs, rad_diag _ _ hN] at H
    change W * (∏ i, ((a i).factorial : ℂ)) = (∫ x : S ι, mon a a x.val ∂σ) * _ at H
    rw [hW] at H
    have hf : ((N - 1 + ∑ i, a i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    change (σ.real univ : ℂ)⁻¹ * (∫ x : S ι, mon a a x.val ∂σ) = _ * ((N-1).factorial : ℂ) / ((N-1+∑ i, a i).factorial : ℂ)
    push_cast
    field_simp [hmass, hf] at H ⊢
    linear_combination -H
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by by_contra! hn; exact hab (funext hn)
    have H := rawInt a b
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (cg_off _ _ hi)] at H
    have he : (∫ x : S ι, mon a b x.val ∂σ) = 0 := (mul_eq_zero.mp H.symm).resolve_right (rad_pos _ _)
    rw [he, mul_zero]
end OMA.S_mo_429674

open OMA.S_mo_429674

theorem OMA.solution : type_of% @OMA.S_mo_429674.main := by
  classical
  intro d₁ d₂ μ hp hi
  let I := Index d₁ d₂
  let f := sphereCol (ι := I) (0,0)
  have hd : μ.map f = sphereProbability I := sphereCol_law _ μ
  have hr : Measurable (fun x : S I => reshape x.val) := by
    apply measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    exact (component_meas (i,j)).comp measurable_subtype_coe
  have hdist : μ.map (firstColumn d₁ d₂) = (sphereProbability I).map (fun x => reshape x.val) := by
    rw [← hd, Measure.map_map hr (sphereCol_meas _)]
    rfl
  refine ⟨hdist, fun a b => ?_⟩
  have hm : Measurable (fun x : S I => mon a b x.val) := by
    apply Finset.measurable_prod _ fun i _ => ?_
    have hx := (component_meas (ι := I) i).comp (measurable_subtype_coe : Measurable (Subtype.val : S I → _))
    exact (hx.pow_const _).mul ((Complex.continuous_conj.measurable.comp hx).pow_const _)
  calc
    _ = ∫ x : S I, mon a b x.val ∂(μ.map f) := (integral_map (sphereCol_meas _).aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ x : S I, mon a b x.val ∂sphereProbability I := by rw [hd]
    _ = _ := by simpa [I, Index, Fintype.card_prod] using moment_calc a b