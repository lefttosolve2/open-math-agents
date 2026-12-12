import OMAStatements.S_mo_429674
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Matrix.Spectrum

-- Crux: for every finite-dimensional nontrivial real normed space E with its Borel
-- measurable structure, every additive Haar measure v on E, every natural number k,
-- and every f : E → ℂ such that f (r • x) = (r : ℂ)^k * f x for every real r > 0
-- and every x : E, the integral of f(x) exp(-‖x‖²) against v equals the integral
-- of f on the unit sphere against v.toSphere times Γ((finrank ℝ E + k)/2)/2.

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace Pointwise
open OMA.S_mo_429674

namespace OMA

private theorem gaussianPolar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (v : Measure E) [v.IsAddHaarMeasure] (k : ℕ) (f : E → ℂ)
    (hf : ∀ (r : ℝ), 0 < r → ∀ x : E, f (r • x) = (r : ℂ)^k * f x) :
    (∫ x, f x * (Real.exp (-‖x‖ ^ 2) : ℝ) ∂v) =
      (∫ x : sphere (0 : E) 1, f x ∂v.toSphere) *
        ((Real.Gamma (((Module.finrank ℝ E + k : ℕ) : ℝ) / 2) / 2 : ℝ) : ℂ) := by
  let n := Module.finrank ℝ E - 1
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hn : n + k + 1 = Module.finrank ℝ E + k := by dsimp [n]; omega
  have hr (r : Ioi (0 : ℝ)) : 0 < r.1 := r.2
  have radial :
      (∫ r : Ioi (0 : ℝ), (((r : ℝ)^k * Real.exp (-(r : ℝ)^2) : ℝ) : ℂ)
        ∂Measure.volumeIoiPow n) =
        ((Real.Gamma (((Module.finrank ℝ E + k : ℕ) : ℝ) / 2) / 2 : ℝ) : ℂ) := by
    rw [integral_complex_ofReal]
    congr 1
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
      integral_subtype_comap measurableSet_Ioi
        (fun x : ℝ => Real.toNNReal (x ^ n) • (x ^ k * Real.exp (-x ^ 2)))]
    calc
      _ = ∫ x : ℝ in Ioi 0, x ^ ((n + k : ℕ) : ℝ) * Real.exp (-x ^ (2 : ℝ)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change (x ^ n).toNNReal • (x ^ k * Real.exp (-x ^ 2)) =
          x ^ ((n + k : ℕ) : ℝ) * Real.exp (-x ^ (2 : ℝ))
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _),
          smul_eq_mul, ← mul_assoc, ← pow_add, Real.rpow_natCast, Real.rpow_two]
      _ = _ := by
        have hq : (-1 : ℝ) < ((n + k : ℕ) : ℝ) :=
          lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
        rw [integral_rpow_mul_exp_neg_rpow (by norm_num : (0 : ℝ) < 2) hq,
          ← Nat.cast_one, ← Nat.cast_add, hn]
        ring
  let F : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℂ :=
    fun p => f p.1 * (((p.2 : ℝ)^k * Real.exp (-(p.2 : ℝ)^2) : ℝ) : ℂ)
  have hnorm (x : sphere (0 : E) 1) : ‖(x : E)‖ = 1 := by
    simpa [mem_sphere, dist_zero_right] using x.2
  calc
    _ = ∫ x : ({(0 : E)}ᶜ : Set E), f x * (Real.exp (-‖(x : E)‖ ^ 2) : ℝ)
          ∂v.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton (0 : E)).compl
        (fun x : E => f x * (Real.exp (-‖x‖ ^ 2) : ℝ)), restrict_compl_singleton]
    _ = ∫ p, F p ∂v.toSphere.prod (Measure.volumeIoiPow n) := by
      rw [← v.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) F]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall ?_
      intro x
      let p := homeomorphUnitSphereProd E x
      have he : (x : E) = (p.2 : ℝ) • (p.1 : E) := by
        rw [← homeomorphUnitSphereProd_symm_apply_coe]
        exact congrArg Subtype.val ((homeomorphUnitSphereProd E).symm_apply_apply x).symm
      change f (x : E) * (Real.exp (-‖(x : E)‖ ^ 2) : ℝ) = F p
      rw [he, hf (p.2 : ℝ) (hr p.2), norm_smul, hnorm p.1,
        Real.norm_eq_abs, abs_of_pos (hr p.2), mul_one]
      simp only [F, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    _ = _ := by
      rw [show (∫ p, F p ∂v.toSphere.prod (Measure.volumeIoiPow n)) =
        (∫ x : sphere (0 : E) 1, f x ∂v.toSphere) *
        (∫ r : Ioi (0 : ℝ), (((r : ℝ)^k * Real.exp (-(r : ℝ)^2) : ℝ) : ℂ)
          ∂Measure.volumeIoiPow n) from integral_prod_mul (fun x : sphere (0 : E) 1 => f x)
            (fun r : Ioi (0 : ℝ) => (((r : ℝ)^k * Real.exp (-(r : ℝ)^2) : ℝ) : ℂ)), radial]

private theorem coordinateHaar (ι : Type) [Fintype ι] :
    (coordinateVolume ι).IsAddHaarMeasure :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).symm.isAddHaarMeasure_map volume)

private theorem euclideanRealDim (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by
  rw [(WithLp.linearEquiv 2 ℝ (ι → ℂ)).finrank_eq, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, Nat.mul_comm]

private def complexMonomial (a b : ℕ) (z : ℂ) : ℂ :=
  z ^ a * (star z) ^ b

private theorem complexMonomial_smul (a b : ℕ) (r : ℝ) (z : ℂ) :
    complexMonomial a b (r • z) = (r : ℂ) ^ (a + b) * complexMonomial a b z := by
  simp only [complexMonomial, Complex.real_smul, star_mul, Complex.star_def,
    map_mul, Complex.conj_ofReal, mul_pow, pow_add]
  ring

private noncomputable def complexGaussian (a b : ℕ) (z : ℂ) : ℂ :=
  complexMonomial a b z * (Real.exp (-‖z‖ ^ 2) : ℝ)

private noncomputable def gaussianConstant : ℂ :=
  (↑((volume : Measure ℂ).toSphere.real univ) : ℂ) / 2

private theorem complexGaussian_integral (a b : ℕ) :
    (∫ z, complexGaussian a b z) =
      if a = b then gaussianConstant * (a.factorial : ℂ) else 0 := by
  by_cases h : a = b
  · subst b
    have hp := gaussianPolar (volume : Measure ℂ) (a+a) (complexMonomial a a)
      (fun r _ z => complexMonomial_smul a a r z)
    have hs (x : sphere (0 : ℂ) 1) : complexMonomial a a x = 1 := by
      have hx : ‖(x : ℂ)‖ = 1 := by simpa [mem_sphere, dist_zero_right] using x.2
      rw [complexMonomial, ← mul_pow, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hx]
      simp
    simp only [if_true, eq_self]
    change (∫ z, complexMonomial a a z * (Real.exp (-‖z‖ ^ 2) : ℝ)) = _
    rw [hp, Complex.finrank_real_complex]
    have harg : (((2 + (a + a) : ℕ) : ℝ) / 2) = ↑a + 1 := by push_cast; ring
    simp only [hs, integral_const, harg, Real.Gamma_nat_eq_factorial, gaussianConstant,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.real_smul, mul_one]
    ring
  · let n := max a b + 1
    have hn : n ≠ 0 := by dsimp [n]; omega
    let z := Complex.exp (2 * Real.pi * Complex.I / n)
    have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn
    let t : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr (hz.norm'_eq_one hn)⟩
    let e := rotation t
    have hzz : star z * z = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hz.norm'_eq_one hn]
      simp
    have hscalar : z ^ a * (star z) ^ b ≠ 1 := by
      intro he
      apply h
      apply hz.pow_inj (Nat.lt_succ_of_le (le_max_left ..)) (Nat.lt_succ_of_le (le_max_right ..))
      calc
        z ^ a = (z ^ a * (star z) ^ b) * z ^ b := by
          rw [mul_assoc, ← mul_pow, hzz, one_pow, mul_one]
        _ = z ^ b := by rw [he, one_mul]
    have he (x : ℂ) : complexGaussian a b (e x) =
        (z ^ a * (star z) ^ b) * complexGaussian a b x := by
      simp only [complexGaussian, e.norm_map]
      change complexMonomial a b (z * x) * _ = _
      simp only [complexMonomial, mul_pow, star_mul]
      ring
    have hi := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (complexGaussian a b)
    have hm : (∫ x, complexGaussian a b (e x)) =
        (z ^ a * (star z) ^ b) * ∫ x, complexGaussian a b x := by
      simp_rw [he, integral_const_mul]
    rw [hm] at hi
    rw [if_neg h]
    apply (mul_eq_zero.mp (show (z ^ a * (star z) ^ b - 1) *
      (∫ x, complexGaussian a b x) = 0 by rw [sub_mul, one_mul, hi, sub_self])).resolve_left
    exact sub_ne_zero.mpr hscalar

private def vectorMonomial {ι : Type} [Fintype ι] (a b : ι → ℕ)
    (x : EuclideanSpace ℂ ι) : ℂ :=
  ∏ i, complexMonomial (a i) (b i) (x i)

private theorem vectorMonomial_smul {ι : Type} [Fintype ι] (a b : ι → ℕ)
    (r : ℝ) (x : EuclideanSpace ℂ ι) :
    vectorMonomial a b (r • x) =
      (r : ℂ) ^ (∑ i, (a i + b i)) * vectorMonomial a b x := by
  simp only [vectorMonomial, PiLp.smul_apply, complexMonomial_smul,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem gaussianProduct {ι : Type} [Fintype ι] (a b : ι → ℕ) :
    (∫ x, vectorMonomial a b x * (Real.exp (-‖x‖ ^ 2) : ℝ)
      ∂coordinateVolume ι) = ∏ i, ∫ z, complexGaussian (a i) (b i) z := by
  have h := integral_map_equiv (MeasurableEquiv.toLp 2 (ι → ℂ))
      (fun x => vectorMonomial a b x * (Real.exp (-‖x‖ ^ 2) : ℝ))
      (μ := (volume : Measure (ι → ℂ)))
  rw [coordinateVolume, h]
  rw [show (volume : Measure (ι → ℂ)) = Measure.pi (fun _ => volume) from volume_pi]
  rw [← integral_fintype_prod_eq_prod]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [EuclideanSpace.norm_sq_eq, MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp,
    ← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod, vectorMonomial,
    complexGaussian, Finset.prod_mul_distrib]

private theorem sphereProbabilityInstance (ι : Type) [Fintype ι] [Nonempty ι] :
    IsProbabilityMeasure (sphereProbability ι) := by
  letI := coordinateHaar ι
  letI : Nonempty (sphere (0 : EuclideanSpace ℂ ι) 1) :=
    (NormedSpace.sphere_nonempty.mpr (by norm_num)).coe_sort
  let σ := (coordinateVolume ι).toSphere
  have hpos : σ univ ≠ 0 := (isOpen_univ.measure_pos (μ := σ) univ_nonempty).ne'
  exact ⟨by
    change ((σ univ)⁻¹ • σ) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos (measure_ne_top σ _)]⟩

private theorem sphereMoments {ι : Type} [Fintype ι] [Nonempty ι] (a b : ι → ℕ) :
    (∫ x : sphere (0 : EuclideanSpace ℂ ι) 1, vectorMonomial a b x
      ∂sphereProbability ι) =
      if a = b then ((∏ i, (a i).factorial : ℕ) : ℂ) *
        ((Fintype.card ι - 1).factorial : ℂ) /
        ((Fintype.card ι - 1 + ∑ i, a i).factorial : ℂ)
      else 0 := by
  classical
  letI := coordinateHaar ι
  letI := sphereProbabilityInstance ι
  let m := Fintype.card ι - 1
  have hcard : Fintype.card ι = m + 1 := by
    have := Fintype.card_pos (α := ι)
    dsimp [m]
    omega
  let σ := (coordinateVolume ι).toSphere
  letI : Nonempty (sphere (0 : EuclideanSpace ℂ ι) 1) :=
    (NormedSpace.sphere_nonempty.mpr (by norm_num)).coe_sort
  let c : ℂ := (σ.real univ : ℝ)
  have hc : c ≠ 0 := by
    have hp := isOpen_univ.measure_pos (μ := σ) (univ_nonempty : (univ : Set (sphere
      (0 : EuclideanSpace ℂ ι) 1)).Nonempty)
    change ((σ univ).toReal : ℂ) ≠ 0
    exact_mod_cast (ENNReal.toReal_pos hp.ne' (measure_ne_top σ _)).ne'
  have hfactor (k : ℕ) :
      ((Real.Gamma (((2 * Fintype.card ι + (k + k) : ℕ) : ℝ) / 2) / 2 : ℝ) : ℂ) =
        ((m + k).factorial : ℂ) / 2 := by
    have harg : (((2 * Fintype.card ι + (k + k) : ℕ) : ℝ) / 2) = ↑(m+k) + 1 := by
      rw [hcard]
      push_cast
      ring
    rw [harg, Real.Gamma_nat_eq_factorial]
    push_cast
    rfl
  have hpolar (a b : ι → ℕ) :
      (∫ x : sphere (0 : EuclideanSpace ℂ ι) 1, vectorMonomial a b x ∂σ) *
        ((Real.Gamma (((2 * Fintype.card ι + ∑ i, (a i + b i) : ℕ) : ℝ) / 2) / 2 : ℝ) : ℂ) =
      ∏ i, if a i = b i then gaussianConstant * ((a i).factorial : ℂ) else 0 := by
    rw [← euclideanRealDim, ← gaussianPolar (coordinateVolume ι) _
      (vectorMonomial a b) (fun r _ x => vectorMonomial_smul a b r x)]
    rw [gaussianProduct]
    simp only [complexGaussian_integral]
  have hbase : c * ((m.factorial : ℂ) / 2) = gaussianConstant ^ Fintype.card ι := by
    have h := hpolar (fun _ => 0) (fun _ => 0)
    have hs : (∫ x : sphere (0 : EuclideanSpace ℂ ι) 1,
        vectorMonomial (fun _ : ι => 0) (fun _ => 0) x ∂σ) = c := by
      simp [vectorMonomial, complexMonomial, integral_const, c, Complex.real_smul]
    rw [hs] at h
    simp only [Nat.add_zero, Finset.sum_const_zero, eq_self, if_true, Nat.factorial_zero,
      Nat.cast_one, mul_one, Finset.prod_const, Finset.card_univ] at h
    simpa using hfactor 0 ▸ h
  have hnormal :
      (∫ x : sphere (0 : EuclideanSpace ℂ ι) 1, vectorMonomial a b x
        ∂sphereProbability ι) =
        c⁻¹ * (∫ x : sphere (0 : EuclideanSpace ℂ ι) 1, vectorMonomial a b x ∂σ) := by
    rw [sphereProbability, integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul,
      Complex.ofReal_inv]
    rfl
  rw [hnormal]
  have h := hpolar a b
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl]
    simp only [Finset.sum_add_distrib, hfactor, eq_self, if_true,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Nat.cast_prod,
      ← hbase] at h
    have hf : (((m + ∑ i, a i).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    change c⁻¹ * _ = _ * (m.factorial : ℂ) / ((m + ∑ i, a i).factorial : ℂ)
    rw [(eq_div_iff (div_ne_zero hf (by norm_num))).2 h]
    have halg (p q t : ℂ) (hq : q ≠ 0) :
        c⁻¹ * (c * (t / 2) * p / (q / 2)) = p * t / q := by
      field_simp
    exact halg _ _ _ hf
  · rw [if_neg hab]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    have hp : (∏ j, if a j = b j then gaussianConstant * ((a j).factorial : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hp] at h
    have hγ : ((Real.Gamma (((2 * Fintype.card ι + ∑ i, (a i + b i) : ℕ) : ℝ) / 2) /
        2 : ℝ) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < ((2 * Fintype.card ι + ∑ i, (a i + b i) : ℕ) : ℝ) / 2 := by
        rw [hcard]
        push_cast
        positivity
      exact_mod_cast (div_pos (Real.Gamma_pos_of_pos hpos) (by norm_num : (0 : ℝ) < 2)).ne'
    rw [(mul_eq_zero.mp h).resolve_right hγ, mul_zero]

private theorem measurableEntry {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Measurable (fun U : Unitary ι => U i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    (comap_measurable (fun U : Unitary ι => fun i j => U i j)))

private instance unitaryMeasurableMul {ι : Type} [Fintype ι] [DecidableEq ι] :
    MeasurableMul₂ (Unitary ι) := by
  constructor
  apply measurable_comap_iff.mpr
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  change Measurable (fun p : Unitary ι × Unitary ι => ∑ k, p.1 i k * p.2 k j)
  exact Finset.measurable_sum _ fun k _ =>
    ((measurableEntry i k).comp measurable_fst).mul ((measurableEntry k j).comp measurable_snd)

private instance unitaryMeasurableInv {ι : Type} [Fintype ι] [DecidableEq ι] :
    MeasurableInv (Unitary ι) := by
  constructor
  apply measurable_comap_iff.mpr
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  change Measurable (fun U : Unitary ι => star (U j i))
  exact continuous_star.measurable.comp (measurableEntry j i)

private theorem leftProbabilityRightInvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ.IsMulRightInvariant := by
  have h := (measurePreserving_snd (μ := μ) (ν := μ)).comp (measurePreserving_mul_prod_inv μ μ)
  have he : μ.inv = μ := by
    change μ.map Inv.inv = μ
    calc
      _ = (μ.prod μ).map (fun p : G × G => p.1⁻¹) := by
        calc
          μ.map Inv.inv = ((μ.prod μ).map Prod.fst).map Inv.inv :=
            congrArg (fun v => v.map Inv.inv)
              (measurePreserving_fst (μ := μ) (ν := μ)).map_eq.symm
          _ = _ := Measure.map_map measurable_inv measurable_fst
      _ = μ := h.map_eq
  rw [← he]
  infer_instance

private noncomputable def unitaryIsometry {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Unitary ι) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι := by
  let A := Matrix.toLpLin 2 2 U.1
  let B := Matrix.toLpLin 2 2 (star U.1)
  have hab : A.comp B = LinearMap.id := by
    rw [← Matrix.toLpLin_mul_same]
    change Matrix.toLpLin 2 2 (U.1 * star U.1) = _
    rw [U.2.2, Matrix.toLpLin_one]
  have hba : B.comp A = LinearMap.id := by
    rw [← Matrix.toLpLin_mul_same]
    change Matrix.toLpLin 2 2 (star U.1 * U.1) = _
    rw [U.2.1, Matrix.toLpLin_one]
  refine ⟨LinearEquiv.ofLinear A B hab hba, ?_⟩
  change ∀ x, ‖A x‖ = ‖x‖
  apply (LinearMap.norm_map_iff_inner_map_map A).mpr
  intro x y
  have hb : A.adjoint = B := (Matrix.toEuclideanLin_conjTranspose_eq_adjoint U.1).symm
  rw [← LinearMap.adjoint_inner_right, hb]
  change inner ℂ x ((B.comp A) y) = _
  rw [hba, LinearMap.id_apply]

private theorem unitaryIsometry_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Unitary ι) (x : EuclideanSpace ℂ ι) (i : ι) :
    unitaryIsometry U x i = ∑ j, U i j * x j := rfl

private abbrev UnitSphere (ι : Type) [Fintype ι] := sphere (0 : EuclideanSpace ℂ ι) 1

private noncomputable def sphereAction {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Unitary ι) (x : UnitSphere ι) : UnitSphere ι :=
  ⟨unitaryIsometry U x, mem_sphere_zero_iff_norm.mpr
    ((unitaryIsometry U).norm_map x |>.trans (mem_sphere_zero_iff_norm.mp x.2))⟩

private theorem measurableSphereAction {ι : Type} [Fintype ι] [DecidableEq ι] :
    Measurable (Function.uncurry (sphereAction (ι := ι))) := by
  apply measurable_comap_iff.mpr
  change Measurable (fun p : Unitary ι × UnitSphere ι => unitaryIsometry p.1 p.2.1)
  apply (MeasurableEquiv.toLp 2 (ι → ℂ)).measurable.comp
  apply measurable_pi_lambda
  intro i
  exact Finset.measurable_sum _ fun j _ =>
    ((measurableEntry i j).comp measurable_fst).mul
      ((measurable_pi_apply j).comp ((MeasurableEquiv.toLp 2 (ι → ℂ)).symm.measurable.comp
        (measurable_subtype_coe.comp measurable_snd)))

private theorem sphereAction_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (U V : Unitary ι) (x : UnitSphere ι) :
    sphereAction (U * V) x = sphereAction U (sphereAction V x) := by
  apply Subtype.ext
  change Matrix.toLpLin 2 2 (U.1 * V.1) x.1 =
    Matrix.toLpLin 2 2 U.1 (Matrix.toLpLin 2 2 V.1 x.1)
  rw [Matrix.toLpLin_mul_same]
  rfl

private noncomputable def sphereBasis {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) :
    UnitSphere ι :=
  ⟨EuclideanSpace.basisFun ι ℂ j,
    mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun ι ℂ).orthonormal.norm_eq_one j)⟩

private theorem sphereAction_basis {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Unitary ι) (j i : ι) : (sphereAction U (sphereBasis j)).1 i = U i j := by
  rw [show (sphereAction U (sphereBasis j)).1 i = unitaryIsometry U (sphereBasis j).1 i from rfl,
    unitaryIsometry_apply]
  simp [sphereBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]

private theorem sphereAction_transitive {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : ι) (x : UnitSphere ι) : ∃ V : Unitary ι, sphereAction V (sphereBasis j) = x := by
  let a := EuclideanSpace.basisFun ι ℂ
  have ho : Orthonormal ℂ (({j} : Set ι).domRestrict (fun _ : ι => x.1)) := by
    rw [orthonormal_iff_ite]
    intro i k
    have hik : i = k := Subtype.ext (i.2.trans k.2.symm)
    subst k
    simp [Set.domRestrict, inner_self_eq_norm_sq_to_K, mem_sphere_zero_iff_norm.mp x.2]
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (Module.finrank_eq_card_basis a.toBasis)
  let V : Unitary ι := ⟨a.toBasis.toMatrix b, a.toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨V, Subtype.ext ?_⟩
  ext i
  change (sphereAction V (sphereBasis j)).1 i = x.1 i
  rw [sphereAction_basis]
  change (a.toBasis.toMatrix b) i j = _
  change a.repr (b j) i = _
  rw [hb j (mem_singleton j)]
  rfl

private noncomputable def unitaryRealIsometry {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Unitary ι) : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
  ⟨(unitaryIsometry U).toLinearEquiv.restrictScalars ℝ, (unitaryIsometry U).norm_map⟩

private theorem coordinatePreserving {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Unitary ι) :
    MeasurePreserving (unitaryRealIsometry U) (coordinateVolume ι) (coordinateVolume ι) := by
  letI := coordinateHaar ι
  let e := unitaryRealIsometry U
  refine ⟨e.continuous.measurable, ?_⟩
  have h := Measure.isAddLeftInvariant_eq_smul (coordinateVolume ι) (volume : Measure (EuclideanSpace ℂ ι))
  change (coordinateVolume ι).map e = coordinateVolume ι
  rw [h, Measure.map_smul, e.measurePreserving.map_eq]

private theorem sphereAction_measurable_left {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Unitary ι) : Measurable (sphereAction (ι := ι) U) :=
  Measurable.of_uncurry_left (f := sphereAction (ι := ι)) measurableSphereAction

private theorem sphereAction_measurable_right {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : UnitSphere ι) : Measurable (fun U : Unitary ι => sphereAction (ι := ι) U x) :=
  Measurable.of_uncurry_right (f := sphereAction (ι := ι)) measurableSphereAction

private theorem sphereAction_preserving {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Unitary ι) : MeasurePreserving (sphereAction U) (sphereProbability ι) (sphereProbability ι) := by
  let v := coordinateVolume ι
  let e := unitaryRealIsometry U
  have hm := sphereAction_measurable_left U
  refine ⟨hm, ?_⟩
  suffices h : v.toSphere.map (sphereAction U) = v.toSphere by
    change ((v.toSphere univ)⁻¹ • v.toSphere).map (sphereAction U) = _
    rw [Measure.map_smul, h]
    rfl
  ext s hs
  rw [Measure.map_apply hm hs, v.toSphere_apply' (hm hs), v.toSphere_apply' hs]
  congr 1
  have hpre : Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereAction U ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨r, hr, e y.1, ⟨sphereAction U y, hy, rfl⟩, (e.map_smul r y.1).symm⟩
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hxy⟩
      have hy' : ‖e.symm y.1‖ = 1 := (e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp y.2)
      let z : UnitSphere ι := ⟨e.symm y.1, mem_sphere_zero_iff_norm.mpr hy'⟩
      have hz : sphereAction U z = y := Subtype.ext (e.apply_symm_apply y.1)
      refine ⟨r, hr, z.1, ⟨z, hz ▸ hy, rfl⟩, e.injective ?_⟩
      rw [e.map_smul, show e z.1 = y.1 from e.apply_symm_apply _, hxy]
  rw [hpre]
  exact (coordinatePreserving U).measure_preimage_emb e.toHomeomorph.measurableEmbedding _

private theorem columnSphereLaw {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (j : ι) (μ : Measure (Unitary ι)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ.map (fun U => sphereAction U (sphereBasis j)) = sphereProbability ι := by
  letI := leftProbabilityRightInvariant μ
  letI := sphereProbabilityInstance ι
  let ν := sphereProbability ι
  let col := fun U : Unitary ι => sphereAction U (sphereBasis j)
  have hcol : Measurable col := sphereAction_measurable_right _
  ext s hs
  let f : UnitSphere ι → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hs
  have hν (U : Unitary ι) : (∫⁻ x, f (sphereAction U x) ∂ν) = ν s := by
    rw [← lintegral_map hf (sphereAction_measurable_left U),
      (sphereAction_preserving U).map_eq]
    simp [ν, f, lintegral_indicator, hs]
  have hμ (x : UnitSphere ι) : (∫⁻ U, f (sphereAction U x) ∂μ) = μ.map col s := by
    obtain ⟨V, rfl⟩ := sphereAction_transitive j x
    simp_rw [← sphereAction_mul]
    have hcomp : Measurable (fun U => f (col U)) := hf.comp hcol
    change (∫⁻ U, f (col (U * V)) ∂μ) = _
    rw [← lintegral_map hcomp (measurable_mul_const V),
      (measurePreserving_mul_right μ V).map_eq, ← lintegral_map hf hcol]
    simp [f, lintegral_indicator, hs]
  have hsop : AEMeasurable (Function.uncurry (fun (U : Unitary ι) (x : UnitSphere ι) =>
      f (sphereAction U x))) (μ.prod ν) := (hf.comp measurableSphereAction).aemeasurable
  calc
    μ.map col s = ∫⁻ x, ∫⁻ U, f (sphereAction U x) ∂μ ∂ν := by simp [hμ]
    _ = ∫⁻ U, ∫⁻ x, f (sphereAction U x) ∂ν ∂μ := (lintegral_lintegral_swap hsop).symm
    _ = ν s := by simp [hν]

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_429674.main := by
  intro d₁ d₂ μ _ _
  let j : Index d₁ d₂ := (0, 0)
  let col := fun U : Unitary (Index d₁ d₂) => sphereAction U (sphereBasis j)
  let R := fun x : UnitSphere (Index d₁ d₂) => reshape x.1
  have hcol : Measurable col := sphereAction_measurable_right _
  have hR : Measurable R := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro k
    exact (measurable_pi_apply (i, k)).comp
      ((MeasurableEquiv.toLp 2 (Index d₁ d₂ → ℂ)).symm.measurable.comp measurable_subtype_coe)
  have he (U : Unitary (Index d₁ d₂)) : firstColumn d₁ d₂ U = R (col U) := by
    ext i k
    exact (sphereAction_basis U j (i, k)).symm
  have hμ : μ.map col = sphereProbability (Index d₁ d₂) := columnSphereLaw j μ
  constructor
  · rw [show firstColumn d₁ d₂ = R ∘ col from funext he,
      ← Measure.map_map hR hcol, hμ]
  · intro a b
    have hmeas : Measurable (fun x : UnitSphere (Index d₁ d₂) => vectorMonomial a b x.1) := by
      apply Finset.measurable_prod
      intro i _
      have hm : Measurable (fun x : UnitSphere (Index d₁ d₂) => x.1 i) :=
        (measurable_pi_apply i).comp
          ((MeasurableEquiv.toLp 2 (Index d₁ d₂ → ℂ)).symm.measurable.comp measurable_subtype_coe)
      exact (hm.pow_const _).mul ((continuous_star.measurable.comp hm).pow_const _)
    have hint :
        (∫ U, mixedMonomial a b (firstColumn d₁ d₂ U) ∂μ) =
          ∫ x : UnitSphere (Index d₁ d₂), vectorMonomial a b x.1 ∂sphereProbability (Index d₁ d₂) := by
      simp_rw [he]
      change (∫ U, vectorMonomial a b (col U).1 ∂μ) = _
      rw [← integral_map hcol.aemeasurable hmeas.aestronglyMeasurable, hμ]
    rw [hint]
    simpa only [Index, Fintype.card_prod, Fintype.card_fin] using sphereMoments a b

