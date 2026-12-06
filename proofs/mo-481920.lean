import OMAStatements.S_mo_481920
import Mathlib

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory InnerProductSpace
open WithLp

namespace GaussianQuadratic

variable {ι : Type*} [Fintype ι]

private abbrev GaussianSpace (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι
private noncomputable abbrev standardGaussian (ι : Type*) [Fintype ι] :=
  stdGaussian (GaussianSpace ι)
private noncomputable abbrev scalarGaussian := gaussianReal 0 1
private noncomputable abbrev productGaussian (ι : Type*) [Fintype ι] :=
  Measure.pi (fun _ : ι ↦ scalarGaussian)

noncomputable def pointwise (X : Matrix ι ι ℝ) (u g : ι → ℝ) : ℝ :=
  (X *ᵥ u) ⬝ᵥ u - ((X *ᵥ u) ⬝ᵥ g)^2 / (1 + (X *ᵥ g) ⬝ᵥ g)

private lemma mulVec_dotProduct_comm (X : Matrix ι ι ℝ) (hX : X.IsHermitian)
    (u g : ι → ℝ) : (X *ᵥ g) ⬝ᵥ u = (X *ᵥ u) ⬝ᵥ g := by
  have ht : Xᵀ = X := by simpa using hX.eq
  calc
    (X *ᵥ g) ⬝ᵥ u = u ⬝ᵥ (X *ᵥ g) := dotProduct_comm _ _
    _ = (u ᵥ* X) ⬝ᵥ g := dotProduct_mulVec _ _ _
    _ = (X *ᵥ u) ⬝ᵥ g := by rw [← Matrix.mulVec_transpose, ht]

lemma completion (X : Matrix ι ι ℝ) (hX : X.IsHermitian) (u g : ι → ℝ)
    (hq : 1 + (X *ᵥ g) ⬝ᵥ g ≠ 0) (t : ℝ) :
    (X *ᵥ (u - t • g)) ⬝ᵥ (u - t • g) + t^2 =
      pointwise X u g + (1 + (X *ᵥ g) ⬝ᵥ g) *
        (t - ((X *ᵥ u) ⬝ᵥ g) / (1 + (X *ᵥ g) ⬝ᵥ g))^2 := by
  rw [pointwise, Matrix.mulVec_sub, Matrix.mulVec_smul]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [mulVec_dotProduct_comm X hX u g]
  field_simp
  ring

lemma pointwise_bounds (X : Matrix ι ι ℝ) (hX : X.PosSemidef) (u g : ι → ℝ) :
    0 ≤ pointwise X u g ∧ pointwise X u g ≤ (X *ᵥ u) ⬝ᵥ u := by
  have hq : 0 ≤ (X *ᵥ g) ⬝ᵥ g := by
    simpa [dotProduct_comm] using hX.dotProduct_mulVec_nonneg g
  have hq1 : 0 < 1 + (X *ᵥ g) ⬝ᵥ g := by linarith
  let t := ((X *ᵥ u) ⬝ᵥ g) / (1 + (X *ᵥ g) ⬝ᵥ g)
  have hc := completion X hX.1 u g hq1.ne' t
  change _ = pointwise X u g + (1 + (X *ᵥ g) ⬝ᵥ g) * (t - t)^2 at hc
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hc
  have hp : 0 ≤ (X *ᵥ (u - t • g)) ⬝ᵥ (u - t • g) := by
    simpa [dotProduct_comm] using hX.dotProduct_mulVec_nonneg (u - t • g)
  exact ⟨hc ▸ add_nonneg hp (sq_nonneg t), sub_le_self _ (div_nonneg (sq_nonneg _) hq1.le)⟩

lemma second_moment : ∫ z : ℝ, z^2 ∂(gaussianReal 0 1) = 1 := by
  simpa [variance_eq_integral (μ := gaussianReal 0 1) measurable_id.aemeasurable] using
    (variance_id_gaussianReal (μ := 0) (v := 1))

lemma coefficient_pointwise (z : ℝ) :
    (1 - z^2) / 4 ≤ (1 - z^2) / (1 + z^2)^2 := by
  have hd : 0 < (1 + z^2)^2 := by positivity
  apply (le_div_iff₀ hd).2
  have hs : 0 ≤ (1 - z^2)^2 * (z^2 + 3) := by positivity
  nlinarith only [hs]


noncomputable def perp (u : GaussianSpace ι) : GaussianSpace ι →L[ℝ] GaussianSpace ι :=
  ContinuousLinearMap.id ℝ (GaussianSpace ι) - (innerSL ℝ u).smulRight u

lemma perp_apply (u x : GaussianSpace ι) : perp u x = x - ⟪u, x⟫_ℝ • u := rfl

private lemma inner_perp (u v x : GaussianSpace ι) :
    ⟪v, perp u x⟫_ℝ = ⟪v - ⟪v, u⟫_ℝ • u, x⟫_ℝ := by
  rw [perp_apply, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
  ring

private lemma inner_covariance (v w : GaussianSpace ι) :
    cov[(fun x : GaussianSpace ι ↦ ⟪v, x⟫_ℝ), (fun x : GaussianSpace ι ↦ ⟪w, x⟫_ℝ); (standardGaussian ι)] = ⟪v, w⟫_ℝ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
  rfl

lemma projection_independent (u : GaussianSpace ι) (hu : ⟪u, u⟫_ℝ = 1) :
    IndepFun (innerSL ℝ u) (perp u) (standardGaussian ι) := by
  have h := (IsGaussian.hasGaussianLaw_id (μ := (standardGaussian ι))).map_fun ((innerSL ℝ u).prod (perp u))
  apply h.indepFun_of_covariance_inner
  intro x y
  change cov[(fun w : GaussianSpace ι ↦ ⟪x, (innerSL ℝ u) w⟫_ℝ),
    (fun w : GaussianSpace ι ↦ ⟪y, perp u w⟫_ℝ); (standardGaussian ι)] = 0
  have h₁ : (fun w : GaussianSpace ι ↦ ⟪x, (innerSL ℝ u) w⟫_ℝ) = (fun w : GaussianSpace ι ↦ ⟪x • u, w⟫_ℝ) := by
    funext w
    simp [innerSL_apply_apply, real_inner_smul_left, mul_comm]
  simp_rw [h₁, inner_perp, inner_covariance, real_inner_smul_left, inner_sub_right,
    real_inner_smul_right, hu, mul_one, real_inner_comm u y, sub_self, mul_zero]

lemma inner_mean (v : GaussianSpace ι) : ∫ w : GaussianSpace ι, ⟪v, w⟫_ℝ ∂(standardGaussian ι) = 0 :=
  integral_strongDual_stdGaussian (innerSL ℝ v)

lemma projection_law (u : GaussianSpace ι) (hu : ⟪u, u⟫_ℝ = 1) :
    (standardGaussian ι).map (innerSL ℝ u) = gaussianReal 0 1 := by
  have h := (IsGaussian.hasGaussianLaw_id (μ := (standardGaussian ι))).map_fun (innerSL ℝ u)
  change HasGaussianLaw (fun x : GaussianSpace ι ↦ (innerSL ℝ u) x) (standardGaussian ι) at h
  change (standardGaussian ι).map (fun x : GaussianSpace ι ↦ (innerSL ℝ u) x) = _
  rw [h.map_eq_gaussianReal]
  simp only [innerSL_apply_apply]
  rw [inner_mean, ← covariance_self (by fun_prop), inner_covariance, hu]
  norm_num

lemma projected_mean (u v : GaussianSpace ι) : ∫ w : GaussianSpace ι, ⟪v, perp u w⟫_ℝ ∂(standardGaussian ι) = 0 := by
  simp only [inner_perp, inner_mean]

lemma projected_second (u v w : GaussianSpace ι) (hu : ⟪u, u⟫_ℝ = 1) :
    ∫ x : GaussianSpace ι, ⟪v, perp u x⟫_ℝ * ⟪w, perp u x⟫_ℝ ∂(standardGaussian ι) =
      ⟪v, w⟫_ℝ - ⟪v, u⟫_ℝ * ⟪w, u⟫_ℝ := by
  let v' := v - ⟪v, u⟫_ℝ • u
  let w' := w - ⟪w, u⟫_ℝ • u
  simp only [inner_perp]
  change (∫ x : GaussianSpace ι, ⟪v', x⟫_ℝ * ⟪w', x⟫_ℝ ∂(standardGaussian ι)) = _
  have hv := ((IsGaussian.hasGaussianLaw_id (μ := (standardGaussian ι))).map_fun (innerSL ℝ v')).memLp_two
  have hw := ((IsGaussian.hasGaussianLaw_id (μ := (standardGaussian ι))).map_fun (innerSL ℝ w')).memLp_two
  have cv := covariance_eq_sub hv hw
  simp only [id_eq, innerSL_apply_apply, Pi.mul_apply, inner_covariance, inner_mean, mul_zero,
    sub_zero] at cv
  rw [← cv]
  dsimp [v', w']
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hu, mul_one, real_inner_comm u w]
  ring

private lemma integrable_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

lemma integrable_mixed (X : Matrix ι ι ℝ) (u : GaussianSpace ι) :
    Integrable (fun x : GaussianSpace ι ↦ (X *ᵥ ofLp u) ⬝ᵥ ofLp (perp u x)) (standardGaussian ι) := by
  have h := ((IsGaussian.hasGaussianLaw_id (μ := (standardGaussian ι))).map_fun (perp u)).map_fun
    (innerSL ℝ (toLp 2 (X *ᵥ ofLp u) : GaussianSpace ι))
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, innerSL_apply_apply] using
    h.integrable

lemma mixed_mean (X : Matrix ι ι ℝ) (u : GaussianSpace ι) :
    ∫ x : GaussianSpace ι, (X *ᵥ ofLp u) ⬝ᵥ ofLp (perp u x) ∂(standardGaussian ι) = 0 := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    (projected_mean u (toLp 2 (X *ᵥ ofLp u)))

private lemma projected_coord_memLp [DecidableEq ι] (u : GaussianSpace ι) (i : ι) :
    MemLp (fun x : GaussianSpace ι ↦ (perp u x) i) 2 (standardGaussian ι) := by
  have h := ((IsGaussian.hasGaussianLaw_id (μ := (standardGaussian ι))).map_fun (perp u)).map_fun
    (innerSL ℝ (EuclideanSpace.basisFun ι ℝ i))
  simpa only [id_eq, innerSL_apply_apply, EuclideanSpace.basisFun_inner] using h.memLp_two

private lemma quadratic_sum (X : Matrix ι ι ℝ) (x : ι → ℝ) :
    (X *ᵥ x) ⬝ᵥ x = ∑ j, ∑ i, X i j * (x i * x j) := by
  rw [dotProduct_comm, dot_mulVec_eq_sum_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma integral_quadratic_terms (X : Matrix ι ι ℝ) (u : GaussianSpace ι) :
    ∀ i j, Integrable (fun x : GaussianSpace ι ↦ X i j * ((perp u x) i * (perp u x) j)) (standardGaussian ι) := by
  classical
  intro i j
  have h := (projected_coord_memLp u i).integrable_mul (projected_coord_memLp u j)
    (p := 2) (q := 2)
  have h' : Integrable (fun x : GaussianSpace ι ↦ (perp u x) i * (perp u x) j) (standardGaussian ι) := h
  exact h'.const_mul _

lemma integrable_projected_quadratic (X : Matrix ι ι ℝ) (u : GaussianSpace ι) :
    Integrable (fun x : GaussianSpace ι ↦ (X *ᵥ ofLp (perp u x)) ⬝ᵥ ofLp (perp u x)) (standardGaussian ι) := by
  simp_rw [quadratic_sum]
  exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦
    integral_quadratic_terms X u i j

lemma projected_quadratic_mean (X : Matrix ι ι ℝ) (u : GaussianSpace ι) (hu : ⟪u, u⟫_ℝ = 1) :
    ∫ x : GaussianSpace ι, (X *ᵥ ofLp (perp u x)) ⬝ᵥ ofLp (perp u x) ∂(standardGaussian ι) =
      X.trace - (X *ᵥ ofLp u) ⬝ᵥ ofLp u := by
  classical
  have he (i j : ι) : (∫ x : GaussianSpace ι, (perp u x) i * (perp u x) j ∂(standardGaussian ι)) =
      (if i = j then 1 else 0) - u i * u j := by
    have hi := orthonormal_iff_ite.mp (EuclideanSpace.basisFun ι ℝ).orthonormal i j
    have hs := projected_second u (EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ j) hu
    rw [hi] at hs
    simpa only [EuclideanSpace.basisFun_inner] using hs
  simp_rw [quadratic_sum, integral_finsetSum _ (fun j _ ↦
    integrable_finsetSum _ fun i _ ↦ integral_quadratic_terms X u i j),
    integral_finsetSum _ (fun i _ ↦ integral_quadratic_terms X u i _), integral_const_mul, he,
    mul_sub, Finset.sum_sub_distrib]
  simp [Matrix.trace, Matrix.diag_apply, mul_ite]

lemma measurable_pointwise (X : Matrix ι ι ℝ) (u : ι → ℝ) :
    Measurable (fun g ↦ pointwise X u g) := by
  simp only [pointwise, Matrix.mulVec, dotProduct]
  fun_prop

lemma integrable_pointwise {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (X : Matrix ι ι ℝ) (hX : X.PosSemidef) (u : ι → ℝ) :
    Integrable (fun g ↦ pointwise X u g) μ := by
  refine integrable_of_bound (measurable_pointwise X u) ((X *ᵥ u) ⬝ᵥ u) fun g ↦ ?_
  rw [abs_of_nonneg (pointwise_bounds X hX u g).1]
  exact (pointwise_bounds X hX u g).2

lemma pointwise_trial (X : Matrix ι ι ℝ) (hX : X.PosSemidef) (u g : ι → ℝ) (t : ℝ) :
    pointwise X u g ≤ (X *ᵥ (u - t • g)) ⬝ᵥ (u - t • g) + t^2 := by
  have hq : 0 ≤ (X *ᵥ g) ⬝ᵥ g := by
    simpa [dotProduct_comm] using hX.dotProduct_mulVec_nonneg g
  have hq1 : 0 < 1 + (X *ᵥ g) ⬝ᵥ g := by linarith
  rw [completion X hX.1 u g hq1.ne' t]
  exact le_add_of_nonneg_right (mul_nonneg hq1.le (sq_nonneg _))

lemma pointwise_smul_add_lower (X Y : Matrix ι ι ℝ) (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (u g : ι → ℝ) :
    c * pointwise X u g ≤ pointwise (c • X + Y) u g := by
  let Z := c • X + Y
  have hZ : Z.PosSemidef := (hX.smul hc).add hY
  have hq : 0 ≤ (Z *ᵥ g) ⬝ᵥ g := by
    simpa [dotProduct_comm] using hZ.dotProduct_mulVec_nonneg g
  have hq1 : 0 < 1 + (Z *ᵥ g) ⬝ᵥ g := by linarith
  let t := ((Z *ᵥ u) ⬝ᵥ g) / (1 + (Z *ᵥ g) ⬝ᵥ g)
  have hz := completion Z hZ.1 u g hq1.ne' t
  change _ = pointwise Z u g + (1 + (Z *ᵥ g) ⬝ᵥ g) * (t - t)^2 at hz
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hz
  have hx := mul_le_mul_of_nonneg_left (pointwise_trial X hX u g t) hc
  have hy : 0 ≤ (Y *ᵥ (u - t • g)) ⬝ᵥ (u - t • g) := by
    simpa [dotProduct_comm] using hY.dotProduct_mulVec_nonneg (u - t • g)
  rw [show pointwise (c • X + Y) u g = pointwise Z u g from rfl, ← hz]
  simp only [Z, Matrix.add_mulVec, Matrix.smul_mulVec, add_dotProduct, smul_dotProduct,
    smul_eq_mul]
  nlinarith only [hx, hy, mul_nonneg (sub_nonneg.mpr hc') (sq_nonneg t)]

lemma rank_one_posSemidef (u : ι → ℝ) : (vecMulVec u u).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star u

lemma pointwise_rank_one (u g : ι → ℝ) (hu : u ⬝ᵥ u = 1) :
    pointwise (vecMulVec u u) u g = 1 / (1 + (u ⬝ᵥ g)^2) := by
  simp only [pointwise, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_dotProduct,
    hu, smul_eq_mul, one_mul, ← pow_two]
  have hd : 1 + (u ⬝ᵥ g)^2 ≠ 0 := by positivity
  field_simp
  ring

private noncomputable def weight (k : ℕ) (z : ℝ) : ℝ :=
  z^k / (1 + z^2)^2

private lemma abs_weight (k : ℕ) (hk : k ≤ 2) (z : ℝ) :
    |weight k z| ≤ 1 := by
  have hd : 0 < (1 + z^2)^2 := by positivity
  rw [weight, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul, abs_pow]
  have h0 : 1 ≤ 1 + z^2 := by linarith [sq_nonneg z]
  have hx : |z| ≤ 1 + z^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (z + 1/2), sq_nonneg (z - 1/2)]
  have hh : 1 + z^2 ≤ (1 + z^2)^2 := by nlinarith [sq_nonneg (z^2)]
  have hz : |z|^2 = z^2 := sq_abs z
  interval_cases k <;> simp only [pow_zero, pow_one, hz] <;> linarith

private lemma integrable_weight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun w ↦ weight k (Z w)) μ :=
  integrable_of_bound (by unfold weight; fun_prop) 1 fun w ↦ abs_weight k hk (Z w)

private lemma weight_inequality :
    (∫ z, weight 2 z ∂scalarGaussian) ≤ ∫ z, weight 0 z ∂scalarGaussian := by
  have h0 : Integrable (weight 0) scalarGaussian := integrable_weight (μ := scalarGaussian) measurable_id 0 (by decide)
  have h2 : Integrable (weight 2) scalarGaussian := integrable_weight (μ := scalarGaussian) measurable_id 2 (by decide)
  have hsq : Integrable (fun z : ℝ ↦ z^2) scalarGaussian :=
    (memLp_two_iff_integrable_sq (by fun_prop)).1 IsGaussian.memLp_two_id
  have hleft : Integrable (fun z : ℝ ↦ (1-z^2)/4) scalarGaussian :=
    (integrable_const 1 |>.sub hsq).div_const 4
  have hle : ∀ z : ℝ, (1-z^2)/4 ≤ weight 0 z - weight 2 z := by
    intro z
    simpa [weight, sub_div] using coefficient_pointwise z
  have hmono : (∫ z : ℝ, (1-z^2)/4 ∂scalarGaussian) ≤ ∫ z, weight 0 z - weight 2 z ∂scalarGaussian :=
    integral_mono hleft (h0.sub h2) hle
  have hl : (∫ z : ℝ, (1-z^2)/4 ∂scalarGaussian) = 0 := by
    rw [integral_div, integral_sub (integrable_const 1) hsq, second_moment]
    simp
  rw [hl, integral_sub h0 h2] at hmono
  exact sub_nonneg.mp hmono

private lemma weight_integral (u : GaussianSpace ι) (hu : ⟪u, u⟫_ℝ = 1) (f : ℝ → ℝ)
    (hf : Measurable f) :
    (∫ x : GaussianSpace ι, f (⟪u, x⟫_ℝ) ∂(standardGaussian ι)) = ∫ z, f z ∂scalarGaussian := by
  have hl : (standardGaussian ι).map (innerSL ℝ u) = scalarGaussian := projection_law u hu
  rw [← hl, integral_map ((innerSL ℝ u).measurable.aemeasurable)
    hf.aestronglyMeasurable]
  rfl

private lemma trial_algebra (X : Matrix ι ι ℝ) (hX : X.IsHermitian) (u g h : ι → ℝ)
    (z : ℝ) (hh : h = g - z • u) :
    let t := z / (1 + z^2)
    (X *ᵥ (u - t • g)) ⬝ᵥ (u - t • g) + t^2 =
      ((X *ᵥ u) ⬝ᵥ u) * weight 0 z - 2 * (weight 1 z * ((X *ᵥ u) ⬝ᵥ h)) +
      weight 2 z + weight 2 z * ((X *ᵥ h) ⬝ᵥ h) := by
  dsimp
  have hd : 1 + z^2 ≠ 0 := by positivity
  have hv : u - (z / (1 + z^2)) • g = (1 / (1 + z^2)) • (u - z • h) := by
    subst h
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [hv]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, smul_dotProduct, dotProduct_smul,
    dotProduct_sub, sub_dotProduct, smul_eq_mul, weight, pow_zero, pow_one]
  rw [mulVec_dotProduct_comm X hX u h]
  field_simp
  ring

noncomputable def expected (X : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  ∫ g : ι → ℝ, pointwise X u g ∂(productGaussian ι)

noncomputable def gaussianValue : ℝ := ∫ z : ℝ, 1 / (1 + z^2) ∂scalarGaussian

private lemma expected_euclidean (X : Matrix ι ι ℝ) (u : GaussianSpace ι) :
    expected X (ofLp u) = ∫ g : GaussianSpace ι, pointwise X (ofLp u) (ofLp g) ∂(standardGaussian ι) := by
  have hl : (productGaussian ι).map (toLp 2) = standardGaussian ι := map_pi_eq_stdGaussian
  rw [← hl, integral_map (by fun_prop) (by
    exact ((measurable_pointwise X (ofLp u)).comp (by fun_prop)).aestronglyMeasurable)]
  rfl

private lemma expected_rank_one (u : ι → ℝ) (hu : u ⬝ᵥ u = 1) :
    expected (vecMulVec u u) u = gaussianValue := by
  let v : GaussianSpace ι := toLp 2 u
  have hv : ⟪v, v⟫_ℝ = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hu
  rw [show expected (vecMulVec u u) u = expected (vecMulVec u u) (ofLp v) from rfl,
    expected_euclidean]
  change (∫ g : GaussianSpace ι, pointwise (vecMulVec u u) u (ofLp g) ∂(standardGaussian ι)) = _
  have hinner (x : GaussianSpace ι) : ⟪v, x⟫_ℝ = u ⬝ᵥ ofLp x := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using dotProduct_comm (ofLp x) u
  simp_rw [pointwise_rank_one _ _ hu, ← hinner]
  exact weight_integral v hv (fun z ↦ 1 / (1 + z^2)) (by fun_prop)

lemma expected_upper (X : Matrix ι ι ℝ) (hX : X.PosSemidef) (htr : X.trace = 1)
    (u : ι → ℝ) (hu : u ⬝ᵥ u = 1) : expected X u ≤ gaussianValue := by
  let v : GaussianSpace ι := toLp 2 u
  have hv : ⟪v, v⟫_ℝ = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hu
  let Z (g : GaussianSpace ι) := ⟪v, g⟫_ℝ
  let H (g : GaussianSpace ι) := perp v g
  let a := (X *ᵥ u) ⬝ᵥ u
  let b (h : GaussianSpace ι) := (X *ᵥ u) ⬝ᵥ ofLp h
  let q (h : GaussianSpace ι) := (X *ᵥ ofLp h) ⬝ᵥ ofLp h
  let W (k : ℕ) (g : GaussianSpace ι) := weight k (Z g)
  have mZ : Measurable Z := by unfold Z; fun_prop
  have mb : Measurable b := by unfold b; simp only [dotProduct]; fun_prop
  have mq : Measurable q := by unfold q; simp only [Matrix.mulVec, dotProduct]; fun_prop
  have mW (k : ℕ) : Measurable (weight k) := by unfold weight; fun_prop
  have wi (k : ℕ) (hk : k ≤ 2) : Integrable (W k) (standardGaussian ι) := integrable_weight mZ k hk
  have hi : IndepFun Z H (standardGaussian ι) := projection_independent v hv
  have hi_b : IndepFun (W 1) (fun g ↦ b (H g)) (standardGaussian ι) := hi.comp (mW 1) mb
  have hi_q : IndepFun (W 2) (fun g ↦ q (H g)) (standardGaussian ι) := hi.comp (mW 2) mq
  have hb : Integrable (fun g ↦ b (H g)) (standardGaussian ι) := integrable_mixed X v
  have hq : Integrable (fun g ↦ q (H g)) (standardGaussian ι) := integrable_projected_quadratic X v
  have hb0 : (∫ g, b (H g) ∂(standardGaussian ι)) = 0 := mixed_mean X v
  have hq1 : (∫ g, q (H g) ∂(standardGaussian ι)) = 1 - a := by
    simpa [q, H, a, v, htr] using projected_quadratic_mean X v hv
  have ha : 0 ≤ 1 - a := by
    rw [← hq1]
    apply integral_nonneg
    intro g
    simpa [q, dotProduct_comm] using hX.dotProduct_mulVec_nonneg (ofLp (H g))
  have hb' : Integrable (fun g ↦ W 1 g * b (H g)) (standardGaussian ι) :=
    hi_b.integrable_mul (wi 1 (by decide)) hb
  have hq' : Integrable (fun g ↦ W 2 g * q (H g)) (standardGaussian ι) :=
    hi_q.integrable_mul (wi 2 (by decide)) hq
  have he_b : (∫ g, W 1 g * b (H g) ∂(standardGaussian ι)) = 0 := by
    have he := hi_b.integral_mul_eq_mul_integral (wi 1 (by decide)).aestronglyMeasurable
      hb.aestronglyMeasurable
    simpa only [Pi.mul_apply, hb0, mul_zero] using he
  have he_q : (∫ g, W 2 g * q (H g) ∂(standardGaussian ι)) = (∫ g, W 2 g ∂(standardGaussian ι)) * (1 - a) := by
    have he := hi_q.integral_mul_eq_mul_integral (wi 2 (by decide)).aestronglyMeasurable
      hq.aestronglyMeasurable
    simpa only [Pi.mul_apply, hq1] using he
  have heq (k : ℕ) : (∫ x, W k x ∂(standardGaussian ι)) = ∫ z, weight k z ∂scalarGaussian :=
    weight_integral v hv _ (mW k)
  change expected X (ofLp v) ≤ _
  rw [expected_euclidean]
  have hplain : Integrable (fun g : GaussianSpace ι ↦ pointwise X u (ofLp g)) (standardGaussian ι) := by
    refine integrable_of_bound ((measurable_pointwise X u).comp (by fun_prop)) a fun g ↦ ?_
    rw [abs_of_nonneg (pointwise_bounds X hX u (ofLp g)).1]
    exact (pointwise_bounds X hX u (ofLp g)).2
  have happ : ∀ g : GaussianSpace ι, pointwise X u (ofLp g) ≤
      a * W 0 g - 2 * (W 1 g * b (H g)) + W 2 g + W 2 g * q (H g) := by
    intro g
    have ht := pointwise_trial X hX u (ofLp g) (Z g / (1 + (Z g)^2))
    rw [trial_algebra X hX.1 u (ofLp g) (ofLp (H g)) (Z g) (by
      simp [H, perp_apply, Z, v])] at ht
    exact ht
  have hA := (wi 0 (by decide)).const_mul a
  have hB := hb'.const_mul 2
  have hC := wi 2 (by decide)
  have hint : (∫ g : GaussianSpace ι, pointwise X u (ofLp g) ∂(standardGaussian ι)) ≤
      ∫ g, a * W 0 g - 2 * (W 1 g * b (H g)) + W 2 g + W 2 g * q (H g) ∂(standardGaussian ι) :=
    integral_mono hplain (((hA.sub hB).add hC).add hq') happ
  have hsplit := integral_add ((hA.sub hB).add hC) hq'
  have habc := integral_add (hA.sub hB) hC
  simp only [Pi.add_apply, Pi.sub_apply] at hsplit
  simp only [Pi.sub_apply] at habc
  rw [hsplit, habc,
    integral_sub hA hB, integral_const_mul, integral_const_mul, he_b, he_q, heq 0, heq 2,
    mul_zero, sub_zero] at hint
  have hs : (∫ z, weight 0 z ∂scalarGaussian) + (∫ z, weight 2 z ∂scalarGaussian) = gaussianValue := by
    have h0 : Integrable (weight 0) scalarGaussian := integrable_weight (μ := scalarGaussian) measurable_id 0 (by decide)
    have h2 : Integrable (weight 2) scalarGaussian := integrable_weight (μ := scalarGaussian) measurable_id 2 (by decide)
    rw [← integral_add h0 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hp : 1 + z^2 ≠ 0 := by positivity
    unfold weight
    field_simp
  rw [← hs]
  nlinarith only [hint, mul_nonneg ha (sub_nonneg.mpr weight_inequality)]

private lemma expected_nonneg (X : Matrix ι ι ℝ) (hx : X.PosSemidef) (u : ι → ℝ) :
    0 ≤ expected X u := integral_nonneg fun g ↦ (pointwise_bounds X hx u g).1

private lemma expected_smul_add_lower (X Y : Matrix ι ι ℝ)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (u : ι → ℝ) :
    c * expected X u ≤ expected (c • X + Y) u := by
  unfold expected
  rw [← integral_const_mul]
  exact integral_mono ((integrable_pointwise X hx u).const_mul c)
    (integrable_pointwise (c • X + Y) ((hx.smul hc).add hy) u)
    (fun g ↦ pointwise_smul_add_lower X Y hx hy c hc hc' u g)

lemma expected_sup [DecidableEq ι] (u : ι → ℝ) (hu : u ⬝ᵥ u = 1) :
    sSup {v : ℝ | ∃ X : Matrix ι ι ℝ, X.PosDef ∧ X.trace = 1 ∧ v = expected X u} =
      gaussianValue := by
  let S := {v : ℝ | ∃ X : Matrix ι ι ℝ, X.PosDef ∧ X.trace = 1 ∧ v = expected X u}
  let K : Matrix ι ι ℝ := vecMulVec u u
  have hK : K.PosSemidef := rank_one_posSemidef u
  have hKt : K.trace = 1 := by simpa [K, Matrix.trace_vecMulVec] using hu
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    by_contra! hc
    have hzero : Fintype.card ι = 0 := by exact_mod_cast (le_antisymm hc (by positivity))
    have := Fintype.card_eq_zero_iff.mp hzero
    simp [dotProduct] at hu
  let I : Matrix ι ι ℝ := (1 / (Fintype.card ι : ℝ)) • 1
  have hI : I.PosDef := (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef).smul
    (by exact one_div_pos.mpr hcard)
  have hIt : I.trace = 1 := by
    simp [I, Matrix.trace_smul, Matrix.trace_one, hcard.ne']
  have huS : ∀ v ∈ S, v ≤ gaussianValue := by
    rintro v ⟨X, hX, ht, rfl⟩
    exact expected_upper X hX.posSemidef ht u hu
  have hb : BddAbove S := ⟨gaussianValue, huS⟩
  have hmI : expected I u ∈ S := ⟨I, hI, hIt, rfl⟩
  have hn : S.Nonempty := ⟨expected I u, hmI⟩
  refine le_antisymm (csSup_le hn huS) ?_
  have hs0 : 0 ≤ sSup S := (expected_nonneg I hI.posSemidef u).trans (le_csSup hb hmI)
  have happrox (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      (1 - t) * gaussianValue ≤ sSup S := by
    let X : Matrix ι ι ℝ := (1 - t) • K + t • I
    have hx : X.PosDef := Matrix.PosDef.posSemidef_add
      (hK.smul (sub_nonneg.mpr ht')) (hI.smul ht)
    have hxt : X.trace = 1 := by
      simp [X, Matrix.trace_add, Matrix.trace_smul, hKt, hIt]
    rw [← expected_rank_one u hu]
    exact (expected_smul_add_lower K (t • I) hK (hI.smul ht).posSemidef
      (1 - t) (by linarith) (by linarith) u).trans (le_csSup hb ⟨X, hx, hxt, rfl⟩)
  by_contra! hf
  let t := (gaussianValue - sSup S) / (2 * (gaussianValue + 1))
  have hv : 0 < gaussianValue := hs0.trans_lt hf
  have hden : 0 < 2 * (gaussianValue + 1) := by positivity
  have ht : 0 < t := div_pos (sub_pos.mpr hf) hden
  have ht' : t ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hin := happrox t ht ht'
  have he : t * (2 * (gaussianValue + 1)) = gaussianValue - sSup S :=
    (div_mul_cancel₀ _ hden.ne')
  nlinarith only [hin, he, ht, hf]

end GaussianQuadratic

private lemma GaussianQuadratic.objective_eq {n : ℕ} (u : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosSemidef) :
    OMA.S_mo_481920.objective u X = GaussianQuadratic.expected X u := by
  let a := (X *ᵥ u) ⬝ᵥ u
  let f (g : Fin n → ℝ) := ((X *ᵥ u) ⬝ᵥ g)^2 / (1 + (X *ᵥ g) ⬝ᵥ g)
  let ρ := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  have hf : Integrable f ρ := by
    have he : f = fun g ↦ a - GaussianQuadratic.pointwise X u g := by
      funext g
      unfold a f GaussianQuadratic.pointwise
      ring
    rw [he]
    exact (integrable_const a).sub (GaussianQuadratic.integrable_pointwise X hX u)
  change a - (∫ g, f g ∂ρ) = ∫ g, a - f g ∂ρ
  rw [integral_sub (integrable_const a) hf]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_481920.main := by
  intro n u hu
  have hset :
      {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
        X.PosDef ∧ X.trace = 1 ∧ v = OMA.S_mo_481920.objective u X} =
      {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
        X.PosDef ∧ X.trace = 1 ∧ v = GaussianQuadratic.expected X u} := by
    ext v
    constructor
    · rintro ⟨X, hX, ht, hv⟩
      exact ⟨X, hX, ht, hv.trans (GaussianQuadratic.objective_eq u X hX.posSemidef)⟩
    · rintro ⟨X, hX, ht, hv⟩
      exact ⟨X, hX, ht, hv.trans (GaussianQuadratic.objective_eq u X hX.posSemidef).symm⟩
  rw [hset]
  exact GaussianQuadratic.expected_sup u hu
