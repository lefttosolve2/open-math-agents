import OMAStatements.S_mo_394010
import Mathlib.Analysis.CStarAlgebra.Unitary.Maps
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace OMA.S_mo_394010

open MeasureTheory ProbabilityTheory
open scoped ENNReal

local instance complexGaussianProbability : IsProbabilityMeasure complexGaussian := by
  unfold complexGaussian
  exact Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable

local instance gaussianVectorsProbability (n : ℕ) :
    IsProbabilityMeasure (gaussianVectors n) := by
  unfold gaussianVectors
  infer_instance

theorem mehta_zero_verified (n : ℕ) : mehta n 0 = 1 := by
  simp [mehta]

theorem mehta_subsingleton_verified (n : ℕ) (γ : ℝ) (hn : n ≤ 1) : mehta n γ = 1 := by
  have : IsEmpty (Pair n) := ⟨fun p => by
    have h₁ := p.val.1.isLt
    have h₂ := p.val.2.isLt
    have hp := p.property
    omega⟩
  simp [mehta]

noncomputable def planarGaussianDensity (z : ℂ) : ℝ :=
  Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)

theorem planarGaussianDensity_nonneg (z : ℂ) : 0 ≤ planarGaussianDensity z := by
  unfold planarGaussianDensity
  positivity

theorem measurable_planarGaussianDensity : Measurable planarGaussianDensity := by
  unfold planarGaussianDensity
  fun_prop

private theorem gaussianPDFReal_half_variance (x : ℝ) :
    gaussianPDFReal 0 (1 / 2) x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
  rw [gaussianPDFReal_def]
  have h : ((↑(1 / 2 : NNReal)) : ℝ) = 1 / 2 := by norm_num
  simp only [h, sub_zero]
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one]

private theorem gaussianPDF_product (z : ℂ) :
    gaussianPDF 0 (1 / 2) z.re * gaussianPDF 0 (1 / 2) z.im =
      ENNReal.ofReal (planarGaussianDensity z) := by
  simp only [gaussianPDF, gaussianPDFReal_half_variance]
  rw [← ENNReal.ofReal_mul (by positivity), planarGaussianDensity,
    Complex.sq_norm, Complex.normSq_apply]
  congr 1
  calc
    _ = ((Real.sqrt Real.pi)⁻¹ ^ 2) * Real.exp (-z.re ^ 2 + -z.im ^ 2) := by
      rw [Real.exp_add]
      ring
    _ = _ := by
      rw [inv_pow, Real.sq_sqrt Real.pi_pos.le]
      congr 2
      ring

theorem complexGaussian_eq_withDensity :
    complexGaussian = volume.withDensity (fun z => ENNReal.ofReal (planarGaussianDensity z)) := by
  let e := Complex.measurableEquivRealProd.symm
  change Measure.map e ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))) = _
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 / 2 : NNReal) ≠ 0),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    ← Measure.volume_eq_prod,
    ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
      e.measurableEmbedding]
  apply lintegral_congr
  intro z
  exact gaussianPDF_product (e z)

theorem complexGaussian_radialMoment (t : ℝ) (ht : -1 < t) :
    (∫ z : ℂ, ‖z‖ ^ (2 * t) ∂complexGaussian) = Real.Gamma (t + 1) := by
  rw [complexGaussian_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      measurable_planarGaussianDensity.ennreal_ofReal (by simp)]
  simp_rw [ENNReal.toReal_ofReal (planarGaussianDensity_nonneg _), smul_eq_mul]
  have h (z : ℂ) : planarGaussianDensity z * ‖z‖ ^ (2 * t) =
      Real.pi⁻¹ * (‖z‖ ^ (2 * t) * Real.exp (-‖z‖ ^ (2 : ℝ))) := by
    rw [planarGaussianDensity, Real.rpow_two]
    ring
  simp_rw [h]
  rw [integral_const_mul, Complex.integral_rpow_mul_exp_neg_rpow
    (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (-2 : ℝ) < 2 * t)]
  have harg : (2 * t + 2) / 2 = t + 1 := by ring
  rw [harg]
  field_simp [Real.pi_ne_zero]


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Complex
open scoped ComplexConjugate ENNReal

theorem integrable_complexGaussian_radial (t : ℝ) (ht : -1 < t) :
    Integrable (fun z : ℂ => ‖z‖ ^ (2 * t)) complexGaussian := by
  by_contra hn
  have h := complexGaussian_radialMoment t ht
  rw [integral_undef hn] at h
  exact (Real.Gamma_pos_of_pos (by linarith : 0 < t + 1)).ne' h.symm

theorem integrable_complexGaussian_monomial (a b : ℕ) :
    Integrable (fun z : ℂ => z ^ a * conj z ^ b) complexGaussian := by
  have ht : -1 < ((a : ℝ) + b) / 2 := by
    have : 0 ≤ ((a : ℝ) + b) / 2 := by positivity
    linarith
  apply Integrable.mono' (integrable_complexGaussian_radial _ ht)
  · exact (by fun_prop : Continuous (fun z : ℂ => z ^ a * conj z ^ b)).aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj,
      show 2 * (((a : ℝ) + b) / 2) = (a : ℝ) + b by ring,
      ← Nat.cast_add, Real.rpow_natCast, pow_add]

theorem complexGaussian_integral_comp_isometry
    (e : ℂ ≃ₗᵢ[ℝ] ℂ) (g : ℂ → ℂ) :
    (∫ z, g (e z) ∂complexGaussian) = ∫ z, g z ∂complexGaussian := by
  rw [complexGaussian_eq_withDensity]
  rw [integral_withDensity_eq_integral_toReal_smul
    measurable_planarGaussianDensity.ennreal_ofReal (by simp)]
  rw [integral_withDensity_eq_integral_toReal_smul
    measurable_planarGaussianDensity.ennreal_ofReal (by simp)]
  simp_rw [ENNReal.toReal_ofReal (planarGaussianDensity_nonneg _)]
  have he := e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun z => planarGaussianDensity z • g z)
  simpa [planarGaussianDensity, LinearIsometryEquiv.norm_map] using he

private theorem complexGaussian_monomial_diag (a : ℕ) :
    (∫ z : ℂ, z ^ a * conj z ^ a ∂complexGaussian) = (a.factorial : ℂ) := by
  simp_rw [← mul_pow, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [integral_complex_ofReal]
  simp_rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [complexGaussian_radialMoment (a : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) a]), Real.Gamma_nat_eq_factorial,
    Complex.ofReal_natCast]

private theorem complexGaussian_monomial_of_gt (a b : ℕ) (hab : b < a) :
    (∫ z : ℂ, z ^ a * conj z ^ b ∂complexGaussian) = 0 := by
  let d := a - b
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  let θ : ℝ := Real.pi / d
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu_conj : u * conj u = 1 := by simp [Complex.mul_conj', hu]
  have hud : u ^ d = -1 := by
    rw [show u = Complex.exp ((θ : ℂ) * Complex.I) from rfl, ← Complex.exp_nat_mul]
    have hθ : ((θ : ℂ) : ℂ) = (Real.pi : ℂ) / (d : ℂ) := by
      simp [θ]
    rw [hθ, show (d : ℂ) * ((Real.pi : ℂ) / (d : ℂ) * I) = (Real.pi : ℂ) * I by
      field_simp, Complex.exp_pi_mul_I]
  let U : unitary ℂ := ⟨u, by
    exact Unitary.mem_iff_self_mul_star.mpr hu_conj⟩
  let e := Unitary.mulLeft ℝ ℂ U
  have hs (z : ℂ) : (e z) ^ a * conj (e z) ^ b = -(z ^ a * conj z ^ b) := by
    change (u * z) ^ a * conj (u * z) ^ b = _
    have ha : a = d + b := by omega
    have hfactor : u ^ a * conj u ^ b = -1 := by
      calc
        _ = u ^ d * (u * conj u) ^ b := by
          conv_lhs => rw [ha, pow_add, mul_assoc, ← mul_pow]
        _ = _ := by rw [hud, hu_conj, one_pow, mul_one]
    rw [map_mul, mul_pow, mul_pow, mul_mul_mul_comm, hfactor, neg_one_mul]
  have h := complexGaussian_integral_comp_isometry e (fun z => z ^ a * conj z ^ b)
  simp only [hs, integral_neg] at h
  linear_combination -(1 / 2 : ℂ) * h

theorem complexGaussian_monomial (a b : ℕ) :
    (∫ z : ℂ, z ^ a * conj z ^ b ∂complexGaussian) =
      if a = b then (a.factorial : ℂ) else 0 := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg h.ne]
    have hc := congrArg conj (complexGaussian_monomial_of_gt b a h)
    rw [← integral_conj, map_zero] at hc
    simpa [mul_comm] using hc
  · simp [complexGaussian_monomial_diag]
  · rw [if_neg h.ne']
    exact complexGaussian_monomial_of_gt a b h


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Complex
open scoped BigOperators ComplexConjugate

local instance : IsProbabilityMeasure complexGaussian :=
  Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable

theorem integrable_gaussianVectors_monomial {n : ℕ} (a b : Fin n × Fin 2 → ℕ) :
    Integrable (fun z : Vectors n => ∏ i, ∏ j, z i j ^ a (i, j) * conj (z i j) ^ b (i, j))
      (gaussianVectors n) := by
  unfold gaussianVectors
  exact Integrable.fintype_prod (fun i => Integrable.fintype_prod
    (fun j => integrable_complexGaussian_monomial (a (i, j)) (b (i, j))))

theorem gaussianVectors_monomial {n : ℕ} (a b : Fin n × Fin 2 → ℕ) :
    (∫ z : Vectors n, (∏ i, ∏ j, z i j ^ a (i, j) * conj (z i j) ^ b (i, j))
        ∂(gaussianVectors n)) =
      if a = b then ∏ ij : Fin n × Fin 2, ((a ij).factorial : ℂ) else 0 := by
  classical
  unfold gaussianVectors
  rw [integral_fintype_prod_eq_prod (fun i (v : Fin 2 → ℂ) =>
    ∏ j, v j ^ a (i, j) * conj (v j) ^ b (i, j))]
  have hi (i : Fin n) :
      (∫ v : Fin 2 → ℂ, (∏ j, v j ^ a (i, j) * conj (v j) ^ b (i, j))
        ∂(Measure.pi (fun _ => complexGaussian))) =
      ∏ j, if a (i, j) = b (i, j) then ((a (i, j)).factorial : ℂ) else 0 := by
    rw [integral_fintype_prod_eq_prod (fun j (z : ℂ) =>
      z ^ a (i, j) * conj z ^ b (i, j))]
    simp_rw [complexGaussian_monomial]
  simp_rw [hi, ← Finset.univ_product_univ, Finset.prod_product]
  by_cases h : a = b
  · simp [h]
  · obtain ⟨⟨i, j⟩, hij⟩ : ∃ ij, a ij ≠ b ij := by
      by_contra! h'
      exact h (funext h')
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact if_neg hij


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Complex
open scoped BigOperators ComplexConjugate

private abbrev Exponents (n : ℕ) := (Fin n × Fin 2) →₀ ℕ

private noncomputable def term {n : ℕ} (p : MvPolynomial (Fin n × Fin 2) ℤ)
    (a : Exponents n) (z : Vectors n) : ℂ :=
  ((p.coeff a : ℤ) : ℂ) * ∏ i, ∏ j, z i j ^ a (i, j)

private theorem eval_eq_sum {n : ℕ} (p : MvPolynomial (Fin n × Fin 2) ℤ) (z : Vectors n) :
    p.eval₂ (Int.castRingHom ℂ) (fun ij => z ij.1 ij.2) = ∑ a ∈ p.support, term p a z := by
  rw [MvPolynomial.eval₂_eq']
  simp only [term, Int.coe_castRingHom, ← Finset.univ_product_univ, Finset.prod_product]

private theorem term_mul_conj {n : ℕ} (p : MvPolynomial (Fin n × Fin 2) ℤ)
    (a b : Exponents n) (z : Vectors n) :
    term p a z * conj (term p b z) =
      (((p.coeff a : ℤ) : ℂ) * ((p.coeff b : ℤ) : ℂ)) *
        (∏ i, ∏ j, z i j ^ a (i, j) * conj (z i j) ^ b (i, j)) := by
  simp only [term, map_mul, map_intCast, map_prod, map_pow]
  rw [mul_mul_mul_comm]
  simp only [Finset.prod_mul_distrib]

private theorem integrable_term_mul_conj {n : ℕ} (p : MvPolynomial (Fin n × Fin 2) ℤ)
    (a b : Exponents n) :
    Integrable (fun z => term p a z * conj (term p b z)) (gaussianVectors n) := by
  simp_rw [term_mul_conj]
  exact (integrable_gaussianVectors_monomial a b).const_mul _

theorem integrable_gaussianVectors_polynomial_sq_norm {n : ℕ}
    (p : MvPolynomial (Fin n × Fin 2) ℤ) :
    Integrable (fun z : Vectors n => ‖p.eval₂ (Int.castRingHom ℂ)
      (fun ij => z ij.1 ij.2)‖ ^ 2) (gaussianVectors n) := by
  have hC : Integrable (fun z : Vectors n =>
    let q := p.eval₂ (Int.castRingHom ℂ) (fun ij => z ij.1 ij.2)
    q * conj q) (gaussianVectors n) := by
    simp only [eval_eq_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ =>
      integrable_term_mul_conj p b a))
  convert hC.norm using 1
  funext z
  dsimp
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]

theorem gaussianVectors_polynomial_sq_norm {n : ℕ} (p : MvPolynomial (Fin n × Fin 2) ℤ) :
    (∫ z : Vectors n,
      ((‖p.eval₂ (Int.castRingHom ℂ) (fun ij => z ij.1 ij.2)‖ ^ 2 : ℝ) : ℂ)
      ∂(gaussianVectors n)) =
      ∑ a ∈ p.support, ((p.coeff a : ℤ) : ℂ) ^ 2 * ∏ ij : Fin n × Fin 2, ((a ij).factorial : ℂ) := by
  classical
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', eval_eq_sum, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun a _ =>
    integrable_finsetSum _ (fun b _ => integrable_term_mul_conj p a b))]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_finsetSum _ (fun b _ => integrable_term_mul_conj p a b)]
  simp_rw [term_mul_conj, integral_const_mul, gaussianVectors_monomial]
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp [pow_two]
  · intro b _ hba
    have hab : (a : Fin n × Fin 2 → ℕ) ≠ (b : Fin n × Fin 2 → ℕ) :=
      fun h => hba (Finsupp.ext (fun i => congrFun h.symm i))
    simp [hab]


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Complex
open scoped BigOperators ENNReal

private theorem eval_weighted_determinantProduct {n : ℕ} (e : Pair n → ℕ) (z : Vectors n) :
    (determinantProduct e).eval₂ (Int.castRingHom ℂ)
      (fun ij => z ij.1 ij.2) = ∏ p : Pair n, determinant z p ^ e p := by
  change MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun ij : Fin n × Fin 2 => z ij.1 ij.2) _ = _
  simp only [determinantProduct, map_prod, map_pow, map_sub, map_mul,
    MvPolynomial.eval₂Hom_X', determinant]

theorem mehta_mixed_moment {n : ℕ} (e : Pair n → ℕ) :
    (∫⁻ a : Vectors n, ENNReal.ofReal (∏ p : Pair n, ‖determinant a p‖ ^ (2 * (e p : ℝ)))
        ∂gaussianVectors n) = (gaussianMoment e : ℝ≥0∞) := by
  let P := determinantProduct e
  let F (z : Vectors n) := ‖P.eval₂ (Int.castRingHom ℂ) (fun ij => z ij.1 ij.2)‖ ^ 2
  have hF (z : Vectors n) : F z = ∏ p : Pair n, ‖determinant z p‖ ^ (2 * (e p : ℝ)) := by
    simp only [F, P, eval_weighted_determinantProduct, norm_prod, norm_pow, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p _
    rw [Real.rpow_mul (norm_nonneg _) _ _, Real.rpow_two, Real.rpow_natCast,
      ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hnonneg : ∀ᵐ z ∂(gaussianVectors n), 0 ≤ F z :=
    Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  have hInt := integrable_gaussianVectors_polynomial_sq_norm P
  have hC := gaussianVectors_polynomial_sq_norm P
  have hReal : (∫ z, F z ∂(gaussianVectors n)) =
      (gaussianMoment e : ℝ) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    change (∫ z : Vectors n, (F z : ℂ) ∂(gaussianVectors n)) = _
    rw [hC]
    simp only [gaussianMoment, Complex.ofReal_natCast]
    push_cast
    change _ = ∑ a ∈ P.support, (↑((P.coeff a).natAbs) : ℂ) ^ 2 *
      ∏ ij : Fin n × Fin 2, ((a ij).factorial : ℂ)
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    have hsq : (↑((P.coeff a).natAbs) : ℤ) ^ 2 = (P.coeff a) ^ 2 := by
      rw [pow_two, ← Int.natCast_mul, Int.natAbs_mul_self, pow_two]
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun m : ℤ => (m : ℂ)) hsq.symm
  simp_rw [← hF]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnonneg, hReal, ENNReal.ofReal_natCast]


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev ComplexRow := WithLp 2 (ℂ × ℂ)

private noncomputable abbrev rowEquiv := MeasurableEquiv.toLp 2 (ℂ × ℂ)

noncomputable def rowGaussian : Measure ComplexRow :=
  (complexGaussian.prod complexGaussian).map rowEquiv

local instance : IsProbabilityMeasure complexGaussian :=
  Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable

local instance : IsProbabilityMeasure rowGaussian :=
  Measure.isProbabilityMeasure_map rowEquiv.measurable.aemeasurable

noncomputable def rowDensity (z : ComplexRow) : ℝ :=
  Real.pi⁻¹ ^ 2 * Real.exp (-‖z‖ ^ 2)

private theorem rowDensity_nonneg (z : ComplexRow) : 0 ≤ rowDensity z := by
  unfold rowDensity
  positivity

private theorem measurable_rowDensity : Measurable rowDensity := by
  unfold rowDensity
  fun_prop

theorem rowGaussian_eq_withDensity :
    rowGaussian = volume.withDensity (fun z => ENNReal.ofReal (rowDensity z)) := by
  rw [rowGaussian, complexGaussian_eq_withDensity,
    prod_withDensity measurable_planarGaussianDensity.ennreal_ofReal
      measurable_planarGaussianDensity.ennreal_ofReal]
  ext s hs
  rw [Measure.map_apply rowEquiv.measurable hs,
    withDensity_apply _ (rowEquiv.measurable hs), withDensity_apply _ hs,
    ← Measure.volume_eq_prod,
    ← (WithLp.volume_preserving_toLp ℂ ℂ).setLIntegral_comp_preimage_emb
      rowEquiv.measurableEmbedding]
  apply lintegral_congr
  intro z
  rw [← ENNReal.ofReal_mul (planarGaussianDensity_nonneg _)]
  congr 1
  rw [rowDensity, WithLp.prod_norm_sq_eq_of_L2]
  change planarGaussianDensity z.1 * planarGaussianDensity z.2 =
    Real.pi⁻¹ ^ 2 * Real.exp (-(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))
  rw [planarGaussianDensity, planarGaussianDensity,
    show -(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) = -‖z.1‖ ^ 2 + -‖z.2‖ ^ 2 by ring, Real.exp_add]
  ring

theorem rowGaussian_measurePreserving_isometry (e : ComplexRow ≃ₗᵢ[ℝ] ComplexRow) :
    MeasurePreserving e rowGaussian rowGaussian := by
  refine ⟨e.continuous.measurable, ?_⟩
  rw [rowGaussian_eq_withDensity]
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs,
    withDensity_apply _ (e.continuous.measurable hs), withDensity_apply _ hs]
  have h := e.measurePreserving.setLIntegral_comp_preimage_emb
    e.toMeasurableEquiv.measurableEmbedding (fun z => ENNReal.ofReal (rowDensity z)) s
  simpa only [rowDensity, LinearIsometryEquiv.norm_map] using h

private theorem finrank_complexRow : Module.finrank ℝ ComplexRow = 4 := by
  calc
    _ = Module.finrank ℝ (ℂ × ℂ) := (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq
    _ = 4 := by simp [Module.finrank_prod, Complex.finrank_real_complex]

private theorem rowGaussian_radial_with_constant (t : ℝ) (ht : -2 < t) :
    (∫ z : ComplexRow, ‖z‖ ^ (2 * t) ∂rowGaussian) =
      (4 * (volume : Measure ComplexRow).real (Metric.ball 0 1) * Real.pi⁻¹ ^ 2 / 2) *
        Real.Gamma (t + 2) := by
  rw [rowGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    measurable_rowDensity.ennreal_ofReal (by simp)]
  simp_rw [ENNReal.toReal_ofReal (rowDensity_nonneg _), smul_eq_mul]
  have h (z : ComplexRow) : rowDensity z * ‖z‖ ^ (2 * t) =
      Real.pi⁻¹ ^ 2 * (‖z‖ ^ (2 * t) * Real.exp (-‖z‖ ^ (2 : ℝ))) := by
    rw [rowDensity, Real.rpow_two]
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_fun_norm_addHaar (volume : Measure ComplexRow)
    (fun r => r ^ (2 * t) * Real.exp (-r ^ (2 : ℝ)))]
  simp only [finrank_complexRow, Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hRad :
      (∫ r in Set.Ioi (0 : ℝ), r ^ 3 * (r ^ (2 * t) * Real.exp (-r ^ (2 : ℝ)))) =
        ∫ r in Set.Ioi (0 : ℝ), r ^ (3 + 2 * t) * Real.exp (-r ^ (2 : ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [Real.rpow_add hr, mul_assoc]
    norm_num
  rw [hRad, integral_rpow_mul_exp_neg_rpow
    (by norm_num : (0 : ℝ) < 2) (by linarith : -1 < 3 + 2 * t),
    show (3 + 2 * t + 1) / 2 = t + 2 by ring]
  ring

theorem rowGaussian_radialMoment (t : ℝ) (ht : -2 < t) :
    (∫ z : ComplexRow, ‖z‖ ^ (2 * t) ∂rowGaussian) = Real.Gamma (t + 2) := by
  have h := rowGaussian_radial_with_constant 0 (by norm_num)
  have hGamma : Real.Gamma 2 = 1 := by simp
  have h1 : (∫ z : ComplexRow, ‖z‖ ^ (2 * (0 : ℝ)) ∂rowGaussian) = 1 := by
    simp [Measure.real]
  rw [h1, zero_add, hGamma, mul_one] at h
  rw [rowGaussian_radial_with_constant t ht, ← h, one_mul]


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Complex
open scoped ComplexConjugate ENNReal

private noncomputable def pairRotation (x : ComplexRow) : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun y := ((conj x.fst * y.1 + conj x.snd * y.2) / (‖x‖ : ℂ),
    (x.fst * y.2 - x.snd * y.1) / (‖x‖ : ℂ))
  map_add' y z := by
    apply Prod.ext
    · change (conj x.fst * (y.1 + z.1) + conj x.snd * (y.2 + z.2)) / _ = _
      simp only [add_div, mul_add, Prod.fst_add]
      ring
    · change (x.fst * (y.2 + z.2) - x.snd * (y.1 + z.1)) / _ = _
      simp only [sub_div, mul_add, add_div, Prod.snd_add]
      ring
  map_smul' c y := by
    apply Prod.ext
    · change (conj x.fst * (c * y.1) + conj x.snd * (c * y.2)) / _ =
        c * ((conj x.fst * y.1 + conj x.snd * y.2) / _)
      ring
    · change (x.fst * (c * y.2) - x.snd * (c * y.1)) / _ =
        c * ((x.fst * y.2 - x.snd * y.1) / _)
      ring

private noncomputable def rowRotationMap (x : ComplexRow) : ComplexRow →ₗ[ℝ] ComplexRow :=
  let e := WithLp.linearEquiv 2 ℂ (ℂ × ℂ)
  (e.symm.toLinearMap.comp ((pairRotation x).comp e.toLinearMap)).restrictScalars ℝ

private theorem normSq_rowRotation (a b c d : ℂ) :
    normSq (conj a * c + conj b * d) + normSq (a * d - b * c) =
      (normSq a + normSq b) * (normSq c + normSq d) := by
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
  ring

private theorem rowRotation_preserves_norm (x : ComplexRow) (hx : x ≠ 0) (y : ComplexRow) :
    ‖rowRotationMap x y‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖(conj x.fst * y.fst + conj x.snd * y.snd) / (‖x‖ : ℂ)‖ ^ 2 +
    ‖(x.fst * y.snd - x.snd * y.fst) / (‖x‖ : ℂ)‖ ^ 2 = ‖y.fst‖ ^ 2 + ‖y.snd‖ ^ 2
  simp only [← normSq_eq_norm_sq, normSq_div, normSq_ofReal]
  rw [← add_div, normSq_rowRotation, normSq_eq_norm_sq x.fst, normSq_eq_norm_sq x.snd,
    ← WithLp.prod_norm_sq_eq_of_L2, pow_two ‖x‖,
    mul_div_cancel_left₀ _ (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx))]

noncomputable def rowRotation (x : ComplexRow) (hx : x ≠ 0) : ComplexRow ≃ₗᵢ[ℝ] ComplexRow :=
  let f : ComplexRow →ₗᵢ[ℝ] ComplexRow := ⟨rowRotationMap x, rowRotation_preserves_norm x hx⟩
  LinearIsometryEquiv.ofSurjective f (LinearMap.injective_iff_surjective.mp f.injective)

theorem rowRotation_snd (x : ComplexRow) (hx : x ≠ 0) (y : ComplexRow) :
    (rowRotation x hx y).snd = (x.fst * y.snd - x.snd * y.fst) / (‖x‖ : ℂ) := rfl

theorem rowGaussian_map_snd :
    rowGaussian.map (fun z : ComplexRow => z.snd) = complexGaussian := by
  rw [rowGaussian, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  change (complexGaussian.prod complexGaussian).map Prod.snd = complexGaussian
  haveI : IsProbabilityMeasure complexGaussian :=
    Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
  simp


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Metric Set
open scoped ENNReal

abbrev RowDirection := sphere (0 : ComplexRow) 1
abbrev RowRadius := Ioi (0 : ℝ)
private abbrev NonzeroRow := ({(0 : ComplexRow)}ᶜ : Set ComplexRow)

private noncomputable abbrev polar := homeomorphUnitSphereProd ComplexRow

noncomputable def fromPolar (p : RowDirection × RowRadius) : ComplexRow :=
  (polar.symm p : NonzeroRow).val

theorem fromPolar_eq (p : RowDirection × RowRadius) :
    fromPolar p = (p.2 : ℝ) • (p.1 : ComplexRow) := rfl

theorem measurable_fromPolar : Measurable fromPolar :=
  measurable_subtype_coe.comp polar.symm.measurable

theorem norm_fromPolar (p : RowDirection × RowRadius) : ‖fromPolar p‖ = p.2 := by
  have hdir : ‖(p.1 : ComplexRow)‖ = 1 := by
    exact (mem_sphere_zero_iff_norm.mp p.1.property)
  rw [fromPolar_eq, norm_smul, Real.norm_eq_abs, abs_of_pos p.2.property, hdir, mul_one]

private noncomputable abbrev directionReference : Measure RowDirection :=
  (volume : Measure ComplexRow).toSphere

private noncomputable abbrev radiusReference : Measure RowRadius :=
  Measure.volumeIoiPow (Module.finrank ℝ ComplexRow - 1)

private noncomputable def radialWeight (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi⁻¹ ^ 2 * Real.exp (-r ^ 2))

private theorem measurable_radialWeight : Measurable radialWeight := by
  unfold radialWeight
  fun_prop

private noncomputable abbrev weightedRadius : Measure RowRadius :=
  radiusReference.withDensity fun r => radialWeight r

private theorem lintegral_rowGaussian_polar_raw {f : ComplexRow → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂rowGaussian) =
      ∫⁻ p, f (fromPolar p) ∂directionReference.prod weightedRadius := by
  rw [rowGaussian_eq_withDensity]
  have hρ : Measurable (fun z : ComplexRow => ENNReal.ofReal (rowDensity z)) := by
    unfold rowDensity
    fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hρ hf]
  have hcomap := lintegral_subtype_comap (μ := (volume : Measure ComplexRow))
    (measurableSet_singleton (0 : ComplexRow)).compl
    ((fun z => ENNReal.ofReal (rowDensity z)) * f)
  rw [restrict_compl_singleton] at hcomap
  rw [← hcomap]
  have hp := (volume : Measure ComplexRow).measurePreserving_homeomorphUnitSphereProd
  calc
    _ = ∫⁻ z : NonzeroRow, radialWeight (polar z).2 * f (fromPolar (polar z))
        ∂((volume : Measure ComplexRow).comap Subtype.val) := by
      apply lintegral_congr
      intro z
      simp only [Pi.mul_apply, rowDensity, radialWeight, homeomorphUnitSphereProd_apply_snd_coe,
        fromPolar, Homeomorph.symm_apply_apply]
    _ = ∫⁻ p, radialWeight p.2 * f (fromPolar p) ∂directionReference.prod radiusReference :=
      hp.lintegral_comp_emb polar.measurableEmbedding
        (fun p : RowDirection × RowRadius => radialWeight p.2 * f (fromPolar p))
    _ = _ := by
      have hw : Measurable (fun r : RowRadius => radialWeight r) :=
        measurable_radialWeight.comp measurable_subtype_coe
      rw [weightedRadius, prod_withDensity_right hw]
      exact (lintegral_withDensity_eq_lintegral_mul _
        (hw.comp measurable_snd) (hf.comp measurable_fromPolar)).symm

private theorem directionReference_mass_ne_zero : directionReference univ ≠ 0 := by
  exact (Measure.measure_univ_ne_zero.mpr
    (Measure.toSphere_ne_zero (volume : Measure ComplexRow)))

private theorem directionReference_mass_ne_top : directionReference univ ≠ ⊤ := by
  exact (measure_lt_top ((volume : Measure ComplexRow).toSphere) univ).ne

private theorem reference_mass_product : directionReference univ * weightedRadius univ = 1 := by
  have : IsProbabilityMeasure complexGaussian :=
    Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
  have : IsProbabilityMeasure rowGaussian :=
    Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (ℂ × ℂ)).measurable.aemeasurable
  simpa [← Set.univ_prod_univ, Measure.prod_prod] using (lintegral_rowGaussian_polar_raw
    (f := fun _ => (1 : ℝ≥0∞)) measurable_const).symm

noncomputable def gaussianDirection : Measure RowDirection :=
  (directionReference univ)⁻¹ • directionReference

noncomputable def gaussianRadius : Measure RowRadius :=
  directionReference univ • weightedRadius

instance gaussianDirection_probability : IsProbabilityMeasure gaussianDirection where
  measure_univ := by
    change (directionReference univ)⁻¹ * directionReference univ = 1
    exact ENNReal.inv_mul_cancel directionReference_mass_ne_zero directionReference_mass_ne_top

instance gaussianRadius_probability : IsProbabilityMeasure gaussianRadius where
  measure_univ := by
    change directionReference univ * weightedRadius univ = 1
    exact reference_mass_product

private theorem gaussianDirection_prod_gaussianRadius :
    gaussianDirection.prod gaussianRadius = directionReference.prod weightedRadius := by
  rw [gaussianDirection, gaussianRadius, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ENNReal.inv_mul_cancel directionReference_mass_ne_zero
      directionReference_mass_ne_top, one_smul]

theorem lintegral_rowGaussian_polar {f : ComplexRow → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂rowGaussian) =
      ∫⁻ p, f (fromPolar p) ∂gaussianDirection.prod gaussianRadius := by
  rw [gaussianDirection_prod_gaussianRadius]
  exact lintegral_rowGaussian_polar_raw hf

theorem fromPolar_measurePreserving :
    MeasurePreserving fromPolar (gaussianDirection.prod gaussianRadius) rowGaussian := by
  refine ⟨measurable_fromPolar, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf measurable_fromPolar]
  exact (lintegral_rowGaussian_polar hf).symm


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Metric Set
open scoped ENNReal

def rowDet (x y : ComplexRow) : ℂ :=
  x.fst * y.snd - x.snd * y.fst

theorem continuous_rowDet : Continuous (fun p : ComplexRow × ComplexRow => rowDet p.1 p.2) := by
  unfold rowDet
  have hf := WithLp.continuous_fst 2 ℂ ℂ
  have hs := WithLp.continuous_snd 2 ℂ ℂ
  exact ((hf.comp continuous_fst).mul (hs.comp continuous_snd)).sub
    ((hs.comp continuous_fst).mul (hf.comp continuous_snd))

theorem rowDet_norm_fromPolar_right (x : ComplexRow) (p : RowDirection × RowRadius) :
    ‖rowDet x (fromPolar p)‖ = (p.2 : ℝ) * ‖rowDet x p.1‖ := by
  have h : rowDet x (fromPolar p) = ((p.2 : ℝ) : ℂ) * rowDet x p.1 := by
    rw [fromPolar_eq]
    simp only [rowDet, WithLp.smul_fst, WithLp.smul_snd, Complex.real_smul]
    ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.2.property]

theorem lintegral_gaussianRadius_moment (t : ℝ) (ht : -2 < t) :
    (∫⁻ r : RowRadius, ENNReal.ofReal ((r : ℝ) ^ (2 * t)) ∂gaussianRadius) =
      ENNReal.ofReal (Real.Gamma (t + 2)) := by
  let g (r : RowRadius) := ENNReal.ofReal ((r : ℝ) ^ (2 * t))
  have hg : Measurable g := (measurable_subtype_coe.pow_const _).ennreal_ofReal
  have hn : Measurable (fun z : ComplexRow => ENNReal.ofReal (‖z‖ ^ (2 * t))) :=
    (continuous_norm.measurable.pow_const _).ennreal_ofReal
  have hMoment := rowGaussian_radialMoment t ht
  have hi : Integrable (fun z : ComplexRow => ‖z‖ ^ (2 * t)) rowGaussian := by
    by_contra h
    rw [integral_undef h] at hMoment
    exact (Real.Gamma_pos_of_pos (by linarith : 0 < t + 2)).ne' hMoment.symm
  calc
    _ = ∫⁻ p : RowDirection × RowRadius, g p.2 ∂gaussianDirection.prod gaussianRadius :=
      (measurePreserving_snd (μ := gaussianDirection) (ν := gaussianRadius)).lintegral_comp hg |>.symm
    _ = ∫⁻ z : ComplexRow, ENNReal.ofReal (‖z‖ ^ (2 * t)) ∂rowGaussian := by
      rw [lintegral_rowGaussian_polar hn]
      simp only [norm_fromPolar, g]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _), hMoment]

private theorem lintegral_gaussianRow_unitDet (x : RowDirection) (t : ℝ) (ht : -1 < t) :
    (∫⁻ y : ComplexRow, ENNReal.ofReal (‖rowDet x y‖ ^ (2 * t)) ∂rowGaussian) =
      ENNReal.ofReal (Real.Gamma (t + 1)) := by
  have hx1 : ‖(x : ComplexRow)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hx : (x : ComplexRow) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx1
    exact zero_ne_one hx1
  let e := rowRotation (x : ComplexRow) hx
  have he (y : ComplexRow) : (e y).snd = rowDet x y := by
    rw [show (e y).snd = _ from rowRotation_snd _ _ _, hx1, Complex.ofReal_one, div_one, rowDet]
  let g (z : ℂ) := ENNReal.ofReal (‖z‖ ^ (2 * t))
  have hg : Measurable g := (continuous_norm.measurable.pow_const _).ennreal_ofReal
  have hs : Measurable (fun y : ComplexRow => y.snd) :=
    (WithLp.continuous_snd 2 ℂ ℂ).measurable
  calc
    _ = ∫⁻ y : ComplexRow, g (e y).snd ∂rowGaussian := by simp_rw [g, he]
    _ = ∫⁻ z : ComplexRow, g z.snd ∂rowGaussian :=
      (rowGaussian_measurePreserving_isometry e).lintegral_comp (hg.comp hs)
    _ = ∫⁻ z : ℂ, g z ∂complexGaussian := by
      rw [← rowGaussian_map_snd]
      exact (lintegral_map hg hs).symm
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_complexGaussian_radial t ht)
        (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _),
        complexGaussian_radialMoment t ht]

theorem lintegral_gaussianDirection_det (x : RowDirection) (t : ℝ) (ht : -1 < t) :
    (∫⁻ y : RowDirection, ENNReal.ofReal (‖rowDet x y‖ ^ (2 * t)) ∂gaussianDirection) =
      ENNReal.ofReal (Real.Gamma (t + 1)) / ENNReal.ofReal (Real.Gamma (t + 2)) := by
  let g (y : ComplexRow) := ENNReal.ofReal (‖rowDet x y‖ ^ (2 * t))
  have hg : Measurable g :=
    (((continuous_rowDet.comp (continuous_const.prodMk continuous_id)).norm.measurable).pow_const _).ennreal_ofReal
  have hProd :
      (∫⁻ y : RowDirection, g y ∂gaussianDirection) *
        ENNReal.ofReal (Real.Gamma (t + 2)) = ENNReal.ofReal (Real.Gamma (t + 1)) := by
    rw [← lintegral_gaussianRadius_moment t (by linarith)]
    have hRad : Measurable (fun r : RowRadius => ENNReal.ofReal ((r : ℝ) ^ (2 * t))) :=
      (measurable_subtype_coe.pow_const _).ennreal_ofReal
    have hDir : Measurable (fun y : RowDirection => g y) := hg.comp measurable_subtype_coe
    rw [← lintegral_prod_mul hDir.aemeasurable hRad.aemeasurable]
    have hG := lintegral_gaussianRow_unitDet x t ht
    change (∫⁻ z, g z ∂rowGaussian) = _ at hG
    rw [← hG, lintegral_rowGaussian_polar hg]
    apply lintegral_congr
    intro p
    simp only [g, rowDet_norm_fromPolar_right,
      Real.mul_rpow p.2.property.le (norm_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_nonneg p.2.property.le _), mul_comm]
  have hn : ENNReal.ofReal (Real.Gamma (t + 2)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.Gamma_pos_of_pos (by linarith))
  change (∫⁻ y : RowDirection, g y ∂gaussianDirection) = _
  rw [ENNReal.div_eq_inv_mul, ← hProd, mul_comm, ENNReal.mul_inv_cancel_right hn ENNReal.ofReal_ne_top]


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory
open scoped BigOperators ENNReal

theorem lintegral_piFin_prod {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n : ℕ} (f : Fin n → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → X, (∏ i, f i (x i)) ∂Measure.pi (fun _ => μ)) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g (a : Fin n → X) := ∏ i : Fin n, f i.succ (a i)
    let G (p : X × (Fin n → X)) := f 0 p.1 * g p.2
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    have hg : Measurable g := Finset.measurable_prod (Finset.univ : Finset (Fin n))
      (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
    have hG : Measurable G := (hf 0 |>.comp measurable_fst).mul (hg.comp measurable_snd)
    calc
      _ = ∫⁻ a : Fin (n + 1) → X, G (e a) ∂Measure.pi (fun _ => μ) := by
        apply lintegral_congr
        intro a
        rw [Fin.prod_univ_succ]
        rfl
      _ = ∫⁻ p : X × (Fin n → X), G p ∂μ.prod (Measure.pi (fun _ => μ)) :=
        (measurePreserving_piFinSuccAbove (fun _ => μ) 0).lintegral_comp hG
      _ = _ := by
        change (∫⁻ p : X × (Fin n → X), f 0 p.1 * g p.2
          ∂μ.prod (Measure.pi (fun _ => μ))) = _
        rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable, Fin.prod_univ_succ]
        congr 1
        exact ih _ (fun i => hf i.succ)


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open scoped BigOperators

private theorem prod_upper_pairs {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j : Fin n, if i < j then f i j else 1) =
      ∏ p : Pair n, f p.val.1 p.val.2 := by
  classical
  let g (p : Fin n × Fin n) := f p.1 p.2
  calc
    _ = ∏ p : Fin n × Fin n, if p.1 < p.2 then g p else 1 := by
      simp only [← Finset.univ_product_univ, Finset.prod_product, g]
    _ = _ := by
      rw [← Finset.prod_filter]
      exact Finset.prod_subtype _ (by intro p; simp) g

theorem prod_offdiag_eq_pairs {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j : Fin n, if j = i then 1 else f i j) =
      ∏ p : Pair n, f p.val.1 p.val.2 * f p.val.2 p.val.1 := by
  classical
  have h (i j : Fin n) : (if j = i then 1 else f i j) =
      (if i < j then f i j else 1) * (if j < i then f i j else 1) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne', h.not_gt]
    · simp
    · simp [h, h.ne, h.not_gt]
  have hswap :
      (∏ i : Fin n, ∏ j : Fin n, if j < i then f i j else 1) =
        (∏ i : Fin n, ∏ j : Fin n, if i < j then f j i else 1) := by
    simp only [← Finset.prod_product', Finset.univ_product_univ]
    exact (Equiv.prod_comp (Equiv.prodComm (Fin n) (Fin n))
      (fun p => if p.2 < p.1 then f p.1 p.2 else 1)).symm
  simp_rw [h, Finset.prod_mul_distrib]
  rw [hswap, prod_upper_pairs, prod_upper_pairs]

noncomputable def starWeight {n : ℕ} (d : Fin n → Fin n → ℝ) (γ : ℝ) (i : Fin n) : ℝ :=
  ∏ j : Fin n, if j = i then 1 else d i j ^ ((n : ℝ) * γ)

theorem pair_product_le_average_stars {n : ℕ} (hn : 0 < n)
    (d : Fin n → Fin n → ℝ) (hnn : ∀ i j, 0 ≤ d i j)
    (hsym : ∀ i j, d i j = d j i) (γ : ℝ) :
    (∏ p : Pair n, d p.val.1 p.val.2 ^ (2 * γ)) ≤
      ∑ i : Fin n, ((n : ℝ)⁻¹ * starWeight d γ i) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hstar (i : Fin n) : 0 ≤ starWeight d γ i := by
    apply Finset.prod_nonneg
    intro j _
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (hnn _ _) _
  have hnormalized : (∑ _ : Fin n, (n : ℝ)⁻¹) = 1 := by
    simp [hnR]
  have hAM := Real.geom_mean_le_arith_mean_weighted
    (s := (Finset.univ : Finset (Fin n))) (fun _ => (n : ℝ)⁻¹) (starWeight d γ)
    (fun _ _ => by positivity) hnormalized (fun i _ => hstar i)
  suffices h :
      (∏ i : Fin n, starWeight d γ i ^ ((n : ℝ)⁻¹)) =
        ∏ p : Pair n, d p.val.1 p.val.2 ^ (2 * γ) by
    rwa [h] at hAM
  have hpower (i j : Fin n) :
      (if j = i then (1 : ℝ) else d i j ^ ((n : ℝ) * γ)) ^ ((n : ℝ)⁻¹) =
        if j = i then 1 else d i j ^ γ := by
    split_ifs
    · exact Real.one_rpow _
    · rw [← Real.rpow_mul (hnn _ _), show (n : ℝ) * γ * (n : ℝ)⁻¹ = γ by field_simp]
  have hstarRewrite (i : Fin n) : starWeight d γ i ^ ((n : ℝ)⁻¹) =
      ∏ j : Fin n, if j = i then 1 else d i j ^ γ := by
    have hh (j : Fin n) (_ : j ∈ Finset.univ) :
        0 ≤ (if j = i then 1 else d i j ^ ((n : ℝ) * γ)) := by
      split_ifs
      · exact zero_le_one
      · exact Real.rpow_nonneg (hnn _ _) _
    rw [starWeight, ← Real.finsetProd_rpow Finset.univ
      (fun j : Fin n => if j = i then 1 else d i j ^ ((n : ℝ) * γ)) hh]
    exact Finset.prod_congr rfl (fun j _ => hpower i j)
  simp_rw [hstarRewrite]
  rw [prod_offdiag_eq_pairs]
  apply Finset.prod_congr rfl
  intro p _
  rw [← hsym p.val.1 p.val.2, ← pow_two, ← Real.rpow_two, ← Real.rpow_mul (hnn _ _), mul_comm γ]


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Set
open scoped BigOperators ENNReal

private theorem pack_measurePreserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun (p : (Fin n → X) × (Fin n → Y)) i => (p.1 i, p.2 i))
      ((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin n => ν)))
      (Measure.pi (fun _ : Fin n => μ.prod ν)) := by
  let f (p : (Fin n → X) × (Fin n → Y)) (i : Fin n) := (p.1 i, p.2 i)
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hf, (Measure.pi_eq_generateFrom (μ := fun _ : Fin n => μ.prod ν)
    (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod)
    (fun _ => μ.toFiniteSpanningSetsIn.prod ν.toFiniteSpanningSetsIn) ?_).symm⟩
  intro s hs
  choose a ha b hb hab using hs
  have hpre : f ⁻¹' pi univ s = (pi univ a) ×ˢ (pi univ b) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod, ← hab, f]
    exact forall_and
  change (Measure.map f _) (pi univ s) = _
  have hms : MeasurableSet (pi univ s) := MeasurableSet.pi (to_countable _) fun i _ =>
    (hab i) ▸ (ha i).prod (hb i)
  rw [Measure.map_apply hf hms, hpre, Measure.prod_prod,
    Measure.pi_pi _ a, Measure.pi_pi _ b, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← hab i, Measure.prod_prod]

private noncomputable def toGaussianRow : (Fin 2 → ℂ) ≃ᵐ ComplexRow :=
  (MeasurableEquiv.piFinTwo (fun _ => ℂ)).trans (MeasurableEquiv.toLp 2 (ℂ × ℂ))

private theorem gaussianRow_preserving :
    MeasurePreserving toGaussianRow (Measure.pi (fun _ : Fin 2 => complexGaussian))
      rowGaussian := by
  have : IsProbabilityMeasure complexGaussian :=
    Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
  exact (measurePreserving_piFinTwo (fun _ => complexGaussian)).trans
    ⟨(MeasurableEquiv.toLp 2 (ℂ × ℂ)).measurable, rfl⟩

private theorem norm_rowDet_polar_both (a b : RowDirection × RowRadius) :
    ‖rowDet (fromPolar a) (fromPolar b)‖ =
      (‖rowDet a.1 b.1‖ * (a.2 : ℝ)) * (b.2 : ℝ) := by
  have h : rowDet (fromPolar a) (fromPolar b) =
      (rowDet a.1 b.1 * ((a.2 : ℝ) : ℂ)) * ((b.2 : ℝ) : ℂ) := by
    rw [fromPolar_eq, fromPolar_eq]
    simp only [rowDet, WithLp.smul_fst, WithLp.smul_snd, Complex.real_smul]
    ring
  rw [h, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos a.2.property, abs_of_pos b.2.property]

private theorem polar_radius_product (n : ℕ) (r : Fin n → RowRadius) (s : ℝ) :
    (∏ p : Pair n, ((r p.val.1 : ℝ) ^ s * (r p.val.2 : ℝ) ^ s)) =
      ∏ i : Fin n, (r i : ℝ) ^ (s * ((n - 1 : ℕ) : ℝ)) := by
  classical
  rw [← prod_offdiag_eq_pairs (fun i _ => (r i : ℝ) ^ s)]
  apply Finset.prod_congr rfl
  intro i _
  have hif (j : Fin n) : (if j = i then 1 else (r i : ℝ) ^ s) =
      if j ≠ i then (r i : ℝ) ^ s else 1 := by by_cases h : j = i <;> simp [h]
  simp_rw [hif]
  rw [← Finset.prod_filter, Finset.prod_const]
  have hfilter : (Finset.univ.filter (fun j : Fin n => ¬ j = i)) = Finset.univ.erase i := by
    ext j
    simp
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast, ← Real.rpow_mul (r i).property.le]

set_option maxHeartbeats 500000 in
theorem mehta_polar_factor (n : ℕ) (γ : ℝ) :
    mehta n γ =
      (∫⁻ u : Fin n → RowDirection,
        ENNReal.ofReal (∏ p : Pair n, ‖rowDet (u p.val.1) (u p.val.2)‖ ^ (2 * γ))
          ∂Measure.pi (fun _ => gaussianDirection)) *
      (∫⁻ r : Fin n → RowRadius,
        (∏ i : Fin n, ENNReal.ofReal ((r i : ℝ) ^ (2 * γ * ((n - 1 : ℕ) : ℝ))))
          ∂Measure.pi (fun _ => gaussianRadius)) := by
  let F (a : Fin n → ComplexRow) :=
    ENNReal.ofReal (∏ p : Pair n, ‖rowDet (a p.val.1) (a p.val.2)‖ ^ (2 * γ))
  let uRows (u : Fin n → RowDirection) (i : Fin n) : ComplexRow := u i
  let A := F ∘ uRows
  let R (r : Fin n → RowRadius) :=
    ∏ i : Fin n, ENNReal.ofReal ((r i : ℝ) ^ (2 * γ * ((n - 1 : ℕ) : ℝ)))
  have hF : Measurable F := by
    have hp (p : Pair n) : Measurable (fun a : Fin n → ComplexRow =>
        ‖rowDet (a p.val.1) (a p.val.2)‖ ^ (2 * γ)) := by
      have hpair : Continuous (fun a : Fin n → ComplexRow => (a p.val.1, a p.val.2)) :=
        (continuous_apply p.val.1).prodMk (continuous_apply p.val.2)
      have hd : Continuous (fun a : Fin n → ComplexRow => rowDet (a p.val.1) (a p.val.2)) :=
        continuous_rowDet.comp hpair
      exact hd.norm.measurable.pow_const _
    exact (Finset.measurable_prod (Finset.univ : Finset (Pair n))
      (fun p _ => hp p)).ennreal_ofReal
  have hA : Measurable A := by
    have hmap : Continuous uRows :=
      continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    exact hF.comp hmap.measurable
  have hR : Measurable R := by
    have h : Measurable (fun r : RowRadius => ENNReal.ofReal ((r : ℝ) ^ (2 * γ * ((n - 1 : ℕ) : ℝ)))) :=
      (measurable_subtype_coe.pow_const _).ennreal_ofReal
    exact Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun i _ =>
      h.comp (measurable_pi_apply i)
  have : IsProbabilityMeasure complexGaussian :=
    Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
  have : IsProbabilityMeasure rowGaussian :=
    Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (ℂ × ℂ)).measurable.aemeasurable
  have hp := (measurePreserving_pi (fun _ : Fin n => gaussianDirection.prod gaussianRadius)
      (fun _ => rowGaussian) (fun _ => fromPolar_measurePreserving)).comp
    (pack_measurePreserving gaussianDirection gaussianRadius n)
  calc
    _ = ∫⁻ a : Vectors n, F (fun i => toGaussianRow (a i)) ∂gaussianVectors n := rfl
    _ = ∫⁻ a : Fin n → ComplexRow, F a ∂Measure.pi (fun _ => rowGaussian) :=
      (measurePreserving_pi (fun _ : Fin n => Measure.pi (fun _ : Fin 2 => complexGaussian))
        (fun _ => rowGaussian) (fun _ => gaussianRow_preserving)).lintegral_comp hF
    _ = ∫⁻ p : (Fin n → RowDirection) × (Fin n → RowRadius),
        F (fun i => fromPolar (p.1 i, p.2 i))
        ∂(Measure.pi (fun _ : Fin n => gaussianDirection)).prod (Measure.pi (fun _ : Fin n => gaussianRadius)) :=
      (hp.lintegral_comp hF).symm
    _ = ∫⁻ p : (Fin n → RowDirection) × (Fin n → RowRadius),
        A p.1 * R p.2
        ∂(Measure.pi (fun _ : Fin n => gaussianDirection)).prod (Measure.pi (fun _ : Fin n => gaussianRadius)) := by
      apply lintegral_congr
      intro p
      have h (q : Pair n) :
          ‖rowDet (fromPolar (p.1 q.val.1, p.2 q.val.1)) (fromPolar (p.1 q.val.2, p.2 q.val.2))‖ ^
            (2 * γ) =
          ‖rowDet (p.1 q.val.1) (p.1 q.val.2)‖ ^ (2 * γ) *
            ((p.2 q.val.1 : ℝ) ^ (2 * γ) * (p.2 q.val.2 : ℝ) ^ (2 * γ)) := by
        rw [norm_rowDet_polar_both,
          Real.mul_rpow (mul_nonneg (norm_nonneg _) (p.2 q.val.1).property.le) (p.2 q.val.2).property.le,
          Real.mul_rpow (norm_nonneg _) (p.2 q.val.1).property.le, mul_assoc]
      simp only [F, A, R, h, Function.comp_apply, uRows]
      rw [Finset.prod_mul_distrib, polar_radius_product]
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (p.2 i).property.le _)]
    _ = _ := lintegral_prod_mul hA.aemeasurable hR.aemeasurable

noncomputable def vectorsFromPolar {n : ℕ}
    (p : (Fin n → RowDirection) × (Fin n → RowRadius)) : Vectors n :=
  fun i => toGaussianRow.symm (fromPolar (p.1 i, p.2 i))

theorem vectorsFromPolar_measurePreserving (n : ℕ) :
    MeasurePreserving (vectorsFromPolar (n := n))
      ((Measure.pi (fun _ : Fin n => gaussianDirection)).prod (Measure.pi (fun _ : Fin n => gaussianRadius)))
      (gaussianVectors n) := by
  have : IsProbabilityMeasure complexGaussian :=
    Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
  have : IsProbabilityMeasure rowGaussian :=
    Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (ℂ × ℂ)).measurable.aemeasurable
  have hp := (measurePreserving_pi (fun _ : Fin n => gaussianDirection.prod gaussianRadius)
      (fun _ => rowGaussian) (fun _ => fromPolar_measurePreserving)).comp
    (pack_measurePreserving gaussianDirection gaussianRadius n)
  exact (measurePreserving_pi (fun _ : Fin n => rowGaussian)
    (fun _ => Measure.pi (fun _ : Fin 2 => complexGaussian))
    (fun _ => gaussianRow_preserving.symm toGaussianRow)).comp hp

theorem norm_determinant_vectorsFromPolar {n : ℕ}
    (p : (Fin n → RowDirection) × (Fin n → RowRadius)) (q : Pair n) :
    ‖determinant (vectorsFromPolar p) q‖ =
      ‖rowDet (p.1 q.val.1) (p.1 q.val.2)‖ * (p.2 q.val.1 : ℝ) * (p.2 q.val.2 : ℝ) :=
  norm_rowDet_polar_both (p.1 q.val.1, p.2 q.val.1) (p.1 q.val.2, p.2 q.val.2)


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Metric Set

noncomputable def directionImage (e : ComplexRow ≃ₗᵢ[ℝ] ComplexRow) (x : RowDirection) :
    RowDirection :=
  ⟨e x, mem_sphere_zero_iff_norm.mpr ((e.norm_map x).trans
    (mem_sphere_zero_iff_norm.mp x.property))⟩

theorem measurable_directionImage (e : ComplexRow ≃ₗᵢ[ℝ] ComplexRow) :
    Measurable (directionImage e) :=
  (e.continuous.measurable.comp measurable_subtype_coe).subtype_mk

theorem gaussianDirection_measurePreserving_isometry (e : ComplexRow ≃ₗᵢ[ℝ] ComplexRow) :
    MeasurePreserving (directionImage e) gaussianDirection gaussianDirection := by
  let E (p : RowDirection × RowRadius) := (directionImage e p.1, p.2)
  have hE : Measurable E := ((measurable_directionImage e).comp measurable_fst).prodMk measurable_snd
  have hcomp : fromPolar ∘ E = e ∘ fromPolar := by
    funext p
    simp [fromPolar_eq, E, directionImage]
  have hEmb : MeasurableEmbedding fromPolar :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : ComplexRow)).compl).comp
      (homeomorphUnitSphereProd ComplexRow).symm.measurableEmbedding
  let μ := gaussianDirection.prod gaussianRadius
  have hMap : μ.map E = μ := by
    apply hEmb.map_injective
    rw [Measure.map_map measurable_fromPolar hE, hcomp,
      ← Measure.map_map e.continuous.measurable measurable_fromPolar]
    rw [show μ.map fromPolar = rowGaussian from fromPolar_measurePreserving.map_eq,
      (rowGaussian_measurePreserving_isometry e).map_eq]
  refine ⟨measurable_directionImage e, ?_⟩
  have hfst : μ.map Prod.fst = gaussianDirection :=
    (measurePreserving_fst (μ := gaussianDirection) (ν := gaussianRadius)).map_eq
  calc
    gaussianDirection.map (directionImage e) = (μ.map Prod.fst).map (directionImage e) := by
      rw [hfst]
    _ = (μ.map E).map Prod.fst := by
      rw [Measure.map_map (measurable_directionImage e) measurable_fst,
        Measure.map_map measurable_fst hE]
      rfl
    _ = gaussianDirection := by rw [hMap, hfst]


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Metric Set

private theorem complexGaussian_zero_mass : complexGaussian {0} = 0 := by
  rw [complexGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton _)

theorem gaussianDirection_snd_zero_mass :
    gaussianDirection {u : RowDirection | (u : ComplexRow).snd = 0} = 0 := by
  let s : Set ComplexRow := (fun z : ComplexRow => z.snd) ⁻¹' {0}
  have hs : MeasurableSet s :=
    (WithLp.continuous_snd 2 ℂ ℂ).measurable (measurableSet_singleton _)
  have hn : rowGaussian s = 0 := by
    rw [← Measure.map_apply (WithLp.continuous_snd 2 ℂ ℂ).measurable (measurableSet_singleton _),
      rowGaussian_map_snd, complexGaussian_zero_mass]
  have heq : fromPolar ⁻¹' s = {u : RowDirection | (u : ComplexRow).snd = 0} ×ˢ univ := by
    ext p
    have hp : ((p.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.2.property.ne'
    simp [s, fromPolar_eq, WithLp.smul_snd, Complex.real_smul, hp]
  rw [← fromPolar_measurePreserving.map_eq, Measure.map_apply measurable_fromPolar hs, heq,
    Measure.prod_prod, measure_univ, mul_one] at hn
  exact hn

theorem gaussianDirection_det_zero_mass (x : RowDirection) :
    gaussianDirection {y : RowDirection | rowDet x y = 0} = 0 := by
  have hx1 : ‖(x : ComplexRow)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hx : (x : ComplexRow) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx1
    exact zero_ne_one hx1
  let e := rowRotation x hx
  let s : Set RowDirection := {u : RowDirection | (u : ComplexRow).snd = 0}
  have hs : MeasurableSet s := ((WithLp.continuous_snd 2 ℂ ℂ).measurable.comp
    measurable_subtype_coe) (measurableSet_singleton _)
  have heq : directionImage e ⁻¹' s = {y : RowDirection | rowDet x y = 0} := by
    ext y
    change (e y).snd = 0 ↔ _
    rw [show (e y).snd = _ from rowRotation_snd x hx y, hx1,
      Complex.ofReal_one, div_one]
    rfl
  rw [← heq, ← Measure.map_apply (measurable_directionImage e) hs,
    (gaussianDirection_measurePreserving_isometry e).map_eq]
  exact gaussianDirection_snd_zero_mass


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Metric Set
open scoped ENNReal

local instance : IsProbabilityMeasure complexGaussian :=
  Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable

private theorem coe_nnreal_pi : (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

private theorem planarDensity_lower {z : ℂ} {B : ℝ} (hB : ‖z‖ ≤ B) :
    Real.pi⁻¹ * Real.exp (-B ^ 2) ≤ planarGaussianDensity z := by
  unfold planarGaussianDensity
  apply mul_le_mul_of_nonneg_left _ (by positivity [Real.pi_pos])
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) hB _)

private theorem complexGaussian_ball_zero_lower (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (Real.exp (-1) * r ^ 2) ≤ complexGaussian (ball 0 r) := by
  rw [complexGaussian_eq_withDensity, withDensity_apply _ measurableSet_ball]
  calc
    _ = ∫⁻ _ : ℂ in ball 0 r,
        ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-1)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Complex.volume_ball]
      rw [coe_nnreal_pi, ← ENNReal.ofReal_pow hr.le,
        ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_mul (by positivity [Real.pi_pos])]
      congr 1
      field_simp [Real.pi_ne_zero]
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_ball
      intro z hz
      have h := planarDensity_lower (z := z) (B := 1)
        ((mem_ball_zero_iff.mp hz).le.trans hr1)
      exact ENNReal.ofReal_le_ofReal (by simpa using h)

private theorem complexGaussian_ball_two_positive :
    0 < complexGaussian (ball (2 : ℂ) 1) := by
  rw [complexGaussian_eq_withDensity, withDensity_apply _ measurableSet_ball]
  let c := ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(3 : ℝ) ^ 2))
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])
  have hball : 0 < volume (ball (2 : ℂ) 1) := by
    simpa [Complex.volume_ball, coe_nnreal_pi] using ENNReal.ofReal_pos.mpr Real.pi_pos
  refine (ENNReal.mul_pos hc.ne' hball.ne').trans_le ?_
  calc
    _ = ∫⁻ _ : ℂ in ball (2 : ℂ) 1, c := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_ball
      intro z hz
      have hz' : ‖z - (2 : ℂ)‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
      have hnorm : ‖z‖ ≤ 3 := calc
        ‖z‖ = ‖z - (2 : ℂ) + 2‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - (2 : ℂ)‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ ≤ 3 := by norm_num; linarith
      exact ENNReal.ofReal_le_ofReal (planarDensity_lower hnorm)

noncomputable def directionDiskConstant : ℝ≥0∞ :=
  complexGaussian (ball (2 : ℂ) 1) * ENNReal.ofReal (Real.exp (-1))

theorem directionDiskConstant_pos : 0 < directionDiskConstant :=
  ENNReal.mul_pos complexGaussian_ball_two_positive.ne' (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

theorem directionDiskConstant_ne_top : directionDiskConstant ≠ ⊤ := by
  have : IsProbabilityMeasure complexGaussian :=
    Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
  exact ENNReal.mul_ne_top (measure_lt_top complexGaussian _).ne ENNReal.ofReal_ne_top

theorem gaussianDirection_snd_disk_lower (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    directionDiskConstant * ENNReal.ofReal (r ^ 2) ≤
      gaussianDirection {u : RowDirection | ‖(u : ComplexRow).snd‖ ≤ r} := by
  let t : Set (ℂ × ℂ) := ball (2 : ℂ) 1 ×ˢ ball 0 r
  let e := MeasurableEquiv.toLp 2 (ℂ × ℂ)
  let s : Set ComplexRow := e.symm ⁻¹' t
  let B : Set RowDirection := {u | ‖(u : ComplexRow).snd‖ ≤ r}
  have ht : MeasurableSet t := measurableSet_ball.prod measurableSet_ball
  have hs : MeasurableSet s := e.symm.measurable ht
  have hfirst : rowGaussian s = complexGaussian (ball (2 : ℂ) 1) *
      complexGaussian (ball 0 r) := by
    rw [rowGaussian, Measure.map_apply e.measurable hs]
    change (complexGaussian.prod complexGaussian) (e ⁻¹' (e.symm ⁻¹' t)) = _
    rw [← preimage_comp, MeasurableEquiv.symm_comp_self, preimage_id]
    exact Measure.prod_prod _ _
  have hpre : fromPolar ⁻¹' s ⊆ B ×ˢ univ := by
    intro p hp
    have hfst : (fromPolar p).fst ∈ ball (2 : ℂ) 1 := hp.1
    have hsnd : (fromPolar p).snd ∈ ball (0 : ℂ) r := hp.2
    have hf : 1 ≤ ‖(fromPolar p).fst‖ := by
      have hz : ‖(fromPolar p).fst - (2 : ℂ)‖ < 1 := by
        simpa [mem_ball, dist_eq_norm] using hfst
      have htriangle := norm_sub_norm_le (2 : ℂ) (fromPolar p).fst
      rw [norm_sub_rev] at htriangle
      norm_num at htriangle
      linarith
    have hlen : 1 ≤ (p.2 : ℝ) := hf.trans (by
      rw [← norm_fromPolar]
      exact WithLp.norm_fst_le ℂ (fromPolar p))
    have hsnd' : ‖(fromPolar p).snd‖ < r := mem_ball_zero_iff.mp hsnd
    rw [fromPolar_eq, WithLp.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos p.2.property] at hsnd'
    exact ⟨(le_mul_of_one_le_left (norm_nonneg _) hlen).trans hsnd'.le, mem_univ _⟩
  calc
    _ = complexGaussian (ball (2 : ℂ) 1) *
        ENNReal.ofReal (Real.exp (-1) * r ^ 2) := by
      rw [directionDiskConstant, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ rowGaussian s := by rw [hfirst]; gcongr; exact complexGaussian_ball_zero_lower r hr hr1
    _ ≤ _ := by
      rw [← fromPolar_measurePreserving.map_eq, Measure.map_apply measurable_fromPolar hs]
      exact (measure_mono hpre).trans_eq (by rw [Measure.prod_prod, measure_univ, mul_one])

theorem gaussianDirection_det_disk_lower (x : RowDirection) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    directionDiskConstant * ENNReal.ofReal (r ^ 2) ≤
      gaussianDirection {u : RowDirection | ‖rowDet x u‖ ≤ r} := by
  have hx1 : ‖(x : ComplexRow)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hx : (x : ComplexRow) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx1
    exact zero_ne_one hx1
  let e := rowRotation x hx
  let s : Set RowDirection := {u | ‖(u : ComplexRow).snd‖ ≤ r}
  have hs : MeasurableSet s := measurableSet_le
    (((WithLp.continuous_snd 2 ℂ ℂ).measurable.comp measurable_subtype_coe).norm) measurable_const
  have hpre : directionImage e ⁻¹' s = {u : RowDirection | ‖rowDet x u‖ ≤ r} := by
    ext u
    change ‖(e u).snd‖ ≤ r ↔ _
    rw [show (e u).snd = _ from rowRotation_snd x hx u, hx1, Complex.ofReal_one, div_one]
    rfl
  rw [← hpre, ← Measure.map_apply (measurable_directionImage e) hs,
    (gaussianDirection_measurePreserving_isometry e).map_eq]
  exact gaussianDirection_snd_disk_lower r hr hr1


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory
open scoped BigOperators ENNReal

abbrev Directions (n : ℕ) := Fin n → RowDirection

noncomputable def directionProduct (n : ℕ) : Measure (Directions n) :=
  Measure.pi (fun _ => gaussianDirection)

noncomputable def angularWeight {n : ℕ} (γ : ℝ) (d : Directions n) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ p : Pair n, ‖rowDet (d p.val.1) (d p.val.2)‖ ^ (2 * γ))

private theorem lintegral_star {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : X × X → ℝ≥0∞) (hg : Measurable g)
    (c : ℝ≥0∞) (hc : ∀ a : X, (∫⁻ b, g (a, b) ∂μ) = c)
    {n : ℕ} (i : Fin (n + 1)) :
    (∫⁻ a : Fin (n + 1) → X, (∏ j, if j = i then 1 else g (a i, a j))
        ∂Measure.pi (fun _ => μ)) = c ^ n := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i
  let G (p : X × (Fin n → X)) := ∏ j : Fin n, g (p.1, p.2 j)
  have hG : Measurable G := Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun j _ =>
    hg.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  calc
    _ = ∫⁻ a : Fin (n + 1) → X, G (e a) ∂Measure.pi (fun _ => μ) := by
      apply lintegral_congr
      intro a
      rw [Fin.prod_univ_succAbove _ i]
      simp only [if_pos, one_mul, Fin.succAbove_ne, if_false]
      rfl
    _ = ∫⁻ p, G p ∂μ.prod (Measure.pi (fun _ => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ => μ) i).lintegral_comp hG
    _ = _ := by
      rw [lintegral_prod G hG.aemeasurable]
      have hi (a : X) :
          (∫⁻ b : Fin n → X, G (a, b) ∂Measure.pi (fun _ => μ)) = c ^ n := by
        change (∫⁻ b : Fin n → X, (∏ j : Fin n, g (a, b j)) ∂Measure.pi (fun _ => μ)) = _
        rw [lintegral_piFin_prod μ (fun _ b => g (a, b))
          (fun _ => hg.comp (measurable_const.prodMk measurable_id))]
        simp [hc]
      simp_rw [hi, lintegral_const, measure_univ, mul_one]

private theorem norm_rowDet_comm (x y : ComplexRow) : ‖rowDet x y‖ = ‖rowDet y x‖ := by
  have h : rowDet x y = -rowDet y x := by unfold rowDet; ring
  rw [h, norm_neg]

theorem angularWeight_lintegral_lt_top (n : ℕ) (hn : 0 < n) (γ : ℝ)
    (hγ : -(2 : ℝ) / n < γ) :
    (∫⁻ d, angularWeight γ d ∂directionProduct n) < ⊤ := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    let t : ℝ := ((m + 1 : ℕ) : ℝ) * γ / 2
    have hpos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    have ht : -1 < t := by
      have h := (div_lt_iff₀ hpos).mp hγ
      dsimp [t]
      nlinarith only [h]
    let g (p : RowDirection × RowDirection) := ENNReal.ofReal (‖rowDet p.1 p.2‖ ^ (2 * t))
    have hdc : Measurable (fun p : RowDirection × RowDirection =>
        ((p.1 : ComplexRow), (p.2 : ComplexRow))) :=
      (measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd)
    have hg : Measurable g :=
      (((continuous_rowDet.measurable.comp hdc).norm).pow_const _).ennreal_ofReal
    let c := ENNReal.ofReal (Real.Gamma (t + 1)) / ENNReal.ofReal (Real.Gamma (t + 2))
    have hc (a : RowDirection) : (∫⁻ b, g (a, b) ∂gaussianDirection) = c :=
      lintegral_gaussianDirection_det a t ht
    have hc_top : c < ⊤ := by
      apply ENNReal.div_lt_top ENNReal.ofReal_ne_top
      exact ENNReal.ofReal_ne_zero_iff.mpr (Real.Gamma_pos_of_pos (by linarith : 0 < t + 2))
    let F (i : Fin (m + 1)) (a : Directions (m + 1)) :=
      ∏ j, if j = i then 1 else g (a i, a j)
    have hF (i : Fin (m + 1)) : Measurable (F i) := by
      apply Finset.measurable_prod
      intro j _
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, if_false]
        exact hg.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have hbound (a : Directions (m + 1)) : angularWeight γ a ≤ ∑ i, F i a := by
      let d (i j : Fin (m + 1)) := ‖rowDet (a i) (a j)‖
      have hd (i j : Fin (m + 1)) : 0 ≤ d i j := norm_nonneg _
      have h := pair_product_le_average_stars hn d hd
        (fun i j => norm_rowDet_comm (a i) (a j)) γ
      have hi : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
        apply inv_le_one_of_one_le₀
        exact_mod_cast (show 1 ≤ m + 1 by omega)
      have hstar (i : Fin (m + 1)) : 0 ≤ starWeight d γ i := by
        apply Finset.prod_nonneg
        intro j _
        split_ifs
        · norm_num
        · exact Real.rpow_nonneg (hd _ _) _
      have hstep := h.trans (Finset.sum_le_sum (fun i _ =>
        mul_le_of_le_one_left (hstar i) hi))
      change ENNReal.ofReal (∏ p : Pair (m + 1), d p.val.1 p.val.2 ^ (2 * γ)) ≤ _
      refine (ENNReal.ofReal_le_ofReal hstep).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hstar i)]
      apply Finset.sum_congr rfl
      intro i _
      simp only [starWeight, F]
      rw [ENNReal.ofReal_prod_of_nonneg]
      · apply Finset.prod_congr rfl
        intro j _
        by_cases hij : j = i
        · simp [hij]
        · simp [hij, d, g, show 2 * t = ((m + 1 : ℕ) : ℝ) * γ by dsimp [t]; ring]
      · intro j _
        split_ifs
        · norm_num
        · exact Real.rpow_nonneg (hd _ _) _
    calc
      _ ≤ ∫⁻ a, (∑ i, F i a) ∂directionProduct (m + 1) := lintegral_mono hbound
      _ = ∑ _ : Fin (m + 1), c ^ m := by
        rw [lintegral_finsetSum _ (fun i _ => hF i)]
        apply Finset.sum_congr rfl
        intro i _
        exact lintegral_star gaussianDirection g hg c hc i
      _ < ⊤ := ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.pow_lt_top hc_top)


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Set
open scoped BigOperators ENNReal

instance directionProduct_probability (n : ℕ) : IsProbabilityMeasure (directionProduct n) := by
  unfold directionProduct
  infer_instance


private theorem measurable_det_direction :
    Measurable (fun p : RowDirection × RowDirection => rowDet p.1 p.2) := by
  let f (p : RowDirection × RowDirection) : ComplexRow × ComplexRow := (p.1, p.2)
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  exact (continuous_rowDet.comp hf).measurable

theorem ae_direction_det_ne (m : ℕ) (i j : Fin (m + 1)) (hij : j ≠ i) :
    ∀ᵐ a ∂directionProduct (m + 1), rowDet (a i) (a j) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => RowDirection) i
  let Q (p : RowDirection × Directions m) := rowDet p.1 (p.2 k) ≠ 0
  have hcoord : Measurable (fun p : RowDirection × Directions m => (p.1, p.2 k)) :=
    measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
  have hQ : MeasurableSet {p | Q p} :=
    (measurableSet_eq_fun (measurable_det_direction.comp hcoord) measurable_const).compl
  have hP : MeasurePreserving e (directionProduct (m + 1))
      (gaussianDirection.prod (directionProduct m)) :=
    measurePreserving_piFinSuccAbove (fun _ => gaussianDirection) i
  have h : ∀ᵐ p ∂gaussianDirection.prod (directionProduct m), Q p := by
    rw [Measure.ae_prod_iff_ae_ae hQ]
    refine Filter.Eventually.of_forall fun x => ?_
    have hx : ∀ᵐ y : RowDirection ∂gaussianDirection, rowDet x y ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using gaussianDirection_det_zero_mass x
    have he : MeasurePreserving (Function.eval k) (directionProduct m) gaussianDirection :=
      measurePreserving_eval (μ := fun _ => gaussianDirection) k
    have hxe : ∀ᵐ y : RowDirection ∂(directionProduct m).map (Function.eval k),
        rowDet x y ≠ 0 := by rw [he.map_eq]; exact hx
    exact ae_of_ae_map he.aemeasurable hxe
  rw [← hP.map_eq] at h
  exact ae_of_ae_map hP.aemeasurable h

theorem ae_direction_all_dets_ne (m : ℕ) :
    ∀ᵐ a ∂directionProduct (m + 1), ∀ p : Pair (m + 1), rowDet (a p.val.1) (a p.val.2) ≠ 0 := by
  rw [ae_all_iff]
  intro p
  exact ae_direction_det_ne m _ _ p.property.ne'

def collisionRegion (m : ℕ) (r : ℝ) : Set (Directions (m + 1)) :=
  {a | ∀ j : Fin m, ‖rowDet (a 0) (a j.succ)‖ ≤ r}

theorem collisionRegion_measure_lower (m : ℕ) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (directionDiskConstant * ENNReal.ofReal (r ^ 2)) ^ m ≤
      directionProduct (m + 1) (collisionRegion m r) := by
  let S : Set (RowDirection × Directions m) :=
    {p | ∀ j : Fin m, ‖rowDet p.1 (p.2 j)‖ ≤ r}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : RowDirection × Directions m | ∀ j : Fin m, ‖rowDet p.1 (p.2 j)‖ ≤ r}
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    have hcoord : Measurable (fun p : RowDirection × Directions m => (p.1, p.2 j)) :=
      measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact measurableSet_le (measurable_det_direction.comp hcoord).norm measurable_const
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => RowDirection) 0
  have hp : MeasurePreserving e (directionProduct (m + 1))
      (gaussianDirection.prod (directionProduct m)) :=
    measurePreserving_piFinSuccAbove (fun _ => gaussianDirection) 0
  have hSlice (x : RowDirection) : (Prod.mk x) ⁻¹' S =
      pi univ (fun _ : Fin m => {y : RowDirection | ‖rowDet x y‖ ≤ r}) := by
    ext f
    simp [S]
  have hpre : e ⁻¹' S = collisionRegion m r := rfl
  rw [← hpre, ← Measure.map_apply e.measurable hS, hp.map_eq, Measure.prod_apply hS]
  calc
    _ = ∫⁻ _ : RowDirection, (directionDiskConstant * ENNReal.ofReal (r ^ 2)) ^ m
        ∂gaussianDirection := by simp
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [hSlice]
      change _ ≤ Measure.pi (fun _ : Fin m => gaussianDirection)
        (pi univ (fun _ : Fin m => {y : RowDirection | ‖rowDet x y‖ ≤ r}))
      rw [Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
      exact gaussianDirection_det_disk_lower x r hr hr1


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Metric
open scoped BigOperators ENNReal

theorem norm_direction_det_le_one (u v : RowDirection) : ‖rowDet u v‖ ≤ 1 := by
  have hu1 : ‖(u : ComplexRow)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hv1 : ‖(v : ComplexRow)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hu : (u : ComplexRow) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  let e := rowRotation u hu
  have h : (e v).snd = rowDet u v := by
    rw [show (e v).snd = _ from rowRotation_snd u hu v, hu1, Complex.ofReal_one, div_one]
    rfl
  rw [← h, ← hv1, ← e.norm_map (v : ComplexRow)]
  exact WithLp.norm_snd_le ℂ (e v)

noncomputable def angularMonomial {n : ℕ} (e : Pair n → ℕ) (a : Directions n) : ℝ :=
  ∏ p : Pair n, ‖rowDet (a p.val.1) (a p.val.2)‖ ^ (2 * (e p : ℝ))

theorem angularMonomial_nonneg {n : ℕ} (e : Pair n → ℕ) (a : Directions n) :
    0 ≤ angularMonomial e a :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

theorem angularMonomial_le_one {n : ℕ} (e : Pair n → ℕ) (a : Directions n) :
    angularMonomial e a ≤ 1 := by
  calc
    _ ≤ ∏ _ : Pair n, (1 : ℝ) := Finset.prod_le_prod
      (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun p _ =>
        Real.rpow_le_one (norm_nonneg _) (norm_direction_det_le_one _ _) (by positivity))
    _ = _ := by simp

theorem measurable_angularMonomial {n : ℕ} (e : Pair n → ℕ) :
    Measurable (angularMonomial e) := by
  apply Finset.measurable_prod
  intro p _
  have hc : Continuous (fun a : Directions n =>
      ((a p.val.1 : ComplexRow), (a p.val.2 : ComplexRow))) :=
    (continuous_subtype_val.comp (continuous_apply p.val.1)).prodMk
      (continuous_subtype_val.comp (continuous_apply p.val.2))
  exact (continuous_rowDet.comp hc).norm.measurable.pow_const _

theorem integrable_angularMonomial {n : ℕ} (e : Pair n → ℕ) :
    Integrable (angularMonomial e) (directionProduct n) := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_angularMonomial e).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun a => by
    rw [Real.norm_eq_abs, abs_of_nonneg (angularMonomial_nonneg e a)]
    exact angularMonomial_le_one e a

private theorem radial_product_for_edge_exponents {n : ℕ} (e : Pair n → ℕ) (r : Fin n → RowRadius) :
    (∏ p : Pair n, ((r p.val.1 : ℝ) ^ (2 * (e p : ℝ)) * (r p.val.2 : ℝ) ^ (2 * (e p : ℝ)))) =
      ∏ i : Fin n, (r i : ℝ) ^ (2 * (vertexDegree e i : ℝ)) := by
  classical
  let x (i : Fin n) := (r i : ℝ) ^ (2 : ℝ)
  have hx (i : Fin n) (k : ℕ) : (r i : ℝ) ^ (2 * (k : ℝ)) = x i ^ k :=
    Real.rpow_mul_natCast (r i).property.le _ _
  have h (p : Pair n) : x p.val.1 ^ e p * x p.val.2 ^ e p =
      ∏ i : Fin n, x i ^ (if p.val.1 = i ∨ p.val.2 = i then e p else 0) := by
    have hstep (i : Fin n) :
        x i ^ (if p.val.1 = i ∨ p.val.2 = i then e p else 0) =
          (if p.val.1 = i then x i ^ e p else 1) *
            (if p.val.2 = i then x i ^ e p else 1) := by
      by_cases h1 : p.val.1 = i <;> by_cases h2 : p.val.2 = i
      · exact (p.property.ne (h1.trans h2.symm)).elim
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hstep, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
  simp_rw [hx, h]
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum, vertexDegree]

set_option maxHeartbeats 500000 in
theorem integral_angularMonomial_eq_moment {n : ℕ} (e : Pair n → ℕ) :
    (∫ a, angularMonomial e a ∂directionProduct n) = angularMoment e := by
  let μ := Measure.pi (fun _ : Fin n => gaussianRadius)
  let R (r : Fin n → RowRadius) :=
    ∏ i, ENNReal.ofReal ((r i : ℝ) ^ (2 * (vertexDegree e i : ℝ)))
  let A (a : Directions n) := ENNReal.ofReal (angularMonomial e a)
  let F (a : Vectors n) :=
    ENNReal.ofReal (∏ p : Pair n, ‖determinant a p‖ ^ (2 * (e p : ℝ)))
  have hR : Measurable R := by
    apply Finset.measurable_prod
    intro i _
    have h : Measurable (fun r : Fin n → RowRadius => (r i : ℝ)) :=
      measurable_subtype_coe.comp (measurable_pi_apply i)
    exact (h.pow_const _).ennreal_ofReal
  have hF : Measurable F := by
    apply Measurable.ennreal_ofReal
    apply Finset.measurable_prod
    intro p _
    have hd : Continuous (fun a : Vectors n => determinant a p) := by
      unfold determinant
      fun_prop
    exact hd.norm.measurable.pow_const _
  have hA : Measurable A := (measurable_angularMonomial e).ennreal_ofReal
  have hpoint (p : Directions n × (Fin n → RowRadius)) : F (vectorsFromPolar p) = A p.1 * R p.2 := by
    have hq (q : Pair n) :
        ‖determinant (vectorsFromPolar p) q‖ ^ (2 * (e q : ℝ)) =
          ‖rowDet (p.1 q.val.1) (p.1 q.val.2)‖ ^ (2 * (e q : ℝ)) *
          ((p.2 q.val.1 : ℝ) ^ (2 * (e q : ℝ)) * (p.2 q.val.2 : ℝ) ^ (2 * (e q : ℝ))) := by
      rw [norm_determinant_vectorsFromPolar,
        Real.mul_rpow (mul_nonneg (norm_nonneg _) (p.2 q.val.1).property.le) (p.2 q.val.2).property.le,
        Real.mul_rpow (norm_nonneg _) (p.2 q.val.1).property.le, mul_assoc]
    simp only [F, hq, A, angularMonomial, R]
    rw [Finset.prod_mul_distrib, radial_product_for_edge_exponents,
      ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.rpow_nonneg (p.2 i).property.le _)]
  have hprod : (∫⁻ a, A a ∂directionProduct n) * (∫⁻ r, R r ∂μ) =
      (gaussianMoment e : ℝ≥0∞) := by
    rw [← lintegral_prod_mul hA.aemeasurable hR.aemeasurable]
    calc
      _ = ∫⁻ p, F (vectorsFromPolar p) ∂(directionProduct n).prod μ :=
        lintegral_congr fun p => (hpoint p).symm
      _ = ∫⁻ a, F a ∂gaussianVectors n :=
        (vectorsFromPolar_measurePreserving n).lintegral_comp hF
      _ = _ := mehta_mixed_moment e
  have hRadius :
      (∫⁻ r, R r ∂μ) = ∏ i : Fin n, (↑(vertexDegree e i + 1).factorial : ℝ≥0∞) := by
    unfold R μ
    rw [lintegral_piFin_prod gaussianRadius _
      (fun _ => (measurable_subtype_coe.pow_const _).ennreal_ofReal)]
    apply Finset.prod_congr rfl
    intro i _
    have hi := lintegral_gaussianRadius_moment (vertexDegree e i : ℝ)
      (by linarith [Nat.cast_nonneg (α := ℝ) (vertexDegree e i)])
    rw [hi, show (vertexDegree e i : ℝ) + 2 = ((vertexDegree e i + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, ENNReal.ofReal_natCast]
  have hreal := congrArg ENNReal.toReal (hprod.trans (by rfl))
  rw [hRadius, ENNReal.toReal_mul, ENNReal.toReal_prod] at hreal
  simp only [ENNReal.toReal_natCast] at hreal
  have hden : (∏ i : Fin n, ((vertexDegree e i + 1).factorial : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast (Nat.factorial_ne_zero _)
  rw [angularMoment, eq_div_iff hden, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (angularMonomial_nonneg e)) (measurable_angularMonomial e).aestronglyMeasurable]
  exact hreal


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory
open scoped BigOperators

noncomputable def binomialPartial (γ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), generalizedChoose γ k * (x - 1) ^ k

theorem coefficient_sum_eq_binomialPartial (γ x : ℝ) (m : ℕ) :
    (∑ j : Fin (m + 1), coefficient γ m j * x ^ (j : ℕ)) = binomialPartial γ m x := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => coefficient γ m j * x ^ j)]
  unfold coefficient binomialPartial
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := by simpa using Finset.mem_range.mp hk
  have hsub : Finset.range (k + 1) ⊆ Finset.range (m + 1) := Finset.range_mono (by omega)
  calc
    _ = ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k + j) * generalizedChoose γ k * ↑(k.choose j) * x ^ j := by
      symm
      apply Finset.sum_subset hsub
      intro j _ hj
      have hjk : k < j := by simpa using hj
      rw [Nat.choose_eq_zero_of_lt hjk]
      simp
    _ = generalizedChoose γ k * (x - 1) ^ k := by
      rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := by simpa using Finset.mem_range.mp hj
      have hadd : k + j = k - j + 2 * j := by omega
      rw [hadd, pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one]
      ring

noncomputable def binomialAngularProduct (n : ℕ) (γ : ℝ) (m : ℕ) (a : Directions n) : ℝ :=
  ∏ p : Pair n, binomialPartial γ m (‖rowDet (a p.val.1) (a p.val.2)‖ ^ 2)

private noncomputable def mixedCoefficients {n : ℕ} (γ : ℝ) (m : ℕ) (e : Pair n → Fin (m + 1)) : ℝ :=
  ∏ p : Pair n, coefficient γ m (e p)

theorem binomialAngularProduct_eq_sum (n : ℕ) (γ : ℝ) (m : ℕ) (a : Directions n) :
    binomialAngularProduct n γ m a =
      ∑ e : Pair n → Fin (m + 1), mixedCoefficients γ m e *
        angularMonomial (fun p => (e p).val) a := by
  classical
  unfold binomialAngularProduct
  simp_rw [← coefficient_sum_eq_binomialPartial]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro e _
  unfold mixedCoefficients angularMonomial
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [Real.rpow_mul_natCast (norm_nonneg _) _ _, Real.rpow_two]

theorem integrable_binomialAngularProduct (n : ℕ) (γ : ℝ) (k : ℕ) :
    Integrable (binomialAngularProduct n γ k) (directionProduct n) := by
  classical
  have h : Integrable (fun a : Directions n => ∑ e : Pair n → Fin (k + 1),
      mixedCoefficients γ k e * angularMonomial (fun p => (e p).val) a) (directionProduct n) :=
    integrable_finsetSum _ (fun e _ =>
      (integrable_angularMonomial (fun p : Pair n => (e p).val)).const_mul _)
  exact h.congr (Filter.Eventually.of_forall fun a => (binomialAngularProduct_eq_sum n γ k a).symm)

theorem approximation_eq_integral (n : ℕ) (γ : ℝ) (m : ℕ) :
    approximation n γ m = ∫ a, binomialAngularProduct n γ m a ∂directionProduct n := by
  classical
  simp_rw [binomialAngularProduct_eq_sum]
  rw [integral_finsetSum _ (fun e _ =>
    (integrable_angularMonomial (fun p : Pair n => (e p).val)).const_mul _)]
  simp_rw [integral_const_mul, integral_angularMonomial_eq_moment]
  unfold approximation mixedCoefficients
  apply Finset.sum_congr rfl
  intro e _
  exact mul_comm _ _


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open Metric
open scoped ComplexConjugate BigOperators

private theorem rowRotation_fst (x : ComplexRow) (hx : x ≠ 0) (y : ComplexRow) :
    (rowRotation x hx y).fst = (conj x.fst * y.fst + conj x.snd * y.snd) / (‖x‖ : ℂ) := rfl

theorem norm_rowDet_triangle (x u v : RowDirection) :
    ‖rowDet u v‖ ≤ ‖rowDet x u‖ + ‖rowDet x v‖ := by
  have hx1 : ‖(x : ComplexRow)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hx : (x : ComplexRow) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx1
    exact zero_ne_one hx1
  let e := rowRotation x hx
  have hfst (y : ComplexRow) : (e y).fst =
      conj (x : ComplexRow).fst * y.fst + conj (x : ComplexRow).snd * y.snd := by
    rw [show (e y).fst = _ from rowRotation_fst x hx y, hx1, Complex.ofReal_one, div_one]
  have hsnd (y : ComplexRow) : (e y).snd = rowDet x y := by
    rw [show (e y).snd = _ from rowRotation_snd x hx y, hx1, Complex.ofReal_one, div_one]
    rfl
  have hn : (x : ComplexRow).fst * conj (x : ComplexRow).fst +
      (x : ComplexRow).snd * conj (x : ComplexRow).snd = 1 := by
    rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, ← WithLp.prod_norm_sq_eq_of_L2, hx1]
    simp
  have hdet : rowDet (e u) (e v) = rowDet u v := by
    unfold rowDet at *
    rw [hfst, hfst, hsnd, hsnd]
    calc
      _ = (((x : ComplexRow).fst * conj (x : ComplexRow).fst +
          (x : ComplexRow).snd * conj (x : ComplexRow).snd)) *
          ((u : ComplexRow).fst * (v : ComplexRow).snd - (u : ComplexRow).snd * (v : ComplexRow).fst) := by ring
      _ = _ := by rw [hn, one_mul]
  have hle (y : RowDirection) : ‖(e y).fst‖ ≤ 1 := by
    have hy : ‖(y : ComplexRow)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    simpa [e.norm_map, hy] using WithLp.norm_fst_le ℂ (e y)
  rw [← hdet, rowDet]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hsnd, hsnd]
  have h1 := mul_le_of_le_one_left (norm_nonneg (rowDet x v)) (hle u)
  have h2 := mul_le_of_le_one_right (norm_nonneg (rowDet x u)) (hle v)
  linarith

theorem twice_card_pair (n : ℕ) : 2 * Fintype.card (Pair n) = n * (n - 1) := by
  classical
  let f (_ _ : Fin n) := Multiplicative.ofAdd (1 : ℕ)
  have h := congrArg Multiplicative.toAdd (prod_offdiag_eq_pairs f)
  simp only [toAdd_prod, toAdd_mul, f,
    toAdd_ofAdd, Nat.reduceAdd] at h
  have hrow (i : Fin n) :
      (∑ j : Fin n, (if j = i then (1 : Multiplicative ℕ) else Multiplicative.ofAdd 1).toAdd) = n - 1 := by
    have hif (j : Fin n) :
        (if j = i then (1 : Multiplicative ℕ) else Multiplicative.ofAdd 1).toAdd =
          if j ≠ i then (1 : ℕ) else 0 := by by_cases hj : j = i <;> simp [hj]
    simp_rw [hif]
    rw [← Finset.sum_filter]
    have hfilter :
        (Finset.univ.filter (fun j : Fin n => j ≠ i)) = Finset.univ.erase i := by
      ext j
      simp
    rw [hfilter]
    simp [Finset.card_erase_of_mem]
  simp_rw [hrow] at h
  simpa [mul_comm] using h.symm


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable def angularReal {n : ℕ} (γ : ℝ) (a : Directions n) : ℝ :=
  ∏ p : Pair n, ‖rowDet (a p.val.1) (a p.val.2)‖ ^ (2 * γ)

theorem angularReal_nonneg {n : ℕ} (γ : ℝ) (a : Directions n) : 0 ≤ angularReal γ a :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

theorem measurable_angularReal {n : ℕ} (γ : ℝ) : Measurable (angularReal (n := n) γ) := by
  apply Finset.measurable_prod
  intro p _
  have h : Continuous (fun a : Directions n =>
      ((a p.val.1 : ComplexRow), (a p.val.2 : ComplexRow))) :=
    (continuous_subtype_val.comp (continuous_apply p.val.1)).prodMk
      (continuous_subtype_val.comp (continuous_apply p.val.2))
  exact (continuous_rowDet.comp h).norm.measurable.pow_const _

private theorem angularReal_ge_collision (m : ℕ) (γ : ℝ)
    (hγ : γ ≤ -(2 : ℝ) / ((m + 1 : ℕ) : ℝ)) (r : ℝ) (hr : 0 < r) (hr2 : 2 * r ≤ 1)
    (a : Directions (m + 1)) (ha : a ∈ collisionRegion m r)
    (ha0 : ∀ p : Pair (m + 1), rowDet (a p.val.1) (a p.val.2) ≠ 0) :
    (2 * r) ^ (-(2 * (m : ℝ))) ≤ angularReal γ a := by
  have hn : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcrit : 2 * γ ≤ -(4 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hn] at hγ ⊢
    nlinarith
  have hg : 2 * γ ≤ 0 := hcrit.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn.le)
  have hclose (i : Fin (m + 1)) : ‖rowDet (a 0) (a i)‖ ≤ r := by
    induction i using Fin.cases with
    | zero => simpa [rowDet, mul_comm] using hr.le
    | succ j => exact ha j
  have hdiam (i j : Fin (m + 1)) : ‖rowDet (a i) (a j)‖ ≤ 2 * r := by
    linarith only [norm_rowDet_triangle (a 0) (a i) (a j), hclose i, hclose j]
  have hcard : (2 : ℝ) * Fintype.card (Pair (m + 1)) = ((m + 1 : ℕ) : ℝ) * m := by
    exact_mod_cast (show 2 * Fintype.card (Pair (m + 1)) = (m + 1) * m by
      simpa using twice_card_pair (m + 1))
  have hn0 := hn.ne'
  have he : (-(4 : ℝ) / ((m + 1 : ℕ) : ℝ)) * (Fintype.card (Pair (m + 1)) : ℝ) =
      -(2 * (m : ℝ)) := by
    field_simp
    nlinarith only [hcard]
  have hr0 : 0 < 2 * r := by positivity
  calc
    _ = ∏ _ : Pair (m + 1), (2 * r) ^ (-(4 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
        ← Real.rpow_mul hr0.le, he]
    _ ≤ angularReal γ a := by
      apply Finset.prod_le_prod
      · intro p _
        exact Real.rpow_nonneg hr0.le _
      · intro p _
        exact (Real.rpow_le_rpow_of_exponent_ge hr0 hr2 hcrit).trans
          (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (ha0 p)) (hdiam _ _) hg)

private theorem integral_reciprocal_top :
    (∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal (t ^ (-1 : ℝ))) = ⊤ := by
  by_contra h
  have hf : Measurable (fun t : ℝ => t ^ (-1 : ℝ)) := measurable_id.pow_const _
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 1)] (fun t : ℝ => t ^ (-1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one ht)) _
  have hi : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi 1) volume :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr h)⟩
  have hlt := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hi
  exact lt_irrefl _ hlt

private theorem angular_tail_lower (m : ℕ) (hm : 0 < m) (γ : ℝ)
    (hγ : γ ≤ -(2 : ℝ) / ((m + 1 : ℕ) : ℝ)) (t : ℝ) (ht : 1 < t) :
    (directionDiskConstant ^ m *
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * (m : ℝ)))) * ENNReal.ofReal (t ^ (-1 : ℝ)) ≤
      directionProduct (m + 1) {a | t ≤ angularReal γ a} := by
  let d := 2 * (m : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have ht0 : 0 < t := zero_lt_one.trans ht
  let r := t ^ (-d⁻¹) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have htwo : 2 * r = t ^ (-d⁻¹) := by dsimp [r]; ring
  have hr2 : 2 * r ≤ 1 := by
    rw [htwo]
    apply Real.rpow_le_one_of_one_le_of_nonpos ht.le
    exact neg_nonpos.mpr (inv_nonneg.mpr hd.le)
  have hr1 : r ≤ 1 := by linarith
  have hpow : (2 * r) ^ (-d) = t := by
    rw [htwo, ← Real.rpow_mul ht0.le,
      show -d⁻¹ * -d = 1 by rw [neg_mul_neg, inv_mul_cancel₀ hd.ne'], Real.rpow_one]
  have hcoeff : (directionDiskConstant * ENNReal.ofReal (r ^ 2)) ^ m =
      (directionDiskConstant ^ m * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d)) *
        ENNReal.ofReal (t ^ (-1 : ℝ)) := by
    rw [mul_pow, ← ENNReal.ofReal_pow (sq_nonneg r), ← pow_mul, ← Real.rpow_natCast,
      Nat.cast_mul, Nat.cast_ofNat]
    change directionDiskConstant ^ m * ENNReal.ofReal (r ^ d) = _
    have hh : r ^ d = (2 : ℝ)⁻¹ ^ d * t ^ (-1 : ℝ) := by
      rw [show r = (2 : ℝ)⁻¹ * t ^ (-d⁻¹) by dsimp [r]; ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg ht0.le _),
        ← Real.rpow_mul ht0.le, show -d⁻¹ * d = -1 by rw [neg_mul, inv_mul_cancel₀ hd.ne']]
    rw [hh, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), mul_assoc]
  rw [← hcoeff]
  refine (collisionRegion_measure_lower m r hr hr1).trans (measure_mono_ae ?_)
  filter_upwards [ae_direction_all_dets_ne m] with a ha0 ha
  change t ≤ angularReal γ a
  rw [← hpow]
  exact angularReal_ge_collision m γ hγ r hr hr2 a ha ha0

theorem angularWeight_lintegral_top (m : ℕ) (hm : 0 < m) (γ : ℝ)
    (hγ : γ ≤ -(2 : ℝ) / ((m + 1 : ℕ) : ℝ)) :
    (∫⁻ a, angularWeight γ a ∂directionProduct (m + 1)) = ⊤ := by
  have h := lintegral_eq_lintegral_meas_le (directionProduct (m + 1))
    (Filter.Eventually.of_forall (angularReal_nonneg γ)) (measurable_angularReal γ).aemeasurable
  change (∫⁻ a, ENNReal.ofReal (angularReal γ a) ∂directionProduct (m + 1)) = ⊤
  rw [h]
  let K := directionDiskConstant ^ m * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (2 * (m : ℝ)))
  have hK : K ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero _ directionDiskConstant_pos.ne')
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  apply top_unique
  calc
    ⊤ = ∫⁻ t : ℝ in Ioi 1, K * ENNReal.ofReal (t ^ (-1 : ℝ)) := by
      have ht : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-1 : ℝ))) :=
        (measurable_id.pow_const _).ennreal_ofReal
      rw [lintegral_const_mul K ht, integral_reciprocal_top, ENNReal.mul_top hK]
    _ ≤ ∫⁻ t : ℝ in Ioi 1, directionProduct (m + 1) {a | t ≤ angularReal γ a} :=
      setLIntegral_mono' measurableSet_Ioi (fun t ht => angular_tail_lower m hm γ hγ t ht)
    _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi (by norm_num))


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open Filter Metric MeasureTheory
open scoped BigOperators Topology

theorem generalizedChoose_eq_ringChoose (γ : ℝ) (k : ℕ) :
    generalizedChoose γ k = Ring.choose γ k := by
  have h (n : ℕ) : (descPochhammer ℤ n).smeval γ =
      ∏ i ∈ Finset.range n, (γ - (i : ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_natCast,
        Finset.prod_range_succ, ih]
  rw [generalizedChoose, Ring.choose_eq_smul, h, smul_eq_mul, div_eq_mul_inv, mul_comm]

noncomputable def binomialTerm (γ x : ℝ) (k : ℕ) : ℝ :=
  generalizedChoose γ k * (x - 1) ^ k

theorem binomialTerm_hasSum (γ x : ℝ) (hx₁ : 0 < x) (hx₂ : x ≤ 1) :
    HasSum (binomialTerm γ x) (x ^ γ) := by
  have hb : x - 1 ∈ eball (0 : ℝ) 1 := by
    simp only [mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs]
    rw [abs_of_nonpos (sub_nonpos.mpr hx₂)]
    exact (ENNReal.ofReal_lt_one).2 (by linarith)
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := γ)).hasSum_sub hb
  change HasSum (fun k => generalizedChoose γ k * (x - 1) ^ k) (x ^ γ)
  simp_rw [generalizedChoose_eq_ringChoose]
  simpa only [sub_zero, binomialSeries_apply, List.prod_ofFn, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, show 1 + (x - 1) = x by ring] using h

theorem binomialTerm_nonneg (γ x : ℝ) (hγ : γ ≤ 0) (hx : x ≤ 1) (k : ℕ) :
    0 ≤ binomialTerm γ x k := by
  have hf (i : ℕ) (hi : i ∈ Finset.range k) : 0 ≤ (γ - (i : ℝ)) * (x - 1) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith)
  rw [binomialTerm, generalizedChoose, div_mul_eq_mul_div]
  rw [show (x - 1) ^ k = ∏ i ∈ Finset.range k, (x - 1) by simp,
    ← Finset.prod_mul_distrib]
  exact div_nonneg (Finset.prod_nonneg hf) (Nat.cast_nonneg _)

theorem binomialPartial_tendsto (γ x : ℝ) (hx₁ : 0 < x) (hx₂ : x ≤ 1) :
    Tendsto (fun m => ∑ k ∈ Finset.range (m + 1), binomialTerm γ x k) atTop (𝓝 (x ^ γ)) :=
  (binomialTerm_hasSum γ x hx₁ hx₂).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem binomialAngularProduct_tendsto_ae (m : ℕ) (γ : ℝ) :
    ∀ᵐ a ∂directionProduct (m + 1),
      Tendsto (fun k => binomialAngularProduct (m + 1) γ k a) atTop (𝓝 (angularReal γ a)) := by
  filter_upwards [ae_direction_all_dets_ne m] with a ha
  unfold binomialAngularProduct angularReal
  apply tendsto_finsetProd
  intro p _
  have h0 := norm_pos_iff.mpr (ha p)
  have h1 := norm_direction_det_le_one (a p.val.1) (a p.val.2)
  have h := binomialPartial_tendsto γ (‖rowDet (a p.val.1) (a p.val.2)‖ ^ 2)
    (by positivity) (pow_le_one₀ h0.le h1)
  change Tendsto
    (fun k => binomialPartial γ k (‖rowDet (a p.val.1) (a p.val.2)‖ ^ 2)) atTop _ at h
  rw [← Real.rpow_two, ← Real.rpow_mul h0.le] at h
  simpa only [Real.rpow_two] using h

theorem binomialAngularProduct_nonneg (n : ℕ) (γ : ℝ) (hγ : γ ≤ 0) (k : ℕ) (a : Directions n) :
    0 ≤ binomialAngularProduct n γ k a := by
  apply Finset.prod_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro j _
  exact binomialTerm_nonneg γ _ hγ (pow_le_one₀ (norm_nonneg _) (norm_direction_det_le_one _ _)) j

theorem binomialAngularProduct_monotone (n : ℕ) (γ : ℝ) (hγ : γ ≤ 0) (a : Directions n) :
    Monotone (fun k => binomialAngularProduct n γ k a) := by
  apply monotone_nat_of_le_succ
  intro k
  apply Finset.prod_le_prod
  · intro p _
    apply Finset.sum_nonneg
    intro j _
    exact binomialTerm_nonneg γ _ hγ (pow_le_one₀ (norm_nonneg _) (norm_direction_det_le_one _ _)) j
  · intro p _
    unfold binomialPartial
    rw [Finset.sum_range_succ (fun j =>
      generalizedChoose γ j * (‖rowDet (a p.val.1) (a p.val.2)‖ ^ 2 - 1) ^ j) (k + 1)]
    exact le_add_of_nonneg_right (binomialTerm_nonneg γ _ hγ
      (pow_le_one₀ (norm_nonneg _) (norm_direction_det_le_one _ _)) (k + 1))


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open Filter
open scoped BigOperators Topology

private theorem binomialTerm_succ (γ x : ℝ) (k : ℕ) :
    binomialTerm γ x (k + 1) =
      binomialTerm γ x k * ((γ - (k : ℝ)) * (x - 1) / ((k : ℝ) + 1)) := by
  unfold binomialTerm generalizedChoose
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem binomialPartial_uniform_bound_of_nonneg (γ : ℝ) (hγ : 0 ≤ γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ∀ x : ℝ, 0 < x → x ≤ 1 → |binomialPartial γ m x| ≤ B := by
  obtain ⟨K, hK⟩ := exists_nat_ge γ
  let C := ∑ j ∈ Finset.range (K + 1), |generalizedChoose γ j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨max C 1, le_max_of_le_left hC, ?_⟩
  intro m x hx0 hx1
  have hsmall (k : ℕ) (hk : k ≤ K) : |binomialPartial γ k x| ≤ C := by
    unfold binomialPartial
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans (Finset.sum_le_sum (fun j _ => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun j _ _ => abs_nonneg _))
    rw [abs_mul, abs_pow]
    have hx : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)
  by_cases hm : m ≤ K
  · exact (hsmall m hm).trans (le_max_left _ _)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hm)
  have hShift : Tendsto (fun j : ℕ => K + j) atTop atTop := by
    simpa only [add_comm K] using tendsto_add_atTop_nat K
  have hLimit : Tendsto (fun j => binomialPartial γ (K + j) x) atTop (𝓝 (x ^ γ)) :=
    (binomialPartial_tendsto γ x hx0 hx1).comp hShift
  have hLimit0 : 0 ≤ x ^ γ := Real.rpow_nonneg hx0.le _
  have hLimit1 : x ^ γ ≤ 1 := Real.rpow_le_one hx0.le hx1 hγ
  have hfactor (j : ℕ) :
      0 ≤ (γ - ((K + j : ℕ) : ℝ)) * (x - 1) / (((K + j : ℕ) : ℝ) + 1) := by
    have hk : (K : ℝ) ≤ ((K + j : ℕ) : ℝ) := by exact_mod_cast (show K ≤ K + j by omega)
    apply div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hK.trans hk))
      (sub_nonpos.mpr hx1))
    positivity
  have hstep (j : ℕ) :
      binomialPartial γ (K + (j + 1)) x =
        binomialPartial γ (K + j) x + binomialTerm γ x (K + (j + 1)) := by
    unfold binomialPartial binomialTerm
    exact Finset.sum_range_succ _ _
  by_cases hsign : 0 ≤ binomialTerm γ x K
  · have hterm (j : ℕ) : 0 ≤ binomialTerm γ x (K + j) := by
      induction j with
      | zero => simpa using hsign
      | succ j ih =>
        rw [Nat.add_succ, binomialTerm_succ]
        exact mul_nonneg ih (hfactor j)
    have hmono : Monotone (fun j => binomialPartial γ (K + j) x) :=
      monotone_nat_of_le_succ fun j => by rw [hstep]; exact le_add_of_nonneg_right (hterm _)
    apply abs_le.mpr
    constructor
    · have hl := (abs_le.mp (hsmall K le_rfl)).1
      have hh := hmono (Nat.zero_le j)
      simp only [Nat.add_zero] at hh
      linarith [le_max_left C 1]
    · exact ((hmono.ge_of_tendsto hLimit j).trans hLimit1).trans (le_max_right _ _)
  · have hterm (j : ℕ) : binomialTerm γ x (K + j) ≤ 0 := by
      induction j with
      | zero => simpa using (le_of_not_ge hsign)
      | succ j ih =>
        rw [Nat.add_succ, binomialTerm_succ]
        exact mul_nonpos_of_nonpos_of_nonneg ih (hfactor j)
    have hanti : Antitone (fun j => binomialPartial γ (K + j) x) :=
      antitone_nat_of_succ_le fun j => by rw [hstep]; exact add_le_of_nonpos_right (hterm _)
    apply abs_le.mpr
    constructor
    · linarith [hanti.le_of_tendsto hLimit j, le_max_right C 1]
    · have hh := hanti (Nat.zero_le j)
      simp only [Nat.add_zero] at hh
      exact hh.trans ((abs_le.mp (hsmall K le_rfl)).2.trans (le_max_left _ _))


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory
open scoped BigOperators ENNReal

theorem mehta_lt_top_of_threshold (n : ℕ) (hn : 2 ≤ n) (γ : ℝ)
    (hγ : -(2 : ℝ) / n < γ) : mehta n γ < ⊤ := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmul := (div_lt_iff₀ hpos).mp hγ
  let t := γ * ((n - 1 : ℕ) : ℝ)
  have ht : -2 < t := by
    dsimp only [t]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    by_cases h : 0 ≤ γ
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have h0 := mul_nonneg h (sub_nonneg.mpr hn1)
      linarith
    · nlinarith
  have hf : Measurable (fun r : RowRadius => ENNReal.ofReal ((r : ℝ) ^ (2 * t))) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  rw [mehta_polar_factor]
  apply ENNReal.mul_lt_top (angularWeight_lintegral_lt_top n (by omega) γ hγ)
  have he : (2 * γ * ((n - 1 : ℕ) : ℝ)) = 2 * t := by dsimp [t]; ring
  simp only [he]
  rw [lintegral_piFin_prod gaussianRadius
    (fun _ r => ENNReal.ofReal ((r : ℝ) ^ (2 * t))) (fun _ => hf)]
  apply ENNReal.prod_lt_top
  intro i _
  rw [lintegral_gaussianRadius_moment t ht]
  simp


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Set
open scoped BigOperators ENNReal

private theorem polar_radial_product_pos (n : ℕ) (s : ℝ) :
    0 < ∫⁻ r : Fin n → RowRadius, (∏ i : Fin n, ENNReal.ofReal ((r i : ℝ) ^ s))
      ∂Measure.pi (fun _ => gaussianRadius) := by
  let f (r : Fin n → RowRadius) := ∏ i, ENNReal.ofReal ((r i : ℝ) ^ s)
  have hf : Measurable f := by
    have h : Measurable (fun r : RowRadius => ENNReal.ofReal ((r : ℝ) ^ s)) :=
      (measurable_subtype_coe.pow_const _).ennreal_ofReal
    exact Finset.measurable_prod (Finset.univ : Finset (Fin n)) fun i _ =>
      h.comp (measurable_pi_apply i)
  change 0 < ∫⁻ r, f r ∂Measure.pi (fun _ => gaussianRadius)
  rw [lintegral_pos_iff_support hf]
  have h : Function.support f = univ := by
    ext r
    simp only [Function.mem_support, mem_univ, iff_true]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos (r i).property _)
  rw [h, measure_univ]
  norm_num

theorem mehta_eq_top_of_threshold (n : ℕ) (hn : 2 ≤ n) (γ : ℝ)
    (hγ : γ ≤ -(2 : ℝ) / n) : mehta n γ = ⊤ := by
  cases n with
  | zero => omega
  | succ m =>
    rw [mehta_polar_factor]
    change (∫⁻ a, angularWeight γ a ∂directionProduct (m + 1)) *
      (∫⁻ r : Fin (m + 1) → RowRadius,
        (∏ i : Fin (m + 1), ENNReal.ofReal ((r i : ℝ) ^ (2 * γ * (((m + 1) - 1 : ℕ) : ℝ))))
          ∂Measure.pi (fun _ => gaussianRadius)) = ⊤
    rw [angularWeight_lintegral_top m (by omega) γ hγ,
      ENNReal.top_mul (polar_radial_product_pos _ _).ne']

theorem mehta_lt_top_iff_threshold (n : ℕ) (hn : 2 ≤ n) (γ : ℝ) :
    mehta n γ < ⊤ ↔ -(2 : ℝ) / n < γ := by
  refine ⟨fun h => ?_, mehta_lt_top_of_threshold n hn γ⟩
  by_contra! hγ
  rw [mehta_eq_top_of_threshold n hn γ hγ] at h
  exact lt_irrefl _ h


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory Complex
open scoped BigOperators ENNReal

private theorem eval_determinantProduct {n : ℕ} (k : ℕ) (z : Vectors n) :
    (determinantProduct (fun _ : Pair n => k)).eval₂ (Int.castRingHom ℂ)
      (fun ij => z ij.1 ij.2) = ∏ p : Pair n, determinant z p ^ k := by
  change MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun ij : Fin n × Fin 2 => z ij.1 ij.2) _ = _
  simp only [determinantProduct, map_prod, map_pow, map_sub, map_mul,
    MvPolynomial.eval₂Hom_X', determinant]

theorem mehta_nat_verified (n k : ℕ) :
    mehta n (k : ℝ) = (gaussianMoment (fun _ : Pair n => k) : ℝ≥0∞) := by
  let P := determinantProduct (fun _ : Pair n => k)
  let F (z : Vectors n) := ‖P.eval₂ (Int.castRingHom ℂ) (fun ij => z ij.1 ij.2)‖ ^ 2
  have hF (z : Vectors n) : F z = ∏ p : Pair n, ‖determinant z p‖ ^ (2 * (k : ℝ)) := by
    simp only [F, P, eval_determinantProduct, norm_prod, norm_pow, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p _
    rw [Real.rpow_mul (norm_nonneg _) _ _, Real.rpow_two, Real.rpow_natCast,
      ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hnonneg : ∀ᵐ z ∂(gaussianVectors n), 0 ≤ F z :=
    Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  have hInt := integrable_gaussianVectors_polynomial_sq_norm P
  have hC := gaussianVectors_polynomial_sq_norm P
  have hReal : (∫ z, F z ∂(gaussianVectors n)) =
      (gaussianMoment (fun _ : Pair n => k) : ℝ) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    change (∫ z : Vectors n, (F z : ℂ) ∂(gaussianVectors n)) = _
    rw [hC]
    simp only [gaussianMoment, Complex.ofReal_natCast]
    push_cast
    change _ = ∑ a ∈ P.support, (↑((P.coeff a).natAbs) : ℂ) ^ 2 *
      ∏ ij : Fin n × Fin 2, ((a ij).factorial : ℂ)
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    have hsq : (↑((P.coeff a).natAbs) : ℤ) ^ 2 = (P.coeff a) ^ 2 := by
      rw [pow_two, ← Int.natCast_mul, Int.natAbs_mul_self, pow_two]
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (fun m : ℤ => (m : ℂ)) hsq.symm
  unfold mehta
  simp_rw [← hF]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnonneg, hReal, ENNReal.ofReal_natCast]


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open scoped BigOperators ENNReal
open MvPolynomial

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Fin 2) ℤ

private theorem determinantProduct_one_eq_det (n : ℕ) :
    determinantProduct (fun _ : Pair n => 1) =
      (Matrix.projVandermonde (fun i : Fin n => (X (i, 1) : Poly n))
        (fun i => X (i, 0))).det := by
  classical
  rw [Matrix.det_projVandermonde]
  let f (p : Fin n × Fin n) : Poly n :=
    X (p.1, 0) * X (p.2, 1) - X (p.1, 1) * X (p.2, 0)
  let s : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2)
  have hs (p : Fin n × Fin n) : p ∈ s ↔ p.1 < p.2 := by simp [s]
  calc
    _ = ∏ p : Pair n, f p.val := by simp [determinantProduct, f]
    _ = ∏ p ∈ s, f p := (Finset.prod_subtype s hs f).symm
    _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f (i, j) := by
      simp only [s, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_filter]
      apply Finset.prod_congr (by ext j; simp)
      intro j _
      rfl
    _ = _ := by simp only [f, mul_comm]

private noncomputable def permExponents {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Fin n × Fin 2 →₀ ℕ :=
  ∑ i : Fin n, (Finsupp.single (i, 1) (σ.symm i : ℕ) +
    Finsupp.single (i, 0) (σ.symm i).rev.val)

private theorem permExponents_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permExponents σ (i, 1) = (σ.symm i : ℕ) := by
  classical
  simp [permExponents, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]

private theorem permExponents_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permExponents σ (i, 0) = (σ.symm i).rev.val := by
  classical
  simp [permExponents, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq, -Fin.val_rev]

private theorem permExponents_injective (n : ℕ) :
    Function.Injective (permExponents (n := n)) := by
  intro σ τ h
  have he : σ.symm = τ.symm := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    have hi := congrArg (fun e : Fin n × Fin 2 →₀ ℕ => e (i, 1)) h
    simpa only [permExponents_one] using hi
  simpa using congrArg Equiv.symm he

private theorem vandermonde_term {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, Matrix.projVandermonde (fun j : Fin n => (X (j, 1) : Poly n))
      (fun j => X (j, 0)) (σ i) i) = monomial (permExponents σ) (1 : ℤ) := by
  classical
  simp only [Matrix.projVandermonde_apply]
  rw [← σ.symm.prod_comp (fun i : Fin n =>
    (X (σ i, 1) : Poly n) ^ i.val * X (σ i, 0) ^ i.rev.val)]
  simp only [Equiv.apply_symm_apply, X_pow_eq_monomial,
    monomial_mul, one_mul, ← monomial_sum_one, permExponents]

private noncomputable def permSign {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℤ :=
  (Equiv.Perm.sign σ : ℤ)

private theorem permSign_natAbs {n : ℕ} (σ : Equiv.Perm (Fin n)) : (permSign σ).natAbs = 1 := by
  exact Int.natAbs_of_isUnit (Equiv.Perm.sign σ).isUnit

private theorem permSign_ne_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : permSign σ ≠ 0 := by
  exact (Equiv.Perm.sign σ).ne_zero

private theorem determinantProduct_one_expansion (n : ℕ) :
    determinantProduct (fun _ : Pair n => 1) =
      ∑ σ : Equiv.Perm (Fin n), monomial (permExponents σ) (permSign σ) := by
  classical
  rw [determinantProduct_one_eq_det, Matrix.det_apply]
  simp only [vandermonde_term, Units.smul_def, smul_monomial, smul_eq_mul, mul_one, permSign]

private theorem determinantProduct_one_coeff (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    (determinantProduct (fun _ : Pair n => 1)).coeff (permExponents τ) = permSign τ := by
  classical
  rw [determinantProduct_one_expansion, coeff_sum]
  rw [Finset.sum_eq_single_of_mem τ (Finset.mem_univ _)]
  · simp
  · intro σ _ hστ
    rw [coeff_monomial, if_neg (fun h => hστ (permExponents_injective n h))]

private theorem determinantProduct_one_support (n : ℕ) :
    (determinantProduct (fun _ : Pair n => 1)).support =
      Finset.univ.image (permExponents (n := n)) := by
  classical
  ext a
  rw [mem_support_iff, Finset.mem_image]
  constructor
  · contrapose!
    intro h
    rw [determinantProduct_one_expansion, coeff_sum]
    refine Finset.sum_eq_zero (fun σ hσ => ?_)
    rw [coeff_monomial, if_neg (h σ hσ)]
  · rintro ⟨σ, _, rfl⟩
    rw [determinantProduct_one_coeff]
    exact permSign_ne_zero σ

private theorem permExponents_factorials (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∏ i : Fin n × Fin 2, (permExponents σ i).factorial) =
      (∏ j ∈ Finset.range n, j.factorial) ^ 2 := by
  classical
  simp only [← Finset.univ_product_univ, Finset.prod_product, Fin.prod_univ_two,
    permExponents_zero, permExponents_one, Finset.prod_mul_distrib]
  rw [σ.symm.prod_comp (fun i : Fin n => i.rev.val.factorial),
    σ.symm.prod_comp (fun i : Fin n => i.val.factorial)]
  have hrev := Equiv.prod_comp (Fin.revPerm (n := n)) (fun i : Fin n => i.val.factorial)
  change (∏ i : Fin n, i.rev.val.factorial) = _ at hrev
  rw [hrev, ← pow_two, Fin.prod_univ_eq_prod_range]

theorem gaussianMoment_one_verified (n : ℕ) :
    gaussianMoment (fun _ : Pair n => 1) =
      n.factorial * (∏ j ∈ Finset.range n, j.factorial) ^ 2 := by
  classical
  unfold gaussianMoment
  dsimp only
  rw [determinantProduct_one_support, Finset.sum_image (permExponents_injective n).injOn]
  simp [determinantProduct_one_coeff, permSign_natAbs, permExponents_factorials,
    Fintype.card_perm, Fintype.card_fin]

theorem mehta_one_verified (n : ℕ) :
    mehta n 1 = ((n.factorial * (∏ j ∈ Finset.range n, j.factorial) ^ 2 : ℕ) : ℝ≥0∞) := by
  simpa [gaussianMoment_one_verified] using mehta_nat_verified n 1


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open MeasureTheory
open scoped ENNReal BigOperators

private theorem lintegral_complexGaussian_radial (γ : ℝ) (hγ : -1 < γ) :
    (∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ (2 * γ)) ∂complexGaussian) =
      ENNReal.ofReal (Real.Gamma (γ + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_complexGaussian_radial γ hγ)
    (Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _)),
    complexGaussian_radialMoment γ hγ]

private theorem lintegral_rowGaussian_radial (γ : ℝ) (hγ : -2 < γ) :
    (∫⁻ z : ComplexRow, ENNReal.ofReal (‖z‖ ^ (2 * γ)) ∂rowGaussian) =
      ENNReal.ofReal (Real.Gamma (γ + 2)) := by
  have h := rowGaussian_radialMoment γ hγ
  have hi : Integrable (fun z : ComplexRow => ‖z‖ ^ (2 * γ)) rowGaussian := by
    by_contra! hn
    rw [integral_undef hn] at h
    exact (Real.Gamma_pos_of_pos (by linarith : 0 < γ + 2)).ne' h.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _)), h]

private theorem lintegral_rowDet (γ : ℝ) (hγ : -1 < γ) (x : ComplexRow) :
    (∫⁻ y : ComplexRow, ENNReal.ofReal (‖x.fst * y.snd - x.snd * y.fst‖ ^ (2 * γ))
      ∂rowGaussian) =
      ENNReal.ofReal (‖x‖ ^ (2 * γ)) * ENNReal.ofReal (Real.Gamma (γ + 1)) := by
  by_cases hx : x = 0
  · subst x
    by_cases hz : γ = 0
    · subst γ
      have : IsProbabilityMeasure complexGaussian :=
        Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
      have : IsProbabilityMeasure rowGaussian :=
        Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (ℂ × ℂ)).measurable.aemeasurable
      simp
    · simp [Real.zero_rpow (mul_ne_zero two_ne_zero hz)]
  · let e := rowRotation x hx
    let g (y : ComplexRow) := ENNReal.ofReal (‖y.snd‖ ^ (2 * γ))
    have hs : Measurable (fun y : ComplexRow => y.snd) :=
      Continuous.measurable (WithLp.continuous_snd 2 ℂ ℂ)
    have hg : Measurable g := (hs.norm.pow_const _).ennreal_ofReal
    have hmul (y : ComplexRow) : x.fst * y.snd - x.snd * y.fst = (‖x‖ : ℂ) * (e y).snd := by
      rw [show (e y).snd = _ from rowRotation_snd x hx y]
      field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)]
    calc
      _ = ∫⁻ y : ComplexRow, ENNReal.ofReal (‖x‖ ^ (2 * γ)) * g (e y) ∂rowGaussian := by
        apply lintegral_congr
        intro y
        rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      _ = ENNReal.ofReal (‖x‖ ^ (2 * γ)) * ∫⁻ y : ComplexRow, g y ∂rowGaussian := by
        have hge : Measurable (fun y : ComplexRow => g (e y)) :=
          hg.comp e.continuous.measurable
        rw [lintegral_const_mul _ hge]
        congr 1
        exact (rowGaussian_measurePreserving_isometry e).lintegral_comp hg
      _ = _ := by
        have hg' : Measurable (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ (2 * γ))) := by fun_prop
        rw [show (∫⁻ y : ComplexRow, g y ∂rowGaussian) =
          ∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ (2 * γ)) ∂rowGaussian.map (fun y : ComplexRow => y.snd)
          from (lintegral_map hg' hs).symm,
          rowGaussian_map_snd, lintegral_complexGaussian_radial γ hγ]

private noncomputable def twoToRow : (Fin 2 → ℂ) ≃ᵐ ComplexRow :=
  (MeasurableEquiv.piFinTwo (fun _ => ℂ)).trans (MeasurableEquiv.toLp 2 (ℂ × ℂ))

private noncomputable def vectorsToRows : Vectors 2 ≃ᵐ ComplexRow × ComplexRow :=
  (MeasurableEquiv.piFinTwo (fun _ => Fin 2 → ℂ)).trans (twoToRow.prodCongr twoToRow)

private theorem measurePreserving_vectorsToRows :
    MeasurePreserving vectorsToRows (gaussianVectors 2) (rowGaussian.prod rowGaussian) := by
  have : IsProbabilityMeasure complexGaussian :=
    Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
  have hRow : MeasurePreserving twoToRow (Measure.pi (fun _ : Fin 2 => complexGaussian))
      rowGaussian := (measurePreserving_piFinTwo (fun _ => complexGaussian)).trans
        ⟨(MeasurableEquiv.toLp 2 (ℂ × ℂ)).measurable, rfl⟩
  exact (measurePreserving_piFinTwo (fun _ => Measure.pi (fun _ : Fin 2 => complexGaussian))).trans
    (hRow.prod hRow)

theorem mehta_two_verified (γ : ℝ) (hγ : -1 < γ) :
    mehta 2 γ = ENNReal.ofReal (Real.Gamma (γ + 2) * Real.Gamma (γ + 1)) := by
  let f (p : ComplexRow × ComplexRow) : ℝ≥0∞ :=
    ENNReal.ofReal (‖p.1.fst * p.2.snd - p.1.snd * p.2.fst‖ ^ (2 * γ))
  have hm : Measurable f := by
    unfold f
    apply Measurable.ennreal_ofReal
    have hfst : Measurable (fun y : ComplexRow => y.fst) :=
      Continuous.measurable (WithLp.continuous_fst 2 ℂ ℂ)
    have hsnd : Measurable (fun y : ComplexRow => y.snd) :=
      Continuous.measurable (WithLp.continuous_snd 2 ℂ ℂ)
    exact ((hfst.comp measurable_fst).mul (hsnd.comp measurable_snd) |>.sub
      ((hsnd.comp measurable_fst).mul (hfst.comp measurable_snd))).norm.pow_const _
  let : Unique (Pair 2) := by
    let default : Pair 2 := ⟨(0, 1), by decide⟩
    refine ⟨⟨default⟩, fun p => Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩
    · have h := p.property
      have hi := p.val.1.isLt
      have hj := p.val.2.isLt
      change p.val.1.val = 0
      omega
    · have h := p.property
      have hi := p.val.1.isLt
      have hj := p.val.2.isLt
      change p.val.2.val = 1
      omega
  have : IsProbabilityMeasure complexGaussian :=
    Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable
  have : IsProbabilityMeasure rowGaussian :=
    Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (ℂ × ℂ)).measurable.aemeasurable
  calc
    mehta 2 γ = ∫⁻ a : Vectors 2, f (vectorsToRows a) ∂gaussianVectors 2 := by
      apply lintegral_congr
      intro a
      rw [Fintype.prod_unique]
      rfl
    _ = ∫⁻ p, f p ∂rowGaussian.prod rowGaussian :=
      measurePreserving_vectorsToRows.lintegral_comp hm
    _ = ∫⁻ x : ComplexRow,
        (ENNReal.ofReal (‖x‖ ^ (2 * γ)) * ENNReal.ofReal (Real.Gamma (γ + 1))) ∂rowGaussian := by
      rw [lintegral_prod f hm.aemeasurable]
      exact lintegral_congr (lintegral_rowDet γ hγ)
    _ = _ := by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_rowGaussian_radial γ (by linarith),
        ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (by linarith : 0 < γ + 2)).le]


end OMA.S_mo_394010

namespace OMA.S_mo_394010

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

private theorem approximation_tendsto_angular (m : ℕ) (γ : ℝ)
    (hγ : -(2 : ℝ) / ((m + 1 : ℕ) : ℝ) < γ) :
    Tendsto (fun k => approximation (m + 1) γ k) atTop
      (𝓝 (∫ a, angularReal γ a ∂directionProduct (m + 1))) := by
  simp_rw [approximation_eq_integral]
  have hLim := binomialAngularProduct_tendsto_ae m γ
  have hm (k : ℕ) : AEStronglyMeasurable (binomialAngularProduct (m + 1) γ k)
      (directionProduct (m + 1)) := (integrable_binomialAngularProduct _ _ _).aestronglyMeasurable
  by_cases hn : γ ≤ 0
  · have hi : Integrable (angularReal (n := m + 1) γ) (directionProduct (m + 1)) := by
      refine ⟨(measurable_angularReal γ).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (angularReal_nonneg γ))]
      exact angularWeight_lintegral_lt_top _ (by omega) γ hγ
    apply tendsto_integral_of_dominated_convergence (angularReal γ) hm hi _ hLim
    intro k
    filter_upwards [hLim] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (binomialAngularProduct_nonneg _ _ hn _ _)]
    exact (binomialAngularProduct_monotone _ _ hn a).ge_of_tendsto ha k
  · obtain ⟨B, hB, hbound⟩ := binomialPartial_uniform_bound_of_nonneg γ (le_of_not_ge hn)
    let C := B ^ Fintype.card (Pair (m + 1))
    apply tendsto_integral_of_dominated_convergence (fun _ => C) hm (integrable_const _) _ hLim
    intro k
    filter_upwards [ae_direction_all_dets_ne m] with a ha
    calc
      _ = ∏ p : Pair (m + 1), |binomialPartial γ k (‖rowDet (a p.val.1) (a p.val.2)‖ ^ 2)| := by
        simp only [binomialAngularProduct, norm_prod, Real.norm_eq_abs]
      _ ≤ ∏ _ : Pair (m + 1), B := by
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro p _
        exact hbound k _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (ha p)))
          (pow_le_one₀ (norm_nonneg _) (norm_direction_det_le_one _ _))
      _ = _ := by simp [C]

private theorem polar_factor_real (n : ℕ) (hn : 2 ≤ n) (γ : ℝ)
    (hγ : -(2 : ℝ) / (n : ℝ) < γ) :
    (Real.Gamma (2 + γ * ((n : ℝ) - 1))) ^ n *
      (∫ a, angularReal γ a ∂directionProduct n) = (mehta n γ).toReal := by
  let t : ℝ := γ * ((n - 1 : ℕ) : ℝ)
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmul := (div_lt_iff₀ hpos).mp hγ
  have ht : -2 < t := by
    dsimp only [t]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    by_cases h : 0 ≤ γ
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith [mul_nonneg h (sub_nonneg.mpr hn1)]
    · nlinarith
  have he : (2 * γ * ((n - 1 : ℕ) : ℝ)) = 2 * t := by dsimp [t]; ring
  have hf : Measurable (fun r : RowRadius => ENNReal.ofReal ((r : ℝ) ^ (2 * t))) :=
    (measurable_subtype_coe.pow_const _).ennreal_ofReal
  rw [mehta_polar_factor, he, lintegral_piFin_prod gaussianRadius
    (fun _ r => ENNReal.ofReal ((r : ℝ) ^ (2 * t))) (fun _ => hf)]
  simp_rw [lintegral_gaussianRadius_moment t ht]
  rw [ENNReal.toReal_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.Gamma_pos_of_pos (by linarith : 0 < t + 2)).le,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (angularReal_nonneg γ))
      (measurable_angularReal γ).aestronglyMeasurable]
  have h : t + 2 = 2 + γ * ((n : ℝ) - 1) := by
    dsimp [t]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, add_comm]
  simp only [h, mul_comm, angularReal, directionProduct]

theorem approximation_limit_verified (n : ℕ) (hn : 2 ≤ n) (γ : ℝ)
    (hγ : -(2 : ℝ) / (n : ℝ) < γ) :
    Tendsto (fun m : ℕ => (Real.Gamma (2 + γ * ((n : ℝ) - 1))) ^ n * approximation n γ m)
      atTop (𝓝 (mehta n γ).toReal) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [← polar_factor_real _ hn γ hγ]
    exact tendsto_const_nhds.mul (approximation_tendsto_angular m γ hγ)

end OMA.S_mo_394010

open OMA.S_mo_394010

theorem OMA.solution : type_of% @OMA.S_mo_394010.main := by
  exact ⟨mehta_subsingleton_verified, fun n γ hn => mehta_lt_top_iff_threshold n hn γ,
    mehta_nat_verified, mehta_one_verified, mehta_two_verified,
    fun n γ hn => approximation_limit_verified n hn γ⟩
