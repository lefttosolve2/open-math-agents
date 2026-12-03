import OMAStatements.S_arxiv_2305_14248
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
Whole-root refutation of the formal universal sharp leading constant at p = 4.
Source statement: @OriRune, PR #124826; Thomas Bonis, EJP 29 (2024),
DOI 10.1214/24-EJP1134, Corollary 1 and Eq. (5).
The paper's optimal-order bounds are unaffected. Full credits are in the PR body.
The proof uses centered exponential laws in dimensions one and two; an auxiliary
Gaussian coordinate is used only inside a coupling and is projected away.
-/


/- Own elementary moment-remainder estimates. Not a whole-root proof. -/
namespace D6.WassersteinTaylor
open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 300000 in
noncomputable def magnitude (s z : ℝ) : ℝ := 1+|s|+|z|

set_option maxHeartbeats 300000 in
lemma magnitude_ge_one (s z : ℝ) : 1 ≤ magnitude s z := by
  unfold magnitude
  linarith [abs_nonneg s, abs_nonneg z]

set_option maxHeartbeats 300000 in
lemma monomial_bound (s z : ℝ) (a b : ℕ) (hab : a+b ≤ 5) :
    |s^a*z^b| ≤ magnitude s z^5 := by
  have hM := magnitude_ge_one s z
  have hs : |s| ≤ magnitude s z := by unfold magnitude; linarith [abs_nonneg z]
  have hz : |z| ≤ magnitude s z := by unfold magnitude; linarith [abs_nonneg s]
  rw [abs_mul, abs_pow, abs_pow]
  calc
    _ ≤ magnitude s z^a * magnitude s z^b :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs _) (pow_le_pow_left₀ (abs_nonneg _) hz _)
        (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by linarith) _)
    _ = magnitude s z^(a+b) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hM hab

set_option maxHeartbeats 300000 in
noncomputable def taylorQ (k : ℕ) (s z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (j+1 : ℝ)*s^(k-j)*z^j

set_option maxHeartbeats 300000 in
lemma taylorQ_bound (k : ℕ) (hk : k ≤ 5) (s z : ℝ) :
    |taylorQ k s z| ≤ 36*magnitude s z^5 := by
  classical
  unfold taylorQ
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), |(j+1 : ℝ)*s^(k-j)*z^j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (k+1), 6*magnitude s z^5 := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hc : (j+1 : ℝ) ≤ 6 := by
        exact_mod_cast (Nat.succ_le_succ hjk).trans (Nat.succ_le_succ hk)
      rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ j+1)]
      calc
        _ ≤ (j+1 : ℝ)*magnitude s z^5 :=
          mul_le_mul_of_nonneg_left (monomial_bound s z (k-j) j ((Nat.sub_add_cancel hjk).le.trans hk)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith [magnitude_ge_one s z]) _)
    _ = (k+1 : ℝ)*(6*magnitude s z^5) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hkc : (k+1 : ℝ) ≤ 6 := by exact_mod_cast Nat.succ_le_succ hk
      have hnon : 0 ≤ magnitude s z^5 := pow_nonneg (by linarith [magnitude_ge_one s z]) _
      nlinarith

set_option maxHeartbeats 300000 in
lemma magnitude_tenth_bound (s z : ℝ) :
    magnitude s z^10 ≤ 262144*(1+|s|^10+|z|^10) := by
  have h1 := add_pow_le (show (0:ℝ) ≤ 1 by norm_num) (abs_nonneg s) 10
  have h2 := add_pow_le (show (0:ℝ) ≤ 1+|s| by positivity) (abs_nonneg z) 10
  norm_num at h1 h2
  unfold magnitude
  nlinarith [pow_nonneg (abs_nonneg z) 10]

set_option maxHeartbeats 300000 in
lemma power_taylor (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 7) (s z : ℝ) :
    s^r-z^r-(r:ℝ)*(s-z)*z^(r-1) = (s-z)^2*taylorQ (r-2) s z := by
  rcases hr with rfl | rfl | rfl <;> norm_num [taylorQ, Finset.sum_range_succ] <;> ring

set_option maxHeartbeats 300000 in
lemma scaled_taylor_bound (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 7)
    (e D s z : ℝ) (he : 0 < e) (hsz : s-z = e*D) :
    |(s^r-z^r)/e-(r:ℝ)*D*z^(r-1)| ≤ 18*e*(D^4+magnitude s z^10) := by
  have hk : r-2 ≤ 5 := by rcases hr with rfl | rfl | rfl <;> decide
  have hid : (s^r-z^r)/e-(r:ℝ)*D*z^(r-1) = e*D^2*taylorQ (r-2) s z := by
    calc
      _ = (s^r-z^r-(r:ℝ)*(e*D)*z^(r-1))/e := by field_simp [ne_of_gt he] <;> ring
      _ = (e*D)^2*taylorQ (r-2) s z/e := by rw [← hsz, power_taylor r hr]
      _ = _ := by field_simp [ne_of_gt he] <;> ring
  rw [hid, abs_mul, abs_mul, abs_of_pos he, abs_of_nonneg (sq_nonneg D)]
  have hy : D^2*(36*magnitude s z^5) ≤ 18*(D^4+magnitude s z^10) := by
    have h := sq_nonneg (D^2-magnitude s z^5)
    nlinarith only [h]
  calc
    _ ≤ e*D^2*(36*magnitude s z^5) :=
      mul_le_mul_of_nonneg_left (taylorQ_bound (r-2) hk s z) (mul_nonneg he.le (sq_nonneg D))
    _ ≤ e*(18*(D^4+magnitude s z^10)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hy he.le
    _ = _ := by ring


section Integral
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

set_option maxHeartbeats 300000 in
lemma integrable_magnitude_tenth (S Z : Ω → ℝ)
    (hS : AEStronglyMeasurable S μ) (hZ : AEStronglyMeasurable Z μ)
    (hS10 : Integrable (fun x => |S x|^10) μ)
    (hZ10 : Integrable (fun x => |Z x|^10) μ) :
    Integrable (fun x => magnitude (S x) (Z x)^10) μ := by
  have hb : Integrable (fun x => 262144*(1+|S x|^10+|Z x|^10)) μ :=
    (((integrable_const 1).add hS10).add hZ10).const_mul 262144
  apply hb.mono' (by unfold magnitude; fun_prop)
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [magnitude_ge_one (S x) (Z x)]) _)]
    exact magnitude_tenth_bound (S x) (Z x))

set_option maxHeartbeats 300000 in
lemma integral_magnitude_tenth_le (S Z : Ω → ℝ)
    (hS : AEStronglyMeasurable S μ) (hZ : AEStronglyMeasurable Z μ)
    (hS10 : Integrable (fun x => |S x|^10) μ)
    (hZ10 : Integrable (fun x => |Z x|^10) μ) :
    (∫ x, magnitude (S x) (Z x)^10 ∂μ) ≤
      262144*(1+(∫ x, |S x|^10 ∂μ)+(∫ x, |Z x|^10 ∂μ)) := by
  have hb : Integrable (fun x => 1+|S x|^10+|Z x|^10) μ :=
    ((integrable_const 1).add hS10).add hZ10
  calc
    _ ≤ ∫ x, 262144*(1+|S x|^10+|Z x|^10) ∂μ :=
      integral_mono (integrable_magnitude_tenth μ S Z hS hZ hS10 hZ10) (hb.const_mul 262144)
        (fun x => magnitude_tenth_bound (S x) (Z x))
    _ = _ := by
      rw [integral_const_mul,
        integral_add (f := fun x => 1+|S x|^10) (g := fun x => |Z x|^10)
          ((integrable_const 1).add hS10) hZ10,
        integral_add (f := fun _ => (1:ℝ)) (g := fun x => |S x|^10) (integrable_const 1) hS10]
      simp

set_option maxHeartbeats 300000 in
noncomputable def remainder (r : ℕ) (e : ℝ) (D S Z : Ω → ℝ) (x : Ω) : ℝ :=
  ((S x)^r-(Z x)^r)/e-(r:ℝ)*D x*(Z x)^(r-1)

set_option maxHeartbeats 300000 in
lemma integrable_remainder (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 7)
    (e : ℝ) (he : 0 < e) (D S Z : Ω → ℝ)
    (hD : AEStronglyMeasurable D μ) (hS : AEStronglyMeasurable S μ) (hZ : AEStronglyMeasurable Z μ)
    (hsz : ∀ x, S x-Z x = e*D x)
    (hD4 : Integrable (fun x => (D x)^4) μ)
    (hS10 : Integrable (fun x => |S x|^10) μ)
    (hZ10 : Integrable (fun x => |Z x|^10) μ) :
    Integrable (remainder r e D S Z) μ := by
  have hb := (hD4.add (integrable_magnitude_tenth μ S Z hS hZ hS10 hZ10)).const_mul (18*e)
  apply hb.mono' (by unfold remainder; fun_prop)
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs]
    exact scaled_taylor_bound r hr e (D x) (S x) (Z x) he (hsz x))

set_option maxHeartbeats 300000 in
lemma integral_remainder_bound (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 7)
    (e : ℝ) (he : 0 < e) (D S Z : Ω → ℝ)
    (hD : AEStronglyMeasurable D μ) (hS : AEStronglyMeasurable S μ) (hZ : AEStronglyMeasurable Z μ)
    (hsz : ∀ x, S x-Z x = e*D x)
    (hD4 : Integrable (fun x => (D x)^4) μ)
    (hS10 : Integrable (fun x => |S x|^10) μ)
    (hZ10 : Integrable (fun x => |Z x|^10) μ) :
    |∫ x, remainder r e D S Z x ∂μ| ≤
      18*e*((∫ x, (D x)^4 ∂μ)+(∫ x, magnitude (S x) (Z x)^10 ∂μ)) := by
  have hM := integrable_magnitude_tenth μ S Z hS hZ hS10 hZ10
  have hR := integrable_remainder μ r hr e he D S Z hD hS hZ hsz hD4 hS10 hZ10
  calc
    _ ≤ ∫ x, ‖remainder r e D S Z x‖ ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (remainder r e D S Z)
    _ ≤ ∫ x, 18*e*((D x)^4+magnitude (S x) (Z x)^10) ∂μ :=
      integral_mono hR.norm ((hD4.add hM).const_mul (18*e)) (fun x => by
        rw [Real.norm_eq_abs]
        exact scaled_taylor_bound r hr e (D x) (S x) (Z x) he (hsz x))
    _ = _ := by
      rw [integral_const_mul, integral_add (f := fun x => (D x)^4)
        (g := fun x => magnitude (S x) (Z x)^10) hD4 hM]

end Integral

end D6.WassersteinTaylor

/- Own fixed coordinate change for the cubic Gaussian rotation. -/
namespace D6.WassersteinOrthogonal
open MeasureTheory ProbabilityTheory
abbrev E3 := EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 300000 in
lemma vec3_last (a b c : ℝ) : (![a,b,c] : Fin 3 → ℝ) 2 = c := rfl

set_option maxHeartbeats 300000 in
noncomputable def qLin : E3 →ₗ[ℝ] E3 :=
  Matrix.toEuclideanLin !![(1:ℝ)/3,2/3,2/3;2/3,-2/3,1/3;2/3,1/3,-2/3]

set_option maxHeartbeats 300000 in
lemma qLin_apply (x : E3) : (qLin x).ofLp =
    ![(x.ofLp 0+2*x.ofLp 1+2*x.ofLp 2)/3,
      (2*x.ofLp 0-2*x.ofLp 1+x.ofLp 2)/3,
      (2*x.ofLp 0+x.ofLp 1-2*x.ofLp 2)/3] := by
  funext i
  fin_cases i <;> simp [qLin,Matrix.toEuclideanLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 300000 in
lemma qLin_involution (x : E3) : qLin (qLin x) = x := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  change (qLin (qLin x)).ofLp = x.ofLp
  funext i
  fin_cases i <;> simp [qLin_apply,vec3_last] <;> ring

set_option maxHeartbeats 300000 in
lemma qLin_norm_sq (x : E3) : ‖qLin x‖^2 = ‖x‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,qLin_apply,Fin.sum_univ_succ]
  norm_num
  simp only [vec3_last]
  ring

set_option maxHeartbeats 300000 in
lemma qLin_norm (x : E3) : ‖qLin x‖ = ‖x‖ := by
  nlinarith [qLin_norm_sq x,norm_nonneg (qLin x),norm_nonneg x]

set_option maxHeartbeats 300000 in
noncomputable def qIso : E3 ≃ₗᵢ[ℝ] E3 where
  toLinearEquiv :=
    { qLin with invFun := qLin
                left_inv := qLin_involution
                right_inv := qLin_involution }
  norm_map' := qLin_norm

set_option maxHeartbeats 300000 in
lemma qIso_apply (x : E3) : qIso x = qLin x := rfl

set_option maxHeartbeats 300000 in
theorem qIso_preserves_gaussian : MeasurePreserving qIso (stdGaussian E3) (stdGaussian E3) :=
  ⟨qIso.continuous.measurable,stdGaussian_map qIso⟩

end D6.WassersteinOrthogonal

/- Own infimum/coupling ingredients for the exact Wasserstein definition.
   Not a proof of the root. -/
namespace D6.WassersteinCoupling
open MeasureTheory
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

set_option maxHeartbeats 300000 in
noncomputable def costs (p : ℝ≥0∞) (μ ν : Measure E) : Set ℝ≥0∞ :=
  {a | ∃ π : Measure (E × E), Measure.map Prod.fst π = μ ∧
    Measure.map Prod.snd π = ν ∧ a = eLpNorm (fun z : E × E => z.1-z.2) p π}

set_option maxHeartbeats 300000 in
noncomputable def transport (p : ℝ≥0∞) (μ ν : Measure E) : ℝ := (sInf (costs p μ ν)).toReal

set_option maxHeartbeats 300000 in
lemma cost_inf_lt_top (p : ℝ≥0∞) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun x : E => x) p μ) (hν : MemLp (fun x : E => x) p ν) :
    sInf (costs p μ ν) < ∞ := by
  have hprod : MemLp (fun z : E × E => z.1-z.2) p (μ.prod ν) :=
    (hμ.comp_fst ν).sub (hν.comp_snd μ)
  exact lt_of_le_of_lt (sInf_le (show eLpNorm (fun z : E × E => z.1-z.2) p (μ.prod ν) ∈ costs p μ ν from
    ⟨μ.prod ν,measurePreserving_fst.map_eq,measurePreserving_snd.map_eq,rfl⟩)) hprod.2

set_option maxHeartbeats 300000 in
lemma transport_le (p : ℝ≥0∞) (μ ν : Measure E) (π : Measure (E × E))
    (hfst : Measure.map Prod.fst π = μ) (hsnd : Measure.map Prod.snd π = ν)
    (hfinite : eLpNorm (fun z : E × E => z.1-z.2) p π ≠ ∞) :
    transport p μ ν ≤ (eLpNorm (fun z : E × E => z.1-z.2) p π).toReal := by
  exact ENNReal.toReal_mono hfinite (sInf_le ⟨π,hfst,hsnd,rfl⟩)

set_option maxHeartbeats 300000 in
lemma coupling_probability (μ : Measure E) [IsProbabilityMeasure μ] (π : Measure (E × E))
    (hfst : Measure.map Prod.fst π = μ) : IsProbabilityMeasure π := by
  constructor
  have h := congrArg (fun ρ : Measure E => ρ Set.univ) hfst
  simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ] using h

set_option maxHeartbeats 300000 in
theorem near_optimal_coupling (p : ℝ≥0∞) (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (fun x : E => x) p μ) (hν : MemLp (fun x : E => x) p ν)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ π : Measure (E × E), Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν ∧
      MemLp (fun z : E × E => z.1-z.2) p π ∧
      transport p μ ν ≤ (eLpNorm (fun z : E × E => z.1-z.2) p π).toReal ∧
      (eLpNorm (fun z : E × E => z.1-z.2) p π).toReal < transport p μ ν+δ := by
  have hs := cost_inf_lt_top p μ ν hμ hν
  have hδ' : ENNReal.ofReal δ ≠ 0 := by exact ne_of_gt (ENNReal.ofReal_pos.mpr hδ)
  have hsum : sInf (costs p μ ν)+ENNReal.ofReal δ < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hs,ENNReal.ofReal_lt_top⟩
  obtain ⟨a,ha,hal⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right hs.ne hδ')
  obtain ⟨π,hfst,hsnd,rfl⟩ := ha
  have hc : eLpNorm (fun z : E × E => z.1-z.2) p π < ∞ := hal.trans hsum
  refine ⟨π,hfst,hsnd,⟨by fun_prop,hc⟩,transport_le p μ ν π hfst hsnd hc.ne,?_⟩
  have ht := (ENNReal.toReal_lt_toReal hc.ne hsum.ne).mpr hal
  rw [ENNReal.toReal_add hs.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ.le] at ht
  exact ht

set_option maxHeartbeats 300000 in
lemma fourth_moment_eq_cost_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → E}
    (hf : MemLp f 4 μ) : (∫ x, ‖f x‖^4 ∂μ) = (eLpNorm f 4 μ).toReal^4 := by
  have h := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  norm_num only [ENNReal.toReal_ofNat,invOf_eq_inv] at h
  have hi : (∫ x, ‖f x‖^(4:ℝ) ∂μ) = (∫ x, ‖f x‖^(4:ℕ) ∂μ) := by
    exact integral_congr_ae (ae_of_all _ (fun x => Real.rpow_natCast ‖f x‖ 4))
  simp only [hi] at h
  rw [h,ENNReal.toReal_ofReal (by positivity)]
  simpa only [one_div,Nat.cast_ofNat] using
    (Real.rpow_inv_natCast_pow (x := ∫ x, ‖f x‖^4 ∂μ) (n := 4)
      (integral_nonneg (fun x => by positivity)) (by decide)).symm

end D6.WassersteinCoupling

/- Auxiliary research for arxiv-2305.14248, not a root proof.
   The following Gaussian moment derivation is our own; it uses Mathlib's MGF theorem. -/
namespace D6.Wasserstein
open MeasureTheory ProbabilityTheory Polynomial

set_option maxHeartbeats 300000 in
noncomputable def mgfPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n+1 => (mgfPoly n).derivative + X * mgfPoly n

set_option maxHeartbeats 300000 in
lemma mgfPoly_derivative (n : ℕ) :
    (mgfPoly (n+1)).derivative = C (n+1 : ℝ) * mgfPoly n := by
  induction n with
  | zero => simp [mgfPoly]
  | succ n ih =>
    change (Polynomial.derivative ((mgfPoly (n+1)).derivative + X * mgfPoly (n+1))) = _
    rw [derivative_add, derivative_mul, derivative_X, ih, derivative_mul, derivative_C]
    simp only [zero_mul, zero_add, one_mul]
    calc
      _ = C (n+1 : ℝ) * ((mgfPoly n).derivative + X * mgfPoly n) + mgfPoly (n+1) := by ring
      _ = C (n+1 : ℝ) * mgfPoly (n+1) + mgfPoly (n+1) := rfl
      _ = _ := by simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

set_option maxHeartbeats 300000 in
lemma mgfPoly_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (mgfPoly n).eval t * Real.exp (t^2/2))
      ((mgfPoly (n+1)).eval t * Real.exp (t^2/2)) t := by
  have hs0 : HasDerivAt (fun x : ℝ => x^2/2) (2*t/2) t := by
    simpa using (((hasDerivAt_id t).pow 2).div_const (2:ℝ))
  have hs : HasDerivAt (fun x : ℝ => x^2/2) t t := by simpa using hs0
  have he : HasDerivAt (fun t : ℝ => Real.exp (t^2/2))
      (Real.exp (t^2/2)*t) t := hs.exp
  have hh := ((mgfPoly n).hasDerivAt t).mul he
  have hd : (mgfPoly n).derivative.eval t * Real.exp (t^2/2) +
      (mgfPoly n).eval t * (Real.exp (t^2/2)*t) =
      (mgfPoly (n+1)).eval t * Real.exp (t^2/2) := by
    change _ = ((mgfPoly n).derivative + X * mgfPoly n).eval t * Real.exp (t^2/2)
    rw [eval_add, eval_mul, eval_X]
    ring
  rw [hd] at hh
  exact hh

set_option maxHeartbeats 300000 in
lemma iteratedDeriv_exp_quadratic (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Real.exp (t^2/2)) =
      fun t => (mgfPoly n).eval t * Real.exp (t^2/2) := by
  induction n with
  | zero => simp [mgfPoly]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext (fun t => (mgfPoly_hasDerivAt n t).deriv)

set_option maxHeartbeats 300000 in
lemma gaussian_moment (n : ℕ) :
    (∫ x : ℝ, x^n ∂gaussianReal 0 1) = (mgfPoly n).eval 0 := by
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 1) (by simp) n
  rw [mgf_id_gaussianReal] at h
  simp only [NNReal.coe_one, zero_mul, one_mul, zero_add] at h
  rw [iteratedDeriv_exp_quadratic] at h
  simpa using h.symm

set_option maxHeartbeats 300000 in
lemma gaussian_moment_step (n : ℕ) :
    (∫ x : ℝ, x^(n+2) ∂gaussianReal 0 1) =
      (n+1 : ℝ) * ∫ x : ℝ, x^n ∂gaussianReal 0 1 := by
  rw [gaussian_moment, gaussian_moment, mgfPoly, mgfPoly_derivative]
  simp

set_option maxHeartbeats 300000 in
lemma integrable_gaussian_pow (n : ℕ) :
    Integrable (fun x : ℝ => x^n) (gaussianReal 0 1) := by
  simpa using integrable_pow_of_mem_interior_integrableExpSet
    (X := id) (μ := gaussianReal 0 1) (by simp) n

end D6.Wasserstein

namespace D6.Wasserstein
open MeasureTheory ProbabilityTheory

set_option maxHeartbeats 300000 in
def normalMoment : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1 : ℤ) * normalMoment n

set_option maxHeartbeats 300000 in
lemma gaussian_moment_int (n : ℕ) :
    (∫ x : ℝ, x^n ∂gaussianReal 0 1) = (normalMoment n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [gaussian_moment, mgfPoly, normalMoment]
  | one => simp [gaussian_moment, mgfPoly, normalMoment]
  | more n hn _ =>
    rw [gaussian_moment_step, hn]
    simp [normalMoment]

structure ZMonomial where
  x : ℕ
  y : ℕ
  c : ℤ
deriving DecidableEq

abbrev ZPoly := List ZMonomial

set_option maxHeartbeats 300000 in
def valueMono (m : ZMonomial) (z : ℝ × ℝ) : ℝ := (m.c : ℝ) * z.1^m.x * z.2^m.y

set_option maxHeartbeats 300000 in
def value : ZPoly → (ℝ × ℝ) → ℝ
  | [], _ => 0
  | m::p, z => valueMono m z + value p z

set_option maxHeartbeats 300000 in
def expect : ZPoly → ℤ
  | [] => 0
  | m::p => m.c * normalMoment m.x * normalMoment m.y + expect p

set_option maxHeartbeats 300000 in
def monMul (m n : ZMonomial) : ZMonomial := ⟨m.x+n.x,m.y+n.y,m.c*n.c⟩
set_option maxHeartbeats 300000 in
def polyMul (p q : ZPoly) : ZPoly := p.flatMap fun m => q.map (monMul m)
set_option maxHeartbeats 300000 in
def polySwap (p : ZPoly) : ZPoly := p.map fun m => ⟨m.y,m.x,m.c⟩
set_option maxHeartbeats 300000 in
def polyDx (p : ZPoly) : ZPoly := p.map fun m => ⟨m.x-1,m.y,m.c*m.x⟩
set_option maxHeartbeats 300000 in
def polyDy (p : ZPoly) : ZPoly := p.map fun m => ⟨m.x,m.y-1,m.c*m.y⟩

set_option maxHeartbeats 300000 in
noncomputable def gammaTwo : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

set_option maxHeartbeats 300000 in
lemma integrable_valueMono (m : ZMonomial) : Integrable (valueMono m) gammaTwo := by
  have h := ((integrable_gaussian_pow m.x).mul_prod (integrable_gaussian_pow m.y)).const_mul (m.c : ℝ)
  change Integrable (fun z : ℝ × ℝ => (m.c : ℝ) * z.1^m.x * z.2^m.y) ((gaussianReal 0 1).prod (gaussianReal 0 1))
  simpa only [mul_assoc] using h

set_option maxHeartbeats 300000 in
lemma integral_valueMono (m : ZMonomial) :
    (∫ z, valueMono m z ∂gammaTwo) =
      ((m.c * normalMoment m.x * normalMoment m.y : ℤ) : ℝ) := by
  simp only [valueMono, gammaTwo, mul_assoc]
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ => x^m.x) (fun y : ℝ => y^m.y), gaussian_moment_int, gaussian_moment_int]
  push_cast
  ring

set_option maxHeartbeats 300000 in
lemma integrable_value (p : ZPoly) : Integrable (value p) gammaTwo := by
  induction p with
  | nil => change Integrable (fun _ : ℝ × ℝ => (0:ℝ)) gammaTwo; simp
  | cons m p ih => exact (integrable_valueMono m).add ih

set_option maxHeartbeats 300000 in
lemma integral_value (p : ZPoly) : (∫ z, value p z ∂gammaTwo) = (expect p : ℝ) := by
  induction p with
  | nil => simp [value, expect]
  | cons m p ih =>
    change (∫ z, valueMono m z + value p z ∂gammaTwo) = _
    rw [integral_add (integrable_valueMono m) (integrable_value p), integral_valueMono, ih]
    simp [expect]

set_option maxHeartbeats 300000 in
lemma value_append (p q : ZPoly) (z : ℝ × ℝ) : value (p++q) z = value p z + value q z := by
  induction p with
  | nil => simp [value]
  | cons m p ih => simp [value, ih, add_assoc]

set_option maxHeartbeats 300000 in
lemma value_monMul (m n : ZMonomial) (z : ℝ × ℝ) :
    valueMono (monMul m n) z = valueMono m z * valueMono n z := by
  simp only [valueMono, monMul, Int.cast_mul, pow_add]
  ring

set_option maxHeartbeats 300000 in
lemma value_mul_map (m : ZMonomial) (q : ZPoly) (z : ℝ × ℝ) :
    value (q.map (monMul m)) z = valueMono m z * value q z := by
  induction q with
  | nil => simp [value]
  | cons n q ih => simp only [List.map_cons, value, value_monMul, ih]; ring

set_option maxHeartbeats 300000 in
lemma value_polyMul (p q : ZPoly) (z : ℝ × ℝ) :
    value (polyMul p q) z = value p z * value q z := by
  induction p with
  | nil => simp [polyMul, value]
  | cons m p ih =>
    simp only [polyMul, List.flatMap_cons, value_append, value_mul_map, value]
    change valueMono m z * value q z + value (polyMul p q) z = _
    rw [ih]
    ring

end D6.Wasserstein


namespace D6.WassersteinGaussian3
open MeasureTheory ProbabilityTheory
open D6.Wasserstein (normalMoment integrable_gaussian_pow gaussian_moment_int)

local instance : IsProbabilityMeasure D6.Wasserstein.gammaTwo := by
  dsimp [D6.Wasserstein.gammaTwo]
  infer_instance

abbrev Triple := (ℝ × ℝ) × ℝ
set_option maxHeartbeats 300000 in
noncomputable def gamma : Measure Triple := D6.Wasserstein.gammaTwo.prod (gaussianReal 0 1)

structure Mono where
  x : ℕ
  y : ℕ
  u : ℕ
  c : ℤ
deriving DecidableEq
abbrev Poly := List Mono

set_option maxHeartbeats 300000 in
def valueMono (m : Mono) (z : Triple) : ℝ :=
  (m.c : ℝ)*z.1.1^m.x*z.1.2^m.y*z.2^m.u

set_option maxHeartbeats 300000 in
def value : Poly → Triple → ℝ
  | [], _ => 0
  | m::p, z => valueMono m z+value p z

set_option maxHeartbeats 300000 in
def expect : Poly → ℤ
  | [] => 0
  | m::p => m.c*normalMoment m.x*normalMoment m.y*normalMoment m.u+expect p

set_option maxHeartbeats 300000 in
def monMul (m n : Mono) : Mono := ⟨m.x+n.x,m.y+n.y,m.u+n.u,m.c*n.c⟩
set_option maxHeartbeats 300000 in
def mul (p q : Poly) : Poly := p.flatMap fun m => q.map (monMul m)
set_option maxHeartbeats 300000 in
def scale (c : ℤ) (p : Poly) : Poly := p.map fun m => {m with c := c*m.c}

set_option maxHeartbeats 300000 in
lemma integrable_valueMono (m : Mono) : Integrable (valueMono m) gamma := by
  exact (D6.Wasserstein.integrable_valueMono ⟨m.x,m.y,m.c⟩).mul_prod
    (integrable_gaussian_pow m.u)

set_option maxHeartbeats 300000 in
lemma integral_valueMono (m : Mono) :
    (∫ z, valueMono m z ∂gamma) = (m.c*normalMoment m.x*normalMoment m.y*normalMoment m.u : ℤ) := by
  change (∫ z : Triple, D6.Wasserstein.valueMono ⟨m.x,m.y,m.c⟩ z.1*z.2^m.u
    ∂D6.Wasserstein.gammaTwo.prod (gaussianReal 0 1)) = _
  rw [integral_prod_mul (D6.Wasserstein.valueMono ⟨m.x,m.y,m.c⟩) (fun u : ℝ => u^m.u),
    D6.Wasserstein.integral_valueMono, gaussian_moment_int]
  push_cast
  ring

set_option maxHeartbeats 300000 in
lemma integrable_value (p : Poly) : Integrable (value p) gamma := by
  induction p with
  | nil => change Integrable (fun _ : Triple => (0:ℝ)) gamma; simp
  | cons m p ih => exact (integrable_valueMono m).add ih

set_option maxHeartbeats 300000 in
lemma integral_value (p : Poly) : (∫ z, value p z ∂gamma) = (expect p : ℝ) := by
  induction p with
  | nil => simp [value,expect]
  | cons m p ih =>
    change (∫ z, valueMono m z+value p z ∂gamma) = _
    rw [integral_add (integrable_valueMono m) (integrable_value p), integral_valueMono, ih]
    simp [expect]

set_option maxHeartbeats 300000 in
lemma value_append (p q : Poly) (z : Triple) : value (p++q) z = value p z+value q z := by
  induction p with
  | nil => simp [value]
  | cons m p ih => simp [value,ih,add_assoc]

set_option maxHeartbeats 300000 in
lemma value_monMul (m n : Mono) (z : Triple) : valueMono (monMul m n) z = valueMono m z*valueMono n z := by
  simp only [valueMono,monMul,Int.cast_mul,pow_add]
  ring

set_option maxHeartbeats 300000 in
lemma value_mul_map (m : Mono) (q : Poly) (z : Triple) : value (q.map (monMul m)) z = valueMono m z*value q z := by
  induction q with
  | nil => simp [value]
  | cons n q ih => simp only [List.map_cons,value,value_monMul,ih]; ring

set_option maxHeartbeats 300000 in
lemma value_mul (p q : Poly) (z : Triple) : value (mul p q) z = value p z*value q z := by
  induction p with
  | nil => simp [mul,value]
  | cons m p ih =>
    simp only [mul,List.flatMap_cons,value_append,value_mul_map,value]
    change valueMono m z*value q z+value (mul p q) z = _
    rw [ih]
    ring

set_option maxHeartbeats 300000 in
lemma value_scale (c : ℤ) (p : Poly) (z : Triple) : value (scale c p) z = (c:ℝ)*value p z := by
  induction p with
  | nil => simp [scale,value]
  | cons m p ih => simp only [scale,List.map_cons,value,valueMono,Int.cast_mul] at *; rw [ih]; ring

set_option maxHeartbeats 300000 in
def v0 : Poly := [⟨2,0,0,1⟩,⟨0,0,0,-1⟩]
set_option maxHeartbeats 300000 in
def v1 : Poly := [⟨0,2,0,1⟩,⟨0,0,0,-1⟩]

set_option maxHeartbeats 300000 in
def h0 : Poly :=
  [⟨3,1,0,-2⟩,
    ⟨3,0,1,2⟩,
    ⟨2,2,0,-12⟩,
    ⟨2,0,2,12⟩,
    ⟨1,3,0,-24⟩,
    ⟨1,2,1,-24⟩,
    ⟨1,1,2,24⟩,
    ⟨1,0,3,24⟩,
    ⟨0,4,0,-16⟩,
    ⟨0,3,1,-32⟩,
    ⟨0,1,3,32⟩,
    ⟨0,0,4,16⟩]

set_option maxHeartbeats 300000 in
def h1 : Poly :=
  [⟨4,0,0,2⟩,
    ⟨3,1,0,12⟩,
    ⟨3,0,1,11⟩,
    ⟨2,2,0,24⟩,
    ⟨2,1,1,42⟩,
    ⟨2,0,2,18⟩,
    ⟨1,3,0,16⟩,
    ⟨1,2,1,36⟩,
    ⟨1,1,2,24⟩,
    ⟨1,0,3,4⟩,
    ⟨0,3,1,-8⟩,
    ⟨0,2,2,-24⟩,
    ⟨0,1,3,-24⟩,
    ⟨0,0,4,-8⟩]

set_option maxHeartbeats 300000 in
def h2 : Poly :=
  [⟨4,0,0,-2⟩,
    ⟨3,1,0,-11⟩,
    ⟨3,0,1,-12⟩,
    ⟨2,2,0,-18⟩,
    ⟨2,1,1,-42⟩,
    ⟨2,0,2,-24⟩,
    ⟨1,3,0,-4⟩,
    ⟨1,2,1,-24⟩,
    ⟨1,1,2,-36⟩,
    ⟨1,0,3,-16⟩,
    ⟨0,4,0,8⟩,
    ⟨0,3,1,24⟩,
    ⟨0,2,2,24⟩,
    ⟨0,1,3,8⟩]

set_option maxHeartbeats 300000 in
lemma value_v0 (z : Triple) : value v0 z = z.1.1^2-1 := by simp [v0,value,valueMono]; ring
set_option maxHeartbeats 300000 in
lemma value_v1 (z : Triple) : value v1 z = z.1.2^2-1 := by simp [v1,value,valueMono]; ring
set_option maxHeartbeats 300000 in
lemma value_h0 (z : Triple) : value h0 z = (z.1.1+2*z.1.2+2*z.2)^3*(2*z.2-2*z.1.2) := by
  simp [h0,value,valueMono]
  ring
set_option maxHeartbeats 300000 in
lemma value_h1 (z : Triple) : value h1 z = (z.1.1+2*z.1.2+2*z.2)^3*(2*z.1.1-z.2) := by
  simp [h1,value,valueMono]
  ring
set_option maxHeartbeats 300000 in
lemma value_h2 (z : Triple) : value h2 z = (z.1.1+2*z.1.2+2*z.2)^3*(z.1.2-2*z.1.1) := by
  simp [h2,value,valueMono]
  ring

set_option maxHeartbeats 300000 in
def vv : Poly := mul v0 v0 ++ mul v1 v1
set_option maxHeartbeats 300000 in
def vh : Poly := mul v0 h0 ++ mul v1 h1
set_option maxHeartbeats 300000 in
def hh : Poly := mul h0 h0 ++ mul h1 h1 ++ mul h2 h2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 300000 in
theorem first_variation_certificate : expect (mul vv vv) = 128 ∧ expect (mul vv vh) = 192 := by
  decide +kernel

set_option maxHeartbeats 300000 in
lemma value_vv (z : Triple) : value vv z = value v0 z^2+value v1 z^2 := by
  simp only [vv,value_append,value_mul,pow_two]
set_option maxHeartbeats 300000 in
lemma value_vh (z : Triple) : value vh z = value v0 z*value h0 z+value v1 z*value h1 z := by
  simp only [vh,value_append,value_mul]
set_option maxHeartbeats 300000 in
lemma value_hh (z : Triple) : value hh z = value h0 z^2+value h1 z^2+value h2 z^2 := by
  simp only [hh,value_append,value_mul,pow_two]

set_option maxHeartbeats 300000 in
theorem raw_first_variation :
    (∫ z, (value v0 z^2+value v1 z^2)^2 ∂gamma) = 128 ∧
    4*(∫ z, (value v0 z^2+value v1 z^2)*
      (value v0 z*value h0 z+value v1 z*value h1 z) ∂gamma) = 768 := by
  have h0 := integral_value (mul vv vv)
  have h1 := integral_value (mul vv vh)
  simp_rw [value_mul,value_vv,value_vh] at h0 h1
  rw [first_variation_certificate.1] at h0
  rw [first_variation_certificate.2] at h1
  norm_num at h0 h1
  constructor
  · simpa only [pow_two] using h0
  · rw [h1]; norm_num


open Filter
open scoped Topology

set_option maxHeartbeats 300000 in
def coefficients : Fin 5 → Poly :=
  ![mul vv vv, scale (-4) (mul vv vh),
    scale 2 (mul vv hh) ++ scale 4 (mul vh vh), scale (-4) (mul vh hh), mul hh hh]

set_option maxHeartbeats 300000 in
noncomputable def cost (t : ℝ) : ℝ :=
  ∫ z, ∑ i : Fin 5, t^i.val*value (coefficients i) z ∂gamma

set_option maxHeartbeats 300000 in
lemma cost_is_fourth_moment (t : ℝ) : cost t =
    ∫ z, ((value v0 z-t*value h0 z)^2+(value v1 z-t*value h1 z)^2+(t*value h2 z)^2)^2 ∂gamma := by
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    simp only [Fin.sum_univ_succ,coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.val_zero,Fin.val_succ,pow_zero,pow_one,one_mul,
      value_append,value_scale,value_mul,vv,vh,hh]
    norm_num
    ring)

set_option maxHeartbeats 300000 in
lemma integral_coefficient_zero : (∫ z, value (coefficients 0) z ∂gamma) = 128 := by
  change (∫ z, value (mul vv vv) z ∂gamma) = _
  rw [integral_value,first_variation_certificate.1]
  norm_num

set_option maxHeartbeats 300000 in
lemma integral_coefficient_one : (∫ z, value (coefficients 1) z ∂gamma) = -768 := by
  change (∫ z, value (scale (-4) (mul vv vh)) z ∂gamma) = _
  simp_rw [value_scale]
  rw [integral_const_mul,integral_value,first_variation_certificate.2]
  norm_num

set_option maxHeartbeats 300000 in
lemma cost_polynomial (t : ℝ) : cost t = 128-768*t+
    t^2*(∫ z, value (coefficients 2) z ∂gamma)+
    t^3*(∫ z, value (coefficients 3) z ∂gamma)+
    t^4*(∫ z, value (coefficients 4) z ∂gamma) := by
  unfold cost
  rw [integral_finsetSum Finset.univ (fun i hi => (integrable_value (coefficients i)).const_mul (t^i.val))]
  simp_rw [integral_const_mul]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,pow_zero,pow_one,one_mul]
  change (∫ z, value (coefficients 0) z ∂gamma) +
    (t^1*(∫ z, value (coefficients 1) z ∂gamma)+
      (t^2*(∫ z, value (coefficients 2) z ∂gamma)+
        (t^3*(∫ z, value (coefficients 3) z ∂gamma)+
          (t^4*(∫ z, value (coefficients 4) z ∂gamma)+0)))) = _
  rw [integral_coefficient_zero,integral_coefficient_one]
  ring

set_option maxHeartbeats 300000 in
theorem exists_strict_cost_improvement : ∃ t : ℝ, 0 < t ∧ cost t < 128 := by
  let A := ∫ z, value (coefficients 2) z ∂gamma
  let B := ∫ z, value (coefficients 3) z ∂gamma
  let C := ∫ z, value (coefficients 4) z ∂gamma
  have hc : ContinuousAt (fun t : ℝ => -768+t*A+t^2*B+t^3*C) 0 := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, -768+t*A+t^2*B+t^3*C < 0 :=
    hc.tendsto.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp he
  have ht : 0 < δ/2 := by linarith
  have hneg : -768+(δ/2)*A+(δ/2)^2*B+(δ/2)^3*C < 0 :=
    hball (by simpa only [Real.dist_eq,sub_zero,abs_of_pos ht] using (show δ/2 < δ by linarith))
  refine ⟨δ/2,ht,?_⟩
  have h := mul_neg_of_pos_of_neg ht hneg
  rw [cost_polynomial]
  dsimp [A,B,C] at h
  nlinarith only [h]

end D6.WassersteinGaussian3

/- Own auxiliary construction for arxiv-2305.14248.
   This is not a proof of the whole root; the CLT coupling argument remains open. -/

namespace D6.WassersteinCubicRotation
open MeasureTheory ProbabilityTheory

set_option maxHeartbeats 300000 in
noncomputable def gammaThree : Measure (ℝ × ℂ) :=
  (gaussianReal 0 1).prod (stdGaussian ℂ)

set_option maxHeartbeats 300000 in
noncomputable def turn (t : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, (Circle.exp (t*(81*p.1^3)) : ℂ) * p.2)

set_option maxHeartbeats 300000 in
lemma turn_measurable (t : ℝ) : Measurable (turn t) := by
  unfold turn
  fun_prop

set_option maxHeartbeats 300000 in
theorem turn_preserves_gaussian (t : ℝ) :
    MeasurePreserving (turn t) gammaThree gammaThree := by
  change MeasurePreserving
    (fun p : ℝ × ℂ => (p.1,(Circle.exp (t*(81*p.1^3)) : ℂ)*p.2))
    ((gaussianReal 0 1).prod (stdGaussian ℂ)) ((gaussianReal 0 1).prod (stdGaussian ℂ))
  apply (MeasurePreserving.id (gaussianReal 0 1)).skew_product
    (μc := stdGaussian ℂ) (μd := stdGaussian ℂ) (g := fun b : ℝ => fun z : ℂ => (Circle.exp (t*(81*b^3)) : ℂ)*z)
    (by fun_prop)
  exact ae_of_all _ (fun b => by
    have heq : (fun z : ℂ => (Circle.exp (t*(81*b^3)) : ℂ)*z) =
        (rotation (Circle.exp (t*(81*b^3))) : ℂ → ℂ) := by
      funext z
      exact (rotation_apply _ _).symm
    rw [heq]
    exact stdGaussian_map _)

set_option maxHeartbeats 300000 in
lemma turn_radius (t : ℝ) (p : ℝ × ℂ) :
    (turn t p).1^2 + Complex.normSq (turn t p).2 = p.1^2 + Complex.normSq p.2 := by
  simp only [turn, Complex.normSq_mul, Circle.normSq_coe, one_mul]

@[simp] lemma turn_zero (p : ℝ × ℂ) : turn 0 p = p := by simp [turn]

set_option maxHeartbeats 300000 in
lemma turn_derivative (p : ℝ × ℂ) :
    HasDerivAt (fun t : ℝ => (turn t p).2) (((81*p.1^3 : ℝ) : ℂ)*Complex.I*p.2) 0 := by
  have h := ((((hasDerivAt_id (0:ℂ)).mul_const ((81*p.1^3 : ℝ):ℂ)).mul_const Complex.I).cexp).mul_const p.2
  have h' : HasDerivAt (fun t : ℂ => Complex.exp (t*((81*p.1^3 : ℝ):ℂ)*Complex.I)*p.2)
      (((81*p.1^3 : ℝ):ℂ)*Complex.I*p.2) 0 := by simpa using h
  simpa [turn, Circle.coe_exp, Complex.ofReal_mul] using h'.comp_ofReal

set_option maxHeartbeats 300000 in
theorem quartic_uniform_convexity (a b : ℝ) :
    (a-b)^4 ≤ 3*(a^4-b^4-4*b^3*(a-b)) := by
  have h : 0 ≤ 2*(a-b)^2*(a+2*b)^2 := by positivity
  nlinarith only [h]


open Filter
open scoped Topology

set_option maxHeartbeats 300000 in
noncomputable def tangent (p : ℝ × ℂ) : ℂ :=
  ((81*p.1^3 : ℝ) : ℂ)*Complex.I*p.2

set_option maxHeartbeats 300000 in
noncomputable def tangentBound (p : ℝ × ℂ) : ℝ := 81*|p.1|^3*‖p.2‖

set_option maxHeartbeats 300000 in
lemma tangentBound_nonneg (p : ℝ × ℂ) : 0 ≤ tangentBound p := by
  unfold tangentBound
  positivity

set_option maxHeartbeats 300000 in
lemma norm_tangent (p : ℝ × ℂ) : ‖tangent p‖ = tangentBound p := by
  simp [tangent, tangentBound, norm_mul, abs_mul, abs_pow]

set_option maxHeartbeats 300000 in
lemma circle_norm_sub_one (t : ℝ) : ‖(Circle.exp t : ℂ)-1‖ ≤ |t| := by
  simpa [Circle.coe_exp, mul_comm, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t))

set_option maxHeartbeats 300000 in
lemma turn_diff_bound (t : ℝ) (p : ℝ × ℂ) :
    ‖(turn t p).2-p.2‖ ≤ |t| * tangentBound p := by
  change ‖(Circle.exp (t*(81*p.1^3)) : ℂ)*p.2-p.2‖ ≤ _
  rw [show (Circle.exp (t*(81*p.1^3)) : ℂ)*p.2-p.2 =
    ((Circle.exp (t*(81*p.1^3)) : ℂ)-1)*p.2 by ring, norm_mul]
  calc
    _ ≤ |t*(81*p.1^3)| *‖p.2‖ := mul_le_mul_of_nonneg_right (circle_norm_sub_one _) (norm_nonneg _)
    _ = _ := by simp [tangentBound, abs_mul, abs_pow, mul_assoc]

set_option maxHeartbeats 300000 in
lemma turn_quotient_bound (t : ℝ) (p : ℝ × ℂ) :
    ‖t⁻¹ • ((turn t p).2-p.2)‖ ≤ tangentBound p := by
  by_cases ht : t = 0
  · subst t
    simpa using tangentBound_nonneg p
  calc
    _ = |t|⁻¹*‖(turn t p).2-p.2‖ := by rw [norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |t|⁻¹*(|t| *tangentBound p) :=
      mul_le_mul_of_nonneg_left (turn_diff_bound t p) (inv_nonneg.mpr (abs_nonneg t))
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

set_option maxHeartbeats 300000 in
lemma integrable_fourth_tangentBound : Integrable (fun p : ℝ × ℂ => 16*tangentBound p^4) gammaThree := by
  have hr : Integrable (fun x : ℝ => |x|^12) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, id_eq] using
      (IsGaussian.memLp_id (gaussianReal 0 1) 12 (by norm_num)).integrable_norm_pow (p := 12) (by decide)
  have hc : Integrable (fun z : ℂ => ‖z‖^4) (stdGaussian ℂ) := by
    simpa only [id_eq] using
      (IsGaussian.memLp_id (stdGaussian ℂ) 4 (by norm_num)).integrable_norm_pow (p := 4) (by decide)
  have h := (hr.mul_prod hc).const_mul (16*81^4 : ℝ)
  change Integrable (fun p : ℝ × ℂ => 16*tangentBound p^4)
    ((gaussianReal 0 1).prod (stdGaussian ℂ))
  convert h using 1
  funext p
  simp only [tangentBound, mul_pow, ← pow_mul]
  ring

set_option maxHeartbeats 300000 in
lemma quotient_error_bound (t : ℝ) (p : ℝ × ℂ) :
    ‖t⁻¹ • ((turn t p).2-p.2)-tangent p‖^4 ≤ 16*tangentBound p^4 := by
  calc
    _ ≤ (‖t⁻¹ • ((turn t p).2-p.2)‖+‖tangent p‖)^4 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
    _ ≤ (2*tangentBound p)^4 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [norm_tangent]
      linarith [turn_quotient_bound t p]
    _ = _ := by ring

set_option maxHeartbeats 300000 in
theorem turn_L4_derivative :
    Tendsto (fun t : ℝ => ∫ p, ‖t⁻¹ • ((turn t p).2-p.2)-tangent p‖^4 ∂gammaThree)
      (𝓝[≠] 0) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := gammaThree) (l := 𝓝[≠] (0 : ℝ))
    (F := fun t : ℝ => fun p : ℝ × ℂ => ‖t⁻¹ • ((turn t p).2-p.2)-tangent p‖^4)
    (f := fun _ : ℝ × ℂ => (0 : ℝ))
    (fun p => 16*tangentBound p^4)
    (Eventually.of_forall (fun t => by
      unfold turn tangent
      fun_prop))
    (Eventually.of_forall (fun t => ae_of_all _ (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact quotient_error_bound t p)))
    integrable_fourth_tangentBound
    (ae_of_all _ (fun p => by
      have hd := (turn_derivative p).tendsto_slope_zero
      have hd' : Tendsto (fun t : ℝ => t⁻¹ • ((turn t p).2-p.2)) (𝓝[≠] 0) (𝓝 (tangent p)) := by
        simpa only [zero_add, turn_zero, tangent] using hd
      have hz := ((hd'.sub (tendsto_const_nhds (x := tangent p))).norm).pow 4
      simpa using hz))
  simpa using h


end D6.WassersteinCubicRotation


/- Own scalar stability ingredient for the Wasserstein root refutation attempt.
   The hypotheses below are NOT yet established for the CLT couplings. -/

namespace D6.WassersteinStability
open MeasureTheory Filter

set_option maxHeartbeats 300000 in
lemma quartic_uniform_convexity (a b : ℝ) :
    (a-b)^4 ≤ 3*a^4+9*b^4-12*b^3*a := by
  have h : 0 ≤ 2*(a-b)^2*(a+2*b)^2 := by positivity
  nlinarith only [h]

set_option maxHeartbeats 300000 in
lemma integral_quartic_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ)
    (hf : Integrable (fun x => f x ^ 4) μ)
    (hg : Integrable (fun x => g x ^ 4) μ)
    (hfg : Integrable (fun x => g x ^ 3 * f x) μ)
    (hd : Integrable (fun x => (f x-g x)^4) μ) :
    (∫ x, (f x-g x)^4 ∂μ) ≤
      3*(∫ x, f x^4 ∂μ)+9*(∫ x, g x^4 ∂μ)-12*(∫ x, g x^3*f x ∂μ) := by
  calc
    _ ≤ ∫ x, 3*f x^4+9*g x^4-12*(g x^3*f x) ∂μ :=
      integral_mono hd (((hf.const_mul 3).add (hg.const_mul 9)).sub (hfg.const_mul 12))
        (fun x => by simpa only [mul_assoc] using quartic_uniform_convexity (f x) (g x))
    _ = _ := by
      rw [integral_sub (f := fun x => 3*f x^4+9*g x^4) (g := fun x => 12*(g x^3*f x))
        ((hf.const_mul 3).add (hg.const_mul 9)) (hfg.const_mul 12),
        integral_add (f := fun x => 3*f x^4) (g := fun x => 9*g x^4)
          (hf.const_mul 3) (hg.const_mul 9)]
      simp only [integral_const_mul]

set_option maxHeartbeats 300000 in
theorem quartic_strong_convergence {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (f g : ℕ → Ω → ℝ) (L : ℝ)
    (hf : ∀ n, Integrable (fun x => f n x ^ 4) (μ n))
    (hg : ∀ n, Integrable (fun x => g n x ^ 4) (μ n))
    (hfg : ∀ n, Integrable (fun x => g n x ^ 3 * f n x) (μ n))
    (hd : ∀ n, Integrable (fun x => (f n x-g n x)^4) (μ n))
    (hflim : Tendsto (fun n => ∫ x, f n x^4 ∂μ n) atTop (nhds L))
    (hglim : Tendsto (fun n => ∫ x, g n x^4 ∂μ n) atTop (nhds L))
    (hcroslim : Tendsto (fun n => ∫ x, g n x^3*f n x ∂μ n) atTop (nhds L)) :
    Tendsto (fun n => ∫ x, (f n x-g n x)^4 ∂μ n) atTop (nhds 0) := by
  have hbound := ((hflim.const_mul 3).add (hglim.const_mul 9)).sub (hcroslim.const_mul 12)
  have hlim : Tendsto
      (fun n => 3*(∫ x, f n x^4 ∂μ n)+9*(∫ x, g n x^4 ∂μ n)-
        12*(∫ x, g n x^3*f n x ∂μ n)) atTop (nhds 0) := by
    have heq : 3*L+9*L-12*L = 0 := by ring
    simpa only [heq] using hbound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => integral_nonneg (fun x => by positivity))
    (fun n => integral_quartic_gap (μ n) (f n) (g n) (hf n) (hg n) (hfg n) (hd n))

end D6.WassersteinStability

/- Own moment algebra for the exponential variance-mixture counterexample route.
   Not a whole-root proof. Integration and transport bridges are separate obligations. -/
namespace D6.WassersteinExpAlgebra
open MvPolynomial
open scoped BigOperators

variable {σ : Type*} [Fintype σ]

set_option maxHeartbeats 300000 in
noncomputable def E : MvPolynomial σ ℝ →ₗ[ℝ] ℝ :=
  { toFun := fun p => Finsupp.linearCombination ℝ
      (fun d : σ →₀ ℕ => ∏ i, ((d i).factorial : ℝ)) (AddMonoidAlgebra.coeff p)
    map_add' := fun p q => by
      exact map_add (Finsupp.linearCombination ℝ
        (fun d : σ →₀ ℕ => ∏ i, ((d i).factorial : ℝ))) _ _
    map_smul' := fun a p => by
      exact map_smul (Finsupp.linearCombination ℝ
        (fun d : σ →₀ ℕ => ∏ i, ((d i).factorial : ℝ))) a _ }

set_option maxHeartbeats 300000 in
lemma E_monomial (d : σ →₀ ℕ) (a : ℝ) :
    E (monomial d a) = a * ∏ i, ((d i).factorial : ℝ) := by
  classical
  change Finsupp.linearCombination ℝ
    (fun d : σ →₀ ℕ => ∏ i, ((d i).factorial : ℝ)) (Finsupp.single d a) = _
  simpa only [smul_eq_mul] using (Finsupp.linearCombination_single ℝ
    (v := fun d : σ →₀ ℕ => ∏ i, ((d i).factorial : ℝ)) a d)

@[simp] lemma E_one : E (1 : MvPolynomial σ ℝ) = 1 := by
  change E (monomial (0 : σ →₀ ℕ) (1 : ℝ)) = 1
  rw [E_monomial]
  simp

set_option maxHeartbeats 300000 in
lemma E_C_mul (a : ℝ) (p : MvPolynomial σ ℝ) : E (C a*p) = a*E p := by
  rw [← smul_eq_C_mul, map_smul]
  rfl

set_option maxHeartbeats 300000 in
lemma E_X_monomial (i : σ) (d : σ →₀ ℕ) (a : ℝ) :
    E (X i * monomial d a) = (d i+1 : ℝ) * E (monomial d a) := by
  classical
  rw [X, monomial_mul, E_monomial, E_monomial]
  have hp : (∏ j, ((((Finsupp.single i 1 : σ →₀ ℕ) + d) j).factorial : ℝ)) =
      (d i+1 : ℝ) * ∏ j, ((d j).factorial : ℝ) := by
    have he (j : σ) : ((((Finsupp.single i 1 : σ →₀ ℕ)+d) j).factorial : ℝ) =
        (if j=i then (d i+1 : ℝ) else 1) * (d j).factorial := by
      by_cases hj : j=i
      · subst j
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        rw [Nat.add_comm 1, Nat.factorial_succ]
        push_cast
        rfl
      · simp [Finsupp.single_apply, hj, Ne.symm hj]
    simp_rw [he]
    rw [Finset.prod_mul_distrib]
    simp
  rw [hp]
  ring

set_option maxHeartbeats 300000 in
theorem exponential_stein (i : σ) (p : MvPolynomial σ ℝ) :
    E ((X i-1)*p) = E (X i*pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [X_mul_pderiv_monomial, map_nsmul, sub_mul, one_mul, map_sub, E_X_monomial]
    simp only [nsmul_eq_mul]
    ring
  | add p q hp hq =>
    simp only [mul_add, map_add, hp, hq]

set_option maxHeartbeats 300000 in
noncomputable def center : MvPolynomial σ ℝ := ∑ i, (X i-1)

set_option maxHeartbeats 300000 in
lemma center_derivative (i : σ) : pderiv i (center : MvPolynomial σ ℝ) = 1 := by
  classical
  simp [center, map_sum]

set_option maxHeartbeats 300000 in
lemma sum_X_eq_center : (∑ i, (X i : MvPolynomial σ ℝ)) = center + C (Fintype.card σ : ℝ) := by
  classical
  simp [center, Finset.sum_sub_distrib]

set_option maxHeartbeats 300000 in
lemma E_center_mul (p : MvPolynomial σ ℝ) :
    E (center*p) = ∑ i, E (X i*pderiv i p) := by
  classical
  simp only [center, Finset.sum_mul, map_sum, exponential_stein]

@[simp] lemma E_center : E (center : MvPolynomial σ ℝ) = 0 := by
  have h := E_center_mul (σ := σ) 1
  simpa using h

set_option maxHeartbeats 300000 in
theorem central_moment_recurrence (k : ℕ) :
    E ((center : MvPolynomial σ ℝ)^(k+2)) =
      (k+1 : ℝ) * (E ((center : MvPolynomial σ ℝ)^(k+1)) +
        (Fintype.card σ : ℝ)*E ((center : MvPolynomial σ ℝ)^k)) := by
  classical
  have hd (i : σ) : pderiv i ((center : MvPolynomial σ ℝ)^(k+1)) =
      (k+1 : ℝ) • (center : MvPolynomial σ ℝ)^k := by
    simp [pderiv_pow, center_derivative, Algebra.smul_def]
  calc
    _ = E (center * (center : MvPolynomial σ ℝ)^(k+1)) := by rw [pow_succ' (center : MvPolynomial σ ℝ) (k+1)]
    _ = ∑ i, E (X i*pderiv i ((center : MvPolynomial σ ℝ)^(k+1))) := E_center_mul _
    _ = (k+1 : ℝ) * ∑ i, E (X i*(center : MvPolynomial σ ℝ)^k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hd, mul_smul_comm, map_smul]
      rfl
    _ = (k+1 : ℝ) * E ((∑ i, X i)*(center : MvPolynomial σ ℝ)^k) := by
      rw [Finset.sum_mul, map_sum]
    _ = _ := by
      congr 1
      rw [sum_X_eq_center, add_mul, map_add, ← pow_succ', E_C_mul]

set_option maxHeartbeats 300000 in
def standardizedMoment (e : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k+2 => (k+1 : ℝ)*(standardizedMoment e k + e*standardizedMoment e (k+1))

set_option maxHeartbeats 300000 in
lemma standardizedMoment_three (e : ℝ) : standardizedMoment e 3 = 2*e := by
  norm_num [standardizedMoment]

set_option maxHeartbeats 300000 in
lemma standardizedMoment_five (e : ℝ) : standardizedMoment e 5 = 20*e+24*e^3 := by
  norm_num [standardizedMoment]
  ring

set_option maxHeartbeats 300000 in
lemma standardizedMoment_seven (e : ℝ) :
    standardizedMoment e 7 = 210*e+924*e^3+720*e^5 := by
  norm_num [standardizedMoment]
  ring

set_option maxHeartbeats 300000 in
lemma standardizedMoment_bounds (e : ℝ) (he : 0 ≤ e ∧ e ≤ 1) (k : ℕ) :
    0 ≤ standardizedMoment e k ∧ standardizedMoment e k ≤ standardizedMoment 1 k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [standardizedMoment]
  | one => norm_num [standardizedMoment]
  | more k hk hk1 =>
    constructor
    · simp only [standardizedMoment]
      exact mul_nonneg (by positivity) (add_nonneg hk.1 (mul_nonneg he.1 hk1.1))
    · simp only [standardizedMoment, one_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add hk.2 ((mul_le_mul_of_nonneg_right he.2 hk1.1).trans (by simpa using hk1.2))

set_option maxHeartbeats 300000 in
theorem standardizedMoment_ten_bound (e : ℝ) (he : 0 ≤ e ∧ e ≤ 1) :
    standardizedMoment e 10 ≤ 1334961 := by
  have h := (standardizedMoment_bounds e he 10).2
  have h1 : standardizedMoment 1 10 = 1334961 := by norm_num [standardizedMoment]
  exact h.trans_eq h1

end D6.WassersteinExpAlgebra
namespace D6.WassersteinScalar
open MeasureTheory Filter
open D6.WassersteinTaylor
open D6.WassersteinExpAlgebra (standardizedMoment standardizedMoment_three standardizedMoment_five standardizedMoment_seven standardizedMoment_ten_bound)
open D6.Wasserstein (normalMoment)
open scoped Topology

structure Family (Ω : Type*) [MeasurableSpace Ω] where
  measure : ℕ → Measure Ω
  prob : ∀ n, IsProbabilityMeasure (measure n)
  eps : ℕ → ℝ
  eps_pos : ∀ n, 0 < eps n
  eps_le_one : ∀ n, eps n ≤ 1
  eps_tendsto : Tendsto eps atTop (𝓝 0)
  D : ℕ → Ω → ℝ
  S : ℕ → Ω → ℝ
  Z : ℕ → Ω → ℝ
  measurableD : ∀ n, AEStronglyMeasurable (D n) (measure n)
  measurableS : ∀ n, AEStronglyMeasurable (S n) (measure n)
  measurableZ : ∀ n, AEStronglyMeasurable (Z n) (measure n)
  relation : ∀ n x, S n x-Z n x = eps n*D n x
  integrableD4 : ∀ n, Integrable (fun x => (D n x)^4) (measure n)
  integrableS : ∀ n k, Integrable (fun x => (S n x)^k) (measure n)
  integrableZ : ∀ n k, Integrable (fun x => (Z n x)^k) (measure n)
  source_moment : ∀ n k, (∫ x, (S n x)^k ∂measure n) = standardizedMoment (eps n) k
  gaussian_moment : ∀ n k, (∫ x, (Z n x)^k ∂measure n) = (normalMoment k : ℝ)
  fourth_tendsto : Tendsto (fun n => ∫ x, (D n x)^4 ∂measure n) atTop (𝓝 (20/27))

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 300000 in
instance family_probability (A : Family Ω) (n : ℕ) : IsProbabilityMeasure (A.measure n) := A.prob n

namespace Family
variable (A : Family Ω)

set_option maxHeartbeats 300000 in
noncomputable def R (r n : ℕ) : Ω → ℝ :=
  remainder r (A.eps n) (A.D n) (A.S n) (A.Z n)

set_option maxHeartbeats 300000 in
lemma integrable_absS10 (n : ℕ) : Integrable (fun x => |A.S n x|^10) (A.measure n) := by
  simpa only [Real.norm_eq_abs,abs_pow] using (A.integrableS n 10).norm
set_option maxHeartbeats 300000 in
lemma integrable_absZ10 (n : ℕ) : Integrable (fun x => |A.Z n x|^10) (A.measure n) := by
  simpa only [Real.norm_eq_abs,abs_pow] using (A.integrableZ n 10).norm

set_option maxHeartbeats 300000 in
lemma source_tenth_le (n : ℕ) : (∫ x, |A.S n x|^10 ∂A.measure n) ≤ 1334961 := by
  simp_rw [(show Even (10:ℕ) by decide).pow_abs]
  rw [A.source_moment]
  exact standardizedMoment_ten_bound _ ⟨(A.eps_pos n).le,A.eps_le_one n⟩

set_option maxHeartbeats 300000 in
lemma gaussian_tenth (n : ℕ) : (∫ x, |A.Z n x|^10 ∂A.measure n) = 945 := by
  simp_rw [(show Even (10:ℕ) by decide).pow_abs]
  rw [A.gaussian_moment]
  norm_num [normalMoment]

set_option maxHeartbeats 300000 in
lemma integrable_R (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 7) (n : ℕ) :
    Integrable (A.R r n) (A.measure n) :=
  integrable_remainder (A.measure n) r hr (A.eps n) (A.eps_pos n)
    (A.D n) (A.S n) (A.Z n) (A.measurableD n) (A.measurableS n) (A.measurableZ n)
    (A.relation n) (A.integrableD4 n) (A.integrable_absS10 n) (A.integrable_absZ10 n)

set_option maxHeartbeats 300000 in
lemma remainder_tendsto (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 7) :
    Tendsto (fun n => ∫ x, A.R r n x ∂A.measure n) atTop (𝓝 0) := by
  let B : ℝ := 18*(2+262144*(1+1334961+945))
  have he : Tendsto (fun n => A.eps n*B) atTop (𝓝 0) := by
    simpa only [zero_mul] using A.eps_tendsto.mul_const B
  have hD : ∀ᶠ n in atTop, (∫ x, (A.D n x)^4 ∂A.measure n) ≤ 2 :=
    (A.fourth_tendsto.eventually (gt_mem_nhds (by norm_num : (20/27:ℝ) < 2))).mono (fun _ h => h.le)
  have hbound : ∀ᶠ n in atTop, |∫ x, A.R r n x ∂A.measure n| ≤ A.eps n*B := by
    filter_upwards [hD] with n hn
    have hM := integral_magnitude_tenth_le (A.measure n) (A.S n) (A.Z n)
      (A.measurableS n) (A.measurableZ n) (A.integrable_absS10 n) (A.integrable_absZ10 n)
    have hS := A.source_tenth_le n
    rw [A.gaussian_tenth] at hM
    calc
      _ ≤ 18*A.eps n*((∫ x, (A.D n x)^4 ∂A.measure n)+
        (∫ x, magnitude (A.S n x) (A.Z n x)^10 ∂A.measure n)) :=
        integral_remainder_bound (A.measure n) r hr (A.eps n) (A.eps_pos n)
          (A.D n) (A.S n) (A.Z n) (A.measurableD n) (A.measurableS n) (A.measurableZ n)
          (A.relation n) (A.integrableD4 n) (A.integrable_absS10 n) (A.integrable_absZ10 n)
      _ ≤ 18*A.eps n*(2+262144*(1+1334961+945)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (A.eps_pos n).le)
        linarith
      _ = _ := by dsimp [B]; ring
  have habs : Tendsto (fun n => |∫ x, A.R r n x ∂A.measure n|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall (fun n => abs_nonneg _)) hbound
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

set_option maxHeartbeats 300000 in
noncomputable def cross (r n : ℕ) (x : Ω) : ℝ := A.D n x*(A.Z n x)^(r-1)

set_option maxHeartbeats 300000 in
lemma cross_eq (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 7) (n : ℕ) :
    A.cross r n = fun x => (((A.S n x)^r-(A.Z n x)^r)/A.eps n-A.R r n x)/(r:ℝ) := by
  funext x
  have hr0 : (r:ℝ) ≠ 0 := by rcases hr with rfl | rfl | rfl <;> norm_num
  dsimp [cross,R,remainder]
  field_simp [hr0,ne_of_gt (A.eps_pos n)]
  <;> ring

set_option maxHeartbeats 300000 in
lemma integrable_cross (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 7) (n : ℕ) :
    Integrable (A.cross r n) (A.measure n) := by
  rw [A.cross_eq r hr n]
  exact ((((A.integrableS n r).sub (A.integrableZ n r)).div_const (A.eps n)).sub
    (A.integrable_R r hr n)).div_const (r:ℝ)

set_option maxHeartbeats 300000 in
lemma integral_cross_eq (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 7) (n : ℕ) :
    (∫ x, A.cross r n x ∂A.measure n) =
      (((∫ x, (A.S n x)^r ∂A.measure n)-(∫ x, (A.Z n x)^r ∂A.measure n))/A.eps n-
        (∫ x, A.R r n x ∂A.measure n))/(r:ℝ) := by
  rw [A.cross_eq r hr n,integral_div]
  rw [integral_sub (f := fun x => ((A.S n x)^r-(A.Z n x)^r)/A.eps n) (g := A.R r n)
    (((A.integrableS n r).sub (A.integrableZ n r)).div_const (A.eps n)) (A.integrable_R r hr n)]
  rw [integral_div,integral_sub (f := fun x => (A.S n x)^r) (g := fun x => (A.Z n x)^r)
    (A.integrableS n r) (A.integrableZ n r)]

set_option maxHeartbeats 300000 in
lemma cross_tendsto (r : ℕ) (hr : r = 3 ∨ r = 5 ∨ r = 7) (L : ℝ)
    (hm : Tendsto (fun n => ((∫ x, (A.S n x)^r ∂A.measure n)-
      (∫ x, (A.Z n x)^r ∂A.measure n))/A.eps n) atTop (𝓝 L)) :
    Tendsto (fun n => ∫ x, A.cross r n x ∂A.measure n) atTop (𝓝 (L/(r:ℝ))) := by
  simpa only [A.integral_cross_eq r hr,sub_zero] using
    (hm.sub (A.remainder_tendsto r hr)).div_const (r:ℝ)


set_option maxHeartbeats 300000 in
lemma meanD_eq_zero (n : ℕ) : Integrable (A.D n) (A.measure n) ∧ (∫ x, A.D n x ∂A.measure n) = 0 := by
  have hEq : A.D n = fun x => (A.S n x-A.Z n x)/A.eps n := by
    funext x
    apply (eq_div_iff (ne_of_gt (A.eps_pos n))).mpr
    rw [mul_comm]
    exact (A.relation n x).symm
  have hS : Integrable (A.S n) (A.measure n) := by simpa only [pow_one] using A.integrableS n 1
  have hZ : Integrable (A.Z n) (A.measure n) := by simpa only [pow_one] using A.integrableZ n 1
  have hSm : (∫ x, A.S n x ∂A.measure n) = 0 := by
    simpa only [pow_one,standardizedMoment] using A.source_moment n 1
  have hZm : (∫ x, A.Z n x ∂A.measure n) = 0 := by
    simpa only [pow_one,normalMoment,Int.cast_zero] using A.gaussian_moment n 1
  constructor
  · rw [hEq]
    exact (hS.sub hZ).div_const (A.eps n)
  · rw [hEq,integral_div,integral_sub hS hZ,hSm,hZm]
    simp

set_option maxHeartbeats 300000 in
lemma cross_three_tendsto : Tendsto (fun n => ∫ x, A.cross 3 n x ∂A.measure n) atTop (𝓝 (2/3)) := by
  apply A.cross_tendsto 3 (Or.inl rfl) 2
  have heq (n : ℕ) : ((∫ x, (A.S n x)^3 ∂A.measure n)-
      (∫ x, (A.Z n x)^3 ∂A.measure n))/A.eps n = 2 := by
    rw [A.source_moment,A.gaussian_moment,standardizedMoment_three]
    norm_num [normalMoment]
    field_simp [ne_of_gt (A.eps_pos n)]
  simp_rw [heq]
  exact tendsto_const_nhds

set_option maxHeartbeats 300000 in
lemma cross_five_tendsto : Tendsto (fun n => ∫ x, A.cross 5 n x ∂A.measure n) atTop (𝓝 4) := by
  have heq (n : ℕ) : ((∫ x, (A.S n x)^5 ∂A.measure n)-
      (∫ x, (A.Z n x)^5 ∂A.measure n))/A.eps n = 20+24*(A.eps n)^2 := by
    rw [A.source_moment,A.gaussian_moment,standardizedMoment_five]
    norm_num [normalMoment]
    field_simp [ne_of_gt (A.eps_pos n)]
    <;> ring
  have hm : Tendsto (fun n => ((∫ x, (A.S n x)^5 ∂A.measure n)-
      (∫ x, (A.Z n x)^5 ∂A.measure n))/A.eps n) atTop (𝓝 20) := by
    simp_rw [heq]
    simpa using (tendsto_const_nhds (x := (20:ℝ))).add ((A.eps_tendsto.pow 2).const_mul 24)
  have h := A.cross_tendsto 5 (Or.inr (Or.inl rfl)) 20 hm
  norm_num at h
  exact h

set_option maxHeartbeats 300000 in
lemma cross_seven_tendsto : Tendsto (fun n => ∫ x, A.cross 7 n x ∂A.measure n) atTop (𝓝 30) := by
  have heq (n : ℕ) : ((∫ x, (A.S n x)^7 ∂A.measure n)-
      (∫ x, (A.Z n x)^7 ∂A.measure n))/A.eps n = 210+924*(A.eps n)^2+720*(A.eps n)^4 := by
    rw [A.source_moment,A.gaussian_moment,standardizedMoment_seven]
    norm_num [normalMoment]
    field_simp [ne_of_gt (A.eps_pos n)]
    <;> ring
  have hm : Tendsto (fun n => ((∫ x, (A.S n x)^7 ∂A.measure n)-
      (∫ x, (A.Z n x)^7 ∂A.measure n))/A.eps n) atTop (𝓝 210) := by
    simp_rw [heq]
    simpa using ((tendsto_const_nhds (x := (210:ℝ))).add
      ((A.eps_tendsto.pow 2).const_mul 924)).add ((A.eps_tendsto.pow 4).const_mul 720)
  have h := A.cross_tendsto 7 (Or.inr (Or.inr rfl)) 210 hm
  norm_num at h
  exact h


end Family
end D6.WassersteinScalar
namespace D6.WassersteinScalar.Family
open MeasureTheory Filter
open D6.WassersteinScalar
open D6.Wasserstein (normalMoment)
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 300000 in
noncomputable def linValue : List (ℝ × (Ω → ℝ)) → Ω → ℝ
  | [], _ => 0
  | (c,f)::l, x => c*f x+linValue l x

set_option maxHeartbeats 300000 in
lemma integrable_linValue (μ : Measure Ω) (l : List (ℝ × (Ω → ℝ)))
    (hl : ∀ t ∈ l, Integrable t.2 μ) : Integrable (linValue l) μ := by
  induction l with
  | nil => change Integrable (fun _ : Ω => (0:ℝ)) μ; simp
  | cons t l ih =>
    exact ((hl t (by simp)).const_mul t.1).add (ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)))

set_option maxHeartbeats 300000 in
lemma integral_linValue (μ : Measure Ω) (l : List (ℝ × (Ω → ℝ)))
    (hl : ∀ t ∈ l, Integrable t.2 μ) :
    (∫ x, linValue l x ∂μ) = (l.map (fun t => t.1*(∫ x, t.2 x ∂μ))).sum := by
  induction l with
  | nil => simp [linValue]
  | cons t l ih =>
    have htail : ∀ s ∈ l, Integrable s.2 μ := fun s hs => hl s (List.mem_cons_of_mem _ hs)
    change (∫ x, t.1*t.2 x+linValue l x ∂μ) = _
    rw [integral_add ((hl t (by simp)).const_mul t.1) (integrable_linValue μ l htail),
      integral_const_mul,ih htail]
    rfl

variable (A : Family Ω)

set_option maxHeartbeats 300000 in
noncomputable def g (n : ℕ) (x : Ω) : ℝ := ((A.Z n x)^2-1)/3
set_option maxHeartbeats 300000 in
noncomputable def fourthTerms (n : ℕ) : List (ℝ × (Ω → ℝ)) :=
  [(1,fun x => (A.Z n x)^8),(-4,fun x => (A.Z n x)^6),
    (6,fun x => (A.Z n x)^4),(-4,fun x => (A.Z n x)^2),(1,fun x => (A.Z n x)^0)]

set_option maxHeartbeats 300000 in
lemma fourthTerms_integrable (n : ℕ) : ∀ t ∈ A.fourthTerms n, Integrable t.2 (A.measure n) := by
  intro t ht
  simp only [fourthTerms,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact A.integrableZ n 8
  · exact A.integrableZ n 6
  · exact A.integrableZ n 4
  · exact A.integrableZ n 2
  · exact A.integrableZ n 0

set_option maxHeartbeats 300000 in
lemma g_fourth_value (n : ℕ) (x : Ω) : (A.g n x)^4 = linValue (A.fourthTerms n) x/81 := by
  simp only [g,linValue,fourthTerms]
  ring

set_option maxHeartbeats 300000 in
lemma integrable_g4 (n : ℕ) : Integrable (fun x => (A.g n x)^4) (A.measure n) := by
  simp_rw [A.g_fourth_value]
  exact (integrable_linValue (A.measure n) (A.fourthTerms n) (A.fourthTerms_integrable n)).div_const 81

set_option maxHeartbeats 300000 in
lemma integral_g4 (n : ℕ) : (∫ x, (A.g n x)^4 ∂A.measure n) = 20/27 := by
  simp_rw [A.g_fourth_value]
  rw [integral_div,integral_linValue (A.measure n) (A.fourthTerms n) (A.fourthTerms_integrable n)]
  simp only [fourthTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Prod.fst,Prod.snd]
  simp_rw [A.gaussian_moment]
  norm_num [normalMoment]

set_option maxHeartbeats 300000 in
noncomputable def cubicTerms (n : ℕ) : List (ℝ × (Ω → ℝ)) :=
  [(1,A.cross 7 n),(-3,A.cross 5 n),(3,A.cross 3 n),(-1,A.D n)]

set_option maxHeartbeats 300000 in
lemma cubicTerms_integrable (n : ℕ) : ∀ t ∈ A.cubicTerms n, Integrable t.2 (A.measure n) := by
  intro t ht
  simp only [cubicTerms,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact A.integrable_cross 7 (Or.inr (Or.inr rfl)) n
  · exact A.integrable_cross 5 (Or.inr (Or.inl rfl)) n
  · exact A.integrable_cross 3 (Or.inl rfl) n
  · exact (A.meanD_eq_zero n).1

set_option maxHeartbeats 300000 in
lemma g_cubic_value (n : ℕ) (x : Ω) : (A.g n x)^3*A.D n x = linValue (A.cubicTerms n) x/27 := by
  simp only [g,linValue,cubicTerms,cross]
  norm_num
  ring

set_option maxHeartbeats 300000 in
lemma integrable_g3D (n : ℕ) : Integrable (fun x => (A.g n x)^3*A.D n x) (A.measure n) := by
  simp_rw [A.g_cubic_value]
  exact (integrable_linValue (A.measure n) (A.cubicTerms n) (A.cubicTerms_integrable n)).div_const 27

set_option maxHeartbeats 300000 in
lemma integral_g3D (n : ℕ) : (∫ x, (A.g n x)^3*A.D n x ∂A.measure n) =
    ((∫ x, A.cross 7 n x ∂A.measure n)-3*(∫ x, A.cross 5 n x ∂A.measure n)+
      3*(∫ x, A.cross 3 n x ∂A.measure n)-(∫ x, A.D n x ∂A.measure n))/27 := by
  simp_rw [A.g_cubic_value]
  rw [integral_div,integral_linValue (A.measure n) (A.cubicTerms n) (A.cubicTerms_integrable n)]
  simp only [cubicTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Prod.fst,Prod.snd]
  ring

set_option maxHeartbeats 300000 in
lemma g3D_tendsto : Tendsto (fun n => ∫ x, (A.g n x)^3*A.D n x ∂A.measure n) atTop (𝓝 (20/27)) := by
  have hD : Tendsto (fun n => ∫ x, A.D n x ∂A.measure n) atTop (𝓝 0) := by
    simp_rw [(A.meanD_eq_zero _).2]
    exact tendsto_const_nhds
  have h := (((A.cross_seven_tendsto.sub (A.cross_five_tendsto.const_mul 3)).add
    (A.cross_three_tendsto.const_mul 3)).sub hD).div_const 27
  have heq : (30-3*4+3*(2/3:ℝ)-0)/27 = 20/27 := by norm_num
  simpa only [A.integral_g3D,heq] using h

set_option maxHeartbeats 300000 in
lemma quartic_sub_bound (a b : ℝ) : (a-b)^4 ≤ 8*(a^4+b^4) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg (a-b)) (abs_sub a b) 4
  have h2 := add_pow_le (abs_nonneg a) (abs_nonneg b) 4
  simp only [(show Even (4:ℕ) by decide).pow_abs] at h1 h2
  norm_num at h2
  exact h1.trans h2

set_option maxHeartbeats 300000 in
lemma integrable_difference_fourth (n : ℕ) :
    Integrable (fun x => (A.D n x-A.g n x)^4) (A.measure n) := by
  have hb := ((A.integrableD4 n).add (A.integrable_g4 n)).const_mul 8
  apply hb.mono' (by
    dsimp [g]
    have hD := A.measurableD n
    have hZ := A.measurableZ n
    fun_prop)
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg ((show Even (4:ℕ) by decide).pow_nonneg _)]
    exact quartic_sub_bound (A.D n x) (A.g n x))

set_option maxHeartbeats 300000 in
theorem strong_quartic :
    Tendsto (fun n => ∫ x, (A.D n x-A.g n x)^4 ∂A.measure n) atTop (𝓝 0) := by
  apply D6.WassersteinStability.quartic_strong_convergence A.measure A.D A.g (20/27)
    A.integrableD4 A.integrable_g4 A.integrable_g3D A.integrable_difference_fourth A.fourth_tendsto
  · simp_rw [A.integral_g4]
    exact tendsto_const_nhds
  · exact A.g3D_tendsto

end D6.WassersteinScalar.Family
namespace D6.WassersteinCoordinates
open MeasureTheory ProbabilityTheory
open D6.WassersteinOrthogonal (E3 qIso qIso_apply qLin_involution qIso_preserves_gaussian)
open D6.WassersteinGaussian3 (Triple gamma)
open D6.WassersteinCubicRotation (gammaThree turn turn_preserves_gaussian)

local instance : IsProbabilityMeasure D6.Wasserstein.gammaTwo := by
  dsimp [D6.Wasserstein.gammaTwo]
  infer_instance
local instance : IsProbabilityMeasure gamma := by
  dsimp [gamma]
  infer_instance
local instance : IsProbabilityMeasure gammaThree := by
  dsimp [gammaThree]
  infer_instance

set_option maxHeartbeats 300000 in
noncomputable def piTriple : (Fin 3 → ℝ) ≃ᵐ Triple where
  toEquiv :=
    { toFun := fun x => ((x 0,x 1),x 2)
      invFun := fun z => ![z.1.1,z.1.2,z.2]
      left_inv := by intro x; funext i; fin_cases i <;> rfl
      right_inv := by rintro ⟨⟨x,y⟩,u⟩; rfl }
  measurable_toFun := by
    change Measurable (fun x : Fin 3 → ℝ => ((x 0,x 1),x 2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Triple => ![z.1.1,z.1.2,z.2])
    fun_prop

set_option maxHeartbeats 300000 in
noncomputable def tripleVector : Triple ≃ᵐ E3 where
  toEquiv :=
    { toFun := fun z => WithLp.toLp 2 ![z.1.1,z.1.2,z.2]
      invFun := fun x => ((x.ofLp 0,x.ofLp 1),x.ofLp 2)
      left_inv := by rintro ⟨⟨x,y⟩,u⟩; rfl
      right_inv := by
        intro x
        apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
        funext i
        fin_cases i <;> rfl }
  measurable_toFun := by
    change Measurable (fun z : Triple => WithLp.toLp 2 ![z.1.1,z.1.2,z.2])
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : E3 => ((x.ofLp 0,x.ofLp 1),x.ofLp 2))
    fun_prop

set_option maxHeartbeats 300000 in
lemma piTriple_preserves : MeasurePreserving piTriple
    (Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)) gamma := by
  have hlast := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => gaussianReal 0 1) (2 : Fin 3)
  have hswap : MeasurePreserving Prod.swap
      ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)))
      ((Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)).prod (gaussianReal 0 1)) :=
    Measure.measurePreserving_swap
  have hpair := (measurePreserving_finTwoArrow (gaussianReal 0 1)).prod
    (MeasurePreserving.id (gaussianReal 0 1))
  convert hpair.comp (hswap.comp hlast) using 1
  · funext x
    rfl
  · rfl

set_option maxHeartbeats 300000 in
lemma tripleVector_preserves : MeasurePreserving tripleVector gamma (stdGaussian E3) := by
  have hv : MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → E3)
      (Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)) (stdGaussian E3) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  convert hv.comp piTriple_preserves.symm using 1
  funext z
  rfl

set_option maxHeartbeats 300000 in
noncomputable def pairComplex : (ℝ × ℝ) ≃ᵐ ℂ where
  toEquiv :=
    { toFun := fun z => (z.1:ℂ)+(z.2:ℂ)*Complex.I
      invFun := fun z => (z.re,z.im)
      left_inv := by rintro ⟨x,y⟩; simp
      right_inv := by intro z; exact Complex.re_add_im z }
  measurable_toFun := by
    change Measurable (fun z : ℝ × ℝ => (z.1:ℂ)+(z.2:ℂ)*Complex.I)
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℂ => (z.re,z.im))
    fun_prop

set_option maxHeartbeats 300000 in
lemma pairComplex_preserves : MeasurePreserving pairComplex D6.Wasserstein.gammaTwo (stdGaussian ℂ) := by
  let f : (Fin 2 → ℝ) → ℂ := fun x => ∑ i : Fin 2, x i • Complex.orthonormalBasisOneI i
  have hf : MeasurePreserving f (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)) (stdGaussian ℂ) :=
    ⟨by fun_prop,(stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI).symm⟩
  convert hf.comp (measurePreserving_finTwoArrow (gaussianReal 0 1)).symm using 1
  · funext z
    change (z.1:ℂ)+(z.2:ℂ)*Complex.I =
      ∑ i : Fin 2, (![z.1,z.2] i) • Complex.orthonormalBasisOneI i
    simp [Fin.sum_univ_succ,Complex.coe_orthonormalBasisOneI,Complex.real_smul]
  · rfl

set_option maxHeartbeats 300000 in
noncomputable def tripleComplex : Triple ≃ᵐ (ℝ × ℂ) :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) pairComplex)

set_option maxHeartbeats 300000 in
lemma tripleComplex_preserves : MeasurePreserving tripleComplex gamma gammaThree := by
  exact ((MeasurePreserving.id (gaussianReal 0 1)).prod pairComplex_preserves).comp
    (measurePreserving_prodAssoc (gaussianReal 0 1) (gaussianReal 0 1) (gaussianReal 0 1))

set_option maxHeartbeats 300000 in
noncomputable def coordinates : E3 ≃ᵐ (ℝ × ℂ) := tripleVector.symm.trans tripleComplex

set_option maxHeartbeats 300000 in
lemma coordinates_preserves : MeasurePreserving coordinates (stdGaussian E3) gammaThree :=
  tripleComplex_preserves.comp tripleVector_preserves.symm

set_option maxHeartbeats 300000 in
noncomputable def rearrange (t : ℝ) (x : E3) : E3 :=
  qIso (coordinates.symm (turn t (coordinates (qIso x))))

set_option maxHeartbeats 300000 in
theorem rearrange_preserves (t : ℝ) :
    MeasurePreserving (rearrange t) (stdGaussian E3) (stdGaussian E3) := by
  exact qIso_preserves_gaussian.comp
    (coordinates_preserves.symm.comp ((turn_preserves_gaussian t).comp
      (coordinates_preserves.comp qIso_preserves_gaussian)))

set_option maxHeartbeats 300000 in
lemma rearrange_zero (x : E3) : rearrange 0 x = x := by
  simp only [rearrange,D6.WassersteinCubicRotation.turn_zero,MeasurableEquiv.symm_apply_apply,
    qIso_apply,qLin_involution]

end D6.WassersteinCoordinates
namespace D6.WassersteinExponential
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option maxHeartbeats 300000 in
noncomputable def expOne : Measure ℝ := expMeasure 1
set_option maxHeartbeats 300000 in
instance : IsProbabilityMeasure expOne := isProbabilityMeasure_expMeasure zero_lt_one

set_option maxHeartbeats 300000 in
lemma expOne_ac : expOne ≪ volume := by
  rw [expOne, expMeasure, gammaMeasure]
  exact withDensity_absolutelyContinuous _ _

set_option maxHeartbeats 300000 in
lemma integral_expOne (f : ℝ → ℝ) :
    (∫ x, f x ∂expOne) = ∫ x in Ioi 0, Real.exp (-x)*f x := by
  have hm : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  have ht : ∀ᵐ x : ℝ ∂volume, gammaPDF 1 1 x < ∞ := ae_of_all _ (fun _ => by simp [gammaPDF])
  have hd (x : ℝ) : (gammaPDF 1 1 x).toReal =
      if 0 ≤ x then Real.exp (-x) else 0 := by
    have he : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
    by_cases hx : 0 ≤ x <;> simp [gammaPDF, gammaPDFReal, hx, he]
  rw [expOne, expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm ht]
  calc
    _ = ∫ x, (Ici (0:ℝ)).indicator (fun x => Real.exp (-x)*f x) x := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        change (gammaPDF 1 1 x).toReal • f x = _
        rw [hd, smul_eq_mul]
        by_cases hx : 0 ≤ x <;> simp [hx])
    _ = _ := by rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

set_option maxHeartbeats 300000 in
theorem expOne_moment (n : ℕ) : (∫ x : ℝ, x^n ∂expOne) = (n.factorial : ℝ) := by
  rw [integral_expOne]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n:ℝ)+1) (r := 1) (by positivity) (by norm_num)
  simpa [Real.rpow_natCast, Real.Gamma_nat_eq_factorial, mul_comm] using h

set_option maxHeartbeats 300000 in
lemma integrable_expOne_pow (n : ℕ) : Integrable (fun x : ℝ => x^n) expOne := by
  apply Integrable.of_integral_ne_zero
  rw [expOne_moment]
  exact_mod_cast Nat.factorial_ne_zero n

set_option maxHeartbeats 300000 in
lemma expOne_positive : ∀ᵐ x : ℝ ∂expOne, 0 < x := by
  have hi : expOne (Iio 0) = 0 := by
    rw [expOne, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  have hz : expOne ({0} : Set ℝ) = 0 := expOne_ac (by simp)
  have hc : expOne (Iic 0) = 0 := by
    apply le_antisymm _ bot_le
    calc
      _ ≤ expOne (Iio 0 ∪ {0}) := measure_mono (by
        intro x hx
        change x ≤ 0 at hx
        rcases lt_or_eq_of_le hx with h | h
        · exact Or.inl h
        · exact Or.inr h)
      _ ≤ expOne (Iio 0)+expOne {0} := measure_union_le _ _
      _ = 0 := by rw [hi,hz,zero_add]
  apply ae_iff.mpr
  have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by
    ext x
    simp only [mem_setOf_eq, mem_Iic, not_lt]
  rw [hset]
  exact hc

end D6.WassersteinExponential
namespace D6.WassersteinExpAlgebra
open MeasureTheory MvPolynomial
open D6.WassersteinExponential
open scoped BigOperators
variable {σ : Type*} [Fintype σ]

set_option maxHeartbeats 300000 in
lemma eval_monomial_finite (d : σ →₀ ℕ) (a : ℝ) (x : σ → ℝ) :
    eval x (monomial d a) = a * ∏ i, x i ^ d i := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

set_option maxHeartbeats 300000 in
lemma integrable_exp_eval (p : MvPolynomial σ ℝ) :
    Integrable (fun x : σ → ℝ => eval x p) (Measure.pi fun _ => expOne) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    simp_rw [eval_monomial_finite]
    exact (Integrable.fintype_prod (fun i : σ => integrable_expOne_pow (d i))).const_mul a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq

set_option maxHeartbeats 300000 in
lemma integral_exp_eval (p : MvPolynomial σ ℝ) :
    (∫ x : σ → ℝ, eval x p ∂Measure.pi (fun _ => expOne)) = E p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    simp_rw [eval_monomial_finite]
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i : σ => fun x : ℝ => x ^ d i)]
    simp_rw [expOne_moment]
    exact (E_monomial d a).symm
  | add p q hp hq =>
    simp_rw [map_add]
    rw [integral_add (integrable_exp_eval p) (integrable_exp_eval q), hp, hq]

set_option maxHeartbeats 300000 in
lemma E_scaled_center_pow (e : ℝ) (k : ℕ) :
    E ((C e * (center : MvPolynomial σ ℝ))^k) = e^k * E ((center : MvPolynomial σ ℝ)^k) := by
  rw [mul_pow, ← map_pow, E_C_mul]

set_option maxHeartbeats 300000 in
lemma E_standardized_recurrence (e : ℝ) (he : e^2 * (Fintype.card σ : ℝ) = 1) (k : ℕ) :
    E ((C e * (center : MvPolynomial σ ℝ))^(k+2)) =
      (k+1 : ℝ) * (E ((C e * (center : MvPolynomial σ ℝ))^k) +
        e * E ((C e * (center : MvPolynomial σ ℝ))^(k+1))) := by
  rw [E_scaled_center_pow, E_scaled_center_pow, E_scaled_center_pow, central_moment_recurrence]
  have hs : e^(k+2) * (Fintype.card σ : ℝ) = e^k := by
    calc
      _ = e^k * (e^2 * (Fintype.card σ : ℝ)) := by ring
      _ = _ := by rw [he, mul_one]
  calc
    _ = (k+1 : ℝ) * (e^(k+2) * (Fintype.card σ : ℝ) * E ((center : MvPolynomial σ ℝ)^k) +
      e * (e^(k+1) * E ((center : MvPolynomial σ ℝ)^(k+1)))) := by ring
    _ = _ := by rw [hs]

set_option maxHeartbeats 300000 in
lemma E_standardized (e : ℝ) (he : e^2 * (Fintype.card σ : ℝ) = 1) (k : ℕ) :
    E ((C e * (center : MvPolynomial σ ℝ))^k) = standardizedMoment e k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [standardizedMoment]
  | one => simp [standardizedMoment, E_C_mul]
  | more k hk hk1 => rw [E_standardized_recurrence e he k, hk, hk1]; rfl

set_option maxHeartbeats 300000 in
lemma eval_center (x : σ → ℝ) : eval x (center : MvPolynomial σ ℝ) = ∑ i, (x i-1) := by
  classical
  simp [center]

set_option maxHeartbeats 300000 in
theorem standardized_exp_sum_moment (e : ℝ) (he : e^2 * (Fintype.card σ : ℝ) = 1) (k : ℕ) :
    (∫ x : σ → ℝ, (e * ∑ i, (x i-1))^k ∂Measure.pi (fun _ => expOne)) = standardizedMoment e k := by
  have h := integral_exp_eval ((C e * (center : MvPolynomial σ ℝ))^k)
  simp only [map_pow, map_mul, eval_C, eval_center] at h
  rw [h]
  exact E_standardized e he k

end D6.WassersteinExpAlgebra
namespace D6.WassersteinSource
open MeasureTheory ProbabilityTheory Filter MvPolynomial
open D6.WassersteinExponential (expOne expOne_ac)
open D6.WassersteinExpAlgebra (center integrable_exp_eval integral_exp_eval standardizedMoment E_standardized standardized_exp_sum_moment eval_center)
open scoped ENNReal BigOperators Topology
abbrev E1 := EuclideanSpace ℝ (Fin 1)

set_option maxHeartbeats 300000 in
noncomputable def eps (n : ℕ) : ℝ := (Real.sqrt ((n+1:ℕ):ℝ))⁻¹
set_option maxHeartbeats 300000 in
lemma eps_pos (n : ℕ) : 0 < eps n := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
set_option maxHeartbeats 300000 in
lemma eps_le_one (n : ℕ) : eps n ≤ 1 := by
  have hs : 1 ≤ Real.sqrt ((n+1:ℕ):ℝ) := by
    have h0 := Real.sqrt_nonneg (((n+1:ℕ):ℝ))
    have h1 := Real.sq_sqrt (show (0:ℝ) ≤ ((n+1:ℕ):ℝ) by positivity)
    have hn : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    nlinarith
  exact (inv_le_one₀ (Real.sqrt_pos.mpr (by positivity))).mpr hs
set_option maxHeartbeats 300000 in
lemma eps_square_card (n : ℕ) : eps n^2*(Fintype.card (Fin (n+1)) : ℝ) = 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ ((n+1:ℕ):ℝ) by positivity)
  dsimp [eps]
  rw [inv_pow]
  simp only [Fintype.card_fin]
  calc
    _ = (Real.sqrt (((n+1:ℕ):ℝ))^2)⁻¹*Real.sqrt (((n+1:ℕ):ℝ))^2 := by rw [hs]
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (Real.sqrt_pos.mpr (by positivity)).ne')
set_option maxHeartbeats 300000 in
lemma eps_tendsto : Tendsto eps atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

set_option maxHeartbeats 300000 in
noncomputable def rawFn (n : ℕ) (x : Fin (n+1) → ℝ) : ℝ := eps n * ∑ i, (x i-1)
set_option maxHeartbeats 300000 in
lemma rawFn_measurable (n : ℕ) : Measurable (rawFn n) := by
  apply Continuous.measurable
  unfold rawFn
  fun_prop

set_option maxHeartbeats 300000 in
noncomputable def rawLaw (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin (n+1) => expOne)).map (rawFn n)
set_option maxHeartbeats 300000 in
instance rawLaw_probability (n : ℕ) : IsProbabilityMeasure (rawLaw n) :=
  Measure.isProbabilityMeasure_map (rawFn_measurable n).aemeasurable

set_option maxHeartbeats 300000 in
lemma integrable_rawFn_pow (n k : ℕ) :
    Integrable (fun x => (rawFn n x)^k) (Measure.pi (fun _ : Fin (n+1) => expOne)) := by
  have h := integrable_exp_eval ((C (eps n)*(center : MvPolynomial (Fin (n+1)) ℝ))^k)
  simpa only [map_pow,map_mul,eval_C,eval_center,rawFn] using h
set_option maxHeartbeats 300000 in
lemma integrable_rawLaw_pow (n k : ℕ) : Integrable (fun x : ℝ => x^k) (rawLaw n) := by
  apply (integrable_map_measure (by fun_prop) (rawFn_measurable n).aemeasurable).mpr
  exact integrable_rawFn_pow n k
set_option maxHeartbeats 300000 in
lemma rawLaw_moment (n k : ℕ) : (∫ x : ℝ, x^k ∂rawLaw n) = standardizedMoment (eps n) k := by
  rw [rawLaw,integral_map (rawFn_measurable n).aemeasurable (by fun_prop)]
  exact standardized_exp_sum_moment (eps n) (eps_square_card n) k

set_option maxHeartbeats 300000 in
noncomputable def eta : Measure ℝ := expOne.map (fun x : ℝ => x-1)
set_option maxHeartbeats 300000 in
instance eta_probability : IsProbabilityMeasure eta := Measure.isProbabilityMeasure_map (by fun_prop)
set_option maxHeartbeats 300000 in
lemma rawLaw_zero : rawLaw 0 = eta := by
  have hu := (measurePreserving_funUnique expOne (Fin 1)).map_eq
  rw [eta,← hu,Measure.map_map (by fun_prop) (by fun_prop)]
  unfold rawLaw
  congr 1
  funext x
  simp [rawFn,eps,Fin.sum_univ_succ,MeasurableEquiv.funUnique]
set_option maxHeartbeats 300000 in
lemma eta_moment (k : ℕ) : (∫ x : ℝ, x^k ∂eta) = standardizedMoment 1 k := by
  rw [← rawLaw_zero,rawLaw_moment]
  norm_num [eps]
set_option maxHeartbeats 300000 in
lemma integrable_eta_pow (k : ℕ) : Integrable (fun x : ℝ => x^k) eta := by
  rw [← rawLaw_zero]
  exact integrable_rawLaw_pow 0 k
set_option maxHeartbeats 300000 in
lemma eta_ac : eta ≪ volume := by
  have h := (MeasurableEquiv.addRight (-1:ℝ)).measurableEmbedding.absolutelyContinuous_map expOne_ac
  change expOne.map (fun x : ℝ => x+(-1)) ≪ (volume : Measure ℝ).map (fun x : ℝ => x+(-1)) at h
  rw [(measurePreserving_add_right (volume : Measure ℝ) (-1:ℝ)).map_eq] at h
  simpa only [eta,sub_eq_add_neg] using h

set_option maxHeartbeats 300000 in
lemma memLp_of_even_moment (μ : Measure ℝ) (k : ℕ) (hk : Even k) (hk0 : k ≠ 0)
    (hint : Integrable (fun x : ℝ => x^k) μ) : MemLp (fun x : ℝ => x) k μ := by
  apply (integrable_norm_rpow_iff (by fun_prop) (by exact_mod_cast hk0) (by simp)).mp
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs,hk.pow_abs] using hint
set_option maxHeartbeats 300000 in
lemma rawLaw_memLp_four (n : ℕ) : MemLp (fun x : ℝ => x) 4 (rawLaw n) :=
  memLp_of_even_moment (rawLaw n) 4 (by decide) (by decide) (integrable_rawLaw_pow n 4)
set_option maxHeartbeats 300000 in
lemma eta_memLp_six : MemLp (fun x : ℝ => x) 6 eta :=
  memLp_of_even_moment eta 6 (by decide) (by decide) (integrable_eta_pow 6)

set_option maxHeartbeats 300000 in
noncomputable def oneIso : ℝ ≃ₗᵢ[ℝ] E1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
set_option maxHeartbeats 300000 in
lemma oneIso_apply (x : ℝ) (i : Fin 1) : (oneIso x).ofLp i = x := by
  exact OrthonormalBasis.singleton_repr x i
set_option maxHeartbeats 300000 in
noncomputable def muOne : Measure E1 := eta.map oneIso
set_option maxHeartbeats 300000 in
instance muOne_probability : IsProbabilityMeasure muOne := Measure.isProbabilityMeasure_map (by fun_prop)
set_option maxHeartbeats 300000 in
lemma muOne_ac : muOne ≪ volume := by
  have h := oneIso.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.absolutelyContinuous_map eta_ac
  change eta.map oneIso ≪ (volume : Measure ℝ).map oneIso at h
  rw [oneIso.measurePreserving.map_eq] at h
  exact h
set_option maxHeartbeats 300000 in
lemma muOne_memLp_six : MemLp (fun x : E1 => x) 6 muOne := by
  apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
  exact eta_memLp_six.continuousLinearMap_comp oneIso.toContinuousLinearEquiv.toContinuousLinearMap
set_option maxHeartbeats 300000 in
lemma muOne_coordinate_moment (k : ℕ) :
    (∫ x : E1, (x.ofLp 0)^k ∂muOne) = standardizedMoment 1 k := by
  rw [muOne,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [oneIso_apply]
  exact eta_moment k
set_option maxHeartbeats 300000 in
lemma muOne_mean : (∫ x : E1, x ∂muOne) = 0 := by
  have hm : (∫ x : ℝ, x ∂eta) = 0 := by simpa only [pow_one,standardizedMoment] using eta_moment 1
  rw [muOne,integral_map (by fun_prop) (by fun_prop)]
  have he := oneIso.toLinearIsometry.integral_comp_comm (μ := eta) (fun x : ℝ => x)
  change (∫ x : ℝ, oneIso x ∂eta) = oneIso (∫ x : ℝ, x ∂eta) at he
  rw [he,hm,map_zero]
set_option maxHeartbeats 300000 in
lemma muOne_covariance (i j : Fin 1) :
    (∫ x : E1, x.ofLp i*x.ofLp j ∂muOne) = if i=j then 1 else 0 := by
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i; subst j
  have h := muOne_coordinate_moment 2
  norm_num [standardizedMoment] at h
  simpa only [pow_two,ite_true] using h
set_option maxHeartbeats 300000 in
lemma muOne_third : (∫ x : E1, x.ofLp 0*x.ofLp 0*x.ofLp 0 ∂muOne) = 2 := by
  have h := muOne_coordinate_moment 3
  norm_num [standardizedMoment] at h
  simpa only [pow_succ,pow_two,pow_one,pow_zero,one_mul] using h

set_option maxHeartbeats 300000 in
noncomputable def normalized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (n : ℕ) : Measure E :=
  (Measure.pi (fun _ : Fin n => μ)).map
    (fun x => (Real.sqrt (n:ℝ))⁻¹ • (∑ i : Fin n, x i))

set_option maxHeartbeats 300000 in
lemma muOne_raw : muOne = expOne.map (fun x : ℝ => oneIso (x-1)) := by
  rw [muOne,eta,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
set_option maxHeartbeats 300000 in
lemma normalized_muOne (n : ℕ) : normalized muOne (n+1) = (rawLaw n).map oneIso := by
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin (n+1) => expOne)
    (f := fun _ => fun x : ℝ => oneIso (x-1)) (fun _ => by fun_prop)
  rw [normalized,muOne_raw,← hpi,Measure.map_map (by fun_prop) (by fun_prop),rawLaw,
    Measure.map_map (by fun_prop) (rawFn_measurable n)]
  congr 1
  funext x
  change (eps n) • (∑ i : Fin (n+1), oneIso (x i-1)) =
    oneIso ((eps n) • (∑ i : Fin (n+1), (x i-1)))
  rw [map_smul,map_sum]
set_option maxHeartbeats 300000 in
lemma normalized_muOne_memLp (n : ℕ) :
    MemLp (fun x : E1 => x) 4 (normalized muOne (n+1)) := by
  rw [normalized_muOne]
  apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
  exact (rawLaw_memLp_four n).continuousLinearMap_comp oneIso.toContinuousLinearEquiv.toContinuousLinearMap

set_option maxHeartbeats 300000 in
lemma gaussian_one_projection : (stdGaussian E1).map (fun x : E1 => x.ofLp 0) = gaussianReal 0 1 := by
  rw [← map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq

end D6.WassersteinSource
namespace D6.WassersteinLp
open MeasureTheory Filter
open D6.WassersteinCoupling (fourth_moment_eq_cost_pow)
open scoped ENNReal Topology
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

set_option maxHeartbeats 300000 in
noncomputable def lp4 (μ : Measure Ω) (f : Ω → E) : ℝ := (eLpNorm f 4 μ).toReal

set_option maxHeartbeats 300000 in
lemma lp4_integral (μ : Measure Ω) (f : Ω → E) (hf : MemLp f 4 μ) :
    lp4 μ f = (∫ x, ‖f x‖^4 ∂μ)^(1/(4:ℝ)) := by
  rw [fourth_moment_eq_cost_pow hf]
  unfold lp4
  simpa only [one_div,Nat.cast_ofNat] using
    (Real.pow_rpow_inv_natCast (x := (eLpNorm f 4 μ).toReal) (n := 4)
      ENNReal.toReal_nonneg (by decide)).symm

set_option maxHeartbeats 300000 in
lemma lp4_triangle (μ : Measure Ω) (f g : Ω → E) (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    lp4 μ f ≤ lp4 μ (f-g)+lp4 μ g := by
  have hd := hf.sub hg
  have h : eLpNorm f 4 μ ≤ eLpNorm (f-g) 4 μ+eLpNorm g 4 μ := by
    calc
      _ = eLpNorm ((f-g)+g) 4 μ := by rw [sub_add_cancel]
      _ ≤ _ := eLpNorm_add_le hd.1 hg.1 (by norm_num)
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd.2.ne,hg.2.ne⟩) h
  rw [ENNReal.toReal_add hd.2.ne hg.2.ne] at ht
  exact ht

set_option maxHeartbeats 300000 in
lemma lp4_reverse_triangle (μ : Measure Ω) (f g : Ω → E) (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    |lp4 μ f-lp4 μ g| ≤ lp4 μ (f-g) := by
  have h1 := lp4_triangle μ f g hf hg
  have h2 := lp4_triangle μ g f hg hf
  have hrev : (g-f) = -(f-g) := (neg_sub _ _).symm
  unfold lp4 at h2
  rw [hrev,eLpNorm_neg] at h2
  change lp4 μ g ≤ lp4 μ (f-g)+lp4 μ f at h2
  apply abs_le.mpr
  constructor <;> linarith

set_option maxHeartbeats 300000 in
theorem fourth_power_stability (μ : ℕ → Measure Ω) (f g : ℕ → Ω → E) (C : ℝ)
    (hf : ∀ n, MemLp (f n) 4 (μ n)) (hg : ∀ n, MemLp (g n) 4 (μ n))
    (hC : ∀ n, (∫ x, ‖g n x‖^4 ∂μ n) = C)
    (he : Tendsto (fun n => ∫ x, ‖f n x-g n x‖^4 ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f n x‖^4 ∂μ n) atTop (𝓝 C) := by
  have heLp : Tendsto (fun n => lp4 (μ n) (f n-g n)) atTop (𝓝 0) := by
    simp_rw [lp4_integral _ _ ((hf _).sub (hg _))]
    exact he.rpow_const_nhds_zero (by norm_num)
  have hG (n : ℕ) : lp4 (μ n) (g n) = C^(1/(4:ℝ)) := by rw [lp4_integral _ _ (hg n),hC n]
  have habs : Tendsto (fun n => |lp4 (μ n) (f n)-C^(1/(4:ℝ))|) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds heLp
      (fun n => abs_nonneg _)
    intro n
    rw [← hG n]
    exact lp4_reverse_triangle (μ n) (f n) (g n) (hf n) (hg n)
  have hs : Tendsto (fun n => lp4 (μ n) (f n)-C^(1/(4:ℝ))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  have hfLp : Tendsto (fun n => lp4 (μ n) (f n)) atTop (𝓝 (C^(1/(4:ℝ)))) := by
    simpa only [sub_add_cancel,zero_add] using hs.add_const (C^(1/(4:ℝ)))
  have hCn : 0 ≤ C := by rw [← hC 0]; exact integral_nonneg (fun x => by positivity)
  have hc : (C^(1/(4:ℝ)))^4 = C := by
    simpa only [one_div,Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (x := C) (n := 4) hCn (by decide))
  have hEq (n : ℕ) : lp4 (μ n) (f n)^4 = (∫ x, ‖f n x‖^4 ∂μ n) := (fourth_moment_eq_cost_pow (hf n)).symm
  simpa only [hEq,hc] using hfLp.pow 4

set_option maxHeartbeats 300000 in
lemma memLp_of_norm_nat_pow {μ : Measure Ω} {f : Ω → E} (p : ℕ) (hp : p ≠ 0)
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun x => ‖f x‖^p) μ) : MemLp f p μ := by
  apply (integrable_norm_rpow_iff hf (by exact_mod_cast hp) (by simp)).mp
  simpa only [ENNReal.toReal_natCast,Real.rpow_natCast] using hint

end D6.WassersteinLp

namespace D6.WassersteinCoordinates
open MeasureTheory ProbabilityTheory Filter
open D6.WassersteinOrthogonal (E3 qIso qIso_apply qLin_apply qLin_involution vec3_last)
open D6.WassersteinCubicRotation (turn tangent gammaThree)
open scoped Topology

set_option maxHeartbeats 300000 in
lemma coordinates_apply (x : E3) : coordinates x =
    (x.ofLp 0,(x.ofLp 1:ℂ)+(x.ofLp 2:ℂ)*Complex.I) := rfl
set_option maxHeartbeats 300000 in
lemma coordinates_symm_apply (p : ℝ × ℂ) : coordinates.symm p =
    WithLp.toLp 2 ![p.1,p.2.re,p.2.im] := rfl

set_option maxHeartbeats 300000 in
noncomputable def planeCLM : ℂ →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(0 : ℂ →L[ℝ] ℝ),Complex.reCLM,Complex.imCLM])
set_option maxHeartbeats 300000 in
lemma plane_apply (z : ℂ) : (planeCLM z).ofLp = ![0,z.re,z.im] := by
  funext i
  fin_cases i <;> simp [planeCLM]
set_option maxHeartbeats 300000 in
lemma plane_norm (z : ℂ) : ‖planeCLM z‖ = ‖z‖ := by
  have hs : ‖planeCLM z‖^2 = ‖z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Complex.sq_norm]
    simp [plane_apply,Fin.sum_univ_succ,Complex.normSq_apply,vec3_last]
    <;> ring
  nlinarith [hs,norm_nonneg (planeCLM z),norm_nonneg z]

set_option maxHeartbeats 300000 in
noncomputable def planeBack : ℂ →L[ℝ] E3 :=
  qIso.toContinuousLinearEquiv.toContinuousLinearMap.comp planeCLM
set_option maxHeartbeats 300000 in
lemma planeBack_norm (z : ℂ) : ‖planeBack z‖ = ‖z‖ := by
  change ‖qIso (planeCLM z)‖ = _
  rw [qIso.norm_map,plane_norm]

set_option maxHeartbeats 300000 in
lemma coordinates_difference (b : ℝ) (z w : ℂ) :
    coordinates.symm (b,z)-coordinates.symm (b,w) = planeCLM (z-w) := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  funext i
  fin_cases i <;> simp [coordinates_symm_apply,plane_apply,WithLp.ofLp_sub,Complex.sub_re,Complex.sub_im]

set_option maxHeartbeats 300000 in
noncomputable def H (x : E3) : E3 := planeBack (tangent (coordinates (qIso x)))

set_option maxHeartbeats 300000 in
lemma tangent_re (p : ℝ × ℂ) : (tangent p).re = -81*p.1^3*p.2.im := by
  simp only [D6.WassersteinCubicRotation.tangent,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring
set_option maxHeartbeats 300000 in
lemma tangent_im (p : ℝ × ℂ) : (tangent p).im = 81*p.1^3*p.2.re := by
  simp only [D6.WassersteinCubicRotation.tangent,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

set_option maxHeartbeats 300000 in
lemma H_apply (x : E3) : (H x).ofLp =
    ![(x.ofLp 0+2*x.ofLp 1+2*x.ofLp 2)^3*(2*x.ofLp 2-2*x.ofLp 1),
      (x.ofLp 0+2*x.ofLp 1+2*x.ofLp 2)^3*(2*x.ofLp 0-x.ofLp 2),
      (x.ofLp 0+2*x.ofLp 1+2*x.ofLp 2)^3*(x.ofLp 1-2*x.ofLp 0)] := by
  funext i
  fin_cases i <;>
    simp [H,planeBack,coordinates_apply,qIso_apply,qLin_apply,plane_apply,
      tangent_re,tangent_im,vec3_last]
    <;> ring

set_option maxHeartbeats 300000 in
lemma rearrange_add (t : ℝ) (x : E3) : rearrange t x = x+
    planeBack ((turn t (coordinates (qIso x))).2-(coordinates (qIso x)).2) := by
  let p := coordinates (qIso x)
  have hd := coordinates_difference p.1 (turn t p).2 p.2
  have hplus : coordinates.symm (turn t p) = coordinates.symm p+
      planeCLM ((turn t p).2-p.2) := by
    exact (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)
  have hx : qIso (coordinates.symm p) = x := by
    simp only [p,MeasurableEquiv.symm_apply_apply,qIso_apply,qLin_involution]
  change qIso (coordinates.symm (turn t p)) = x+qIso (planeCLM ((turn t p).2-p.2))
  rw [hplus,map_add,hx]

set_option maxHeartbeats 300000 in
lemma quotient_error_norm (t : ℝ) (x : E3) :
    ‖t⁻¹ • (rearrange t x-x)-H x‖ =
      ‖t⁻¹ • ((turn t (coordinates (qIso x))).2-(coordinates (qIso x)).2)-
        tangent (coordinates (qIso x))‖ := by
  rw [rearrange_add,add_sub_cancel_left]
  change ‖t⁻¹ • planeBack ((turn t (coordinates (qIso x))).2-(coordinates (qIso x)).2)-
    planeBack (tangent (coordinates (qIso x)))‖ = _
  rw [← map_smul,← map_sub,planeBack_norm]

set_option maxHeartbeats 300000 in
theorem rearrange_L4_derivative :
    Tendsto (fun t : ℝ => ∫ x : E3, ‖t⁻¹ • (rearrange t x-x)-H x‖^4 ∂stdGaussian E3)
      (𝓝[≠] 0) (𝓝 0) := by
  have hp := coordinates_preserves.comp D6.WassersteinOrthogonal.qIso_preserves_gaussian
  have heq (t : ℝ) : (∫ x : E3, ‖t⁻¹ • (rearrange t x-x)-H x‖^4 ∂stdGaussian E3) =
      (∫ p : ℝ × ℂ, ‖t⁻¹ • ((turn t p).2-p.2)-tangent p‖^4 ∂gammaThree) := by
    simp_rw [quotient_error_norm]
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable (by
      unfold D6.WassersteinCubicRotation.turn D6.WassersteinCubicRotation.tangent
      fun_prop)]
    rfl
  simpa only [heq] using D6.WassersteinCubicRotation.turn_L4_derivative

set_option maxHeartbeats 300000 in
noncomputable def V (x : E3) : E3 := WithLp.toLp 2 ![x.ofLp 0^2-1,x.ofLp 1^2-1,0]

set_option maxHeartbeats 300000 in
lemma norm_fourth (x : E3) : ‖x‖^4 = (x.ofLp 0^2+x.ofLp 1^2+x.ofLp 2^2)^2 := by
  calc
    _ = (‖x‖^2)^2 := by ring
    _ = _ := by rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_succ]; ring

set_option maxHeartbeats 300000 in
lemma field_cost_pointwise (t : ℝ) (z : D6.WassersteinGaussian3.Triple) :
    ‖V (tripleVector z)-t • H (tripleVector z)‖^4 =
      ((D6.WassersteinGaussian3.value D6.WassersteinGaussian3.v0 z-
        t*D6.WassersteinGaussian3.value D6.WassersteinGaussian3.h0 z)^2+
       (D6.WassersteinGaussian3.value D6.WassersteinGaussian3.v1 z-
        t*D6.WassersteinGaussian3.value D6.WassersteinGaussian3.h1 z)^2+
       (t*D6.WassersteinGaussian3.value D6.WassersteinGaussian3.h2 z)^2)^2 := by
  rw [norm_fourth]
  simp [V,H_apply,tripleVector,WithLp.ofLp_sub,WithLp.ofLp_smul,
    D6.WassersteinGaussian3.value_v0,D6.WassersteinGaussian3.value_v1,
    D6.WassersteinGaussian3.value_h0,D6.WassersteinGaussian3.value_h1,
    D6.WassersteinGaussian3.value_h2,vec3_last]
  <;> ring

set_option maxHeartbeats 300000 in
lemma field_cost (t : ℝ) :
    (∫ x : E3, ‖V x-t • H x‖^4 ∂stdGaussian E3) = D6.WassersteinGaussian3.cost t := by
  rw [← tripleVector_preserves.integral_comp' (fun x : E3 => ‖V x-t • H x‖^4),
    D6.WassersteinGaussian3.cost_is_fourth_moment]
  exact integral_congr_ae (ae_of_all _ (fun z => field_cost_pointwise t z))

end D6.WassersteinCoordinates

namespace D6.WassersteinSource
open MeasureTheory ProbabilityTheory MvPolynomial
open D6.WassersteinExpAlgebra (standardizedMoment)
open scoped BigOperators ENNReal
abbrev E2 := EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 300000 in
noncomputable def twoCLE : (ℝ × ℝ) ≃L[ℝ] E2 :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
set_option maxHeartbeats 300000 in
lemma twoCLE_apply (p : ℝ × ℝ) : (twoCLE p).ofLp = ![p.1,p.2] := rfl
set_option maxHeartbeats 300000 in
lemma twoCLE_preserves_volume : MeasurePreserving twoCLE := by
  convert (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm using 1 <;> rfl

set_option maxHeartbeats 300000 in
noncomputable def muTwo : Measure E2 := (eta.prod eta).map twoCLE
set_option maxHeartbeats 300000 in
instance muTwo_probability : IsProbabilityMeasure muTwo := Measure.isProbabilityMeasure_map (by fun_prop)
set_option maxHeartbeats 300000 in
lemma muTwo_ac : muTwo ≪ volume := by
  have h := twoCLE.toHomeomorph.measurableEmbedding.absolutelyContinuous_map (eta_ac.prod eta_ac)
  change (eta.prod eta).map twoCLE ≪ (volume : Measure (ℝ × ℝ)).map twoCLE at h
  rw [twoCLE_preserves_volume.map_eq] at h
  exact h
set_option maxHeartbeats 300000 in
lemma eta_pair_memLp : MemLp (fun p : ℝ × ℝ => p) 6 (eta.prod eta) :=
  memLp_prod_iff.mpr ⟨eta_memLp_six.comp_fst eta,eta_memLp_six.comp_snd eta⟩
set_option maxHeartbeats 300000 in
lemma muTwo_memLp_six : MemLp (fun x : E2 => x) 6 muTwo := by
  apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
  exact eta_pair_memLp.continuousLinearMap_comp twoCLE.toContinuousLinearMap

set_option maxHeartbeats 300000 in
lemma eta_mean : (∫ x : ℝ, x ∂eta) = 0 := by
  simpa only [pow_one,standardizedMoment] using eta_moment 1
set_option maxHeartbeats 300000 in
lemma eta_pair_mean : (∫ p : ℝ × ℝ, p ∂eta.prod eta) = 0 := by
  have hi : Integrable (fun p : ℝ × ℝ => p) (eta.prod eta) := MemLp.integrable (by norm_num) eta_pair_memLp
  apply Prod.ext
  · rw [fst_integral hi]
    change (∫ p : ℝ × ℝ, p.1 ∂eta.prod eta) = 0
    rw [integral_fun_fst (fun x : ℝ => x)]
    simp [eta_mean]
  · rw [snd_integral hi]
    change (∫ p : ℝ × ℝ, p.2 ∂eta.prod eta) = 0
    rw [integral_fun_snd (fun x : ℝ => x)]
    simp [eta_mean]
set_option maxHeartbeats 300000 in
lemma muTwo_mean : (∫ x : E2, x ∂muTwo) = 0 := by
  rw [muTwo,integral_map (by fun_prop) (by fun_prop)]
  have h := twoCLE.integral_comp_comm (μ := eta.prod eta) (fun p : ℝ × ℝ => p)
  change (∫ p : ℝ × ℝ, twoCLE p ∂eta.prod eta) = twoCLE (∫ p : ℝ × ℝ, p ∂eta.prod eta) at h
  rw [h,eta_pair_mean,map_zero]

set_option maxHeartbeats 300000 in
lemma muTwo_mixed_moment (a b : ℕ) :
    (∫ x : E2, (x.ofLp 0)^a*(x.ofLp 1)^b ∂muTwo) =
      standardizedMoment 1 a*standardizedMoment 1 b := by
  rw [muTwo,integral_map (by fun_prop) (by fun_prop)]
  change (∫ p : ℝ × ℝ, p.1^a*p.2^b ∂eta.prod eta) = _
  rw [integral_prod_mul (fun x : ℝ => x^a) (fun y : ℝ => y^b),eta_moment,eta_moment]

set_option maxHeartbeats 300000 in
lemma muTwo_covariance (i j : Fin 2) :
    (∫ x : E2, x.ofLp i*x.ofLp j ∂muTwo) = if i=j then 1 else 0 := by
  have h20 := muTwo_mixed_moment 2 0
  have h11 := muTwo_mixed_moment 1 1
  have h02 := muTwo_mixed_moment 0 2
  norm_num [standardizedMoment] at h20 h11 h02
  fin_cases i <;> fin_cases j
  · simpa [pow_two] using h20
  · simpa using h11
  · simpa [mul_comm] using h11
  · simpa [pow_two] using h02

set_option maxHeartbeats 300000 in
lemma muTwo_third (i j k : Fin 2) :
    (∫ x : E2, x.ofLp i*x.ofLp j*x.ofLp k ∂muTwo) =
      if i=j ∧ j=k then 2 else 0 := by
  have h30 := muTwo_mixed_moment 3 0
  have h21 := muTwo_mixed_moment 2 1
  have h12 := muTwo_mixed_moment 1 2
  have h03 := muTwo_mixed_moment 0 3
  norm_num [standardizedMoment] at h30 h21 h12 h03
  fin_cases i <;> fin_cases j <;> fin_cases k
  · simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using h30
  · simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using h21
  · simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using h21
  · simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using h12
  · simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using h21
  · simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using h12
  · simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using h12
  · simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using h03

set_option maxHeartbeats 300000 in
lemma normalized_eta (n : ℕ) : normalized eta (n+1) = rawLaw n := by
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin (n+1) => D6.WassersteinExponential.expOne)
    (f := fun _ => fun x : ℝ => x-1) (fun _ => by fun_prop)
  rw [normalized,eta,← hpi,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

set_option maxHeartbeats 300000 in
lemma normalized_eta_product (n : ℕ) : normalized (eta.prod eta) (n+1) =
    (normalized eta (n+1)).prod (normalized eta (n+1)) := by
  have h := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (n+1))
    (fun _ => eta) (fun _ => eta)).map_eq
  unfold normalized
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),← h,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  have hf : (∑ i : Fin (n+1), x i).1 = ∑ i, (x i).1 :=
    map_sum (ContinuousLinearMap.fst ℝ ℝ ℝ) x Finset.univ
  have hg : (∑ i : Fin (n+1), x i).2 = ∑ i, (x i).2 :=
    map_sum (ContinuousLinearMap.snd ℝ ℝ ℝ) x Finset.univ
  apply Prod.ext <;> simp [Function.comp_def,MeasurableEquiv.arrowProdEquivProdArrow,hf,hg]

set_option maxHeartbeats 300000 in
lemma normalized_muTwo (n : ℕ) : normalized muTwo (n+1) = ((rawLaw n).prod (rawLaw n)).map twoCLE := by
  have hmap : normalized muTwo (n+1) = (normalized (eta.prod eta) (n+1)).map twoCLE := by
    have hpi := Measure.pi_map_pi (μ := fun _ : Fin (n+1) => eta.prod eta)
      (f := fun _ => twoCLE) (fun _ => by fun_prop)
    rw [normalized,muTwo,← hpi,Measure.map_map (by fun_prop) (by fun_prop),normalized,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    change (eps n) • (∑ i : Fin (n+1), twoCLE (x i)) =
      twoCLE ((eps n) • (∑ i : Fin (n+1), x i))
    rw [map_smul,map_sum]
  rw [hmap,normalized_eta_product,normalized_eta]

end D6.WassersteinSource

namespace D6.WassersteinExtraction
open MeasureTheory ProbabilityTheory Filter
open D6.WassersteinSource
open D6.WassersteinCoupling (transport near_optimal_coupling fourth_moment_eq_cost_pow coupling_probability)
open scoped ENNReal Topology

set_option maxHeartbeats 300000 in
instance normalized_one_probability (n : ℕ) : IsProbabilityMeasure (normalized muOne (n+1)) := by
  rw [normalized_muOne]
  exact Measure.isProbabilityMeasure_map (by fun_prop)

set_option maxHeartbeats 300000 in
lemma norm_one (x : E1) : ‖x‖ = |x.ofLp 0| := by
  have he : oneIso.symm x = x.ofLp 0 := by
    have h := oneIso_apply (oneIso.symm x) 0
    simpa only [oneIso.apply_symm_apply] using h.symm
  simpa only [Real.norm_eq_abs,he] using (oneIso.symm.norm_map x).symm

set_option maxHeartbeats 300000 in
lemma norm_one_difference_fourth (z : E1 × E1) :
    ‖z.1-z.2‖^4 = (z.1.ofLp 0-z.2.ofLp 0)^4 := by
  rw [norm_one]
  simp only [WithLp.ofLp_sub,Pi.sub_apply,(show Even (4:ℕ) by decide).pow_abs]

set_option maxHeartbeats 300000 in
lemma fourth_shift_bound (w e : ℝ) (hw : 0 ≤ w ∧ w ≤ 2) (he : 0 ≤ e ∧ e ≤ 1) :
    (w+e)^4 ≤ w^4+65*e := by
  rcases hw with ⟨hw0,hw2⟩
  rcases he with ⟨he0,he1⟩
  have hb : 4*w^3+6*w^2*e+4*w*e^2+e^3 ≤ 65 := by
    calc
      _ ≤ 4*(2:ℝ)^3+6*2^2*1+4*2*1^2+1^3 := by gcongr
      _ = _ := by norm_num
  have h := mul_le_mul_of_nonneg_left hb he0
  nlinarith only [h]

set_option maxHeartbeats 300000 in
lemma coupled_scalar_laws (n : ℕ) (π : Measure (E1 × E1))
    (hf : π.map Prod.fst = normalized muOne (n+1))
    (hg : π.map Prod.snd = stdGaussian E1) :
    π.map (fun z => z.1.ofLp 0) = rawLaw n ∧
      π.map (fun z => z.2.ofLp 0) = gaussianReal 0 1 := by
  constructor
  · rw [show (fun z : E1 × E1 => z.1.ofLp 0) = (fun x : E1 => x.ofLp 0) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),hf,normalized_muOne,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have he : (fun x : E1 => x.ofLp 0) ∘ oneIso = id := by funext x; exact oneIso_apply x 0
    rw [he,Measure.map_id]
  · rw [show (fun z : E1 × E1 => z.2.ofLp 0) = (fun x : E1 => x.ofLp 0) ∘ Prod.snd from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),hg,gaussian_one_projection]

set_option maxHeartbeats 300000 in
theorem exists_scalar_family
    (hlim : Tendsto (fun n : ℕ =>
      (Real.sqrt ((n+1:ℕ):ℝ)*transport 4 (normalized muOne (n+1)) (stdGaussian E1))^4)
      atTop (𝓝 (20/27))) :
    ∃ A : D6.WassersteinScalar.Family (E1 × E1),
      (∀ n, A.eps n = eps n) ∧
      (∀ n, (A.measure n).map (A.S n) = rawLaw n) ∧
      (∀ n, (A.measure n).map (A.Z n) = gaussianReal 0 1) ∧
      (∀ n, Measurable (A.S n)) ∧ (∀ n, Measurable (A.Z n)) := by
  classical
  have hall (n : ℕ) := near_optimal_coupling 4 (normalized muOne (n+1)) (stdGaussian E1)
    (normalized_muOne_memLp n) (IsGaussian.memLp_id (stdGaussian E1) 4 (by norm_num))
    (eps n^2) (by have h := eps_pos n; positivity)
  choose π hfst hsnd hMem hLe hLt using hall
  let S : ℕ → E1 × E1 → ℝ := fun _ z => z.1.ofLp 0
  let Z : ℕ → E1 × E1 → ℝ := fun _ z => z.2.ofLp 0
  let D : ℕ → E1 × E1 → ℝ := fun n z => Real.sqrt ((n+1:ℕ):ℝ)*(S n z-Z n z)
  have hSlaw (n : ℕ) : (π n).map (S n) = rawLaw n := (coupled_scalar_laws n _ (hfst n) (hsnd n)).1
  have hZlaw (n : ℕ) : (π n).map (Z n) = gaussianReal 0 1 := (coupled_scalar_laws n _ (hfst n) (hsnd n)).2
  have hSint (n k : ℕ) : Integrable (fun z => S n z^k) (π n) := by
    have h : Integrable (fun x : ℝ => x^k) ((π n).map (S n)) := by rw [hSlaw]; exact integrable_rawLaw_pow n k
    exact h.comp_aemeasurable (by dsimp [S]; fun_prop)
  have hZint (n k : ℕ) : Integrable (fun z => Z n z^k) (π n) := by
    have h : Integrable (fun x : ℝ => x^k) ((π n).map (Z n)) := by
      rw [hZlaw]; exact D6.Wasserstein.integrable_gaussian_pow k
    exact h.comp_aemeasurable (by dsimp [Z]; fun_prop)
  have hSmom (n k : ℕ) : (∫ z, S n z^k ∂π n) = D6.WassersteinExpAlgebra.standardizedMoment (eps n) k := by
    have h := integral_map (μ := π n) (φ := S n) (f := fun x : ℝ => x^k)
      (by dsimp [S]; fun_prop) (by fun_prop)
    rw [hSlaw] at h
    exact h.symm.trans (rawLaw_moment n k)
  have hZmom (n k : ℕ) : (∫ z, Z n z^k ∂π n) = (D6.Wasserstein.normalMoment k : ℝ) := by
    have h := integral_map (μ := π n) (φ := Z n) (f := fun x : ℝ => x^k)
      (by dsimp [Z]; fun_prop) (by fun_prop)
    rw [hZlaw] at h
    exact h.symm.trans (D6.Wasserstein.gaussian_moment_int k)
  have hDfun (n : ℕ) (z : E1 × E1) : (D n z)^4 =
      (Real.sqrt ((n+1:ℕ):ℝ))^4*‖z.1-z.2‖^4 := by
    rw [norm_one_difference_fourth]
    dsimp [D,S,Z]
    ring
  have hDint (n : ℕ) : Integrable (fun z => (D n z)^4) (π n) := by
    simp_rw [hDfun]
    exact ((hMem n).integrable_norm_pow (p := 4) (by decide)).const_mul _
  have hDcost (n : ℕ) : (∫ z, (D n z)^4 ∂π n) =
      (Real.sqrt ((n+1:ℕ):ℝ)*(eLpNorm (fun z : E1 × E1 => z.1-z.2) 4 (π n)).toReal)^4 := by
    simp_rw [hDfun]
    rw [integral_const_mul,fourth_moment_eq_cost_pow (hMem n),mul_pow]
  let w : ℕ → ℝ := fun n => Real.sqrt ((n+1:ℕ):ℝ)*transport 4 (normalized muOne (n+1)) (stdGaussian E1)
  let c : ℕ → ℝ := fun n => Real.sqrt ((n+1:ℕ):ℝ)*(eLpNorm (fun z : E1 × E1 => z.1-z.2) 4 (π n)).toReal
  have hw0 (n : ℕ) : 0 ≤ w n := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hc0 (n : ℕ) : 0 ≤ c n := mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hwc (n : ℕ) : w n ≤ c n := mul_le_mul_of_nonneg_left (hLe n) (Real.sqrt_nonneg _)
  have hce (n : ℕ) : c n ≤ w n+eps n := by
    have h := mul_le_mul_of_nonneg_left (hLt n).le (Real.sqrt_nonneg (((n+1:ℕ):ℝ)))
    have hse : Real.sqrt ((n+1:ℕ):ℝ)*eps n^2 = eps n := by
      dsimp [eps]
      field_simp [(Real.sqrt_pos.mpr (show (0:ℝ) < ((n+1:ℕ):ℝ) by positivity)).ne']
    dsimp [w,c]
    rw [mul_add,hse] at h
    exact h
  have hw2 : ∀ᶠ n in atTop, w n ≤ 2 := by
    have hh : ∀ᶠ n in atTop, w n^4 < 16 := hlim.eventually (gt_mem_nhds (by norm_num : (20/27:ℝ) < 16))
    filter_upwards [hh] with n hn
    by_contra h
    have hp : (2:ℝ)^4 < w n^4 := pow_lt_pow_left₀ (lt_of_not_ge h) (by norm_num) (by decide)
    norm_num at hp
    linarith
  have hDforth : Tendsto (fun n => ∫ z, (D n z)^4 ∂π n) atTop (𝓝 (20/27)) := by
    have hu : Tendsto (fun n => w n^4+65*eps n) atTop (𝓝 (20/27)) := by
      simpa [w] using hlim.add (eps_tendsto.const_mul 65)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hu
    · exact Eventually.of_forall (fun n => by rw [hDcost]; exact pow_le_pow_left₀ (hw0 n) (hwc n) 4)
    · filter_upwards [hw2] with n hn
      rw [hDcost]
      exact (pow_le_pow_left₀ (hc0 n) (hce n) 4).trans
        (fourth_shift_bound (w n) (eps n) ⟨hw0 n,hn⟩ ⟨(eps_pos n).le,eps_le_one n⟩)
  refine ⟨{
    measure := π
    prob := fun n => coupling_probability _ _ (hfst n)
    eps := eps
    eps_pos := eps_pos
    eps_le_one := eps_le_one
    eps_tendsto := eps_tendsto
    D := D
    S := S
    Z := Z
    measurableD := fun n => by dsimp [D,S,Z]; exact (by fun_prop : Continuous _).aestronglyMeasurable
    measurableS := fun n => by dsimp [S]; fun_prop
    measurableZ := fun n => by dsimp [Z]; fun_prop
    relation := fun n z => by
      dsimp [D,eps]
      field_simp [(Real.sqrt_pos.mpr (show (0:ℝ) < ((n+1:ℕ):ℝ) by positivity)).ne']
    integrableD4 := hDint
    integrableS := hSint
    integrableZ := hZint
    source_moment := hSmom
    gaussian_moment := hZmom
    fourth_tendsto := hDforth },?_,hSlaw,hZlaw,?_,?_⟩
  · intro n
    rfl
  · intro n
    dsimp [S]
    fun_prop
  · intro n
    dsimp [Z]
    fun_prop

end D6.WassersteinExtraction

namespace D6.WassersteinVector
open MeasureTheory ProbabilityTheory Filter
open D6.WassersteinOrthogonal (E3 qIso)
open D6.WassersteinCoordinates
open D6.WassersteinGaussian3 (cost)
open scoped Topology

set_option maxHeartbeats 300000 in
lemma integrable_comp_MP {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} {f : Ω → Λ} (h : MeasurePreserving f μ ν)
    {g : Λ → ℝ} (hg : Integrable g ν) : Integrable (g ∘ f) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving h)
set_option maxHeartbeats 300000 in
lemma integral_comp_MP {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} {f : Ω → Λ} (h : MeasurePreserving f μ ν)
    {g : Λ → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have hi := integral_map (μ := μ) (φ := f) (f := g) h.measurable.aemeasurable
    (by rw [h.map_eq]; exact hg)
  rw [h.map_eq] at hi
  exact hi.symm

set_option maxHeartbeats 300000 in
lemma H_measurable : Measurable H := by
  have heq : H = fun x : E3 => WithLp.toLp 2
      ![(x.ofLp 0+2*x.ofLp 1+2*x.ofLp 2)^3*(2*x.ofLp 2-2*x.ofLp 1),
        (x.ofLp 0+2*x.ofLp 1+2*x.ofLp 2)^3*(2*x.ofLp 0-x.ofLp 2),
        (x.ofLp 0+2*x.ofLp 1+2*x.ofLp 2)^3*(x.ofLp 1-2*x.ofLp 0)] := by
    funext x
    apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    exact H_apply x
  rw [heq]
  fun_prop

set_option maxHeartbeats 300000 in
noncomputable def rotationError (s : ℝ) (x : E3) : E3 := s⁻¹ • (rearrange s x-x)-H x

set_option maxHeartbeats 300000 in
lemma rotationError_integrable (s : ℝ) :
    Integrable (fun x : E3 => ‖rotationError s x‖^4) (stdGaussian E3) := by
  have hp := coordinates_preserves.comp D6.WassersteinOrthogonal.qIso_preserves_gaussian
  have hi := integrable_comp_MP hp D6.WassersteinCubicRotation.integrable_fourth_tangentBound
  have hR := (rearrange_preserves s).measurable
  have hH := H_measurable
  apply hi.mono' (by unfold rotationError; fun_prop)
  exact ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    change ‖s⁻¹ • (rearrange s x-x)-H x‖^4 ≤ _
    rw [quotient_error_norm]
    exact D6.WassersteinCubicRotation.quotient_error_bound s (coordinates (qIso x)))

set_option maxHeartbeats 300000 in
lemma positive_strict_cost : ∃ t : ℝ, 0 < t ∧ 0 < cost t ∧ cost t < 128 := by
  let A := ∫ z, D6.WassersteinGaussian3.value (D6.WassersteinGaussian3.coefficients 2) z ∂D6.WassersteinGaussian3.gamma
  let B := ∫ z, D6.WassersteinGaussian3.value (D6.WassersteinGaussian3.coefficients 3) z ∂D6.WassersteinGaussian3.gamma
  let C := ∫ z, D6.WassersteinGaussian3.value (D6.WassersteinGaussian3.coefficients 4) z ∂D6.WassersteinGaussian3.gamma
  have hc : ContinuousAt (fun t : ℝ => -768+t*A+t^2*B+t^3*C) 0 := by fun_prop
  have hd : ContinuousAt cost 0 := by
    have heq : cost = fun t : ℝ => 128-768*t+t^2*A+t^3*B+t^4*C := by
      funext t
      exact D6.WassersteinGaussian3.cost_polynomial t
    rw [heq]
    fun_prop
  have hzero : cost 0 = 128 := by rw [D6.WassersteinGaussian3.cost_polynomial]; norm_num
  have he : ∀ᶠ t : ℝ in 𝓝 0, (-768+t*A+t^2*B+t^3*C < 0) ∧ 0 < cost t :=
    (hc.tendsto.eventually (gt_mem_nhds (by norm_num))).and
      (hd.tendsto.eventually (lt_mem_nhds (by rw [hzero]; norm_num)))
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp he
  have ht : 0 < δ/2 := by linarith
  have hh : (-768+(δ/2)*A+(δ/2)^2*B+(δ/2)^3*C < 0) ∧ 0 < cost (δ/2) :=
    hball (by simpa only [Real.dist_eq,sub_zero,abs_of_pos ht] using (show δ/2 < δ by linarith))
  refine ⟨δ/2,ht,hh.2,?_⟩
  have h := mul_neg_of_pos_of_neg ht hh.1
  rw [D6.WassersteinGaussian3.cost_polynomial]
  dsimp [A,B,C] at h
  nlinarith only [h]

set_option maxHeartbeats 300000 in
lemma field_memLp (t : ℝ) (ht : 0 < cost t) :
    MemLp (fun x : E3 => V x-t • H x) 4 (stdGaussian E3) := by
  have hR := H_measurable
  apply D6.WassersteinLp.memLp_of_norm_nat_pow 4 (by decide) (by unfold V; fun_prop)
  apply Integrable.of_integral_ne_zero
  rw [field_cost]
  exact ne_of_gt ht

end D6.WassersteinVector

namespace D6.WassersteinVector
open MeasureTheory ProbabilityTheory Filter
open D6.WassersteinOrthogonal (E3)
open D6.WassersteinCoordinates
open D6.WassersteinGaussian3 (cost)
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 300000 in
noncomputable def pm (A : D6.WassersteinScalar.Family Ω) (n : ℕ) : Measure ((Ω × Ω) × ℝ) :=
  ((A.measure n).prod (A.measure n)).prod (gaussianReal 0 1)
set_option maxHeartbeats 300000 in
instance pm_probability (A : D6.WassersteinScalar.Family Ω) (n : ℕ) : IsProbabilityMeasure (pm A n) := by
  unfold pm
  infer_instance
set_option maxHeartbeats 300000 in
noncomputable def S3 (A : D6.WassersteinScalar.Family Ω) (n : ℕ) (w : (Ω × Ω) × ℝ) : E3 :=
  tripleVector ((A.S n w.1.1,A.S n w.1.2),w.2)
set_option maxHeartbeats 300000 in
noncomputable def G3 (A : D6.WassersteinScalar.Family Ω) (n : ℕ) (w : (Ω × Ω) × ℝ) : E3 :=
  tripleVector ((A.Z n w.1.1,A.Z n w.1.2),w.2)
set_option maxHeartbeats 300000 in
noncomputable def dv (A : D6.WassersteinScalar.Family Ω) (n : ℕ) (w : (Ω × Ω) × ℝ) : E3 :=
  WithLp.toLp 2 ![A.D n w.1.1,A.D n w.1.2,0]
set_option maxHeartbeats 300000 in
noncomputable def delta (A : D6.WassersteinScalar.Family Ω) (n : ℕ) (w : (Ω × Ω) × ℝ) : E3 :=
  WithLp.toLp 2 ![A.D n w.1.1-A.g n w.1.1,A.D n w.1.2-A.g n w.1.2,0]
set_option maxHeartbeats 300000 in
noncomputable def time (A : D6.WassersteinScalar.Family Ω) (t : ℝ) (n : ℕ) : ℝ := A.eps n*t/3
set_option maxHeartbeats 300000 in
noncomputable def full (A : D6.WassersteinScalar.Family Ω) (t : ℝ) (n : ℕ) (w : (Ω × Ω) × ℝ) : E3 :=
  (A.eps n)⁻¹ • (S3 A n w-rearrange (time A t n) (G3 A n w))
set_option maxHeartbeats 300000 in
noncomputable def baseline (A : D6.WassersteinScalar.Family Ω) (t : ℝ) (n : ℕ) (w : (Ω × Ω) × ℝ) : E3 :=
  (1/3 : ℝ) • (V (G3 A n w)-t • H (G3 A n w))

set_option maxHeartbeats 300000 in
lemma G3_preserving (A : D6.WassersteinScalar.Family Ω)
    (hZ : ∀ n, Measurable (A.Z n)) (hZlaw : ∀ n, (A.measure n).map (A.Z n) = gaussianReal 0 1) (n : ℕ) :
    MeasurePreserving (G3 A n) (pm A n) (stdGaussian E3) := by
  have hz : MeasurePreserving (A.Z n) (A.measure n) (gaussianReal 0 1) := ⟨hZ n,hZlaw n⟩
  convert tripleVector_preserves.comp ((hz.prod hz).prod (MeasurePreserving.id (gaussianReal 0 1))) using 1 <;> rfl

set_option maxHeartbeats 300000 in
lemma first_preserving (A : D6.WassersteinScalar.Family Ω) (n : ℕ) :
    MeasurePreserving (fun w : (Ω × Ω) × ℝ => w.1.1) (pm A n) (A.measure n) :=
  (measurePreserving_fst : MeasurePreserving Prod.fst ((A.measure n).prod (A.measure n)) (A.measure n)).comp
    (measurePreserving_fst : MeasurePreserving Prod.fst (pm A n) ((A.measure n).prod (A.measure n)))
set_option maxHeartbeats 300000 in
lemma second_preserving (A : D6.WassersteinScalar.Family Ω) (n : ℕ) :
    MeasurePreserving (fun w : (Ω × Ω) × ℝ => w.1.2) (pm A n) (A.measure n) :=
  (measurePreserving_snd : MeasurePreserving Prod.snd ((A.measure n).prod (A.measure n)) (A.measure n)).comp
    (measurePreserving_fst : MeasurePreserving Prod.fst (pm A n) ((A.measure n).prod (A.measure n)))

set_option maxHeartbeats 300000 in
lemma source_difference (A : D6.WassersteinScalar.Family Ω) (n : ℕ) (w : (Ω × Ω) × ℝ) :
    S3 A n w-G3 A n w = A.eps n • dv A n w := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  funext i
  fin_cases i
  · change A.S n w.1.1-A.Z n w.1.1 = A.eps n*A.D n w.1.1
    exact A.relation n w.1.1
  · change A.S n w.1.2-A.Z n w.1.2 = A.eps n*A.D n w.1.2
    exact A.relation n w.1.2
  · change w.2-w.2 = A.eps n*0
    simp
set_option maxHeartbeats 300000 in
lemma delta_eq (A : D6.WassersteinScalar.Family Ω) (n : ℕ) (w : (Ω × Ω) × ℝ) :
    delta A n w = dv A n w-(1/3:ℝ) • V (G3 A n w) := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  funext i
  fin_cases i <;> simp [delta,dv,V,G3,tripleVector,D6.WassersteinScalar.Family.g] <;> ring

set_option maxHeartbeats 300000 in
lemma full_error_eq (A : D6.WassersteinScalar.Family Ω) (t : ℝ) (ht : 0 < t) (n : ℕ) (w : (Ω × Ω) × ℝ) :
    full A t n w-baseline A t n w = delta A n w-
      (t/3) • rotationError (time A t n) (G3 A n w) := by
  have hs : S3 A n w = A.eps n • dv A n w+G3 A n w :=
    sub_eq_iff_eq_add.mp (source_difference A n w)
  have heps := ne_of_gt (A.eps_pos n)
  have hc : (t/3)*(time A t n)⁻¹ = (A.eps n)⁻¹ := by
    unfold time
    field_simp [heps,ne_of_gt ht]
    <;> ring
  simp only [full,baseline,rotationError,delta_eq,hs,smul_sub,smul_add,smul_smul,
    inv_mul_cancel₀ heps,one_smul,hc]
  module

set_option maxHeartbeats 300000 in
lemma delta_fourth_bound (A : D6.WassersteinScalar.Family Ω) (n : ℕ) (w : (Ω × Ω) × ℝ) :
    ‖delta A n w‖^4 ≤ 2*((A.D n w.1.1-A.g n w.1.1)^4+(A.D n w.1.2-A.g n w.1.2)^4) := by
  rw [norm_fourth]
  let a := A.D n w.1.1-A.g n w.1.1
  let b := A.D n w.1.2-A.g n w.1.2
  change (a^2+b^2+0^2)^2 ≤ 2*(a^4+b^4)
  nlinarith only [sq_nonneg (a^2-b^2)]

set_option maxHeartbeats 300000 in
lemma norm_sub_fourth_bound {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a-b‖^4 ≤ 8*(‖a‖^4+‖b‖^4) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg (a-b)) (norm_sub_le a b) 4
  have h2 := add_pow_le (norm_nonneg a) (norm_nonneg b) 4
  norm_num at h2
  exact h1.trans h2

set_option maxHeartbeats 300000 in
lemma pointwise_error_bound (A : D6.WassersteinScalar.Family Ω) (t : ℝ) (ht : 0 < t) (n : ℕ) (w : (Ω × Ω) × ℝ) :
    ‖full A t n w-baseline A t n w‖^4 ≤
      16*(A.D n w.1.1-A.g n w.1.1)^4+16*(A.D n w.1.2-A.g n w.1.2)^4+
        (8*(t/3)^4)*‖rotationError (time A t n) (G3 A n w)‖^4 := by
  rw [full_error_eq A t ht]
  have h := norm_sub_fourth_bound (delta A n w) ((t/3) • rotationError (time A t n) (G3 A n w))
  rw [norm_smul,mul_pow,Real.norm_eq_abs,(show Even (4:ℕ) by decide).pow_abs] at h
  linarith [delta_fourth_bound A n w]

set_option maxHeartbeats 300000 in
lemma full_measurable (A : D6.WassersteinScalar.Family Ω)
    (hS : ∀ n, Measurable (A.S n)) (hZ : ∀ n, Measurable (A.Z n))
    (hZlaw : ∀ n, (A.measure n).map (A.Z n) = gaussianReal 0 1) (t : ℝ) (n : ℕ) :
    Measurable (full A t n) ∧ Measurable (baseline A t n) := by
  have hSn := hS n
  have hGn := (G3_preserving A hZ hZlaw n).measurable
  have hRn := (rearrange_preserves (time A t n)).measurable
  have hH := H_measurable
  constructor
  · unfold full S3
    fun_prop
  · unfold baseline V
    fun_prop

set_option maxHeartbeats 300000 in
lemma full_error_integrable (A : D6.WassersteinScalar.Family Ω)
    (hS : ∀ n, Measurable (A.S n)) (hZ : ∀ n, Measurable (A.Z n))
    (hZlaw : ∀ n, (A.measure n).map (A.Z n) = gaussianReal 0 1) (t : ℝ) (ht : 0 < t) (n : ℕ) :
    Integrable (fun w => ‖full A t n w-baseline A t n w‖^4) (pm A n) := by
  have h1 := integrable_comp_MP (first_preserving A n) (A.integrable_difference_fourth n)
  have h2 := integrable_comp_MP (second_preserving A n) (A.integrable_difference_fourth n)
  have h3 := integrable_comp_MP (G3_preserving A hZ hZlaw n) (rotationError_integrable (time A t n))
  have hd := ((h1.const_mul 16).add (h2.const_mul 16)).add (h3.const_mul (8*(t/3)^4))
  have hm := full_measurable A hS hZ hZlaw t n
  have hm1 := hm.1
  have hm2 := hm.2
  apply hd.mono' (by exact (by fun_prop : Measurable (fun w => ‖full A t n w-baseline A t n w‖^4)).aestronglyMeasurable)
  exact ae_of_all _ (fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pointwise_error_bound A t ht n w)

set_option maxHeartbeats 300000 in
lemma integral_error_bound (A : D6.WassersteinScalar.Family Ω)
    (hS : ∀ n, Measurable (A.S n)) (hZ : ∀ n, Measurable (A.Z n))
    (hZlaw : ∀ n, (A.measure n).map (A.Z n) = gaussianReal 0 1) (t : ℝ) (ht : 0 < t) (n : ℕ) :
    (∫ w, ‖full A t n w-baseline A t n w‖^4 ∂pm A n) ≤
      32*(∫ x, (A.D n x-A.g n x)^4 ∂A.measure n)+
        (8*(t/3)^4)*(∫ x : E3, ‖rotationError (time A t n) x‖^4 ∂stdGaussian E3) := by
  let f1 := fun w : (Ω × Ω) × ℝ => (A.D n w.1.1-A.g n w.1.1)^4
  let f2 := fun w : (Ω × Ω) × ℝ => (A.D n w.1.2-A.g n w.1.2)^4
  let f3 := fun w : (Ω × Ω) × ℝ => ‖rotationError (time A t n) (G3 A n w)‖^4
  have h1 : Integrable f1 (pm A n) := integrable_comp_MP (first_preserving A n) (A.integrable_difference_fourth n)
  have h2 : Integrable f2 (pm A n) := integrable_comp_MP (second_preserving A n) (A.integrable_difference_fourth n)
  have h3 : Integrable f3 (pm A n) := integrable_comp_MP (G3_preserving A hZ hZlaw n) (rotationError_integrable (time A t n))
  calc
    _ ≤ ∫ w, 16*f1 w+16*f2 w+(8*(t/3)^4)*f3 w ∂pm A n :=
      integral_mono (full_error_integrable A hS hZ hZlaw t ht n)
        (((h1.const_mul 16).add (h2.const_mul 16)).add (h3.const_mul (8*(t/3)^4)))
        (fun w => pointwise_error_bound A t ht n w)
    _ = 16*(∫ w, f1 w ∂pm A n)+16*(∫ w, f2 w ∂pm A n)+
        (8*(t/3)^4)*(∫ w, f3 w ∂pm A n) := by
      rw [integral_add (f := fun w => 16*f1 w+16*f2 w) (g := fun w => (8*(t/3)^4)*f3 w)
        ((h1.const_mul 16).add (h2.const_mul 16)) (h3.const_mul (8*(t/3)^4)),
        integral_add (f := fun w => 16*f1 w) (g := fun w => 16*f2 w) (h1.const_mul 16) (h2.const_mul 16)]
      simp only [integral_const_mul]
    _ = _ := by
      rw [integral_comp_MP (first_preserving A n) (A.integrable_difference_fourth n).1,
        integral_comp_MP (second_preserving A n) (A.integrable_difference_fourth n).1,
        integral_comp_MP (G3_preserving A hZ hZlaw n) (rotationError_integrable (time A t n)).1]
      ring

set_option maxHeartbeats 300000 in
lemma full_error_tendsto (A : D6.WassersteinScalar.Family Ω)
    (hS : ∀ n, Measurable (A.S n)) (hZ : ∀ n, Measurable (A.Z n))
    (hZlaw : ∀ n, (A.measure n).map (A.Z n) = gaussianReal 0 1) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => ∫ w, ‖full A t n w-baseline A t n w‖^4 ∂pm A n) atTop (𝓝 0) := by
  have hT0 : Tendsto (time A t) atTop (𝓝 0) := by
    change Tendsto (fun n => A.eps n*t/3) atTop (𝓝 0)
    simpa using (A.eps_tendsto.mul_const t).div_const 3
  have hT : Tendsto (time A t) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hT0,Eventually.of_forall (fun n => ?_)⟩
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    have h := A.eps_pos n
    unfold time
    positivity
  have hR := rearrange_L4_derivative.comp hT
  have hu := (A.strong_quartic.const_mul 32).add (hR.const_mul (8*(t/3)^4))
  have hu0 : Tendsto
      (fun n => 32*(∫ x, (A.D n x-A.g n x)^4 ∂A.measure n)+
        (8*(t/3)^4)*(∫ x : E3, ‖rotationError (time A t n) x‖^4 ∂stdGaussian E3)) atTop (𝓝 0) := by
    simpa only [rotationError,Function.comp_def,mul_zero,zero_add] using hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu0
    (fun n => integral_nonneg (fun w => by positivity))
    (fun n => integral_error_bound A hS hZ hZlaw t ht n)

set_option maxHeartbeats 300000 in
lemma full_cost_tendsto (A : D6.WassersteinScalar.Family Ω)
    (hS : ∀ n, Measurable (A.S n)) (hZ : ∀ n, Measurable (A.Z n))
    (hZlaw : ∀ n, (A.measure n).map (A.Z n) = gaussianReal 0 1)
    (t : ℝ) (ht : 0 < t) (hCt : 0 < cost t) :
    Tendsto (fun n => ∫ w, ‖full A t n w‖^4 ∂pm A n) atTop (𝓝 (cost t/81)) := by
  have hb (n : ℕ) : MemLp (baseline A t n) 4 (pm A n) :=
    ((field_memLp t hCt).comp_measurePreserving (G3_preserving A hZ hZlaw n)).const_smul (1/3:ℝ)
  have he (n : ℕ) : MemLp (fun w => full A t n w-baseline A t n w) 4 (pm A n) :=
    D6.WassersteinLp.memLp_of_norm_nat_pow 4 (by decide)
      (by
        have h := full_measurable A hS hZ hZlaw t n
        exact (h.1.sub h.2).aestronglyMeasurable)
      (full_error_integrable A hS hZ hZlaw t ht n)
  have hf (n : ℕ) : MemLp (full A t n) 4 (pm A n) := by
    convert (he n).add (hb n) using 1
    funext w
    exact (sub_add_cancel _ _).symm
  apply D6.WassersteinLp.fourth_power_stability (pm A) (full A t) (baseline A t) (cost t/81) hf hb
  · intro n
    have hfi := (field_memLp t hCt).integrable_norm_pow (p := 4) (by decide)
    have hc := integral_comp_MP (G3_preserving A hZ hZlaw n) hfi.1
    rw [field_cost] at hc
    simp only [baseline,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/3)]
    rw [integral_const_mul,hc]
    norm_num
    <;> ring
  · exact full_error_tendsto A hS hZ hZlaw t ht

end D6.WassersteinVector

namespace D6.WassersteinVector
open MeasureTheory ProbabilityTheory Filter
open D6.WassersteinOrthogonal (E3)
open D6.WassersteinCoordinates
open D6.WassersteinSource (E2 muTwo twoCLE rawLaw normalized normalized_muTwo)
open D6.WassersteinCoupling (transport transport_le fourth_moment_eq_cost_pow)
open D6.WassersteinGaussian3 (cost)
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 300000 in
noncomputable def project : E3 →L[ℝ] E2 where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 ![x.ofLp 0,x.ofLp 1]
      map_add' := by
        intro x y
        apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
        funext i
        fin_cases i <;> rfl
      map_smul' := by
        intro r x
        apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
        funext i
        fin_cases i <;> rfl }
  cont := by
    change Continuous (fun x : E3 => WithLp.toLp 2 ![x.ofLp 0,x.ofLp 1])
    fun_prop
set_option maxHeartbeats 300000 in
lemma project_apply (x : E3) : (project x).ofLp = ![x.ofLp 0,x.ofLp 1] := rfl
set_option maxHeartbeats 300000 in
lemma project_norm_le (x : E3) : ‖project x‖ ≤ ‖x‖ := by
  have h1 : ‖project x‖^2 = x.ofLp 0^2+x.ofLp 1^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [project_apply,Fin.sum_univ_succ]
  have h2 : ‖x‖^2 = x.ofLp 0^2+x.ofLp 1^2+x.ofLp 2^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ]
    ring
  nlinarith [h1,h2,sq_nonneg (x.ofLp 2),norm_nonneg (project x),norm_nonneg x]

local instance : IsProbabilityMeasure D6.Wasserstein.gammaTwo := by unfold D6.Wasserstein.gammaTwo; infer_instance
set_option maxHeartbeats 300000 in
lemma two_gaussian : MeasurePreserving twoCLE D6.Wasserstein.gammaTwo (stdGaussian E2) := by
  have hv : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → E2)
      (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)) (stdGaussian E2) := ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  convert hv.comp (measurePreserving_finTwoArrow (gaussianReal 0 1)).symm using 1 <;> rfl
set_option maxHeartbeats 300000 in
lemma project_gaussian : MeasurePreserving project (stdGaussian E3) (stdGaussian E2) := by
  have hf := two_gaussian.comp
    (measurePreserving_fst : MeasurePreserving Prod.fst D6.WassersteinGaussian3.gamma D6.Wasserstein.gammaTwo)
  convert hf.comp tripleVector_preserves.symm using 1
  funext x
  rfl

set_option maxHeartbeats 300000 in
lemma full_memLp (A : D6.WassersteinScalar.Family Ω)
    (hS : ∀ n, Measurable (A.S n)) (hZ : ∀ n, Measurable (A.Z n))
    (hZlaw : ∀ n, (A.measure n).map (A.Z n) = gaussianReal 0 1)
    (t : ℝ) (ht : 0 < t) (hCt : 0 < cost t) (n : ℕ) : MemLp (full A t n) 4 (pm A n) := by
  have hb : MemLp (baseline A t n) 4 (pm A n) :=
    ((field_memLp t hCt).comp_measurePreserving (G3_preserving A hZ hZlaw n)).const_smul (1/3:ℝ)
  have he : MemLp (fun w => full A t n w-baseline A t n w) 4 (pm A n) :=
    D6.WassersteinLp.memLp_of_norm_nat_pow 4 (by decide)
      (by
        have h := full_measurable A hS hZ hZlaw t n
        exact (h.1.sub h.2).aestronglyMeasurable)
      (full_error_integrable A hS hZ hZlaw t ht n)
  convert he.add hb using 1
  funext w
  exact (sub_add_cancel _ _).symm

set_option maxHeartbeats 300000 in
lemma transport_comparison (A : D6.WassersteinScalar.Family Ω)
    (hS : ∀ n, Measurable (A.S n)) (hZ : ∀ n, Measurable (A.Z n))
    (hSlaw : ∀ n, (A.measure n).map (A.S n) = rawLaw n)
    (hZlaw : ∀ n, (A.measure n).map (A.Z n) = gaussianReal 0 1)
    (t : ℝ) (ht : 0 < t) (hCt : 0 < cost t) (n : ℕ) :
    ((A.eps n)⁻¹*transport 4 (normalized muTwo (n+1)) (stdGaussian E2))^4 ≤
      ∫ w, ‖full A t n w‖^4 ∂pm A n := by
  have hs : MeasurePreserving (A.S n) (A.measure n) (rawLaw n) := ⟨hS n,hSlaw n⟩
  have hpair := (hs.prod hs).comp
    (measurePreserving_fst : MeasurePreserving Prod.fst (pm A n) ((A.measure n).prod (A.measure n)))
  have henc : MeasurePreserving twoCLE ((rawLaw n).prod (rawLaw n)) (normalized muTwo (n+1)) :=
    ⟨by fun_prop,(normalized_muTwo n).symm⟩
  have hsource : MeasurePreserving (fun w => project (S3 A n w)) (pm A n) (normalized muTwo (n+1)) := by
    convert henc.comp hpair using 1 <;> rfl
  have htarget : MeasurePreserving (fun w => project (rearrange (time A t n) (G3 A n w)))
      (pm A n) (stdGaussian E2) :=
    project_gaussian.comp ((rearrange_preserves (time A t n)).comp (G3_preserving A hZ hZlaw n))
  let joint := fun w : (Ω × Ω) × ℝ =>
    (project (S3 A n w),project (rearrange (time A t n) (G3 A n w)))
  have hj : Measurable joint := hsource.measurable.prodMk htarget.measurable
  let π := (pm A n).map joint
  have hfst : π.map Prod.fst = normalized muTwo (n+1) := by
    rw [show π = (pm A n).map joint from rfl,Measure.map_map measurable_fst hj]
    exact hsource.map_eq
  have hsnd : π.map Prod.snd = stdGaussian E2 := by
    rw [show π = (pm A n).map joint from rfl,Measure.map_map measurable_snd hj]
    exact htarget.map_eq
  have hf := full_memLp A hS hZ hZlaw t ht hCt n
  have hp := hf.continuousLinearMap_comp project
  have heps := ne_of_gt (A.eps_pos n)
  have hscaled (w : (Ω × Ω) × ℝ) : project (full A t n w) =
      (A.eps n)⁻¹ • ((joint w).1-(joint w).2) := by
    rw [full,map_smul,map_sub]
  have hd : MemLp (fun w => (joint w).1-(joint w).2) 4 (pm A n) := by
    have h : MemLp (fun w => A.eps n • project (full A t n w)) 4 (pm A n) :=
      hp.const_smul (A.eps n)
    refine MemLp.ae_eq (hf_Lp := h) (ae_of_all _ (fun w => ?_))
    change A.eps n • project (full A t n w) = (joint w).1-(joint w).2
    rw [hscaled,smul_smul,mul_inv_cancel₀ heps,one_smul]
  have hc : MemLp (fun z : E2 × E2 => z.1-z.2) 4 π :=
    (memLp_map_measure_iff (by fun_prop) hj.aemeasurable).mpr hd
  have hw := transport_le 4 (normalized muTwo (n+1)) (stdGaussian E2) π hfst hsnd hc.2.ne
  have h0 : 0 ≤ transport 4 (normalized muTwo (n+1)) (stdGaussian E2) := ENNReal.toReal_nonneg
  have hpow := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (A.eps_pos n).le) h0)
    (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (A.eps_pos n).le)) 4
  calc
    _ ≤ ((A.eps n)⁻¹*(eLpNorm (fun z : E2 × E2 => z.1-z.2) 4 π).toReal)^4 := hpow
    _ = (A.eps n)⁻¹^4*(∫ z : E2 × E2, ‖z.1-z.2‖^4 ∂π) := by
      rw [mul_pow,fourth_moment_eq_cost_pow hc]
    _ = (A.eps n)⁻¹^4*(∫ w, ‖(joint w).1-(joint w).2‖^4 ∂pm A n) := by
      rw [show π = (pm A n).map joint from rfl,integral_map hj.aemeasurable (by fun_prop)]
    _ = ∫ w, ‖project (full A t n w)‖^4 ∂pm A n := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun w => by
        change (A.eps n)⁻¹^4*‖(joint w).1-(joint w).2‖^4 = ‖project (full A t n w)‖^4
        rw [hscaled,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (A.eps_pos n).le)])
    _ ≤ _ := integral_mono (hp.integrable_norm_pow (p := 4) (by decide))
      (hf.integrable_norm_pow (p := 4) (by decide))
      (fun w => pow_le_pow_left₀ (norm_nonneg _) (project_norm_le _) 4)

set_option maxHeartbeats 300000 in
theorem incompatible_limits
    (h1 : Tendsto (fun n : ℕ => (Real.sqrt ((n+1:ℕ):ℝ)*transport 4
      (normalized D6.WassersteinSource.muOne (n+1)) (stdGaussian D6.WassersteinSource.E1))^4) atTop (𝓝 (20/27)))
    (h2 : Tendsto (fun n : ℕ => (Real.sqrt ((n+1:ℕ):ℝ)*transport 4
      (normalized muTwo (n+1)) (stdGaussian E2))^4) atTop (𝓝 (128/81))) : False := by
  obtain ⟨A,hε,hSlaw,hZlaw,hS,hZ⟩ := D6.WassersteinExtraction.exists_scalar_family h1
  obtain ⟨t,ht,hCt,hCLt⟩ := positive_strict_cost
  have hC := full_cost_tendsto A hS hZ hZlaw t ht hCt
  have hle : (128/81:ℝ) ≤ cost t/81 :=
    le_of_tendsto_of_tendsto h2 hC (Eventually.of_forall (fun n => by
      simpa only [hε,D6.WassersteinSource.eps,inv_inv] using transport_comparison A hS hZ hSlaw hZlaw t ht hCt n))
  linarith

end D6.WassersteinVector

namespace D6.WassersteinFormal
open MeasureTheory ProbabilityTheory Filter
open D6.WassersteinSource
open D6.WassersteinCoupling (transport fourth_moment_eq_cost_pow)
open D6.WassersteinVector (integral_comp_MP)
open scoped ENNReal Topology BigOperators
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 300000 in
noncomputable def thirdMoment {d : ℕ} (μ : Measure (Vec d)) (i j k : Fin d) : ℝ :=
  ∫ x, x.ofLp i*x.ofLp j*x.ofLp k ∂μ
set_option maxHeartbeats 300000 in
noncomputable def correction {d : ℕ} (μ : Measure (Vec d)) (z : Vec d) : Vec d :=
  WithLp.toLp 2 fun i => ∑ j : Fin d, ∑ k : Fin d,
    thirdMoment μ i j k*(z.ofLp j*z.ofLp k-if j=k then 1 else 0)

set_option maxHeartbeats 300000 in
def Target : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < d → 2 ≤ p → ∀ (μ : Measure (Vec d)) [IsProbabilityMeasure μ],
    MemLp (fun x : Vec d => x) (ENNReal.ofReal (p+2)) μ →
    (∫ x, x ∂μ) = 0 →
    (∀ i j : Fin d, (∫ x, x.ofLp i*x.ofLp j ∂μ) = if i=j then 1 else 0) →
    (∃ ν : Measure (Vec d), ν ≠ 0 ∧ ν ≪ volume ∧ ν ≤ μ) →
    (∃ i j k : Fin d, thirdMoment μ i j k ≠ 0) →
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*transport (ENNReal.ofReal p) (normalized μ n) (stdGaussian (Vec d)))
      atTop (𝓝 ((eLpNorm (correction μ) (ENNReal.ofReal p) (stdGaussian (Vec d))).toReal/6))

set_option maxHeartbeats 300000 in
lemma correction_one (z : E1) : correction muOne z = oneIso (2*(z.ofLp 0^2-1)) := by
  apply (WithLp.equiv 2 (Fin 1 → ℝ)).injective
  funext i
  fin_cases i
  simp [correction,thirdMoment,Fin.sum_univ_succ,oneIso_apply,muOne_third]
  <;> ring
set_option maxHeartbeats 300000 in
lemma correction_two (z : E2) : correction muTwo z = twoCLE (2*(z.ofLp 0^2-1),2*(z.ofLp 1^2-1)) := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  fin_cases i <;> simp [correction,thirdMoment,muTwo_third,Fin.sum_univ_succ,twoCLE_apply] <;> ring
set_option maxHeartbeats 300000 in
lemma correction_continuous {d : ℕ} (μ : Measure (Vec d)) : Continuous (correction μ) := by
  unfold correction
  fun_prop

set_option maxHeartbeats 300000 in
lemma gaussian_hermite_fourth : (∫ x : ℝ, (x^2-1)^4 ∂gaussianReal 0 1) = 60 := by
  let l : List (ℝ × (ℝ → ℝ)) :=
    [(1,fun x => x^8),(-4,fun x => x^6),(6,fun x => x^4),(-4,fun x => x^2),(1,fun x => x^0)]
  have hi : ∀ t ∈ l, Integrable t.2 (gaussianReal 0 1) := by
    intro t ht
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact D6.Wasserstein.integrable_gaussian_pow 8
    · exact D6.Wasserstein.integrable_gaussian_pow 6
    · exact D6.Wasserstein.integrable_gaussian_pow 4
    · exact D6.Wasserstein.integrable_gaussian_pow 2
    · exact D6.Wasserstein.integrable_gaussian_pow 0
  have h := D6.WassersteinScalar.Family.integral_linValue (gaussianReal 0 1) l hi
  simp only [l,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Prod.fst,Prod.snd] at h
  simp_rw [D6.Wasserstein.gaussian_moment_int] at h
  norm_num [D6.Wasserstein.normalMoment] at h
  have heq : (fun x : ℝ => D6.WassersteinScalar.Family.linValue l x) = fun x => (x^2-1)^4 := by
    funext x
    simp only [l,D6.WassersteinScalar.Family.linValue]
    ring
  change (∫ x : ℝ, D6.WassersteinScalar.Family.linValue l x ∂gaussianReal 0 1) = 60 at h
  rw [heq] at h
  exact h

set_option maxHeartbeats 300000 in
lemma correction_one_fourth : (∫ z : E1, ‖correction muOne z‖^4 ∂stdGaussian E1) = 960 := by
  have h := integral_map (μ := stdGaussian E1) (φ := fun z : E1 => z.ofLp 0)
    (f := fun x : ℝ => (x^2-1)^4) (by fun_prop) (by fun_prop)
  rw [gaussian_one_projection,gaussian_hermite_fourth] at h
  simp_rw [correction_one,oneIso.norm_map,Real.norm_eq_abs,(show Even (4:ℕ) by decide).pow_abs,mul_pow]
  rw [integral_const_mul,← h]
  norm_num

local instance : IsProbabilityMeasure D6.Wasserstein.gammaTwo := by
  unfold D6.Wasserstein.gammaTwo
  infer_instance
set_option maxHeartbeats 300000 in
lemma twoCLE_gaussian : MeasurePreserving twoCLE D6.Wasserstein.gammaTwo (stdGaussian E2) := by
  have hv : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → E2)
      (Measure.pi (fun _ : Fin 2 => gaussianReal 0 1)) (stdGaussian E2) := ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  convert hv.comp (measurePreserving_finTwoArrow (gaussianReal 0 1)).symm using 1 <;> rfl

set_option maxHeartbeats 300000 in
lemma norm_fourth_two (x : E2) : ‖x‖^4 = (x.ofLp 0^2+x.ofLp 1^2)^2 := by
  calc
    _ = (‖x‖^2)^2 := by ring
    _ = _ := by rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_succ]

set_option maxHeartbeats 300000 in
lemma correction_two_fourth : (∫ z : E2, ‖correction muTwo z‖^4 ∂stdGaussian E2) = 2048 := by
  let f : E2 → ℝ := fun z => ((z.ofLp 0^2-1)^2+(z.ofLp 1^2-1)^2)^2
  have hraw := D6.WassersteinGaussian3.raw_first_variation.1
  simp_rw [D6.WassersteinGaussian3.value_v0,D6.WassersteinGaussian3.value_v1] at hraw
  change (∫ p : (ℝ × ℝ) × ℝ, ((p.1.1^2-1)^2+(p.1.2^2-1)^2)^2
    ∂D6.Wasserstein.gammaTwo.prod (gaussianReal 0 1)) = 128 at hraw
  rw [integral_fun_fst (fun p : ℝ × ℝ => ((p.1^2-1)^2+(p.2^2-1)^2)^2)] at hraw
  simp at hraw
  have hmap := integral_comp_MP twoCLE_gaussian (g := f) (by dsimp [f]; fun_prop)
  have hf : (∫ z : E2, f z ∂stdGaussian E2) = 128 := hmap.symm.trans hraw
  have heq (z : E2) : ‖correction muTwo z‖^4 = 16*f z := by
    rw [correction_two,norm_fourth_two]
    simp [twoCLE_apply,f]
    <;> ring
  simp_rw [heq]
  rw [integral_const_mul,hf]
  norm_num

set_option maxHeartbeats 300000 in
noncomputable def κ1 : ℝ := (eLpNorm (correction muOne) 4 (stdGaussian E1)).toReal/6
set_option maxHeartbeats 300000 in
noncomputable def κ2 : ℝ := (eLpNorm (correction muTwo) 4 (stdGaussian E2)).toReal/6
set_option maxHeartbeats 300000 in
lemma kappa_one_fourth : κ1^4 = 20/27 := by
  have hi : Integrable (fun z : E1 => ‖correction muOne z‖^4) (stdGaussian E1) :=
    Integrable.of_integral_ne_zero (by rw [correction_one_fourth]; norm_num)
  have hm := D6.WassersteinLp.memLp_of_norm_nat_pow 4 (by decide)
    (correction_continuous muOne).aestronglyMeasurable hi
  have hp := fourth_moment_eq_cost_pow hm
  rw [correction_one_fourth] at hp
  unfold κ1
  rw [div_pow,← hp]
  norm_num
set_option maxHeartbeats 300000 in
lemma kappa_two_fourth : κ2^4 = 128/81 := by
  have hi : Integrable (fun z : E2 => ‖correction muTwo z‖^4) (stdGaussian E2) :=
    Integrable.of_integral_ne_zero (by rw [correction_two_fourth]; norm_num)
  have hm := D6.WassersteinLp.memLp_of_norm_nat_pow 4 (by decide)
    (correction_continuous muTwo).aestronglyMeasurable hi
  have hp := fourth_moment_eq_cost_pow hm
  rw [correction_two_fourth] at hp
  unfold κ2
  rw [div_pow,← hp]
  norm_num

set_option maxHeartbeats 300000 in
lemma probability_ne_zero {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] : μ ≠ 0 := by
  intro h
  have hm := measure_univ (μ := μ)
  rw [h] at hm
  simpa using hm

set_option maxHeartbeats 300000 in
theorem root_forces_limits (hall : Target) :
    Tendsto (fun n : ℕ => (Real.sqrt ((n+1:ℕ):ℝ)*transport 4 (normalized muOne (n+1)) (stdGaussian E1))^4)
      atTop (𝓝 (20/27)) ∧
    Tendsto (fun n : ℕ => (Real.sqrt ((n+1:ℕ):ℝ)*transport 4 (normalized muTwo (n+1)) (stdGaussian E2))^4)
      atTop (𝓝 (128/81)) := by
  have h1 := hall 1 4 (by decide) (by norm_num) muOne
    (by norm_num; exact muOne_memLp_six) muOne_mean muOne_covariance
    ⟨muOne,probability_ne_zero muOne,muOne_ac,le_rfl⟩
    ⟨0,0,0,by change (∫ x : E1, x.ofLp 0*x.ofLp 0*x.ofLp 0 ∂muOne) ≠ 0; rw [muOne_third]; norm_num⟩
  have h2 := hall 2 4 (by decide) (by norm_num) muTwo
    (by norm_num; exact muTwo_memLp_six) muTwo_mean muTwo_covariance
    ⟨muTwo,probability_ne_zero muTwo,muTwo_ac,le_rfl⟩
    ⟨0,0,0,by change (∫ x : E2, x.ofLp 0*x.ofLp 0*x.ofLp 0 ∂muTwo) ≠ 0; rw [muTwo_third]; norm_num⟩
  have hp : ENNReal.ofReal (4:ℝ) = 4 := by norm_num
  simp only [hp] at h1 h2
  change Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*transport 4 (normalized muOne n) (stdGaussian E1)) atTop (𝓝 κ1) at h1
  change Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*transport 4 (normalized muTwo n) (stdGaussian E2)) atTop (𝓝 κ2) at h2
  have h1p := h1.pow 4
  have h2p := h2.pow 4
  rw [kappa_one_fourth] at h1p
  rw [kappa_two_fourth] at h2p
  exact ⟨h1p.comp (tendsto_add_atTop_nat 1),h2p.comp (tendsto_add_atTop_nat 1)⟩

end D6.WassersteinFormal

namespace D6.WassersteinFormal
set_option maxHeartbeats 300000 in
theorem target_false : ¬ Target := by
  intro h
  obtain ⟨h1,h2⟩ := root_forces_limits h
  exact D6.WassersteinVector.incompatible_limits h1 h2
end D6.WassersteinFormal

set_option maxHeartbeats 300000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2305_14248.main) := by
  change ¬ D6.WassersteinFormal.Target
  exact D6.WassersteinFormal.target_false
