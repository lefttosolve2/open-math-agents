import OMAStatements.S_mo_440419
import Mathlib
namespace OMA.X_mo_440419
open MeasureTheory Filter Topology OMA.S_mo_440419

noncomputable def φ (d : ℕ) (t s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-t * ‖ξ‖ ^ (2 * s))

noncomputable def g (d : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (2 * t) * (d + 1).factorial / t ^ (d + 1) * (1 + ‖ξ‖) ^ (-(((d + 1 : ℕ)) : ℝ))

theorem g_int (d : ℕ) (t : ℝ) : Integrable (g d t) := by
  have h := integrable_one_add_norm (E := EuclideanSpace ℝ (Fin d))
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (r := ((d + 1 : ℕ) : ℝ))
    (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  exact h.const_mul _

theorem bound (t : ℝ) (ht : 0 < t) (N : ℕ) (s : ℝ) (hs : 1 / 2 ≤ s) (r : ℝ) (hr : 0 ≤ r) :
    Real.exp (-t * r ^ (2 * s)) ≤
      Real.exp (2 * t) * N.factorial / t ^ N * (1 + r) ^ (-(N : ℝ)) := by
  have h1 : r - 1 ≤ r ^ (2 * s) := by
    rcases le_or_gt 1 r with h | h
    · have : r ^ (1 : ℝ) ≤ r ^ (2 * s) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
      rw [Real.rpow_one] at this; linarith
    · have := Real.rpow_nonneg hr (2 * s); linarith
  have h2 : Real.exp (-t * r ^ (2 * s)) ≤ Real.exp (2 * t) * Real.exp (-(t * (1 + r))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hu : 0 < t * (1 + r) := by positivity
  have h3 : Real.exp (-(t * (1 + r))) ≤ N.factorial / (t * (1 + r)) ^ N := by
    rw [Real.exp_neg]
    have hle := Real.pow_div_factorial_le_exp _ hu.le N
    have hpos : 0 < (t * (1 + r)) ^ N / N.factorial := by positivity
    calc (Real.exp (t * (1 + r)))⁻¹ ≤ ((t * (1 + r)) ^ N / N.factorial)⁻¹ :=
          inv_anti₀ hpos hle
      _ = N.factorial / (t * (1 + r)) ^ N := by rw [inv_div]
  have h4 : (1 + r) ^ (-(N : ℝ)) = ((1 + r) ^ N)⁻¹ := by
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
  calc Real.exp (-t * r ^ (2 * s)) ≤ Real.exp (2 * t) * Real.exp (-(t * (1 + r))) := h2
    _ ≤ Real.exp (2 * t) * (N.factorial / (t * (1 + r)) ^ N) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = Real.exp (2 * t) * N.factorial / t ^ N * (1 + r) ^ (-(N : ℝ)) := by
        rw [h4, mul_pow]; field_simp

theorem φ_le (d : ℕ) (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 1 / 2 ≤ s) (ξ : EuclideanSpace ℝ (Fin d)) :
    φ d t s ξ ≤ g d t ξ :=
  bound t ht (d + 1) s hs ‖ξ‖ (norm_nonneg _)

theorem φ_cont (d : ℕ) (t s : ℝ) (hs : 0 < s) : Continuous (φ d t s) := by
  unfold φ
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_norm.rpow_const (fun _ => Or.inr (by linarith))

theorem nexp (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

noncomputable def F (d : ℕ) (t s : ℝ) (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * ((φ d t s ξ : ℝ) : ℂ)

theorem F_int (d : ℕ) (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 1 / 2 ≤ s) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (F d t s x) := by
  refine (g_int d t).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    unfold F
    have := φ_cont d t s (by linarith)
    fun_prop
  · unfold F
    rw [norm_mul, nexp, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by unfold φ; positivity)]
    exact φ_le d t ht s hs ξ

theorem tendsto_D (d : ℕ) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun s => ∫ ξ, |φ d t s ξ - φ d t 1 ξ|) (nhdsWithin 1 (Set.Iio 1)) (𝓝 0) := by
  have hev : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1), s ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := nhdsWithin (1 : ℝ) (Set.Iio 1)) (F := fun s ξ => |φ d t s ξ - φ d t 1 ξ|)
    (f := fun _ => (0 : ℝ)) (fun ξ => 2 * g d t ξ) ?_ ?_ ((g_int d t).const_mul 2) ?_
  · simpa using this
  · filter_upwards [hev] with s hs
    exact (((φ_cont d t s (by linarith [hs.1])).sub (φ_cont d t 1 one_pos)).abs).aestronglyMeasurable
  · filter_upwards [hev] with s hs
    refine Eventually.of_forall fun ξ => ?_
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := φ_le d t ht s hs.1.le ξ
    have h2 := φ_le d t ht 1 (by norm_num) ξ
    have h3 : 0 ≤ φ d t s ξ := (Real.exp_pos _).le
    have h4 : 0 ≤ φ d t 1 ξ := (Real.exp_pos _).le
    rw [abs_le]; constructor <;> linarith
  · refine Eventually.of_forall fun ξ => ?_
    have hc : ContinuousAt (fun s => |φ d t s ξ - φ d t 1 ξ|) 1 := by
      unfold φ
      refine ((Real.continuous_exp.continuousAt.comp (continuousAt_const.mul ?_)).sub
        continuousAt_const).abs
      exact ContinuousAt.rpow continuousAt_const (by fun_prop) (Or.inr (by norm_num))
    have := hc.tendsto
    simp only [sub_self, abs_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this

theorem key (d : ℕ) (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 1 / 2 ≤ s) (x : EuclideanSpace ℝ (Fin d)) :
    ‖P d s t x - P d 1 t x‖ ≤ ((2 * Real.pi)⁻¹) ^ d * ∫ ξ, |φ d t s ξ - φ d t 1 ξ| := by
  have hP : ∀ s', P d s' t x = (((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d * ∫ ξ, F d t s' x ξ := fun s' => rfl
  rw [hP, hP, ← mul_sub, ← integral_sub (F_int d t ht s hs x) (F_int d t ht 1 (by norm_num) x),
    norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  ext ξ
  unfold F
  rw [← mul_sub, norm_mul, nexp, one_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

theorem gauss (d : ℕ) (t : ℝ) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    P d 1 t x = ((heat d t x : ℝ) : ℂ) := by
  have hint : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        ((Real.exp (-t * ‖ξ‖ ^ (2 * (1 : ℝ))) : ℝ) : ℂ) =
      Complex.exp (-(t : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) := by
    intro ξ
    rw [mul_one, Real.rpow_two, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold P
  simp_rw [hint]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simpa using ht) Complex.I x,
    finrank_euclideanSpace_fin]
  unfold heat
  have hpi : 0 < Real.pi := Real.pi_pos
  have e1 : Complex.I ^ 2 * ((‖x‖ : ℝ) : ℂ) ^ 2 / (4 * (t : ℂ)) =
      (((-‖x‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    push_cast; rw [Complex.I_sq]; ring
  have e2 : ((Real.pi : ℂ) / (t : ℂ)) ^ ((d : ℂ) / 2) =
      (((Real.pi / t) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; norm_num
  have hR : ((2 * Real.pi)⁻¹) ^ d * (Real.pi / t) ^ ((d : ℝ) / 2) =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    have h4 : (4 * Real.pi * t) = (2 * Real.pi) ^ (2 : ℝ) * (Real.pi / t)⁻¹ := by
      rw [Real.rpow_two]; field_simp; ring
    rw [h4, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    rw [show (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by ring,
      show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring, Real.rpow_neg (by positivity),
      Real.rpow_natCast, inv_pow]
  rw [e1, e2, ← hR]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_exp]
  ring

end OMA.X_mo_440419

open OMA.X_mo_440419 OMA.S_mo_440419 in
theorem OMA.solution : type_of% @OMA.S_mo_440419.main := by
  intro d t ht ε hε
  have hC : (0 : ℝ) < ((2 * Real.pi)⁻¹) ^ d := by positivity
  have h1 := (tendsto_order.1 (tendsto_D d t ht)).2 (ε / ((2 * Real.pi)⁻¹) ^ d)
    (div_pos hε hC)
  have h2 : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1), s ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [h1, h2] with s hs hs2 x
  rw [← gauss d t ht x]
  calc ‖P d s t x - P d 1 t x‖ ≤ ((2 * Real.pi)⁻¹) ^ d * ∫ ξ, |φ d t s ξ - φ d t 1 ξ| :=
        key d t ht s hs2.1.le x
    _ < ((2 * Real.pi)⁻¹) ^ d * (ε / ((2 * Real.pi)⁻¹) ^ d) :=
        mul_lt_mul_of_pos_left hs hC
    _ = ε := by field_simp
