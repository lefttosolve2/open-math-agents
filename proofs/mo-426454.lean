import OMAStatements.S_mo_426454
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

-- Problem: log |z|² and L²_loc (MathOverflow 426454)
-- Credit: @yhay81
-- ∂u/∂x = 2x/|z|², ∂u/∂y = 2y/|z|², so (a - i b)/2 = z̄/|z|² = 1/z. In polar coordinates
-- (integrableOn_fun_norm_addHaar), |1/z|² on B(0, r) becomes y · y⁻² = y⁻¹ on (0, r).

open OMA.S_mo_426454 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_426454.main := by
  refine ⟨fun z hz => ?_, fun r hr h => ?_⟩
  · have hN : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
      have : Complex.normSq z ≠ 0 := by simpa using hz
      rwa [Complex.normSq_apply, ← sq, ← sq] at this
    refine ⟨2 * z.re / (z.re ^ 2 + z.im ^ 2), 2 * z.im / (z.re ^ 2 + z.im ^ 2), ?_, ?_, ?_⟩
    · have e : (fun t : ℝ => u (z + t)) = fun t => Real.log ((z.re + t) ^ 2 + z.im ^ 2) := by
        funext t; rw [u, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; congr 1; simp; ring
      rw [e]
      have h1 : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2 + z.im ^ 2) (2 * z.re) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_add z.re).pow 2).add_const (z.im ^ 2)
        simpa using this
      have := h1.log (by simpa using hN)
      simpa using this
    · have e : (fun t : ℝ => u (z + t * Complex.I)) =
          fun t => Real.log (z.re ^ 2 + (z.im + t) ^ 2) := by
        funext t; rw [u, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; congr 1; simp; ring
      rw [e]
      have h1 : HasDerivAt (fun t : ℝ => z.re ^ 2 + (z.im + t) ^ 2) (2 * z.im) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_add z.im).pow 2).const_add (z.re ^ 2)
        simpa using this
      have := h1.log (by simpa using hN)
      simpa using this
    · symm
      apply inv_eq_of_mul_eq_one_left
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.one_re]
        field_simp
        ring
      · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.one_im]
        field_simp
        ring
  · have hmeas : AEStronglyMeasurable (fun z : ℂ => z⁻¹)
        (volume.restrict (Metric.ball (0 : ℂ) r)) :=
      measurable_inv.aestronglyMeasurable
    have hi := (memLp_two_iff_integrable_sq_norm hmeas).1 h
    have hi0 : IntegrableOn (fun z : ℂ => (‖z‖ ^ 2)⁻¹) (Metric.ball (0 : ℂ) r) volume := by
      have := hi
      simp only [norm_inv, inv_pow] at this
      exact this
    have hi' := (integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => (y ^ 2)⁻¹)
      (r := r)).1 hi0
    rw [Complex.finrank_real_complex] at hi'
    have h2 : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Set.Ioo 0 r) := by
      refine hi'.congr_fun (fun y hy => ?_) measurableSet_Ioo
      have hy0 : 0 < y := hy.1
      simp only [smul_eq_mul, Real.rpow_neg_one, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      field_simp
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hr] at h2
    norm_num at h2
