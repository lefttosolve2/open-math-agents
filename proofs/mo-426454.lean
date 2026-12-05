import OMAStatements.S_mo_426454
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open MeasureTheory Set
namespace D7Pole
open OMA.S_mo_426454

lemma components (A B : ℝ) :
    (((A : ℂ)-B*Complex.I)/2).re = A/2 ∧
    (((A : ℂ)-B*Complex.I)/2).im = -B/2 := by
  constructor <;>
    norm_num [Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.normSq_apply, pow_two] <;> ring

lemma partials (z : ℂ) (hz : z ≠ 0) : ∃ a b : ℝ,
    HasDerivAt (fun t : ℝ => u (z+t)) a 0 ∧
    HasDerivAt (fun t : ℝ => u (z+t*Complex.I)) b 0 ∧
    ((a : ℂ)-b*Complex.I)/2 = z⁻¹ := by
  let Q : ℝ := z.re^2 + z.im^2
  have hQ : Q ≠ 0 := by
    have hh := (Complex.normSq_pos.mpr hz).ne'
    simpa only [Complex.normSq_apply, ← pow_two] using hh
  have hu1 : (fun t : ℝ => u (z+t)) =
      (fun t : ℝ => Real.log ((z.re+t)^2 + z.im^2)) := by
    funext t
    dsimp only [u]
    rw [Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, add_zero, neg_zero]
    ring
  have hu2 : (fun t : ℝ => u (z+t*Complex.I)) =
      (fun t : ℝ => Real.log (z.re^2 + (z.im+t)^2)) := by
    funext t
    dsimp only [u]
    rw [Complex.sq_norm, Complex.normSq_apply]
    congr 1
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, add_zero, neg_zero]
    ring
  have h1 : HasDerivAt (fun t : ℝ => (z.re+t)^2+z.im^2) (2*z.re) 0 := by
    convert! (((hasDerivAt_id (0 : ℝ)).const_add z.re).pow 2).add_const (z.im^2) using 1 <;> norm_num
  have h2 : HasDerivAt (fun t : ℝ => z.re^2+(z.im+t)^2) (2*z.im) 0 := by
    convert! (((hasDerivAt_id (0 : ℝ)).const_add z.im).pow 2).const_add (z.re^2) using 1 <;> norm_num
  refine ⟨2*z.re/Q, 2*z.im/Q, ?_, ?_, ?_⟩
  · rw [hu1]
    convert! h1.log (by simpa only [add_zero] using hQ) using 1 <;> norm_num [Q]
  · rw [hu2]
    convert! h2.log (by simpa only [add_zero] using hQ) using 1 <;> norm_num [Q]
  · apply Complex.ext
    · rw [(components _ _).1, Complex.inv_re, Complex.normSq_apply]
      dsimp [Q]
      simp only [pow_two]
      ring
    · rw [(components _ _).2, Complex.inv_im, Complex.normSq_apply]
      dsimp [Q]
      simp only [pow_two]
      ring

lemma inverse_not_L2 (r : ℝ) (hr : 0 < r) :
    ¬ MemLp (fun z : ℂ => z⁻¹) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := by
  intro h
  have hi : IntegrableOn (fun z : ℂ => (‖z‖⁻¹)^2) (Metric.ball (0 : ℂ) r) := by
    change Integrable _ _
    convert! h.norm.integrable_sq using 1 <;> simp only [norm_inv]
  have hrad : IntegrableOn (fun t : ℝ => t*(t⁻¹)^2) (Ioo 0 r) := by
    have hh := (integrableOn_fun_norm_addHaar (E := ℂ) volume
      (f := fun t : ℝ => (t⁻¹)^2)).mp hi
    simpa only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul] using hh
  have hp : IntegrableOn (fun t : ℝ => t^(-1 : ℝ)) (Ioo 0 r) :=
    hrad.congr_fun (by
      intro t ht
      change t*(t⁻¹)^2 = t^(-1 : ℝ)
      rw [Real.rpow_neg_one]
      field_simp [ht.1.ne']) measurableSet_Ioo
  have hbad := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp hp
  norm_num at hbad

theorem whole : type_of% @OMA.S_mo_426454.main := ⟨partials, inverse_not_L2⟩

end D7Pole

theorem OMA.solution : type_of% @OMA.S_mo_426454.main := D7Pole.whole
