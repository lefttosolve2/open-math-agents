import OMAStatements.S_mo_328708
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_328708 Set Real MeasureTheory
open scoped ContDiff Topology

namespace Kernel328708

-- Riesz representation on the first ball turns evaluation into a vector.
-- Its image under the adjoint solves the homogeneous equation on the other
-- ball, where the second evaluation map therefore applies.
private theorem local_bound : LocalBound := by
  intro E F X Y _ _ _ _ _ _ _ _ _ μ T eX eY rep supported hT hx hy hp
  let v := fun x => (InnerProductSpace.toDual ℂ F).symm (eX x)
  let w := fun x => ContinuousLinearMap.adjoint T (v x)
  have hv : Continuous v := (InnerProductSpace.toDual ℂ F).symm.continuous.comp hx
  have hw : Continuous w := (ContinuousLinearMap.adjoint T).continuous.comp hv
  refine ⟨fun p => star (eY p.2 (w p.1)), ?_, ?_, ?_⟩
  · exact ((hy.comp continuous_snd).clm_apply (hw.comp continuous_fst)).star
  · intro x y
    rw [norm_star, mul_comm]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hb := (ContinuousLinearMap.adjoint T).le_opNorm (v x)
    rw [ContinuousLinearMap.adjoint.norm_map] at hb
    have he : ‖v x‖ = ‖eX x‖ := (InnerProductSpace.toDual ℂ F).symm.norm_map _
    exact hb.trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans_eq he)
  · intro x f hf
    have he := hp (v x) f hf
    rw [ContinuousLinearMap.adjoint_inner_left] at he
    exact (InnerProductSpace.toDual_symm_apply (x := T f) (y := eX x)).symm.trans he

-- The Green function for the momentum operator at spectral parameter −i.
private lemma free_identity (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (x : ℝ) :
    (∫ y, free x y * shifted u y) = u x := by
  let g : ℝ → ℂ := fun y => (Real.exp (x - y) : ℂ) * u y
  have hg : ContDiff ℝ 1 g := by
    have hu' : ContDiff ℝ 1 u := hu.of_le (by simp)
    exact (Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ 1 (fun y : ℝ => Real.exp (x - y)) by fun_prop)).mul hu'
  have hs : HasCompactSupport g :=
    hc.mul_left (f := fun y => (Real.exp (x - y) : ℂ))
  have hd (y : ℝ) : deriv g y = (Real.exp (x - y) : ℂ) * (deriv u y - u y) := by
    have he := ((hasDerivAt_id' y).const_sub x).exp.ofReal_comp
    have hf := he.fun_mul ((hu.differentiable (by simp) y).hasDerivAt)
    rw [show deriv g y = _ from hf.deriv]
    push_cast
    ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi x)
    (by intro y hy; simp [free, show ¬ x < y from hy])]
  trans ∫ y in Ioi x, -deriv g y
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change free x y * shifted u y = -deriv g y
    rw [free, if_pos (show x < y from hy), shifted, hd]
    linear_combination ((Real.exp (x - y) : ℂ) * (deriv u y - u y)) * Complex.I_sq
  rw [integral_neg, HasCompactSupport.integral_Ioi_deriv_eq hg hs]
  simp [g]

private lemma substitution {f : ℝ → ℝ} (hd : Differentiable ℝ f) (hm : StrictMono f)
    (hs : Function.Surjective f) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → G) :
    (∫ y, deriv f y • g (f y)) = ∫ y, g y := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun x _ => (hd x).hasDerivAt.hasDerivWithinAt) (hm.monotone.monotoneOn univ) g
  rw [image_univ, Set.range_eq_univ.mpr hs, setIntegral_univ, setIntegral_univ] at h
  exact h.symm

private lemma unitary {f : ℝ → ℝ} (hd : Differentiable ℝ f) (hm : StrictMono f)
    (hs : Function.Surjective f) (hp : ∀ x, 0 ≤ deriv f x) (u : ℝ → ℂ) :
    (∫ x, ‖U f u x‖ ^ 2) = ∫ x, ‖u x‖ ^ 2 := by
  rw [← substitution hd hm hs (fun x => ‖u x‖ ^ 2)]
  congr 1
  funext x
  rw [U, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (hp x), smul_eq_mul]

private lemma preserve {f : ℝ → ℝ} (hd : Differentiable ℝ f) (hm : StrictMono f)
    (hs : Function.Surjective f) (hp : ∀ x, 0 ≤ deriv f x) (u : ℝ → ℂ) :
    Integrable (fun x => ‖U f u x‖ ^ 2) ↔ Integrable (fun x => ‖u x‖ ^ 2) := by
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun x _ => (hd x).hasDerivAt.hasDerivWithinAt) (hm.monotone.monotoneOn univ)
    (fun x => ‖u x‖ ^ 2)
  rw [image_univ, Set.range_eq_univ.mpr hs, integrableOn_univ, integrableOn_univ] at h
  rw [h]
  simp only [U, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (hp _), smul_eq_mul]

private lemma invert (f : ℝ ≃ₜ ℝ) (hp : ∀ x, 0 < deriv f x) :
    Function.Bijective (U f) := by
  have hn (x : ℝ) : (Real.sqrt (deriv f x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp x)).ne'
  constructor
  · intro u v he
    funext x
    have hd := mul_left_cancel₀ (hn (f.symm x)) (show
      (Real.sqrt (deriv f (f.symm x)) : ℂ) * u (f (f.symm x)) =
      (Real.sqrt (deriv f (f.symm x)) : ℂ) * v (f (f.symm x)) from congrFun he (f.symm x))
    simpa using hd
  · intro u
    refine ⟨fun y => u (f.symm y) / (Real.sqrt (deriv f (f.symm y)) : ℂ), ?_⟩
    funext x
    simp [U, mul_div_cancel₀ _ (hn x)]

private lemma core (f : ℝ ≃ₜ ℝ) (hp : ∀ x, 0 < deriv f x)
    (hf : ContDiff ℝ ∞ f) (hi : ContDiff ℝ ∞ f.symm) (u : ℝ → ℂ) :
    (ContDiff ℝ ∞ (U f u) ∧ HasCompactSupport (U f u)) ↔
      (ContDiff ℝ ∞ u ∧ HasCompactSupport u) := by
  let c : ℝ → ℂ := fun x => (Real.sqrt (deriv f x) : ℂ)
  have hc : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp
    ((contDiff_infty_iff_deriv.mp hf).2.sqrt (fun x => (hp x).ne'))
  have hn (x : ℝ) : c x ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp x)).ne'
  constructor
  · rintro ⟨hu, hs⟩
    have he : u = (U f u * c⁻¹) ∘ f.symm := by
      funext x
      change u x = c (f.symm x) * u (f (f.symm x)) * (c (f.symm x))⁻¹
      rw [f.apply_symm_apply, mul_comm _ (u x), mul_assoc, mul_inv_cancel₀ (hn _), mul_one]
    rw [he]
    exact ⟨(hu.mul (hc.inv hn)).comp hi, (hs.mul_right (f' := c⁻¹)).comp_homeomorph f.symm⟩
  · rintro ⟨hu, hs⟩
    exact ⟨hc.mul (hu.comp hf), (hs.comp_homeomorph f).mul_left (f := c)⟩

private lemma conjugation {f : ℝ → ℝ} (hd : Differentiable ℝ f) (hm : StrictMono f)
    (hs : Function.Surjective f) (hp : ∀ x, 0 ≤ deriv f x) (u : ℝ → ℂ) (x : ℝ) :
    (∫ y, kernel f x y * U f u y) = U f (fun z => ∫ y, free z y * u y) x := by
  rw [U, ← substitution hd hm hs (fun y => free (f x) y * u y), ← integral_const_mul]
  congr 1
  funext y
  have he : ((Real.sqrt (deriv f y) : ℂ)) ^ 2 = Complex.ofReal (deriv f y) := by
    exact_mod_cast Real.sq_sqrt (hp y)
  rw [U, kernel, Complex.real_smul, ← he]
  ring

-- The arctangent perturbation is bounded and vanishes at every integer.
-- Its derivative has arbitrarily large peaks but a uniform lower bound.
private noncomputable def a (x : ℝ) := x ^ 2 * sin (x * (2 * π))
private noncomputable def b (x : ℝ) := 1 + x ^ 2 * (1 - cos (x * (2 * π)))
private noncomputable def warp (x : ℝ) := x + arctan (a x / b x) / (2 * π)

private lemma positive_b (x : ℝ) : 0 < b x := by
  exact add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (cos_le_one _)))

private lemma smooth_warp : ContDiff ℝ ∞ warp := by
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have hc := ha.div hb (fun x => (positive_b x).ne')
  unfold warp
  exact contDiff_id.add (hc.arctan.div_const _)

private noncomputable def num (x : ℝ) :=
  2 * x * sin (x * (2 * π)) + 2 * π * x ^ 2 - π * (b x ^ 2 + a x ^ 2 - 1)

private lemma numerator (x : ℝ) :
    deriv a x * b x - a x * deriv b x = num x := by
  have ht := hasDerivAt_id' x
  have hq := ht.mul_const (2 * π)
  have ha := (ht.fun_pow 2).fun_mul hq.sin
  have hb := ((ht.fun_pow 2).fun_mul (hq.cos.const_sub 1)).const_add 1
  rw [show deriv a x = _ from ha.deriv, show deriv b x = _ from hb.deriv]
  unfold num a b
  norm_num
  linear_combination -(π * x ^ 4) * Real.sin_sq_add_cos_sq (x * (2 * π))

private lemma derivative (x : ℝ) :
    deriv warp x = 1 + (num x / (b x ^ 2 + a x ^ 2)) / (2 * π) := by
  have ha : Differentiable ℝ a := by unfold a; fun_prop
  have hb : Differentiable ℝ b := by unfold b; fun_prop
  have hbx := positive_b x
  have h := (hasDerivAt_id' x).fun_add
    ((((ha x).hasDerivAt.fun_div (hb x).hasDerivAt hbx.ne').arctan).div_const (2 * π))
  rw [show deriv warp x = _ from h.deriv, ← numerator]
  field_simp

private lemma lower (x : ℝ) : 1 / 2 ≤ deriv warp x := by
  have hb := positive_b x
  have hd : 0 < b x ^ 2 + a x ^ 2 := by positivity
  have he : -π ≤ num x / (b x ^ 2 + a x ^ 2) := by
    rw [le_div_iff₀ hd, num]
    have hs := Real.sin_sq_add_cos_sq (x * (2 * π))
    have hc : sin (x * (2 * π)) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cos (x * (2 * π)))]
    nlinarith [sq_nonneg (x + sin (x * (2 * π))), Real.two_le_pi,
      mul_nonneg (show 0 ≤ 2 * π - 1 by linarith [Real.two_le_pi]) (sq_nonneg x)]
  rw [derivative]
  have hπ := Real.pi_pos
  rw [le_div_iff₀ hd] at he
  field_simp
  linarith

private lemma warp_int (n : ℤ) :
    warp n = n ∧ deriv warp n = 1 + (n : ℝ) ^ 2 := by
  have hc := Real.cos_int_mul_two_pi n
  have hs : sin ((n : ℝ) * (2 * π)) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) * (2 * π))]
  rw [derivative]
  have hπ := Real.pi_pos
  simp [warp, num, a, b, hc, hs]

private lemma onto : Function.Surjective warp := by
  intro y
  obtain ⟨n, hn⟩ := exists_int_lt y
  obtain ⟨m, hm⟩ := exists_int_gt y
  have h := intermediate_value_Icc (hn.trans hm).le smooth_warp.continuous.continuousOn
  obtain ⟨x, _, he⟩ := h (show y ∈ Icc (warp n) (warp m) by
    rw [(warp_int n).1, (warp_int m).1]
    exact ⟨hn.le, hm.le⟩)
  exact ⟨x, he⟩

private lemma unbounded (C : ℝ) : ∃ x : ℝ, C < ‖kernel warp x (x + 1)‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.exp (-1))
  have hC := (div_lt_iff₀ (Real.exp_pos _)).mp hn
  let x : ℝ := n
  have hu : warp x = x ∧ deriv warp x = 1 + x ^ 2 := by
    simpa [x] using warp_int (n : ℤ)
  have hv : warp (x + 1) = x + 1 ∧ deriv warp (x + 1) = 1 + (x + 1) ^ 2 := by
    simpa [x] using warp_int ((n : ℤ) + 1)
  have hx : 0 ≤ x := Nat.cast_nonneg n
  have hu' : x ≤ √(1 + x ^ 2) := by
    exact (Real.sqrt_sq hx).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hv' : 1 ≤ √(1 + (x + 1) ^ 2) := by
    exact (Real.sqrt_one).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (x + 1)]))
  refine ⟨x, ?_⟩
  rw [kernel, hu.1, hu.2, hv.1, hv.2, free, if_pos (by linarith),
    show x - (x + 1) = -1 by ring]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
  apply lt_of_lt_of_le hC
  exact mul_le_mul_of_nonneg_right
    (hu'.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hv')) (Real.exp_pos _).le

end Kernel328708

open Kernel328708

theorem OMA.solution : type_of% @OMA.S_mo_328708.main := by
  have hp : ∀ x, 0 < deriv warp x := fun x => lt_of_lt_of_le (by norm_num) (lower x)
  have hm := strictMono_of_deriv_pos hp
  have hd := smooth_warp.differentiable (by simp)
  have hn : ∀ x, 0 ≤ deriv warp x := fun x => (hp x).le
  let f := (StrictMono.orderIsoOfSurjective warp hm onto).toHomeomorph
  have hi : ContDiff ℝ ∞ f.symm :=
    f.contDiff_symm_deriv (f' := deriv warp) (fun x => (hp x).ne')
      (fun x => (hd x).hasDerivAt) smooth_warp
  refine ⟨local_bound, f, smooth_warp, hi, hm, lower, invert f hp, core f hp smooth_warp hi,
    fun u => ⟨preserve hd hm onto hn u, unitary hd hm onto hn u⟩,
    conjugation hd hm onto hn, ?_, unbounded⟩
  intro u hu hc x
  change (∫ y, kernel warp x y * U warp (shifted u) y) = U warp u x
  rw [conjugation hd hm onto hn]
  have he : (fun z => ∫ y, free z y * shifted u y) = u :=
    funext (free_identity u hu hc)
  rw [he]
