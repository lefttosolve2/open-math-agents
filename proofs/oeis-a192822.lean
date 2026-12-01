import OMAStatements.S_oeis_a192822

-- Problem: Noe's conjecture on fourth-order Ramanujan primes (OEIS A192822).
-- Credit: @RGerhardt-Pressmind
-- Also proves the asymptotic size and consecutive-term ratios at every fixed q75.
-- The prime number theorem is from @hoodbroskillson (PR #16918, Apache-2.0).

/-!
# Prime number theorem

The `kitPNT` section below is reproduced verbatim from the proof by @hoodbroskillson
in Left to Solve pull request 16918. That proof formalizes Newman’s analytic proof
in Zagier’s presentation. This module retains the section and changes the imports.

Source: https://github.com/lefttosolve2/open-math-agents/pull/16918
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
-/

section kitPNT
/-!
# Prime Number Theorem kit (namespace `OMAPNT`), self-contained, pinned Mathlib

Route: Newman's analytic theorem (Zagier's version) in Mellin form, with the contour replaced by
rectangles, so only Mathlib's Cauchy-Goursat for rectangles is needed.

* `q17`: rectangle Cauchy formula `∮ H(z)/z dz = 2πi H(0)` for `[-a,c]×[-b,b]`, `0<a≤c`.
* `q46` / `q47`: if `a` is bounded measurable on `[1,∞)` and `∫_1^∞ a(x)x^{-z-1}dx`
  extends holomorphically to an open set containing `Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges.
* `q48`: monotone `S` with convergent `∫_1^X (S(x)/x - c)/x dx` has `S(x)/x → c`.
* `q66`: PNT in arithmetic progressions, `ψ(x;q,b)/x → 1/φ(q)` for `b` a unit
  (input: Mathlib's `LFunctionResidueClassAux` and non-vanishing of Dirichlet L-functions).
* `q68`, `q69`, `tendsto_primeCounting_div`,
  `q71`, `tendsto_primeCounting_nat`: the PNT.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

/-! ## Rectangle integrals -/

/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def q1 (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem q2 {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : q1 f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [q1, smul_eq_mul] using this

theorem q3 {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem q4 (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem q5 (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem q6 {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem q7 {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem q8 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    q1 (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold q1
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (q6 (by linarith) _ _)
      (q6 hb.ne' _ _)]
    simp_rw [q4 _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      q3 hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((q7 ha.ne' _ _).const_mul _)
        ((q7 (by linarith) _ _).const_mul _)]
    simp_rw [q5 _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      q3 ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
def q9 (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem q10 {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : q9 f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem q11 {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : q9 f x0 x1 y0 y1)
    (hg : q9 g x0 x1 y0 y1) :
    q1 (fun z => f z + g z) x0 x1 y0 y1 = q1 f x0 x1 y0 y1 + q1 g x0 x1 y0 y1 := by
  unfold q1
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem q12 {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : q9 f x0 x1 y0 y1)
    (hg : q9 g x0 x1 y0 y1) :
    q1 (fun z => f z - g z) x0 x1 y0 y1 = q1 f x0 x1 y0 y1 - q1 g x0 x1 y0 y1 := by
  unfold q1
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

theorem q13 (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    q1 (fun z => k * f z) x0 x1 y0 y1 = k * q1 f x0 x1 y0 y1 := by
  unfold q1
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem q14 {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    q1 f x0 x1 y0 y1 = q1 g x0 x1 y0 y1 := by
  unfold q1
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem q15 {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    q1 f x0 x1 y0 y1 = q1 f x0 m y0 y1 + q1 f m x1 y0 y1 := by
  unfold q1
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem q16 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    q1 (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [q15 (m := a) (q6 (by simp; linarith) _ _) (q6 (by simp; linarith) _ _)
    (q6 hb.ne' _ _) (q6 hb.ne' _ _), q8 ha hb, q2, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem q17 {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    q1 (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : q1 (fun z => H z / z) (-a) c (-b) b =
      q1 (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply q14 _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, q11 (q10 hgc hx0 hx1 hy0 hy1) (q10 hic hx0 hx1 hy0 hy1),
    q13, q16 ha hb hac, q2 (hg.mono hR)]
  ring

/-! ## Newman's analytic theorem, Mellin form -/

/-- Truncated Mellin transform `∫_1^X a(x) x^{-z-1} dx`. -/
noncomputable def q18 (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

/-- Mellin transform `∫_1^∞ a(x) x^{-z-1} dx`. -/
noncomputable def q19 (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem q20 (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem q21 (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem q22 (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (q21 hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact q20 hbd z (le_trans hc (le_of_lt hx))

theorem q23 (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    q19 a z - q18 a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold q19 q18
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((q22 hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (q22 hmeas hbd hz hX)]
  ring

theorem q24 (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖q19 a z - q18 a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [q23 hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact q20 hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem q25 (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖q18 a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold q18
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => q20 hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem q26 {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem q27 (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖q19 a z - q18 a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (q24 hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [q26 (by linarith), mul_one]

theorem q28 (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖q18 a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (q25 hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [q26 (by linarith), mul_one]

theorem q29 (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (q18 a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, q18 a X z = mellin f (-z) := by
    intro z
    unfold q18 mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : q18 a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

/-! ## Kernel estimates -/

/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
noncomputable def q30 (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem q31 (L R : ℝ) : q30 L R 0 = 1 := by simp [q30]

theorem q32 (L R : ℝ) : Differentiable ℂ (q30 L R) := by
  unfold q30; fun_prop

theorem q33 (P z : ℂ) (L R : ℝ) :
    ‖P * q30 L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold q30
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem q34 {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * q30 L R z / z‖ ≤ c * d / e := by
  rw [q33]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q35 {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q36 {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem q37 {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

/-! ## Newman's contour estimate -/

theorem q38 {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem q39 {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem q40 {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem q41 {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem q42 {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem q43 {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem q44 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem q45 (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = q19 a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - q18 a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * q30 L R z / z with hfdef
  set g : ℂ → ℂ := fun z => q18 a X z * q30 L R z / z with hgdef
  have hP1 : q1 f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := q17 (H := fun z => G z * q30 L R z) hδ hR hδR hU hDU
      (hG.mul (q32 L R).differentiableOn)
    rw [q31, mul_one] at this
    exact this
  have hP2 : q1 g (-R) R (-R) R = 2 * Real.pi * I * q18 a X 0 := by
    have := q17 (H := fun z => q18 a X z * q30 L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((q29 hmeas hbd hX1).mul (q32 L R)).differentiableOn
    rw [q31, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (q32 L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((q29 hmeas hbd hX1).continuous.continuousOn.mul
      (q32 L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  -- integrability
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    q38 hfc (fun x hx => q40 (q42 (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    q38 hfc (fun x hx => q40 (q42 hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    q38 hfc (fun x hx => q40 (q42 (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    q38 hfc (fun x hx => q40 (q42 hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    q38 hgc (fun x hx => q40 (q42 (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    q38 hgc (fun x hx => q40 (q42 hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    q38 hgc (fun x hx => q40 (q42 (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    q38 hgc (fun x hx => q40 (q42 hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    q39 hfc (fun y hy => q41 hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    q39 hgc (fun y hy => q41 hRm hy hR0)
  -- decomposition
  unfold q1 at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - q18 a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  -- pointwise bounds
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (q19 a z - q18 a X z) * q30 L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := q34 (L := L) (R := R) (P := q19 a z - q18 a X z) (z := z)
      (q27 hmeas hbd h1 hX1) (q35 hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (q19 a z - q18 a X z) * q30 L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := q34 (L := L) (R := R) (P := q19 a z - q18 a X z) (z := z)
      (q27 hmeas hbd h1' hX1) (q36 hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := q34 (L := L) (R := R) (P := q18 a X z) (z := z)
        (q28 hbd h2 hX1) (q35 hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := q34 (L := L) (R := R) (P := q18 a X z) (z := z) le_rfl (q35 hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := q34 (L := L) (R := R) (P := q18 a X z) (z := z)
      (q28 hbd h1' hX1) (q36 hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := q34 (L := L) (R := R) (P := G z) (z := z) hP (q35 hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := q37 h2 hL
    calc ‖f z‖ = ‖G z * q30 L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := q34 (L := L) (R := R) (P := G z) (z := z) hP
      (q36 hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * q30 L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  -- integral bounds
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    q43 hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    q43 hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    q43 (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    q43 (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    q43 (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    q43 (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    q43 (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    q43 (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    q43 (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - q18 a X 0)‖ = 2 * Real.pi * ‖G 0 - q18 a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (q44 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

/-- **Newman's analytic theorem** (Mellin form): if `a` is bounded and measurable on `[1,∞)` and
its Mellin transform `∫_1^∞ a(x) x^{-z-1} dx` extends holomorphically to an open set containing
`Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges to the value at `0`. -/
theorem q46 (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = q19 a z) :
    Tendsto (fun X => q18 a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := q45 hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

/-- Real form of Newman's theorem. -/
theorem q47 (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = q19 a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (q46 hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, q18]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

/-! ## Tauberian step: convergence of `∫ (S(x)/x - c)/x` forces `S(x)/x → c` -/

section tauberian

theorem q48 {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  -- upper bound
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  -- lower bound
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

/-! ## Primes in arithmetic progressions and the Prime Number Theorem -/

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
noncomputable def q49 (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem q50 (b : ZMod q) (x : ℝ) : 0 ≤ q49 b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem q51 (b : ZMod q) : Monotone (q49 b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem q52 (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem q53 (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : q49 b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, q49, q52]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem q54 (b : ZMod q) : Measurable (q49 b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem q55 (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |q49 b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (q50 b x) hx0.le), div_le_iff₀ hx0]
  exact q53 b hx0.le

theorem q56 (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |q49 b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := q55 b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |q49 b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem q57 (b : ZMod q) :
    Measurable (fun x => q49 b x / x - (q.totient : ℝ)⁻¹) :=
  ((q54 b).div measurable_id).sub measurable_const

variable [NeZero q]

/-- The open set on which the auxiliary function is holomorphic (shifted by one). -/
def q58 (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem q59 : IsOpen (q58 q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem q60 {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem q61 {z : ℂ} (hz : 0 ≤ z.re) : z ∈ q58 q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, q60 hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- The shifted auxiliary function `(Aux(z+1) - 1/φ(q)) / (z+1)`. -/
noncomputable def q62 (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem q63 (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem q64 (b : ZMod q) : DifferentiableOn ℂ (q62 b) (q58 q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold q62
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((q63 b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem q65 (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    q62 b z = q19 (fun x => q49 b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((q49 b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    q22 ((q54 b).div measurable_id)
      (fun x hx => q55 b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : q19 (fun x => q49 b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((q49 b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold q19
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((q49 b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, q49]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((q49 b n : ℝ) : ℂ) := by
      simp [q49, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (q50 b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact q53 b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold q62
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

/-- **Prime number theorem in arithmetic progressions**: `ψ(x; q, b) / x → 1/φ(q)`. -/
theorem q66 (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => q49 b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact q48 hc (q51 b)
    (q47 (q57 b) (fun x hx => q56 b hx) q59 (fun z hz => q61 hz)
      (q64 b) (fun z hz => q65 b hb hz))

end application

/-! ## The Prime Number Theorem -/

section pnt

theorem q67 (x : ℝ) : q49 (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [q49, Chebyshev.psi, q52]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

/-- `ψ(x) / x → 1`. -/
theorem q68 : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := q66 (q := 1) (1 : ZMod 1) isUnit_one
  simpa [q67] using this

/-- `θ(x) / x → 1`. -/
theorem q69 : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := q68.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring

/-- **Prime Number Theorem**: `π(x) / (x / log x) → 1`. -/
theorem tendsto_primeCounting_div : Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
  have hE : Tendsto (fun x => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) *
      (Real.log x / x)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => |C| / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hC, eventually_gt_atTop 1] with x hx hx1
    have hl : 0 < Real.log x := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    rw [norm_mul, Real.norm_eq_abs (Real.log x / x), abs_of_pos (by positivity)]
    rw [Real.norm_eq_abs (x / Real.log x ^ 2), abs_of_pos (by positivity)] at hx
    calc _ ≤ C * (x / Real.log x ^ 2) * (Real.log x / x) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = C / Real.log x := by field_simp
      _ ≤ |C| / Real.log x := div_le_div_of_nonneg_right (le_abs_self C) hl.le
  have := q69.add hE
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  field_simp
  ring

/-- **Prime Number Theorem**, asymptotic-equivalence form: `π(x) ~ x / log x`. -/
theorem q71 : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x : ℝ => x / Real.log x) :=
  isEquivalent_of_tendsto_one tendsto_primeCounting_div

/-- **Prime Number Theorem** for natural numbers: `π(n) / (n / log n) → 1`. -/
theorem tendsto_primeCounting_nat : Tendsto
    (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 1) := by
  have := tendsto_primeCounting_div.comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp [Function.comp, Nat.floor_natCast]

end pnt

end OMAPNT

end kitPNT

namespace q118

open OMA.S_oeis_a192822

noncomputable abbrev q73 (S : Set ℕ) := cnt S

def q74 (S : Set ℕ) : Set ℕ :=
  {p | ∃ k, 1 ≤ k ∧ sInf (Thresholds S k) = p}

def q75 : ℕ → Set ℕ
  | 0 => {p | p.Prime}
  | j + 1 => q74 (q75 j)

/-- The third q75 uses the positive-index values of the catalogued sequence `R3`. -/
theorem q76 : q75 3 = {p | IsValue R3 p} := rfl

end q118

/-!
The counting and density argument adapts the all-q75 lemmas submitted for OEIS A192823
by @RGerhardt-Pressmind in Left to Solve PR #112410. Here all half-intervals and thresholds
are the canonical definitions from the A192822 statement.
-/

namespace q118

open Filter OMA.S_oeis_a192822

open Classical in
/-- The number of positive members of `S` up to and including `x`. -/
noncomputable def q77 (S : Set ℕ) (x : ℕ) : ℕ :=
  ((Finset.Ioc 0 x).filter (fun p => p ∈ S)).card

/-- The least value on the tail starting at `x`. -/
noncomputable def q78 (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  sInf {z : ℕ | ∃ y, x ≤ y ∧ f y = z}

theorem q79 (f : ℕ → ℕ) (x : ℕ) : ∃ y, x ≤ y ∧ f y = q78 f x :=
  Nat.sInf_mem (s := {z : ℕ | ∃ y, x ≤ y ∧ f y = z}) ⟨f x, x, le_rfl, rfl⟩

theorem q80 {f : ℕ → ℕ} {x y : ℕ} (hxy : x ≤ y) : q78 f x ≤ f y :=
  Nat.sInf_le (s := {z : ℕ | ∃ y, x ≤ y ∧ f y = z}) ⟨y, hxy, rfl⟩

theorem q81 {f : ℕ → ℕ} {x n : ℕ} (h : ∀ y, x ≤ y → n ≤ f y) : n ≤ q78 f x := by
  obtain ⟨y, hxy, hy⟩ := q79 f x
  exact hy ▸ h y hxy

theorem q82 (f : ℕ → ℕ) : Monotone (q78 f) := by
  intro x y hxy
  exact q81 (fun _ hyz => q80 (hxy.trans hyz))

theorem q83 (S : Set ℕ) : Monotone (q77 S) := by
  classical
  intro x y hxy
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans hxy⟩, hp.2⟩

theorem q84 (S : Set ℕ) (x : ℕ) :
    q73 S x = q77 S x - q77 S (x / 2) := by
  classical
  let block (a b : ℕ) := (Finset.Ioc a b).filter (fun p => p ∈ S)
  have hu : block 0 (x / 2) ∪ block (x / 2) x = block 0 x := by
    ext p
    simp only [block, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    have := Nat.div_le_self x 2
    grind
  have hd : Disjoint (block 0 (x / 2)) (block (x / 2) x) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    simp only [block, Finset.mem_filter, Finset.mem_Ioc] at hp hq
    omega
  have hc := Finset.card_union_of_disjoint hd
  rw [hu] at hc
  change (block (x / 2) x).card = (block 0 x).card - (block 0 (x / 2)).card
  omega

theorem q85 (x : ℕ) :
    q77 {p : ℕ | p.Prime} x = Nat.primeCounting x := by
  classical
  unfold q77 Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨⟨h.2.pos, by omega⟩, h.2⟩⟩

open Classical in
private theorem q86 (S : Set ℕ) (x : ℕ) :
    q77 S (x + 1) = q77 S x + (if x + 1 ∈ S then 1 else 0) := by
  classical
  have hi : Finset.Ioc 0 (x + 1) = insert (x + 1) (Finset.Ioc 0 x) := by
    ext p
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  unfold q77
  rw [hi, Finset.filter_insert]
  split <;> simp_all

private theorem q87 (S : Set ℕ) (x : ℕ) :
    q73 S (x + 1) ≤ q73 S x + 1 := by
  classical
  rw [q84, q84, q86]
  have := q83 S (show x / 2 ≤ (x + 1) / 2 by omega)
  split <;> omega

private theorem q88 (S : Set ℕ) : q78 (q73 S) 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hz : q73 S 0 = 0 := by rw [q84, Nat.zero_div, Nat.sub_self]
  exact (q80 (f := q73 S) (x := 0) (y := 0) le_rfl).trans_eq hz

private theorem q89 (S : Set ℕ) (x : ℕ) :
    q78 (q73 S) (x + 1) ≤ q78 (q73 S) x + 1 := by
  obtain ⟨y, hxy, hy⟩ := q79 (q73 S) x
  rcases hxy.eq_or_lt with rfl | hlt
  · exact (q80 (f := q73 S) le_rfl).trans (hy ▸ q87 S x)
  · rw [← hy]
    exact (q80 (f := q73 S) (x := x + 1) (y := y) (by omega)).trans (Nat.le_succ _)

private theorem q90 (S : Set ℕ) (n x : ℕ) :
    x ∈ Thresholds S n ↔ n ≤ q78 (q73 S) x :=
  ⟨q81, fun h _ hxy => h.trans (q80 hxy)⟩

private theorem q91 (S : Set ℕ) (x : ℕ) :
    x + 1 ∈ q74 S ↔ q78 (q73 S) x < q78 (q73 S) (x + 1) := by
  constructor
  · rintro ⟨n, _, hn⟩
    have hne : (Thresholds S n).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hn
      simp at hn
    have h1 := (q90 S n (x + 1)).mp (hn ▸ Nat.sInf_mem hne)
    have h0 : ¬ n ≤ q78 (q73 S) x := by
      intro hx
      have := Nat.sInf_le ((q90 S n x).mpr hx)
      omega
    omega
  · intro hi
    let n := q78 (q73 S) x + 1
    have hm : x + 1 ∈ Thresholds S n := (q90 S n _).mpr hi
    refine ⟨n, Nat.succ_pos _, le_antisymm (Nat.sInf_le hm) ?_⟩
    by_contra! hlt
    have hm' := (q90 S n _).mp (Nat.sInf_mem ⟨_, hm⟩)
    have hle := q82 (q73 S) (Nat.le_of_lt_succ hlt)
    exact Nat.not_succ_le_self _ (hm'.trans hle)

/-- Positive first thresholds are exactly the unit jumps of the tail minimum. -/
theorem q92 (S : Set ℕ) (x : ℕ) :
    q77 (q74 S) x = q78 (q73 S) x := by
  classical
  induction x with
  | zero => simp [q77, q88]
  | succ x ih =>
    rw [q86, ih]
    have hm := q82 (q73 S) (show x ≤ x + 1 by omega)
    have hb := q89 S x
    by_cases hs : x + 1 ∈ q74 S
    · rw [if_pos hs]
      have := (q91 S x).mp hs
      omega
    · rw [if_neg hs]
      have := mt (q91 S x).mpr hs
      omega

/-- Every positive target is achieved exactly at its first threshold. -/
theorem q93 (S : Set ℕ) (h : Tendsto (q73 S) atTop atTop)
    {n : ℕ} (hn : 0 < n) : ∃ m, n ≤ m ∧ IsLeast (Thresholds S n) m ∧
      q77 (q74 S) m = n := by
  classical
  obtain ⟨m, hm⟩ := tendsto_atTop_atTop.mp h n
  have hne : (Thresholds S n).Nonempty := ⟨m, hm⟩
  let z := sInf (Thresholds S n)
  have hz : IsLeast (Thresholds S n) z := ⟨Nat.sInf_mem hne, fun _ ha => Nat.sInf_le ha⟩
  have hz' := (q90 S n z).mp hz.1
  have hzp : 0 < z := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, q88] at hz'
    omega
  obtain ⟨x, hzx⟩ : ∃ x, z = x + 1 := ⟨z - 1, by omega⟩
  have hx : ¬ n ≤ q78 (q73 S) x := by
    intro he
    have := hz.2 ((q90 S n x).mpr he)
    omega
  have hc : q77 (q74 S) z = n := by
    rw [q92, hzx]
    have := q89 S x
    rw [hzx] at hz'
    omega
  refine ⟨z, ?_, hz, hc⟩
  have hcard : q77 (q74 S) z ≤ (Finset.Ioc 0 z).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simpa [hc] using hcard

end q118

open Filter Topology

namespace q118

theorem q94 :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting

/-- Halving the argument of the prime counting function halves its main term. -/
theorem q95 : Tendsto
    (fun n : ℕ => (Nat.primeCounting (n / 2) : ℝ) / Nat.primeCounting n)
    atTop (𝓝 (1 / 2 : ℝ)) := by
  have hhalf : Tendsto (fun n : ℕ =>
      (Nat.primeCounting (n / 2) : ℝ) / ((n / 2 : ℝ) / Real.log (n / 2 : ℝ)))
      atTop (𝓝 1) := by
    have h := OMAPNT.tendsto_primeCounting_div.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    simpa only [Function.comp_def, Nat.floor_div_ofNat, Nat.floor_natCast] using h
  have hsmall : Tendsto (fun n : ℕ => Real.log 2 / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hscale : Tendsto (fun n : ℕ => 2 * (1 - Real.log 2 / Real.log n)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hsmall)
  have h := hhalf.div (OMAPNT.tendsto_primeCounting_nat.mul hscale) (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 2, Nat.tendsto_primeCounting.eventually_gt_atTop 0]
    with n hn hp
  have htwo : (2 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hp0 : (Nat.primeCounting n : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hlog : Real.log 2 < Real.log n := Real.log_lt_log (by norm_num) htwo
  have hlog0 : Real.log n ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hdiff : Real.log n - Real.log 2 ≠ 0 := (sub_pos.mpr hlog).ne'
  simp only [Pi.div_apply]
  rw [Real.log_div hn0 (by norm_num : (2 : ℝ) ≠ 0)]
  field_simp [hn0, hp0, hlog0, hdiff]

end q118

open Filter OMA.S_oeis_a192822
open scoped Topology

namespace q118

/-- A density relative to the primes is halved on the interval `(n / 2, n]`. -/
theorem q96 {S : Set ℕ} {c : ℝ}
    (hS : Tendsto (fun n => (q77 S n : ℝ) / Nat.primeCounting n) atTop (𝓝 c))
    (hπ : Tendsto (fun n => (Nat.primeCounting (n / 2) : ℝ) / Nat.primeCounting n)
      atTop (𝓝 (1 / 2 : ℝ))) :
    Tendsto (fun n => (q73 S n : ℝ) / Nat.primeCounting n) atTop (𝓝 (c / 2)) := by
  have hh : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop (by decide)
  have hl := hS.sub ((hS.comp hh).mul hπ)
  rw [show c / 2 = c - c * (1 / 2) by ring]
  apply hl.congr'
  filter_upwards [(Nat.tendsto_primeCounting.comp hh).eventually_gt_atTop 0] with n hn
  have hp : (Nat.primeCounting (n / 2) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp only [Function.comp_apply]
  rw [q84, Nat.cast_sub ((q83 S) (Nat.div_le_self _ _)),
    sub_div, div_mul_div_cancel₀ hp]

/-- Positive relative density in half intervals forces their cardinalities to diverge. -/
theorem q97 {S : Set ℕ} {c : ℝ} (hc : 0 < c)
    (hS : Tendsto (fun n => (q73 S n : ℝ) / Nat.primeCounting n) atTop (𝓝 c)) :
    Tendsto (q73 S) atTop atTop := by
  have hπ : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  exact (tendsto_natCast_atTop_iff (R := ℝ)).1 (hπ.num hc hS)

end q118

open Filter
open scoped Topology

namespace q118

/-- Taking the minimum over a tail preserves a positive asymptotic ratio to a
monotone unbounded denominator. -/
theorem q98 {f g : ℕ → ℕ} {c : ℝ}
    (hg : Monotone g) (hg_top : Tendsto g atTop atTop) (hc : 0 < c)
    (hf : Tendsto (fun n => (f n : ℝ) / (g n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => (q78 f n : ℝ) / (g n : ℝ)) atTop (𝓝 c) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hcut := (tendsto_order.1 hf).1 (max a 0) (max_lt ha hc)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hcut
    filter_upwards [eventually_ge_atTop N, hg_top.eventually_ge_atTop 1] with n hn hnpos
    obtain ⟨k, hnk, hk⟩ := q79 f n
    have hgn : 0 < (g n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hnpos)
    have hgnk : (g n : ℝ) ≤ g k := by exact_mod_cast hg hnk
    have hgk := hgn.trans_le hgnk
    rw [← hk]
    apply (lt_div_iff₀ hgn).2
    calc
      a * g n ≤ max a 0 * g n := mul_le_mul_of_nonneg_right (le_max_left _ _) hgn.le
      _ ≤ max a 0 * g k := mul_le_mul_of_nonneg_left hgnk (le_max_right _ _)
      _ < f k := (lt_div_iff₀ hgk).1 (hN k (hn.trans hnk))
  · intro b hb
    filter_upwards [(tendsto_order.1 hf).2 b hb] with n hn
    have hmin : (q78 f n : ℝ) ≤ f n := by exact_mod_cast q80 (f := f) (le_refl n)
    exact (div_le_div_of_nonneg_right hmin (Nat.cast_nonneg (g n))).trans_lt hn

end q118

open Filter OMA.S_oeis_a192822
open scoped Topology

namespace q118

/-- The primes at each fixed q75 have relative density `2 ^ (-j)` among all primes. -/
theorem q99 (j : ℕ) :
    Tendsto (fun n : ℕ => (q77 (q75 j) n : ℝ) / Nat.primeCounting n)
      atTop (𝓝 ((1 / 2 : ℝ) ^ j)) := by
  induction j with
  | zero =>
    rw [pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with n hn
    have hn' : (Nat.primeCounting n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [q75, q85, div_self hn']
  | succ j ih =>
    have hpos : 0 < (1 / 2 : ℝ) ^ j := by positivity
    have hhalf := q96 ih q95
    have hnext := q98 Nat.monotone_primeCounting Nat.tendsto_primeCounting
      (half_pos hpos) hhalf
    simpa only [q75, q92, pow_succ, div_eq_mul_inv, one_mul] using hnext

/-- In each fixed q75 there are eventually arbitrarily many primes in every half interval. -/
theorem q100 (j : ℕ) : Tendsto (q73 (q75 j)) atTop atTop := by
  apply q97 _ (q96 (q99 j) q95)
  positivity

end q118

namespace q118

open Filter OMA.S_oeis_a192822
open scoped Topology

/-- The least threshold exists and is exactly the term of the indicated rank. -/
theorem q101 (j : ℕ) {n : ℕ} (hn : 0 < n) :
    n ≤ sInf (Thresholds (q75 j) n) ∧
      IsLeast (Thresholds (q75 j) n) (sInf (Thresholds (q75 j) n)) ∧
      q77 (q75 (j + 1)) (sInf (Thresholds (q75 j) n)) = n := by
  obtain ⟨m, hm, least, hcount⟩ :=
    q93 (q75 j) (q100 j) hn
  have heq : sInf (Thresholds (q75 j) n) = m :=
    le_antisymm (Nat.sInf_le least.1) (least.2 (Nat.sInf_mem ⟨m, least.1⟩))
  exact heq.symm ▸ ⟨hm, least, hcount⟩

theorem q102 (j : ℕ) :
    Tendsto (fun n : ℕ => sInf (Thresholds (q75 j) n)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (q101 j hn).1

/-- The rank of the n-th threshold among all primes is asymptotic to `2^(j+1) * n`. -/
theorem q103 (j : ℕ) :
    Tendsto (fun n : ℕ => (Nat.primeCounting (sInf (Thresholds (q75 j) n)) : ℝ) / n)
      atTop (𝓝 ((2 : ℝ) ^ (j + 1))) := by
  have hr := ((q99 (j + 1)).comp (q102 j)).inv₀
    (by positivity : ((1 / 2 : ℝ) ^ (j + 1)) ≠ 0)
  rw [show ((1 / 2 : ℝ) ^ (j + 1))⁻¹ = (2 : ℝ) ^ (j + 1) by simp [one_div]] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [Function.comp_apply]
  rw [inv_div, (q101 j hn).2.2]

end q118

open Filter
open scoped Topology

namespace q118

/-- A positive asymptotic prime rank determines the size of the sequence itself. -/
theorem q104 {A : ℕ → ℕ} {C : ℝ} (hA : Tendsto A atTop atTop) (hC : 0 < C)
    (hRank : Tendsto (fun n => (Nat.primeCounting (A n) : ℝ) / n) atTop (𝓝 C)) :
    Tendsto (fun n => (A n : ℝ) / (n * Real.log n)) atTop (𝓝 C) := by
  have hx : Tendsto (fun n => (A n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hA
  have hlogx := Real.tendsto_log_atTop.comp hx
  have hscale : Tendsto (fun n => (A n : ℝ) / (n * Real.log (A n))) atTop (𝓝 C) := by
    have h := hRank.div (OMAPNT.tendsto_primeCounting_nat.comp hA) one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [(Nat.tendsto_primeCounting.comp hA).eventually_gt_atTop 0] with n hp
    have hp' : (Nat.primeCounting (A n) : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    change ((Nat.primeCounting (A n) : ℝ) / n) /
      ((Nat.primeCounting (A n) : ℝ) / ((A n : ℝ) / Real.log (A n))) = _
    rw [div_div_div_cancel_left' _ _ hp', div_div, mul_comm]
  have hsmall := (hscale.log hC.ne').div_atTop hlogx
  have hloglog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlogx
  have hn : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1
  have hlogs : Tendsto (fun n : ℕ => Real.log n / Real.log (A n)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hloglog).sub hsmall
    simp only [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hn, hx.eventually_gt_atTop 1] with n hn hx
    have hx₀ := (zero_lt_one.trans hx).ne'
    have hn₀ := (zero_lt_one.trans hn).ne'
    have hL := (Real.log_pos hx).ne'
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.log_div hx₀ (mul_ne_zero hn₀ hL), Real.log_mul hn₀ hL]
    field_simp [hL]
    ring
  have h := hscale.div hlogs one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hn, hx.eventually_gt_atTop 1] with n hn hx
  have hL := (Real.log_pos hx).ne'
  have hN := (Real.log_pos hn).ne'
  have hn₀ := (zero_lt_one.trans hn).ne'
  change (A n : ℝ) / (n * Real.log (A n)) / (Real.log n / Real.log (A n)) = _
  field_simp [hL, hN, hn₀]

/-- Successive terms of a sequence with positive asymptotic prime rank have ratio one. -/
theorem q105 {A : ℕ → ℕ} {C : ℝ} (hA : Tendsto A atTop atTop) (hC : 0 < C)
    (hRank : Tendsto (fun n => (Nat.primeCounting (A n) : ℝ) / n) atTop (𝓝 C)) :
    Tendsto (fun n => (A (n + 1) : ℝ) / A n) atTop (𝓝 1) := by
  have h := q104 hA hC hRank
  have hn : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1
  have hnlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.log n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.tendsto_log_nat_add_one_sub_log.div_atTop hnlog)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hn] with n hn
    dsimp only [Function.comp_apply]
    rw [sub_div, div_self (Real.log_pos hn).ne']
    ring
  have hlim := (((h.comp (tendsto_add_atTop_nat 1)).div h hC.ne').div
    (tendsto_natCast_div_add_atTop (1 : ℝ)) one_ne_zero).mul hlog
  simp only [div_self hC.ne', div_one, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hn, hA.eventually_gt_atTop 0] with n hn hx
  have hn₀ := (zero_lt_one.trans hn).ne'
  have hsucc : 1 < (n : ℝ) + 1 := by linarith
  have hs₀ := (zero_lt_one.trans hsucc).ne'
  have hL := (Real.log_pos hn).ne'
  have hS := (Real.log_pos hsucc).ne'
  have hx₀ : (A n : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  change (A (n + 1) : ℝ) / ((n + 1 : ℕ) * Real.log (n + 1 : ℕ)) /
    ((A n : ℝ) / (n * Real.log n)) / ((n : ℝ) / (n + 1)) *
    (Real.log ((n : ℝ) + 1) / Real.log n) = (A (n + 1) : ℝ) / A n
  push_cast
  field_simp [hn₀, hs₀, hL, hS, hx₀]

end q118

namespace q118

open Filter
open scoped Topology

/-- The ordinary primes indexed from one. -/
noncomputable def q106 (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

theorem q107 {n : ℕ} (hn : 1 ≤ n) :
    Nat.primeCounting (q106 n) = n := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) = n
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
  omega

theorem q108 : StrictMonoOn q106 (Set.Ici 1) := by
  intro a ha b _ hab
  change 1 ≤ a at ha
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  omega

theorem q109 : Tendsto q106 atTop atTop := by
  refine tendsto_atTop_atTop.mpr (fun b => ⟨b, ?_⟩)
  intro n hn
  have hp := Nat.add_two_le_nth_prime (n - 1)
  unfold q106
  omega

theorem q110 :
    Tendsto (fun n : ℕ => (Nat.primeCounting (q106 n) : ℝ) / n) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp [q107 hn, show n ≠ 0 by omega]

theorem q111 :
    Tendsto (fun n : ℕ => (n : ℝ) / Nat.primeCounting (q106 n)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp [q107 hn, show n ≠ 0 by omega]

end q118

namespace q118

open Filter OMA.S_oeis_a192822
open scoped Topology

/-- The one-indexed sequence of iterated Ramanujan primes at each q75.
Level zero enumerates all primes. At a positive q75 we take the least threshold. -/
noncomputable def q112 : ℕ → ℕ → ℕ
  | 0 => q106
  | j + 1 => thr (q75 j)

theorem q113 (j : ℕ) : Tendsto (q112 j) atTop atTop := by
  cases j with
  | zero => exact q109
  | succ j => exact q102 j

/-- The index of the nth q75-j Ramanujan prime among all primes is asymptotic to 2^j n. -/
theorem q114 (j : ℕ) :
    Tendsto (fun n : ℕ => (Nat.primeCounting (q112 j n) : ℝ) / n)
      atTop (𝓝 ((2 : ℝ) ^ j)) := by
  cases j with
  | zero => simpa only [q112, pow_zero] using q110
  | succ j => exact q103 j

/-- At every fixed q75 j, the nth term is asymptotic to 2^j n log n. -/
theorem q115 (j : ℕ) :
    Tendsto (fun n : ℕ => (q112 j n : ℝ) / ((n : ℝ) * Real.log n))
      atTop (𝓝 ((2 : ℝ) ^ j)) :=
  q104 (q113 j) (by positivity) (q114 j)

/-- Consecutive terms are asymptotically equal at every fixed q75 (Sondow, 2013). -/
theorem q116 (j : ℕ) :
    Tendsto (fun n : ℕ => (q112 j (n+1) : ℝ) / q112 j n)
      atTop (𝓝 1) :=
  q105 (q113 j) (by positivity) (q114 j)

/-- The eventual strict factor-two inequality from OEIS A225907. -/
theorem q117 (j : ℕ) :
    ∃ K : ℕ, ∀ n ≥ K, q112 j (n+1) < 2 * q112 j n := by
  apply eventually_atTop.mp
  have hlt := (tendsto_order.mp (q116 j)).2 2 (by norm_num)
  filter_upwards [hlt, (q113 j).eventually_gt_atTop 0] with n hn hpos
  have hp : (0 : ℝ) < q112 j n := by exact_mod_cast hpos
  exact_mod_cast (div_lt_iff₀ hp).mp hn

end q118

open Filter OMA.S_oeis_a192822 q118
open scoped Topology

/-- The rank of the fourth Ramanujan threshold is asymptotic to `16 * n`. -/
theorem q118.fourth_threshold_ratio :
    Tendsto (fun n : ℕ => (Nat.primeCounting (thr (IsValue R3) n) : ℝ) / n)
      atTop (𝓝 16) := by
  change Tendsto (fun n : ℕ => (Nat.primeCounting (sInf (Thresholds (q75 3) n)) : ℝ) / n)
    atTop (𝓝 16)
  simpa only [show (2 : ℝ) ^ (3 + 1) = 16 by norm_num] using q103 3

theorem OMA.solution : type_of% @OMA.S_oeis_a192822.main := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp fourth_threshold_ratio).2 22 (by norm_num))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn' : 0 < n := by omega
  refine ⟨thr (IsValue R3) n, (q101 3 hn').2.1, ?_⟩
  have hbound := (div_lt_iff₀ (by exact_mod_cast hn' : 0 < (n : ℝ))).mp (hN n (by omega))
  exact_mod_cast hbound
