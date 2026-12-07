import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H4
-- Credit: @longvvy

/-!
# Sampling, frozen-sieve replacement, and refinement for nonstructured cofactor points

We prove `OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4`.

Architecture:
1. Prime Number Theorem and uniform prime-bin count estimates (reused from `@carterleffen`'s
   proof of `...R1.H2.R1.H2.R1.H1`).
2. Mertens lower bound (`∏_{p ≤ x} (1 - 1/p) ≥ c₀ / log x`, adapted from `@ivillar`'s
   `Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1.H1`) and shifted Selberg upper sieve
   (adapted from `selberg_rough_Icc_upper`).
3. Gallagher's large sieve inequality for primes `u ∈ Uset` via elementary Sobolev/AM-GM
   integration and Parseval orthogonality.
4. CRT period factorization of frozen-sieve bad residues over `ZMod (M0 * ∏ u_i)`.
5. Frozen-sieve tail replacement, Jensen first-moment sampling of `m = 1400` distinct primes
   `u_1, ..., u_m ∈ Uset`, and pigeonhole refinement of `C` to extract `D ⊆ C` and `T`.
-/

section PrimeNumberTheorem

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace H4PrimeBinPNT

noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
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

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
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

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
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

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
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
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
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

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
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

noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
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

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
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

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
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

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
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
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith

  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)

  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring

  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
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
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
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
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring

  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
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

theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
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

theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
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

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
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

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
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
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring


end pnt
end H4PrimeBinPNT
end PrimeNumberTheorem

namespace Erdos687PrimeBin
open Filter Finset Real Topology
open scoped Classical

noncomputable def primeBin (R xi : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊

theorem mem_primeBin {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) (p : ℕ) :
    p ∈ primeBin R xi ↔ p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ (1+xi)*R := by
  have hb : 0 ≤ (1+xi)*R := by positivity
  constructor
  · intro hp
    obtain ⟨hpB,hpR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hup,hprime⟩ := Nat.mem_primesLE.mp hpB
    refine ⟨hprime,?_,(Nat.le_floor_iff hb).mp hup⟩
    by_contra! hlow
    exact hpR (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hR).mpr hlow,hprime⟩)
  · rintro ⟨hprime,hlo,hhi⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hb).mpr hhi,hprime⟩,?_⟩
    intro hpR
    exact (not_le_of_gt hlo) ((Nat.le_floor_iff hR).mp (Nat.mem_primesLE.mp hpR).1)

theorem primeBin_log_sum {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) :
    (∑ p ∈ primeBin R xi,Real.log p) = Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R := by
  have hsub : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊(1+xi)*R⌋₊ := by
    intro p hp
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by nlinarith)),hprime⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
  simpa only [primeBin] using (Finset.sum_sdiff_eq_sub (f := fun p : ℕ => Real.log p) hsub)

theorem primeBin_log_sum_upper {R xi : ℝ} (hR : 2 ≤ R) (hxi : 0 ≤ xi) (hxi1 : xi ≤ 1) :
    (∑ p ∈ primeBin R xi,Real.log p) ≤ (primeBin R xi).card*(2*Real.log R) := by
  have hR0 : 0 < R := by linarith
  have hupper : (1+xi)*R ≤ R^2 := by nlinarith
  have hb0 : 0 < (1+xi)*R := by positivity
  have hlog : Real.log ((1+xi)*R) ≤ 2*Real.log R := by
    have h := Real.log_le_log hb0 hupper
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  calc
    _ ≤ ∑ _p ∈ primeBin R xi,2*Real.log R := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime,_,hhi⟩ := (mem_primeBin hR0.le hxi p).mp hp
      exact (Real.log_le_log (by exact_mod_cast hprime.pos) hhi).trans hlog
    _ = _ := by simp

theorem primeBin_log_sum_lower {R xi : ℝ} (hR : 0 < R) (hxi : 0 ≤ xi) :
    (primeBin R xi).card*Real.log R ≤ ∑ p ∈ primeBin R xi,Real.log p := by
  calc
    _ = ∑ _p ∈ primeBin R xi,Real.log R := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log hR ((mem_primeBin hR.le hxi p).mp hp).2.1.le

theorem uniform_bin_theta_error {η : ℝ} (hη : 0<η) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ ∀ t : ℝ,η ≤ t → t ≤ 1 →
      |Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R| ≤ t*R/2 := by
  have hl := (Metric.tendsto_atTop.mp H4PrimeBinPNT.tendsto_theta_div) (η/8) (by positivity)
  obtain ⟨M,hM⟩ := hl
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (2:ℝ)] with R hm hR
  refine ⟨hR,?_⟩
  intro t ht ht1
  have hr : 0 < R := by linarith
  have ht0 := hη.le.trans ht
  have hge : R≤(1+t)*R := by nlinarith
  have hle : (1+t)*R≤2*R := by nlinarith
  have hbound (y : ℝ) (hy : R≤y) : |Chebyshev.theta y-y| ≤ η/8*y := by
    have h := (hM y (hm.trans hy)).le
    rw [Real.dist_eq] at h
    have hy0 := hr.trans_le hy
    rw [show Chebyshev.theta y/y-1=(Chebyshev.theta y-y)/y by field_simp] at h
    rw [abs_div,abs_of_pos hy0] at h
    simpa only [one_mul] using (div_le_iff₀ hy0).mp h
  have h := abs_sub (Chebyshev.theta ((1+t)*R) - (1+t)*R) (Chebyshev.theta R-R)
  rw [show Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R =
      (Chebyshev.theta ((1+t)*R)-(1+t)*R)-(Chebyshev.theta R-R) by ring]
  have hb := (hbound _ hge).trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have hlow := hbound _ le_rfl
  have hηR := mul_le_mul_of_nonneg_right ht hr.le
  linarith

theorem uniform_prime_bin_count {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ R : ℝ in atTop,2 ≤ R ∧ ∀ xi : ℝ,eta ≤ xi → xi ≤ 1 →
      xi*R/(4*Real.log R) ≤ (primeBin R xi).card ∧
      (primeBin R xi).card ≤ 2*xi*R/Real.log R := by
  filter_upwards [uniform_bin_theta_error heta] with R hR
  refine ⟨hR.1,?_⟩
  intro xi hxi hxi1
  have hxi0 := heta.le.trans hxi
  have hR0 : 0 < R := by linarith [hR.1]
  have hlog : 0 < Real.log R := Real.log_pos (by linarith [hR.1])
  have he := hR.2 xi hxi hxi1
  rw [← primeBin_log_sum hR0.le hxi0] at he
  have hlow := (abs_le.mp he).1
  have hhigh := (abs_le.mp he).2
  have hcountupper := primeBin_log_sum_upper hR.1 hxi0 hxi1
  have hcountlower := primeBin_log_sum_lower hR0 hxi0
  constructor
  · apply (div_le_iff₀ (show 0 < 4*Real.log R by positivity)).mpr
    nlinarith only [hlow,hcountupper]
  · apply (le_div_iff₀ hlog).mpr
    have hprod := mul_nonneg hxi0 hR0.le
    nlinarith only [hhigh,hcountlower,hprod]

end Erdos687PrimeBin

section MertensLower

open Real Finset Nat

namespace H4Mertens
lemma log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ m ∈ Ioc 0 n, Real.log m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [factorial_succ, cast_mul, log_mul (by positivity) (by positivity), ih,
      sum_Ioc_succ_top (by omega)]
    push_cast
    ring

lemma sum_floor_log_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      ≤ Real.log (n.factorial : ℝ) := by
  rw [log_factorial_eq]
  have key : ∀ m ∈ Ioc 0 n,
      ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p
        ≤ Real.log m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      simp only [mem_Ioc] at hm
      omega
    rw [← ArithmeticFunction.vonMangoldt_sum]
    calc ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p
        = ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m),
            ArithmeticFunction.vonMangoldt p := by
          apply sum_congr rfl
          intro p hp
          simp only [mem_filter, mem_range] at hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp.1.2]
      _ ≤ ∑ i ∈ m.divisors, ArithmeticFunction.vonMangoldt i := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [mem_filter, mem_range] at hp
            simp only [mem_divisors]
            exact ⟨hp.2, hm0⟩
          · intro i _ _
            exact ArithmeticFunction.vonMangoldt_nonneg
  calc ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      = ∑ m ∈ Ioc 0 n,
          ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p := by
        simp_rw [sum_filter (s := (range (n + 1)).filter Nat.Prime)]
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        rw [← sum_filter, sum_const, nsmul_eq_mul, Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ m ∈ Ioc 0 n, Real.log m := sum_le_sum key

lemma theta_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := by
  have h1 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (cast_nonneg n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at h1
  exact h1

lemma A_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
      ≤ Real.log n + Real.log 4 := by
  have h1 := sum_floor_log_le n
  have h2 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    have hle := factorial_le_pow n
    have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast factorial_pos n
    calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := by
          apply log_le_log hpos
          exact_mod_cast hle
      _ = n * Real.log n := by rw [Real.log_pow]
  have h3 := theta_le n
  have h4 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      ≤ ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p := by
    apply sum_le_sum
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    have hlog : 0 ≤ Real.log p := log_nonneg (by exact_mod_cast hp'.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
    have hdm := div_add_mod n p
    have hmod := mod_lt n hp'.pos
    have e1 : (n : ℝ) = p * (n / p : ℕ) + (n % p : ℕ) := by exact_mod_cast hdm.symm
    have e2 : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast hmod
    nlinarith
  have h5 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      = n * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
        - ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 : (n : ℝ) * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
      ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left h6 hn'

lemma filter_succ (n : ℕ) :
    (range (n + 1 + 1)).filter Nat.Prime
      = if (n + 1).Prime then insert (n + 1) ((range (n + 1)).filter Nat.Prime)
        else (range (n + 1)).filter Nat.Prime := by
  rw [range_add_one (n := n + 1), filter_insert]

lemma not_mem_filter (n : ℕ) : n + 1 ∉ (range (n + 1)).filter Nat.Prime := by
  simp

lemma step_bound (n : ℕ) (hn : 1 ≤ n) :
    -Real.log (1 - ((n + 1 : ℕ) : ℝ)⁻¹) - 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) - 1 / (n + 1 : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  have e : (1 : ℝ) - ((n : ℝ) + 1)⁻¹ = n / (n + 1) := by field_simp; ring
  rw [e, log_div hn'.ne' (by positivity)]
  have h := log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
  rw [log_div (by positivity) hn'.ne'] at h
  have e2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by
    field_simp
    ring
  rw [e2] at h
  linarith

lemma main_ind (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹)
      - (∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p) / Real.log n
      ≤ Real.log (Real.log n) - Real.log (Real.log 2) + Real.log 4 / Real.log 2
        - Real.log 4 / Real.log n + 1 - 1 / n := by
  induction n, hn using le_induction with
  | base =>
    have hP : (range (2 + 1)).filter Nat.Prime = {2} := by decide
    rw [hP, sum_singleton, sum_singleton]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log 2 < 1 := by
      have := log_two_lt_d9
      linarith
    push_cast
    have e1 : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [e1, log_inv]
    have e2 : Real.log 2 / 2 / Real.log 2 = 1 / 2 := by field_simp
    rw [e2]
    linarith
  | succ n hn ih =>
    set S := (range (n + 1)).filter Nat.Prime with hS
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hL : 0 < Real.log n := Real.log_pos hn1
    have hL' : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    have hLL : Real.log n < Real.log ((n : ℝ) + 1) := log_lt_log (by linarith) (by linarith)
    have hA := A_le n (by omega)
    have hA0 : 0 ≤ ∑ p ∈ S, Real.log p / p := by
      apply sum_nonneg
      intro p hp
      have hp' : p.Prime := (mem_filter.mp hp).2
      exact div_nonneg (log_nonneg (by exact_mod_cast hp'.one_lt.le)) (cast_nonneg p)
    -- the increment
    have hinc : ∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹)
        - (∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, Real.log p / p) / Real.log ((n : ℝ) + 1)
        ≤ ∑ p ∈ S, -Real.log (1 - (p : ℝ)⁻¹) - (∑ p ∈ S, Real.log p / p) / Real.log ((n : ℝ) + 1)
          + (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) := by
      rw [filter_succ]
      split_ifs with hpr
      · rw [sum_insert (not_mem_filter n), sum_insert (not_mem_filter n)]
        have hsb := step_bound n (by omega)
        have e : Real.log (((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) / Real.log ((n : ℝ) + 1)
            = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp
        rw [add_div, e]
        linarith
      · have : (0 : ℝ) ≤ 1 / (n : ℝ) - 1 / (n + 1 : ℝ) := by
          rw [div_sub_div _ _ (by positivity) (by positivity)]
          apply div_nonneg <;> nlinarith
        linarith
    -- the change of logarithm in the denominator
    have hden : (∑ p ∈ S, Real.log p / p) / Real.log n - (∑ p ∈ S, Real.log p / p) / Real.log ((n : ℝ) + 1)
        ≤ Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)
          + Real.log 4 / Real.log n - Real.log 4 / Real.log ((n : ℝ) + 1) := by
      have hd : 0 ≤ 1 / Real.log n - 1 / Real.log ((n : ℝ) + 1) := by
        rw [div_sub_div _ _ hL.ne' hL'.ne']
        apply div_nonneg <;> nlinarith
      have h1 : (∑ p ∈ S, Real.log p / p) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1))
          ≤ (Real.log n + Real.log 4) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hA hd
      have h2 : 1 - (Real.log ((n : ℝ) + 1) / Real.log n)⁻¹ ≤ Real.log (Real.log ((n : ℝ) + 1) / Real.log n) :=
        one_sub_inv_le_log_of_pos (by positivity)
      rw [log_div hL'.ne' hL.ne', inv_div] at h2
      have e3 : (Real.log n + Real.log 4) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1))
          = (1 - Real.log n / Real.log ((n : ℝ) + 1)) + (Real.log 4 / Real.log n - Real.log 4 / Real.log ((n : ℝ) + 1)) := by
        field_simp
      have e4 : (∑ p ∈ S, Real.log p / p) / Real.log n - (∑ p ∈ S, Real.log p / p) / Real.log ((n : ℝ) + 1)
          = (∑ p ∈ S, Real.log p / p) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by ring
      rw [e4]
      linarith
    push_cast
    linarith

theorem mertens_lower : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : ℕ, 2 ≤ x →
    c₀ / Real.log (x : ℝ) ≤
      ∏ p ∈ (range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ Real.log 4 := log_nonneg (by norm_num)
  refine ⟨exp (-(1 + Real.log 4 / Real.log 2
    + (-Real.log (Real.log 2) + Real.log 4 / Real.log 2 + 1))), exp_pos _, ?_⟩
  intro x hx
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hind := main_ind x hx
  have hA := A_le x (by omega)
  have hL2 : Real.log 2 ≤ Real.log x := log_le_log (by norm_num) (by exact_mod_cast hx)
  have hAdiv : (∑ p ∈ (range (x + 1)).filter Nat.Prime, Real.log p / p) / Real.log x
      ≤ 1 + Real.log 4 / Real.log 2 := by
    rw [div_le_iff₀ hL]
    have h1 : Real.log 4 ≤ Real.log 4 / Real.log 2 * Real.log x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      nlinarith
    nlinarith
  have h4 : 0 ≤ Real.log 4 / Real.log x := div_nonneg hK hL.le
  have h5 : 0 ≤ 1 / (x : ℝ) := by positivity
  have hG : ∑ p ∈ (range (x + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹)
      ≤ Real.log (Real.log x) + (1 + Real.log 4 / Real.log 2
        + (-Real.log (Real.log 2) + Real.log 4 / Real.log 2 + 1)) := by
    linarith
  have hfac_pos : ∀ p ∈ (range (x + 1)).filter Nat.Prime, (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have h2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  have hprod_pos : 0 < ∏ p ∈ (range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) :=
    prod_pos hfac_pos
  have hlogprod : Real.log (∏ p ∈ (range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))
      = -∑ p ∈ (range (x + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹) := by
    rw [log_prod (fun p hp => (hfac_pos p hp).ne'), sum_neg_distrib, neg_neg]
  rw [← log_le_log_iff (div_pos (exp_pos _) hL) hprod_pos, hlogprod,
    log_div (exp_pos _).ne' hL.ne', log_exp]
  linarith

end H4Mertens


end MertensLower


-- ============================================================================
-- Section 2: Shifted Selberg Upper Sieve
-- ============================================================================
section ShiftedSelberg

open Finset Real
open scoped Classical

namespace H4Selberg

private lemma log_le_harmonic {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ := by
  have hsucc : ∀ m : ℕ, 1 ≤ m → Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Icc 1 m, (k : ℝ)⁻¹ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Icc_self, sum_singleton, Nat.cast_one, inv_one, Nat.reduceAdd, Nat.cast_ofNat]
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k + 2 : ℕ)) hk1_pos)
        rw [Real.log_div (by positivity) hk1_pos.ne'] at h1
        have h2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp; ring
        linarith
      linarith
  have h1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ n + 1))
  exact h1.trans (hsucc n hn)

private lemma crt_finset_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℕ) :
    ∃ r : ℕ, ∀ n : ℕ, (∀ p ∈ S, n ≡ c p [MOD p]) ↔ n ≡ r [MOD ∏ p ∈ S, p] := by
  induction S using Finset.cons_induction with
  | empty =>
    refine ⟨0, fun n => ?_⟩
    simp [Nat.ModEq, Nat.mod_one]
  | cons q T hqT ih =>
    have hq : q.Prime := hS q (mem_cons_self q T)
    have hT : ∀ p ∈ T, p.Prime := fun p hp => hS p (mem_cons_of_mem hp)
    obtain ⟨rT, hrT⟩ := ih hT
    have hcop : Nat.Coprime q (∏ p ∈ T, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hq (hT p hp)).2 (fun heq => hqT (heq ▸ hp))
    let sol := Nat.chineseRemainder hcop (c q) rT
    refine ⟨sol.1, fun n => ?_⟩
    rw [Finset.prod_cons, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    constructor
    · intro h
      refine ⟨(h q (mem_cons_self q T)).trans sol.2.1.symm, ?_⟩
      exact ((hrT n).mp (fun p hp => h p (mem_cons_of_mem hp))).trans sol.2.2.symm
    · rintro ⟨hqn, hTn⟩ p hp
      rcases mem_cons.mp hp with rfl | hpT
      · exact hqn.trans sol.2.1
      · exact (hrT n).mpr (hTn.trans sol.2.2) p hpT

private lemma crt_squarefree_exists {m : ℕ} (hm : Squarefree m) (c : ℕ → ℕ) :
    ∃ r : ℕ, ∀ n : ℕ, (∀ p ∈ m.primeFactors, n ≡ c p [MOD p]) ↔ n ≡ r [MOD m] := by
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hm
  obtain ⟨r, hr⟩ := crt_finset_primes m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) c
  refine ⟨r, fun n => ?_⟩
  simpa only [hprod] using hr n

private lemma card_Icc_modEq_approx (M Y : ℕ) {m : ℕ} (hm_pos : 0 < m) (r : ℕ) :
    |(((Icc (M + 1) (M + Y)).filter fun n => n ≡ r [MOD m]).card : ℝ) - (Y : ℝ) / (m : ℝ)| ≤ 1 := by
  let shift := m - r % m
  have hshift_mod : ∀ n : ℕ, n ≡ r [MOD m] ↔ m ∣ (n + shift) := by
    intro n
    rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
    have hrm : r % m < m := Nat.mod_lt r hm_pos
    have hnm : n % m < m := Nat.mod_lt n hm_pos
    have h1 : (n + shift) % m = (n % m + shift) % m := by
      simp [Nat.add_mod]
    rw [h1]
    constructor
    · intro h
      rw [h]
      have : r % m + shift = m := by dsimp [shift]; omega
      rw [this, Nat.mod_self]
    · intro h
      have hlt : n % m + shift < 2 * m := by dsimp [shift]; omega
      have hpos : 0 < n % m + shift := by dsimp [shift]; omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
      have hk1 : k = 1 := by
        have : k * m = n % m + shift := by linarith
        nlinarith
      subst hk1
      dsimp [shift] at hk
      omega
  have hcard_eq : ((Icc (M + 1) (M + Y)).filter fun n => n ≡ r [MOD m]).card =
      ((Icc (M + shift + 1) (M + shift + Y)).filter fun t => m ∣ t).card := by
    refine Finset.card_nbij (fun n => n + shift) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hmod⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hnI
      show n + shift ∈ (Icc (M + shift + 1) (M + shift + Y)).filter _
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (hshift_mod n).mp hmod⟩
    · intro n₁ _ n₂ _ h; dsimp only at h; omega
    · intro t ht
      obtain ⟨htI, hdvd⟩ := mem_filter.mp ht
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp htI
      refine ⟨t - shift, mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩), by dsimp only; omega⟩
      exact (hshift_mod (t - shift)).mpr (by rwa [Nat.sub_add_cancel (by omega)])
  rw [hcard_eq]
  set M' := M + shift
  have hcard_m : ((Icc (M' + 1) (M' + Y)).filter fun n => m ∣ n).card =
      (M' + Y) / m - M' / m := by
    have himg : (Icc (M' + 1) (M' + Y)).filter (fun n => m ∣ n) =
        (Icc (M' / m + 1) ((M' + Y) / m)).image (fun q => m * q) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hn1, hn2⟩, ⟨q, rfl⟩⟩
        refine ⟨q, ⟨?_, ?_⟩, rfl⟩
        · by_contra hlt
          have hq_le : q ≤ M' / m := by omega
          have hmul : m * q ≤ m * (M' / m) := Nat.mul_le_mul_left m hq_le
          have hle_M : m * (M' / m) ≤ M' := Nat.mul_div_le M' m
          omega
        · exact (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [Nat.mul_comm]; exact hn2)
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        have hdm : m * (M' / m) + M' % m = M' := Nat.div_add_mod M' m
        have hrem : M' % m < m := Nat.mod_lt M' hm_pos
        have hlo : M' + 1 ≤ m * q := by
          have : m * (M' / m + 1) ≤ m * q := Nat.mul_le_mul_left m hq1
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        have hhi : m * q ≤ M' + Y := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hm_pos).mp hq2
        exact ⟨⟨hlo, hhi⟩, ⟨q, rfl⟩⟩
    rw [himg, Finset.card_image_of_injective _ (fun q₁ q₂ h => Nat.eq_of_mul_eq_mul_left hm_pos h),
      Nat.card_Icc]
    omega
  rw [hcard_m]
  have hle_div : M' / m ≤ (M' + Y) / m := Nat.div_le_div_right (Nat.le_add_right M' Y)
  rw [Nat.cast_sub hle_div]
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have h1 : ((M' + Y : ℕ) : ℝ) - (m : ℝ) < (m : ℝ) * (((M' + Y) / m : ℕ) : ℝ) := by
    have hnat : M' + Y < m * ((M' + Y) / m + 1) := by
      have hdm := Nat.div_add_mod (M' + Y) m
      have hrm := Nat.mod_lt (M' + Y) hm_pos
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hr : ((M' + Y : ℕ) : ℝ) < (m : ℝ) * ((((M' + Y) / m : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have h2 : (m : ℝ) * (((M' + Y) / m : ℕ) : ℝ) ≤ ((M' + Y : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_le (M' + Y) m
  have h3 : (M' : ℝ) - (m : ℝ) < (m : ℝ) * ((M' / m : ℕ) : ℝ) := by
    have hnat : M' < m * (M' / m + 1) := by
      have hdm := Nat.div_add_mod M' m
      have hrm := Nat.mod_lt M' hm_pos
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hr : (M' : ℝ) < (m : ℝ) * (((M' / m : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have h4 : (m : ℝ) * ((M' / m : ℕ) : ℝ) ≤ (M' : ℝ) := by
    exact_mod_cast Nat.mul_div_le M' m
  have hMY : ((M' + Y : ℕ) : ℝ) = (M' : ℝ) + (Y : ℝ) := by push_cast; rfl
  have hY_eq : (m : ℝ) * ((Y : ℝ) / (m : ℝ)) = (Y : ℝ) := mul_div_cancel₀ (Y : ℝ) hm_pos_r.ne'
  rw [abs_le]
  constructor
  · have hlo : (m : ℝ) * (-1) ≤
        (m : ℝ) * ((((M' + Y) / m : ℕ) : ℝ) - ((M' / m : ℕ) : ℝ) - (Y : ℝ) / (m : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left hlo hm_pos_r
  · have hhi : (m : ℝ) * ((((M' + Y) / m : ℕ) : ℝ) - ((M' / m : ℕ) : ℝ) - (Y : ℝ) / (m : ℝ)) ≤
        (m : ℝ) * 1 := by
      linarith
    exact le_of_mul_le_mul_left hhi hm_pos_r

private lemma smooth_recip_sum_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (z : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 z)
    (hsmooth : ∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) :
    ∑ n ∈ A, (n : ℝ)⁻¹ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  induction S using Finset.cons_induction generalizing A with
  | empty =>
    rw [Finset.prod_empty]
    have hA_sub : A ⊆ {1} := by
      intro n hn
      have hnI := mem_Icc.mp (hA hn)
      have hn1 : n = 1 := by
        by_contra hne
        exact Finset.notMem_empty _ (hsmooth n hn n.minFac (Nat.minFac_prime hne) (Nat.minFac_dvd n))
      exact mem_singleton.mpr hn1
    calc
      ∑ n ∈ A, (n : ℝ)⁻¹ ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hA_sub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | cons q T hqT ih =>
    have hq : q.Prime := hS q (mem_cons_self q T)
    have hT : ∀ p ∈ T, p.Prime := fun p hp => hS p (mem_cons_of_mem hp)
    let Ae : ℕ → Finset ℕ := fun e => A.filter (fun n => n.factorization q = e)
    have hpart : A = (range (z + 1)).biUnion Ae := by
      ext n
      simp only [Ae, mem_biUnion, mem_range, mem_filter]
      constructor
      · intro hn
        refine ⟨n.factorization q, ?_, hn, rfl⟩
        have hnI := mem_Icc.mp (hA hn)
        have hpow_le : q ^ (n.factorization q) ≤ n :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n q)
        have hlt_pow : n.factorization q < q ^ (n.factorization q) :=
          lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq.two_le _)
        omega
      · rintro ⟨_, _, hn, _⟩; exact hn
    have hpw : (range (z + 1) : Set ℕ).PairwiseDisjoint Ae := by
      intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn₁ hn₂
      exact hne ((mem_filter.mp hn₁).2.symm.trans (mem_filter.mp hn₂).2)
    have hsum_e : ∀ e ∈ range (z + 1),
        ∑ n ∈ Ae e, (n : ℝ)⁻¹ ≤ ((q : ℝ)⁻¹) ^ e * ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ := by
      intro e _
      let Be := (Ae e).image (fun n => n / q ^ e)
      have hBe_sub : Be ⊆ Icc 1 z := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have hnI := mem_Icc.mp (hA (mem_filter.mp hn).1)
        have hdvd : q ^ e ∣ n := (mem_filter.mp hn).2 ▸ Nat.ordProj_dvd n q
        have hmul : q ^ e * (n / q ^ e) = n := Nat.mul_div_cancel' hdvd
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega,
          (Nat.div_le_self n (q ^ e)).trans hnI.2⟩
      have hBe_smooth : ∀ m ∈ Be, ∀ p : ℕ, p.Prime → p ∣ m → p ∈ T := by
        intro m hm p hp hpm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have hnA := (mem_filter.mp hn).1
        have hnI := mem_Icc.mp (hA hnA)
        have hdvd : q ^ e ∣ n := (mem_filter.mp hn).2 ▸ Nat.ordProj_dvd n q
        have hmul : q ^ e * (n / q ^ e) = n := Nat.mul_div_cancel' hdvd
        have hpn : p ∣ n := dvd_trans hpm ⟨q ^ e, by rw [Nat.mul_comm]; exact hmul.symm⟩
        rcases mem_cons.mp (hsmooth n hnA p hp hpn) with hpq | hpT
        · exfalso
          rw [hpq] at hpm
          obtain ⟨k, hk⟩ := hpm
          have heq : n.factorization q = e := (mem_filter.mp hn).2
          have hpow1 : q ^ (e + 1) ∣ n := ⟨k, by rw [pow_succ, mul_assoc, ← hk, hmul]⟩
          have hle := (hq.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hpow1
          omega
        · exact hpT
      have hinj : Set.InjOn (fun n => n / q ^ e) (Ae e : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ hdiv
        dsimp only at hdiv
        have h1 : q ^ e ∣ n₁ := (mem_filter.mp (mem_coe.mp hn₁)).2 ▸ Nat.ordProj_dvd n₁ q
        have h2 : q ^ e ∣ n₂ := (mem_filter.mp (mem_coe.mp hn₂)).2 ▸ Nat.ordProj_dvd n₂ q
        calc
          n₁ = q ^ e * (n₁ / q ^ e) := (Nat.mul_div_cancel' h1).symm
          _ = q ^ e * (n₂ / q ^ e) := by rw [hdiv]
          _ = n₂ := Nat.mul_div_cancel' h2
      have hfactor : ∑ n ∈ Ae e, (n : ℝ)⁻¹ = ((q : ℝ)⁻¹) ^ e * ∑ m ∈ Be, (m : ℝ)⁻¹ := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hdvd : q ^ e ∣ n := (mem_filter.mp hn).2 ▸ Nat.ordProj_dvd n q
        have hmul : (n : ℝ) = ((q : ℝ) ^ e) * ((n / q ^ e : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
        rw [hmul, mul_inv, inv_pow]
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left (ih hT Be hBe_sub hBe_smooth) (by positivity)
    have hgeom : ∑ e ∈ range (z + 1), ((q : ℝ)⁻¹) ^ e ≤ (1 - (q : ℝ)⁻¹)⁻¹ := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      have hq_inv_le : (q : ℝ)⁻¹ ≤ 1 / 2 := by
        simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq2
      have h1_sub_pos : 0 < 1 - (q : ℝ)⁻¹ := by linarith
      rw [geom_sum_eq (by linarith)]
      have hpow_nn : (0 : ℝ) ≤ ((q : ℝ)⁻¹) ^ (z + 1) := by positivity
      have heq : (((q : ℝ)⁻¹) ^ (z + 1) - 1) / ((q : ℝ)⁻¹ - 1) =
          (1 - ((q : ℝ)⁻¹) ^ (z + 1)) / (1 - (q : ℝ)⁻¹) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [heq, inv_eq_one_div (1 - (q : ℝ)⁻¹)]
      exact div_le_div_of_nonneg_right (by linarith) h1_sub_pos.le
    have hT_nn : 0 ≤ ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hT p hp).two_le
      have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    calc
      ∑ n ∈ A, (n : ℝ)⁻¹ = ∑ e ∈ range (z + 1), ∑ n ∈ Ae e, (n : ℝ)⁻¹ := by
        conv_lhs => rw [hpart]; exact Finset.sum_biUnion hpw
      _ ≤ ∑ e ∈ range (z + 1), ((q : ℝ)⁻¹) ^ e * ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ := Finset.sum_le_sum hsum_e
      _ = (∑ e ∈ range (z + 1), ((q : ℝ)⁻¹) ^ e) * ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - (q : ℝ)⁻¹)⁻¹ * ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ := mul_le_mul_of_nonneg_right hgeom hT_nn
      _ = ∏ p ∈ cons q T hqT, (1 - (p : ℝ)⁻¹)⁻¹ := by rw [Finset.prod_cons]

private lemma squarefree_divisors_moebius_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∀ m ∈ (∏ p ∈ P, p).divisors,
      (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 ∧
      (∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : ℝ) = if m = 1 then 1 else 0) ∧
      ((m : ℝ)⁻¹ * (∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) = (Nat.totient m : ℝ)⁻¹) := by
  induction P using Finset.cons_induction with
  | empty =>
    intro m hm
    simp only [Finset.prod_empty, Nat.divisors_one, mem_singleton] at hm
    subst hm
    simp
  | cons q T hqT ih =>
    have hq : q.Prime := hP q (mem_cons_self q T)
    have hT : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_cons_of_mem hp)
    let QT := ∏ p ∈ T, p
    have hQT_pos : 0 < QT := Finset.prod_pos fun p hp => (hT p hp).pos
    have hcop_qQT : Nat.Coprime q QT :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hq (hT p hp)).2 (fun heq => hqT (heq ▸ hp))
    intro m hm
    rw [Finset.prod_cons] at hm
    have hdiv_m := (Nat.mem_divisors.mp hm).1
    by_cases hqm : q ∣ m
    · obtain ⟨d, rfl⟩ := hqm
      have hd_dvd : d ∣ QT := (Nat.mul_dvd_mul_iff_left hq.pos).mp hdiv_m
      have hd_mem : d ∈ QT.divisors := Nat.mem_divisors.mpr ⟨hd_dvd, hQT_pos.ne'⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hQT_pos
      have hcop_qd : Nat.Coprime q d := hcop_qQT.coprime_dvd_right hd_dvd
      obtain ⟨ih_sq, ih_sum, ih_tot⟩ := ih hT d hd_mem
      refine ⟨?_, ?_, ?_⟩
      · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_qd,
          ArithmeticFunction.moebius_apply_prime hq]
        push_cast
        nlinarith [ih_sq]
      · have hqm_ne1 : q * d ≠ 1 := by
          have := hq.two_le
          nlinarith
        rw [if_neg hqm_ne1]
        have hdiv_qd : (q * d).divisors = d.divisors ∪ d.divisors.image (fun j => q * j) := by
          ext j
          simp only [Nat.mem_divisors, mem_union, mem_image]
          have hqd0 : q * d ≠ 0 := Nat.mul_ne_zero hq.ne_zero hd_pos.ne'
          constructor
          · rintro ⟨hjd, _⟩
            by_cases hqj : q ∣ j
            · obtain ⟨j', rfl⟩ := hqj
              exact Or.inr ⟨j', ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp hjd, hd_pos.ne'⟩, rfl⟩
            · exact Or.inl ⟨((hq.coprime_iff_not_dvd).mpr hqj).symm.dvd_of_dvd_mul_left hjd, hd_pos.ne'⟩
          · rintro (⟨hjd, _⟩ | ⟨j', ⟨hj'd, _⟩, rfl⟩)
            · exact ⟨dvd_mul_of_dvd_right hjd q, hqd0⟩
            · exact ⟨Nat.mul_dvd_mul_left q hj'd, hqd0⟩
        have hdisj_qd : Disjoint d.divisors (d.divisors.image (fun j => q * j)) := by
          rw [Finset.disjoint_left]
          intro j hjd hjim
          obtain ⟨j', _, rfl⟩ := mem_image.mp hjim
          have hqd_dvd : q ∣ d := dvd_trans (dvd_mul_right q j') (Nat.mem_divisors.mp hjd).1
          exact hq.not_dvd_one (hcop_qd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqd_dvd)
        rw [hdiv_qd, Finset.sum_union hdisj_qd,
          Finset.sum_image (fun j₁ _ j₂ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)]
        have hneg_sum : ∑ j ∈ d.divisors, (ArithmeticFunction.moebius (q * j) : ℝ) =
            -(∑ j ∈ d.divisors, (ArithmeticFunction.moebius j : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hcop_qj : Nat.Coprime q j := hcop_qd.coprime_dvd_right (Nat.mem_divisors.mp hj).1
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_qj,
            ArithmeticFunction.moebius_apply_prime hq]
          push_cast
          ring
        rw [hneg_sum]
        ring
      · have hpf_eq : (q * d).primeFactors = insert q d.primeFactors := by
          rw [Nat.primeFactors_mul hq.ne_zero hd_pos.ne', hq.primeFactors, Finset.singleton_union]
        have hq_not_pf : q ∉ d.primeFactors := by
          intro hmem
          have hqd_dvd : q ∣ d := Nat.dvd_of_mem_primeFactors hmem
          exact hq.not_dvd_one (hcop_qd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqd_dvd)
        rw [hpf_eq, Finset.prod_insert hq_not_pf, Nat.totient_mul hcop_qd, Nat.totient_prime hq]
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
        have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub hq.one_le, Nat.cast_one]
        have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
          linarith
        have hq_fac : (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹)⁻¹ = (((q - 1 : ℕ) : ℝ))⁻¹ := by
          rw [hq_sub]
          field_simp
        calc
          ((q * d : ℕ) : ℝ)⁻¹ * ((1 - (q : ℝ)⁻¹)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹)
              = ((q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹)⁻¹) *
                  ((d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) := by
                push_cast; ring
          _ = (((q - 1 : ℕ) : ℝ))⁻¹ * (Nat.totient d : ℝ)⁻¹ := by rw [hq_fac, ih_tot]
          _ = (((q - 1) * Nat.totient d : ℕ) : ℝ)⁻¹ := by push_cast; ring
    · have hd_dvd : m ∣ QT :=
        ((hq.coprime_iff_not_dvd).mpr hqm).symm.dvd_of_dvd_mul_left hdiv_m
      exact ih hT m (Nat.mem_divisors.mpr ⟨hd_dvd, hQT_pos.ne'⟩)



lemma selberg_shifted_Icc_upper {z : ℕ} (hz : 2 ≤ z) (M Y : ℕ) (c : ℕ → ℕ) :
    (((Icc (M + 1) (M + Y)).filter fun n => ∀ p ≤ z, p.Prime → ¬ (n ≡ c p [MOD p])).card : ℝ) ≤
      (Y : ℝ) / Real.log (z : ℝ) + 4 * (z : ℝ) ^ 6 := by
  let Pz := (range (z + 1)).filter Nat.Prime
  have hPz : ∀ p ∈ Pz, p.Prime := fun _ hp => (mem_filter.mp hp).2
  let Qz := ∏ p ∈ Pz, p
  have hQz_pos : 0 < Qz := Finset.prod_pos fun p hp => (hPz p hp).pos
  have hsqf := squarefree_divisors_moebius_sum hPz
  let Tz := Qz.divisors.filter (fun d => d ≤ z)
  have h1_Tz : 1 ∈ Tz := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd Qz, hQz_pos.ne'⟩, by omega⟩
  -- Step 1: Lower-bound `J = ∑_{k ∈ Tz} 1 / φ(k) ≥ log z`.
  let J : ℝ := ∑ k ∈ Tz, (Nat.totient k : ℝ)⁻¹
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hJ_ge_log : Real.log (z : ℝ) ≤ J := by
    let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
    have hrad_mem : ∀ n ∈ Icc 1 z, rad n ∈ Tz := by
      intro n hn
      have hnI := mem_Icc.mp hn
      have hpf_sub : n.primeFactors ⊆ Pz := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpn := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpp⟩
      have hdvd_Qz : rad n ∣ Qz := Finset.prod_dvd_prod_of_subset _ _ _ hpf_sub
      have hdvd_n : rad n ∣ n := Nat.prod_primeFactors_dvd n
      have hle_z : rad n ≤ z := (Nat.le_of_dvd (by omega) hdvd_n).trans hnI.2
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_Qz, hQz_pos.ne'⟩, hle_z⟩
    have hpart_z : Icc 1 z = Tz.biUnion (fun k => (Icc 1 z).filter (fun n => rad n = k)) := by
      ext n
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro hn; exact ⟨rad n, hrad_mem n hn, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩; exact hn
    have hpw_z : (Tz : Set ℕ).PairwiseDisjoint (fun k => (Icc 1 z).filter (fun n => rad n = k)) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hfiber : ∀ k ∈ Tz,
        ∑ n ∈ (Icc 1 z).filter (fun n => rad n = k), (n : ℝ)⁻¹ ≤ (Nat.totient k : ℝ)⁻¹ := by
      intro k hk
      have hkQz : k ∈ Qz.divisors := (mem_filter.mp hk).1
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hkQz).1 hQz_pos
      let Ak := ((Icc 1 z).filter (fun n => rad n = k)).image (fun n => n / k)
      have hAk_sub : Ak ⊆ Icc 1 z := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have hnI := mem_Icc.mp (mem_filter.mp hn).1
        have hdvd_kn : k ∣ n := (mem_filter.mp hn).2 ▸ Nat.prod_primeFactors_dvd n
        have hmul : k * (n / k) = n := Nat.mul_div_cancel' hdvd_kn
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega,
          (Nat.div_le_self n k).trans hnI.2⟩
      have hAk_smooth : ∀ m ∈ Ak, ∀ p : ℕ, p.Prime → p ∣ m → p ∈ k.primeFactors := by
        intro m hm p hp hpm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have hnI := mem_Icc.mp (mem_filter.mp hn).1
        have hrad_eq : rad n = k := (mem_filter.mp hn).2
        have hdvd_kn : k ∣ n := hrad_eq ▸ Nat.prod_primeFactors_dvd n
        have hpn : p ∣ n := dvd_trans hpm ⟨k, by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' hdvd_kn).symm⟩
        have hpk : p ∣ k := hrad_eq ▸ Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)
        exact Nat.mem_primeFactors.mpr ⟨hp, hpk, hk_pos.ne'⟩
      have hinj_k : Set.InjOn (fun n => n / k) (((Icc 1 z).filter (fun n => rad n = k)) : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ hdiv
        dsimp only at hdiv
        have hd1 : k ∣ n₁ := (mem_filter.mp (mem_coe.mp hn₁)).2 ▸ Nat.prod_primeFactors_dvd n₁
        have hd2 : k ∣ n₂ := (mem_filter.mp (mem_coe.mp hn₂)).2 ▸ Nat.prod_primeFactors_dvd n₂
        calc
          n₁ = k * (n₁ / k) := (Nat.mul_div_cancel' hd1).symm
          _ = k * (n₂ / k) := by rw [hdiv]
          _ = n₂ := Nat.mul_div_cancel' hd2
      have hfac_k : ∑ n ∈ (Icc 1 z).filter (fun n => rad n = k), (n : ℝ)⁻¹ =
          (k : ℝ)⁻¹ * ∑ m ∈ Ak, (m : ℝ)⁻¹ := by
        rw [Finset.sum_image hinj_k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hdvd_kn : k ∣ n := (mem_filter.mp hn).2 ▸ Nat.prod_primeFactors_dvd n
        have hmul : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd_kn).symm
        rw [hmul, mul_inv]
      rw [hfac_k]
      have hsm := smooth_recip_sum_le k.primeFactors
        (fun _ hp => Nat.prime_of_mem_primeFactors hp) z Ak hAk_sub hAk_smooth
      exact (mul_le_mul_of_nonneg_left hsm (by positivity)).trans_eq (hsqf k hkQz).2.2
    calc
      Real.log (z : ℝ) ≤ ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ :=
        log_le_harmonic (by omega)
      _ = ∑ k ∈ Tz, ∑ n ∈ (Icc 1 z).filter (fun n => rad n = k), (n : ℝ)⁻¹ := by
        conv_lhs => rw [hpart_z]; exact Finset.sum_biUnion hpw_z
      _ ≤ ∑ k ∈ Tz, (Nat.totient k : ℝ)⁻¹ := Finset.sum_le_sum hfiber
  have hJ_pos : 0 < J := lt_of_lt_of_le hlogz_pos hJ_ge_log
  -- Step 2: Define Selberg weights `lam d` on `Tz` and verify `lam 1 = 1` and Möbius inversion.
  let lam : ℕ → ℝ := fun d =>
    ((d : ℝ) / J) * ∑ k ∈ Tz.filter (fun k => d ∣ k),
      ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
        (Nat.totient k : ℝ)
  have hlam1 : lam 1 = 1 := by
    dsimp [lam]
    have hf1 : Tz.filter (fun k => 1 ∣ k) = Tz := by
      ext k; simp
    rw [hf1]
    have hsq1 : ∀ k ∈ Tz,
        ((ArithmeticFunction.moebius (k / 1) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
          (Nat.totient k : ℝ) = (Nat.totient k : ℝ)⁻¹ := by
      intro k hk
      rw [Nat.div_one, ← sq, (hsqf k (mem_filter.mp hk).1).1, one_div]
    rw [Finset.sum_congr rfl hsq1, Nat.cast_one, one_div, inv_mul_cancel₀ hJ_pos.ne']
  have hmob_inv : ∀ k₀ ∈ Tz,
      ∑ d ∈ Tz.filter (fun d => k₀ ∣ d), lam d / (d : ℝ) =
        (ArithmeticFunction.moebius k₀ : ℝ) / (J * (Nat.totient k₀ : ℝ)) := by
    intro k₀ hk₀
    have hexp_d : ∀ d ∈ Tz.filter (fun d => k₀ ∣ d),
        lam d / (d : ℝ) = J⁻¹ * ∑ k ∈ Tz.filter (fun k => d ∣ k),
          ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
            (Nat.totient k : ℝ) := by
      intro d hd
      have hd_pos : 0 < d :=
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hd).1).1).1 hQz_pos
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      dsimp [lam]
      field_simp
    rw [Finset.sum_congr rfl hexp_d, ← Finset.mul_sum]
    -- Rewrite double sum over `(d, k)` with `k₀ ∣ d ∣ k` as sum over `k` then `j = k / d ∈ (k / k₀).divisors`.
    have hswap :
        (∑ d ∈ Tz.filter (fun d => k₀ ∣ d),
          ∑ k ∈ Tz.filter (fun k => d ∣ k),
            ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
              (Nat.totient k : ℝ)) =
        ∑ k ∈ Tz.filter (fun k => k₀ ∣ k),
          ((ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ)) *
            ∑ d ∈ Tz.filter (fun d => k₀ ∣ d ∧ d ∣ k),
              (ArithmeticFunction.moebius (k / d) : ℝ) := by
      trans (∑ d ∈ Tz.filter (fun d => k₀ ∣ d),
        ∑ k ∈ Tz.filter (fun k => k₀ ∣ k),
          if d ∣ k then
            ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
              (Nat.totient k : ℝ)
          else 0)
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp only [mem_filter]
        have hk₀d := (mem_filter.mp hd).2
        exact ⟨fun ⟨hkT, hdk⟩ => ⟨⟨hkT, dvd_trans hk₀d hdk⟩, hdk⟩,
          fun ⟨⟨hkT, _⟩, hdk⟩ => ⟨hkT, hdk⟩⟩
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hf_eq : (Tz.filter (fun d => k₀ ∣ d)).filter (fun d => d ∣ k) =
            Tz.filter (fun d => k₀ ∣ d ∧ d ∣ k) := by
          ext d; simp only [mem_filter]; tauto
        rw [hf_eq]
        refine Finset.sum_congr rfl fun d _ => by ring
    rw [hswap]
    have hinner_k : ∀ k ∈ Tz.filter (fun k => k₀ ∣ k),
        ((ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ)) *
          (∑ d ∈ Tz.filter (fun d => k₀ ∣ d ∧ d ∣ k),
            (ArithmeticFunction.moebius (k / d) : ℝ)) =
        if k = k₀ then (ArithmeticFunction.moebius k₀ : ℝ) / (Nat.totient k₀ : ℝ) else 0 := by
      intro k hk
      have hkTz : k ∈ Tz := (mem_filter.mp hk).1
      have hkQz : k ∈ Qz.divisors := (mem_filter.mp hkTz).1
      have hk_le_z : k ≤ z := (mem_filter.mp hkTz).2
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hkQz).1 hQz_pos
      have hk₀k : k₀ ∣ k := (mem_filter.mp hk).2
      have hk₀_pos : 0 < k₀ := Nat.pos_of_dvd_of_pos hk₀k hk_pos
      let m := k / k₀
      have hkm : k₀ * m = k := Nat.mul_div_cancel' hk₀k
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hkm; omega
      have hm_mem_Qz : m ∈ Qz.divisors :=
        Nat.mem_divisors.mpr ⟨dvd_trans ⟨k₀, by rw [Nat.mul_comm]; exact hkm.symm⟩ (Nat.mem_divisors.mp hkQz).1,
          hQz_pos.ne'⟩
      have hbij_j :
          (∑ d ∈ Tz.filter (fun d => k₀ ∣ d ∧ d ∣ k), (ArithmeticFunction.moebius (k / d) : ℝ)) =
          ∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : ℝ) := by
        refine Finset.sum_nbij (fun d => k / d) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro d hd
          obtain ⟨_, hk₀d, hdk⟩ := mem_filter.mp hd
          obtain ⟨a, rfl⟩ := hk₀d
          have hak : k₀ * a ∣ k₀ * m := hkm ▸ hdk
          have ham : a ∣ m := (Nat.mul_dvd_mul_iff_left hk₀_pos).mp hak
          have hdiv_eq : k / (k₀ * a) = m / a := by
            rw [← hkm, Nat.mul_div_mul_left _ _ hk₀_pos]
          rw [hdiv_eq]
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd ham, hm_pos.ne'⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          dsimp only at heq
          have h1 : d₁ ∣ k := (mem_filter.mp hd₁).2.2
          have h2 : d₂ ∣ k := (mem_filter.mp hd₂).2.2
          have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos h1 hk_pos
          have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos h2 hk_pos
          have hm1 : d₁ * (k / d₁) = k := Nat.mul_div_cancel' h1
          have hm2 : d₂ * (k / d₂) = k := Nat.mul_div_cancel' h2
          have hqd_pos : 0 < k / d₂ :=
            Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm2; omega
          rw [heq] at hm1
          exact Nat.eq_of_mul_eq_mul_right hqd_pos (hm1.trans hm2.symm)
        · intro j hj
          have hjm : j ∣ m := (Nat.mem_divisors.mp hj).1
          have hj_pos : 0 < j := Nat.pos_of_dvd_of_pos hjm hm_pos
          let d := k₀ * (m / j)
          have hmj : j * (m / j) = m := Nat.mul_div_cancel' hjm
          have hdj : d * j = k := by
            dsimp [d]
            calc
              k₀ * (m / j) * j = k₀ * (j * (m / j)) := by ring
              _ = k₀ * m := by rw [hmj]
              _ = k := hkm
          have hdk : d ∣ k := ⟨j, hdj.symm⟩
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk hk_pos
          have hdTz : d ∈ Tz := mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_trans hdk (Nat.mem_divisors.mp hkQz).1, hQz_pos.ne'⟩,
              (Nat.le_of_dvd hk_pos hdk).trans hk_le_z⟩
          refine ⟨d, mem_coe.mpr (mem_filter.mpr ⟨hdTz, ⟨m / j, rfl⟩, hdk⟩), ?_⟩
          dsimp only
          rw [← hdj, Nat.mul_div_cancel_left j hd_pos]
      rw [hbij_j, (hsqf m hm_mem_Qz).2.1]
      by_cases hkeq : k = k₀
      · subst hkeq
        have hm1 : m = 1 := Nat.div_self hk₀_pos
        rw [if_pos hm1, if_pos rfl, mul_one]
      · have hm_ne1 : m ≠ 1 := fun hm1 => by
          rw [hm1, mul_one] at hkm
          exact hkeq hkm.symm
        rw [if_neg hm_ne1, if_neg hkeq, mul_zero]
    rw [Finset.sum_congr rfl hinner_k, Finset.sum_ite_eq' (Tz.filter (fun k => k₀ ∣ k)) k₀,
      if_pos (mem_filter.mpr ⟨hk₀, dvd_rfl⟩)]
    ring
  -- Step 3: Upper-bound the shifted rough count by the Selberg quadratic sum over `Icc (M + 1) (M + Y)`.
  let hits : ℕ → ℕ → Prop := fun d n => ∀ p ∈ d.primeFactors, n ≡ c p [MOD p]
  have hpointwise : ∀ n ∈ Icc (M + 1) (M + Y),
      (if ∀ p ≤ z, p.Prime → ¬ (n ≡ c p [MOD p]) then (1 : ℝ) else 0) ≤
        (∑ d ∈ Tz.filter (fun d => hits d n), lam d) ^ 2 := by
    intro n _
    by_cases hrough : ∀ p ≤ z, p.Prime → ¬ (n ≡ c p [MOD p])
    · rw [if_pos hrough]
      have hf_eq1 : Tz.filter (fun d => hits d n) = {1} := by
        ext d
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hdTz, hdn⟩
          by_contra hd_ne1
          have hmp : d.minFac.Prime := Nat.minFac_prime hd_ne1
          have hmd : d.minFac ∣ d := Nat.minFac_dvd d
          have hd_pos : 0 < d :=
            Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hdTz).1).1 hQz_pos
          have hm_le_z : d.minFac ≤ z := (Nat.le_of_dvd hd_pos hmd).trans (mem_filter.mp hdTz).2
          have hmem_pf : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hmp, hmd, hd_pos.ne'⟩
          exact hrough d.minFac hm_le_z hmp (hdn d.minFac hmem_pf)
        · rintro rfl
          exact ⟨h1_Tz, fun p hp => by simp at hp⟩
      rw [hf_eq1, Finset.sum_singleton, hlam1]
      norm_num
    · rw [if_neg hrough]
      exact sq_nonneg _
  have hsum_ind :
      (((Icc (M + 1) (M + Y)).filter fun n => ∀ p ≤ z, p.Prime → ¬ (n ≡ c p [MOD p])).card : ℝ) ≤
        ∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
          lam d₁ * lam d₂ * (((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ) := by
    have hcard_eq :
        (((Icc (M + 1) (M + Y)).filter fun n => ∀ p ≤ z, p.Prime → ¬ (n ≡ c p [MOD p])).card : ℝ) =
        ∑ n ∈ Icc (M + 1) (M + Y), if ∀ p ≤ z, p.Prime → ¬ (n ≡ c p [MOD p]) then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    rw [hcard_eq]
    refine (Finset.sum_le_sum hpointwise).trans_eq ?_
    have hsum_flt : ∀ (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ),
        ∑ x ∈ s.filter p, f x = ∑ x ∈ s, if p x then f x else 0 := by
      intro s p _ f; rw [Finset.sum_filter]
    have hexp_sq : ∀ n ∈ Icc (M + 1) (M + Y),
        (∑ d ∈ Tz.filter (fun d => hits d n), lam d) ^ 2 =
        ∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
          if hits (Nat.lcm d₁ d₂) n then lam d₁ * lam d₂ else 0 := by
      intro n _
      rw [sq, hsum_flt Tz (fun d => hits d n), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
      have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1 hQz_pos
      have hd2_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1 hQz_pos
      have hiff : hits (Nat.lcm d₁ d₂) n ↔ hits d₁ n ∧ hits d₂ n := by
        constructor
        · intro h
          refine ⟨fun p hp => h p ?_, fun p hp => h p ?_⟩
          · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
              dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_lcm_left d₁ d₂),
              Nat.lcm_ne_zero hd1_pos.ne' hd2_pos.ne'⟩
          · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
              dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_lcm_right d₁ d₂),
              Nat.lcm_ne_zero hd1_pos.ne' hd2_pos.ne'⟩
        · rintro ⟨h1, h2⟩ p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd := Nat.dvd_of_mem_primeFactors hp
          have hpmul : p ∣ d₁ * d₂ := dvd_trans hpd (Nat.lcm_dvd_mul d₁ d₂)
          rcases hpp.dvd_mul.mp hpmul with hp1 | hp2
          · exact h1 p (Nat.mem_primeFactors.mpr ⟨hpp, hp1, hd1_pos.ne'⟩)
          · exact h2 p (Nat.mem_primeFactors.mpr ⟨hpp, hp2, hd2_pos.ne'⟩)
      by_cases h1 : hits d₁ n <;> by_cases h2 : hits d₂ n
      · rw [if_pos h1, if_pos h2, if_pos (hiff.mpr ⟨h1, h2⟩)]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mp h).2), mul_zero]
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.mp h).1), zero_mul]
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.mp h).1), zero_mul]
    rw [Finset.sum_congr rfl hexp_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← hsum_flt (Icc (M + 1) (M + Y)) (fun n => hits (Nat.lcm d₁ d₂) n) (fun _ => lam d₁ * lam d₂),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 4: Approximate `card {n ∈ Icc (M+1) (M+Y) | hits m n}` by `Y / m` with error `≤ 1` via CRT.
  have hmult_approx : ∀ m : ℕ, m ∣ Qz →
      |(((Icc (M + 1) (M + Y)).filter fun n => hits m n).card : ℝ) - (Y : ℝ) / (m : ℝ)| ≤ 1 := by
    intro m hmQz
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmQz hQz_pos
    have hsqf_m : Squarefree m := by
      have hsqf_Qz : Squarefree Qz := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have h1 : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → ¬ (p * p ∣ ∏ q ∈ S, q) := by
          intro S hS
          induction S using Finset.cons_induction with
          | empty =>
            rw [Finset.prod_empty]
            intro hd
            have := Nat.le_of_dvd (by omega) hd
            have := hp.two_le
            nlinarith
          | cons q T hqT ih =>
            rw [Finset.prod_cons]
            have hq : q.Prime := hS q (mem_cons_self q T)
            have hT : ∀ r ∈ T, r.Prime := fun r hr => hS r (mem_cons_of_mem hr)
            intro hd
            by_cases hpq : p = q
            · subst hpq
              have hpd : p ∣ ∏ r ∈ T, r := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
              obtain ⟨r, hrT, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
              have : p = r := (Nat.prime_dvd_prime_iff_eq hp (hT r hrT)).mp hpr
              exact hqT (this ▸ hrT)
            · have hcop : Nat.Coprime (p * p) q :=
                ((Nat.coprime_primes hp hq).2 hpq).mul_left ((Nat.coprime_primes hp hq).2 hpq)
              exact ih hT (hcop.dvd_of_dvd_mul_left hd)
        exact h1 Pz hPz hp2
      exact hsqf_Qz.squarefree_of_dvd hmQz
    obtain ⟨r, hr⟩ := crt_squarefree_exists hsqf_m c
    have hfilt_eq : (Icc (M + 1) (M + Y)).filter (fun n => hits m n) =
        (Icc (M + 1) (M + Y)).filter (fun n => n ≡ r [MOD m]) := by
      ext n
      simp only [mem_filter]
      exact ⟨fun ⟨hn, hh⟩ => ⟨hn, (hr n).mp hh⟩, fun ⟨hn, hmod⟩ => ⟨hn, (hr n).mpr hmod⟩⟩
    rw [hfilt_eq]
    exact card_Icc_modEq_approx M Y hm_pos r
  -- Step 5: Diagonalize the main quadratic form `∑_{d₁, d₂} lam d₁ * lam d₂ / lcm d₁ d₂ = 1 / J`.
  have hquad_eq :
      (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz, lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
      (Y : ℝ) / J := by
    have hlcm_gcd : ∀ d₁ ∈ Tz, ∀ d₂ ∈ Tz,
        lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) =
        (Y : ℝ) * ∑ k ∈ Tz,
          if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))
          else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1 hQz_pos
      have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1 hQz_pos
      have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
      have hl_pos : 0 < Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁_pos.ne' hd₂_pos.ne')
      have hmul_gl : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      have htot_sum : (Nat.gcd d₁ d₂ : ℝ) =
          ∑ k ∈ Tz, if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) else 0 := by
        have h1 : (Nat.gcd d₁ d₂ : ℝ) = ∑ k ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient k : ℝ) := by
          exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
        rw [h1, ← Finset.sum_filter]
        congr 1
        ext k
        simp only [Tz, mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨hkg, _⟩
          have hkd₁ : k ∣ d₁ := dvd_trans hkg (Nat.gcd_dvd_left d₁ d₂)
          have hkd₂ : k ∣ d₂ := dvd_trans hkg (Nat.gcd_dvd_right d₁ d₂)
          exact ⟨⟨⟨dvd_trans hkd₁ (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1, hQz_pos.ne'⟩,
            (Nat.le_of_dvd hd₁_pos hkd₁).trans (mem_filter.mp hd₁).2⟩, hkd₁, hkd₂⟩
        · rintro ⟨_, hkd₁, hkd₂⟩
          exact ⟨Nat.dvd_gcd hkd₁ hkd₂, hg_pos.ne'⟩
      have hdiv_lcm : (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
          (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
        have hd1_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hd₁_pos.ne'
        have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hd₂_pos.ne'
        have hl_ne : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by exact_mod_cast hl_pos.ne'
        field_simp
        linarith [hmul_gl]
      calc
        lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
            = (Y : ℝ) * (lam d₁ * lam d₂ * ((1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) := by ring
        _ = (Y : ℝ) * (lam d₁ * lam d₂ * ((Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)))) := by
            rw [hdiv_lcm]
        _ = (Y : ℝ) * ((Nat.gcd d₁ d₂ : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))) := by ring
        _ = (Y : ℝ) * ∑ k ∈ Tz,
              if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))
              else 0 := by
            congr 1
            rw [htot_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> ring
    have h1 :
        (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz, lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
        (Y : ℝ) * ∑ k ∈ Tz, (Nat.totient k : ℝ) *
          (∑ d ∈ Tz.filter (fun d => k ∣ d), lam d / (d : ℝ)) ^ 2 := by
      rw [Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl (hlcm_gcd d₁ hd₁)]
      simp_rw [← Finset.mul_sum]
      congr 1
      trans (∑ d₁ ∈ Tz, ∑ k ∈ Tz, ∑ d₂ ∈ Tz,
        if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsum_flt_k : (∑ d ∈ Tz.filter (fun d => k ∣ d), lam d / (d : ℝ)) =
            ∑ d ∈ Tz, if k ∣ d then lam d / (d : ℝ) else 0 := by
          have hgen : ∀ (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ),
              ∑ x ∈ s.filter p, f x = ∑ x ∈ s, if p x then f x else 0 := by
            intro s p _ f; rw [Finset.sum_filter]
          exact hgen Tz (fun d => k ∣ d) (fun d => lam d / (d : ℝ))
        rw [sq, hsum_flt_k, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h1' : k ∣ d₁ <;> by_cases h2' : k ∣ d₂
        · rw [if_pos ⟨h1', h2'⟩, if_pos h1', if_pos h2']; ring
        · rw [if_neg (fun h => h2' h.2), if_pos h1', if_neg h2']; ring
        · rw [if_neg (fun h => h1' h.1), if_neg h1']; ring
        · rw [if_neg (fun h => h1' h.1), if_neg h1']; ring
    rw [h1]
    have hdiag_k : ∀ k ∈ Tz,
        (Nat.totient k : ℝ) * (∑ d ∈ Tz.filter (fun d => k ∣ d), lam d / (d : ℝ)) ^ 2 =
          J ^ (-2 : ℤ) * (Nat.totient k : ℝ)⁻¹ := by
      intro k hk
      rw [hmob_inv k hk]
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hk).1).1 hQz_pos
      have hphi_ne : (Nat.totient k : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hk_pos).ne'
      have hmsq : (ArithmeticFunction.moebius k : ℝ) ^ 2 = 1 := (hsqf k (mem_filter.mp hk).1).1
      rw [zpow_neg, zpow_two, div_pow, hmsq]
      field_simp
    have hdiag_k' : ∀ k ∈ Tz,
        (Nat.totient k : ℝ) * (∑ d ∈ Tz.filter (fun d => k ∣ d), lam d / (d : ℝ)) ^ 2 =
          (J ^ 2)⁻¹ * (Nat.totient k : ℝ)⁻¹ := by
      intro k hk
      simpa [zpow_neg, zpow_two] using hdiag_k k hk
    rw [Finset.sum_congr rfl hdiag_k', ← Finset.mul_sum]
    change (Y : ℝ) * ((J ^ 2)⁻¹ * J) = (Y : ℝ) / J
    field_simp
  -- Step 6: Bound the error term `(∑_{d ∈ Tz} |lam d|) ^ 2 ≤ 4 * z ^ 6`.
  have hJ_ge_half : (1 / 2 : ℝ) ≤ J := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      rw [Real.log_inv] at h
      linarith
    have hlogz_ge : Real.log 2 ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hz)
    linarith
  have hTz_sub : Tz ⊆ Icc 1 z := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hQz_pos,
      (mem_filter.mp hd).2⟩
  have hlam_abs : ∀ d ∈ Tz, |lam d| ≤ 2 * (z : ℝ) ^ 2 := by
    intro d hd
    have hd_le : (d : ℝ) ≤ (z : ℝ) := by exact_mod_cast (mem_filter.mp hd).2
    dsimp [lam]
    rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg d), abs_of_pos hJ_pos]
    have hdJ_le : (d : ℝ) / J ≤ 2 * (z : ℝ) := by
      rw [div_le_iff₀ hJ_pos]
      nlinarith
    have hsum_abs :
        |∑ k ∈ Tz.filter (fun k => d ∣ k),
          ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
            (Nat.totient k : ℝ)| ≤ (z : ℝ) := by
      calc
        |∑ k ∈ Tz.filter (fun k => d ∣ k),
            ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
              (Nat.totient k : ℝ)|
            ≤ ∑ k ∈ Tz.filter (fun k => d ∣ k),
                |((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
                  (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Tz.filter (fun k => d ∣ k), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkTz := (mem_filter.mp hk).1
            have hkQz := (mem_filter.mp hkTz).1
            have hdk := (mem_filter.mp hk).2
            have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hkQz).1 hQz_pos
            have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient k : ℝ) := by
              exact_mod_cast Nat.totient_pos.mpr hk_pos
            have hkd_Qz : k / d ∈ Qz.divisors :=
              Nat.mem_divisors.mpr ⟨dvd_trans (Nat.div_dvd_of_dvd hdk) (Nat.mem_divisors.mp hkQz).1,
                hQz_pos.ne'⟩
            have hm1 : |(ArithmeticFunction.moebius (k / d) : ℝ)| = 1 :=
              sq_eq_one_iff.mp (hsqf (k / d) hkd_Qz).1 |>.elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
            have hm2 : |(ArithmeticFunction.moebius k : ℝ)| = 1 :=
              sq_eq_one_iff.mp (hsqf k hkQz).1 |>.elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
            rw [abs_div, abs_mul, hm1, hm2, mul_one, abs_of_pos (by linarith)]
            exact div_le_one_of_le₀ hphi_ge1 (by positivity)
        _ = ((Tz.filter (fun k => d ∣ k)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (z : ℝ) := by
            have hcard : (Tz.filter (fun k => d ∣ k)).card ≤ z :=
              ((Finset.card_le_card (Finset.filter_subset _ Tz)).trans (Finset.card_le_card hTz_sub)).trans (by simp)
            exact_mod_cast hcard
    calc
      ((d : ℝ) / J) * |∑ k ∈ Tz.filter (fun k => d ∣ k),
          ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
            (Nat.totient k : ℝ)|
          ≤ (2 * (z : ℝ)) * (z : ℝ) :=
        mul_le_mul hdJ_le hsum_abs (abs_nonneg _) (by positivity)
      _ = 2 * (z : ℝ) ^ 2 := by ring
  have hsum_lam_abs : ∑ d ∈ Tz, |lam d| ≤ 2 * (z : ℝ) ^ 3 := by
    calc
      ∑ d ∈ Tz, |lam d| ≤ ∑ _d ∈ Tz, (2 * (z : ℝ) ^ 2) := Finset.sum_le_sum hlam_abs
      _ = (Tz.card : ℝ) * (2 * (z : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (z : ℝ) * (2 * (z : ℝ) ^ 2) := by
        have hcard : (Tz.card : ℝ) ≤ (z : ℝ) := by
          have hc : Tz.card ≤ z := (Finset.card_le_card hTz_sub).trans (by simp)
          exact_mod_cast hc
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (z : ℝ) ^ 3 := by ring
  have hrem_term : ∀ d₁ ∈ Tz, ∀ d₂ ∈ Tz,
      lam d₁ * lam d₂ *
        ((((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ) -
          (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) ≤
      |lam d₁| * |lam d₂| := by
    intro d₁ hd₁ d₂ hd₂
    have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1 hQz_pos
    have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1 hQz_pos
    have hl_pos : 0 < Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁_pos.ne' hd₂_pos.ne')
    have hl_dvd_Qz : Nat.lcm d₁ d₂ ∣ Qz := Nat.lcm_dvd (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1 (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1
    have herr := hmult_approx (Nat.lcm d₁ d₂) hl_dvd_Qz
    set a : ℝ := lam d₁
    set b : ℝ := lam d₂
    set r : ℝ := (((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ) -
      (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)
    have h1 : a * b * r ≤ |a * b * r| := le_abs_self _
    rw [abs_mul, abs_mul] at h1
    exact h1.trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg a) (abs_nonneg b)) herr)
  have hrem_bound :
      (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
        lam d₁ * lam d₂ * (((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ)) -
      (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz, lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) ≤
      4 * (z : ℝ) ^ 6 := by
    have hdiff_eq :
        (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
          lam d₁ * lam d₂ * (((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ)) -
        (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz, lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
        ∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
          lam d₁ * lam d₂ *
            ((((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ) -
              (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d₂ _ => by ring
    rw [hdiff_eq]
    calc
      ∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
          lam d₁ * lam d₂ *
            ((((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ) -
              (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
          ≤ ∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz, |lam d₁| * |lam d₂| :=
            Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum (hrem_term d₁ hd₁)
      _ = (∑ d ∈ Tz, |lam d|) ^ 2 := by rw [sq, Finset.sum_mul_sum]
      _ ≤ (2 * (z : ℝ) ^ 3) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_lam_abs 2
      _ = 4 * (z : ℝ) ^ 6 := by ring
  have hmain_le : (Y : ℝ) / J ≤ (Y : ℝ) / Real.log (z : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg Y) hlogz_pos hJ_ge_log
  linarith [hsum_ind, hquad_eq, hrem_bound, hmain_le]


/-- Shifted Selberg upper bound for arithmetic progressions `b + step * j` on `Ico J N`,
expressed in terms of the Euler product `∏_{p ≤ w} (1 - 1/p)` via `H4Mertens.mertens_lower`. -/
theorem selberg_progression_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ w0 : ℝ, 4 ≤ w0 ∧
      ∀ (w M : ℝ) (J N : ℕ) (b step : ℕ) (a : ℕ → ℕ),
        w0 ≤ w → w ^ ((1 : ℝ) / 400) ≤ M → ((N - J : ℕ) : ℝ) ≤ M →
        (∀ t ∈ Nat.primesLE ⌊w⌋₊, step.Coprime t) →
        (((Ico J N).filter fun j : ℕ =>
          ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬ (b + step * j ≡ a t [MOD t])).card : ℝ) ≤
        C * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹) := by
  obtain ⟨c0, hc0_pos, hmertens⟩ := H4Mertens.mertens_lower
  have hw_lim : Filter.Tendsto (fun w : ℝ => w ^ ((1 : ℝ) / 2800)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2800)
  have hlog_o : Filter.Tendsto (fun w : ℝ => 4 * Real.log w / w ^ ((1 : ℝ) / 2800)) Filter.atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2800)
    have h2 : Filter.Tendsto (fun w : ℝ => Real.log w / w ^ ((1 : ℝ) / 2800)) Filter.atTop (nhds 0) :=
      h1.tendsto_div_nhds_zero
    simpa [mul_div_assoc] using h2.const_mul 4
  have hev : ∀ᶠ w : ℝ in Filter.atTop,
      4 ≤ w ∧ 4 ≤ w ^ ((1 : ℝ) / 2800) ∧ 4 * Real.log w / w ^ ((1 : ℝ) / 2800) ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ), hw_lim.eventually_ge_atTop 4,
      (hlog_o.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with w h1 h2 h3
    exact ⟨h1, h2, h3.le⟩
  obtain ⟨w0, hw0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨6000 / c0, by positivity, max 4 w0, le_max_left _ _, ?_⟩
  intro w M J N b step a hw hM hlen hcop
  have hw_ge := hw0 w ((le_max_right 4 w0).trans hw)
  have hw4 : 4 ≤ w := hw_ge.1
  have hw_pos : 0 < w := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hw_pos _) hM
  -- Set truncation level `z0 = ⌊w^(1/2800)⌋₊`.
  let z0 : ℕ := ⌊w ^ ((1 : ℝ) / 2800)⌋₊
  have hz0_ge4 : 4 ≤ z0 := Nat.le_floor hw_ge.2.1
  have hz0_ge2 : 2 ≤ z0 := by omega
  have hz0_le_w : z0 ≤ ⌊w⌋₊ := by
    apply Nat.floor_mono
    have h1 : w ^ ((1 : ℝ) / 2800) ≤ w ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    simpa using h1
  -- Convert `b + step * j ≡ a t [MOD t]` to `j ≡ c t [MOD t]` for primes `t ≤ z0`.
  let c : ℕ → ℕ := fun t =>
    if ht : t.Prime ∧ t ≤ ⌊w⌋₊ then
      letI : Fact t.Prime := ⟨ht.1⟩
      (((a t : ZMod t) - (b : ZMod t)) * (step : ZMod t)⁻¹).val
    else 0
  have hcong_iff : ∀ t ≤ z0, t.Prime → ∀ j : ℕ,
      (b + step * j ≡ a t [MOD t]) ↔ (j ≡ c t [MOD t]) := by
    intro t ht_le ht_p j
    have ht_mem : t ∈ Nat.primesLE ⌊w⌋₊ := Nat.mem_primesLE.mpr ⟨ht_le.trans hz0_le_w, ht_p⟩
    have hst_cop : step.Coprime t := hcop t ht_mem
    haveI : Fact t.Prime := ⟨ht_p⟩
    have hst_ne : (step : ZMod t) ≠ 0 := by
      intro h0
      have hd : t ∣ step := (ZMod.natCast_eq_zero_iff step t).mp h0
      exact ht_p.not_dvd_one (hst_cop.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
    have hct : (c t : ZMod t) = ((a t : ZMod t) - (b : ZMod t)) * (step : ZMod t)⁻¹ := by
      dsimp only [c]
      rw [dif_pos ⟨ht_p, ht_le.trans hz0_le_w⟩, ZMod.natCast_zmod_val]
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, hct]
    push_cast
    constructor
    · intro h
      have h1 : (step : ZMod t) * (j : ZMod t) = (a t : ZMod t) - (b : ZMod t) :=
        eq_sub_of_add_eq' h
      calc (j : ZMod t) = (step : ZMod t) * (j : ZMod t) * (step : ZMod t)⁻¹ := by
            rw [mul_comm (step : ZMod t), mul_assoc, mul_inv_cancel₀ hst_ne, mul_one]
        _ = ((a t : ZMod t) - (b : ZMod t)) * (step : ZMod t)⁻¹ := by rw [h1]
    · intro h
      rw [h, mul_comm (step : ZMod t), mul_assoc, inv_mul_cancel₀ hst_ne, mul_one, add_sub_cancel]
  -- Drop primes above `z0` and shift `Ico J N` to `Icc (J + 1) (J + (N - J))`.
  have hcard_le_shift :
      (((Ico J N).filter fun j : ℕ =>
        ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬ (b + step * j ≡ a t [MOD t])).card : ℝ) ≤
      (((Icc (J + 1) (J + (N - J))).filter fun n =>
        ∀ p ≤ z0, p.Prime → ¬ (n ≡ c p + 1 [MOD p])).card : ℝ) := by
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun j => j + 1) ?_ (fun _ _ _ _ h => by dsimp only at h; omega)
    intro j hj
    obtain ⟨hjI, havoid⟩ := mem_filter.mp hj
    obtain ⟨hJ, hN⟩ := mem_Ico.mp hjI
    show j + 1 ∈ (Icc (J + 1) (J + (N - J))).filter _
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro p hp_le hp_p hmod
    have hmod' : j ≡ c p [MOD p] := Nat.ModEq.add_right_cancel' 1 hmod
    exact havoid p (Nat.mem_primesLE.mpr ⟨hp_le.trans hz0_le_w, hp_p⟩)
      ((hcong_iff p hp_le hp_p j).mpr hmod')
  have hsel := selberg_shifted_Icc_upper hz0_ge2 J (N - J) (fun p => c p + 1)
  -- Lower bound `log z0 ≥ log w / 5600`.
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
  have hz0_gt_half : w ^ ((1 : ℝ) / 2800) / 2 ≤ (z0 : ℝ) := by
    have hlt := Nat.lt_floor_add_one (w ^ ((1 : ℝ) / 2800))
    have h4 := hw_ge.2.1
    linarith
  have hz0_ge_rpow : w ^ ((1 : ℝ) / 5600) ≤ (z0 : ℝ) := by
    have hsq : w ^ ((1 : ℝ) / 5600) * w ^ ((1 : ℝ) / 5600) = w ^ ((1 : ℝ) / 2800) := by
      rw [← Real.rpow_add hw_pos]; norm_num
    have hge2 : 2 ≤ w ^ ((1 : ℝ) / 5600) := by
      have hpos : 0 ≤ w ^ ((1 : ℝ) / 5600) := by positivity
      nlinarith [hw_ge.2.1, hsq]
    have : 2 * w ^ ((1 : ℝ) / 5600) ≤ w ^ ((1 : ℝ) / 2800) := by nlinarith [hsq, hge2]
    linarith
  have hlogz0_ge : Real.log w / 5600 ≤ Real.log (z0 : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hw_pos _) hz0_ge_rpow
    rw [Real.log_rpow hw_pos] at h1
    linarith
  have hlogz0_pos : 0 < Real.log (z0 : ℝ) := lt_of_lt_of_le (by positivity) hlogz0_ge
  -- Bound main term `((N - J) : ℝ) / log z0 ≤ 5600 * M / log w`.
  have hmain_le : ((N - J : ℕ) : ℝ) / Real.log (z0 : ℝ) ≤ 5600 * M / Real.log w := by
    calc ((N - J : ℕ) : ℝ) / Real.log (z0 : ℝ)
        ≤ M / Real.log (z0 : ℝ) := div_le_div_of_nonneg_right hlen hlogz0_pos.le
      _ ≤ M / (Real.log w / 5600) := div_le_div_of_nonneg_left hM_pos.le (by positivity) hlogz0_ge
      _ = 5600 * M / Real.log w := by ring
  -- Bound error term `4 * z0 ^ 6 ≤ M / log w`.
  have hz0_le_rpow : (z0 : ℝ) ≤ w ^ ((1 : ℝ) / 2800) := Nat.floor_le (by positivity)
  have herr_le : 4 * (z0 : ℝ) ^ 6 ≤ M / Real.log w := by
    have h6 : (z0 : ℝ) ^ 6 ≤ w ^ ((6 : ℝ) / 2800) := by
      calc (z0 : ℝ) ^ 6 ≤ (w ^ ((1 : ℝ) / 2800)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hz0_le_rpow 6
        _ = w ^ ((1 : ℝ) / 2800 * (6 : ℕ)) := (Real.rpow_mul_natCast hw_pos.le _ 6).symm
        _ = w ^ ((6 : ℝ) / 2800) := by norm_num
    have hmul_pow : w ^ ((6 : ℝ) / 2800) * w ^ ((1 : ℝ) / 2800) = w ^ ((1 : ℝ) / 400) := by
      rw [← Real.rpow_add hw_pos]; norm_num
    have h4log : 4 * Real.log w ≤ w ^ ((1 : ℝ) / 2800) :=
      (div_le_one (Real.rpow_pos_of_pos hw_pos _)).mp hw_ge.2.2
    rw [le_div_iff₀ hlogw_pos]
    calc 4 * (z0 : ℝ) ^ 6 * Real.log w
        = (z0 : ℝ) ^ 6 * (4 * Real.log w) := by ring
      _ ≤ w ^ ((6 : ℝ) / 2800) * w ^ ((1 : ℝ) / 2800) :=
          mul_le_mul h6 h4log (by positivity) (by positivity)
      _ = w ^ ((1 : ℝ) / 400) := hmul_pow
      _ ≤ M := hM
  -- Convert `1 / log w` to Euler product via Mertens lower bound.
  have hfl_ge2 : 2 ≤ ⌊w⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hprod_eq : ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹) =
      ∏ t ∈ (range (⌊w⌋₊ + 1)).filter Nat.Prime, (1 - (t : ℝ)⁻¹) := rfl
  have hmert := hmertens ⌊w⌋₊ hfl_ge2
  rw [← hprod_eq] at hmert
  have hlog_fl_le : Real.log (⌊w⌋₊ : ℝ) ≤ Real.log w :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊w⌋₊)) (Nat.floor_le hw_pos.le)
  have hlog_fl_pos : 0 < Real.log (⌊w⌋₊ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊w⌋₊))
  have hc0_w : c0 / Real.log w ≤ ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹) :=
    (div_le_div_of_nonneg_left hc0_pos.le hlog_fl_pos hlog_fl_le).trans hmert
  have htot : ((N - J : ℕ) : ℝ) / Real.log (z0 : ℝ) + 4 * (z0 : ℝ) ^ 6 ≤ 6000 * M / Real.log w := by
    have hnn : (0 : ℝ) ≤ M / Real.log w := div_nonneg hM_pos.le hlogw_pos.le
    have h5600 : 5600 * M / Real.log w = 5600 * (M / Real.log w) := by ring
    have h6000 : 6000 * M / Real.log w = 6000 * (M / Real.log w) := by ring
    linarith
  calc (((Ico J N).filter fun j : ℕ =>
        ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬ (b + step * j ≡ a t [MOD t])).card : ℝ)
      ≤ ((N - J : ℕ) : ℝ) / Real.log (z0 : ℝ) + 4 * (z0 : ℝ) ^ 6 := hcard_le_shift.trans hsel
    _ ≤ 6000 * M / Real.log w := htot
    _ = (6000 / c0) * M * (c0 / Real.log w) := by field_simp
    _ ≤ (6000 / c0) * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hc0_w (by positivity)

end H4Selberg
end ShiftedSelberg

-- ============================================================================
-- Section 3: Gallagher's Large Sieve for Primes
-- ============================================================================
section GallagherLargeSieve

open Finset Real Complex MeasureTheory
open scoped Classical

namespace H4LargeSieve

private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

private lemma e_zero : e 0 = 1 := by simp [e]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma e_neg (x : ℝ) : e (-x) = star (e x) := by
  simp only [e, Complex.ofReal_neg, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

private lemma e_int (m : ℤ) : e (m : ℝ) = 1 := by
  simp only [e, Complex.ofReal_intCast]
  have h : (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  simp only [e, Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma e_eq_one_iff_int (x : ℝ) : e x = 1 ↔ ∃ m : ℤ, x = m := by
  simp only [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have h1 : (x : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2pi
      rw [hm]; ring
    exact_mod_cast h1
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩

private lemma integral_e_int (m : ℤ) :
    ∫ t : ℝ in (0 : ℝ)..1, e ((m : ℝ) * t) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [e_zero]
  · rw [if_neg hm]
    let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hm'
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => e ((m : ℝ) * t) / c) (e ((m : ℝ) * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun t : ℝ => (2 : ℂ) * Real.pi * Complex.I * (((m : ℝ) * t : ℝ) : ℂ)) c t := by
        have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) t :=
          (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
        rw [mul_one] at h1
        have hfun : (fun t : ℝ => (2 : ℂ) * Real.pi * Complex.I * (((m : ℝ) * t : ℝ) : ℂ)) = (fun t : ℝ => c * (t : ℂ)) := by
          ext s; dsimp [c]; push_cast; ring
        rwa [hfun]
      have hexp : HasDerivAt (fun t : ℝ => e ((m : ℝ) * t)) (e ((m : ℝ) * t) * c) t := hlin.cexp
      have hdiv := hexp.div_const c
      rwa [mul_div_cancel_right₀ _ hc] at hdiv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · simp only [mul_one, mul_zero, e_int, e_zero, sub_self]
    · apply Continuous.intervalIntegrable
      unfold e; fun_prop

private lemma sum_e_div_prime {u : ℕ} (hu : u.Prime) (k₁ k₂ : ℕ) :
    ∑ a ∈ range u, e ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (u : ℝ)) =
      if k₁ % u = k₂ % u then (u : ℂ) else 0 := by
  let ζ : ℂ := e ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) / (u : ℝ))
  have hterm : ∀ a : ℕ, e ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (u : ℝ)) = ζ ^ a := by
    intro a
    rw [show (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (u : ℝ) =
      (a : ℝ) * ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) / (u : ℝ)) by ring]
    exact e_nat_mul a _
  simp_rw [hterm]
  have hζu : ζ ^ u = 1 := by
    rw [← e_nat_mul]
    have hu0 : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne_zero
    rw [mul_div_cancel₀ _ hu0]
    exact e_int ((k₁ : ℤ) - (k₂ : ℤ))
  have hζ1 : ζ = 1 ↔ k₁ % u = k₂ % u := by
    rw [e_eq_one_iff_int]
    have hu0 : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne_zero
    constructor
    · rintro ⟨m, hm⟩
      have h1 : (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) = (m : ℝ) * (u : ℝ) := (div_eq_iff hu0).mp hm
      have h2 : (k₁ : ℤ) - (k₂ : ℤ) = m * (u : ℤ) := by exact_mod_cast h1
      have hdvd : (u : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := ⟨m, by linarith⟩
      have hmod : (k₁ : ℤ) ≡ (k₂ : ℤ) [ZMOD (u : ℤ)] := Int.modEq_iff_dvd.mpr (by simpa using hdvd.neg_right)
      exact_mod_cast hmod
    · intro hmod
      have hmodZ : (k₁ : ℤ) ≡ (k₂ : ℤ) [ZMOD (u : ℤ)] := by exact_mod_cast hmod
      obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmodZ.symm
      refine ⟨m, ?_⟩
      rw [div_eq_iff hu0]
      have : ((k₁ : ℤ) - (k₂ : ℤ) : ℤ) = m * (u : ℤ) := by linarith
      exact_mod_cast this
  by_cases h : k₁ % u = k₂ % u
  · rw [if_pos h, hζ1.mpr h]; simp
  · rw [if_neg h]
    have hne : ζ ≠ 1 := fun h1 => h (hζ1.mp h1)
    rw [geom_sum_eq hne, hζu, sub_self, zero_div]

private lemma parseval_mod_prime (A : Finset ℕ) {u : ℕ} (hu : u.Prime) :
    ∑ a ∈ Ioo 0 u, ‖∑ k ∈ A, e ((k : ℝ) * ((a : ℝ) / (u : ℝ)))‖ ^ 2 =
      (u : ℝ) * ∑ r ∈ range u,
        (((A.filter fun k => k % u = r).card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2 := by
  let S : ℝ → ℂ := fun t => ∑ k ∈ A, e ((k : ℝ) * t)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu.pos
  have hnorm_sq : ∀ t : ℝ, ((‖S t‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ ∈ A, ∑ k₂ ∈ A, e ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * t) := by
    intro t
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
    simp only [S, star_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [← e_neg, ← e_add]
    congr 1; push_cast; ring
  have hall_C : (∑ a ∈ range u, ((‖S ((a : ℝ) / (u : ℝ))‖ ^ 2 : ℝ) : ℂ)) =
      (u : ℂ) * ∑ r ∈ range u, (((A.filter fun k => k % u = r).card : ℂ) ^ 2) := by
    simp_rw [hnorm_sq]
    rw [Finset.sum_comm]
    have h1 : ∀ k₁ ∈ A, (∑ a ∈ range u, ∑ k₂ ∈ A, e ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * ((a : ℝ) / (u : ℝ)))) =
        ∑ k₂ ∈ A, if k₁ % u = k₂ % u then (u : ℂ) else 0 := by
      intro k₁ _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      have hmul : ∀ a : ℕ, (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * ((a : ℝ) / (u : ℝ)) =
          (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (u : ℝ) := fun _ => by ring
      simp_rw [hmul]
      exact sum_e_div_prime hu k₁ k₂
    rw [Finset.sum_congr rfl h1]
    have h2 : (∑ k₁ ∈ A, ∑ k₂ ∈ A, if k₁ % u = k₂ % u then (u : ℂ) else 0) =
        (u : ℂ) * ∑ k₁ ∈ A, ((A.filter fun k₂ => k₂ % u = k₁ % u).card : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      have : (∑ k₂ ∈ A, if k₁ % u = k₂ % u then (u : ℂ) else 0) =
          (∑ k₂ ∈ A.filter (fun k₂ => k₂ % u = k₁ % u), (u : ℂ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k₂ _ => by split_ifs <;> simp_all
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h2]
    congr 1
    have hpart : A = (range u).biUnion (fun r => A.filter fun k => k % u = r) := by
      ext k; simp only [mem_biUnion, mem_range, mem_filter]
      exact ⟨fun hk => ⟨k % u, Nat.mod_lt k hu.pos, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
    have hpw : (range u : Set ℕ).PairwiseDisjoint (fun r => A.filter fun k => k % u = r) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    conv_lhs => rw [hpart, Finset.sum_biUnion hpw]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∀ k₁ ∈ A.filter (fun k => k % u = r),
        ((((range u).biUnion (fun r => A.filter fun k => k % u = r)).filter fun k₂ => k₂ % u = k₁ % u).card : ℂ) =
        ((A.filter fun k => k % u = r).card : ℂ) := by
      intro k₁ hk₁; rw [← hpart, (mem_filter.mp hk₁).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, sq]
  have hall_R : (∑ a ∈ range u, ‖S ((a : ℝ) / (u : ℝ))‖ ^ 2) =
      (u : ℝ) * ∑ r ∈ range u, ((A.filter fun k => k % u = r).card : ℝ) ^ 2 := by
    exact_mod_cast hall_C
  have hu_pos_n : 0 < u := hu.pos
  have hsplit : range u = insert 0 (Ioo 0 u) := by
    ext a; simp only [mem_range, mem_insert, mem_Ioo]; omega
  have h0_not : (0 : ℕ) ∉ Ioo 0 u := by simp
  have hS0 : ‖S (((0 : ℕ) : ℝ) / (u : ℝ))‖ ^ 2 = (A.card : ℝ) ^ 2 := by
    simp only [Nat.cast_zero, zero_div, mul_zero, S, e_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
  conv_lhs at hall_R => rw [hsplit, Finset.sum_insert h0_not, hS0]
  have hsum_c : ∑ r ∈ range u, ((A.filter fun k => k % u = r).card : ℝ) = (A.card : ℝ) := by
    have hpart : A = (range u).biUnion (fun r => A.filter fun k => k % u = r) := by
      ext k; simp only [mem_biUnion, mem_range, mem_filter]
      exact ⟨fun hk => ⟨k % u, Nat.mod_lt k hu.pos, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
    have hpw : (range u : Set ℕ).PairwiseDisjoint (fun r => A.filter fun k => k % u = r) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro k h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hnat : ∑ r ∈ range u, (A.filter fun k => k % u = r).card = A.card := by
      conv_rhs => rw [hpart]
      exact (Finset.card_biUnion hpw).symm
    exact_mod_cast hnat
  have hexp : (u : ℝ) * ∑ r ∈ range u,
      (((A.filter fun k => k % u = r).card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2 =
      (u : ℝ) * (∑ r ∈ range u, ((A.filter fun k => k % u = r).card : ℝ) ^ 2) - (A.card : ℝ) ^ 2 := by
    have hsub : ∑ r ∈ range u, (((A.filter fun k => k % u = r).card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2 =
        (∑ r ∈ range u, ((A.filter fun k => k % u = r).card : ℝ) ^ 2) -
        2 * ((A.card : ℝ) / (u : ℝ)) * (∑ r ∈ range u, ((A.filter fun k => k % u = r).card : ℝ)) +
        (u : ℝ) * ((A.card : ℝ) / (u : ℝ)) ^ 2 := by
      have h1 : ∀ r ∈ range u,
          (((A.filter fun k => k % u = r).card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2 =
          ((A.filter fun k => k % u = r).card : ℝ) ^ 2 -
          2 * ((A.card : ℝ) / (u : ℝ)) * ((A.filter fun k => k % u = r).card : ℝ) +
          ((A.card : ℝ) / (u : ℝ)) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsub, hsum_c]
    field_simp
    ring
  change ∑ a ∈ Ioo 0 u, ‖S ((a : ℝ) / (u : ℝ))‖ ^ 2 = _
  rw [hexp]; linarith only [hall_R]

private lemma sobolev_point_le {h h' : ℝ → ℝ} {x δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ t, HasDerivAt h (h' t) t) (hcont : Continuous h') :
    h x ≤ (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), h t) +
      ∫ u in (x - δ / 2)..(x + δ / 2), |h' u| := by
  have hlo : x - δ / 2 ≤ x := by linarith
  have hhi : x ≤ x + δ / 2 := by linarith
  have hcont_h : Continuous h := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hpw : ∀ t ∈ Set.uIcc (x - δ / 2) (x + δ / 2),
      h x ≤ h t + ∫ u in (x - δ / 2)..(x + δ / 2), |h' u| := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hftc : ∫ u in t..x, h' u = h x - h t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) (hcont.intervalIntegrable _ _)
    have habs : h x - h t ≤ |∫ u in t..x, h' u| := by rw [hftc]; exact le_abs_self _
    have hbound : |∫ u in t..x, h' u| ≤ ∫ u in (x - δ / 2)..(x + δ / 2), |h' u| := by
      rcases le_total t x with htx | hxt
      · calc |∫ u in t..x, h' u|
            ≤ ∫ u in t..x, |h' u| := intervalIntegral.abs_integral_le_integral_abs htx
          _ ≤ ∫ u in (x - δ / 2)..(x + δ / 2), |h' u| := by
              have h1 : ∫ u in (x - δ / 2)..(x + δ / 2), |h' u| =
                  (∫ u in (x - δ / 2)..t, |h' u|) + (∫ u in t..x, |h' u|) + (∫ u in x..(x + δ / 2), |h' u|) := by
                rw [intervalIntegral.integral_add_adjacent_intervals (hcont.abs.intervalIntegrable _ _) (hcont.abs.intervalIntegrable _ _),
                  intervalIntegral.integral_add_adjacent_intervals (hcont.abs.intervalIntegrable _ _) (hcont.abs.intervalIntegrable _ _)]
              have hnn1 : 0 ≤ ∫ u in (x - δ / 2)..t, |h' u| :=
                intervalIntegral.integral_nonneg ht.1 fun u _ => abs_nonneg _
              have hnn2 : 0 ≤ ∫ u in x..(x + δ / 2), |h' u| :=
                intervalIntegral.integral_nonneg hhi fun u _ => abs_nonneg _
              linarith
      · rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ u in x..t, h' u|
            ≤ ∫ u in x..t, |h' u| := intervalIntegral.abs_integral_le_integral_abs hxt
          _ ≤ ∫ u in (x - δ / 2)..(x + δ / 2), |h' u| := by
              have h1 : ∫ u in (x - δ / 2)..(x + δ / 2), |h' u| =
                  (∫ u in (x - δ / 2)..x, |h' u|) + (∫ u in x..t, |h' u|) + (∫ u in t..(x + δ / 2), |h' u|) := by
                rw [intervalIntegral.integral_add_adjacent_intervals (hcont.abs.intervalIntegrable _ _) (hcont.abs.intervalIntegrable _ _),
                  intervalIntegral.integral_add_adjacent_intervals (hcont.abs.intervalIntegrable _ _) (hcont.abs.intervalIntegrable _ _)]
              have hnn1 : 0 ≤ ∫ u in (x - δ / 2)..x, |h' u| :=
                intervalIntegral.integral_nonneg hlo fun u _ => abs_nonneg _
              have hnn2 : 0 ≤ ∫ u in t..(x + δ / 2), |h' u| :=
                intervalIntegral.integral_nonneg ht.2 fun u _ => abs_nonneg _
              linarith
    linarith
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by linarith : x - δ / 2 ≤ x + δ / 2)
    intervalIntegrable_const ((hcont_h.add continuous_const).intervalIntegrable _ _)
    (fun t ht => hpw t (by rwa [Set.uIcc_of_le (by linarith)]))
  simp only [Pi.add_apply] at hint
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hcont_h.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  have hlen : x + δ / 2 - (x - δ / 2) = δ := by ring
  rw [hlen] at hint
  have hdiv : h x ≤ (∫ t in (x - δ / 2)..(x + δ / 2), h t) / δ +
      ∫ u in (x - δ / 2)..(x + δ / 2), |h' u| := by
    apply le_of_mul_le_mul_left _ hδ
    have : δ * ((∫ t in (x - δ / 2)..(x + δ / 2), h t) / δ +
        ∫ u in (x - δ / 2)..(x + δ / 2), |h' u|) =
        (∫ t in (x - δ / 2)..(x + δ / 2), h t) + δ * ∫ u in (x - δ / 2)..(x + δ / 2), |h' u| := by
      field_simp
    linarith
  simpa [one_div, inv_mul_eq_div] using hdiv

private lemma sum_disjoint_subintervals_le {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ t, 0 ≤ f t) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (l : List ℝ) (a b : ℝ),
      a ≤ b →
      l.Pairwise (fun x y => x + δ ≤ y) →
      (∀ x ∈ l, a + δ / 2 ≤ x ∧ x + δ / 2 ≤ b) →
      (l.map fun x => ∫ t in (x - δ / 2)..(x + δ / 2), f t).sum ≤ ∫ t in a..b, f t := by
  intro l
  induction l with
  | nil =>
    intro a b hab _ _
    simp only [List.map_nil, List.sum_nil]
    exact intervalIntegral.integral_nonneg hab fun t _ => hf_nn t
  | cons x xs ih =>
    intro a b hab hpw hbounds
    simp only [List.map_cons, List.sum_cons]
    have hx := hbounds x List.mem_cons_self
    have hsplit1 : ∫ t in a..b, f t = (∫ t in a..(x - δ / 2), f t) +
        (∫ t in (x - δ / 2)..(x + δ / 2), f t) + (∫ t in (x + δ / 2)..b, f t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
    have hnn1 : 0 ≤ ∫ t in a..(x - δ / 2), f t :=
      intervalIntegral.integral_nonneg (by linarith [hx.1]) fun t _ => hf_nn t
    obtain ⟨hhead, htail_pw⟩ := List.pairwise_cons.mp hpw
    have htail : (xs.map fun y => ∫ t in (y - δ / 2)..(y + δ / 2), f t).sum ≤
        ∫ t in (x + δ / 2)..b, f t := by
      apply ih (x + δ / 2) b (by linarith [hx.2]) htail_pw
      intro y hy
      have hyb := hbounds y (List.mem_cons_of_mem x hy)
      exact ⟨by linarith [hhead y hy], hyb.2⟩
    linarith

private lemma sum_separated_intervals_le {ι : Type*} (s : Finset ι) (α : ι → ℝ)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) {δ : ℝ} (hδ : 0 < δ)
    (hinj : Set.InjOn α (s : Set ι))
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |α i - α j|)
    (hmem : ∀ i ∈ s, δ / 2 ≤ α i ∧ α i + δ / 2 ≤ 1) :
    ∑ i ∈ s, (∫ t in (α i - δ / 2)..(α i + δ / 2), f t) ≤ ∫ t in (0 : ℝ)..1, f t := by
  let img := s.image α
  have hsum_img : ∑ i ∈ s, (∫ t in (α i - δ / 2)..(α i + δ / 2), f t) =
      ∑ x ∈ img, (∫ t in (x - δ / 2)..(x + δ / 2), f t) :=
    (Finset.sum_image (f := fun x => ∫ t in (x - δ / 2)..(x + δ / 2), f t) (fun i hi j hj h => hinj hi hj h)).symm
  rw [hsum_img]
  let l := img.sort (· ≤ ·)
  have hl_perm : l.toFinset = img := by
    ext x; simp [l, Finset.mem_sort]
  have hl_nd : l.Nodup := img.sort_nodup (· ≤ ·)
  have hsum_l : ∑ x ∈ img, (∫ t in (x - δ / 2)..(x + δ / 2), f t) =
      (l.map fun x => ∫ t in (x - δ / 2)..(x + δ / 2), f t).sum := by
    rw [← List.sum_toFinset _ hl_nd, hl_perm]
  rw [hsum_l]
  apply sum_disjoint_subintervals_le hf_cont hf_nn hδ l 0 1 (by norm_num)
  · have hsort : l.Pairwise (· ≤ ·) := img.pairwise_sort (· ≤ ·)
    have hpw_lt : l.Pairwise (· < ·) := by
      refine List.Pairwise.imp_of_mem ?_ (hsort.and hl_nd)
      intro a b _ _ ⟨hle, hne⟩
      exact lt_of_le_of_ne hle hne
    refine List.Pairwise.imp_of_mem ?_ hpw_lt
    intro a b ha hb hlt
    have ha' : a ∈ img := (Finset.mem_sort _).mp ha
    have hb' : b ∈ img := (Finset.mem_sort _).mp hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb'
    have hij : i ≠ j := fun h => hlt.ne (congrArg α h)
    have hs := hsep i hi j hj hij
    rw [abs_of_neg (by linarith)] at hs
    linarith
  · intro x hx
    have hx' : x ∈ img := (Finset.mem_sort _).mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx'
    have hm := hmem i hi
    exact ⟨by linarith [hm.1], hm.2⟩

/-- Gallagher's large sieve inequality for primes `u ∈ Uset ⊆ (U, 2 U]`. -/
theorem large_sieve_primes {U : ℝ} (hU : 1 ≤ U) {N : ℕ}
    (A : Finset ℕ) (hA : A ⊆ range N) (Uset : Finset ℕ)
    (hUset : ∀ u ∈ Uset, u.Prime ∧ U < (u : ℝ) ∧ (u : ℝ) ≤ 2 * U) :
    ∑ u ∈ Uset, (u : ℝ) *
      ∑ r ∈ range u, (((A.filter fun k => k % u = r).card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2 ≤
    (4 * U ^ 2 + 4 * Real.pi * (N : ℝ)) * (A.card : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0
    have hAe : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
    subst hAe
    simp
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  -- Rewrite LHS via Parseval mod `u`.
  have hlhs : ∑ u ∈ Uset, (u : ℝ) *
      ∑ r ∈ range u, (((A.filter fun k => k % u = r).card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2 =
      ∑ u ∈ Uset, ∑ a ∈ Ioo 0 u, ‖∑ k ∈ A, e ((k : ℝ) * ((a : ℝ) / (u : ℝ)))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun u hu => (parseval_mod_prime A (hUset u hu).1).symm
  rw [hlhs]
  let S : ℝ → ℂ := fun t => ∑ k ∈ A, e ((k : ℝ) * t)
  let S' : ℝ → ℂ := fun t => ∑ k ∈ A, ((2 * Real.pi * Complex.I * (k : ℂ)) * e ((k : ℝ) * t))
  let h : ℝ → ℝ := fun t => ‖S t‖ ^ 2
  let h' : ℝ → ℝ := fun t => 2 * ((S t).re * (S' t).re + (S t).im * (S' t).im)
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (S' t) t := by
    intro t
    refine HasDerivAt.fun_sum fun k _ => ?_
    let ck : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have h1 : HasDerivAt (fun s : ℝ => (2 : ℂ) * Real.pi * Complex.I * (((k : ℝ) * s : ℝ) : ℂ)) ck t := by
      have hc : HasDerivAt (fun s : ℝ => ck * (s : ℂ)) (ck * 1) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ck
      rw [mul_one] at hc
      have hfun : (fun s : ℝ => (2 : ℂ) * Real.pi * Complex.I * (((k : ℝ) * s : ℝ) : ℂ)) = (fun s : ℝ => ck * (s : ℂ)) := by
        ext s; dsimp [ck]; push_cast; ring
      rwa [hfun]
    have hexp := h1.cexp
    change HasDerivAt (fun x : ℝ => e ((k : ℝ) * x)) (e ((k : ℝ) * t) * ck) t at hexp
    rw [mul_comm] at hexp
    exact hexp
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have hre : HasDerivAt (fun s => (S s).re) (S' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hS_deriv t)
    have him : HasDerivAt (fun s => (S s).im) (S' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hS_deriv t)
    have hsq : HasDerivAt (fun s => (S s).re ^ 2 + (S s).im ^ 2)
        (2 * (S t).re ^ (2 - 1) * (S' t).re + 2 * (S t).im ^ (2 - 1) * (S' t).im) t :=
      (hre.pow 2).add (him.pow 2)
    convert hsq using 1
    · ext s; dsimp [h]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    · dsimp [h']; ring
  have hS_cont : Continuous S := by
    unfold S e; fun_prop
  have hS'_cont : Continuous S' := by
    unfold S' e; fun_prop
  have hh_cont : Continuous h := by
    unfold h; fun_prop
  have hh'_cont : Continuous h' := by
    unfold h'; fun_prop
  -- Pairwise separation of `a / u` for `(u, a) ∈ Pairs` with `δ = 1 / (4 * U ^ 2)`.
  let Pairs := Uset.sigma (fun u => Ioo 0 u)
  let α : (Σ _ : ℕ, ℕ) → ℝ := fun p => (p.2 : ℝ) / (p.1 : ℝ)
  let δ : ℝ := 1 / (4 * U ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hsep_all : ∀ p ∈ Pairs, ∀ q ∈ Pairs, p ≠ q → δ ≤ |α p - α q| := by
    intro p hp q hq hpq
    obtain ⟨hpU, hpa⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hqU, hqa⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hp_pr, _, hp_hi⟩ := hUset p.1 hpU
    obtain ⟨hq_pr, _, hq_hi⟩ := hUset q.1 hqU
    obtain ⟨hpa0, hpa_lt⟩ := mem_Ioo.mp hpa
    obtain ⟨hqa0, hqa_lt⟩ := mem_Ioo.mp hqa
    have hp1_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp_pr.pos
    have hq1_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hq_pr.pos
    have hnum_ne : (p.2 : ℤ) * (q.1 : ℤ) - (q.2 : ℤ) * (p.1 : ℤ) ≠ 0 := by
      intro h0
      have heq_nat : p.2 * q.1 = q.2 * p.1 := by omega
      have hcop_p : Nat.Coprime p.2 p.1 := (Nat.coprime_comm.mp (hp_pr.coprime_iff_not_dvd.mpr
        (fun hd => by have := Nat.le_of_dvd hpa0 hd; omega)))
      have hcop_q : Nat.Coprime q.2 q.1 := (Nat.coprime_comm.mp (hq_pr.coprime_iff_not_dvd.mpr
        (fun hd => by have := Nat.le_of_dvd hqa0 hd; omega)))
      have hp1_dvd : p.1 ∣ q.1 := hcop_p.symm.dvd_of_dvd_mul_left ⟨q.2, by linarith⟩
      have hq1_dvd : q.1 ∣ p.1 := hcop_q.symm.dvd_of_dvd_mul_left ⟨p.2, by linarith⟩
      have h1 : p.1 = q.1 := Nat.dvd_antisymm hp1_dvd hq1_dvd
      have h2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_right hq_pr.pos (by rw [h1] at heq_nat; exact heq_nat)
      cases p; cases q
      dsimp only at h1 h2
      subst h1; subst h2
      exact hpq rfl
    have habs_ge1 : (1 : ℝ) ≤ |((p.2 : ℤ) * (q.1 : ℤ) - (q.2 : ℤ) * (p.1 : ℤ) : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(p.2 : ℤ) * (q.1 : ℤ) - (q.2 : ℤ) * (p.1 : ℤ)| :=
        Int.one_le_abs hnum_ne
      exact_mod_cast h1
    have hdiff : |α p - α q| =
        |((p.2 : ℤ) * (q.1 : ℤ) - (q.2 : ℤ) * (p.1 : ℤ) : ℝ)| / ((p.1 : ℝ) * (q.1 : ℝ)) := by
      dsimp only [α]
      rw [div_sub_div _ _ hp1_pos.ne' hq1_pos.ne', abs_div, abs_of_pos (mul_pos hp1_pos hq1_pos)]
      push_cast; congr 1; congr 1; ring
    rw [hdiff]
    have hden_le : (p.1 : ℝ) * (q.1 : ℝ) ≤ 4 * U ^ 2 := by nlinarith
    calc δ = 1 / (4 * U ^ 2) := rfl
      _ ≤ 1 / ((p.1 : ℝ) * (q.1 : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hp1_pos hq1_pos) hden_le
      _ ≤ |((p.2 : ℤ) * (q.1 : ℤ) - (q.2 : ℤ) * (p.1 : ℤ) : ℝ)| / ((p.1 : ℝ) * (q.1 : ℝ)) :=
          div_le_div_of_nonneg_right habs_ge1 (mul_pos hp1_pos hq1_pos).le
  have hinj : Set.InjOn α (Pairs : Set _) := by
    intro p hp q hq heq
    by_contra hne
    have hs := hsep_all p hp q hq hne
    rw [heq, sub_self, abs_zero] at hs
    linarith
  have hmem_I : ∀ p ∈ Pairs, δ / 2 ≤ α p ∧ α p + δ / 2 ≤ 1 := by
    intro p hp
    obtain ⟨hpU, hpa⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hp_pr, _, hp_hi⟩ := hUset p.1 hpU
    obtain ⟨hpa0, hpa_lt⟩ := mem_Ioo.mp hpa
    have hp1_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp_pr.pos
    have hδ_le : δ / 2 ≤ 1 / (p.1 : ℝ) := by
      dsimp only [δ]
      rw [div_div, div_le_div_iff₀ (by positivity) hp1_pos]
      nlinarith
    have h1 : (1 : ℝ) / (p.1 : ℝ) ≤ (p.2 : ℝ) / (p.1 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hpa0) hp1_pos.le
    have h2 : (p.2 : ℝ) / (p.1 : ℝ) + 1 / (p.1 : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hp1_pos]
      exact_mod_cast (show p.2 + 1 ≤ p.1 by omega)
    exact ⟨hδ_le.trans h1, by linarith⟩
  -- Apply Sobolev bound at each point and sum over `Pairs`.
  have hsum_sobolev :
      ∑ u ∈ Uset, ∑ a ∈ Ioo 0 u, h ((a : ℝ) / (u : ℝ)) ≤
        (1 / δ) * (∫ t in (0 : ℝ)..1, h t) + ∫ t in (0 : ℝ)..1, |h' t| := by
    rw [← Finset.sum_sigma Uset (fun u => Ioo 0 u) (fun p => h (α p))]
    calc ∑ p ∈ Pairs, h (α p)
        ≤ ∑ p ∈ Pairs, ((1 / δ) * (∫ t in (α p - δ / 2)..(α p + δ / 2), h t) +
            ∫ t in (α p - δ / 2)..(α p + δ / 2), |h' t|) :=
          Finset.sum_le_sum fun p _ => sobolev_point_le hδ_pos hh_deriv hh'_cont
      _ = (1 / δ) * (∑ p ∈ Pairs, ∫ t in (α p - δ / 2)..(α p + δ / 2), h t) +
          ∑ p ∈ Pairs, ∫ t in (α p - δ / 2)..(α p + δ / 2), |h' t| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 / δ) * (∫ t in (0 : ℝ)..1, h t) + ∫ t in (0 : ℝ)..1, |h' t| := by
          gcongr
          · exact sum_separated_intervals_le Pairs α hh_cont (fun t => sq_nonneg _) hδ_pos hinj hsep_all hmem_I
          · exact sum_separated_intervals_le Pairs α hh'_cont.abs (fun t => abs_nonneg _) hδ_pos hinj hsep_all hmem_I
  -- Compute exact Parseval integrals on `[0, 1]`.
  have hint_S : ∫ t in (0 : ℝ)..1, h t = (A.card : ℝ) := by
    have hC : ∫ t in (0 : ℝ)..1, ((h t : ℝ) : ℂ) = (A.card : ℂ) := by
      have hpw : ∀ t : ℝ, ((h t : ℝ) : ℂ) =
          ∑ k₁ ∈ A, ∑ k₂ ∈ A, e ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * t) := by
        intro t
        dsimp only [h]
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
        simp only [S, star_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [← e_neg, ← e_add]; congr 1; push_cast; ring
      simp_rw [hpw]
      rw [intervalIntegral.integral_finset_sum]
      · trans (∑ k₁ ∈ A, ∑ k₂ ∈ A, if (k₁ : ℤ) - (k₂ : ℤ) = 0 then (1 : ℂ) else 0)
        · refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [intervalIntegral.integral_finset_sum]
          · refine Finset.sum_congr rfl fun k₂ _ => integral_e_int ((k₁ : ℤ) - (k₂ : ℤ))
          · intro k₂ _; apply Continuous.intervalIntegrable; unfold e; fun_prop
        · have hdiag : ∀ k₁ ∈ A, (∑ k₂ ∈ A, if (k₁ : ℤ) - (k₂ : ℤ) = 0 then (1 : ℂ) else 0) = 1 := by
            intro k₁ hk₁
            have : (∑ k₂ ∈ A, if (k₁ : ℤ) - (k₂ : ℤ) = 0 then (1 : ℂ) else 0) =
                ∑ k₂ ∈ A, if k₂ = k₁ then (1 : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun k₂ _ => by
                by_cases h12 : k₂ = k₁
                · subst h12; simp
                · rw [if_neg (by omega), if_neg h12]
            rw [this, Finset.sum_ite_eq' A k₁, if_pos hk₁]
          rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro k₁ _
        apply Continuous.intervalIntegrable
        apply continuous_finset_sum; intro k₂ _; unfold e; fun_prop
    rw [intervalIntegral.integral_ofReal] at hC
    exact_mod_cast hC
  have hint_S' : ∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2 ≤ (2 * Real.pi * (N : ℝ)) ^ 2 * (A.card : ℝ) := by
    have hC : ∫ t in (0 : ℝ)..1, ((‖S' t‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ A, (((2 * Real.pi * (k : ℝ)) ^ 2 : ℝ) : ℂ) := by
      have hpw : ∀ t : ℝ, ((‖S' t‖ ^ 2 : ℝ) : ℂ) =
          ∑ k₁ ∈ A, ∑ k₂ ∈ A,
            ((2 * Real.pi * (k₁ : ℂ)) * (2 * Real.pi * (k₂ : ℂ))) *
              e ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * t) := by
        intro t
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
        simp only [S', star_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        have hst : star ((2 * Real.pi * Complex.I * (k₂ : ℂ)) * e ((k₂ : ℝ) * t)) =
            -(2 * Real.pi * Complex.I * (k₂ : ℂ)) * e (-((k₂ : ℝ) * t)) := by
          rw [star_mul', e_neg]
          simp [Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        rw [hst]
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc (2 * Real.pi * Complex.I * (k₁ : ℂ)) * e ((k₁ : ℝ) * t) *
              (-(2 * Real.pi * Complex.I * (k₂ : ℂ)) * e (-((k₂ : ℝ) * t)))
            = -(2 * Real.pi * (k₁ : ℂ) * (2 * Real.pi * (k₂ : ℂ))) * (Complex.I * Complex.I) *
                (e ((k₁ : ℝ) * t) * e (-((k₂ : ℝ) * t))) := by ring
          _ = ((2 * Real.pi * (k₁ : ℂ)) * (2 * Real.pi * (k₂ : ℂ))) *
                e ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * t) := by
              rw [hI, ← e_add]; push_cast; ring
      simp_rw [hpw]
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
        rw [intervalIntegral.integral_finset_sum]
        · have hterm : ∀ k₂ ∈ A,
              ∫ t in (0 : ℝ)..1, ((2 * Real.pi * (k₁ : ℂ)) * (2 * Real.pi * (k₂ : ℂ))) *
                e ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * t) =
              if k₂ = k₁ then (((2 * Real.pi * (k₁ : ℝ)) ^ 2 : ℝ) : ℂ) else 0 := by
            intro k₂ _
            rw [intervalIntegral.integral_const_mul, integral_e_int ((k₁ : ℤ) - (k₂ : ℤ))]
            by_cases h12 : k₂ = k₁
            · subst h12; simp; push_cast; ring
            · rw [if_neg (by omega), if_neg h12, mul_zero]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' A k₁, if_pos hk₁]
        · intro k₂ _; apply Continuous.intervalIntegrable; unfold e; fun_prop
      · intro k₁ _
        apply Continuous.intervalIntegrable
        apply continuous_finset_sum; intro k₂ _; unfold e; fun_prop
    rw [intervalIntegral.integral_ofReal] at hC
    have hR : ∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2 = ∑ k ∈ A, (2 * Real.pi * (k : ℝ)) ^ 2 := by
      exact_mod_cast hC
    rw [hR]
    calc ∑ k ∈ A, (2 * Real.pi * (k : ℝ)) ^ 2
        ≤ ∑ _k ∈ A, (2 * Real.pi * (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_range.mp (hA hk)).le
          gcongr
      _ = (2 * Real.pi * (N : ℝ)) ^ 2 * (A.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Pointwise AM-GM bound on `|h' t|`.
  have hpiN_pos : 0 < 2 * Real.pi * (N : ℝ) := by positivity
  have hh'_le : ∀ t : ℝ, |h' t| ≤ (2 * Real.pi * (N : ℝ)) * h t + (2 * Real.pi * (N : ℝ))⁻¹ * ‖S' t‖ ^ 2 := by
    intro t
    have hcs : |h' t| ≤ 2 * ‖S t‖ * ‖S' t‖ := by
      have hsq : (h' t) ^ 2 ≤ (2 * ‖S t‖ * ‖S' t‖) ^ 2 := by
        dsimp only [h']
        have h1 : ‖S t‖ ^ 2 = (S t).re ^ 2 + (S t).im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have h2 : ‖S' t‖ ^ 2 = (S' t).re ^ 2 + (S' t).im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have h3 : (2 * ‖S t‖ * ‖S' t‖) ^ 2 = 4 * ‖S t‖ ^ 2 * ‖S' t‖ ^ 2 := by ring
        rw [h3, h1, h2]
        nlinarith [sq_nonneg ((S t).re * (S' t).im - (S t).im * (S' t).re)]
      exact abs_le_of_sq_le_sq hsq (by positivity)
    have hamgm : 2 * ‖S t‖ * ‖S' t‖ ≤ (2 * Real.pi * (N : ℝ)) * ‖S t‖ ^ 2 + (2 * Real.pi * (N : ℝ))⁻¹ * ‖S' t‖ ^ 2 := by
      have hsq := sq_nonneg ((2 * Real.pi * (N : ℝ)) * ‖S t‖ - ‖S' t‖)
      have h1 : 2 * (2 * Real.pi * (N : ℝ)) * (‖S t‖ * ‖S' t‖) ≤
          (2 * Real.pi * (N : ℝ)) ^ 2 * ‖S t‖ ^ 2 + ‖S' t‖ ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpiN_pos.le)
      have hl : (2 * Real.pi * (N : ℝ))⁻¹ * (2 * (2 * Real.pi * (N : ℝ)) * (‖S t‖ * ‖S' t‖)) =
          2 * ‖S t‖ * ‖S' t‖ := by field_simp
      have hr : (2 * Real.pi * (N : ℝ))⁻¹ * ((2 * Real.pi * (N : ℝ)) ^ 2 * ‖S t‖ ^ 2 + ‖S' t‖ ^ 2) =
          (2 * Real.pi * (N : ℝ)) * ‖S t‖ ^ 2 + (2 * Real.pi * (N : ℝ))⁻¹ * ‖S' t‖ ^ 2 := by field_simp
      linarith
    exact hcs.trans hamgm
  have hint_h' : ∫ t in (0 : ℝ)..1, |h' t| ≤ 4 * Real.pi * (N : ℝ) * (A.card : ℝ) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      (hh'_cont.abs.intervalIntegrable _ _)
      (((hh_cont.const_mul _).add ((hS'_cont.norm.pow 2).const_mul _)).intervalIntegrable _ _)
      (fun t _ => hh'_le t)
    simp only [Pi.add_apply, Pi.pow_apply] at hmono
    have hint2 : IntervalIntegrable (fun t => (2 * Real.pi * (N : ℝ))⁻¹ * ‖S' t‖ ^ 2) volume 0 1 :=
      ((hS'_cont.norm.pow 2).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((hh_cont.const_mul _).intervalIntegrable _ _) hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_S] at hmono
    have h2 : (2 * Real.pi * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2 ≤
        (2 * Real.pi * (N : ℝ)) * (A.card : ℝ) := by
      calc (2 * Real.pi * (N : ℝ))⁻¹ * ∫ t in (0 : ℝ)..1, ‖S' t‖ ^ 2
          ≤ (2 * Real.pi * (N : ℝ))⁻¹ * ((2 * Real.pi * (N : ℝ)) ^ 2 * (A.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hint_S' (inv_nonneg.mpr hpiN_pos.le)
        _ = (2 * Real.pi * (N : ℝ)) * (A.card : ℝ) := by field_simp
    linarith
  have h1d : 1 / δ = 4 * U ^ 2 := by dsimp only [δ]; field_simp
  calc ∑ u ∈ Uset, ∑ a ∈ Ioo 0 u, h ((a : ℝ) / (u : ℝ))
      ≤ (1 / δ) * (∫ t in (0 : ℝ)..1, h t) + ∫ t in (0 : ℝ)..1, |h' t| := hsum_sobolev
    _ ≤ (4 * U ^ 2) * (A.card : ℝ) + 4 * Real.pi * (N : ℝ) * (A.card : ℝ) := by
        rw [h1d, hint_S]; linarith
    _ = (4 * U ^ 2 + 4 * Real.pi * (N : ℝ)) * (A.card : ℝ) := by ring

end H4LargeSieve
end GallagherLargeSieve

-- ============================================================================
-- Section 4: CRT Period Factorization
-- ============================================================================
section CRTPeriod

open Finset
open scoped Classical

namespace H4CRT

/-- Bounding a `Q`-periodic predicate over `range p` by full periods plus one remainder block. -/
theorem range_periodic_card_le {p Q : ℕ} (hQ : 0 < Q)
    (E : ℕ → Prop)
    (hper : ∀ a b : ℕ, a ≡ b [MOD Q] → (E a ↔ E b)) :
    (((range p).filter E).card : ℝ) ≤
      (p : ℝ) * ((((range Q).filter E).card : ℝ) / (Q : ℝ)) + (Q : ℝ) := by
  let q := p / Q
  have hsub : (range p).filter E ⊆
      ((range q).biUnion fun t => (Ico (t * Q) ((t + 1) * Q)).filter E) ∪ Ico (q * Q) p := by
    intro s hs
    obtain ⟨hs_lt, hEs⟩ := mem_filter.mp hs
    have hs_lt' := mem_range.mp hs_lt
    by_cases hlt : s < q * Q
    · refine mem_union_left _ (mem_biUnion.mpr ⟨s / Q, mem_range.mpr ?_, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, hEs⟩⟩)
      · exact (Nat.div_lt_iff_lt_mul hQ).mpr hlt
      · rw [Nat.mul_comm]; exact Nat.mul_div_le s Q
      · have h1 := Nat.div_add_mod s Q
        have h2 := Nat.mod_lt s hQ
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (s / Q) Q]; omega
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, hs_lt'⟩)
  have hblock : ∀ t : ℕ, ((Ico (t * Q) ((t + 1) * Q)).filter E).card = ((range Q).filter E).card := by
    intro t
    refine Finset.card_nbij (fun s => s - t * Q) ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsI, hEs⟩ := mem_filter.mp (mem_coe.mp hs)
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hsI
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (by dsimp only; rw [Nat.add_mul, Nat.one_mul] at hhi; omega), ?_⟩)
      refine (hper s (s - t * Q) ?_).mp hEs
      have hrec : s = (s - t * Q) + Q * t := by rw [Nat.mul_comm Q t]; omega
      have hmod : ((s - t * Q) + Q * t) % Q = (s - t * Q) % Q := Nat.add_mul_mod_self_left (s - t * Q) Q t
      rw [Nat.ModEq, ← hmod, ← hrec]
    · intro s₁ hs₁ s₂ hs₂ h
      have h1 := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hs₁)).1).1
      have h2 := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hs₂)).1).1
      dsimp only at h; omega
    · intro r hr
      obtain ⟨hr_lt, hEr⟩ := mem_filter.mp hr
      have hr_lt' := mem_range.mp hr_lt
      refine ⟨t * Q + r, mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩, ?_⟩), by dsimp only; omega⟩
      refine (hper r (t * Q + r) ?_).mp hEr
      rw [Nat.ModEq, Nat.mul_comm, Nat.mul_add_mod]
  have hcard_nat : ((range p).filter E).card ≤ q * ((range Q).filter E).card + Q := by
    calc ((range p).filter E).card
        ≤ (((range q).biUnion fun t => (Ico (t * Q) ((t + 1) * Q)).filter E) ∪ Ico (q * Q) p).card :=
          Finset.card_le_card hsub
      _ ≤ ((range q).biUnion fun t => (Ico (t * Q) ((t + 1) * Q)).filter E).card + (Ico (q * Q) p).card :=
          Finset.card_union_le _ _
      _ ≤ (∑ t ∈ range q, ((Ico (t * Q) ((t + 1) * Q)).filter E).card) + (p - q * Q) := by
          gcongr
          · exact Finset.card_biUnion_le
          · rw [Nat.card_Ico]
      _ = q * ((range Q).filter E).card + (p - q * Q) := by
          simp_rw [hblock]; rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ q * ((range Q).filter E).card + Q := by
          have hdm := Nat.div_add_mod p Q
          have hrm := Nat.mod_lt p hQ
          dsimp only [q]; rw [Nat.mul_comm (p / Q) Q]; omega
  have hqQ : (q : ℝ) * (Q : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (show q * Q ≤ p by dsimp [q]; rw [Nat.mul_comm]; exact Nat.mul_div_le p Q)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hq_le : (q : ℝ) ≤ (p : ℝ) / (Q : ℝ) := (le_div_iff₀ hQ_pos).mpr hqQ
  calc (((range p).filter E).card : ℝ)
      ≤ (q : ℝ) * (((range Q).filter E).card : ℝ) + (Q : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ ((p : ℝ) / (Q : ℝ)) * (((range Q).filter E).card : ℝ) + (Q : ℝ) := by gcongr
    _ = (p : ℝ) * ((((range Q).filter E).card : ℝ) / (Q : ℝ)) + (Q : ℝ) := by ring

/-- Exact CRT factorization of periodic bad residue density across `M0` and pairwise coprime moduli `u : Fin m → ℕ`. -/
theorem crt_prod_card {m M0 : ℕ} (hM0 : 0 < M0) (u : Fin m → ℕ)
    (hu_pos : ∀ i, 0 < u i)
    (hu_cop_M0 : ∀ i, Nat.Coprime (u i) M0)
    (hu_pw : Pairwise (fun i j => Nat.Coprime (u i) (u j)))
    (E : Fin m → ℕ → ℕ → Prop)
    (hE_per : ∀ i s₁ s₂ r₁ r₂, s₁ ≡ s₂ [MOD M0] → r₁ ≡ r₂ [MOD u i] → (E i s₁ r₁ ↔ E i s₂ r₂)) :
    (((range (M0 * ∏ i : Fin m, u i)).filter fun s => ∀ i, E i s s).card : ℝ) /
      ((M0 * ∏ i : Fin m, u i : ℕ) : ℝ) =
    (∑ s0 ∈ range M0, ∏ i : Fin m,
      (((range (u i)).filter fun r => E i s0 r).card : ℝ) / (u i : ℝ)) / (M0 : ℝ) := by
  -- Build CRT bijection `range (M0 * ∏ u) ≃ range M0 × Fintype.piFinset (fun i => range (u i))` by induction on `m`.
  have hbij_nat : ∀ (k : ℕ) (M : ℕ) (hM : 0 < M) (v : Fin k → ℕ)
      (hv_pos : ∀ i, 0 < v i)
      (hv_cop_M : ∀ i, Nat.Coprime (v i) M)
      (hv_pw : Pairwise (fun i j => Nat.Coprime (v i) (v j)))
      (P : ℕ → Prop) (hP_per : ∀ a b, a ≡ b [MOD M] → (P a ↔ P b))
      (F : Fin k → ℕ → ℕ → Prop)
      (hF_per : ∀ i s₁ s₂ r₁ r₂, s₁ ≡ s₂ [MOD M] → r₁ ≡ r₂ [MOD v i] → (F i s₁ r₁ ↔ F i s₂ r₂)),
      ((range (M * ∏ i : Fin k, v i)).filter fun s => P s ∧ ∀ i, F i s s).card =
      ∑ s0 ∈ (range M).filter P, ∏ i : Fin k, ((range (v i)).filter fun r => F i s0 r).card := by
    intro k
    induction k with
    | zero =>
      intro M hM v _ _ _ P hP_per F _
      simp
    | succ k ih =>
      intro M hM v hv_pos hv_cop_M hv_pw P hP_per F hF_per
      let M' := M * v 0
      have hM' : 0 < M' := Nat.mul_pos hM (hv_pos 0)
      let v' : Fin k → ℕ := fun i => v i.succ
      have hprod_eq : M * ∏ i : Fin (k + 1), v i = M' * ∏ i : Fin k, v' i := by
        rw [Fin.prod_univ_succ]; dsimp only [M', v']; ring
      have hv'_pos : ∀ i, 0 < v' i := fun i => hv_pos i.succ
      have hv'_cop_M' : ∀ i, Nat.Coprime (v' i) M' := fun i =>
        Nat.Coprime.mul_right (hv_cop_M i.succ) (hv_pw (Fin.succ_ne_zero i))
      have hv'_pw : Pairwise (fun i j => Nat.Coprime (v' i) (v' j)) :=
        fun i j hij => hv_pw (fun h => hij (Fin.succ_injective _ h))
      let P' : ℕ → Prop := fun s => P s ∧ F 0 s s
      have hP'_per : ∀ a b, a ≡ b [MOD M'] → (P' a ↔ P' b) := by
        intro a b hab
        have hM_ab : a ≡ b [MOD M] := hab.of_dvd (dvd_mul_right M (v 0))
        have hv0_ab : a ≡ b [MOD v 0] := hab.of_dvd (dvd_mul_left (v 0) M)
        exact and_congr (hP_per a b hM_ab) (hF_per 0 a b a b hM_ab hv0_ab)
      let F' : Fin k → ℕ → ℕ → Prop := fun i s r => F i.succ s r
      have hF'_per : ∀ i s₁ s₂ r₁ r₂, s₁ ≡ s₂ [MOD M'] → r₁ ≡ r₂ [MOD v' i] → (F' i s₁ r₁ ↔ F' i s₂ r₂) := by
        intro i s₁ s₂ r₁ r₂ hs hr
        exact hF_per i.succ s₁ s₂ r₁ r₂ (hs.of_dvd (dvd_mul_right M (v 0))) hr
      have hflt_eq : ((range (M * ∏ i : Fin (k + 1), v i)).filter fun s => P s ∧ ∀ i, F i s s) =
          (range (M' * ∏ i : Fin k, v' i)).filter fun s => P' s ∧ ∀ i, F' i s s := by
        rw [hprod_eq]
        ext s; simp only [mem_filter, P', F', Fin.forall_fin_succ]; tauto
      rw [hflt_eq]
      have hih := ih M' hM' v' hv'_pos hv'_cop_M' hv'_pw P' hP'_per F' hF'_per
      have hih' : ((range (M' * ∏ i : Fin k, v' i)).filter fun s => P' s ∧ ∀ i, F' i s s).card =
          ∑ s0 ∈ (range M').filter P', ∏ i : Fin k, ((range (v' i)).filter fun r => F' i s0 r).card := by
        convert hih
      rw [hih']
      -- Now split `range (M * v 0)` via binary CRT `Nat.chineseRemainder (hv_cop_M 0).symm`!
      have hcop0 : Nat.Coprime M (v 0) := (hv_cop_M 0).symm
      have hbin : ∑ s' ∈ (range (M * v 0)).filter P',
            ∏ i : Fin k, ((range (v' i)).filter fun r => F' i s' r).card =
          ∑ p ∈ ((range M).filter P).sigma (fun s0 => (range (v 0)).filter fun r0 => F 0 s0 r0),
            ∏ i : Fin k, ((range (v' i)).filter fun r => F' i p.1 r).card := by
        refine Finset.sum_nbij (fun s' => ⟨s' % M, s' % v 0⟩) ?_ ?_ ?_ ?_
        · intro s' hs'
          obtain ⟨hs'_lt, hPs', hF0s'⟩ := mem_filter.mp hs'
          refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hM), ?_⟩,
            mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (hv_pos 0)), ?_⟩⟩
          · exact (hP_per s' (s' % M) (Nat.mod_modEq s' M).symm).mp hPs'
          · exact (hF_per 0 s' (s' % M) s' (s' % v 0) (Nat.mod_modEq s' M).symm (Nat.mod_modEq s' (v 0)).symm).mp hF0s'
        · intro s₁ hs₁ s₂ hs₂ heq
          have hlt1 := mem_range.mp (mem_filter.mp (mem_coe.mp hs₁)).1
          have hlt2 := mem_range.mp (mem_filter.mp (mem_coe.mp hs₂)).1
          have hmodM : s₁ ≡ s₂ [MOD M] := congrArg Sigma.fst heq
          have hmodv : s₁ ≡ s₂ [MOD v 0] := by
            change s₁ % v 0 = s₂ % v 0
            exact congrArg Sigma.snd heq
          have hmodMv : s₁ ≡ s₂ [MOD M * v 0] :=
            (Nat.modEq_and_modEq_iff_modEq_mul hcop0).mp ⟨hmodM, hmodv⟩
          rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmodMv
          exact hmodMv
        · intro p hp
          obtain ⟨hp1, hp2⟩ := mem_sigma.mp hp
          obtain ⟨hp1_lt, hPp1⟩ := mem_filter.mp hp1
          obtain ⟨hp2_lt, hF0p2⟩ := mem_filter.mp hp2
          let sol := Nat.chineseRemainder hcop0 p.1 p.2
          have hsol_lt : sol.1 < M * v 0 := Nat.chineseRemainder_lt_mul hcop0 p.1 p.2 hM.ne' (hv_pos 0).ne'
          refine ⟨sol.1, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr hsol_lt, ?_, ?_⟩), ?_⟩
          · exact (hP_per p.1 sol.1 sol.2.1.symm).mp hPp1
          · exact (hF_per 0 p.1 sol.1 p.2 sol.1 sol.2.1.symm sol.2.2.symm).mp hF0p2
          · ext
            · dsimp only; exact Eq.trans sol.2.1 (Nat.mod_eq_of_lt (mem_range.mp hp1_lt))
            · dsimp only; exact heq_of_eq (Eq.trans sol.2.2 (Nat.mod_eq_of_lt (mem_range.mp hp2_lt)))
        · intro s' _
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1; ext r; simp only [mem_filter, F']
          exact and_congr_right fun _ => hF_per i.succ s' (s' % M) r r (Nat.mod_modEq s' M).symm rfl
      rw [hbin, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s0 _ => ?_
      have hconst : (∑ _s ∈ (range (v 0)).filter (fun r0 => F 0 s0 r0),
          ∏ i : Fin k, ((range (v i.succ)).filter fun r => F i.succ s0 r).card) =
          ((range (v 0)).filter (fun r0 => F 0 s0 r0)).card *
          ∏ i : Fin k, ((range (v i.succ)).filter fun r => F i.succ s0 r).card := by
        rw [Finset.sum_const, smul_eq_mul]
      rw [Fin.prod_univ_succ]
      exact hconst
  have hcard := hbij_nat m M0 hM0 u hu_pos hu_cop_M0 hu_pw (fun _ => True) (fun _ _ _ => Iff.rfl) E hE_per
  have hcard' : ((range (M0 * ∏ i : Fin m, u i)).filter fun s => ∀ i, E i s s).card =
      ∑ s0 ∈ range M0, ∏ i : Fin m, ((range (u i)).filter fun r => E i s0 r).card := by
    have hL : ((range (M0 * ∏ i : Fin m, u i)).filter fun s => ∀ i, E i s s) =
        ((range (M0 * ∏ i : Fin m, u i)).filter fun s => True ∧ ∀ i, E i s s) := by
      ext s; simp only [mem_filter, true_and]
    have hR : range M0 = (range M0).filter (fun _ => True) := by
      ext s; simp only [mem_filter, and_true]
    rw [hL, hR]; convert hcard
  have hcardR : (((range (M0 * ∏ i : Fin m, u i)).filter fun s => ∀ i, E i s s).card : ℝ) =
      ∑ s0 ∈ range M0, ∏ i : Fin m, (((range (u i)).filter fun r => E i s0 r).card : ℝ) := by
    exact_mod_cast hcard'
  have hM0_ne : (M0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0.ne'
  have hprod_ne : (∏ i : Fin m, (u i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hu_pos i).ne'
  rw [hcardR]
  push_cast
  rw [Finset.sum_div]
  have hdiv : ∀ s0 ∈ range M0,
      (∏ i : Fin m, (((range (u i)).filter fun r => E i s0 r).card : ℝ)) / ((M0 : ℝ) * ∏ i : Fin m, (u i : ℝ)) =
      (∏ i : Fin m, (((range (u i)).filter fun r => E i s0 r).card : ℝ) / (u i : ℝ)) / (M0 : ℝ) := by
    intro s0 _
    rw [Finset.prod_div_distrib, div_div, mul_comm (∏ i : Fin m, (u i : ℝ)) (M0 : ℝ)]
  rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div]

end H4CRT
end CRTPeriod


-- ============================================================================
-- Section 5: Frozen-Sieve Replacement, Sampling, Refinement, and Main Theorem
-- ============================================================================
section H4MainSection

open Filter Finset Real Erdos687PrimeBin
open scoped Classical

namespace H4Main

private lemma log_le_rpow_div {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    Real.log L ≤ L ^ p / p := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL p)
  rw [Real.log_rpow hL] at h1
  rw [le_div_iff₀ hp]
  linarith only [h1]

private lemma tendsto_w_atTop :
    Tendsto (fun z : ℝ => Real.log z / (Real.log (Real.log z)) ^ 2) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_log_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 16] with z hz
  have hL : 0 < Real.log z := by linarith only [hz]
  have hlogL : 0 < Real.log (Real.log z) := Real.log_pos (by linarith only [hz])
  have hle := log_le_rpow_div hL (by norm_num : (0 : ℝ) < 1 / 4)
  have hsq : (Real.log (Real.log z)) ^ 2 ≤ 16 * (Real.log z) ^ ((1 : ℝ) / 2) := by
    have h1 : (Real.log (Real.log z)) ^ 2 ≤ ((Real.log z) ^ ((1 : ℝ) / 4) / (1 / 4)) ^ 2 :=
      pow_le_pow_left₀ hlogL.le hle 2
    calc (Real.log (Real.log z)) ^ 2 ≤ 16 * ((Real.log z) ^ ((1 : ℝ) / 4)) ^ 2 := by linarith only [h1]
      _ = 16 * (Real.log z) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast ((Real.log z) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hL.le]; norm_num
  rw [le_div_iff₀ (sq_pos_of_pos hlogL)]
  calc 1 / 16 * (Real.log z) ^ ((1 : ℝ) / 2) * (Real.log (Real.log z)) ^ 2
      ≤ 1 / 16 * (Real.log z) ^ ((1 : ℝ) / 2) * (16 * (Real.log z) ^ ((1 : ℝ) / 2)) := by gcongr
    _ = (Real.log z) ^ ((1 : ℝ) / 2) * (Real.log z) ^ ((1 : ℝ) / 2) := by ring
    _ = Real.log z := by rw [← Real.rpow_add hL]; norm_num

private lemma modEq_prod_primeFactors_iff {q : ℕ} (hq : Squarefree q) (a : ℕ → ℕ) (h : ℕ)
    (hh : ∀ ℓ ∈ q.primeFactors, h ≡ a ℓ [MOD ℓ]) (n : ℕ) :
    (∀ ℓ ∈ q.primeFactors, n ≡ a ℓ [MOD ℓ]) ↔ n ≡ h [MOD q] := by
  have hprod : ∏ ℓ ∈ q.primeFactors, ℓ = q := Nat.prod_primeFactors_of_squarefree hq
  have hstep : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
      ((∀ ℓ ∈ S, n ≡ h [MOD ℓ]) ↔ n ≡ h [MOD ∏ ℓ ∈ S, ℓ]) := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => simp [Nat.ModEq, Nat.mod_one]
    | cons r T hrT ih =>
      have hr : r.Prime := hS r (mem_cons_self r T)
      have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => hS ℓ (mem_cons_of_mem hℓ)
      have hcop : Nat.Coprime r (∏ ℓ ∈ T, ℓ) :=
        Nat.Coprime.prod_right fun ℓ hℓ => (Nat.coprime_primes hr (hT ℓ hℓ)).2 (fun heq => hrT (heq ▸ hℓ))
      rw [Finset.prod_cons, ← Nat.modEq_and_modEq_iff_modEq_mul hcop, ← ih hT]
      constructor
      · intro hall; exact ⟨hall r (mem_cons_self r T), fun ℓ hℓ => hall ℓ (mem_cons_of_mem hℓ)⟩
      · rintro ⟨hrn, hTn⟩ ℓ hℓ
        rcases mem_cons.mp hℓ with rfl | hℓT
        · exact hrn
        · exact hTn ℓ hℓT
  have hq_iff := hstep q.primeFactors (fun _ hℓ => Nat.prime_of_mem_primeFactors hℓ)
  rw [hprod] at hq_iff
  rw [← hq_iff]
  exact forall₂_congr fun ℓ hℓ =>
    ⟨fun hn => hn.trans (hh ℓ hℓ).symm, fun hn => hn.trans (hh ℓ hℓ)⟩

/-- Unique residue `s < p` solving `hit q + s * q ≡ a p [MOD p]`. -/
private noncomputable def sVal (a hit : ℕ → ℕ) (p q : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (((a p : ZMod p) - (hit q : ZMod p)) * (q : ZMod p)⁻¹).val
  else 0

private lemma sVal_spec {a hit : ℕ → ℕ} {p q : ℕ} (hp : p.Prime) (hqp : q.Coprime p) :
    sVal a hit p q < p ∧
    (hit q : ZMod p) = (a p : ZMod p) - (sVal a hit p q : ZMod p) * (q : ZMod p) ∧
    hit q + sVal a hit p q * q ≡ a p [MOD p] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hq_ne : (q : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact hp.not_dvd_one (hqp.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  have hs_def : sVal a hit p q = (((a p : ZMod p) - (hit q : ZMod p)) * (q : ZMod p)⁻¹).val := by
    unfold sVal; rw [dif_pos hp]
  have hs_lt : sVal a hit p q < p := by rw [hs_def]; exact ZMod.val_lt _
  have hs_cast : (sVal a hit p q : ZMod p) = ((a p : ZMod p) - (hit q : ZMod p)) * (q : ZMod p)⁻¹ := by
    rw [hs_def, ZMod.natCast_zmod_val]
  have hzmod : (hit q : ZMod p) = (a p : ZMod p) - (sVal a hit p q : ZMod p) * (q : ZMod p) := by
    rw [hs_cast, mul_assoc, inv_mul_cancel₀ hq_ne, mul_one]; ring
  have hmod : hit q + sVal a hit p q * q ≡ a p [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [hzmod]; ring
  exact ⟨hs_lt, hzmod, hmod⟩

private noncomputable def bVal (a hit : ℕ → ℕ) (u q : ℕ) : ℕ := sVal a hit u q

private lemma bVal_congr {a hit : ℕ → ℕ} {u q₁ q₂ : ℕ} (hu : u.Prime)
    (hq : q₁ % u = q₂ % u) (hh : hit q₁ % u = hit q₂ % u) :
    bVal a hit u q₁ = bVal a hit u q₂ := by
  haveI : Fact u.Prime := ⟨hu⟩
  unfold bVal sVal
  rw [dif_pos hu, dif_pos hu]
  have hqZ : (q₁ : ZMod u) = (q₂ : ZMod u) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hq
  have hhZ : (hit q₁ : ZMod u) = (hit q₂ : ZMod u) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  rw [hqZ, hhZ]

/-- Step 1: Express `cnt (p * q)` and `cnt (p * q * u)` as ranges over `k < K_pq` using frozen `q0`. -/
private lemma cnt_eq_frozen_range {Y : ℕ} {Qs : Finset ℕ} {a hit : ℕ → ℕ} {q0 p q u : ℕ}
    (hp : p.Prime) (hu : u.Prime) (hq_sqf : Squarefree q)
    (hqp : q.Coprime p) (hqu : q.Coprime u)
    (hhit_lo : 1 ≤ hit q) (hhit_hi : hit q ≤ q)
    (hhit_a : ∀ ℓ ∈ q.primeFactors, hit q ≡ a ℓ [MOD ℓ])
    (hq_M0 : q ≡ q0 [MOD ∏ t ∈ Qs, t]) (hhit_M0 : hit q ≡ hit q0 [MOD ∏ t ∈ Qs, t])
    (hpq_le_Y : p * q ≤ Y) :
    let s := sVal a hit p q
    let b := bVal a hit u q
    let n0 := hit q + s * q
    let K_pq := (Y - n0) / (p * q) + 1
    let I : ℕ → ℕ → Prop := fun s' k => ∀ t ∈ Qs, ¬ (hit q0 + (s' + k * p) * q0 ≡ a t [MOD t])
    let cnt := fun d : ℕ => ((Icc 1 Y).filter fun n =>
      (∀ ℓ ∈ d.primeFactors, n ≡ a ℓ [MOD ℓ]) ∧ ∀ t ∈ Qs, ¬ (n ≡ a t [MOD t])).card
    1 ≤ n0 ∧ n0 ≤ p * q ∧ Y / (p * q) ≤ K_pq ∧
    (K_pq : ℝ) ≤ (Y : ℝ) / ((p : ℝ) * (q : ℝ)) + 1 ∧
    cnt (p * q) = ((range K_pq).filter fun k => I s k).card ∧
    cnt (p * q * u) = ((range K_pq).filter fun k => s + k * p ≡ b [MOD u] ∧ I s k).card := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_sqf.ne_zero
  have hpq_pos : 0 < p * q := Nat.mul_pos hp.pos hq_pos
  obtain ⟨hs_lt, _, hs_mod⟩ := sVal_spec hp hqp
  obtain ⟨hb_lt, _, hb_mod⟩ := sVal_spec hu hqu
  set s := sVal a hit p q
  set b := bVal a hit u q
  set n0 := hit q + s * q
  set K_pq := (Y - n0) / (p * q) + 1
  have hn0_lo : 1 ≤ n0 := by omega
  have hn0_hi : n0 ≤ p * q := by
    have h1 : s + 1 ≤ p := hs_lt
    have h2 : (s + 1) * q ≤ p * q := Nat.mul_le_mul_right q h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    dsimp [n0]; omega
  have hK_ge : Y / (p * q) ≤ K_pq := by
    have h1 : Y - p * q ≤ Y - n0 := Nat.sub_le_sub_left hn0_hi Y
    have h2 : (Y - p * q) / (p * q) + 1 = Y / (p * q) := by
      have : Y = (Y - p * q) + p * q := (Nat.sub_add_cancel hpq_le_Y).symm
      conv_rhs => rw [this, Nat.add_div_right _ hpq_pos]
    calc Y / (p * q) = (Y - p * q) / (p * q) + 1 := h2.symm
      _ ≤ (Y - n0) / (p * q) + 1 := Nat.add_le_add_right (Nat.div_le_div_right h1) 1
  have hK_le : (K_pq : ℝ) ≤ (Y : ℝ) / ((p : ℝ) * (q : ℝ)) + 1 := by
    have h1 : ((Y - n0) / (p * q) : ℕ) ≤ Y / (p * q) := Nat.div_le_div_right (Nat.sub_le Y n0)
    have h2 : (((Y - n0) / (p * q) : ℕ) : ℝ) ≤ (Y : ℝ) / ((p : ℝ) * (q : ℝ)) := by
      have h3 : (Y / (p * q) : ℕ) * (p * q) ≤ Y := Nat.div_mul_le_self Y (p * q)
      have h4 : ((Y / (p * q) : ℕ) : ℝ) * ((p : ℝ) * (q : ℝ)) ≤ (Y : ℝ) := by exact_mod_cast h3
      have h5 : ((Y / (p * q) : ℕ) : ℝ) ≤ (Y : ℝ) / ((p : ℝ) * (q : ℝ)) :=
        (le_div_iff₀ (by exact_mod_cast hpq_pos)).mpr h4
      exact (Nat.cast_le.mpr h1).trans h5
    dsimp only [K_pq]; push_cast; linarith
  have hcong_pq : ∀ n : ℕ, (∀ ℓ ∈ (p * q).primeFactors, n ≡ a ℓ [MOD ℓ]) ↔ n ≡ n0 [MOD p * q] := by
    intro n
    rw [Nat.primeFactors_mul hp.ne_zero hq_pos.ne', hp.primeFactors, Finset.singleton_union]
    have h1 : (∀ ℓ ∈ insert p q.primeFactors, n ≡ a ℓ [MOD ℓ]) ↔
        n ≡ a p [MOD p] ∧ ∀ ℓ ∈ q.primeFactors, n ≡ a ℓ [MOD ℓ] := by
      simp [or_imp, forall_and]
    rw [h1, modEq_prod_primeFactors_iff hq_sqf a (hit q) hhit_a n,
      ← Nat.modEq_and_modEq_iff_modEq_mul hqp.symm]
    have hn0_q : n0 ≡ hit q [MOD q] := by
      dsimp only [n0]; rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    exact and_congr
      ⟨fun h => h.trans hs_mod.symm, fun h => h.trans hs_mod⟩
      ⟨fun h => h.trans hn0_q.symm, fun h => h.trans hn0_q⟩
  have hQs_equiv : ∀ k : ℕ,
      (∀ t ∈ Qs, ¬ (n0 + k * (p * q) ≡ a t [MOD t])) ↔
      (∀ t ∈ Qs, ¬ (hit q0 + (s + k * p) * q0 ≡ a t [MOD t])) := by
    intro k
    refine forall₂_congr fun t ht => ?_
    have ht_dvd : t ∣ ∏ t' ∈ Qs, t' := Finset.dvd_prod_of_mem _ ht
    have hq_t : q ≡ q0 [MOD t] := hq_M0.of_dvd ht_dvd
    have hh_t : hit q ≡ hit q0 [MOD t] := hhit_M0.of_dvd ht_dvd
    have heq_n : n0 + k * (p * q) = hit q + (s + k * p) * q := by dsimp only [n0]; ring
    have hmod_t : n0 + k * (p * q) ≡ hit q0 + (s + k * p) * q0 [MOD t] := by
      rw [heq_n]
      exact hh_t.add (Nat.ModEq.mul_left (s + k * p) hq_t)
    exact not_congr ⟨fun h => hmod_t.symm.trans h, fun h => hmod_t.trans h⟩
  have hbij_pq : ∀ (P_n : ℕ → Prop) (P_k : ℕ → Prop),
      (∀ k : ℕ, P_n (n0 + k * (p * q)) ↔ P_k k) →
      ((Icc 1 Y).filter fun n => n ≡ n0 [MOD p * q] ∧ P_n n).card =
      ((range K_pq).filter fun k => P_k k).card := by
    intro P_n P_k hP
    refine Finset.card_nbij' (fun n => (n - n0) / (p * q)) (fun k => n0 + k * (p * q)) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hmod, hPn⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnY⟩ := mem_Icc.mp hnI
      have hn_ge : n0 ≤ n := by
        by_contra hlt
        have hdvd : p * q ∣ n0 - n := (Nat.modEq_iff_dvd' (by omega)).mp hmod
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      have hdvd : p * q ∣ n - n0 := (Nat.modEq_iff_dvd' hn_ge).mp hmod.symm
      have hrec : n0 + ((n - n0) / (p * q)) * (p * q) = n := by
        rw [Nat.mul_comm, Nat.mul_div_cancel' hdvd]; omega
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩)
      · dsimp only [K_pq]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hnY n0))
      · exact (hP _).mp (by rwa [hrec])
    · intro k hk
      obtain ⟨hk_lt, hPk⟩ := mem_filter.mp hk
      have hk_le : k ≤ (Y - n0) / (p * q) := Nat.lt_succ_iff.mp (mem_range.mp hk_lt)
      have hle_Y : n0 + k * (p * q) ≤ Y := by
        have h1 : k * (p * q) ≤ ((Y - n0) / (p * q)) * (p * q) := Nat.mul_le_mul_right _ hk_le
        have h2 : ((Y - n0) / (p * q)) * (p * q) ≤ Y - n0 := Nat.div_mul_le_self (Y - n0) (p * q)
        omega
      show n0 + k * (p * q) ∈ (Icc 1 Y).filter _
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hle_Y⟩, ?_, (hP k).mpr hPk⟩
      rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    · intro n hn
      obtain ⟨hnI, hmod, _⟩ := mem_filter.mp (mem_coe.mp hn)
      obtain ⟨hn1, _⟩ := mem_Icc.mp hnI
      have hn_ge : n0 ≤ n := by
        by_contra hlt
        have hdvd : p * q ∣ n0 - n := (Nat.modEq_iff_dvd' (by omega)).mp hmod
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      have hdvd : p * q ∣ n - n0 := (Nat.modEq_iff_dvd' hn_ge).mp hmod.symm
      dsimp only
      rw [Nat.mul_comm _ (p * q), Nat.mul_div_cancel' hdvd]; omega
    · intro k _
      dsimp only
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel k hpq_pos]
  have hcnt_pq :
      ((Icc 1 Y).filter fun n =>
        (∀ ℓ ∈ (p * q).primeFactors, n ≡ a ℓ [MOD ℓ]) ∧ ∀ t ∈ Qs, ¬ (n ≡ a t [MOD t])).card =
      ((range K_pq).filter fun k => ∀ t ∈ Qs, ¬ (hit q0 + (s + k * p) * q0 ≡ a t [MOD t])).card := by
    have hflt : ((Icc 1 Y).filter fun n =>
        (∀ ℓ ∈ (p * q).primeFactors, n ≡ a ℓ [MOD ℓ]) ∧ ∀ t ∈ Qs, ¬ (n ≡ a t [MOD t])) =
        (Icc 1 Y).filter fun n => n ≡ n0 [MOD p * q] ∧ ∀ t ∈ Qs, ¬ (n ≡ a t [MOD t]) := by
      ext n; simp only [mem_filter]; exact and_congr_right fun _ => and_congr_left fun _ => hcong_pq n
    rw [hflt]
    convert hbij_pq (fun n => ∀ t ∈ Qs, ¬ (n ≡ a t [MOD t])) (fun k => ∀ t ∈ Qs, ¬ (hit q0 + (s + k * p) * q0 ≡ a t [MOD t])) hQs_equiv
  have hcnt_pqu :
      ((Icc 1 Y).filter fun n =>
        (∀ ℓ ∈ (p * q * u).primeFactors, n ≡ a ℓ [MOD ℓ]) ∧ ∀ t ∈ Qs, ¬ (n ≡ a t [MOD t])).card =
      ((range K_pq).filter fun k => s + k * p ≡ b [MOD u] ∧
        ∀ t ∈ Qs, ¬ (hit q0 + (s + k * p) * q0 ≡ a t [MOD t])).card := by
    have hcong_pqu : ∀ n : ℕ, (∀ ℓ ∈ (p * q * u).primeFactors, n ≡ a ℓ [MOD ℓ]) ↔
        n ≡ n0 [MOD p * q] ∧ n ≡ a u [MOD u] := by
      intro n
      rw [Nat.primeFactors_mul hpq_pos.ne' hu.ne_zero, hu.primeFactors]
      have h1 : (∀ ℓ ∈ (p * q).primeFactors ∪ {u}, n ≡ a ℓ [MOD ℓ]) ↔
          (∀ ℓ ∈ (p * q).primeFactors, n ≡ a ℓ [MOD ℓ]) ∧ n ≡ a u [MOD u] := by
        simp only [mem_union, mem_singleton, or_imp, forall_and, forall_eq]
      rw [h1, hcong_pq n]
    have hflt : ((Icc 1 Y).filter fun n =>
        (∀ ℓ ∈ (p * q * u).primeFactors, n ≡ a ℓ [MOD ℓ]) ∧ ∀ t ∈ Qs, ¬ (n ≡ a t [MOD t])) =
        (Icc 1 Y).filter fun n => n ≡ n0 [MOD p * q] ∧ (n ≡ a u [MOD u] ∧ ∀ t ∈ Qs, ¬ (n ≡ a t [MOD t])) := by
      ext n; simp only [mem_filter]; rw [hcong_pqu n]; tauto
    rw [hflt]
    have hku : ∀ k : ℕ, (n0 + k * (p * q) ≡ a u [MOD u] ∧ ∀ t ∈ Qs, ¬ (n0 + k * (p * q) ≡ a t [MOD t])) ↔
        (s + k * p ≡ b [MOD u] ∧ ∀ t ∈ Qs, ¬ (hit q0 + (s + k * p) * q0 ≡ a t [MOD t])) := by
      intro k
      refine and_congr ?_ (hQs_equiv k)
      have heq_n : n0 + k * (p * q) = hit q + (s + k * p) * q := by dsimp only [n0]; ring
      rw [heq_n]
      have : Fact u.Prime := ⟨hu⟩
      have hq_ne : (q : ZMod u) ≠ 0 := by
        intro h0
        have hd : u ∣ q := (ZMod.natCast_eq_zero_iff q u).mp h0
        exact hu.not_dvd_one (hqu.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
      rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
      have hbmodZ : (hit q : ZMod u) + (b : ZMod u) * (q : ZMod u) = (a u : ZMod u) := by
        dsimp only [b, bVal]
        have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb_mod
        simpa using this
      push_cast
      constructor
      · intro h
        have h1 : ((s : ZMod u) + (k : ZMod u) * (p : ZMod u)) * (q : ZMod u) = (b : ZMod u) * (q : ZMod u) := by
          linear_combination h - hbmodZ
        exact mul_right_cancel₀ hq_ne h1
      · intro h
        rw [h]; exact hbmodZ
    convert hbij_pq (fun n => n ≡ a u [MOD u] ∧ ∀ t ∈ Qs, ¬ (n ≡ a t [MOD t]))
      (fun k => s + k * p ≡ b [MOD u] ∧ ∀ t ∈ Qs, ¬ (hit q0 + (s + k * p) * q0 ≡ a t [MOD t])) hku
  exact ⟨hn0_lo, hn0_hi, hK_ge, hK_le, hcnt_pq, hcnt_pqu⟩

/-- Bound the `Ico N0 K_pq` progression-restricted tail count via `selberg_progression_upper`. -/
private lemma tail_mod_card_le {w M Cs : ℝ} {N0 K_pq p q0 hq0 s u b : ℕ} {a : ℕ → ℕ}
    (hu : u.Prime) (hpu : p.Coprime u)
    (hsel : ∀ (J N : ℕ) (b0 step : ℕ), ((N - J : ℕ) : ℝ) ≤ M →
      (∀ t ∈ Nat.primesLE ⌊w⌋₊, step.Coprime t) →
      (((Ico J N).filter fun j : ℕ =>
        ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬ (b0 + step * j ≡ a t [MOD t])).card : ℝ) ≤
      Cs * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹))
    (hcop_pq : ∀ t ∈ Nat.primesLE ⌊w⌋₊, (p * q0).Coprime t)
    (hu_gt_w : ⌊w⌋₊ < u)
    (hlen : (((K_pq / u + 1) - (N0 / u) : ℕ) : ℝ) ≤ M) :
    (((Ico N0 K_pq).filter fun k => s + k * p ≡ b [MOD u] ∧
      ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬ (hq0 + (s + k * p) * q0 ≡ a t [MOD t])).card : ℝ) ≤
    Cs * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹) := by
  haveI : Fact u.Prime := ⟨hu⟩
  have hp_ne : (p : ZMod u) ≠ 0 := by
    intro h0
    have hd : u ∣ p := (ZMod.natCast_eq_zero_iff p u).mp h0
    exact hu.not_dvd_one (hpu.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  let r0 : ℕ := (((b : ZMod u) - (s : ZMod u)) * (p : ZMod u)⁻¹).val
  have hr0_lt : r0 < u := ZMod.val_lt _
  have hmod_iff : ∀ k : ℕ, s + k * p ≡ b [MOD u] ↔ k % u = r0 := by
    intro k
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hr0_cast : (r0 : ZMod u) = ((b : ZMod u) - (s : ZMod u)) * (p : ZMod u)⁻¹ := ZMod.natCast_zmod_val _
    constructor
    · intro h
      have hkZ : (k : ZMod u) = (r0 : ZMod u) := by
        rw [hr0_cast]
        have h1 : (k : ZMod u) * (p : ZMod u) = (b : ZMod u) - (s : ZMod u) := eq_sub_of_add_eq' h
        calc (k : ZMod u) = (k : ZMod u) * (p : ZMod u) * (p : ZMod u)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hp_ne, mul_one]
          _ = ((b : ZMod u) - (s : ZMod u)) * (p : ZMod u)⁻¹ := by rw [h1]
      have hmod : k ≡ r0 [MOD u] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hkZ
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr0_lt] at hmod
      exact hmod
    · intro hk
      have hkZ : (k : ZMod u) = (r0 : ZMod u) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hk.trans (Nat.mod_eq_of_lt hr0_lt).symm)
      rw [hkZ, hr0_cast, mul_assoc, inv_mul_cancel₀ hp_ne, mul_one, add_sub_cancel]
  have hcard_le :
      ((Ico N0 K_pq).filter fun k => s + k * p ≡ b [MOD u] ∧
        ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬ (hq0 + (s + k * p) * q0 ≡ a t [MOD t])).card ≤
      ((Ico (N0 / u) (K_pq / u + 1)).filter fun j =>
        ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬ ((hq0 + (s + r0 * p) * q0) + (u * p * q0) * j ≡ a t [MOD t])).card := by
    refine Finset.card_le_card_of_injOn (fun k => k / u) ?_ ?_
    · intro k hk
      obtain ⟨hkI, hmod, havoid⟩ := mem_filter.mp hk
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hkI
      have hrem : k % u = r0 := (hmod_iff k).mp hmod
      have hrec : k = r0 + u * (k / u) := by
        have := Nat.div_add_mod k u; omega
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.div_le_div_right hlo,
        Nat.lt_succ_of_le (Nat.div_le_div_right hhi.le)⟩, ?_⟩)
      intro t ht
      have heq : (hq0 + (s + r0 * p) * q0) + (u * p * q0) * (k / u) = hq0 + (s + k * p) * q0 := by
        conv_rhs => rw [hrec]
        ring
      rw [heq]; exact havoid t ht
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (hmod_iff k₁).mp (mem_filter.mp (mem_coe.mp hk₁)).2.1
      have h2 := (hmod_iff k₂).mp (mem_filter.mp (mem_coe.mp hk₂)).2.1
      have hd1 := Nat.div_add_mod k₁ u
      have hd2 := Nat.div_add_mod k₂ u
      dsimp only at heq
      rw [← hd1, ← hd2, heq, h1, h2]
  have hcop_step : ∀ t ∈ Nat.primesLE ⌊w⌋₊, (u * p * q0).Coprime t := by
    intro t ht
    obtain ⟨ht_le, ht_p⟩ := Nat.mem_primesLE.mp ht
    have hcop_ut : u.Coprime t := (Nat.coprime_primes hu ht_p).2 (by omega)
    rw [mul_assoc]
    exact hcop_ut.mul_left (hcop_pq t ht)
  exact (Nat.cast_le.mpr hcard_le).trans (hsel (N0 / u) (K_pq / u + 1) (hq0 + (s + r0 * p) * q0) (u * p * q0) hlen hcop_step)

/-- Change of variables: `r ↦ ((b - r) * p⁻¹) % u` bijects `range u` and shows bad-residue count is `b`-independent. -/
private lemma shift_variance_eq {u p b : ℕ} (hu : u.Prime) (hpu : p.Coprime u) (A : Finset ℕ) (lam : ℝ) :
    ((range u).filter fun r =>
      lam < |(((A.filter fun k => r + k * p ≡ b [MOD u]).card : ℝ) - (A.card : ℝ) / (u : ℝ))|).card =
    ((range u).filter fun r' =>
      lam < |(((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ))|).card := by
  haveI : Fact u.Prime := ⟨hu⟩
  have hp_ne : (p : ZMod u) ≠ 0 := by
    intro h0
    have hd : u ∣ p := (ZMod.natCast_eq_zero_iff p u).mp h0
    exact hu.not_dvd_one (hpu.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
  let f : ℕ → ℕ := fun r => (((b : ZMod u) - (r : ZMod u)) * (p : ZMod u)⁻¹).val
  let g : ℕ → ℕ := fun r' => ((b : ZMod u) - (r' : ZMod u) * (p : ZMod u)).val
  have hflt : ∀ r : ℕ, A.filter (fun k => r + k * p ≡ b [MOD u]) = A.filter (fun k => k % u = f r) := by
    intro r
    ext k; simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hfr_lt : f r < u := ZMod.val_lt _
    have hfr_cast : (f r : ZMod u) = ((b : ZMod u) - (r : ZMod u)) * (p : ZMod u)⁻¹ := ZMod.natCast_zmod_val _
    constructor
    · intro h
      have hkZ : (k : ZMod u) = (f r : ZMod u) := by
        rw [hfr_cast]
        have h1 : (k : ZMod u) * (p : ZMod u) = (b : ZMod u) - (r : ZMod u) := eq_sub_of_add_eq' h
        calc (k : ZMod u) = (k : ZMod u) * (p : ZMod u) * (p : ZMod u)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hp_ne, mul_one]
          _ = ((b : ZMod u) - (r : ZMod u)) * (p : ZMod u)⁻¹ := by rw [h1]
      have hm : k ≡ f r [MOD u] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hkZ
      rw [Nat.ModEq, Nat.mod_eq_of_lt hfr_lt] at hm
      exact hm
    · intro hk
      have hkZ : (k : ZMod u) = (f r : ZMod u) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hk.trans (Nat.mod_eq_of_lt hfr_lt).symm)
      rw [hkZ, hfr_cast, mul_assoc, inv_mul_cancel₀ hp_ne, mul_one, add_sub_cancel]
  refine Finset.card_nbij' f g ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨_, hcond⟩ := mem_filter.mp hr
    rw [hflt r] at hcond
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), hcond⟩)
  · intro r' hr'
    obtain ⟨hr'_lt, hcond⟩ := mem_filter.mp hr'
    have hfg : f (g r') = r' := by
      dsimp only [f, g]
      rw [ZMod.natCast_zmod_val]
      have h1 : ((b : ZMod u) - ((b : ZMod u) - (r' : ZMod u) * (p : ZMod u))) * (p : ZMod u)⁻¹ = (r' : ZMod u) := by
        rw [sub_sub_cancel, mul_assoc, mul_inv_cancel₀ hp_ne, mul_one]
      rw [h1, ZMod.val_natCast_of_lt (mem_range.mp hr'_lt)]
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩)
    rw [hflt (g r'), hfg]; exact hcond
  · intro r hr
    have hr_lt := mem_range.mp (mem_filter.mp (mem_coe.mp hr)).1
    dsimp only [f, g]
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hp_ne, mul_one, sub_sub_cancel,
      ZMod.val_natCast_of_lt hr_lt]
  · intro r' hr'
    have hr'_lt := mem_range.mp (mem_filter.mp (mem_coe.mp hr')).1
    dsimp only [f, g]
    rw [ZMod.natCast_zmod_val]
    have h1 : ((b : ZMod u) - ((b : ZMod u) - (r' : ZMod u) * (p : ZMod u))) * (p : ZMod u)⁻¹ = (r' : ZMod u) := by
      rw [sub_sub_cancel, mul_assoc, mul_inv_cancel₀ hp_ne, mul_one]
    rw [h1, ZMod.val_natCast_of_lt hr'_lt]

/-- Jensen's inequality for `t ↦ t ^ m` on a nonempty finite set of nonnegative reals. -/
private lemma avg_pow_ge_pow_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (m : ℕ) :
    ((∑ i ∈ s, f i) / (s.card : ℝ)) ^ m ≤ (∑ i ∈ s, f i ^ m) / (s.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ m) := convexOn_pow m
  have hw_nn : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hmem : ∀ i ∈ s, f i ∈ Set.Ici (0 : ℝ) := fun i hi => hf i hi
  have hj := hconv.map_sum_le hw_nn hw_sum hmem
  simp only [smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] at hj
  exact hj

/-- Upper bound on the count of non-injective tuples in `Fintype.piFinset (fun _ : Fin m => Uset)`. -/
private lemma card_noninj_piFinset_le (m : ℕ) (Uset : Finset ℕ) :
    (((Fintype.piFinset fun _ : Fin m => Uset).filter fun uvec => ¬ Function.Injective uvec).card : ℝ) ≤
      (m : ℝ) ^ 2 * (Uset.card : ℝ) ^ (m - 1) := by
  let Ω := Fintype.piFinset fun _ : Fin m => Uset
  let Pairs := (Finset.univ : Finset (Fin m × Fin m)).filter fun ij => ij.1 ≠ ij.2
  have hsub : Ω.filter (fun uvec => ¬ Function.Injective uvec) ⊆
      Pairs.biUnion (fun ij => Ω.filter fun uvec => uvec ij.1 = uvec ij.2) := by
    intro uvec huvec
    obtain ⟨hΩ, hni⟩ := mem_filter.mp huvec
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨i, j, heq, hne⟩ := hni
    exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hne⟩, mem_filter.mpr ⟨hΩ, heq⟩⟩
  have hpair_card : ∀ ij ∈ Pairs, (Ω.filter fun uvec => uvec ij.1 = uvec ij.2).card ≤ Uset.card ^ (m - 1) := by
    intro ij hij
    have hne : ij.1 ≠ ij.2 := (mem_filter.mp hij).2
    let dom := (Finset.univ : Finset (Fin m)).erase ij.1
    have hdom_card : dom.card = m - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : (Ω.filter fun uvec => uvec ij.1 = uvec ij.2).card ≤
        (Fintype.piFinset fun _ : dom => Uset).card := by
      refine Finset.card_le_card_of_injOn (fun uvec => fun x : dom => uvec x.1) ?_ ?_
      · intro uvec huvec
        have hΩ := (mem_filter.mp huvec).1
        exact mem_coe.mpr (Fintype.mem_piFinset.mpr fun x => Fintype.mem_piFinset.mp hΩ x.1)
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (mem_filter.mp (mem_coe.mp hu₁)).2
        have h2 := (mem_filter.mp (mem_coe.mp hu₂)).2
        funext k
        by_cases hk : k = ij.1
        · subst hk
          have hmem2 : ij.2 ∈ dom := Finset.mem_erase.mpr ⟨hne.symm, mem_univ _⟩
          have heq2 : u₁ ij.2 = u₂ ij.2 := congrFun heq ⟨ij.2, hmem2⟩
          rw [h1, h2, heq2]
        · exact congrFun heq ⟨k, Finset.mem_erase.mpr ⟨hk, mem_univ _⟩⟩
    calc (Ω.filter fun uvec => uvec ij.1 = uvec ij.2).card
        ≤ (Fintype.piFinset fun _ : dom => Uset).card := hle
      _ = ∏ _x : dom, Uset.card := Fintype.card_piFinset _
      _ = Uset.card ^ (Fintype.card dom) := by rw [Finset.prod_const, Finset.card_univ]
      _ = Uset.card ^ (m - 1) := by rw [Fintype.card_coe, hdom_card]
  have hnat : (Ω.filter fun uvec => ¬ Function.Injective uvec).card ≤ m ^ 2 * Uset.card ^ (m - 1) := by
    calc (Ω.filter fun uvec => ¬ Function.Injective uvec).card
        ≤ (Pairs.biUnion (fun ij => Ω.filter fun uvec => uvec ij.1 = uvec ij.2)).card := Finset.card_le_card hsub
      _ ≤ ∑ ij ∈ Pairs, (Ω.filter fun uvec => uvec ij.1 = uvec ij.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ Pairs, Uset.card ^ (m - 1) := Finset.sum_le_sum hpair_card
      _ = Pairs.card * Uset.card ^ (m - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m ^ 2 * Uset.card ^ (m - 1) := by
          have hP : Pairs.card ≤ m ^ 2 := by
            calc Pairs.card ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = m ^ 2 := by simp [sq]
          exact Nat.mul_le_mul_right _ hP
  exact_mod_cast hnat

/-- Step 2 (modular): Frozen-sieve tail replacement for a single bad triple `(p, q, u)`. -/
private lemma frozen_discrepancy_step
    {w x δ Cs Qplus : ℝ} {Y q0 p q u : ℕ} {a hit : ℕ → ℕ}
    (hx : 0 < x) (hδ : 0 < δ) (hCs_pos : 0 < Cs) (hw_pos : 0 < w) (hw_ge16 : 16 ≤ w)
    (hx_sel : x ≤ δ / (16 * Cs))
    (hw_rpow : max (8 / x) (max (1 / x) 16) ≤ w ^ ((1 : ℝ) / 400))
    (hY_pos : (0 : ℝ) < (Y : ℝ)) (hQplus_pos : 0 < Qplus)
    (hp_pr : p.Prime) (hu_pr : u.Prime) (hq_sqf : Squarefree q)
    (hcop_pu : p.Coprime u) (hcop_qp : q.Coprime p) (hcop_qu : q.Coprime u)
    (hcop_pq0 : ∀ t ∈ Nat.primesLE ⌊w⌋₊, (p * q0).Coprime t)
    (hu_gt_w : ⌊w⌋₊ < u)
    (hq_le_Qp : (q : ℝ) ≤ Qplus) (hQp_le : Qplus ≤ (1 + x) * (q : ℝ))
    (hhit_lo : 1 ≤ hit q) (hhit_hi : hit q ≤ q)
    (hhit_a : ∀ ℓ ∈ q.primeFactors, hit q ≡ a ℓ [MOD ℓ])
    (hq_M0 : q ≡ q0 [MOD ∏ t ∈ Nat.primesLE ⌊w⌋₊, t])
    (hhit_M0 : hit q ≡ hit q0 [MOD ∏ t ∈ Nat.primesLE ⌊w⌋₊, t])
    (hY_pqu : w ^ ((3 : ℝ) / 400) ≤ (Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ)))
    (hsel : ∀ (M : ℝ) (J N b0 step : ℕ), w ^ ((1 : ℝ) / 400) ≤ M → ((N - J : ℕ) : ℝ) ≤ M →
      (∀ t ∈ Nat.primesLE ⌊w⌋₊, step.Coprime t) →
      (((Ico J N).filter fun j : ℕ =>
        ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬ (b0 + step * j ≡ a t [MOD t])).card : ℝ) ≤
      Cs * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹))
    (hV_pos : 0 < ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹))
    (hbad_ineq :
      let Qs := Nat.primesLE ⌊w⌋₊
      let μ := (Y : ℝ) * ∏ t ∈ Qs, (1 - (t : ℝ)⁻¹)
      let cnt := fun d : ℕ => ((Icc 1 Y).filter fun n =>
        (∀ ℓ ∈ d.primeFactors, n ≡ a ℓ [MOD ℓ]) ∧ ∀ t ∈ Qs, ¬ (n ≡ a t [MOD t])).card
      δ * (μ / ((p : ℝ) * (q : ℝ) * (u : ℝ))) < |(cnt (p * q * u) : ℝ) - (cnt (p * q) : ℝ) / (u : ℝ)|) :
    let Qs := Nat.primesLE ⌊w⌋₊
    let μ := (Y : ℝ) * ∏ t ∈ Qs, (1 - (t : ℝ)⁻¹)
    let N0 := ⌊(Y : ℝ) / ((p : ℝ) * Qplus)⌋₊
    let s := sVal a hit p q
    let b := bVal a hit u q
    let A := (range N0).filter fun k => ∀ t ∈ Qs, ¬ (hit q0 + (s + k * p) * q0 ≡ a t [MOD t])
    (3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (u : ℝ))) <
      |(((A.filter fun k => s + k * p ≡ b [MOD u]).card : ℝ) - (A.card : ℝ) / (u : ℝ))| := by
  dsimp only
  set Qs := Nat.primesLE ⌊w⌋₊
  set V := ∏ t ∈ Qs, (1 - (t : ℝ)⁻¹)
  set μ := (Y : ℝ) * V
  set N0 := ⌊(Y : ℝ) / ((p : ℝ) * Qplus)⌋₊
  set s := sVal a hit p q
  set b := bVal a hit u q
  set I_froz : ℕ → Prop := fun k => ∀ t ∈ Qs, ¬ (hit q0 + (s + k * p) * q0 ≡ a t [MOD t])
  set A := (range N0).filter I_froz
  set cnt := fun d : ℕ => ((Icc 1 Y).filter fun n =>
    (∀ ℓ ∈ d.primeFactors, n ≡ a ℓ [MOD ℓ]) ∧ ∀ t ∈ Qs, ¬ (n ≡ a t [MOD t])).card
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_sqf.ne_zero
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hu_pos_r : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pr.pos
  have hu_ge2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pr.two_le
  have hμ_pos : 0 < μ := mul_pos hY_pos hV_pos
  have hw3_ge : (16 : ℝ) ≤ w ^ ((3 : ℝ) / 400) := by
    have h1 : w ^ ((1 : ℝ) / 400) ≤ w ^ ((3 : ℝ) / 400) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hw_ge16]) (by norm_num)
    exact (((le_max_right _ _).trans (le_max_right _ _)).trans hw_rpow).trans h1
  have hpq_le_Y : p * q ≤ Y := by
    have h1 : (p : ℝ) * (q : ℝ) * (u : ℝ) * 16 ≤ (Y : ℝ) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) * (q : ℝ) * (u : ℝ))).mp (hw3_ge.trans hY_pqu)
      linarith only [this]
    exact_mod_cast (by nlinarith only [h1, hu_ge2, hp_pos_r, hq_pos_r] : (p : ℝ) * (q : ℝ) ≤ (Y : ℝ))
  have hstep1 := cnt_eq_frozen_range (Y := Y) (Qs := Qs) (a := a) (hit := hit) (q0 := q0)
    hp_pr hu_pr hq_sqf hcop_qp hcop_qu hhit_lo hhit_hi hhit_a hq_M0 hhit_M0 hpq_le_Y
  set n0 := hit q + s * q
  set K_pq := (Y - n0) / (p * q) + 1
  have hN0_le_K : N0 ≤ K_pq := by
    have h1 : (Y : ℝ) / ((p : ℝ) * Qplus) ≤ (Y : ℝ) / ((p : ℝ) * (q : ℝ)) :=
      div_le_div_of_nonneg_left hY_pos.le (mul_pos hp_pos_r hq_pos_r) (mul_le_mul_of_nonneg_left hq_le_Qp hp_pos_r.le)
    have h2 : N0 ≤ Y / (p * q) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp_pr.pos hq_pos)).mpr
      have hfl := Nat.floor_le (div_nonneg hY_pos.le (mul_nonneg hp_pos_r.le hQplus_pos.le))
      have h3 : (N0 : ℝ) ≤ (Y : ℝ) / ((p : ℝ) * (q : ℝ)) := hfl.trans h1
      have h4 : (N0 : ℝ) * ((p : ℝ) * (q : ℝ)) ≤ (Y : ℝ) := (le_div_iff₀ (mul_pos hp_pos_r hq_pos_r)).mp h3
      exact_mod_cast h4
    exact h2.trans hstep1.2.2.1
  have hsplit_range : range K_pq = range N0 ∪ Ico N0 K_pq := by
    ext k; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj_range : Disjoint (range N0) (Ico N0 K_pq) := by
    rw [Finset.disjoint_left]; intro k h1 h2; rw [mem_range] at h1; rw [mem_Ico] at h2; omega
  let tail0 := ((Ico N0 K_pq).filter I_froz).card
  let tail_u := ((Ico N0 K_pq).filter fun k => s + k * p ≡ b [MOD u] ∧ I_froz k).card
  have hcnt_pq_split : cnt (p * q) = A.card + tail0 := by
    have h1 : cnt (p * q) = ((range K_pq).filter I_froz).card := hstep1.2.2.2.2.1
    rw [h1, hsplit_range, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj_range.mono (filter_subset _ _) (filter_subset _ _))]
  have hcnt_pqu_split : cnt (p * q * u) = (A.filter fun k => s + k * p ≡ b [MOD u]).card + tail_u := by
    have h1 : cnt (p * q * u) = ((range K_pq).filter fun k => s + k * p ≡ b [MOD u] ∧ I_froz k).card :=
      hstep1.2.2.2.2.2
    rw [h1, hsplit_range, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj_range.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1
    dsimp only [A]
    rw [Finset.filter_filter]; congr 1; refine Finset.filter_congr fun k _ => ?_; tauto
  have hdiff_le : ((K_pq - N0 : ℕ) : ℝ) ≤ x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ))) + 2 := by
    rw [Nat.cast_sub hN0_le_K]
    have hN0_gt : (Y : ℝ) / ((p : ℝ) * Qplus) - 1 < (N0 : ℝ) := by
      have := Nat.lt_floor_add_one ((Y : ℝ) / ((p : ℝ) * Qplus)); linarith only [this]
    have hq_inv : (Y : ℝ) / ((p : ℝ) * (q : ℝ)) - (Y : ℝ) / ((p : ℝ) * Qplus) ≤
        x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ))) := by
      have hQ_sub : Qplus - (q : ℝ) ≤ x * (q : ℝ) := by linarith only [hQp_le]
      have h1 : (Y : ℝ) / ((p : ℝ) * (q : ℝ)) - (Y : ℝ) / ((p : ℝ) * Qplus) =
          (Y : ℝ) * (Qplus - (q : ℝ)) / ((p : ℝ) * (q : ℝ) * Qplus) := by field_simp
      rw [h1]
      calc (Y : ℝ) * (Qplus - (q : ℝ)) / ((p : ℝ) * (q : ℝ) * Qplus)
          ≤ (Y : ℝ) * (x * (q : ℝ)) / ((p : ℝ) * (q : ℝ) * Qplus) := by gcongr
        _ = x * ((Y : ℝ) / ((p : ℝ) * Qplus)) := by field_simp
        _ ≤ x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ))) := by gcongr
    linarith only [hstep1.2.2.2.1, hN0_gt, hq_inv]
  have hx_w1 : w ^ ((1 : ℝ) / 400) ≤ 2 * x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ))) := by
    have h1 : 1 / x ≤ w ^ ((1 : ℝ) / 400) := ((le_max_left _ _).trans (le_max_right _ _)).trans hw_rpow
    have h2 : 1 ≤ x * w ^ ((1 : ℝ) / 400) := by
      have := (div_le_iff₀ hx).mp h1; linarith only [this]
    have hmul : w ^ ((1 : ℝ) / 400) * w ^ ((2 : ℝ) / 400) = w ^ ((3 : ℝ) / 400) := by
      rw [← Real.rpow_add hw_pos]; norm_num
    have h2_ge : w ^ ((1 : ℝ) / 400) ≤ w ^ ((2 : ℝ) / 400) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hw_ge16]) (by norm_num)
    have hwp1 : 0 < w ^ ((1 : ℝ) / 400) := Real.rpow_pos_of_pos hw_pos _
    have hwp3 : 0 < w ^ ((3 : ℝ) / 400) := Real.rpow_pos_of_pos hw_pos _
    calc w ^ ((1 : ℝ) / 400)
        ≤ (x * w ^ ((1 : ℝ) / 400)) * w ^ ((1 : ℝ) / 400) := by nlinarith only [h2, hwp1]
      _ ≤ x * (w ^ ((1 : ℝ) / 400) * w ^ ((2 : ℝ) / 400)) := by
          have hxw : 0 ≤ x * w ^ ((1 : ℝ) / 400) := by positivity
          nlinarith only [h2_ge, hxw]
      _ = x * w ^ ((3 : ℝ) / 400) := by rw [hmul]
      _ ≤ 2 * x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ))) := by
          have hmY := mul_le_mul_of_nonneg_left hY_pqu hx.le
          nlinarith only [hmY, hwp3, hx]
  have h4_le_xY : (4 : ℝ) ≤ x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ))) := by
    have h1 : 8 / x ≤ w ^ ((1 : ℝ) / 400) := (le_max_left _ _).trans hw_rpow
    have h2 : w ^ ((1 : ℝ) / 400) ≤ w ^ ((3 : ℝ) / 400) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hw_ge16]) (by norm_num)
    have h3 : 8 ≤ x * w ^ ((3 : ℝ) / 400) := by
      have := (div_le_iff₀ hx).mp (h1.trans h2); linarith only [this]
    have h4 := mul_le_mul_of_nonneg_left hY_pqu hx.le
    linarith only [h3, h4]
  have h2Cs : 2 * Cs * x ≤ δ / 8 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Cs)).mp hx_sel; linarith only [this]
  have htail0_le : (tail0 : ℝ) / (u : ℝ) ≤ (δ / 8) * (μ / ((p : ℝ) * (q : ℝ) * (u : ℝ))) := by
    let M0_len := 2 * x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ)))
    have hY_div_le : (Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ)) ≤ (Y : ℝ) / ((p : ℝ) * (q : ℝ)) := by
      rw [show (Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ)) = ((Y : ℝ) / ((p : ℝ) * (q : ℝ))) / (u : ℝ) by ring]
      exact div_le_self (by positivity) (by linarith only [hu_ge2])
    have hM0_ge : w ^ ((1 : ℝ) / 400) ≤ M0_len := by
      refine hx_w1.trans ?_
      dsimp only [M0_len]; nlinarith only [hY_div_le, hx]
    have hlen0 : ((K_pq - N0 : ℕ) : ℝ) ≤ M0_len := by
      have hmul := mul_le_mul_of_nonneg_left hY_div_le hx.le
      dsimp only [M0_len]; linarith only [hdiff_le, h4_le_xY, hmul]
    have hsel0 := hsel M0_len N0 K_pq (hit q0 + s * q0) (p * q0) hM0_ge hlen0 hcop_pq0
    have htail0_eq : tail0 = ((Ico N0 K_pq).filter fun j =>
        ∀ t ∈ Qs, ¬ ((hit q0 + s * q0) + (p * q0) * j ≡ a t [MOD t])).card := by
      dsimp only [tail0, I_froz]; congr 1; refine Finset.filter_congr fun j _ => ?_
      have heq : hit q0 + (s + j * p) * q0 = (hit q0 + s * q0) + (p * q0) * j := by ring
      simp_rw [heq]
    rw [htail0_eq]
    calc (((Ico N0 K_pq).filter fun j =>
            ∀ t ∈ Qs, ¬ ((hit q0 + s * q0) + (p * q0) * j ≡ a t [MOD t])).card : ℝ) / (u : ℝ)
        ≤ (Cs * M0_len * V) / (u : ℝ) := div_le_div_of_nonneg_right hsel0 hu_pos_r.le
      _ = (2 * Cs * x) * (μ / ((p : ℝ) * (q : ℝ) * (u : ℝ))) := by dsimp only [M0_len, μ]; ring
      _ ≤ (δ / 8) * (μ / ((p : ℝ) * (q : ℝ) * (u : ℝ))) := mul_le_mul_of_nonneg_right h2Cs (by positivity)
  have htailu_le : (tail_u : ℝ) ≤ (δ / 8) * (μ / ((p : ℝ) * (q : ℝ) * (u : ℝ))) := by
    let Mu_len := 2 * x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ)))
    have hlen_u : (((K_pq / u + 1) - (N0 / u) : ℕ) : ℝ) ≤ Mu_len := by
      have hnat : K_pq / u + 1 - N0 / u ≤ (K_pq - N0) / u + 2 := by
        have h1 : K_pq ≤ N0 + (K_pq - N0) := by omega
        have h2 : K_pq / u ≤ (N0 + (K_pq - N0)) / u := Nat.div_le_div_right h1
        have h3 : (N0 + (K_pq - N0)) / u ≤ N0 / u + (K_pq - N0) / u + 1 := by
          have hu_pos := hu_pr.pos
          have hd1 := Nat.div_add_mod N0 u
          have hd2 := Nat.div_add_mod (K_pq - N0) u
          have hr1 := Nat.mod_lt N0 hu_pos
          have hr2 := Nat.mod_lt (K_pq - N0) hu_pos
          apply (Nat.div_le_iff_le_mul_add_pred hu_pos).mpr
          have : N0 + (K_pq - N0) ≤ u * (N0 / u + (K_pq - N0) / u + 1) + (u - 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
          simpa [Nat.mul_comm] using this
        have h23 : K_pq / u ≤ N0 / u + (K_pq - N0) / u + 1 := h2.trans h3
        apply Nat.sub_le_of_le_add
        calc K_pq / u + 1 ≤ (N0 / u + (K_pq - N0) / u + 1) + 1 := Nat.add_le_add_right h23 1
          _ = ((K_pq - N0) / u + 2) + N0 / u := by ring
      have hdiv_r : (((K_pq - N0) / u : ℕ) : ℝ) ≤ ((K_pq - N0 : ℕ) : ℝ) / (u : ℝ) := by
        rw [le_div_iff₀ hu_pos_r]
        exact_mod_cast Nat.div_mul_le_self (K_pq - N0) u
      have hstep_r : ((K_pq - N0 : ℕ) : ℝ) / (u : ℝ) ≤ x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ))) + 1 := by
        calc ((K_pq - N0 : ℕ) : ℝ) / (u : ℝ)
            ≤ (x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ))) + 2) / (u : ℝ) := div_le_div_of_nonneg_right hdiff_le hu_pos_r.le
          _ = x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ))) + 2 / (u : ℝ) := by ring
          _ ≤ x * ((Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ))) + 1 := by
              have : (2 : ℝ) / (u : ℝ) ≤ 1 := (div_le_one hu_pos_r).mpr hu_ge2
              linarith only [this]
      have hcast : (((K_pq / u + 1) - (N0 / u) : ℕ) : ℝ) ≤ (((K_pq - N0) / u : ℕ) : ℝ) + 2 := by
        exact_mod_cast hnat
      dsimp only [Mu_len]; linarith only [hcast, hdiv_r, hstep_r, h4_le_xY]
    have hsel_u := tail_mod_card_le (w := w) (M := Mu_len) (Cs := Cs) (N0 := N0) (K_pq := K_pq)
      (p := p) (q0 := q0) (hq0 := hit q0) (s := s) (u := u) (b := b) (a := a)
      hu_pr hcop_pu (fun J N b0 step hlen hcop => hsel Mu_len J N b0 step hx_w1 hlen hcop)
      hcop_pq0 hu_gt_w hlen_u
    calc (tail_u : ℝ) ≤ Cs * Mu_len * V := hsel_u
      _ = (2 * Cs * x) * (μ / ((p : ℝ) * (q : ℝ) * (u : ℝ))) := by dsimp only [Mu_len, μ]; ring
      _ ≤ (δ / 8) * (μ / ((p : ℝ) * (q : ℝ) * (u : ℝ))) := mul_le_mul_of_nonneg_right h2Cs (by positivity)
  have hsplit_eq : (cnt (p * q * u) : ℝ) - (cnt (p * q) : ℝ) / (u : ℝ) =
      (((A.filter fun k => s + k * p ≡ b [MOD u]).card : ℝ) - (A.card : ℝ) / (u : ℝ)) +
      ((tail_u : ℝ) - (tail0 : ℝ) / (u : ℝ)) := by
    rw [hcnt_pq_split, hcnt_pqu_split]; push_cast; ring
  have htri := abs_add_le (((A.filter fun k => s + k * p ≡ b [MOD u]).card : ℝ) - (A.card : ℝ) / (u : ℝ))
    ((tail_u : ℝ) - (tail0 : ℝ) / (u : ℝ))
  rw [← hsplit_eq] at htri
  have htail_abs : |(tail_u : ℝ) - (tail0 : ℝ) / (u : ℝ)| ≤ (δ / 4) * (μ / ((p : ℝ) * (q : ℝ) * (u : ℝ))) := by
    have hnn1 : (0 : ℝ) ≤ (tail_u : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (tail0 : ℝ) / (u : ℝ) := by positivity
    have h1 : |(tail_u : ℝ) - (tail0 : ℝ) / (u : ℝ)| ≤ (tail_u : ℝ) + (tail0 : ℝ) / (u : ℝ) := by
      rw [abs_le]; constructor <;> linarith only [hnn1, hnn2]
    linarith only [h1, htailu_le, htail0_le]
  have hQplus_le_q : μ / ((p : ℝ) * Qplus * (u : ℝ)) ≤ μ / ((p : ℝ) * (q : ℝ) * (u : ℝ)) := by
    apply div_le_div_of_nonneg_left hμ_pos.le (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le_Qp hp_pos_r.le) hu_pos_r.le
  have hstep_34 : (3 * δ / 4) * (μ / ((p : ℝ) * (q : ℝ) * (u : ℝ))) <
      |(((A.filter fun k => s + k * p ≡ b [MOD u]).card : ℝ) - (A.card : ℝ) / (u : ℝ))| := by
    linarith only [hbad_ineq, htri, htail_abs]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hQplus_le_q (by positivity)) hstep_34

/-- Step 3 (modular): Large sieve bound on the `Uset`-average of `q_val p s0 u`. -/
private lemma large_sieve_q_avg_step
    {w U K' x δ Cs c0_mert Qplus : ℝ} {Y q0 p s0 : ℕ} {a hit : ℕ → ℕ} {Uset : Finset ℕ}
    (hx : 0 < x) (hδ : 0 < δ) (hCs_pos : 0 < Cs) (hc0_pos : 0 < c0_mert)
    (hK'1 : 1 ≤ K') (hw_ge16 : 16 ≤ w) (hU_lo : w ≤ U)
    (hY_pos : (0 : ℝ) < (Y : ℝ)) (hQplus_pos : 0 < Qplus)
    (hlogw_sq : (Real.log w) ^ 2 / w ^ ((1 : ℝ) / 400) <
      (9 * δ ^ 2 * c0_mert * x) / (4096 * Cs * (K' + 1) * (4 + Real.pi)))
    (hp_pr : p.Prime) (hq0_pos : 0 < q0) (hQp_le2 : Qplus ≤ 2 * (q0 : ℝ))
    (hUset_ge_U : (x / 16) * U / (K' * Real.log w) ≤ (Uset.card : ℝ))
    (hUset_ne : Uset.Nonempty)
    (hUset_spec : ∀ u ∈ Uset, u.Prime ∧ U < (u : ℝ) ∧ (u : ℝ) ≤ 2 * U)
    (hY_div_q0 : ∀ u ∈ Uset, w ^ ((3 : ℝ) / 400) ≤ (Y : ℝ) / ((p : ℝ) * (q0 : ℝ) * (u : ℝ)))
    (hcop_pq0 : ∀ t ∈ Nat.primesLE ⌊w⌋₊, (p * q0).Coprime t)
    (hV_ge_mert : c0_mert / Real.log w ≤ ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹))
    (hsel : ∀ (M : ℝ) (J N b0 step : ℕ), w ^ ((1 : ℝ) / 400) ≤ M → ((N - J : ℕ) : ℝ) ≤ M →
      (∀ t ∈ Nat.primesLE ⌊w⌋₊, step.Coprime t) →
      (((Ico J N).filter fun j : ℕ =>
        ∀ t ∈ Nat.primesLE ⌊w⌋₊, ¬ (b0 + step * j ≡ a t [MOD t])).card : ℝ) ≤
      Cs * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹)) :
    let Qs := Nat.primesLE ⌊w⌋₊
    let V := ∏ t ∈ Qs, (1 - (t : ℝ)⁻¹)
    let μ := (Y : ℝ) * V
    let N0 := ⌊(Y : ℝ) / ((p : ℝ) * Qplus)⌋₊
    let A := (range N0).filter fun k => ∀ t ∈ Qs, ¬ (hit q0 + (s0 + k * p) * q0 ≡ a t [MOD t])
    (∑ u ∈ Uset,
      (((range u).filter fun r' =>
        (3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (u : ℝ))) <
          |(((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ))|).card : ℝ) / (u : ℝ)) /
    (Uset.card : ℝ) ≤ w ^ (-(1 : ℝ) / 200) := by
  dsimp only
  set Qs := Nat.primesLE ⌊w⌋₊
  set V := ∏ t ∈ Qs, (1 - (t : ℝ)⁻¹)
  set μ := (Y : ℝ) * V
  set N0 := ⌊(Y : ℝ) / ((p : ℝ) * Qplus)⌋₊
  set A := (range N0).filter fun k => ∀ t ∈ Qs, ¬ (hit q0 + (s0 + k * p) * q0 ≡ a t [MOD t])
  have hw_pos : 0 < w := by linarith only [hw_ge16]
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith only [hw_ge16])
  have hU_pos : 0 < U := lt_of_lt_of_le hw_pos hU_lo
  have hK'_pos : 0 < K' := by linarith only [hK'1]
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
  have hV_pos : 0 < V := lt_of_lt_of_le (div_pos hc0_pos hlogw_pos) hV_ge_mert
  have hμ_pos : 0 < μ := mul_pos hY_pos hV_pos
  have hUset_card_pos : (0 : ℝ) < (Uset.card : ℝ) := by exact_mod_cast hUset_ne.card_pos
  obtain ⟨u0, hu0⟩ := hUset_ne
  have hY_p0 := hY_div_q0 u0 hu0
  have hu0_spec := hUset_spec u0 hu0
  have hY_pQ_ge : U * w ^ ((3 : ℝ) / 400) / 2 ≤ (Y : ℝ) / ((p : ℝ) * Qplus) := by
    calc U * w ^ ((3 : ℝ) / 400) / 2
        ≤ (u0 : ℝ) * ((Y : ℝ) / ((p : ℝ) * (q0 : ℝ) * (u0 : ℝ))) / 2 := by
          gcongr; exact hu0_spec.2.1.le
      _ = (Y : ℝ) / ((p : ℝ) * (2 * (q0 : ℝ))) := by
          have hu0_ne : (u0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu0_spec.1.ne_zero
          field_simp
      _ ≤ (Y : ℝ) / ((p : ℝ) * Qplus) :=
          div_le_div_of_nonneg_left hY_pos.le (by positivity) (mul_le_mul_of_nonneg_left hQp_le2 hp_pos_r.le)
  have hA_card_le : (A.card : ℝ) ≤ Cs * (μ / ((p : ℝ) * Qplus)) := by
    have hM_ge : w ^ ((1 : ℝ) / 400) ≤ (Y : ℝ) / ((p : ℝ) * Qplus) := by
      have h1 : w ^ ((1 : ℝ) / 400) ≤ w ^ ((3 : ℝ) / 400) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hw_ge16]) (by norm_num)
      calc w ^ ((1 : ℝ) / 400) ≤ 1 * w ^ ((3 : ℝ) / 400) := by linarith only [h1]
        _ ≤ (U / 2) * w ^ ((3 : ℝ) / 400) := by gcongr; linarith only [hw_ge16, hU_lo]
        _ = U * w ^ ((3 : ℝ) / 400) / 2 := by ring
        _ ≤ (Y : ℝ) / ((p : ℝ) * Qplus) := hY_pQ_ge
    have hlen_A : ((N0 - 0 : ℕ) : ℝ) ≤ (Y : ℝ) / ((p : ℝ) * Qplus) := by
      simp only [Nat.sub_zero]; exact Nat.floor_le (by positivity)
    have hselA := hsel ((Y : ℝ) / ((p : ℝ) * Qplus)) 0 N0 (hit q0 + s0 * q0) (p * q0) hM_ge hlen_A hcop_pq0
    have hA_eq : A = (Ico 0 N0).filter fun j =>
        ∀ t ∈ Qs, ¬ ((hit q0 + s0 * q0) + (p * q0) * j ≡ a t [MOD t]) := by
      dsimp only [A]; rw [Nat.Ico_zero_eq_range]; congr 1; ext j
      have heq : hit q0 + (s0 + j * p) * q0 = (hit q0 + s0 * q0) + (p * q0) * j := by ring
      simp_rw [heq]
    rw [hA_eq]
    calc (((Ico 0 N0).filter fun j =>
            ∀ t ∈ Qs, ¬ ((hit q0 + s0 * q0) + (p * q0) * j ≡ a t [MOD t])).card : ℝ)
        ≤ Cs * ((Y : ℝ) / ((p : ℝ) * Qplus)) * V := hselA
      _ = Cs * (μ / ((p : ℝ) * Qplus)) := by dsimp only [μ]; ring
  set Λ : ℝ := (3 * δ / 4) * (μ / ((p : ℝ) * Qplus))
  have hΛ_pos : 0 < Λ := by positivity
  have hcheb : ∀ u ∈ Uset,
      (((range u).filter fun r' =>
        (3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (u : ℝ))) <
          |(((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ))|).card : ℝ) / (u : ℝ) ≤
      (1 / Λ ^ 2) * ((u : ℝ) * ∑ r' ∈ range u,
        (((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2) := by
    intro u hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (hUset_spec u hu).1.pos
    let bad_r := (range u).filter fun r' =>
      (3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (u : ℝ))) <
        |(((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ))|
    have hsum_ge : (bad_r.card : ℝ) * (Λ / (u : ℝ)) ^ 2 ≤
        ∑ r' ∈ range u, (((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2 := by
      calc (bad_r.card : ℝ) * (Λ / (u : ℝ)) ^ 2
          = ∑ _r' ∈ bad_r, (Λ / (u : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r' ∈ bad_r, (((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun r' hr' => ?_
            have hlt := (mem_filter.mp hr').2
            have hΛu : Λ / (u : ℝ) = (3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (u : ℝ))) := by dsimp only [Λ]; ring
            have hsq : ((3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (u : ℝ)))) ^ 2 ≤
                |(((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ))| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlt.le 2
            rw [hΛu]; simpa only [sq_abs] using hsq
        _ ≤ ∑ r' ∈ range u, (((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    change (bad_r.card : ℝ) / (u : ℝ) ≤ _
    have h1 : (bad_r.card : ℝ) / (u : ℝ) * Λ ^ 2 = (u : ℝ) * ((bad_r.card : ℝ) * (Λ / (u : ℝ)) ^ 2) := by
      field_simp
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hΛ_pos), h1]
    exact mul_le_mul_of_nonneg_left hsum_ge hu_pos.le
  have hls := H4LargeSieve.large_sieve_primes (by linarith only [hw_ge16, hU_lo] : (1 : ℝ) ≤ U) A
    (Finset.filter_subset _ _) Uset hUset_spec
  have hsum_q : ∑ u ∈ Uset,
      (((range u).filter fun r' =>
        (3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (u : ℝ))) <
          |(((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ))|).card : ℝ) / (u : ℝ) ≤
      (1 / Λ ^ 2) * ((4 * U ^ 2 + 4 * Real.pi * (N0 : ℝ)) * (A.card : ℝ)) := by
    calc _ ≤ ∑ u ∈ Uset, (1 / Λ ^ 2) * ((u : ℝ) * ∑ r' ∈ range u,
            (((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2) :=
          Finset.sum_le_sum hcheb
      _ = (1 / Λ ^ 2) * ∑ u ∈ Uset, (u : ℝ) * ∑ r' ∈ range u,
            (((A.filter fun k => k % u = r').card : ℝ) - (A.card : ℝ) / (u : ℝ)) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / Λ ^ 2) * ((4 * U ^ 2 + 4 * Real.pi * (N0 : ℝ)) * (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hls (by positivity)
  have hN0_le : (N0 : ℝ) ≤ (Y : ℝ) / ((p : ℝ) * Qplus) := Nat.floor_le (by positivity)
  have hμpQ_pos : 0 < μ / ((p : ℝ) * Qplus) := by positivity
  have hμpQ_ge : U * w ^ ((3 : ℝ) / 400) * V / 2 ≤ μ / ((p : ℝ) * Qplus) := by
    have : μ / ((p : ℝ) * Qplus) = ((Y : ℝ) / ((p : ℝ) * Qplus)) * V := by dsimp only [μ]; ring
    rw [this]
    calc U * w ^ ((3 : ℝ) / 400) * V / 2 = (U * w ^ ((3 : ℝ) / 400) / 2) * V := by ring
      _ ≤ ((Y : ℝ) / ((p : ℝ) * Qplus)) * V := mul_le_mul_of_nonneg_right hY_pQ_ge hV_pos.le
  have hterm1 : 4 * U ^ 2 / ((Uset.card : ℝ) * (μ / ((p : ℝ) * Qplus))) ≤
      128 * K' * (Real.log w) ^ 2 / (c0_mert * x * w ^ ((3 : ℝ) / 400)) := by
    have hden_ge : ((x / 16) * U / (K' * Real.log w)) * (U * w ^ ((3 : ℝ) / 400) * (c0_mert / Real.log w) / 2) ≤
        (Uset.card : ℝ) * (μ / ((p : ℝ) * Qplus)) := by
      apply mul_le_mul hUset_ge_U _ (by positivity) hUset_card_pos.le
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV_ge_mert (by positivity)) (by norm_num)).trans hμpQ_ge
    calc 4 * U ^ 2 / ((Uset.card : ℝ) * (μ / ((p : ℝ) * Qplus)))
        ≤ 4 * U ^ 2 / (((x / 16) * U / (K' * Real.log w)) * (U * w ^ ((3 : ℝ) / 400) * (c0_mert / Real.log w) / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = 128 * K' * (Real.log w) ^ 2 / (c0_mert * x * w ^ ((3 : ℝ) / 400)) := by
          have hU_ne : U ≠ 0 := hU_pos.ne'
          have hlw_ne : Real.log w ≠ 0 := hlogw_pos.ne'
          have hx_ne : x ≠ 0 := hx.ne'
          have hc0_ne : c0_mert ≠ 0 := hc0_pos.ne'
          have hK'_ne : K' ≠ 0 := hK'_pos.ne'
          have hwp_ne : w ^ ((3 : ℝ) / 400) ≠ 0 := (Real.rpow_pos_of_pos hw_pos _).ne'
          field_simp; ring
  have hterm2 : 4 * Real.pi * (N0 : ℝ) / ((Uset.card : ℝ) * (μ / ((p : ℝ) * Qplus))) ≤
      64 * Real.pi * K' * (Real.log w) ^ 2 / (c0_mert * x * w ^ ((3 : ℝ) / 400)) := by
    have hN_div : (N0 : ℝ) / (μ / ((p : ℝ) * Qplus)) ≤ 1 / V := by
      rw [div_le_div_iff₀ hμpQ_pos hV_pos, one_mul]
      calc (N0 : ℝ) * V ≤ ((Y : ℝ) / ((p : ℝ) * Qplus)) * V := mul_le_mul_of_nonneg_right hN0_le hV_pos.le
        _ = μ / ((p : ℝ) * Qplus) := by dsimp only [μ]; ring
    have hw_ge_rpow : w ^ ((3 : ℝ) / 400) ≤ U := by
      have h1 : w ^ ((3 : ℝ) / 400) ≤ w ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hw_ge16]) (by norm_num)
      rw [Real.rpow_one] at h1
      exact h1.trans hU_lo
    have hU_ge_r : (x / 16) * w ^ ((3 : ℝ) / 400) / (K' * Real.log w) ≤ (Uset.card : ℝ) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw_ge_rpow (by positivity)) (by positivity)).trans hUset_ge_U
    have h1 : 4 * Real.pi * (N0 : ℝ) / ((Uset.card : ℝ) * (μ / ((p : ℝ) * Qplus))) =
        (4 * Real.pi / (Uset.card : ℝ)) * ((N0 : ℝ) / (μ / ((p : ℝ) * Qplus))) := by ring
    rw [h1]
    calc (4 * Real.pi / (Uset.card : ℝ)) * ((N0 : ℝ) / (μ / ((p : ℝ) * Qplus)))
        ≤ (4 * Real.pi / ((x / 16) * w ^ ((3 : ℝ) / 400) / (K' * Real.log w))) * (1 / (c0_mert / Real.log w)) := by
          apply mul_le_mul
          · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hU_ge_r
          · exact hN_div.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hV_ge_mert)
          · positivity
          · positivity
      _ = 64 * Real.pi * K' * (Real.log w) ^ 2 / (c0_mert * x * w ^ ((3 : ℝ) / 400)) := by
          have hlw_ne : Real.log w ≠ 0 := hlogw_pos.ne'
          have hx_ne : x ≠ 0 := hx.ne'
          have hc0_ne : c0_mert ≠ 0 := hc0_pos.ne'
          have hK'_ne : K' ≠ 0 := hK'_pos.ne'
          have hwp_ne : w ^ ((3 : ℝ) / 400) ≠ 0 := (Real.rpow_pos_of_pos hw_pos _).ne'
          field_simp; ring
  have hcomb_terms : (4 * U ^ 2 + 4 * Real.pi * (N0 : ℝ)) / ((Uset.card : ℝ) * (μ / ((p : ℝ) * Qplus))) ≤
      256 * (K' + 1) * (4 + Real.pi) * (Real.log w) ^ 2 / (c0_mert * x * w ^ ((3 : ℝ) / 400)) := by
    rw [add_div]
    have hle_sum : 128 * K' * (Real.log w) ^ 2 / (c0_mert * x * w ^ ((3 : ℝ) / 400)) +
        64 * Real.pi * K' * (Real.log w) ^ 2 / (c0_mert * x * w ^ ((3 : ℝ) / 400)) ≤
        256 * (K' + 1) * (4 + Real.pi) * (Real.log w) ^ 2 / (c0_mert * x * w ^ ((3 : ℝ) / 400)) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
      have hlw_nn : 0 ≤ (Real.log w) ^ 2 := sq_nonneg _
      have hcoeff : 128 * K' + 64 * Real.pi * K' ≤ 256 * (K' + 1) * (4 + Real.pi) := by
        nlinarith only [hpi_nn, hK'1]
      calc 128 * K' * (Real.log w) ^ 2 + 64 * Real.pi * K' * (Real.log w) ^ 2
          = (128 * K' + 64 * Real.pi * K') * (Real.log w) ^ 2 := by ring
        _ ≤ 256 * (K' + 1) * (4 + Real.pi) * (Real.log w) ^ 2 := mul_le_mul_of_nonneg_right hcoeff hlw_nn
    exact (add_le_add hterm1 hterm2).trans hle_sum
  have hfrac_simp : (1 / Λ ^ 2) * ((4 * U ^ 2 + 4 * Real.pi * (N0 : ℝ)) * (Cs * (μ / ((p : ℝ) * Qplus)))) / (Uset.card : ℝ) =
      (16 * Cs / (9 * δ ^ 2)) * ((4 * U ^ 2 + 4 * Real.pi * (N0 : ℝ)) / ((Uset.card : ℝ) * (μ / ((p : ℝ) * Qplus)))) := by
    dsimp only [Λ]
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have hμ_ne : μ / ((p : ℝ) * Qplus) ≠ 0 := hμpQ_pos.ne'
    have hUs_ne : (Uset.card : ℝ) ≠ 0 := hUset_card_pos.ne'
    field_simp; ring
  have hsplit_rpow : w ^ ((3 : ℝ) / 400) = w ^ ((1 : ℝ) / 400) * w ^ ((1 : ℝ) / 200) := by
    rw [← Real.rpow_add hw_pos]; norm_num
  calc _ ≤ ((1 / Λ ^ 2) * ((4 * U ^ 2 + 4 * Real.pi * (N0 : ℝ)) * (A.card : ℝ))) / (Uset.card : ℝ) :=
        div_le_div_of_nonneg_right hsum_q hUset_card_pos.le
    _ ≤ ((1 / Λ ^ 2) * ((4 * U ^ 2 + 4 * Real.pi * (N0 : ℝ)) * (Cs * (μ / ((p : ℝ) * Qplus))))) / (Uset.card : ℝ) := by
        gcongr
    _ = (16 * Cs / (9 * δ ^ 2)) * ((4 * U ^ 2 + 4 * Real.pi * (N0 : ℝ)) / ((Uset.card : ℝ) * (μ / ((p : ℝ) * Qplus)))) :=
        hfrac_simp
    _ ≤ (16 * Cs / (9 * δ ^ 2)) * (256 * (K' + 1) * (4 + Real.pi) * (Real.log w) ^ 2 / (c0_mert * x * w ^ ((3 : ℝ) / 400))) :=
        mul_le_mul_of_nonneg_left hcomb_terms (by positivity)
    _ = ((4096 * Cs * (K' + 1) * (4 + Real.pi)) / (9 * δ ^ 2 * c0_mert * x) *
          ((Real.log w) ^ 2 / w ^ ((1 : ℝ) / 400))) * (w ^ ((1 : ℝ) / 200))⁻¹ := by
        rw [hsplit_rpow]; ring
    _ ≤ 1 * (w ^ ((1 : ℝ) / 200))⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hlt := hlogw_sq
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4096 * Cs * (K' + 1) * (4 + Real.pi))] at hlt
        have h1 : (4096 * Cs * (K' + 1) * (4 + Real.pi)) * ((Real.log w) ^ 2 / w ^ ((1 : ℝ) / 400)) ≤
            9 * δ ^ 2 * c0_mert * x := by linarith only [hlt]
        have h2 := (div_le_one (by positivity : (0 : ℝ) < 9 * δ ^ 2 * c0_mert * x)).mpr h1
        have h3 : (4096 * Cs * (K' + 1) * (4 + Real.pi)) / (9 * δ ^ 2 * c0_mert * x) *
            ((Real.log w) ^ 2 / w ^ ((1 : ℝ) / 400)) =
            (4096 * Cs * (K' + 1) * (4 + Real.pi)) * ((Real.log w) ^ 2 / w ^ ((1 : ℝ) / 400)) /
            (9 * δ ^ 2 * c0_mert * x) := by ring
        linarith only [h2, h3]
    _ = w ^ (-(1 : ℝ) / 200) := by
        rw [one_mul, ← Real.rpow_neg hw_pos.le]; norm_num

/-- Step 4 (modular, with opaque `m : ℕ` and opaque `q_val`): Jensen first-moment sampling of `m` distinct primes. -/
private lemma sampling_step
    (m M0 : ℕ) (hm_pos : 0 < m) (hM0_pos : 0 < M0) (hm_exp : (-(1 : ℝ) / 200) * (m : ℕ) = (-7 : ℝ))
    {L w R β : ℝ} {P Uset C : Finset ℕ}
    (hL_pos : 0 < L) (hw_pos : 0 < w) (hR_pos : 0 < R) (hβ : 0 < β)
    (hP_ne : P.Nonempty) (hUset_ne : Uset.Nonempty) (hC_ne : C.Nonempty)
    (hP_hi : ∀ p ∈ P, (p : ℝ) ≤ 2 * R)
    (hU_big : (m : ℝ) ^ 2 / (Uset.card : ℝ) ≤ β ^ m / 4)
    (hL6_w7 : 4 * (L ^ 6 / w ^ 7) < β ^ m / 4)
    (Bad : Finset ((ℕ × ℕ) × ℕ))
    (hBad_sub : Bad ⊆ (P ×ˢ C) ×ˢ Uset)
    (hBad_card : β * (((P ×ˢ C).card : ℝ) * (Uset.card : ℝ)) ≤ (Bad.card : ℝ))
    (q_val : ℕ → ℕ → ℕ → ℝ)
    (hq_val_nn : ∀ p s0 u, 0 ≤ q_val p s0 u)
    (hq_avg_le : ∀ p ∈ P, ∀ s0 ∈ range M0, (∑ u ∈ Uset, q_val p s0 u) / (Uset.card : ℝ) ≤ w ^ (-(1 : ℝ) / 200)) :
    ∃ uvec : Fin m → ℕ, (∀ i, uvec i ∈ Uset) ∧ Function.Injective uvec ∧
      (∑ p ∈ P, (p : ℝ) * ((∑ s0 ∈ range M0, ∏ i : Fin m, q_val p s0 (uvec i)) / (M0 : ℝ))) ≤
        (P.card : ℝ) * R / (2 * L ^ 6) ∧
      (β ^ m / 2) * ((P.card : ℝ) * (C.card : ℝ)) ≤
        (((P ×ˢ C).filter fun pq => ∀ i : Fin m, (pq, uvec i) ∈ Bad).card : ℝ) := by
  have hP_card_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_ne.card_pos
  have hC_card_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC_ne.card_pos
  have hUset_card_pos : (0 : ℝ) < (Uset.card : ℝ) := by exact_mod_cast hUset_ne.card_pos
  let Ω : Finset (Fin m → ℕ) := Fintype.piFinset fun _ : Fin m => Uset
  have hΩ_card : Ω.card = Uset.card ^ m := by
    dsimp only [Ω]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hΩ_card_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [hΩ_card, Nat.cast_pow]; exact pow_pos hUset_card_pos m
  let ρ : ℕ → (Fin m → ℕ) → ℝ := fun p uvec =>
    (∑ s0 ∈ range M0, ∏ i : Fin m, q_val p s0 (uvec i)) / (M0 : ℝ)
  let good_pairs : (Fin m → ℕ) → Finset (ℕ × ℕ) := fun uvec =>
    (P ×ˢ C).filter fun pq => ∀ i : Fin m, (pq, uvec i) ∈ Bad
  let X_val : (Fin m → ℕ) → ℝ := fun uvec =>
    ((good_pairs uvec).card : ℝ) / ((P.card : ℝ) * (C.card : ℝ))
  let Y_pen : (Fin m → ℕ) → ℝ := fun uvec =>
    (if Function.Injective uvec then (0 : ℝ) else 1) +
    (2 * L ^ 6 / ((P.card : ℝ) * R)) * ∑ p ∈ P, (p : ℝ) * ρ p uvec
  -- Average 1: `𝔼[X_val] ≥ β^m` via Jensen.
  have hEX_ge : β ^ m ≤ (∑ uvec ∈ Ω, X_val uvec) / (Ω.card : ℝ) := by
    let deg : ℕ × ℕ → ℝ := fun pq => ((Uset.filter fun u => (pq, u) ∈ Bad).card : ℝ) / (Uset.card : ℝ)
    have hswap : ∑ uvec ∈ Ω, ((good_pairs uvec).card : ℝ) =
        ∑ pq ∈ P ×ˢ C, ((Uset.filter fun u => (pq, u) ∈ Bad).card : ℝ) ^ m := by
      have hnat : ∑ uvec ∈ Ω, (good_pairs uvec).card =
          ∑ pq ∈ P ×ˢ C, (Uset.filter fun u => (pq, u) ∈ Bad).card ^ m := by
        simp_rw [good_pairs, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pq _ => ?_
        rw [← Finset.card_filter]
        have hfilt : Ω.filter (fun uvec => ∀ i : Fin m, (pq, uvec i) ∈ Bad) =
            Fintype.piFinset (fun _ : Fin m => Uset.filter fun u => (pq, u) ∈ Bad) := by
          ext uvec; simp only [Ω, mem_filter, Fintype.mem_piFinset]
          exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
        rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_filter]
      exact_mod_cast hnat
    have hEX_eq : (∑ uvec ∈ Ω, X_val uvec) / (Ω.card : ℝ) =
        (∑ pq ∈ P ×ˢ C, (deg pq) ^ m) / ((P ×ˢ C).card : ℝ) := by
      dsimp only [X_val]
      rw [← Finset.sum_div, hswap, div_div, hΩ_card, Nat.cast_pow, Finset.card_product, Nat.cast_mul]
      have h1 : ∀ pq ∈ P ×ˢ C, (deg pq) ^ m =
          ((Uset.filter fun u => (pq, u) ∈ Bad).card : ℝ) ^ m / (Uset.card : ℝ) ^ m := fun _ _ => div_pow _ _ _
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div, div_div, mul_comm ((P.card : ℝ) * (C.card : ℝ))]
    rw [hEX_eq]
    have hdeg_avg : β ≤ (∑ pq ∈ P ×ˢ C, deg pq) / ((P ×ˢ C).card : ℝ) := by
      have hsum_deg : ∑ pq ∈ P ×ˢ C, ((Uset.filter fun u => (pq, u) ∈ Bad).card : ℝ) = (Bad.card : ℝ) := by
        have hnat : ∑ pq ∈ P ×ˢ C, (Uset.filter fun u => (pq, u) ∈ Bad).card = Bad.card := by
          rw [← Finset.card_sigma]
          refine Finset.card_nbij (fun x => (x.1, x.2)) ?_ ?_ ?_
          · intro x hx
            obtain ⟨_, h2⟩ := mem_sigma.mp hx
            exact (mem_filter.mp h2).2
          · intro x₁ _ x₂ _ heq
            exact Sigma.ext (Prod.mk.inj heq).1 (heq_of_eq (Prod.mk.inj heq).2)
          · intro b hb
            have hb_mem := hBad_sub (mem_coe.mp hb)
            obtain ⟨hb1, hb2⟩ := mem_product.mp hb_mem
            exact ⟨⟨b.1, b.2⟩, mem_coe.mpr (mem_sigma.mpr ⟨hb1, mem_filter.mpr ⟨hb2, mem_coe.mp hb⟩⟩), rfl⟩
        exact_mod_cast hnat
      have hsum_d : ∑ pq ∈ P ×ˢ C, deg pq = (Bad.card : ℝ) / (Uset.card : ℝ) := by
        dsimp only [deg]; rw [← Finset.sum_div, hsum_deg]
      rw [hsum_d, div_div, le_div_iff₀ (mul_pos hUset_card_pos (by exact_mod_cast (hP_ne.product hC_ne).card_pos))]
      linarith only [hBad_card]
    have hjen := avg_pow_ge_pow_avg (P ×ˢ C) (hP_ne.product hC_ne) deg
      (fun pq _ => by dsimp only [deg]; positivity) m
    exact (pow_le_pow_left₀ hβ.le hdeg_avg m).trans hjen
  -- Average 2: probability of duplicate coordinates ≤ `m^2 / |Uset| ≤ β^m / 4`.
  have hEni_le : (∑ uvec ∈ Ω, (if Function.Injective uvec then (0 : ℝ) else 1)) / (Ω.card : ℝ) ≤ β ^ m / 4 := by
    have hnoninj_le : ((Ω.filter fun uvec => ¬ Function.Injective uvec).card : ℝ) ≤
        ((m : ℝ) ^ 2) * (Uset.card : ℝ) ^ (m - 1) := by
      have hsub_ni : Ω.filter (fun uvec => ¬ Function.Injective uvec) ⊆
          (Finset.univ.filter fun ij : Fin m × Fin m => ij.1 ≠ ij.2).biUnion fun ij =>
            Ω.filter fun uvec => uvec ij.1 = uvec ij.2 := by
        intro uvec huvec
        obtain ⟨hmem, hni⟩ := mem_filter.mp huvec
        simp only [Function.Injective, not_forall] at hni
        obtain ⟨i, j, heq, hne⟩ := hni
        exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hne⟩, mem_filter.mpr ⟨hmem, heq⟩⟩
      have hpair_card : ∀ ij : Fin m × Fin m, ij.1 ≠ ij.2 →
          (Ω.filter fun uvec => uvec ij.1 = uvec ij.2).card ≤ Uset.card ^ (m - 1) := by
        intro ⟨i, j⟩ hij
        let g : (Fin m → ℕ) → ({k : Fin m // k ≠ j} → ℕ) := fun f k => f k.1
        have hinj : Set.InjOn g (Ω.filter fun uvec => uvec i = uvec j : Set (Fin m → ℕ)) := by
          intro f₁ hf₁ f₂ hf₂ heq
          funext k
          by_cases hkj : k = j
          · subst hkj
            have h1 := (mem_filter.mp (mem_coe.mp hf₁)).2
            have h2 := (mem_filter.mp (mem_coe.mp hf₂)).2
            have hi : f₁ i = f₂ i := congrFun heq ⟨i, hij⟩
            exact h1.symm.trans (hi.trans h2)
          · exact congrFun heq ⟨k, hkj⟩
        have himg : (Ω.filter fun uvec => uvec i = uvec j).image g ⊆
            Fintype.piFinset (fun _ : {k : Fin m // k ≠ j} => Uset) := by
          intro y hy
          obtain ⟨f, hf, rfl⟩ := mem_image.mp hy
          exact Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp (mem_filter.mp hf).1 k.1
        calc (Ω.filter fun uvec => uvec i = uvec j).card
            = ((Ω.filter fun uvec => uvec i = uvec j).image g).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Fintype.piFinset (fun _ : {k : Fin m // k ≠ j} => Uset)).card := Finset.card_le_card himg
          _ = Uset.card ^ (Fintype.card {k : Fin m // k ≠ j}) := by
                rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
          _ = Uset.card ^ (m - 1) := by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hnat : (Ω.filter fun uvec => ¬ Function.Injective uvec).card ≤ m ^ 2 * Uset.card ^ (m - 1) := by
        calc (Ω.filter fun uvec => ¬ Function.Injective uvec).card
            ≤ ((Finset.univ.filter fun ij : Fin m × Fin m => ij.1 ≠ ij.2).biUnion fun ij =>
                Ω.filter fun uvec => uvec ij.1 = uvec ij.2).card := Finset.card_le_card hsub_ni
          _ ≤ ∑ ij ∈ Finset.univ.filter (fun ij : Fin m × Fin m => ij.1 ≠ ij.2),
                (Ω.filter fun uvec => uvec ij.1 = uvec ij.2).card := Finset.card_biUnion_le
          _ ≤ ∑ _ij ∈ Finset.univ.filter (fun ij : Fin m × Fin m => ij.1 ≠ ij.2), Uset.card ^ (m - 1) :=
                Finset.sum_le_sum fun ij hij => hpair_card ij (mem_filter.mp hij).2
          _ = (Finset.univ.filter (fun ij : Fin m × Fin m => ij.1 ≠ ij.2)).card * Uset.card ^ (m - 1) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (Finset.univ : Finset (Fin m × Fin m)).card * Uset.card ^ (m - 1) :=
                Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
          _ = m ^ 2 * Uset.card ^ (m - 1) := by
                rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      exact_mod_cast hnat
    have hsum_eq : ∑ uvec ∈ Ω, (if Function.Injective uvec then (0 : ℝ) else 1) =
        ((Ω.filter fun uvec => ¬ Function.Injective uvec).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun uvec _ => by split_ifs <;> simp
    rw [hsum_eq]
    calc ((Ω.filter fun uvec => ¬ Function.Injective uvec).card : ℝ) / (Ω.card : ℝ)
        ≤ ((m : ℝ) ^ 2 * (Uset.card : ℝ) ^ (m - 1)) / (Uset.card : ℝ) ^ m := by
          rw [hΩ_card, Nat.cast_pow]; exact div_le_div_of_nonneg_right hnoninj_le (pow_pos hUset_card_pos m).le
      _ = (m : ℝ) ^ 2 / (Uset.card : ℝ) := by
          have hpow : (Uset.card : ℝ) ^ m = (Uset.card : ℝ) ^ (m - 1) * (Uset.card : ℝ) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
          rw [hpow, mul_comm ((Uset.card : ℝ) ^ (m - 1)), mul_div_mul_right _ _ (pow_pos hUset_card_pos (m - 1)).ne']
      _ ≤ β ^ m / 4 := hU_big
  -- Average 3: `(2 * L^6 / (|P| * R)) * ∑ p ∈ P, p * 𝔼[ρ p] < β^m / 4`.
  have hEρ_le : ∀ p ∈ P, (∑ uvec ∈ Ω, ρ p uvec) / (Ω.card : ℝ) ≤ 1 / w ^ 7 := by
    intro p hp
    have hswap : ∑ uvec ∈ Ω, ρ p uvec =
        (∑ s0 ∈ range M0, (∑ u ∈ Uset, q_val p s0 u) ^ m) / (M0 : ℝ) := by
      dsimp only [ρ]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun s0 _ => ?_
      dsimp only [Ω]
      rw [Finset.sum_prod_piFinset Uset (fun (_ : Fin m) u => q_val p s0 u), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hswap, div_div, hΩ_card, Nat.cast_pow]
    have hM0_pos_r : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0_pos
    calc (∑ s0 ∈ range M0, (∑ u ∈ Uset, q_val p s0 u) ^ m) / ((M0 : ℝ) * (Uset.card : ℝ) ^ m)
        = (∑ s0 ∈ range M0, ((∑ u ∈ Uset, q_val p s0 u) / (Uset.card : ℝ)) ^ m) / (M0 : ℝ) := by
          simp_rw [div_pow, ← Finset.sum_div, div_div, mul_comm (M0 : ℝ)]
      _ ≤ (∑ _s0 ∈ range M0, (w ^ (-(1 : ℝ) / 200)) ^ m) / (M0 : ℝ) := by
          apply div_le_div_of_nonneg_right _ hM0_pos_r.le
          refine Finset.sum_le_sum fun s0 hs0 => ?_
          exact pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun u _ => hq_val_nn p s0 u) hUset_card_pos.le)
            (hq_avg_le p hp s0 hs0) m
      _ = (w ^ (-(1 : ℝ) / 200)) ^ m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hM0_pos_r.ne']
      _ = 1 / w ^ 7 := by
          rw [← Real.rpow_natCast (w ^ (-(1 : ℝ) / 200)) m, ← Real.rpow_mul hw_pos.le, hm_exp,
            Real.rpow_neg hw_pos.le, one_div]
          norm_cast
  have hEpen2_lt : (∑ uvec ∈ Ω, (2 * L ^ 6 / ((P.card : ℝ) * R)) * ∑ p ∈ P, (p : ℝ) * ρ p uvec) / (Ω.card : ℝ) < β ^ m / 4 := by
    rw [← Finset.mul_sum, mul_div_assoc]
    have hswap : (∑ uvec ∈ Ω, ∑ p ∈ P, (p : ℝ) * ρ p uvec) / (Ω.card : ℝ) =
        ∑ p ∈ P, (p : ℝ) * ((∑ uvec ∈ Ω, ρ p uvec) / (Ω.card : ℝ)) := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum, mul_div_assoc]
    rw [hswap]
    have hbound : ∑ p ∈ P, (p : ℝ) * ((∑ uvec ∈ Ω, ρ p uvec) / (Ω.card : ℝ)) ≤
        (P.card : ℝ) * (2 * R) * (1 / w ^ 7) := by
      calc ∑ p ∈ P, (p : ℝ) * ((∑ uvec ∈ Ω, ρ p uvec) / (Ω.card : ℝ))
          ≤ ∑ _p ∈ P, (2 * R) * (1 / w ^ 7) := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact mul_le_mul (hP_hi p hp) (hEρ_le p hp)
              (div_nonneg (Finset.sum_nonneg fun uvec _ =>
                div_nonneg (Finset.sum_nonneg fun s0 _ => Finset.prod_nonneg fun i _ => hq_val_nn p s0 (uvec i))
                  (Nat.cast_nonneg _)) hΩ_card_pos.le) (by positivity)
        _ = (P.card : ℝ) * (2 * R) * (1 / w ^ 7) := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    calc (2 * L ^ 6 / ((P.card : ℝ) * R)) * ∑ p ∈ P, (p : ℝ) * ((∑ uvec ∈ Ω, ρ p uvec) / (Ω.card : ℝ))
        ≤ (2 * L ^ 6 / ((P.card : ℝ) * R)) * ((P.card : ℝ) * (2 * R) * (1 / w ^ 7)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 4 * (L ^ 6 / w ^ 7) := by
          have hPne : (P.card : ℝ) ≠ 0 := hP_card_pos.ne'
          have hRne : R ≠ 0 := hR_pos.ne'
          field_simp; ring
      _ < β ^ m / 4 := hL6_w7
  -- First-moment selection: pick `uvec ∈ Ω` with `X_val uvec > β^m / 2 + Y_pen uvec`.
  have hpos_avg : 0 < (∑ uvec ∈ Ω, (X_val uvec - β ^ m / 2 - Y_pen uvec)) / (Ω.card : ℝ) := by
    have hsplit : (∑ uvec ∈ Ω, (X_val uvec - β ^ m / 2 - Y_pen uvec)) / (Ω.card : ℝ) =
        (∑ uvec ∈ Ω, X_val uvec) / (Ω.card : ℝ) - β ^ m / 2 -
        ((∑ uvec ∈ Ω, (if Function.Injective uvec then (0 : ℝ) else 1)) / (Ω.card : ℝ) +
         (∑ uvec ∈ Ω, (2 * L ^ 6 / ((P.card : ℝ) * R)) * ∑ p ∈ P, (p : ℝ) * ρ p uvec) / (Ω.card : ℝ)) := by
      dsimp only [Y_pen]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hne : (Ω.card : ℝ) ≠ 0 := hΩ_card_pos.ne'
      field_simp
    rw [hsplit]
    linarith only [hEX_ge, hEni_le, hEpen2_lt]
  have hsum_pos : 0 < ∑ uvec ∈ Ω, (X_val uvec - β ^ m / 2 - Y_pen uvec) :=
    (div_pos_iff_of_pos_right hΩ_card_pos).mp hpos_avg
  obtain ⟨uvec, huvec_mem, huvec_pos⟩ : ∃ uvec ∈ Ω, 0 < X_val uvec - β ^ m / 2 - Y_pen uvec := by
    by_contra hnone; push Not at hnone
    have : ∑ uvec ∈ Ω, (X_val uvec - β ^ m / 2 - Y_pen uvec) ≤ 0 := Finset.sum_nonpos hnone
    linarith only [hsum_pos, this]
  have huvec_in : ∀ i : Fin m, uvec i ∈ Uset := Fintype.mem_piFinset.mp huvec_mem
  have hX_le1 : X_val uvec ≤ 1 := by
    dsimp only [X_val]
    rw [div_le_one (mul_pos hP_card_pos hC_card_pos)]
    have h1 : (good_pairs uvec).card ≤ (P ×ˢ C).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product] at h1; exact_mod_cast h1
  have hY_pen_nn : 0 ≤ Y_pen uvec := by
    dsimp only [Y_pen]
    apply add_nonneg (by split_ifs <;> norm_num)
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (Finset.sum_nonneg fun s0 _ => Finset.prod_nonneg fun i _ => hq_val_nn p s0 (uvec i))
        (Nat.cast_nonneg _))
  have hY_pen_lt1 : Y_pen uvec < 1 := by
    have : 0 < β ^ m / 2 := by positivity
    linarith only [huvec_pos, hX_le1, this]
  have huvec_inj : Function.Injective uvec := by
    by_contra hni
    have h1 : 1 ≤ Y_pen uvec := by
      dsimp only [Y_pen]; rw [if_neg hni]
      have h2 : 0 ≤ (2 * L ^ 6 / ((P.card : ℝ) * R)) * ∑ p ∈ P, (p : ℝ) * ρ p uvec :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (Finset.sum_nonneg fun s0 _ => Finset.prod_nonneg fun i _ => hq_val_nn p s0 (uvec i))
            (Nat.cast_nonneg _)))
      linarith only [h2]
    linarith only [h1, hY_pen_lt1]
  have hρ_sum_le : ∑ p ∈ P, (p : ℝ) * ρ p uvec ≤ (P.card : ℝ) * R / (2 * L ^ 6) := by
    set Sρ : ℝ := ∑ p ∈ P, (p : ℝ) * ρ p uvec
    have hPR_pos : (0 : ℝ) < (P.card : ℝ) * R := mul_pos hP_card_pos hR_pos
    have h2L_pos : (0 : ℝ) < 2 * L ^ 6 := mul_pos (by norm_num) (pow_pos hL_pos 6)
    have h1 : (2 * L ^ 6 / ((P.card : ℝ) * R)) * Sρ ≤ 1 := by
      have hlt : (if Function.Injective uvec then (0 : ℝ) else 1) + (2 * L ^ 6 / ((P.card : ℝ) * R)) * Sρ < 1 :=
        hY_pen_lt1
      rw [if_pos huvec_inj, zero_add] at hlt
      exact hlt.le
    have h2 : 2 * L ^ 6 * Sρ ≤ (P.card : ℝ) * R := by
      rw [div_mul_eq_mul_div, div_le_one hPR_pos] at h1
      exact h1
    rw [le_div_iff₀ h2L_pos, mul_comm]
    exact h2
  have hgood_ge : (β ^ m / 2) * ((P.card : ℝ) * (C.card : ℝ)) ≤ ((good_pairs uvec).card : ℝ) := by
    have h1 : β ^ m / 2 ≤ X_val uvec := by linarith only [huvec_pos, hY_pen_nn]
    dsimp only [X_val] at h1
    exact (le_div_iff₀ (mul_pos hP_card_pos hC_card_pos)).mp h1
  exact ⟨uvec, huvec_in, huvec_inj, hρ_sum_le, hgood_ge⟩

/-- Step 5 (modular, with opaque `m : ℕ`): Pigeonhole refinement and CRT periodic set construction. -/
private lemma sampling_and_refinement_step
    (m : ℕ) (hm_pos : 0 < m) (hm_exp : (-(1 : ℝ) / 200) * (m : ℕ) = (-7 : ℝ))
    {L w Z R Qplus S K' δ β : ℝ} {Y q0 : ℕ} {P Uset C : Finset ℕ} {a hit : ℕ → ℕ} {ns : ℕ → ℕ → Prop}
    (hL_pos : 0 < L) (hw_pos : 0 < w) (hZ_pos : 0 < Z) (hR_pos : 0 < R) (hQplus_pos : 0 < Qplus)
    (hS_pos : 0 < S) (hδ : 0 < δ) (hβ : 0 < β)
    (hP_ne : P.Nonempty) (hUset_ne : Uset.Nonempty) (hC_ne : C.Nonempty)
    (hC_card : S / Z ≤ (C.card : ℝ))
    (hP_spec : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ 2 * R)
    (hUset_spec : ∀ u ∈ Uset, u.Prime ∧ ⌊w⌋₊ < u ∧ (u : ℝ) ≤ 2 * w ^ K')
    (hcop_pu : ∀ p ∈ P, ∀ u ∈ Uset, p.Coprime u)
    (hcop_qp : ∀ p ∈ P, ∀ q ∈ C, q.Coprime p)
    (hU_big : (m : ℝ) ^ 2 / (Uset.card : ℝ) ≤ β ^ m / 4)
    (hL6_w7 : 4 * (L ^ 6 / w ^ 7) < β ^ m / 4)
    (hQ_bound : ((∏ t ∈ Nat.primesLE ⌊w⌋₊, t : ℕ) : ℝ) * (2 * w ^ K') ^ m ≤ R / (2 * L ^ 6))
    (hZ3_bound : (4 / β ^ m) * (2 * w ^ K') ^ (2 * m) ≤ Z ^ 3)
    (Bad : Finset ((ℕ × ℕ) × ℕ))
    (hBad_sub : Bad ⊆ (P ×ˢ C) ×ˢ Uset)
    (hBad_ns : ∀ p q u, ((p, q), u) ∈ Bad → ns p q)
    (hBad_card : β * (((P ×ˢ C).card : ℝ) * (Uset.card : ℝ)) ≤ (Bad.card : ℝ))
    (hBad_frozen :
      let Qs := Nat.primesLE ⌊w⌋₊
      let μ := (Y : ℝ) * ∏ t ∈ Qs, (1 - (t : ℝ)⁻¹)
      let N0 := fun p : ℕ => ⌊(Y : ℝ) / ((p : ℝ) * Qplus)⌋₊
      let A_froz := fun p s : ℕ => (range (N0 p)).filter fun k => ∀ t ∈ Qs, ¬ (hit q0 + (s + k * p) * q0 ≡ a t [MOD t])
      ∀ p ∈ P, ∀ q ∈ C, ∀ u ∈ Uset, ((p, q), u) ∈ Bad →
        (3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (u : ℝ))) <
          |((((A_froz p (sVal a hit p q)).filter fun k => sVal a hit p q + k * p ≡ bVal a hit u q [MOD u]).card : ℝ) -
            ((A_froz p (sVal a hit p q)).card : ℝ) / (u : ℝ))|)
    (hq_avg_le :
      let Qs := Nat.primesLE ⌊w⌋₊
      let M0 := ∏ t ∈ Qs, t
      let μ := (Y : ℝ) * ∏ t ∈ Qs, (1 - (t : ℝ)⁻¹)
      let N0 := fun p : ℕ => ⌊(Y : ℝ) / ((p : ℝ) * Qplus)⌋₊
      let A_froz := fun p s : ℕ => (range (N0 p)).filter fun k => ∀ t ∈ Qs, ¬ (hit q0 + (s + k * p) * q0 ≡ a t [MOD t])
      ∀ p ∈ P, ∀ s0 ∈ range M0,
        (∑ u ∈ Uset,
          (((range u).filter fun r' =>
            (3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (u : ℝ))) <
              |((((A_froz p s0).filter fun k => k % u = r').card : ℝ) -
                ((A_froz p s0).card : ℝ) / (u : ℝ))|).card : ℝ) / (u : ℝ)) /
        (Uset.card : ℝ) ≤ w ^ (-(1 : ℝ) / 200)) :
    ∃ (T : ℕ → Finset ℤ) (D : Finset ℕ), D ⊆ C ∧ S / Z ^ 4 ≤ (D.card : ℝ) ∧
      (∑ p ∈ P, ((T p).card : ℝ)) ≤ (P.card : ℝ) * R / L ^ 6 ∧
      ∀ q ∈ D, (β ^ m / 4) * (P.card : ℝ) ≤
        ((P.filter fun p => ns p q ∧ ∃ s ∈ T p, (hit q : ZMod p) = (a p : ZMod p) - (s : ZMod p) * (q : ZMod p)).card : ℝ) := by
  set Qs := Nat.primesLE ⌊w⌋₊
  set M0 := ∏ t ∈ Qs, t
  set V := ∏ t ∈ Qs, (1 - (t : ℝ)⁻¹)
  set μ := (Y : ℝ) * V
  let N0 : ℕ → ℕ := fun p => ⌊(Y : ℝ) / ((p : ℝ) * Qplus)⌋₊
  let I_froz : ℕ → ℕ → ℕ → Prop := fun p s k => ∀ t ∈ Qs, ¬ (hit q0 + (s + k * p) * q0 ≡ a t [MOD t])
  let A_froz : ℕ → ℕ → Finset ℕ := fun p s => (range (N0 p)).filter fun k => I_froz p s k
  let F_split : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun p s0 r u b =>
    ((A_froz p s0).filter fun k => r + k * p ≡ b [MOD u]).card
  have hM0_pos : 0 < M0 := Finset.prod_pos fun t ht => (Nat.mem_primesLE.mp ht).2.pos
  have hP_card_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_ne.card_pos
  let q_val : ℕ → ℕ → ℕ → ℝ := fun p s0 u =>
    (((range u).filter fun r' =>
      (3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (u : ℝ))) <
        |(((A_froz p s0).filter fun k => k % u = r').card : ℝ) - ((A_froz p s0).card : ℝ) / (u : ℝ)|).card : ℝ) /
    (u : ℝ)
  have hq_val_nn : ∀ p s0 u, 0 ≤ q_val p s0 u := fun _ _ _ => by positivity
  let ρ : ℕ → (Fin m → ℕ) → ℝ := fun p uvec =>
    (∑ s0 ∈ range M0, ∏ i : Fin m, q_val p s0 (uvec i)) / (M0 : ℝ)
  let good_pairs : (Fin m → ℕ) → Finset (ℕ × ℕ) := fun uvec =>
    (P ×ˢ C).filter fun pq => ∀ i : Fin m, (pq, uvec i) ∈ Bad
  obtain ⟨uvec, huvec_in, huvec_inj, hρ_sum_le, hgood_ge⟩ :=
    sampling_step m M0 hm_pos hM0_pos hm_exp hL_pos hw_pos hR_pos hβ
      hP_ne hUset_ne hC_ne (fun p hp => (hP_spec p hp).2)
      hU_big hL6_w7 Bad hBad_sub hBad_card q_val hq_val_nn hq_avg_le
  -- Refinement: filter `C_rich`, then pigeonhole on `(q % u_i, hit q % u_i)`.
  let C_rich : Finset ℕ := C.filter fun q =>
    (β ^ m / 4) * (P.card : ℝ) ≤ ((P.filter fun p => (p, q) ∈ good_pairs uvec).card : ℝ)
  have hC_rich_card : (β ^ m / 4) * (C.card : ℝ) ≤ (C_rich.card : ℝ) := by
    have hsum_good : ((good_pairs uvec).card : ℝ) =
        ∑ q ∈ C, ((P.filter fun p => (p, q) ∈ good_pairs uvec).card : ℝ) := by
      have hnat : (good_pairs uvec).card = ∑ q ∈ C, (P.filter fun p => (p, q) ∈ good_pairs uvec).card := by
        have hpart : good_pairs uvec = C.biUnion fun q => (P.filter fun p => (p, q) ∈ good_pairs uvec).image fun p => (p, q) := by
          ext ⟨p, q⟩
          simp only [mem_biUnion, mem_image, mem_filter]
          constructor
          · intro h
            have hpq := mem_product.mp (mem_filter.mp h).1
            exact ⟨q, hpq.2, p, ⟨hpq.1, h⟩, rfl⟩
          · rintro ⟨q', _, p', ⟨_, h⟩, heq⟩; cases heq; exact h
        conv_lhs => rw [hpart]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun q _ => Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
        · intro q₁ _ q₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x h1 h2
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1
          obtain ⟨_, _, heq⟩ := mem_image.mp h2
          exact hne (Prod.mk.inj heq).2.symm
      exact_mod_cast hnat
    have hsplit : ∑ q ∈ C, ((P.filter fun p => (p, q) ∈ good_pairs uvec).card : ℝ) =
        (∑ q ∈ C_rich, ((P.filter fun p => (p, q) ∈ good_pairs uvec).card : ℝ)) +
        (∑ q ∈ C.filter (fun q => ¬ (β ^ m / 4) * (P.card : ℝ) ≤ ((P.filter fun p => (p, q) ∈ good_pairs uvec).card : ℝ)),
          ((P.filter fun p => (p, q) ∈ good_pairs uvec).card : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not C _ _).symm
    have h1 : ∑ q ∈ C_rich, ((P.filter fun p => (p, q) ∈ good_pairs uvec).card : ℝ) ≤ (C_rich.card : ℝ) * (P.card : ℝ) := by
      calc _ ≤ ∑ _q ∈ C_rich, (P.card : ℝ) := Finset.sum_le_sum fun q _ =>
            Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        _ = (C_rich.card : ℝ) * (P.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ q ∈ C.filter (fun q => ¬ (β ^ m / 4) * (P.card : ℝ) ≤ ((P.filter fun p => (p, q) ∈ good_pairs uvec).card : ℝ)),
        ((P.filter fun p => (p, q) ∈ good_pairs uvec).card : ℝ) ≤ (C.card : ℝ) * ((β ^ m / 4) * (P.card : ℝ)) := by
      calc _ ≤ ∑ _q ∈ C.filter (fun q => ¬ (β ^ m / 4) * (P.card : ℝ) ≤ ((P.filter fun p => (p, q) ∈ good_pairs uvec).card : ℝ)),
              ((β ^ m / 4) * (P.card : ℝ)) := Finset.sum_le_sum fun q hq => le_of_not_ge (mem_filter.mp hq).2
        _ = ((C.filter _).card : ℝ) * ((β ^ m / 4) * (P.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C.card : ℝ) * ((β ^ m / 4) * (P.card : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
              (mul_nonneg (div_nonneg (pow_nonneg hβ.le m) (by norm_num)) hP_card_pos.le)
    have h3 : (β ^ m / 4) * (C.card : ℝ) * (P.card : ℝ) ≤ (C_rich.card : ℝ) * (P.card : ℝ) := by
      linarith only [hgood_ge, hsum_good, hsplit, h1, h2]
    exact le_of_mul_le_mul_right h3 hP_card_pos
  let sig : ℕ → (Fin m → ℕ × ℕ) := fun q i => (q % uvec i, hit q % uvec i)
  let Vcls : Finset (Fin m → ℕ × ℕ) := Fintype.piFinset fun i : Fin m => range (uvec i) ×ˢ range (uvec i)
  have hsig_mem : ∀ q ∈ C_rich, sig q ∈ Vcls := fun q _ =>
    Fintype.mem_piFinset.mpr fun i => mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (hUset_spec (uvec i) (huvec_in i)).1.pos),
       mem_range.mpr (Nat.mod_lt _ (hUset_spec (uvec i) (huvec_in i)).1.pos)⟩
  have hVcls_card : (Vcls.card : ℝ) ≤ (2 * w ^ K') ^ (2 * m) := by
    have h1 : Vcls.card = ∏ i : Fin m, (uvec i) ^ 2 := by
      dsimp only [Vcls]; rw [Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun i _ => by rw [Finset.card_product, Finset.card_range, sq]
    rw [h1, Nat.cast_prod]
    calc ∏ i : Fin m, (((uvec i) ^ 2 : ℕ) : ℝ)
        ≤ ∏ _i : Fin m, (2 * w ^ K') ^ 2 := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
          push_cast
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hUset_spec (uvec i) (huvec_in i)).2.2 2
      _ = ((2 * w ^ K') ^ 2) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (2 * w ^ K') ^ (2 * m) := by rw [← pow_mul]
  have hVcls_pos : (0 : ℝ) < (Vcls.card : ℝ) := by
    have h1 : 0 < Vcls.card := by
      dsimp only [Vcls]; rw [Fintype.card_piFinset]
      exact Finset.prod_pos fun i _ => Finset.card_pos.mpr
        ((Finset.nonempty_range_iff.mpr (hUset_spec (uvec i) (huvec_in i)).1.ne_zero).product
         (Finset.nonempty_range_iff.mpr (hUset_spec (uvec i) (huvec_in i)).1.ne_zero))
    exact_mod_cast h1
  have hex_v0 : ∃ v0 ∈ Vcls, (C_rich.card : ℝ) / (Vcls.card : ℝ) ≤ ((C_rich.filter fun q => sig q = v0).card : ℝ) := by
    by_contra hnone; push Not at hnone
    have hsum_lt : ∑ v ∈ Vcls, ((C_rich.filter fun q => sig q = v).card : ℝ) < (C_rich.card : ℝ) := by
      have hne_V : Vcls.Nonempty := Finset.card_pos.mp (by exact_mod_cast hVcls_pos)
      calc ∑ v ∈ Vcls, ((C_rich.filter fun q => sig q = v).card : ℝ)
          < ∑ _v ∈ Vcls, ((C_rich.card : ℝ) / (Vcls.card : ℝ)) := Finset.sum_lt_sum_of_nonempty hne_V hnone
        _ = (Vcls.card : ℝ) * ((C_rich.card : ℝ) / (Vcls.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (C_rich.card : ℝ) := mul_div_cancel₀ _ hVcls_pos.ne'
    have hsum_eq : ∑ v ∈ Vcls, ((C_rich.filter fun q => sig q = v).card : ℝ) = (C_rich.card : ℝ) := by
      have hnat : ∑ v ∈ Vcls, (C_rich.filter fun q => sig q = v).card = C_rich.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext q; simp only [mem_biUnion, mem_filter]
          exact ⟨fun ⟨_, _, hq, _⟩ => hq, fun hq => ⟨sig q, hsig_mem q hq, hq, rfl⟩⟩
        · intro v₁ _ v₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro q h1 h2; exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      exact_mod_cast hnat
    linarith only [hsum_lt, hsum_eq]
  obtain ⟨v0, _, hv0_card⟩ := hex_v0
  let D : Finset ℕ := C_rich.filter fun q => sig q = v0
  have hDC : D ⊆ C := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hD_card_ge : S / Z ^ 4 ≤ (D.card : ℝ) := by
    calc S / Z ^ 4
        = (S / Z) / Z ^ 3 := by rw [div_div, show Z * Z ^ 3 = Z ^ 4 by ring]
      _ ≤ (C.card : ℝ) / ((4 / β ^ m) * (2 * w ^ K') ^ (2 * m)) :=
          div_le_div₀ (Nat.cast_nonneg _) hC_card (by positivity) hZ3_bound
      _ = ((β ^ m / 4) * (C.card : ℝ)) / (2 * w ^ K') ^ (2 * m) := by
          have hβne : β ^ m ≠ 0 := (pow_pos hβ m).ne'
          have hwne : (2 * w ^ K') ^ (2 * m) ≠ 0 := by positivity
          field_simp
      _ ≤ (C_rich.card : ℝ) / (Vcls.card : ℝ) :=
          div_le_div₀ (Nat.cast_nonneg _) hC_rich_card hVcls_pos hVcls_card
      _ ≤ (D.card : ℝ) := hv0_card
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := lt_of_lt_of_le (by positivity) hD_card_ge
  obtain ⟨q_rep, hq_rep_D⟩ := Finset.card_pos.mp (by exact_mod_cast hD_pos : 0 < D.card)
  let b0 : Fin m → ℕ := fun i => bVal a hit (uvec i) q_rep
  let T_nat : ℕ → Finset ℕ := fun p =>
    (range p).filter fun s => ∀ i : Fin m,
      (3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (uvec i : ℝ))) <
        |(F_split p s s (uvec i) (b0 i) : ℝ) - ((A_froz p s).card : ℝ) / (uvec i : ℝ)|
  let T : ℕ → Finset ℤ := fun p => (T_nat p).image fun s : ℕ => (s : ℤ)
  set Q_mod : ℕ := M0 * ∏ i : Fin m, uvec i
  have hu_pos : ∀ i : Fin m, 0 < uvec i := fun i => (hUset_spec (uvec i) (huvec_in i)).1.pos
  have hu_cop_M0 : ∀ i : Fin m, Nat.Coprime (uvec i) M0 := by
    intro i; apply Nat.Coprime.prod_right; intro t ht
    obtain ⟨ht_le, ht_p⟩ := Nat.mem_primesLE.mp ht
    exact (Nat.coprime_primes (hUset_spec (uvec i) (huvec_in i)).1 ht_p).2
      (by have := (hUset_spec (uvec i) (huvec_in i)).2.1; omega)
  have hu_pw : Pairwise (fun i j : Fin m => Nat.Coprime (uvec i) (uvec j)) := fun i j hij =>
    (Nat.coprime_primes (hUset_spec (uvec i) (huvec_in i)).1 (hUset_spec (uvec j) (huvec_in j)).1).2
      (fun heq => hij (huvec_inj heq))
  have hQ_pos : 0 < Q_mod := Nat.mul_pos hM0_pos (Finset.prod_pos fun i _ => hu_pos i)
  have hQ_le_R : (Q_mod : ℝ) ≤ R / (2 * L ^ 6) := by
    have hprod_le : ((∏ i : Fin m, uvec i : ℕ) : ℝ) ≤ (2 * w ^ K') ^ m := by
      rw [Nat.cast_prod]
      calc ∏ i : Fin m, (uvec i : ℝ)
          ≤ ∏ _i : Fin m, (2 * w ^ K') :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => (hUset_spec (uvec i) (huvec_in i)).2.2
        _ = (2 * w ^ K') ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : (Q_mod : ℝ) ≤ (M0 : ℝ) * (2 * w ^ K') ^ m := by
      dsimp only [Q_mod]; rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
    exact h1.trans hQ_bound
  have hT_bound : ∀ p ∈ P, ((T p).card : ℝ) ≤ (p : ℝ) * ρ p uvec + (Q_mod : ℝ) := by
    intro p hp
    have hT_eq : (T p).card = (T_nat p).card :=
      Finset.card_image_of_injective _ fun _ _ h => by exact_mod_cast h
    rw [hT_eq]
    let E_p : Fin m → ℕ → ℕ → Prop := fun i s0 r =>
      (3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (uvec i : ℝ))) <
        |(F_split p s0 r (uvec i) (b0 i) : ℝ) - ((A_froz p s0).card : ℝ) / (uvec i : ℝ)|
    have hA_per : ∀ s₁ s₂ : ℕ, s₁ ≡ s₂ [MOD M0] → A_froz p s₁ = A_froz p s₂ := by
      intro s₁ s₂ hs
      dsimp only [A_froz, I_froz]
      refine Finset.filter_congr fun k _ => ?_
      refine forall₂_congr fun t ht => not_congr ?_
      have hst : s₁ ≡ s₂ [MOD t] := hs.of_dvd (Finset.dvd_prod_of_mem _ ht)
      have hm : hit q0 + (s₁ + k * p) * q0 ≡ hit q0 + (s₂ + k * p) * q0 [MOD t] :=
        Nat.ModEq.add_left _ (Nat.ModEq.mul_right _ (Nat.ModEq.add_right _ hst))
      exact ⟨fun h => hm.symm.trans h, fun h => hm.trans h⟩
    have hE_per : ∀ i s₁ s₂ r₁ r₂, s₁ ≡ s₂ [MOD M0] → r₁ ≡ r₂ [MOD uvec i] → (E_p i s₁ r₁ ↔ E_p i s₂ r₂) := by
      intro i s₁ s₂ r₁ r₂ hs hr
      dsimp only [E_p, F_split]; rw [hA_per s₁ s₂ hs]
      have hflt : (A_froz p s₂).filter (fun k => r₁ + k * p ≡ b0 i [MOD uvec i]) =
          (A_froz p s₂).filter (fun k => r₂ + k * p ≡ b0 i [MOD uvec i]) := by
        refine Finset.filter_congr fun k _ => ?_
        have hm : r₁ + k * p ≡ r₂ + k * p [MOD uvec i] := Nat.ModEq.add_right _ hr
        exact ⟨fun h => hm.symm.trans h, fun h => hm.trans h⟩
      rw [hflt]
    have hper_Q : ∀ a₁ a₂ : ℕ, a₁ ≡ a₂ [MOD Q_mod] → ((∀ i, E_p i a₁ a₁) ↔ (∀ i, E_p i a₂ a₂)) := by
      intro a₁ a₂ ha
      refine forall_congr' fun i => hE_per i a₁ a₂ a₁ a₂ (ha.of_dvd (dvd_mul_right M0 _))
        (ha.of_dvd (dvd_trans (Finset.dvd_prod_of_mem _ (mem_univ i)) (dvd_mul_left _ M0)))
    have hper_le := H4CRT.range_periodic_card_le (p := p) hQ_pos (fun s => ∀ i, E_p i s s) hper_Q
    have hcrt_eq := H4CRT.crt_prod_card hM0_pos uvec hu_pos hu_cop_M0 hu_pw E_p hE_per
    have hρ_eq :
        (∑ s0 ∈ range M0, ∏ i : Fin m, (((range (uvec i)).filter fun r => E_p i s0 r).card : ℝ) / (uvec i : ℝ)) / (M0 : ℝ) =
        ρ p uvec := by
      dsimp only [ρ]; congr 1
      refine Finset.sum_congr rfl fun s0 _ => Finset.prod_congr rfl fun i _ => ?_
      dsimp only [q_val, E_p, F_split]; congr 1
      exact_mod_cast shift_variance_eq (b := b0 i) (hUset_spec (uvec i) (huvec_in i)).1
        (hcop_pu p hp (uvec i) (huvec_in i)) (A_froz p s0)
        ((3 * δ / 4) * (μ / ((p : ℝ) * Qplus * (uvec i : ℝ))))
    have hcrt_eq' : (((range Q_mod).filter fun s => ∀ i, E_p i s s).card : ℝ) / (Q_mod : ℝ) = ρ p uvec := by
      rw [← hρ_eq]
      convert hcrt_eq
    have hper_le' : (((range p).filter fun s => ∀ i, E_p i s s).card : ℝ) ≤
        (p : ℝ) * ((((range Q_mod).filter fun s => ∀ i, E_p i s s).card : ℝ) / (Q_mod : ℝ)) + (Q_mod : ℝ) := by
      convert hper_le
    rw [hcrt_eq'] at hper_le'
    convert hper_le'
  have hT_sum_le : ∑ p ∈ P, ((T p).card : ℝ) ≤ (P.card : ℝ) * R / L ^ 6 := by
    calc ∑ p ∈ P, ((T p).card : ℝ)
        ≤ ∑ p ∈ P, ((p : ℝ) * ρ p uvec + (Q_mod : ℝ)) := Finset.sum_le_sum hT_bound
      _ = (∑ p ∈ P, (p : ℝ) * ρ p uvec) + (P.card : ℝ) * (Q_mod : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P.card : ℝ) * R / (2 * L ^ 6) + (P.card : ℝ) * (R / (2 * L ^ 6)) := by gcongr
      _ = (P.card : ℝ) * R / L ^ 6 := by ring
  refine ⟨T, D, hDC, hD_card_ge, hT_sum_le, ?_⟩
  intro q hqD
  have hq_rich : q ∈ C_rich := (mem_filter.mp hqD).1
  have hq_sig : sig q = v0 := (mem_filter.mp hqD).2
  have hrep_sig : sig q_rep = v0 := (mem_filter.mp hq_rep_D).2
  have hq_count_ge : (β ^ m / 4) * (P.card : ℝ) ≤ ((P.filter fun p => (p, q) ∈ good_pairs uvec).card : ℝ) :=
    (mem_filter.mp hq_rich).2
  refine hq_count_ge.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro p hp
  obtain ⟨hpP, hgp⟩ := mem_filter.mp hp
  have hall_bad : ∀ i : Fin m, ((p, q), uvec i) ∈ Bad := (mem_filter.mp hgp).2
  have hns : ns p q := hBad_ns p q (uvec ⟨0, hm_pos⟩) (hall_bad ⟨0, hm_pos⟩)
  have hp_pr := (hP_spec p hpP).1
  have hq_C : q ∈ C := hDC hqD
  obtain ⟨hs_lt, hs_zmod, _⟩ := sVal_spec (a := a) (hit := hit) hp_pr (hcop_qp p hpP q hq_C)
  refine mem_filter.mpr ⟨hpP, hns, (sVal a hit p q : ℤ), ?_, ?_⟩
  · refine mem_image.mpr ⟨sVal a hit p q, mem_filter.mpr ⟨mem_range.mpr hs_lt, fun i => ?_⟩, rfl⟩
    have hb_eq : bVal a hit (uvec i) q = b0 i := by
      have hsi : sig q i = sig q_rep i := congrFun (hq_sig.trans hrep_sig.symm) i
      exact bVal_congr (hUset_spec (uvec i) (huvec_in i)).1 (Prod.mk.inj hsi).1 (Prod.mk.inj hsi).2
    rw [← hb_eq]
    exact hBad_frozen p hpP q hq_C (uvec i) (huvec_in i) (hall_bad i)
  · simpa only [Int.cast_natCast] using hs_zmod

/-- Main theorem proving `H4`. -/
theorem h4_proof :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro K α δ β hK hα hδ hβ hβ1
  obtain ⟨Cs, hCs_pos, w0_sel, hw0_sel, hsel_prog⟩ := H4Selberg.selberg_progression_upper
  obtain ⟨c0_mert, hc0_mert_pos, hmertens⟩ := H4Mertens.mertens_lower
  refine ⟨β ^ 1400 / 4, by positivity, min 1 (δ / (16 * Cs)), by positivity, min_le_left _ _, ?_⟩
  intro x hx hx0
  have hx1 : x ≤ 1 := hx0.trans (min_le_left _ _)
  have hx_sel : x ≤ δ / (16 * Cs) := hx0.trans (min_le_right _ _)
  set K' : ℝ := max 1 K
  have hK'1 : 1 ≤ K' := le_max_left _ _
  have hK'_pos : 0 < K' := by linarith only [hK'1]
  obtain ⟨U0_bin, hU0_bin⟩ := Filter.eventually_atTop.mp
    (uniform_prime_bin_count (by positivity : (0 : ℝ) < x / 4))
  -- Eventual asymptotic bounds in `z → ∞`.
  have hlog_atTop : Tendsto (fun z : ℝ => Real.log z) atTop atTop := tendsto_log_atTop
  have hw_atTop : Tendsto (fun z : ℝ => Real.log z / (Real.log (Real.log z)) ^ 2) atTop atTop := tendsto_w_atTop
  have hw_1_400 : Tendsto (fun z : ℝ => (Real.log z / (Real.log (Real.log z)) ^ 2) ^ ((1 : ℝ) / 400)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 400)).comp hw_atTop
  have hlogw_sq_div : Tendsto (fun w : ℝ => (Real.log w) ^ 2 / w ^ ((1 : ℝ) / 400)) atTop (nhds 0) := by
    have h1 : Tendsto (fun w : ℝ => Real.log w / w ^ ((1 : ℝ) / 800)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 800)).tendsto_div_nhds_zero
    have h2 := h1.mul h1; rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    rw [div_mul_div_comm, ← sq, ← Real.rpow_add hw]; norm_num
  have hlogw_sq_ev := (hlogw_sq_div.comp hw_atTop).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < (9 * δ ^ 2 * c0_mert * x) / (4096 * Cs * (K' + 1) * (4 + Real.pi))))
  have hL6_w7 : Tendsto (fun z : ℝ => (Real.log z) ^ 6 / (Real.log z / (Real.log (Real.log z)) ^ 2) ^ 7) atTop (nhds 0) := by
    have h1 : Tendsto (fun L : ℝ => (Real.log L) ^ 14 / L) atTop (nhds 0) := by
      have h0 : Tendsto (fun L : ℝ => Real.log L / L ^ ((1 : ℝ) / 14)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 14)).tendsto_div_nhds_zero
      have hp := h0.pow 14; rw [zero_pow (by norm_num)] at hp
      refine hp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [div_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 14)) 14, ← Real.rpow_mul hL.le]; norm_num
    refine (h1.comp hlog_atTop).congr' ?_
    filter_upwards [hlog_atTop.eventually_gt_atTop 1] with z hz
    have hL0 : Real.log z ≠ 0 := (by linarith only [hz] : (0 : ℝ) < Real.log z).ne'
    have hLL0 : Real.log (Real.log z) ≠ 0 := (Real.log_pos hz).ne'
    dsimp only [Function.comp_apply]
    field_simp [hL0, hLL0]
  have hL6_w7_ev := hL6_w7.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < β ^ 1400 / 16))
  have hw_div_logw : Tendsto (fun w : ℝ => w / Real.log w) atTop atTop := by
    have h1 : Tendsto (fun w : ℝ => Real.log w / w ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_gt_atTop (1 : ℝ), h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with w hw1 hlt
    have hlw : 0 < Real.log w := Real.log_pos hw1
    rw [le_div_iff₀ hlw]
    have h2 : Real.log w ≤ w ^ ((1 : ℝ) / 2) := (div_le_one (Real.rpow_pos_of_pos (by linarith only [hw1]) _)).mp hlt.le
    calc w ^ ((1 : ℝ) / 2) * Real.log w ≤ w ^ ((1 : ℝ) / 2) * w ^ ((1 : ℝ) / 2) := by gcongr
      _ = w := by rw [← Real.rpow_add (by linarith only [hw1])]; norm_num
  have hU_large_ev := (hw_div_logw.comp hw_atTop).eventually_ge_atTop (64 * ((1400 : ℕ) : ℝ) ^ 2 * K' / (x * β ^ 1400))
  have hQ_log_ev : ∀ᶠ z : ℝ in atTop,
      let L := Real.log z
      let w := L / (Real.log L) ^ 2
      Real.log 4 * w + ((1400 : ℕ) : ℝ) * (K' * Real.log w + Real.log 2) + 6 * Real.log L + Real.log 2 ≤ α * L := by
    have h1 : Tendsto (fun L : ℝ => Real.log 4 / (Real.log L) ^ 2) atTop (nhds 0) := by
      have ht : Tendsto (fun L : ℝ => (Real.log L) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_log_atTop
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul (Real.log 4)
    have h2 : Tendsto (fun L : ℝ => (((1400 : ℕ) : ℝ) * (K' * Real.log L + Real.log 2) + 6 * Real.log L + Real.log 2) / L) atTop (nhds 0) := by
      have hl : Tendsto (fun L : ℝ => Real.log L / L) atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have hc : Tendsto (fun L : ℝ => (1 : ℝ) / L) atTop (nhds 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero
      have hcomb := (hl.const_mul (((1400 : ℕ) : ℝ) * K' + 6)).add (hc.const_mul ((((1400 : ℕ) : ℝ) + 1) * Real.log 2))
      rw [mul_zero, mul_zero, add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      field_simp; ring
    filter_upwards [hlog_atTop.eventually_gt_atTop (Real.exp 2),
      (h1.comp hlog_atTop).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < α / 2)),
      (h2.comp hlog_atTop).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < α / 2))] with z hL_gt h1z h2z
    dsimp only
    have hL_pos : 0 < Real.log z := lt_trans (Real.exp_pos 2) hL_gt
    have hlogL_gt2 : 2 < Real.log (Real.log z) := by
      have := Real.log_lt_log (Real.exp_pos 2) hL_gt; rwa [Real.log_exp] at this
    have hw_le_L : Real.log z / (Real.log (Real.log z)) ^ 2 ≤ Real.log z :=
      div_le_self hL_pos.le (by nlinarith only [hlogL_gt2])
    have hlogw_le : Real.log (Real.log z / (Real.log (Real.log z)) ^ 2) ≤ Real.log (Real.log z) :=
      Real.log_le_log (div_pos hL_pos (by positivity)) hw_le_L
    have ha : Real.log 4 * (Real.log z / (Real.log (Real.log z)) ^ 2) ≤ (α / 2) * Real.log z := by
      have : Real.log 4 * (Real.log z / (Real.log (Real.log z)) ^ 2) =
          (Real.log 4 / (Real.log (Real.log z)) ^ 2) * Real.log z := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h1z.le hL_pos.le
    have hb : ((1400 : ℕ) : ℝ) * (K' * Real.log (Real.log z) + Real.log 2) + 6 * Real.log (Real.log z) + Real.log 2 ≤ (α / 2) * Real.log z :=
      (div_le_iff₀ hL_pos).mp h2z.le
    have hc : ((1400 : ℕ) : ℝ) * (K' * Real.log (Real.log z / (Real.log (Real.log z)) ^ 2) + Real.log 2) ≤
        ((1400 : ℕ) : ℝ) * (K' * Real.log (Real.log z) + Real.log 2) := by gcongr
    linarith only [ha, hb, hc]
  have hD_log_ev : ∀ᶠ z : ℝ in atTop,
      let L := Real.log z
      let w := L / (Real.log L) ^ 2
      Real.log (4 / β ^ 1400) + (2 * (1400 : ℕ) : ℝ) * (K' * Real.log w + Real.log 2) ≤ 3 * L / Real.log L := by
    have ht : Tendsto (fun L : ℝ => (Real.log (4 / β ^ 1400) + (2 * (1400 : ℕ) : ℝ) * (K' * Real.log L + Real.log 2)) * Real.log L / L) atTop (nhds 0) := by
      have h1 : Tendsto (fun L : ℝ => Real.log L / L ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have hsq := h1.mul h1; rw [mul_zero] at hsq
      have hll : Tendsto (fun L : ℝ => (Real.log L) ^ 2 / L) atTop (nhds 0) := by
        refine hsq.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        rw [div_mul_div_comm, ← sq, ← Real.rpow_add hL]; norm_num
      have hl : Tendsto (fun L : ℝ => Real.log L / L) atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have hcomb := (hll.const_mul ((2 * (1400 : ℕ) : ℝ) * K')).add (hl.const_mul (Real.log (4 / β ^ 1400) + (2 * (1400 : ℕ) : ℝ) * Real.log 2))
      rw [mul_zero, mul_zero, add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      field_simp; ring
    filter_upwards [hlog_atTop.eventually_gt_atTop (Real.exp 2),
      (ht.comp hlog_atTop).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3))] with z hL_gt htz
    dsimp only
    have hL_pos : 0 < Real.log z := lt_trans (Real.exp_pos 2) hL_gt
    have hlogL_gt2 : 2 < Real.log (Real.log z) := by
      have := Real.log_lt_log (Real.exp_pos 2) hL_gt; rwa [Real.log_exp] at this
    have hlogL_pos : 0 < Real.log (Real.log z) := by linarith only [hlogL_gt2]
    have hw_le_L : Real.log z / (Real.log (Real.log z)) ^ 2 ≤ Real.log z :=
      div_le_self hL_pos.le (by nlinarith only [hlogL_gt2])
    have hlogw_le : Real.log (Real.log z / (Real.log (Real.log z)) ^ 2) ≤ Real.log (Real.log z) :=
      Real.log_le_log (div_pos hL_pos (by positivity)) hw_le_L
    have h1 : Real.log (4 / β ^ 1400) + (2 * (1400 : ℕ) : ℝ) * (K' * Real.log (Real.log z) + Real.log 2) ≤
        3 * Real.log z / Real.log (Real.log z) := by
      rw [le_div_iff₀ hlogL_pos]; exact (div_le_iff₀ hL_pos).mp htz.le
    have h2 : (2 * (1400 : ℕ) : ℝ) * (K' * Real.log (Real.log z / (Real.log (Real.log z)) ^ 2) + Real.log 2) ≤
        (2 * (1400 : ℕ) : ℝ) * (K' * Real.log (Real.log z) + Real.log 2) := by gcongr
    linarith only [h1, h2]
  have hY_ev : ∀ᶠ z : ℝ in atTop, 2 ≤ z ^ 2 / (Real.log z) ^ 2 := by
    have h1 : Tendsto (fun z : ℝ => Real.log z / z) atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    filter_upwards [eventually_gt_atTop (1 : ℝ), h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with z hz hlt
    have hlog_pos : 0 < Real.log z := Real.log_pos hz
    have hle : Real.log z ≤ z / 2 := by
      have := (div_le_iff₀ (by linarith only [hz] : (0 : ℝ) < z)).mp hlt.le; linarith only [this]
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    nlinarith only [hle, hlog_pos]
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 2)),
    hw_atTop.eventually_ge_atTop (max U0_bin (max w0_sel 16)),
    hw_1_400.eventually_ge_atTop (max (8 / x) (max (1 / x) 16)),
    hlogw_sq_ev, hL6_w7_ev, hU_large_ev, hQ_log_ev, hD_log_ev, hY_ev]
    with z hz_big hw_ge hw_rpow hlogw_sq hL6_w7_z hU_large hQ_log hD_log hY_big
  dsimp only
  set L : ℝ := Real.log z
  set Y : ℕ := ⌊z ^ 2 / L ^ 2⌋₊
  set w : ℝ := L / (Real.log L) ^ 2
  set Z : ℝ := Real.exp (L / Real.log L)
  set Qs : Finset ℕ := Nat.primesLE ⌊w⌋₊
  set M0 : ℕ := ∏ p ∈ Qs, p
  set V : ℝ := ∏ p ∈ Qs, (1 - (p : ℝ)⁻¹)
  set μ : ℝ := (Y : ℝ) * V
  have hz_pos : 0 < z := lt_trans (Real.exp_pos _) hz_big
  have hL_gt : Real.exp 2 < L := by
    have := Real.log_lt_log (Real.exp_pos _) hz_big; rwa [Real.log_exp] at this
  have hL_pos : 0 < L := lt_trans (Real.exp_pos 2) hL_gt
  have hlogL_gt2 : 2 < Real.log L := by
    have := Real.log_lt_log (Real.exp_pos 2) hL_gt; rwa [Real.log_exp] at this
  have hlogL_pos : 0 < Real.log L := by linarith only [hlogL_gt2]
  have hw_ge_bin : U0_bin ≤ w := (le_max_left _ _).trans hw_ge
  have hw_ge_w0 : w0_sel ≤ w := ((le_max_left _ _).trans (le_max_right _ _)).trans hw_ge
  have hw_ge16 : 16 ≤ w := ((le_max_right _ _).trans (le_max_right _ _)).trans hw_ge
  have hw_pos : 0 < w := by linarith only [hw_ge16]
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith only [hw_ge16])
  have hZ_ge1 : 1 ≤ Z := Real.one_le_exp (div_nonneg hL_pos.le hlogL_pos.le)
  have hZ_pos : 0 < Z := by linarith only [hZ_ge1]
  have hY_ge2 : 2 ≤ Y := Nat.le_floor hY_big
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hM0_pos : 0 < M0 := Finset.prod_pos fun t ht => (Nat.mem_primesLE.mp ht).2.pos
  have hV_ge_mert : c0_mert / Real.log w ≤ V := by
    have hfl2 : 2 ≤ ⌊w⌋₊ := Nat.le_floor (by norm_num; linarith only [hw_ge16])
    have hm := hmertens ⌊w⌋₊ hfl2
    have hpeq : V = ∏ p ∈ (range (⌊w⌋₊ + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := rfl
    rw [hpeq]
    have hlog_fl : Real.log (⌊w⌋₊ : ℝ) ≤ Real.log w :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊w⌋₊)) (Nat.floor_le hw_pos.le)
    exact (div_le_div_of_nonneg_left hc0_mert_pos.le
      (Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊w⌋₊))) hlog_fl).trans hm
  have hV_pos : 0 < V := lt_of_lt_of_le (div_pos hc0_mert_pos hlogw_pos) hV_ge_mert
  have hM0_le_exp : (M0 : ℝ) ≤ Real.exp (Real.log 4 * w) := by
    have hlog_M0 : Real.log (M0 : ℝ) = Chebyshev.theta (⌊w⌋₊ : ℝ) := by
      dsimp only [M0, Qs]
      rw [Nat.cast_prod, Real.log_prod (fun t ht => Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp ht).2.ne_zero),
        Chebyshev.theta_eq_sum_primesLE]
      simp [Nat.floor_natCast]
    have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg ⌊w⌋₊)
    have hle : Real.log (M0 : ℝ) ≤ Real.log 4 * w := by
      rw [hlog_M0]
      exact hth.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hw_pos.le) (Real.log_nonneg (by norm_num)))
    calc (M0 : ℝ) = Real.exp (Real.log (M0 : ℝ)) := (Real.exp_log (by exact_mod_cast hM0_pos)).symm
      _ ≤ Real.exp (Real.log 4 * w) := Real.exp_le_exp.mpr hle
  -- Introduce all universally quantified parameters of `H4`.
  intro R U θ Qplus S C q0 a hit ns hR_lo hU_lo hU_hi hθ_lo hθ_hi
  set P : Finset ℕ := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
  set Uset : Finset ℕ := (Nat.primesLE ⌊(1 + θ) * U⌋₊) \ (Nat.primesLE ⌊U⌋₊)
  intro hq0C hq0_pos hC_card hC_spec hcop_all
  set cnt : ℕ → ℕ := fun d => ((Icc 1 Y).filter fun n =>
    (∀ p ∈ d.primeFactors, n ≡ a p [MOD p]) ∧ ∀ p ∈ Qs, ¬ (n ≡ a p [MOD p])).card
  intro hBad_card
  -- Handle `P = ∅` trivially.
  by_cases hP_empty : P = ∅
  · refine ⟨fun _ => ∅, C, Subset.refl _, ?_, ?_, ?_⟩
    · have hS_nn : 0 ≤ S := le_trans (by exact_mod_cast hq0_pos.le) (hC_spec q0 hq0C).2.1
      have hZ_le : Z ≤ Z ^ 4 := by
        have h1 : Z ^ 1 ≤ Z ^ 4 := pow_le_pow_right₀ hZ_ge1 (by norm_num)
        simpa using h1
      exact (div_le_div_of_nonneg_left hS_nn hZ_pos hZ_le).trans hC_card
    · simp [hP_empty]
    · intro q _; simp [hP_empty]
  have hP_ne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP_empty
  have hC_ne : C.Nonempty := ⟨q0, hq0C⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.rpow_pos_of_pos hz_pos α) hR_lo
  have hU_pos : 0 < U := lt_of_lt_of_le hw_pos hU_lo
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ_lo
  have hθ_le1 : θ ≤ 1 := hθ_hi.trans hx1
  have hS_pos : 0 < S := lt_of_lt_of_le (by exact_mod_cast hq0_pos) (hC_spec q0 hq0C).2.1
  have hQplus_pos : 0 < Qplus := lt_of_lt_of_le (by exact_mod_cast hq0_pos) (hC_spec q0 hq0C).2.2.1
  have hU_le_K' : U ≤ w ^ K' := hU_hi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hw_ge16]) (le_max_right 1 K))
  have hlogU_pos : 0 < Real.log U := Real.log_pos (by linarith only [hw_ge16, hU_lo])
  have hlogU_le : Real.log U ≤ K' * Real.log w := by
    have h1 := Real.log_le_log hU_pos hU_le_K'
    rwa [Real.log_rpow hw_pos] at h1
  have hbinU := (hU0_bin U (hw_ge_bin.trans hU_lo)).2 θ hθ_lo hθ_le1
  have hUset_ge_U : (x / 16) * U / (K' * Real.log w) ≤ (Uset.card : ℝ) := by
    change _ ≤ ((primeBin U θ).card : ℝ)
    calc (x / 16) * U / (K' * Real.log w)
        ≤ (x / 4) * U / (4 * Real.log U) := by
          rw [show (x / 4) * U / (4 * Real.log U) = (x / 16) * U / Real.log U by ring]
          exact div_le_div_of_nonneg_left (by positivity) hlogU_pos hlogU_le
      _ ≤ θ * U / (4 * Real.log U) := by gcongr
      _ ≤ ((primeBin U θ).card : ℝ) := hbinU.1
  have hUset_ge_w : (x / 16) * (w / Real.log w) / K' ≤ (Uset.card : ℝ) := by
    have h1 : (x / 16) * (w / Real.log w) / K' = (x / 16) * w / (K' * Real.log w) := by ring
    rw [h1]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU_lo (by positivity)) (by positivity)).trans hUset_ge_U
  have hUset_card_pos : (0 : ℝ) < (Uset.card : ℝ) := lt_of_lt_of_le (by positivity) hUset_ge_U
  have hUset_ne : Uset.Nonempty := Finset.card_pos.mp (by exact_mod_cast hUset_card_pos)
  have hUset_ne : Uset.Nonempty := Finset.card_pos.mp (by exact_mod_cast hUset_card_pos)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ 2 * R := by
    intro p hp
    have hm := (mem_primeBin hR_pos.le hθ_pos.le p).mp hp
    exact ⟨hm.1, hm.2.2.trans (by nlinarith only [hθ_le1, hR_pos])⟩
  have hUset_spec_full : ∀ u ∈ Uset, u.Prime ∧ U < (u : ℝ) ∧ (u : ℝ) ≤ 2 * U ∧ ⌊w⌋₊ < u ∧ (u : ℝ) ≤ 2 * w ^ K' := by
    intro u hu
    have hm := (mem_primeBin hU_pos.le hθ_pos.le u).mp hu
    have hu_hi : (u : ℝ) ≤ 2 * U := hm.2.2.trans (by nlinarith only [hθ_le1, hU_pos])
    have hfl_lt : ⌊w⌋₊ < u := by
      have h1 : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le hw_pos.le
      exact_mod_cast lt_of_le_of_lt (h1.trans hU_lo) hm.2.1
    exact ⟨hm.1, hm.2.1, hu_hi, hfl_lt, hu_hi.trans (by linarith only [hU_le_K'])⟩
  have hY_div_ge : ∀ p ∈ P, ∀ q ∈ C, ∀ u ∈ Uset, w ^ ((3 : ℝ) / 400) ≤ (Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ)) := by
    intro p hp q hq u hu
    have hlog_ge := ((hcop_all p hp u hu).2 q hq).2.2.2
    have hqp_pos : 0 < (p : ℝ) * (q : ℝ) * (u : ℝ) := by
      have hp' := (hP_spec p hp).1.pos
      have hq' := Nat.pos_of_ne_zero (hC_spec q hq).1.ne_zero
      have hu' := (hUset_spec_full u hu).1.pos
      positivity
    have h1 : ((3 : ℝ) / 400) * Real.log w ≤ Real.log ((Y : ℝ) / ((p : ℝ) * (q : ℝ) * (u : ℝ))) :=
      (le_div_iff₀ hlogw_pos).mp hlog_ge
    rw [← Real.log_rpow hw_pos] at h1
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (Real.rpow_pos_of_pos hw_pos _), Real.exp_log (div_pos hY_pos hqp_pos)] at h2
    exact h2
  -- Assemble the 4 scalar asymptotic bounds for `sampling_and_refinement_step 1400`.
  have hU_big : ((1400 : ℕ) : ℝ) ^ 2 / (Uset.card : ℝ) ≤ β ^ 1400 / 4 := by
    rw [div_le_iff₀ hUset_card_pos]
    have hU_b : 4 * ((1400 : ℕ) : ℝ) ^ 2 / β ^ 1400 ≤ (Uset.card : ℝ) := by
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < x * β ^ 1400)).mp hU_large
      have h4 : 4 * ((1400 : ℕ) : ℝ) ^ 2 / β ^ 1400 ≤ (x / 16) * (w / Real.log w) / K' := by
        rw [div_le_div_iff₀ (by positivity) hK'_pos]
        dsimp only [Function.comp_apply] at h3
        linarith only [h3]
      exact h4.trans hUset_ge_w
    have hmul := mul_le_mul_of_nonneg_left hU_b (by positivity : 0 ≤ β ^ 1400 / 4)
    have hl : β ^ 1400 / 4 * (4 * ((1400 : ℕ) : ℝ) ^ 2 / β ^ 1400) = ((1400 : ℕ) : ℝ) ^ 2 := by
      have : β ^ 1400 ≠ 0 := (pow_pos hβ 1400).ne'
      field_simp
    linarith only [hmul, hl]
  have hL6_w7_lt : 4 * (L ^ 6 / w ^ 7) < β ^ 1400 / 4 := by
    linarith only [hL6_w7_z]
  have hQ_bound : (M0 : ℝ) * (2 * w ^ K') ^ 1400 ≤ R / (2 * L ^ 6) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (M0 : ℝ) * (2 * w ^ K') ^ 1400 * (2 * L ^ 6) ≤
        Real.exp (Real.log 4 * w) * (2 * w ^ K') ^ 1400 * (2 * L ^ 6) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM0_le_exp (by positivity)) (by positivity)
    have hrhs_eq : Real.exp (Real.log 4 * w) * (2 * w ^ K') ^ 1400 * (2 * L ^ 6) =
        Real.exp (Real.log 4 * w + ((1400 : ℕ) : ℝ) * (K' * Real.log w + Real.log 2) + 6 * Real.log L + Real.log 2) := by
      rw [mul_assoc, ← Real.exp_log (by positivity : (0 : ℝ) < (2 * w ^ K') ^ 1400 * (2 * L ^ 6)), ← Real.exp_add]
      congr 1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hw_pos _).ne', Real.log_rpow hw_pos,
        Real.log_mul (by norm_num) (pow_pos hL_pos 6).ne', Real.log_pow]
      push_cast; ring
    have hzα : Real.exp (α * L) = z ^ α := by rw [Real.rpow_def_of_pos hz_pos, mul_comm]
    exact (h1.trans (by rw [hrhs_eq, ← hzα]; exact Real.exp_le_exp.mpr hQ_log)).trans hR_lo
  have hZ3_bound : (4 / β ^ 1400) * (2 * w ^ K') ^ (2 * 1400) ≤ Z ^ 3 := by
    have hlog_lhs : Real.log ((4 / β ^ 1400) * (2 * w ^ K') ^ (2 * 1400)) =
        Real.log (4 / β ^ 1400) + (2 * (1400 : ℕ) : ℝ) * (K' * Real.log w + Real.log 2) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hw_pos _).ne', Real.log_rpow hw_pos]
      push_cast; ring
    have hZ3_eq : Z ^ 3 = Real.exp (3 * L / Real.log L) := by
      dsimp only [Z]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hZ3_eq]
    calc (4 / β ^ 1400) * (2 * w ^ K') ^ (2 * 1400)
        = Real.exp (Real.log ((4 / β ^ 1400) * (2 * w ^ K') ^ (2 * 1400))) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (3 * L / Real.log L) := Real.exp_le_exp.mpr (by rw [hlog_lhs]; exact hD_log)
  let Bad : Finset ((ℕ × ℕ) × ℕ) := ((P ×ˢ C) ×ˢ Uset).filter fun t =>
    ns t.1.1 t.1.2 ∧ δ * (μ / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ))) <
      |(cnt (t.1.1 * t.1.2 * t.2) : ℝ) - (cnt (t.1.1 * t.1.2) : ℝ) / (t.2 : ℝ)|
  have hsel_w : ∀ (M : ℝ) (J N b0 step : ℕ), w ^ ((1 : ℝ) / 400) ≤ M → ((N - J : ℕ) : ℝ) ≤ M →
      (∀ t ∈ Qs, step.Coprime t) →
      (((Ico J N).filter fun j : ℕ => ∀ t ∈ Qs, ¬ (b0 + step * j ≡ a t [MOD t])).card : ℝ) ≤ Cs * M * V :=
    fun M J N b0 step hM hlen hcop => hsel_prog w M J N b0 step a hw_ge_w0 hM hlen hcop
  exact sampling_and_refinement_step 1400 (by norm_num) (by norm_num)
    hL_pos hw_pos hZ_pos hR_pos hQplus_pos hS_pos hδ hβ
    hP_ne hUset_ne hC_ne hC_card hP_spec
    (fun u hu => ⟨(hUset_spec_full u hu).1, (hUset_spec_full u hu).2.2.2.1, (hUset_spec_full u hu).2.2.2.2⟩)
    (fun p hp u hu => (hcop_all p hp u hu).1)
    (fun p hp q hq => by obtain ⟨u0, hu0⟩ := hUset_ne; exact ((hcop_all p hp u0 hu0).2 q hq).1)
    hU_big hL6_w7_lt hQ_bound hZ3_bound Bad (Finset.filter_subset _ _)
    (fun p q u h => (mem_filter.mp h).2.1) hBad_card
    (fun p hp q hq u hu hmem => by
      have hqs := hC_spec q hq
      obtain ⟨u0, hu0⟩ := hUset_ne
      exact frozen_discrepancy_step hx hδ hCs_pos hw_pos hw_ge16 hx_sel hw_rpow hY_pos hQplus_pos
        (hP_spec p hp).1 (hUset_spec_full u hu).1 hqs.1 (hcop_all p hp u hu).1
        ((hcop_all p hp u hu).2 q hq).1 ((hcop_all p hp u hu).2 q hq).2.1
        ((hcop_all p hp u0 hu0).2 q0 hq0C).2.2.1 (hUset_spec_full u hu).2.2.2.1
        hqs.2.2.1 hqs.2.2.2.1 hqs.2.2.2.2.1 hqs.2.2.2.2.2.1 hqs.2.2.2.2.2.2.1
        hqs.2.2.2.2.2.2.2.1 hqs.2.2.2.2.2.2.2.2 (hY_div_ge p hp q hq u hu) hsel_w hV_pos
        (mem_filter.mp hmem).2.2)
    (fun p hp s0 _ => by
      obtain ⟨u0, hu0⟩ := hUset_ne
      have hQp2 : Qplus ≤ 2 * (q0 : ℝ) := by
        have := (hC_spec q0 hq0C).2.2.2.1
        have hnn : (0 : ℝ) ≤ (q0 : ℝ) := Nat.cast_nonneg _
        nlinarith only [this, hx1, hnn]
      exact large_sieve_q_avg_step hx hδ hCs_pos hc0_mert_pos hK'1 hw_ge16 hU_lo hY_pos hQplus_pos
        hlogw_sq (hP_spec p hp).1 hq0_pos hQp2 hUset_ge_U hUset_ne
        (fun u hu => ⟨(hUset_spec_full u hu).1, (hUset_spec_full u hu).2.1, (hUset_spec_full u hu).2.2.1⟩)
        (fun u hu => hY_div_ge p hp q0 hq0C u hu)
        ((hcop_all p hp u0 hu0).2 q0 hq0C).2.2.1 hV_ge_mert hsel_w)

end H4Main
end H4MainSection

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 :=
  H4Main.h4_proof
