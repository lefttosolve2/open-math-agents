import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1
import Mathlib

/-!
# Prime powers among even partial sums of primes

We show that all proper prime powers together make a negligible contribution.
An elementary bound on the base and exponent handles powers of exponent at
least three. For squares we control the chord slopes between integer roots.
Partition the hits by the sum of two monotone integer quotients. On one
block the bounds on a chord force all the slopes to be identical, so the
roots are contained in an arithmetic progression.

For roots at most m the increasing slope makes the Selberg sieve effective.
For larger roots the quotient of the squared next prime by the sum is
twice the logarithm of that prime minus one, up to an error of order
the reciprocal logarithm. Thus if a chord has small reduced denominator,
its slope is the same across all such blocks and all the roots concerned
lie in one short interval. The other progressions have large totient.
The disjoint spans of the blocks let us add the sieve estimates.

A related argument for a weighted correction on the same sequence was
formalized by @xor2k in the third reduction of the even subsequence.
Here the slope estimates and the sieve give a direct cardinality result.

The declaration credits below identify the earlier prime number theorem,
sieve and higher power arguments. The proof uses only the original parent
statement and Mathlib as imports.
-/

-- Credit: @thehalvo

/-
# Ratio between the square of a cutoff and the sum of the primes below it

The main term for the sum is x² divided by twice log x. Retaining the next
term gives an error in the inverse ratio of order 1 divided by log x.
We obtain both terms by applying Abel summation to the function t divided by
log t against the jumps of theta, then bounding the residual integral.

The quantitative prime number theorem below is the accepted port from the
Erdős 402 development, with its original credits retained.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ef64575e28027599f213e330bb2b0ac4aefb7e28/proofs/Erdos402.erdos_402.variants.szegedy_zaharescu_weak.R1.H1.R1.H2.lean#L27-L5429


/-
# A quantitative prime number theorem for Erdős 402

This file extracts the proof of MediumPNT from the Erdős 454 long-chord step
in open-math-agents, contributed by sobrien032:
https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/da942fcbcd485eb0c2abd945b618003f9eee41bb/proofs/Erdos454.erdos_454.R1.H1.lean.
The later prime-counting consequences and the long-chord argument are omitted.
The source file's attribution and modifications notice follow.

This block adapts the following works, each licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).

1. PrimeNumberTheoremAnd, by Alex Kontorovich, Terence Tao and contributors, at commit
   2c476fa6441c607096d93c8fc7ac0a227a655dae: parts of Mathlib/Algebra/Notation/Support.lean,
   Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Auxiliary.lean, ZetaConj.lean,
   EulerMaclaurin.lean, Fourier.lean, Rectangle.lean, ResidueCalcOnRectangles.lean,
   ZetaBounds.lean, SmoothExistence.lean, MellinCalculus.lean, MediumPNT.lean and
   Consequences.lean. Auxiliary.lean carries this notice:

   Copyright (c) 2024 Michael Stoll. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: Michael Stoll

2. The quantitative prime-counting bridge in Erdos878Proofs/QuantitativePNT.lean, from the proof
   of Erdős Problem 878(iv) by Rivka Lipkovitz, developed with OpenAI Codex: the repository
   erdos-878-cofactor-asymptotic at commit 38d5164065e85d6ef02d1c39253389da1ca64fff.

Modified: ported to Lean 4.33.1 and the board's checker rules, trimmed to the declarations
needed for the error term, merged into one file, and the bridge moved into the namespace
PNTBridge with a final restatement, PNTBridge.piLi_bound.
-/

section PNT_Support

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function

end PNT_Support

section PNT_Basic

open Filter Real

theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end PNT_Basic

section PNT_Auxiliary

namespace Complex

lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt ofReal 1 x :=
  HasDerivAt.ofReal_comp <| hasDerivAt_id x

lemma differentiableAt_ofReal (x : ℝ) : DifferentiableAt ℝ ofReal x :=
  (hasDerivAt_ofReal x).differentiableAt

end Complex

lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt

lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv

lemma DifferentiableAt.ofReal_comp {z : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z :=
  hf.hasDerivAt.ofReal_comp.differentiableAt

open Complex ContinuousLinearMap in
lemma HasDerivAt.of_hasDerivAt_ofReal_comp {z : ℝ} {f : ℝ → ℝ} {u : ℂ}
    (hf : HasDerivAt (fun y ↦ (f y : ℂ)) u z) :
    ∃ u' : ℝ, u = u' ∧ HasDerivAt f u' z := by
  lift u to ℝ
  · have H := (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
    simp only [Function.comp_def, imCLM_apply, ofReal_im, deriv_const] at H
    rwa [eq_comm, comp_apply, imCLM_apply, toSpanSingleton_apply_one] at H
  refine ⟨u, rfl, ?_⟩
  convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
  rw [comp_apply, toSpanSingleton_apply_one, reCLM_apply, ofReal_re]

lemma DifferentiableAt.ofReal_comp_iff {z : ℝ} {f : ℝ → ℝ} :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z ↔ DifferentiableAt ℝ f z := by
  refine ⟨fun H ↦ ?_, ofReal_comp⟩
  obtain ⟨u, _, hu₂⟩ := H.hasDerivAt.of_hasDerivAt_ofReal_comp
  exact HasDerivAt.differentiableAt hu₂

lemma Differentiable.ofReal_comp_iff {f : ℝ → ℝ} :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) ↔ Differentiable ℝ f :=
  forall_congr' fun _ ↦ DifferentiableAt.ofReal_comp_iff

lemma deriv.ofReal_comp {z : ℝ} {f : ℝ → ℝ} :
    deriv (fun (y : ℝ) ↦ (f y : ℂ)) z = deriv f z := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hf' := mt DifferentiableAt.ofReal_comp_iff.mp hf
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf',
      Complex.ofReal_zero]

end PNT_Auxiliary

section PNT_ZetaConj

open scoped Complex ComplexConjugate

theorem deriv_conj_conj' (f : ℂ → ℂ) (p : ℂ) :
    deriv (fun z ↦ conj (f (conj z))) (conj p) = conj (deriv f p) := by
  trans deriv (conj ∘ f ∘ conj) (conj p)
  · rfl
  simp

theorem deriv_riemannZeta_conj (s : ℂ) :
    deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
  simp [← deriv_conj_conj']

theorem intervalIntegral_conj {f : ℝ → ℂ} {a b : ℝ} :
    ∫ (x : ℝ) in a..b, conj (f x) = conj (∫ (x : ℝ) in a..b, f x) := by
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_conj, ← RCLike.conj_smul,
    ← intervalIntegral.intervalIntegral_eq_integral_uIoc]

end PNT_ZetaConj

section PNT_EulerMaclaurin

open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  have := aestronglyMeasurable_B1
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring

end PNT_EulerMaclaurin

section PNT_Fourier

open Complex

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end PNT_Fourier

section PNT_Rectangle

open Complex Set Topology

open scoped Interval

def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩

end PNT_Rectangle

section PNT_ResidueCalcOnRectangles

open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)

noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ

lemma verticalIntegral_split_three (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [VerticalIntegral, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]

abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩

theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_ <;> refine integral_congr fun t ht ↦ h ?_
  exacts [mapsTo_rectangleBorder_left_im z w ht, mapsTo_rectangleBorder_right_im z w ht,
    mapsTo_rectangleBorder_right_re z w ht, mapsTo_rectangleBorder_left_re z w ht]

theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)

theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable

theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]

lemma ResidueTheoremOnRectangleWithSimplePole {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have hp := not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior
  have : Set.EqOn f (g + fun s ↦ A / (s - p)) (RectangleBorder z w) := fun s hs ↦ by
    rw [Pi.add_apply, ← principalPart ⟨rectangleBorder_subset_rectangle z w hs, by
      rintro rfl; exact hp hs⟩, Pi.sub_apply, sub_add_cancel]
  have t : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := fun s hs ↦
    ((differentiableAt_const A).div (differentiableAt_id.sub_const p)
      (sub_ne_zero.mpr hs.2)).differentiableWithinAt
  rw [RectangleIntegral'_congr this, RectangleIntegral', RectangleBorderIntegrable.add
    gHolo.rectangleBorderIntegrable (t.rectangleBorderIntegrable' pInRectInterior), smul_add,
    gHolo.vanishesOnRectangle subset_rfl, smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior

lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  obtain ⟨c, hc⟩ := f_near_p.bound
  obtain ⟨U, hU, hpU, h⟩ := mem_nhdsWithin.mp hc
  refine ⟨U, hU.mem_nhds hpU, c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa using h hx

theorem BddAbove_on_rectangle_of_bdd_near {z w p : ℂ} {f : ℂ → ℂ}
    (f_cont : ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, hV, hb⟩ := IsBigO_to_BddAbove f_near_p
  obtain ⟨W, hWV, hW, hpW⟩ := mem_nhds_iff.mp hV
  have hK : IsCompact (Rectangle z w \ W) := (isCompact_uIcc.reProdIm isCompact_uIcc).diff hW
  refine ((hK.bddAbove_image (f_cont.norm.mono fun x hx ↦ ⟨hx.1, by rintro rfl; exact hx.2 hpW⟩)).union
    hb).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  by_cases h : x ∈ W
  exacts [Or.inr ⟨x, ⟨hWV h, hx.2⟩, rfl⟩, Or.inl ⟨x, ⟨hx.1, h⟩, rfl⟩]

theorem ResidueTheoremOnRectangleWithSimplePole' {f : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p}))
    (near_p : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = A := by
  have gHolo : HolomorphicOn (f - fun s ↦ A / (s - p)) (Rectangle z w \ {p}) :=
    fHolo.sub fun s hs ↦ DifferentiableWithinAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.mpr hs.2)
  obtain ⟨h, hHolo, hEq⟩ := existsDifferentiableOn_of_bddAbove pInRectInterior gHolo
    (BddAbove_on_rectangle_of_bdd_near gHolo.continuousOn near_p)
  exact ResidueTheoremOnRectangleWithSimplePole zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq

end PNT_ResidueCalcOnRectangles
section PNT_ZetaBounds
open Complex Topology Filter Interval Set Asymptotics MeasureTheory
lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]
lemma one_div_cpow_eq_cpow_neg (x s : ℂ) : 1 / x ^ s = x ^ (-s) := by
  convert div_cpow_eq_cpow_neg 1 x s using 1; simp
lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]
lemma div_rpow_neg_eq_rpow_div {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (-s) / y ^ (-s) = (y / x) ^ s := by
  rw [div_eq_mul_inv, Real.rpow_neg hx, Real.rpow_neg hy, Real.div_rpow hy hx]; field_simp
lemma div_rpow_eq_rpow_div_neg {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ s / y ^ s = (y / x) ^ (-s) := by
  convert div_rpow_neg_eq_rpow_div (s := -s) hx hy using 1; simp only [neg_neg]
theorem analyticAt_riemannZeta {s : ℂ} (s_ne_one : s ≠ 1) :
  AnalyticAt ℂ riemannZeta s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds s_ne_one] with z hz using differentiableAt_riemannZeta hz
theorem differentiableAt_deriv_riemannZeta {s : ℂ} (s_ne_one : s ≠ 1) :
    DifferentiableAt ℂ (deriv riemannZeta) s := by
  exact (analyticAt_riemannZeta s_ne_one).deriv.differentiableAt
theorem ResidueMult {f g : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (g_holc : HolomorphicOn g U) (U_in_nhds : U ∈ 𝓝 p) {A : ℂ}
    (f_near_p : (f - (fun s ↦ A * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    (f * g - (fun s ↦ A * g p * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have : (f * g - fun s ↦ A * g p * (s - p)⁻¹)
      = (f - A • fun s ↦ (s - p)⁻¹) * g + fun s ↦ (A * (g s - g p) / (s - p)) := by
    ext; simp; ring
  rw[this]
  have p_in_U : p ∈ U := mem_of_mem_nhds U_in_nhds
  refine Asymptotics.IsBigO.add ?_ ?_
  · rw[← mul_one (1 : ℂ → ℂ)]
    refine Asymptotics.IsBigO.mul f_near_p ?_
    have g_cont : ContinuousAt g p := by
      exact (g_holc.continuousOn.continuousWithinAt p_in_U).continuousAt U_in_nhds
    have := g_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono this inf_le_left
  ·
    suffices (fun s ↦ A * ((s - p)⁻¹ * (g s - g p))) =O[𝓝[≠] p] 1 by
      convert! this using 2
      rw[div_eq_mul_inv]
      ring
    apply Asymptotics.IsBigO.const_mul_left
    have g_diff : HasDerivAt g (deriv g p) p :=
        (DifferentiableOn.differentiableAt g_holc U_in_nhds).hasDerivAt
    rw [hasDerivAt_iff_isLittleO] at g_diff
    apply Asymptotics.IsLittleO.isBigO at g_diff
    have : (fun x' ↦ deriv g p * (x' - p)) =O[𝓝 p] fun x' ↦ x' - p := by
      apply Asymptotics.IsBigO.const_mul_left
      exact Asymptotics.isBigO_refl (fun x ↦ x - p) (𝓝 p)
    have h1 := g_diff.add this
    have h2 : (fun x ↦ g x - g p) =O[𝓝 p] fun x' ↦ x' - p := by
      convert! h1 using 2
      simp
      ring
    refine (Asymptotics.isBigO_mul_iff_isBigO_div ?_).mpr ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_compl_iff, mem_singleton_iff] at hx
      exact inv_ne_zero (sub_ne_zero.mpr hx)
    · simp only [div_inv_eq_mul]
      refine Asymptotics.IsBigO.mono ?_ inf_le_left
      simpa
lemma zetaExt : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 = 1 ∧
    ∀ s, s ≠ 1 → riemannZeta s = g s / (s - 1) := by
  classical
  set g := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1
  have hd (w : ℂ) (hw : w ≠ 1) : DifferentiableAt ℂ g w :=
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq
      (by filter_upwards [eventually_ne_nhds hw] with x hx; simp [g, hx])
  refine ⟨g, fun w ↦ ?_, by simp [g], fun s hs ↦ ?_⟩
  · rcases eq_or_ne w 1 with rfl | hw
    · exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (eventually_nhdsWithin_of_forall hd) (continuousAt_update_same.mpr riemannZeta_residue_one)).differentiableAt
    · exact hd w hw
  · simp [g, hs, sub_ne_zero.mpr hs]
theorem riemannZetaLogDerivResidueBigO :
    (-deriv riemannZeta / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨g, hg, g1, hζ⟩ := zetaExt
  have h0 : g 1 ≠ 0 := by simp [g1]
  refine (((((hg.analyticAt 1).deriv.continuousAt.div (hg 1).continuousAt h0).neg).norm.isBoundedUnder_le.isBigO_one ℂ).mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hg 1).continuousAt.eventually_ne h0)] with z hz hgz
  have hz : z ≠ 1 := hz
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have e : riemannZeta =ᶠ[𝓝 z] g / fun w ↦ w - 1 := by
    filter_upwards [eventually_ne_nhds hz] with w hw using hζ w hw
  simp only [Pi.sub_apply, Pi.div_apply, Pi.neg_apply, e.deriv_eq, hζ z hz]
  rw [((hg z).hasDerivAt.div ((hasDerivAt_id' z).sub_const 1) hz').deriv]
  field_simp
  ring
noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)
lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]
lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring
lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]
lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx
lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])
lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf
lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx
lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf
lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1
lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1
lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]
lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩
lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp
lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s
lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)
lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  refine continuousOn_const.div ?_ ?_ |>.intervalIntegrable_of_Icc (le_of_lt a_lt_b)
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt <| ZetaSum_aux1_1' apos hx)
  · exact fun x hx h ↦ by rw [Real.rpow_eq_zero] at h <;> linarith [ZetaSum_aux1_1' apos hx]
lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  refine Measurable.add ?_ measurable_const |>.sub measurable_id
  exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  refine (Measurable.div ?_ <| measurable_id.pow_const _).aestronglyMeasurable
  exact _root_.continuous_abs.measurable.comp measurable_floor_add_half_sub
lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, _root_.abs_abs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num
lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos
lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h
lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
lemma Finset.Icc_eq_Ico (M N : ℕ) : Finset.Icc N M = Finset.Ico N (M + 1) := by
  ext a; simp only [Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith
lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]
lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3
lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]
lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop
lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]
lemma ZetaBnd_aux1 (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (hσ : σ ∈ Ioc 0 2) (ht : 2 ≤ |t|) :
    ‖(σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ 2 * |t| * N ^ (-σ) / σ := by
  rw [norm_mul, mul_div_assoc]
  rw [Set.mem_Ioc] at hσ
  apply mul_le_mul ?_ (ZetaBnd_aux1b N Npos hσ.1) (norm_nonneg _) (by positivity)
  refine le_trans (by apply norm_add_le) ?_
  simp only [Complex.norm_of_nonneg hσ.1.le, Complex.norm_mul, norm_real, Real.norm_eq_abs, norm_I,
    mul_one]
  linarith [hσ.2]
lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp
lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_ofPred_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf
noncomputable def ζ₀' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))
lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]
lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero
lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (ζ₀' N s) s := by
  unfold riemannZeta0 ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1
lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma HolomorphicOn_riemannZeta :
    HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_ofPred_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt
lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, ofPred_subset_ofPred, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    have e : U = {z : ℂ | 1 < z.re} ∪ {z | 0 < z.re} ∩ {z | 0 < z.im} ∪ {z | 0 < z.re} ∩ {z | z.im < 0}
        ∪ {z | 0 < z.re} ∩ {z | z.re < 1} := by
      ext z
      simp only [U, mem_union, mem_inter_iff, mem_ofPred_eq, ne_eq, Complex.ext_iff, one_re, one_im]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy z.re 1 with h | h | h
        · exact Or.inr ⟨h2, h⟩
        · rcases lt_trichotomy z.im 0 with h' | h' | h'
          · exact Or.inl (Or.inr ⟨h2, h'⟩)
          · exact absurd ⟨h, h'⟩ h1
          · exact Or.inl (Or.inl (Or.inr ⟨h2, h'⟩))
        · exact Or.inl (Or.inl (Or.inl h))
      · rintro (((h | h) | h) | h)
        · exact ⟨fun e ↦ by linarith [e.1], by linarith⟩
        · exact ⟨fun e ↦ by linarith [e.2, h.2], h.1⟩
        · exact ⟨fun e ↦ by linarith [e.2, h.2], h.1⟩
        · exact ⟨fun e ↦ by linarith [e.1, h.2], h.1⟩
    rw [e]
    exact (((convex_halfSpace_re_gt 1).isPreconnected.union (2 + I) (by norm_num) (by norm_num)
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected).union (2 - I)
      (by norm_num) (by norm_num) ((convex_halfSpace_re_gt 0).inter
      (convex_halfSpace_im_lt 0)).isPreconnected).union (1 / 2 + I) (by norm_num) (by norm_num)
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [ofPred_subset_ofPred, imp_self, forall_const, mem_ofPred_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast
lemma DerivZeta0EqDerivZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re)
    (s_ne_one : s ≠ 1) :
    deriv (riemannZeta0 N) s = deriv riemannZeta s := by
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have {x : ℂ} (hx : x ∈ U) : riemannZeta0 N x = riemannZeta x := by
    simp only [mem_ofPred_eq, U] at hx; exact Zeta0EqZeta (N := N) N_pos hx.2 hx.1
  refine deriv_eqOn isOpen_aux ?_ (by simp [s_ne_one, reS_pos])
  intro x hx
  have hζ := HolomorphicOn_riemannZeta.mono (by aesop)|>.hasDerivAt (s := U) <|
    isOpen_aux.mem_nhds hx
  exact hζ.hasDerivWithinAt.congr (fun y hy ↦ this hy) (this hx)
lemma le_trans₄ {α : Type*} [Preorder α] {a b c d : α} : a ≤ b → b ≤ c → c ≤ d → a ≤ d :=
  fun hab hbc hcd ↦ le_trans (le_trans hab hbc) hcd
lemma lt_trans₄ {α : Type*} [Preorder α] {a b c d : α} : a < b → b < c → c < d → a < d :=
  fun hab hbc hcd ↦ lt_trans (lt_trans hab hbc) hcd
lemma norm_add₅_le {E : Type*} [SeminormedAddGroup E] (a : E) (b : E) (c : E) (d : E) (e : E) :
    ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  apply le_trans <| norm_add_le (a + b + c + d) e
  simp only [add_le_add_iff_right]; apply norm_add₄_le
lemma norm_add₆_le {E : Type*} [SeminormedAddGroup E] (a : E) (b : E) (c : E) (d : E) (e : E)
    (f : E) :
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  apply le_trans <| norm_add_le (a + b + c + d + e) f
  simp only [add_le_add_iff_right]; apply norm_add₅_le
lemma mul_le_mul₃ {α : Type*} {a b c d e f : α} [MulZeroClass α] [Preorder α] [PosMulMono α]
    [MulPosMono α] (h₁ : a ≤ b) (h₂ : c ≤ d) (h₃ : e ≤ f) (c0 : 0 ≤ c) (b0 : 0 ≤ b)
    (e0 : 0 ≤ e) : a * c * e ≤ b * d * f := by
  apply mul_le_mul (mul_le_mul h₁ h₂ c0 b0) h₃ e0 <| mul_nonneg b0 <| le_trans c0 h₂
lemma ZetaBnd_aux2 {n : ℕ} {t A σ : ℝ} (Apos : 0 < A) (σpos : 0 < σ) (n_le_t : n ≤ |t|)
    (σ_ge : (1 : ℝ) - A / Real.log |t| ≤ σ) :
    ‖(n : ℂ) ^ (-(σ + t * I))‖ ≤ (n : ℝ)⁻¹ * Real.exp A := by
  set s := σ + t * I
  by_cases n0 : n = 0
  · simp_rw [n0, CharP.cast_eq_zero, inv_zero, zero_mul]
    rw [Complex.zero_cpow ?_]
    · simp
    · exact fun h ↦ σpos.ne' <| zero_eq_neg.mp <| zero_re ▸ h ▸ (by simp [s])
  have n_gt_0 : 0 < n := Nat.pos_of_ne_zero n0
  have n_gt_0' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n_gt_0
  have n_ge_1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr <| Nat.succ_le_of_lt n_gt_0
  calc
    _ = |((n : ℝ) ^ (-σ))| := ?_
    _ ≤ Real.exp (Real.log n * -σ) := Real.abs_rpow_le_exp_log_mul (n : ℝ) (-σ)
    _ ≤ Real.exp (Real.log n *  -(1 - A / Real.log t)) := ?_
    _ ≤ Real.exp (- Real.log n + A) := Real.exp_le_exp_of_le ?_
    _ ≤ _ := by rw [Real.exp_add, Real.exp_neg, Real.exp_log n_gt_0']
  · have : ‖(n : ℂ) ^ (-s)‖ = n ^ (-s.re) := norm_cpow_eq_rpow_re_of_pos n_gt_0' (-s)
    rw [this, abs_eq_self.mpr <| Real.rpow_nonneg n_gt_0'.le _]; simp [s]
  · apply Real.exp_le_exp_of_le <| mul_le_mul_of_nonneg_left _ <| Real.log_nonneg n_ge_1
    rw [neg_sub, neg_le_sub_iff_le_add, add_comm, ← Real.log_abs]; linarith
  · simp only [neg_sub, le_neg_add_iff_add_le]
    ring_nf
    conv => rw [mul_comm, ← mul_assoc, ← Real.log_abs]; rhs; rw [← one_mul A]
    gcongr
    by_cases ht1 : |t| = 1
    · simp [ht1]
    apply (inv_mul_le_iff₀ ?_).mpr
    · convert! Real.log_le_log n_gt_0' n_le_t using 1; rw [mul_one]
    · exact Real.log_pos <| lt_of_le_of_ne (le_trans n_ge_1 n_le_t) <| fun t ↦ ht1 (t.symm)
lemma logt_gt_one {t : ℝ} (t_ge : 3 ≤ t) : 1 < Real.log t :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
lemma UpperBnd_aux {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (σ_ge : 1 - A / Real.log |t| ≤ σ) :
    let N := ⌊|t|⌋₊;
    0 < N ∧ N ≤ |t| ∧ 1 < Real.log |t| ∧ 1 - A < σ ∧ 0 < σ ∧ σ + t * I ≠ 1 := by
  intro N
  have Npos : 0 < N := Nat.floor_pos.mpr (by linarith)
  have N_le_t : N ≤ |t| := Nat.floor_le <| abs_nonneg _
  have logt_gt := logt_gt_one t_gt.le
  have σ_gt : 1 - A < σ := by
    apply lt_of_lt_of_le ((sub_lt_sub_iff_left (a := 1)).mpr ?_) σ_ge
    exact (div_lt_iff₀ (by linarith)).mpr <| lt_mul_right hA.1 logt_gt
  refine ⟨Npos, N_le_t, logt_gt, σ_gt, by linarith [hA.2], ?_⟩
  contrapose! t_gt
  simp only [Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, one_re, add_im, mul_im, zero_add, one_im] at t_gt
  norm_num [t_gt.2]
lemma UpperBnd_aux2 {A σ t : ℝ} (t_ge : 3 < |t|) (σ_ge : 1 - A / Real.log |t| ≤ σ) :
      |t| ^ (1 - σ) ≤ Real.exp A := by
  have : |t| ^ (1 - σ) ≤ |t| ^ (A / Real.log |t|) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  apply le_trans this ?_
  conv => lhs; lhs; rw [← Real.exp_log (by linarith : 0 < |t|)]
  rw [div_eq_mul_inv, Real.rpow_mul (by positivity), ← Real.exp_mul, ← Real.exp_mul, mul_comm,
    ← mul_assoc, inv_mul_cancel₀, one_mul]
  apply Real.log_ne_zero.mpr; split_ands <;> linarith
lemma riemannZeta0_zero_aux (N : ℕ) (Npos : 0 < N) :
    ∑ x ∈ Finset.Ico 0 N, ((x : ℝ))⁻¹ = ∑ x ∈ Finset.Ico 1 N, ((x : ℝ))⁻¹ := by
  have : Finset.Ico 1 N ⊆ Finset.Ico 0 N := by
    intro x hx
    simp only [Finset.mem_Ico, Nat.Ico_zero_eq_range, Finset.mem_range] at hx ⊢
    exact hx.2
  rw [← Finset.sum_sdiff (s₁ := Finset.Ico 1 N) (s₂ := Finset.Ico 0 N) this]
  have : Finset.Ico 0 N \ Finset.Ico 1 N = Finset.range 1 := by
    ext a
    simp only [Nat.Ico_zero_eq_range, Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico, not_and,
      not_lt, Finset.range_one, Finset.mem_singleton]
    exact ⟨fun _ ↦ by omega, fun ha ↦ ⟨by simp [ha, Npos], by omega⟩⟩
  rw [this]; simp
lemma UpperBnd_aux3 {A C σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2))
    (σ_ge : 1 - A / Real.log |t| ≤ σ) (t_gt : 3 < |t|) (hC : 2 ≤ C) : let N := ⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N + 1), (n : ℂ) ^ (-(σ + t * I))‖ ≤
      Real.exp A * C * Real.log |t| := by
  intro N
  obtain ⟨Npos, N_le_t, _, _, σPos, _⟩ := UpperBnd_aux hA t_gt σ_ge
  have logt_gt := logt_gt_one t_gt.le
  have (n : ℕ) (hn : n ∈ Finset.range (N + 1)) := ZetaBnd_aux2 (n := n) hA.1 σPos ?_ σ_ge
  · replace := norm_sum_le_of_le (Finset.range (N + 1)) this
    rw [← Finset.sum_mul, mul_comm _ (Real.exp A)] at this
    rw [mul_assoc]
    apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
    have : 1 + Real.log (N : ℝ) ≤ C * Real.log |t| := by
      by_cases hN : N = 1
      · simp only [hN, Nat.cast_one, Real.log_one, add_zero]
        have : 2 * 1 ≤ C * Real.log |t| := mul_le_mul hC logt_gt.le (by linarith) (by linarith)
        linarith
      · rw [(by ring : C * Real.log |t| = Real.log |t| + (C - 1) * Real.log |t|),
          ← one_mul <| Real.log (N: ℝ)]
        apply add_le_add logt_gt.le
        refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
        exact Real.log_le_log (by positivity) N_le_t
    refine le_trans ?_ this
    convert! harmonic_eq_sum_Icc ▸ harmonic_le_one_add_log N
    · simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.range_eq_Ico]
      rw [riemannZeta0_zero_aux (N + 1) (by linarith)]; congr! 1
  · simp only [Finset.mem_range] at hn
    linarith [(by exact_mod_cast (by omega : n ≤ N) : (n : ℝ) ≤ N)]
lemma Nat.self_div_floor_bound {t : ℝ} (t_ge : 1 ≤ |t|) : let N := ⌊|t|⌋₊;
    (|t| / N) ∈ Icc 1 2 := by
  intro N
  have Npos : 0 < N := Nat.floor_pos.mpr (by linarith)
  have N_le_t : N ≤ |t| := Nat.floor_le <| abs_nonneg _
  constructor
  · apply le_div_iff₀ (by simp [Npos]) |>.mpr; simp [N_le_t]
  · apply div_le_iff₀ (by positivity) |>.mpr
    suffices |t| < N + 1 by linarith [(by exact_mod_cast (by omega) : 1 ≤ (N : ℝ))]
    apply Nat.lt_floor_add_one
lemma UpperBnd_aux5 {σ t : ℝ} (t_ge : 3 < |t|) (σ_le : σ ≤ 2) : (|t| / ⌊|t|⌋₊) ^ σ ≤ 4 := by
  obtain ⟨h₁, h₂⟩ := Nat.self_div_floor_bound (by linarith)
  calc _ ≤ ((|t| / ↑⌊|t|⌋₊) ^ (2 : ℝ)) := by gcongr
       _ ≤ (2 : ℝ) ^ (2 : ℝ) := by gcongr
       _ = 4 := by norm_num
lemma UpperBnd_aux6 {σ t : ℝ} (t_ge : 3 < |t|) (hσ : σ ∈ Ioc (1 / 2) 2)
    (neOne : σ + t * I ≠ 1) (Npos : 0 < ⌊|t|⌋₊) (N_le_t : ⌊|t|⌋₊ ≤ |t|) :
    ⌊|t|⌋₊ ^ (1 - σ) / ‖1 - (σ + t * I)‖ ≤ |t| ^ (1 - σ) * 2 ∧
    ⌊|t|⌋₊ ^ (-σ) / 2 ≤ |t| ^ (1 - σ) ∧ ⌊|t|⌋₊ ^ (-σ) / σ ≤ 8 * |t| ^ (-σ) := by
  have bnd := UpperBnd_aux5 t_ge hσ.2
  have bnd' : (|t| / ⌊|t|⌋₊) ^ σ ≤ 2 * |t| := by linarith
  split_ands
  · apply (div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm).mpr
    conv => rw [mul_assoc]; rhs; rw [mul_comm]
    apply (div_le_iff₀ <| Real.rpow_pos_of_pos (by linarith) _).mp
    rw [div_rpow_eq_rpow_div_neg (by positivity) (by positivity), neg_sub]
    refine le_trans₄ ?_ bnd' ?_
    · exact Real.rpow_le_rpow_of_exponent_le (one_le_div (by positivity) |>.mpr N_le_t) (by simp)
    · apply (mul_le_mul_iff_right₀ (by norm_num)).mpr; simpa using abs_im_le_norm (1 - (σ + t * I))
  · apply div_le_iff₀ (by norm_num) |>.mpr
    rw [Real.rpow_sub (by linarith), Real.rpow_one, div_mul_eq_mul_div, mul_comm]
    apply div_le_iff₀ (by positivity) |>.mp
    convert! bnd' using 1
    rw [← Real.rpow_neg (by linarith), div_rpow_neg_eq_rpow_div (by positivity) (by positivity)]
  · apply div_le_iff₀ (by linarith [hσ.1]) |>.mpr
    rw [mul_assoc, mul_comm, mul_assoc]
    apply div_le_iff₀' (by positivity) |>.mp
    apply le_trans ?_ (by linarith [hσ.1] : 4 ≤ σ * 8)
    convert! bnd using 1; exact div_rpow_neg_eq_rpow_div (by positivity) (by positivity)
lemma ZetaUpperBnd' {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (hσ : σ ∈ Icc (1 - A / Real.log |t|) 2) :
    let C := Real.exp A * (5 + 8 * 2);
    let N := ⌊|t|⌋₊;
    let s := σ + t * I;
    ‖∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s‖ + ‖(N : ℂ) ^ (1 - s) / (1 - s)‖
    + ‖(N : ℂ) ^ (-s) / 2‖
    + ‖s * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖
    ≤ C * Real.log |t| := by
  intros C N s
  obtain ⟨Npos, N_le_t, logt_gt, σ_gt, σPos, neOne⟩ := UpperBnd_aux hA t_gt hσ.1
  replace σ_gt : 1 / 2 < σ := by linarith [hA.2]
  calc
    _ ≤ Real.exp A * 2 * Real.log |t| + ‖N ^ (1 - s) / (1 - s)‖ + ‖(N : ℂ) ^ (-s) / 2‖ +
      ‖s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + ‖N ^ (1 - s) / (1 - s)‖ + ‖(N : ℂ) ^ (-s) / 2‖ +
      2 * |t| * N ^ (-σ) / σ  := ?_
    _ = Real.exp A * 2 * Real.log |t| + N ^ (1 - σ) / ‖(1 - s)‖ + N ^ (-σ) / 2 +
      2 * |t| * N ^ (-σ) / σ  := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + |t| ^ (1 - σ) * 2 +
        |t| ^ (1 - σ) + 2 * |t| * (8 * |t| ^ (-σ)) := ?_
    _ = Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * |t| ^ (1 - σ) := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * Real.exp A * 1 := ?_
    _ ≤ Real.exp A * 2 * Real.log |t| + (3 + 8 * 2) * Real.exp A * Real.log |t| := ?_
    _ = _ := by ring
  · simp only [add_le_add_iff_right, one_div_cpow_eq_cpow_neg]
    convert UpperBnd_aux3 (C := 2) hA hσ.1 t_gt le_rfl using 1
  · simp only [add_le_add_iff_left]; exact ZetaBnd_aux1 N (by linarith) ⟨σPos, hσ.2⟩ (by linarith)
  · simp only [norm_div, RCLike.norm_ofNat, s]
    congr <;> (convert norm_natCast_cpow_of_pos Npos _; simp)
  · have ⟨h₁, h₂, h₃⟩ := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t
    gcongr
    rw [mul_div_assoc]
    gcongr
  · ring_nf; conv => lhs; rhs; lhs; rw [mul_comm |t|]
    rw [← Real.rpow_add_one (by positivity)]; ring_nf
  · simp only [Real.log_abs, add_le_add_iff_left, mul_one]
    exact mul_le_mul_iff_right₀ (by positivity) |>.mpr <| UpperBnd_aux2 t_gt hσ.1
  · simp only [add_le_add_iff_left]
    apply mul_le_mul_iff_right₀ (by norm_num [Real.exp_pos]) |>.mpr <| logt_gt.le
lemma ZetaUpperBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Icc (1 - A / Real.log |t|) 2), ‖riemannZeta (σ + t * I)‖ ≤ C * Real.log |t| := by
  let A := (1 / 2 : ℝ)
  let C := Real.exp A * (5 + 8 * 2)
  refine ⟨A, ⟨by norm_num, by norm_num⟩, C, (by positivity), ?_⟩
  intro σ t t_gt ⟨σ_ge, σ_le⟩
  obtain ⟨Npos, _, _, _, σPos, neOne⟩ := UpperBnd_aux ⟨by norm_num, by norm_num⟩ t_gt σ_ge
  rw [← Zeta0EqZeta Npos (by simp [σPos]) neOne]
  apply le_trans (by apply norm_add₄_le) ?_
  convert! ZetaUpperBnd' ⟨by norm_num, le_rfl⟩ t_gt ⟨σ_ge, σ_le⟩ using 1; simp
lemma norm_complex_log_ofNat (n : ℕ) : ‖(n : ℂ).log‖ = (n : ℝ).log := by
  have := Complex.ofReal_log (x := (n : ℝ)) (Nat.cast_nonneg n)
  rw [(by simp : ((n : ℝ) : ℂ) = (n : ℂ))] at this
  rw [← this, Complex.norm_of_nonneg]
  exact Real.log_natCast_nonneg n
lemma Finset.Icc0_eq (N : ℕ) : Finset.Icc 0 N = {0} ∪ Finset.Icc 1 N := by
  refine Finset.ext_iff.mpr ?_
  intro a
  cases a
  · simp only [Finset.mem_Icc, le_refl, zero_le, and_self, Finset.mem_union, Finset.mem_singleton,
    nonpos_iff_eq_zero, one_ne_zero, and_true, or_false]
  · simp only [Finset.mem_Icc, le_add_iff_nonneg_left, zero_le, true_and, Finset.mem_union,
    Finset.mem_singleton, add_eq_zero, one_ne_zero, and_false, false_or]
lemma harmonic_eq_sum_Icc0_aux (N : ℕ) :
    ∑ i ∈ Finset.Icc 0 N, (i : ℝ)⁻¹ = ∑ i ∈ Finset.Icc 1 N, (i : ℝ)⁻¹ := by
  rw [Finset.Icc0_eq, Finset.sum_union]
  · simp only [Finset.sum_singleton, CharP.cast_eq_zero, inv_zero, zero_add]
  · simp only [Finset.disjoint_singleton_left, Finset.mem_Icc, nonpos_iff_eq_zero, one_ne_zero,
    zero_le, and_true, not_false_eq_true]
lemma harmonic_eq_sum_Icc0 (N : ℕ) : ∑ i ∈ Finset.Icc 0 N, (i : ℝ)⁻¹ = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc0_aux, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
lemma DerivUpperBnd_aux1 {A C σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2))
    (σ_ge : 1 - A / Real.log |t| ≤ σ) (t_gt : 3 < |t|) (hC : 2 ≤ C) : let N := ⌊|t|⌋₊;
    ‖∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)‖
      ≤ Real.exp A * C * (Real.log |t|) ^ 2 := by
  intro N
  obtain ⟨Npos, N_le_t, _, _, σPos, _⟩ := UpperBnd_aux hA t_gt σ_ge
  have logt_gt := logt_gt_one t_gt.le
  have logN_pos : 0 ≤ Real.log N := Real.log_nonneg (by norm_cast)
  have fact0 {n : ℕ} (hn : n ≤ N) : n ≤ |t| := by linarith [(by exact_mod_cast hn : (n : ℝ) ≤ N)]
  have fact1 {n : ℕ} (hn : n ≤ N) :
    ‖(n : ℂ) ^ (-(σ + t * I))‖ ≤ (n : ℝ)⁻¹ * A.exp := ZetaBnd_aux2 hA.1 σPos (fact0 hn) σ_ge
  have fact2 {n : ℕ} (hn : n ≤ N) : Real.log n ≤ Real.log |t| := by
    cases n
    · simp only [CharP.cast_eq_zero, Real.log_zero]; linarith
    · exact Real.log_le_log (by exact_mod_cast Nat.add_one_pos _) (fact0 hn)
  have fact3 (n : ℕ) (hn : n ≤ N) :
    ‖-1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)‖ ≤ (n : ℝ)⁻¹ * Real.exp A * (Real.log |t|) := by
    convert! mul_le_mul (fact1 hn) (fact2 hn) (Real.log_natCast_nonneg n) (by positivity)
    simp only [norm_mul, norm_div, norm_neg, norm_one, one_div, natCast_log, ← norm_inv, cpow_neg]
    congr; exact norm_complex_log_ofNat n
  have := norm_sum_le_of_le (Finset.range (N + 1))
    (by simp only [Finset.mem_range, Nat.lt_succ_iff]; exact fact3)
  rw [← Finset.sum_mul, ← Finset.sum_mul, mul_comm _ A.exp, mul_assoc] at this
  rw [mul_assoc]
  apply le_trans this <| (mul_le_mul_iff_right₀ A.exp_pos).mpr ?_
  rw [pow_two, ← mul_assoc, Finset.range_eq_Ico, ← Finset.Icc_eq_Ico, harmonic_eq_sum_Icc0]
  apply le_trans (mul_le_mul (h₁ := harmonic_le_one_add_log (n := N)) (le_refl (Real.log |t|))
    (by linarith) (by linarith))
  apply (mul_le_mul_iff_left₀ (by linarith)).mpr
  rw [(by ring : C * Real.log |t| = Real.log |t| + (C - 1) * Real.log |t|),
      ← one_mul <| Real.log (N: ℝ)]
  refine add_le_add logt_gt.le <| mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
  exact Real.log_le_log (by positivity) N_le_t
lemma DerivUpperBnd_aux2 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 →
    1 / 2 < σ → ‖-↑N ^ (1 - s) / (1 - s) ^ 2‖ ≤ A.exp * 2 * (1 / 3) := by
  intro N s Npos N_le_t neOne σ_gt
  dsimp only [s]
  simp_rw [norm_div, norm_neg, norm_pow, norm_natCast_cpow_of_pos Npos _,
    sub_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero]
  have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.1
  rw [(by ring_nf : N ^ (1 - σ) / ‖1 - (↑σ + ↑t * I)‖ ^ 2 =
          N ^ (1 - σ) / ‖1 - (↑σ + ↑t * I)‖ * 1 / ‖1 - (↑σ + ↑t * I)‖)]
  apply mul_le_mul ?_ ?_ (inv_nonneg.mpr <| norm_nonneg _) ?_
  · rw [mul_one]; exact le_trans h (by gcongr; exact UpperBnd_aux2 t_gt hσ.1)
  · rw [inv_eq_one_div, div_le_iff₀ <| norm_pos_iff.mpr <| sub_ne_zero_of_ne neOne.symm,
        mul_comm, ← mul_div_assoc, mul_one, le_div_iff₀ (by norm_num), one_mul]
    apply le_trans t_gt.le ?_
    rw [← abs_neg]; convert! abs_im_le_norm (1 - (σ + t * I)); simp
  · exact mul_nonneg (Real.exp_nonneg _) (by norm_num)
theorem DerivUpperBnd_aux3 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖↑(N : ℝ).log * ↑N ^ (1 - s) / (1 - s)‖ ≤ A.exp * 2 * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div, norm_mul, mul_div_assoc, mul_comm]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.1
    convert le_trans h ?_ using 1
    · simp [s, norm_natCast_cpow_of_pos Npos _, N]
    · gcongr; exact UpperBnd_aux2 t_gt hσ.1
  · rw [natCast_log, norm_complex_log_ofNat]
    exact Real.log_le_log (by positivity) N_le_t
theorem DerivUpperBnd_aux4 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖↑(N : ℝ).log * (N : ℂ) ^ (-s) / 2‖ ≤ A.exp * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  rw [norm_div, norm_mul, mul_div_assoc, mul_comm, RCLike.norm_ofNat]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.2.1
    convert le_trans h (UpperBnd_aux2 t_gt hσ.1) using 1
    simp [s, norm_natCast_cpow_of_pos Npos _, N]
  · rw [natCast_log, norm_complex_log_ofNat]
    exact Real.log_le_log (by positivity) N_le_t
theorem DerivUpperBnd_aux5 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → 1 / 2 < σ →
    ‖1 * ∫ (x : ℝ) in Ioi (N : ℝ), (↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1)‖ ≤
    1 / 3 * (2 * |t| * ↑N ^ (-σ) / σ) := by
  intro N s Npos σ_gt
  have neZero : s ≠ 0 := by
    contrapose! σ_gt
    simp only [Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, zero_re, add_im, mul_im, zero_add, zero_im, s] at σ_gt
    linarith
  have : 1 = 1 / s * s := by field_simp
  nth_rewrite 1 [this]
  rw [mul_assoc, norm_mul]
  apply mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · simp only [s, norm_div, norm_one]
    apply one_div_le_one_div (norm_pos_iff.mpr neZero) (by norm_num) |>.mpr
    apply le_trans t_gt.le ?_
    convert! abs_im_le_norm (σ + t * I); simp
  · have hσ : σ ∈ Ioc 0 2 := ⟨(by linarith), hσ.2⟩
    simp only [s]
    have := ZetaBnd_aux1 N (by omega) hσ (by linarith)
    simp only [div_cpow_eq_cpow_neg] at this
    convert! this using 1; congr; funext x; ring_nf
theorem DerivUpperBnd_aux6 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    0 < N → ↑N ≤ |t| → ↑σ + ↑t * I ≠ 1 → 1 / 2 < σ →
    2 * |t| * ↑N ^ (-σ) / σ ≤ 2 * (8 * A.exp) := by
  intro N Npos N_le_t neOne σ_gt
  rw [mul_div_assoc, mul_assoc]
  apply mul_le_mul_iff_right₀ (by norm_num) |>.mpr
  have h := UpperBnd_aux6 t_gt ⟨σ_gt, hσ.2⟩ neOne Npos N_le_t |>.2.2
  apply le_trans (mul_le_mul_iff_right₀ (a := |t|) (by positivity) |>.mpr h) ?_
  rw [← mul_assoc, mul_comm _ 8, mul_assoc]
  gcongr
  convert! UpperBnd_aux2 t_gt hσ.1 using 1
  rw [mul_comm, ← Real.rpow_add_one (by positivity)]; ring_nf
lemma DerivUpperBnd_aux7_1 {x σ t : ℝ} (hx : 1 ≤ x) :
    let s := ↑σ + ↑t * I;
    ‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖ = |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log := by
  have xpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have : ‖(x.log : ℂ)‖ = x.log := Complex.norm_of_nonneg <| Real.log_nonneg hx
  simp [← norm_real, this, Complex.norm_cpow_eq_rpow_re_of_pos xpos, ← Real.norm_eq_abs, ← ofReal_ofNat,
    ← ofReal_inv, ← ofReal_add, ← ofReal_sub, ← ofReal_intCast, one_div]
lemma DerivUpperBnd_aux7_2 {x σ : ℝ} (hx : 1 ≤ x) :
    |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log ≤ x ^ (-σ - 1) * x.log := by
  rw [← one_mul (x ^ (-σ - 1) * Real.log x), mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by bound)
  exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
lemma DerivUpperBnd_aux7_3 {x σ : ℝ} (xpos : 0 < x) (σnz : σ ≠ 0) :
    HasDerivAt (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t))
      (x ^ (-σ - 1) * Real.log x) x := by
  have h1 := Real.hasDerivAt_rpow_const (p := -σ) (Or.inl xpos.ne.symm)
  have h2 := h1.const_mul (1 / σ^2)
  have cancel : 1 / σ^2 * σ = 1 / σ := by field_simp
  rw [neg_mul, mul_neg, ← mul_assoc, cancel] at h2
  have h3 := Real.hasDerivAt_log xpos.ne.symm
  have h4 := HasDerivAt.mul (h1.const_mul (1 / σ)) h3
  have cancel := Real.rpow_add xpos (-σ) (-1)
  have : -σ + -1 = -σ - 1 := by rfl
  rw [← Real.rpow_neg_one x, mul_assoc (1 / σ) (x ^ (-σ)), ← cancel, this] at h4
  convert! h2.add h4 |>.neg using 1
  field_simp; ring
lemma DerivUpperBnd_aux7_3' {a σ : ℝ} (apos : 0 < a) (σnz : σ ≠ 0) :
    ∀ x ∈ Ici a, HasDerivAt (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t))
      (x ^ (-σ - 1) * Real.log x) x := by
  intro x hx
  simp at hx
  exact DerivUpperBnd_aux7_3 (by linarith) σnz
lemma DerivUpperBnd_aux7_nonneg {a σ : ℝ} (ha : 1 ≤ a) :
    ∀ x ∈ Ioi a, 0 ≤ x ^ (-σ - 1) * Real.log x := by
  intro x hx
  simp at hx
  bound
lemma DerivUpperBnd_aux7_tendsto {σ : ℝ} (σpos : 0 < σ) :
    Tendsto (fun t ↦ -(1 / σ ^ 2 * t ^ (-σ) + 1 / σ * t ^ (-σ) * Real.log t)) atTop (nhds 0) := by
  have h1 := tendsto_rpow_neg_atTop σpos
  have h2 := h1.const_mul (1 / σ^2)
  have h3 : Tendsto (fun t : ℝ ↦ t ^ (-σ) * Real.log t) atTop (nhds 0) := by
    have := Real.tendsto_pow_log_div_pow_atTop σ 1 σpos
    simp only [Real.rpow_one] at this
    apply Tendsto.congr' _ this
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [mul_comm]
    apply div_rpow_eq_rpow_neg _ _ _ hx
  have h4 := h3.const_mul (1 / σ)
  have h5 := (h2.add h4).neg
  convert h5 using 1
  · ext; ring
  simp
lemma DerivUpperBnd_aux7_4 {a σ : ℝ} (σpos : 0 < σ) (ha : 1 ≤ a) :
    IntegrableOn (fun x ↦ x ^ (-σ - 1) * Real.log x) (Ioi a) volume := by
  apply integrableOn_Ioi_deriv_of_nonneg' (l := 0)
  · exact DerivUpperBnd_aux7_3' (by linarith) (by linarith)
  · exact DerivUpperBnd_aux7_nonneg ha
  · exact DerivUpperBnd_aux7_tendsto σpos
lemma DerivUpperBnd_aux7_5 {a σ : ℝ} (σpos : 0 < σ) (ha : 1 ≤ a) :
    IntegrableOn (fun x ↦ |(↑⌊x⌋ + (1 : ℝ) / 2 - x)| * x ^ (-σ - 1) * Real.log x)
      (Ioi a) volume := by
  simp_rw [mul_assoc]
  apply Integrable.bdd_mul (c := 1 / 2) <| DerivUpperBnd_aux7_4 σpos ha
  · exact Measurable.aestronglyMeasurable <| Measurable.abs measurable_floor_add_half_sub
  apply ae_of_all
  intro x
  simp only [Real.norm_eq_abs, _root_.abs_abs]
  exact  ZetaSum_aux1_3 x
lemma DerivUpperBnd_aux7_integral_eq {a σ : ℝ} (ha : 1 ≤ a) (σpos : 0 < σ) :
    ∫ (x : ℝ) in Ioi a, x ^ (-σ - 1) * Real.log x =
      1 / σ^2 * a ^ (-σ) + 1 / σ * a ^ (-σ) * Real.log a := by
  convert integral_Ioi_of_hasDerivAt_of_nonneg'
    (DerivUpperBnd_aux7_3' (by linarith) (by linarith))
    (DerivUpperBnd_aux7_nonneg ha) (DerivUpperBnd_aux7_tendsto σpos) using 1
  ring
theorem DerivUpperBnd_aux7 {A σ t : ℝ} (t_gt : 3 < |t|) (hσ : σ ∈ Icc (1 - A / |t|.log) 2) :
    let N := ⌊|t|⌋₊;
    let s := ↑σ + ↑t * I;
    0 < N → ↑N ≤ |t| → s ≠ 1 → 1 / 2 < σ →
    ‖s * ∫ (x : ℝ) in Ioi (N : ℝ), (↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖ ≤
      6 * |t| * ↑N ^ (-σ) / σ * |t|.log := by
  intro N s Npos N_le_t neOne σ_gt
  have σpos : 0 < σ := lt_trans (by norm_num) σ_gt
  rw [norm_mul, (by ring : 6 * |t| * ↑N ^ (-σ) / σ * Real.log |t| = (2 * |t|) * (3 * ↑N ^ (-σ) / σ * Real.log |t|))]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply le_trans (by apply norm_add_le)
    simp [abs_of_pos σpos]
    linarith [hσ.2]
  apply le_trans (by apply norm_integral_le_integral_norm)
  calc ∫ (x : ℝ) in Ioi (N : ℝ), ‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖
    _ = ∫ (x : ℝ) in Ioi (N : ℝ), |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log := by
      apply setIntegral_congr_fun (by measurability)
      intro x hx
      simp only [mem_Ioi] at hx
      exact DerivUpperBnd_aux7_1 (lt_of_le_of_lt (mod_cast Npos) hx).le
    _ ≤ ∫ (x : ℝ) in Ioi (N : ℝ), x ^ (-σ - 1) * x.log := by
      apply setIntegral_mono_on _ _ (by measurability)
      · intro x hx
        exact DerivUpperBnd_aux7_2 (lt_of_le_of_lt (mod_cast Npos) hx).le
      · apply DerivUpperBnd_aux7_5 σpos (mod_cast Npos)
      apply DerivUpperBnd_aux7_4 σpos (mod_cast Npos)
    _ = 1 / σ^2 * N ^ (-σ) + 1 / σ * N ^ (-σ) * Real.log N :=
      DerivUpperBnd_aux7_integral_eq (mod_cast Npos) σpos
    _ ≤ 3 * ↑N ^ (-σ) / σ * |t|.log := by
      have h2 : 1 / σ * ↑N ^ (-σ) * Real.log ↑N ≤ ↑N ^ (-σ) / σ * Real.log |t| := calc
        _ = ↑N ^ (-σ) / σ * Real.log N := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.log_le_log (mod_cast Npos) N_le_t
      have : 2 ≤ 2 * Real.log |t| := by
        nth_rewrite 1  [← mul_one 2]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact logt_gt_one t_gt.le |>.le
      have h1 : 1 / σ^2 * ↑N ^ (-σ) ≤ 2 * ↑N ^ (-σ) / σ * Real.log |t| := calc
        1 / σ^2 * ↑N ^ (-σ) = (↑N ^ (-σ) / σ) * (1 / σ) := by ring
        _ ≤ ↑N ^ (-σ) / σ * (2 * Real.log |t|):= by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply le_trans _ this
          exact (one_div_le σpos (by norm_num)).mpr σ_gt.le
        _ = _ := by ring
      convert! add_le_add h1 h2 using 1
      ring
lemma ZetaDerivUpperBnd' {A σ t : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) (t_gt : 3 < |t|)
    (hσ : σ ∈ Icc (1 - A / Real.log |t|) 2) :
    let C := Real.exp A * 59;
    let N := ⌊|t|⌋₊;
    let s := σ + t * I;
    ‖∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * (Real.log n)‖ +
      ‖-(N : ℂ) ^ (1 - s) / (1 - s) ^ 2‖ +
      ‖(Real.log N) * (N : ℂ) ^ (1 - s) / (1 - s)‖ +
      ‖(Real.log N) * (N : ℂ) ^ (-s) / 2‖ +
      ‖(1 * ∫ (x : ℝ) in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1))‖ +
      ‖s * ∫ (x : ℝ) in Ioi (N : ℝ),
        (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1) * -(Real.log x)‖
        ≤ C * Real.log |t| ^ 2 := by
  dsimp only
  obtain ⟨Npos, N_le_t, logt_gt, σ_gt, _, neOne⟩ := UpperBnd_aux hA t_gt hσ.1
  replace σ_gt : 1 / 2 < σ := by linarith [hA.2]
  have h6 := DerivUpperBnd_aux6 t_gt hσ Npos N_le_t neOne σ_gt
  have e0 := Real.exp_pos A
  have := mul_le_mul_of_nonneg_right (by linarith [show 6 * |t| * ↑⌊|t|⌋₊ ^ (-σ) / σ =
    3 * (2 * |t| * ↑⌊|t|⌋₊ ^ (-σ) / σ) by ring] : 6 * |t| * ↑⌊|t|⌋₊ ^ (-σ) / σ ≤ 48 * Real.exp A)
    (by linarith : 0 ≤ Real.log |t|)
  have := mul_le_mul_of_nonneg_left (by nlinarith : Real.log |t| ≤ Real.log |t| ^ 2) e0.le
  have := mul_le_mul_of_nonneg_left (by nlinarith : 1 ≤ Real.log |t| ^ 2) e0.le
  linarith [DerivUpperBnd_aux1 hA hσ.1 t_gt le_rfl, DerivUpperBnd_aux2 t_gt hσ Npos N_le_t neOne σ_gt,
    DerivUpperBnd_aux3 t_gt hσ Npos N_le_t neOne σ_gt, DerivUpperBnd_aux4 t_gt hσ Npos N_le_t neOne σ_gt,
    DerivUpperBnd_aux5 t_gt hσ Npos σ_gt, DerivUpperBnd_aux7 t_gt hσ Npos N_le_t neOne σ_gt]
lemma ZetaDerivUpperBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Icc (1 - A / Real.log |t|) 2),
    ‖deriv riemannZeta (σ + t * I)‖ ≤ C * Real.log |t| ^ 2 := by
  obtain ⟨A, hA, _, _, _⟩ := ZetaUpperBnd
  let C := Real.exp A * 59
  refine ⟨A, hA, C, by positivity, ?_⟩
  intro σ t t_gt ⟨σ_ge, σ_le⟩
  obtain ⟨Npos, N_le_t, _, _, σPos, neOne⟩ := UpperBnd_aux hA t_gt σ_ge
  rw [← DerivZeta0EqDerivZeta Npos (by simp [σPos]) neOne]
  set N : ℕ := ⌊|t|⌋₊
  rw [(HasDerivAtZeta0 Npos (s := σ + t * I) (by simp [σPos]) neOne).deriv]
  dsimp only [ζ₀']
  rw [← add_assoc]
  set aa := ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ (σ + t * I) * (Real.log n)
  set bb := -(N : ℂ) ^ (1 - (σ + t * I)) / (1 - (σ + t * I)) ^ 2
  set cc := (Real.log N) * (N : ℂ) ^ (1 - (σ + t * I)) / (1 - (σ + t * I))
  set dd := (Real.log N) * (N : ℂ) ^ (-(σ + t * I)) / 2
  set ee := 1 * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(σ + t * I) - 1)
  set ff := (σ + t * I) * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(σ + t * I) - 1) * -(Real.log x)
  rw [(by ring : aa + (bb + cc) + dd + ee + ff = aa + bb + cc + dd + ee + ff)]
  apply le_trans (by apply norm_add₆_le) ?_
  convert ZetaDerivUpperBnd' hA t_gt ⟨σ_ge, σ_le⟩
lemma ZetaNear1BndExact :
    ∃ (c : ℝ) (_ : 0 < c), ∀ (σ : ℝ) (_ : σ ∈ Ioc 1 2), ‖riemannZeta σ‖ ≤ c / (σ - 1) := by
  obtain ⟨g, hg, -, hζ⟩ := zetaExt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hg.continuous.comp continuous_ofReal).continuousOn
  refine ⟨max C 1, by positivity, fun σ hσ ↦ ?_⟩
  have h1 : (0:ℝ) < σ - 1 := by linarith [hσ.1]
  rw [hζ σ (by exact_mod_cast hσ.1.ne'), norm_div, ← ofReal_one, ← ofReal_sub, norm_real,
    Real.norm_of_nonneg h1.le]
  exact div_le_div_of_nonneg_right ((hC σ (Ioc_subset_Icc_self hσ)).trans (le_max_left _ _)) h1.le
lemma norm_zeta_product_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖riemannZeta (1 + x) ^ 3 * riemannZeta (1 + x + I * y) ^ 4 * riemannZeta (1 + x + 2 * I * y)‖ ≥ 1 := by
  have h₀ : 1 < ( 1 + x : ℂ).re := by simp[hx]
  have h₁ : 1 < (1 + x + I * y).re := by simp [hx]
  have h₂ : 1 < (1 + x + 2 * I * y).re := by simp [hx]
  simpa only [one_pow, norm_mul, norm_pow, DirichletCharacter.LSeries_modOne_eq,
    LSeries_one_eq_riemannZeta, h₀, h₁, h₂] using
    DirichletCharacter.norm_LSeries_product_ge_one (1 : DirichletCharacter ℂ 1) hx y
lemma ZetaInvBound1 {σ t : ℝ} (σ_gt : 1 < σ) :
    1 / ‖riemannZeta (σ + t * I)‖ ≤ ‖riemannZeta σ‖ ^ ((3 : ℝ) / 4) * ‖riemannZeta (σ + 2 * t * I)‖ ^ ((1 : ℝ) / 4) := by
  apply (div_le_iff₀ ?_).mpr
  · apply (Real.rpow_le_rpow_iff (z := 4) (by norm_num) ?_ (by norm_num)).mp
    · simp only [Real.one_rpow]
      rw [Real.mul_rpow, Real.mul_rpow, ← Real.rpow_mul, ← Real.rpow_mul]
      · simp only [isUnit_iff_ne_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          IsUnit.div_mul_cancel, Real.rpow_one]
        conv => rw [mul_assoc]; rhs; rhs; rw [mul_comm]
        rw [← mul_assoc]
        have := norm_zeta_product_ge_one (x := σ - 1) (by linarith) t
        simp_rw [ge_iff_le, norm_mul, norm_pow, ofReal_sub, ofReal_one, add_sub_cancel, ← Real.rpow_natCast] at this
        convert this using 3 <;> ring_nf
      any_goals ring_nf
      any_goals apply norm_nonneg
      any_goals apply Real.rpow_nonneg <| norm_nonneg _
      apply mul_nonneg <;> apply Real.rpow_nonneg <| norm_nonneg _
    · refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> simp [Real.rpow_nonneg]
  · have s_ne_one : σ + t * I ≠ 1 := by
      contrapose! σ_gt; apply le_of_eq; apply And.left; simpa [Complex.ext_iff] using σ_gt
    simpa using riemannZeta_ne_zero_of_one_le_re (by simp [σ_gt.le])
lemma ZetaInvBound2 :
    ∃ C > 0, ∀ {σ : ℝ} (_ : σ ∈ Ioc 1 2) (t : ℝ) (_ : 3 < |t|),
    1 / ‖riemannZeta (σ + t * I)‖ ≤ C * (σ - 1) ^ (-(3 : ℝ) / 4) * (Real.log |t|) ^ ((1 : ℝ) / 4) := by
  obtain ⟨A, ha, C, hC, h⟩ := ZetaUpperBnd
  obtain ⟨c, hc, h_inv⟩ := ZetaNear1BndExact
  refine ⟨(2 * C) ^ ((1 : ℝ)/ 4) * c ^ ((3 : ℝ)/ 4), by positivity, fun {σ} hσ t ht ↦ ?_⟩
  have h1 : 0 < σ - 1 := by linarith [hσ.1]
  have hL := logt_gt_one ht.le
  have h2t : 3 < |2 * t| := by rw [abs_mul, abs_two]; linarith
  have h2 : Real.log |2 * t| ≤ 2 * Real.log |t| := by
    rw [abs_mul, abs_two, Real.log_mul two_ne_zero (by linarith : (0:ℝ) < |t|).ne']
    linarith [Real.log_two_lt_d9]
  have h0 : 0 ≤ A / Real.log |2 * t| := div_nonneg ha.1.le (Real.log_nonneg (by linarith))
  have h3 := h σ (2 * t) h2t ⟨by linarith [hσ.1], hσ.2⟩
  push_cast at h3
  calc _ ≤ _ := ZetaInvBound1 hσ.1
    _ ≤ (c / (σ - 1)) ^ ((3 : ℝ) / 4) * (2 * C * Real.log |t|) ^ ((1 : ℝ) / 4) :=
      mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (h_inv σ hσ) (by norm_num))
        (Real.rpow_le_rpow (norm_nonneg _) (by linarith [mul_le_mul_of_nonneg_left h2 hC.le])
        (by norm_num)) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.div_rpow hc.le h1.le, Real.mul_rpow (by positivity) (by linarith), neg_div,
        Real.rpow_neg h1.le]
      ring
lemma ZetaLowerBound3 :
    ∃ c > 0, ∀ {σ : ℝ} (_ : σ ∈ Ioc 1 2) (t : ℝ) (_ : 3 < |t|),
    c * (σ - 1) ^ ((3 : ℝ) / 4) / (Real.log |t|) ^ ((1 : ℝ) / 4) ≤ ‖riemannZeta (σ + t * I)‖ := by
  obtain ⟨C, hC, h⟩ := ZetaInvBound2
  refine ⟨C⁻¹, inv_pos.mpr hC, fun {σ} hσ t ht ↦ ?_⟩
  have h1 : 0 < σ - 1 := by linarith [hσ.1]
  have ha := Real.rpow_pos_of_pos h1 ((3 : ℝ) / 4)
  have hL := Real.rpow_pos_of_pos (by linarith [logt_gt_one ht.le] : 0 < Real.log |t|) ((1 : ℝ) / 4)
  have := h hσ t ht
  rw [neg_div, Real.rpow_neg h1.le] at this
  calc _ = 1 / (C * ((σ - 1) ^ ((3 : ℝ) / 4))⁻¹ * Real.log |t| ^ ((1 : ℝ) / 4)) := by
        field_simp [ha.ne', hL.ne', hC.ne']
    _ ≤ _ := (one_div_le (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ.1)))
      (mul_pos (mul_pos hC (inv_pos.mpr ha)) hL)).mp this
lemma deriv_fun_re {t : ℝ} {f : ℂ → ℂ} (diff : ∀ (σ : ℝ), DifferentiableAt ℂ f (↑σ + ↑t * I)) :
    (deriv fun {σ₂ : ℝ} ↦ f (σ₂ + t * I)) = fun (σ : ℝ) ↦ deriv f (σ + t * I) := by
  ext σ
  have := deriv_comp (h := fun (σ : ℝ) ↦ σ + t * I) (h₂ := f) σ (diff σ) ?_
  · simp only [deriv_add_const', _root_.deriv_ofReal, mul_one] at this
    exact this
  · apply DifferentiableAt.add_const _ <| differentiableAt_ofReal σ
lemma Zeta_eq_int_derivZeta {σ₁ σ₂ t : ℝ} (t_ne_zero : t ≠ 0) :
    (∫ σ in σ₁..σ₂, deriv riemannZeta (σ + t * I)) = riemannZeta (σ₂ + t * I) - riemannZeta (σ₁ + t * I) := by
  have diff : ∀ (σ : ℝ), DifferentiableAt ℂ riemannZeta (σ + t * I) := by
    intro σ
    refine differentiableAt_riemannZeta ?_
    contrapose! t_ne_zero; apply And.right; simpa [Complex.ext_iff] using t_ne_zero
  apply intervalIntegral.integral_deriv_eq_sub'
  · exact deriv_fun_re diff
  · intro s _
    apply DifferentiableAt.comp
    · exact (diff s).restrictScalars ℝ
    · exact DifferentiableAt.add_const (c := t * I) <| differentiableAt_ofReal _
  · apply ContinuousOn.comp (g := deriv riemannZeta) ?_ ?_ (mapsTo_image _ _)
    · apply HasDerivAt.continuousOn (f' := deriv <| deriv riemannZeta)
      intro x hx
      apply hasDerivAt_deriv_iff.mpr
      replace hx : x ≠ 1 := by
        contrapose! hx
        simp only [hx, mem_image, Complex.ext_iff, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero, one_re, add_im, mul_im, zero_add, one_im, not_exists,
          not_and]
        exact fun _ _ _ ↦ t_ne_zero
      exact differentiableAt_deriv_riemannZeta hx
    · exact continuous_ofReal.continuousOn.add continuousOn_const
lemma Zeta_diff_Bnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ₁ σ₂ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : 1 - A / Real.log |t| ≤ σ₁) (_ : σ₂ ≤ 2) (_ : σ₁ < σ₂),
    ‖riemannZeta (σ₂ + t * I) - riemannZeta (σ₁ + t * I)‖ ≤  C * Real.log |t| ^ 2 * (σ₂ - σ₁) := by
  obtain ⟨A, hA, C, Cpos, hC⟩ := ZetaDerivUpperBnd
  refine ⟨A, hA, C, Cpos, ?_⟩
  intro σ₁ σ₂ t t_gt σ₁_ge σ₂_le σ₁_lt_σ₂
  have t_ne_zero : t ≠ 0 := by contrapose! t_gt; simp only [t_gt, abs_zero, Nat.ofNat_nonneg]
  rw [← Zeta_eq_int_derivZeta t_ne_zero]
  convert intervalIntegral.norm_integral_le_of_norm_le_const ?_ using 1
  · congr; rw [_root_.abs_of_nonneg (by linarith)]
  · intro σ hσ; rw [uIoc_of_le σ₁_lt_σ₂.le, mem_Ioc] at hσ
    exact hC σ t t_gt ⟨le_trans σ₁_ge hσ.1.le, le_trans hσ.2 σ₂_le⟩
lemma ZetaInvBnd_aux' {t : ℝ} (logt_gt_one : 1 < Real.log |t|) : Real.log |t| < Real.log |t| ^ (9 : ℝ) := by
  nth_rewrite 1 [← Real.rpow_one <| Real.log |t|]
  exact mod_cast Real.rpow_lt_rpow_left_iff (y := 1) (z := 9) logt_gt_one |>.mpr (by norm_num)
lemma ZetaInvBnd_aux {t : ℝ} (logt_gt_one : 1 < Real.log |t|) : Real.log |t| ≤ Real.log |t| ^ (9 : ℝ) :=
    ZetaInvBnd_aux' logt_gt_one |>.le
lemma ZetaInvBnd_aux2 {A C₁ C₂ : ℝ} (Apos : 0 < A) (C₁pos : 0 < C₁) (C₂pos : 0 < C₂)
    (hA : A ≤ 1 / 2 * (C₁ / (C₂ * 2)) ^ (4 : ℝ)) :
    0 < (C₁ * A ^ (3 / 4 : ℝ) - C₂ * 2 * A)⁻¹ := by
  simp only [inv_pos, sub_pos]
  apply div_lt_iff₀ (by positivity) |>.mp
  rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), mul_assoc]
  apply lt_div_iff₀' (by positivity) |>.mp
  nth_rewrite 1 [← Real.rpow_one A]
  rw [← Real.rpow_add (by positivity)]
  norm_num
  apply Real.rpow_lt_rpow_iff (z := 4) (by positivity) (by positivity) (by positivity) |>.mp
  rw [← Real.rpow_mul (by positivity)]
  norm_num
  apply lt_of_le_of_lt hA
  rw [div_mul_comm, mul_one, Real.rpow_ofNat]
  apply half_lt_self
  positivity
lemma ZetaLowerBndIco :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (c : ℝ) (_ : 0 < c), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ (9 : ℝ)) (1 + A / (Real.log |t|) ^ (9 : ℝ))),
    c / (Real.log |t|) ^ (7 : ℝ) ≤ ‖riemannZeta (σ + t * I)‖ := by
  obtain ⟨C', C'pos, hC₁⟩ := ZetaInvBound2
  obtain ⟨A', hA', C₂, C₂pos, hC₂⟩ := Zeta_diff_Bnd
  set C₁ := 1 / C'
  let A := min A' <| (1 / 2 : ℝ) * (C₁ / (C₂ * 2)) ^ (4 : ℝ)
  have Apos : 0 < A := by have := hA'.1; positivity
  have Ale : A ≤ 1 / 2 := by dsimp only [A]; apply min_le_iff.mpr; left; exact hA'.2
  set C := (C₁ * A ^ (3 / 4 : ℝ) - C₂ * 2 * A)⁻¹
  have Cpos : 0 < C := by
    refine ZetaInvBnd_aux2 (by positivity) (by positivity) (by positivity) ?_
    apply min_le_right
  refine ⟨A, ⟨Apos, by linarith [hA'.2]⟩ , C⁻¹, inv_pos.mpr Cpos, ?_⟩
  intro σ t t_gt hσ
  have logt_gt_one := logt_gt_one t_gt.le
  have σ_ge : 1 - A / Real.log |t| ≤ σ := by
    apply le_trans ?_ hσ.1
    suffices A / Real.log |t| ^ (9 : ℝ) ≤ A / Real.log |t| by linarith
    exact div_le_div₀ Apos.le (by rfl) (by positivity) <| ZetaInvBnd_aux logt_gt_one
  obtain ⟨_, _, neOne⟩ := UpperBnd_aux ⟨Apos, Ale⟩ t_gt σ_ge
  set σ' := 1 + A / Real.log |t| ^ (9 : ℝ)
  have σ'_gt : 1 < σ' := by simp only [σ', lt_add_iff_pos_right]; positivity
  have σ'_le : σ' ≤ 2 := by
    simp only [σ']
    suffices A / Real.log |t| ^ (9 : ℝ) < 1 by linarith
    apply div_lt_one (by positivity) |>.mpr
    exact lt_trans₄ (by linarith) logt_gt_one <| ZetaInvBnd_aux' logt_gt_one
  set s := σ + t * I
  set s' := σ' + t * I
  have e : C⁻¹ / Real.log |t| ^ (7 : ℝ) = 1 / (C * Real.log |t| ^ (7 : ℝ)) := by
    rw [div_mul_eq_div_div, one_div]
  rw [e]
  have pos_aux : 0 < (σ' - 1) := by linarith
  calc
    _ ≥ ‖riemannZeta s'‖ - ‖riemannZeta s - riemannZeta s'‖ := ?_
    _ ≥ C₁ * (σ' - 1) ^ ((3 : ℝ)/ 4) * Real.log |t|  ^ ((-1 : ℝ)/ 4) - C₂ * Real.log |t| ^ 2 * (σ' - σ) := ?_
    _ ≥ C₁ * (A / Real.log |t| ^ (9 : ℝ)) ^ ((3 : ℝ)/ 4) * Real.log |t| ^ ((-1 : ℝ)/ 4) - C₂ * Real.log |t| ^ (2 : ℝ) * 2 * A / Real.log |t| ^ (9 : ℝ) := ?_
    _ ≥ C₁ * A ^ ((3 : ℝ)/ 4) * Real.log |t| ^ (-7 : ℝ) - C₂ * 2 * A * Real.log |t| ^ (-7 : ℝ) := ?_
    _ = (C₁ * A ^ ((3 : ℝ)/ 4) - C₂ * 2 * A) * Real.log |t| ^ (-7 : ℝ) := by ring
    _ ≥ _ := ?_
  · apply ge_iff_le.mpr
    convert norm_sub_norm_le (a := riemannZeta s') (b := riemannZeta s' - riemannZeta s) using 1
    · rw [(by simp : riemannZeta s' - riemannZeta s = -(riemannZeta s - riemannZeta s'))]; simp only [norm_neg]
    · simp
  · apply sub_le_sub
    · have := one_div_le ?_ (by positivity) |>.mp <| hC₁ ⟨σ'_gt, σ'_le⟩ t t_gt
      · convert this using 1
        rw [one_div, mul_inv_rev, mul_comm, mul_inv_rev, mul_comm _ C'⁻¹]
        simp only [one_div C', C₁]
        congr <;> (rw [← Real.rpow_neg (by linarith), neg_div]); rw [neg_neg]
      · apply norm_pos_iff.mpr <| riemannZeta_ne_zero_of_one_lt_re (by simp [σ'_gt])
    · rw [(by simp : riemannZeta s - riemannZeta s' = -(riemannZeta s' - riemannZeta s)), norm_neg]
      refine hC₂ σ σ' t t_gt ?_ σ'_le <| by rw [Set.mem_Ico] at hσ; exact hσ.2
      apply le_trans ?_ hσ.1
      rw [tsub_le_iff_right, ← add_sub_right_comm, le_sub_iff_add_le, add_le_add_iff_left]
      exact div_le_div₀ hA'.1.le (by simp [A]) (by positivity) <| ZetaInvBnd_aux logt_gt_one
  · apply sub_le_sub (by simp only [add_sub_cancel_left, σ']; exact_mod_cast le_rfl) ?_
    rw [mul_div_assoc, mul_assoc _ 2 _]
    apply mul_le_mul (by exact_mod_cast le_rfl) ?_ (by linarith [hσ.2]) (by positivity)
    suffices h : σ' + (1 - A / Real.log |t| ^ (9 : ℝ)) ≤ (1 + A / Real.log |t| ^ (9 : ℝ)) + σ by
      simp only [tsub_le_iff_right]
      convert! le_sub_right_of_add_le h using 1; ring_nf
    exact add_le_add (by linarith) (by linarith [hσ.1])
  · simp_rw [tsub_le_iff_right, div_eq_mul_inv _ (Real.log |t| ^ (9 : ℝ))]
    rw [← Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul (by positivity)]
    ring_nf
    conv => rhs; lhs; rw [mul_assoc, ← Real.rpow_add (by positivity)]
    rw [(by ring : C₂ * Real.log |t| ^ (2 : ℝ) * A * Real.log |t| ^ (-9 : ℝ) * 2 = C₂ * (Real.log |t| ^ (2 : ℝ) * Real.log |t| ^ (-9 : ℝ) ) * A * 2)]
    rw [← Real.rpow_add (by positivity)]; norm_num; group; exact le_rfl
  · apply div_le_iff₀ (by positivity) |>.mpr
    conv => rw [mul_assoc]; rhs; rhs; rw [mul_comm C, ← mul_assoc, ← Real.rpow_add (by positivity)]
    have := inv_inv C ▸ mul_inv_cancel₀ (a := C⁻¹) (by positivity) |>.symm.le
    simpa [C] using this
lemma ZetaInvBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ (9 : ℝ)) (1 + A / (Real.log |t|) ^ (9 : ℝ))),
    1 / ‖riemannZeta (σ + t * I)‖ ≤ C * (Real.log |t|) ^ (7 : ℝ) := by
  obtain ⟨A, hA, c, hc, h⟩ := ZetaLowerBndIco
  refine ⟨A, hA, c⁻¹, inv_pos.mpr hc, fun σ t ht hσ ↦ ?_⟩
  have hL := Real.rpow_pos_of_pos (one_pos.trans (logt_gt_one ht.le)) (7 : ℝ)
  have := h σ t ht hσ
  rw [one_div_le ((div_pos hc hL).trans_le this) (mul_pos (inv_pos.mpr hc) hL)]
  calc 1 / (c⁻¹ * Real.log |t| ^ (7 : ℝ)) = c / Real.log |t| ^ (7 : ℝ) := by
        rw [one_div, mul_inv, inv_inv, div_eq_mul_inv]
    _ ≤ _ := this
lemma ZetaLowerBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (c : ℝ) (_ : 0 < c),
    ∀ (σ : ℝ)
    (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ (9 : ℝ)) 1),
    c / (Real.log |t|) ^ (7 : ℝ) ≤ ‖riemannZeta (σ + t * I)‖ := by
  obtain ⟨A, hA, c, hc, h⟩ := ZetaLowerBndIco
  exact ⟨A, hA, c, hc, fun σ t ht hσ ↦ h σ t ht ⟨hσ.1, hσ.2.trans_le (le_add_of_nonneg_right
    (div_nonneg hA.1.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)))⟩⟩
def ZetaZeroFreeGenProp (n : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)),
    ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|) (_ : σ ∈ Ico (1 - A / (Real.log |t|) ^ n) 1),
    riemannZeta (σ + t * I) ≠ 0
lemma ZetaZeroFree9 : ZetaZeroFreeGenProp 9 := by
  obtain ⟨A, hA, c, hc, h_lower⟩ := ZetaLowerBnd
  refine ⟨A, hA, ?_⟩
  intro σ t ht hσ h_zero
  have := h_lower σ t ht hσ
  rw [h_zero, norm_zero] at this
  have pos_bound : 0 < c / (Real.log |t|) ^ (7 : ℝ) := by
    apply div_pos hc
    apply Real.rpow_pos_of_pos
    apply Real.log_pos
    linarith
  linarith
lemma LogDerivZetaBnd :
    ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)) (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ico (1 - A / Real.log |t| ^ (9 : ℝ)) (1 + A / Real.log |t| ^ (9 : ℝ))),
      ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ C * Real.log |t| ^ (9 : ℝ) := by
  obtain ⟨A, hA, C, hC, h⟩ := ZetaInvBnd
  obtain ⟨A', hA', C', hC', h'⟩ := ZetaDerivUpperBnd
  use min A A', ⟨lt_min hA.1 hA'.1, min_le_of_right_le hA'.2⟩, C * C', mul_pos hC hC'
  intro σ t t_gt ⟨σ_ge, σ_lt⟩
  have logt_gt : (1 : ℝ) < Real.log |t| := logt_gt_one t_gt.le
  have σ_ge' : 1 - A / Real.log |t| ^ (9 : ℝ) ≤ σ := by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div_of_nonneg_right (min_le_left A A')
    apply Real.rpow_nonneg
    linarith
  have σ_ge'' : 1 - A' / Real.log |t| ≤ σ := by
    apply le_trans (tsub_le_tsub_left ?_ 1) σ_ge
    apply div_le_div₀ hA'.1.le (min_le_right A A') (lt_trans (by norm_num) logt_gt) ?_
    rw [← Real.rpow_one (Real.log |t|), ← Real.rpow_mul (by linarith), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le logt_gt.le Nat.one_le_ofNat
  replace h := h σ t t_gt ⟨σ_ge', by calc
    σ < 1 + min A A' / Real.log |t| ^ (9 : ℝ) := σ_lt
    _ ≤ 1 + A / Real.log |t| ^ (9 : ℝ) := by gcongr; simp⟩
  replace h' := h' σ t t_gt ⟨σ_ge'', by
   calc
    σ ≤ 1 + min A A' / Real.log |t| ^ (9 : ℝ) := by linarith [σ_lt]
    _ ≤ 1 + (1/2) / Real.log |t| ^ (9 : ℝ) := by gcongr; simp [Set.mem_Ioc] at hA' hA ⊢ ; simp [hA.2]
    _ ≤ 1 + (1/2) / 1 := by
          gcongr
          calc
            1 ≤ Real.log |t| := by linarith
            _ ≤ (Real.log |t|) ^ (9 : ℝ) := Real.self_le_rpow_of_one_le (by linarith) (by linarith)
    _ ≤ 2 := by linarith
    ⟩
  simp only [norm_div]
  convert! mul_le_mul h h' (by simp) ?_ using 1 <;> (norm_cast; ring_nf); positivity
lemma ZetaNoZerosInBox (T : ℝ) :
    ∃ (σ : ℝ) (_ : σ < 1), ∀ (t : ℝ) (_ : |t| ≤ T)
    (σ' : ℝ) (_ : σ' ≥ σ), riemannZeta (σ' + t * I) ≠ 0 := by
  obtain ⟨g, hg, g1, hζ⟩ := zetaExt
  have hK : (fun t : ℝ ↦ 1 + t * I) '' Icc (-T) T ⊆ g ⁻¹' {0}ᶜ := by
    rintro _ ⟨t, -, rfl⟩
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    rcases eq_or_ne t 0 with rfl | h0
    · simp [g1]
    · intro e
      exact riemannZeta_ne_zero_of_one_le_re (s := 1 + t * I) (by simp)
        (by rw [hζ _ (by simpa using h0), e, zero_div])
  obtain ⟨δ, δ0, hδ⟩ := (isCompact_Icc.image (by fun_prop)).exists_thickening_subset_open
    (isOpen_compl_singleton.preimage hg.continuous) hK
  refine ⟨1 - δ / 2, by linarith, fun t ht σ' hσ' ↦ ?_⟩
  rcases le_or_gt 1 σ' with h | h
  · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h)
  have hs : (σ' : ℂ) + t * I - 1 ≠ 0 := fun e ↦ h.ne (by simpa [sub_eq_zero] using congrArg re e)
  rw [hζ _ (sub_ne_zero.mp hs)]
  refine div_ne_zero (hδ (Metric.mem_thickening_iff.mpr ⟨1 + t * I, ⟨t, abs_le.mp ht, rfl⟩, ?_⟩)) hs
  rw [Complex.dist_eq, add_sub_add_right_eq_sub, ← ofReal_one, ← ofReal_sub, norm_real,
    Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith
lemma LogDerivZetaHoloOn {S : Set ℂ} (s_ne_one : 1 ∉ S)
    (nonzero : ∀ s ∈ S, riemannZeta s ≠ 0) :
    HolomorphicOn (fun s ↦ deriv riemannZeta s / riemannZeta s) S := by
  apply DifferentiableOn.div _ _ nonzero <;> intro s hs <;> apply DifferentiableAt.differentiableWithinAt
  · apply differentiableAt_deriv_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one
  · apply differentiableAt_riemannZeta
    exact ne_of_mem_of_not_mem hs s_ne_one
theorem LogDerivZetaHolcSmallT :
    ∃ (σ₂ : ℝ) (_ : σ₂ < 1), HolomorphicOn (fun (s : ℂ) ↦ deriv riemannZeta s / (riemannZeta s))
      (( [[ σ₂, 2 ]] ×ℂ [[ -3, 3 ]]) \ {1}) := by
  obtain ⟨σ₂, hσ₂_lt_one, hζ_ne_zero⟩ := ZetaNoZerosInBox 3
  refine ⟨σ₂, hσ₂_lt_one, ?_⟩
  let U := ([[σ₂, 2]] ×ℂ [[-3, 3]]) \ {1}
  have s_in_U_im_le3 : ∀ s ∈ U, |s.im| ≤ 3 := by
    intro s hs
    rw [Set.mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox, _hne⟩
    rcases hbox with ⟨hre, him⟩
    simp only [Set.mem_preimage] at him
    obtain ⟨him_lower, him_upper⟩ := him
    apply abs_le.2
    simp only [neg_le_self_iff, Nat.ofNat_nonneg, inf_of_le_left] at him_lower
    simp only [neg_le_self_iff, Nat.ofNat_nonneg, sup_of_le_right] at him_upper
    exact ⟨him_lower, him_upper⟩
  have s_in_U_re_ges2 : ∀ s ∈ U, σ₂ ≤ s.re := by
    intro s hs
    rw [Set.mem_sdiff_singleton] at hs
    rcases hs with ⟨hbox, _hne⟩
    rcases hbox with ⟨hre, _him⟩
    simp only [Set.mem_preimage] at hre
    obtain ⟨hre_lower, hre_upper⟩ := hre
    have : min σ₂ 2 = σ₂ := by
      apply min_eq_left
      linarith [hσ₂_lt_one]
    rwa [← this]
  apply LogDerivZetaHoloOn
  · exact Set.notMem_sdiff_of_mem rfl
  · intro s hs
    rw[← re_add_im s]
    apply hζ_ne_zero
    · apply s_in_U_im_le3 _ hs
    · apply s_in_U_re_ges2 _ hs
lemma LogDerivZetaHolcSmallT' : ∃ (σ₂ : ℝ)
  (_ : σ₂ ∈ Ioo 0 1), HolomorphicOn (fun (s : ℂ) ↦ deriv riemannZeta s / (riemannZeta s))
    (( [[ σ₂, 2 ]] ×ℂ [[ -3, 3 ]]) \ {1}) := by
  obtain ⟨σ₂', σ₂'_lt_one, holo2'⟩ := LogDerivZetaHolcSmallT
  let σ₂ : ℝ := max σ₂' (1 / 2)
  have σ₂_pos : 0 < σ₂ := by bound
  have σ₂_lt_one : σ₂ < 1 := by bound
  refine ⟨σ₂, ⟨σ₂_pos, σ₂_lt_one⟩, holo2'.mono (fun s hs ↦ ?_)⟩
  simp only [neg_le_self_iff, Nat.ofNat_nonneg, uIcc_of_le, Set.mem_sdiff, mem_reProdIm, mem_Icc,
    mem_singleton_iff] at hs ⊢
  refine ⟨?_, hs.2⟩
  refine ⟨?_, hs.1.2⟩
  rcases hs.1.1 with ⟨left, right⟩
  constructor
  · apply le_trans _ left
    apply min_le_min_right
    apply le_max_left
  · rw [max_eq_right (by linarith)] at right ⊢
    exact right
def LogDerivZetaHolcLargeTGenProp (n : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2)),
    ∀ (T : ℝ) (_ : 3 ≤ T),
    HolomorphicOn (fun (s : ℂ) ↦ deriv riemannZeta s / (riemannZeta s))
      (( (Icc ((1 : ℝ) - A / Real.log T ^ n) 2)  ×ℂ (Icc (-T) T) ) \ {1})
lemma LogDerivZetaHolcLargeTGen {n : ℝ} (ZetaZeroFree : ZetaZeroFreeGenProp n) (n_pos : 0 < n) :
  LogDerivZetaHolcLargeTGenProp n := by
  obtain ⟨A, A_inter, restOfZetaZeroFree⟩ := ZetaZeroFree
  obtain ⟨σ₁, σ₁_lt_one, noZerosInBox⟩ := ZetaNoZerosInBox 3
  let A₀ := min A ((1 - σ₁) * Real.log 3 ^ n)
  refine ⟨A₀, ?_, ?_⟩
  · constructor
    · apply lt_min A_inter.1
      bound
    · exact le_trans (min_le_left _ _) A_inter.2
  intro T hT
  apply LogDerivZetaHoloOn
  · exact Set.notMem_sdiff_of_mem rfl
  intro s hs
  rcases le_or_gt 1 s.re with one_le|lt_one
  · exact riemannZeta_ne_zero_of_one_le_re one_le
  rw [← re_add_im s]
  have := Complex.mem_reProdIm.mp hs.1
  rcases lt_or_ge 3 |s.im| with gt3|le3
  · apply restOfZetaZeroFree _ _ gt3
    refine ⟨?_, lt_one⟩
    calc
      _ ≤ 1 - A₀ / Real.log T ^ n := by
        gcongr
        · exact A_inter.1.le
        · bound
        · bound
        · bound
        · exact abs_le.mpr ⟨this.2.1, this.2.2⟩
      _ ≤ _:= by exact this.1.1
  · apply noZerosInBox _ le3
    calc
      _ ≥ 1 - A₀ / Real.log T ^ n := by exact this.1.1
      _ ≥ 1 - A₀ / Real.log 3 ^ n := by
        gcongr
        apply le_min A_inter.1.le
        bound
      _ ≥ 1 - (((1 - σ₁) * Real.log 3 ^ n)) / Real.log 3 ^ n := by
        gcongr
        apply min_le_right
      _ = _ := by field_simp; simp
theorem LogDerivZetaHolcLargeT9 : LogDerivZetaHolcLargeTGenProp 9 := by
  apply LogDerivZetaHolcLargeTGen ZetaZeroFree9 Nat.ofNat_pos'
theorem summable_complex_then_summable_real_part (f : ℕ → ℂ)
    (h : Summable f) : Summable (fun n ↦ (f n).re) := by
  rcases h with ⟨s, hs⟩
  exact ⟨s.re,  hasSum_re hs⟩
open ArithmeticFunction (vonMangoldt)
open scoped ComplexOrder in
theorem dlog_riemannZeta_bdd_on_vertical_lines_generalized
    (σ₀ σ₁ t : ℝ) (σ₀_gt_one : 1 < σ₀) (σ₀_lt_σ₁ : σ₀ ≤ σ₁) :
    ‖(- deriv riemannZeta (σ₁ + t * I) / riemannZeta (σ₁ + t * I))‖ ≤ ‖deriv riemannZeta σ₀ / riemannZeta σ₀‖ := by
  let s₁ := σ₁ + t * I
  have s₁_re_eq_sigma : s₁.re = σ₁ := by
    rw [add_re, ofReal_re, mul_I_re, ofReal_im]
    ring
  have s₀_re_eq_sigma : (↑σ₀ : ℂ).re = σ₀ := by
    rw [ofReal_re]
  let s₀ := σ₀
  have σ₁_gt_one : 1 < σ₁ := by exact lt_of_le_of_lt' σ₀_lt_σ₁ σ₀_gt_one
  have s₀_gt_one : 1 < (↑σ₀ : ℂ).re := by exact σ₀_gt_one
  have s₁_re_geq_one : 1 < s₁.re := by exact lt_of_lt_of_eq σ₁_gt_one (id (Eq.symm s₁_re_eq_sigma))
  rw [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₁_re_geq_one)]
  unfold LSeries
  have summable_von_mangoldt_at_σ₀ : Summable (fun i ↦ LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀ i) := by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt σ₀_gt_one
  have summable_re_von_mangoldt_at_σ₀ :
      Summable (fun i ↦ (LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀ i).re) := by
    exact summable_complex_then_summable_real_part (LSeries.term (fun n ↦ ↑(vonMangoldt n)) σ₀)
      summable_von_mangoldt_at_σ₀
  have summable_abs_value : Summable (fun i ↦ ‖LSeries.term (fun n ↦ ↑(vonMangoldt n)) s₁ i‖) := by
    rw [summable_norm_iff]
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt s₁_re_geq_one
  apply le_trans <| norm_tsum_le_tsum_norm summable_abs_value
  rw [← norm_neg, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₀_gt_one]
  unfold LSeries
  rw [← re_eq_norm.mpr, re_tsum summable_von_mangoldt_at_σ₀]
  · apply Summable.tsum_mono summable_abs_value summable_re_von_mangoldt_at_σ₀
    intro n
    beta_reduce
    apply le_trans <| LSeries.norm_term_le_of_re_le_re (s := σ₀) _ _ _
    · rw [re_eq_norm.mpr]
      apply LSeries.term_nonneg
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
    · rwa [s₁_re_eq_sigma, s₀_re_eq_sigma]
  · apply tsum_nonneg
    intro n
    apply LSeries.term_nonneg
    exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
theorem triv_bound_zeta :  ∃C ≥ 0, ∀(σ₀ t : ℝ), 1 < σ₀ →
    ‖- deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I)‖ ≤ (σ₀ - 1)⁻¹ + C := by
  obtain ⟨c, hc⟩ := riemannZetaLogDerivResidueBigO.bound
  obtain ⟨ε, ε0, h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hc)
  have key (σ : ℝ) (h1 : 1 < σ) (h2 : σ < 1 + ε) :
      ‖deriv riemannZeta σ / riemannZeta σ‖ ≤ (σ - 1)⁻¹ + c := by
    have e : ‖((σ : ℂ) - 1)⁻¹‖ = (σ - 1)⁻¹ := by
      rw [norm_inv, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
    have := @h σ (by rw [Complex.dist_eq, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (by linarith)]; linarith) (by simpa using h1.ne')
    simp only [Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Pi.one_apply, norm_one, mul_one] at this
    have h3 := norm_sub_norm_le (-deriv riemannZeta σ / riemannZeta σ) ((σ : ℂ) - 1)⁻¹
    rw [neg_div] at this h3
    rw [norm_neg, e] at h3
    linarith
  refine ⟨(ε / 2)⁻¹ + |c|, by positivity, fun σ₀ t hσ ↦ ?_⟩
  have := le_abs_self c
  rcases le_or_gt σ₀ (1 + ε / 2) with h' | h'
  · linarith [dlog_riemannZeta_bdd_on_vertical_lines_generalized σ₀ σ₀ t hσ le_rfl, key σ₀ hσ (by linarith),
      inv_nonneg.mpr (by linarith : 0 ≤ ε / 2)]
  · have := key (1 + ε / 2) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at this
    linarith [dlog_riemannZeta_bdd_on_vertical_lines_generalized (1 + ε / 2) σ₀ t (by linarith) h'.le,
      inv_nonneg.mpr (by linarith : 0 ≤ σ₀ - 1)]
def LogDerivZetaBndUnifGenProp (n₁ n₂ : ℝ) : Prop := ∃ (A : ℝ) (_ : A ∈ Ioc 0 (1 / 2))
  (C : ℝ) (_ : 0 < C), ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ici (1 - A / Real.log |t| ^ n₁)), ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤
      C * Real.log |t| ^ n₂
lemma LogDerivZetaBndUnif99 : LogDerivZetaBndUnifGenProp 9 9 := by
  obtain ⟨A, hA, C, hC, h₁⟩ := LogDerivZetaBnd
  obtain ⟨D, hD, h₂⟩ := triv_bound_zeta
  refine ⟨A, hA, (1 + C + D) * A⁻¹, by have := hA.1; positivity, fun σ t ht hσ ↦ ?_⟩
  have hL : 0 < Real.log |t| ^ (9 : ℝ) :=
    one_pos.trans ((logt_gt_one ht.le).trans_le (ZetaInvBnd_aux (logt_gt_one ht.le)))
  have hA1 : 1 ≤ A⁻¹ := (one_le_inv₀ hA.1).mpr (by linarith [hA.2])
  have hAL : 1 ≤ A⁻¹ * Real.log |t| ^ (9 : ℝ) := by
    nlinarith [(logt_gt_one ht.le).trans_le (ZetaInvBnd_aux (logt_gt_one ht.le))]
  have h5 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hL.le hA1) hC.le
  have h6 := le_mul_of_one_le_right hD hAL
  rcases lt_or_ge σ (1 + A / Real.log |t| ^ (9 : ℝ)) with h | h
  · linarith [h₁ σ t ht ⟨hσ, h⟩]
  have h3 := h₂ σ t (by linarith [div_pos hA.1 hL])
  rw [neg_div, norm_neg] at h3
  have h4 : (σ - 1)⁻¹ ≤ A⁻¹ * Real.log |t| ^ (9 : ℝ) := by
    rw [← div_eq_inv_mul, ← inv_div]; exact inv_anti₀ (div_pos hA.1 hL) (by linarith)
  linarith [mul_pos hC (one_pos.trans_le hAL)]
end PNT_ZetaBounds
section PNT_SmoothExistence

open MeasureTheory Set Real

open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith

end PNT_SmoothExistence

section PNT_MellinCalculus

open scoped ContDiff

theorem MeasureTheory.setIntegral_integral_swap {α : Type*} {β : Type*} {E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α}
    {ν : MeasureTheory.Measure β} [NormedAddCommGroup E]
    [MeasureTheory.SigmaFinite ν] [NormedSpace ℝ E] [MeasureTheory.SigmaFinite μ]
    (f : α → β → E) {s : Set α} {t : Set β}
    (hf : IntegrableOn (f.uncurry) (s ×ˢ t) (μ.prod ν)) :
    (∫ (x : α) in s, ∫ (y : β) in t, f x y ∂ν ∂μ)
      = ∫ (y : β) in t, ∫ (x : α) in s, f x y ∂μ ∂ν := by
  apply integral_integral_swap
  convert hf.integrable
  exact Measure.prod_restrict s t

open Complex Topology Filter Real MeasureTheory Set

variable {𝕂 : Type*} [RCLike 𝕂]

lemma MeasureTheory.integral_comp_mul_right_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (y * a) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_mul_right_Ioi (fun y ↦ f y / y) 0 ha
  simp only [RCLike.ofReal_mul, zero_mul, eq_inv_smul_iff₀ (ne_of_gt ha)] at this
  rw [← integral_smul] at this
  rw [← this, setIntegral_congr_fun (by simp)]
  intro _ _
  simp only [RCLike.real_smul_eq_coe_mul]
  rw [mul_comm (a : 𝕂), div_mul, mul_div_assoc, div_self ?_, mul_one]
  exact (RCLike.ofReal_ne_zero).mpr <| ne_of_gt ha

lemma MeasureTheory.integral_comp_mul_left_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a * y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  convert integral_comp_mul_right_I0i_haar f ha using 5; ring

lemma MeasureTheory.integral_comp_rpow_I0i_haar_real (f : ℝ → ℝ) {p : ℝ} (hp : p ≠ 0) :
    ∫ (y : ℝ) in Ioi 0, |p| * f (y ^ p) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  rw [← integral_comp_rpow_Ioi (fun y ↦ f y / y) hp, setIntegral_congr_fun (by simp)]
  intro y hy
  have ypos : 0 < y := mem_Ioi.mp hy
  simp only [rpow_sub_one ypos.ne', smul_eq_mul]
  field_simp

lemma MeasureTheory.integral_comp_inv_I0i_haar (f : ℝ → 𝕂) :
    ∫ (y : ℝ) in Ioi 0, f (1 / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_rpow_Ioi (fun y ↦ f y / y) (p := -1) (by simp)
  rw [← this, setIntegral_congr_fun (by simp)]
  intro y hy
  have : (y : 𝕂) ≠ 0 := (RCLike.ofReal_ne_zero).mpr <| LT.lt.ne' hy
  simp only [abs_neg, abs_one, rpow_neg_one, map_inv₀, div_inv_eq_mul,
    RCLike.real_smul_eq_coe_mul, RCLike.algebraMap_eq_ofReal]
  ring_nf
  simp [field]

lemma MeasureTheory.integral_comp_div_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  calc
    _ = ∫ (y : ℝ) in Ioi 0, f (a * y) / y := ?_
    _ = _ := integral_comp_mul_left_I0i_haar f ha
  convert (integral_comp_inv_I0i_haar fun y ↦ f (a * (1 / y))).symm using 4
  · rw [mul_one_div]
  · rw [one_div_one_div]

@[simp]
lemma Function.support_abs {α : Type*} (f : α → 𝕂) :
    (fun x ↦ ‖f x‖).support = f.support := by
  simp only [support, ne_eq]; simp_rw [norm_ne_zero_iff]

@[simp]
lemma Function.support_ofReal {f : ℝ → ℝ} :
    (fun x ↦ ((f x) : ℂ)).support = f.support := by
  apply Function.support_comp_eq (g := ofReal); simp

lemma Function.support_mul_subset_of_subset {s : Set ℝ} {f g : ℝ → 𝕂}
    (fSupp : f.support ⊆ s) : (f * g).support ⊆ s := by
  simp_rw [support_mul', inter_subset, subset_union_of_subset_right fSupp]

lemma Function.support_deriv_subset_Icc {a b : ℝ} {f : ℝ → 𝕂}
    (fSupp : f.support ⊆ Set.Icc a b) :
    (deriv f).support ⊆ Set.Icc a b := by
    have := support_deriv_subset (f := fun x ↦ f x)
    dsimp [tsupport] at this
    have := subset_trans this <| closure_mono fSupp
    rwa [closure_Icc] at this

lemma SetIntegral.integral_eq_integral_inter_of_support_subset {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set ℝ} {f : ℝ → E} (h : f.support ⊆ t) (ht : MeasurableSet t) :
    ∫ x in s, f x ∂μ = ∫ x in s ∩ t, f x ∂μ := by
  rw [← setIntegral_indicator ht, indicator_eq_self.2 h]

lemma SetIntegral.integral_eq_integral_inter_of_support_subset_Icc {a b} {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {f : ℝ → E} (h : f.support ⊆ Icc a b) (hs : Icc a b ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x in Icc a b, f x ∂μ := by
  rw [SetIntegral.integral_eq_integral_inter_of_support_subset h measurableSet_Icc,
      inter_eq_self_of_subset_right hs]

lemma intervalIntegral.norm_integral_le_of_norm_le_const' {a b C : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hab : a ≤ b) (h : ∀ x ∈ (Icc a b), ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun x hx ↦ h x <| mem_Icc_of_Ioc <| uIoc_of_le hab ▸ hx

lemma Filter.TendstoAtZero_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂) (ha : 0 < a)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f (𝓝[>]0) (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioo_mem_nhdsGT ha] with c hc; replace hc := (mem_Ioo.mp hc).2
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp

lemma Filter.TendstoAtTop_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f atTop (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioi_mem_atTop b] with c hc; rw [mem_Ioi] at hc
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp

lemma Filter.BigO_zero_atZero_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂) (ha : 0 < a)
    (fSupp : f.support ⊆ Set.Icc a b) :
    f =O[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
  refine Eventually.isBigO ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < a)] with c hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h, (mem_Ioo.mp hc).2]

lemma Filter.BigO_zero_atTop_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂)
    (fSupp : f.support ⊆ Set.Icc a b) :
    f =O[atTop] fun _ ↦ (0 : ℝ) := by
  refine Eventually.isBigO ?_
  filter_upwards [Ioi_mem_atTop b] with c hc; replace hc := mem_Ioi.mp hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h]

lemma deriv.ofReal_comp' {f : ℝ → ℝ} :
    deriv (fun x : ℝ ↦ (f x : ℂ)) = (fun x ↦ ((deriv f) x : ℂ)) :=
  funext fun _ ↦ deriv.ofReal_comp

lemma PartialIntegration (f g : ℝ → ℂ)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0))
    (gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0))
    (lim_at_zero : Tendsto (f * g) (𝓝[>] 0) (𝓝 0))
    (lim_at_inf : Tendsto (f * g) atTop (𝓝 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  simpa using integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x hx ↦ fDiff.hasDerivAt (Ioi_mem_nhds hx))
    (fun x hx ↦ gDiff.hasDerivAt (Ioi_mem_nhds hx))
    fDerivgInt gDerivfInt lim_at_zero lim_at_inf

lemma PartialIntegration_of_support_in_Icc {a b : ℝ} (f g : ℝ → ℂ) (ha : 0 < a)
    (h : a ≤ b)
    (fSupp : f.support ⊆ Set.Icc a b)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fderivCont : ContinuousOn (deriv f) (Ioi 0))
    (gderivCont : ContinuousOn (deriv g) (Ioi 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  have Icc_sub : Icc a b ⊆ Ioi 0 := (Icc_subset_Ioi_iff h).mpr ha
  have fderivSupp := Function.support_deriv_subset_Icc fSupp
  have fgSupp : (f * g).support ⊆ Icc a b := Function.support_mul_subset_of_subset fSupp
  have fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fSupp).mp
    exact fDiff.continuousOn.mono Icc_sub |>.mul (gderivCont.mono Icc_sub) |>.integrableOn_Icc
  have gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fderivSupp).mp
    exact fderivCont.mono Icc_sub |>.mul (gDiff.continuousOn.mono Icc_sub) |>.integrableOn_Icc
  have lim_at_zero : Tendsto (f * g) (𝓝[>]0) (𝓝 0) :=
    TendstoAtZero_of_support_in_Icc (f * g) ha fgSupp
  have lim_at_inf : Tendsto (f * g) atTop (𝓝 0) := TendstoAtTop_of_support_in_Icc (f * g) fgSupp
  apply PartialIntegration f g fDiff gDiff fDerivgInt gDerivfInt lim_at_zero lim_at_inf

noncomputable def MellinConvolution (f g : ℝ → 𝕂) (x : ℝ) : 𝕂 :=
  ∫ y in Ioi 0, f y * g (x / y) / y

lemma MellinConvolutionSymmetric (f g : ℝ → 𝕂) {x : ℝ} (xpos : 0 < x) :
    MellinConvolution f g x = MellinConvolution g f x := by
  unfold MellinConvolution
  calc
    _ = ∫ y in Ioi 0, f (y * x) * g (1 / y) / y := ?_
    _ = _ := ?_
  · rw [← integral_comp_mul_right_I0i_haar (fun y ↦ f y * g (x / y)) xpos]
    simp [div_mul_cancel_right₀ <| ne_of_gt xpos]
  · convert (integral_comp_inv_I0i_haar fun y ↦ f (y * x) * g (1 / y)).symm using 3
    rw [one_div_one_div, mul_comm, mul_comm_div, one_mul]

lemma MellinConvolutionTransform (f g : ℝ → ℂ) (s : ℂ)
    (hf : IntegrableOn (fun x y ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)).uncurry
      (Ioi 0 ×ˢ Ioi 0)) :
    mellin (MellinConvolution f g) s = mellin f s * mellin g s := by
  dsimp [mellin, MellinConvolution]
  set f₁ : ℝ × ℝ → ℂ :=
    fun ⟨x, y⟩ ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)
  calc
    _ = ∫ (x : ℝ) in Ioi 0, ∫ (y : ℝ) in Ioi 0, f₁ (x, y) := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0, f₁ (x, y) :=
        setIntegral_integral_swap _ hf
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x / y) / ↑y * ↑x ^ (s - 1) := rfl
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x * y / y) / ↑y * ↑(x * y) ^ (s - 1) * y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * (g x * ↑x ^ (s - 1)) := ?_
    _ = ∫ (y : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * ∫ (x : ℝ) in Ioi 0, g x * ↑x ^ (s - 1) := ?_
    _ = _ := integral_mul_const _ _
  <;> try (rw [setIntegral_congr_fun (by simp)]; intro y hy; simp only [ofReal_mul])
  · simp only [integral_mul_const, f₁, mul_comm]
  · simp only [integral_mul_const]
    have := integral_comp_mul_right_Ioi
      (fun x ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)) 0 hy
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := slitPlane_ne_zero (Or.inl hy)
    field_simp at this ⊢
    simp only [ofReal_mul, one_div, mul_zero, real_smul, ofReal_inv, field] at this ⊢
    rw [← this]
    field_simp
    congr with x
    ring_nf
  · rw [setIntegral_congr_fun (by simp)]
    intro x hx
    have y_ne_zeroℝ : y ≠ 0 := ne_of_gt (mem_Ioi.mp hy)
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := by exact_mod_cast y_ne_zeroℝ
    field_simp
    rw [mul_cpow_ofReal_nonneg hy.le hx.le]
    ring
  · apply integral_const_mul
  · congr <;> ext <;> ring

lemma MellinOfPsi_aux {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    {s : ℂ} (hs : s ≠ 0) :
    ∫ (x : ℝ) in Ioi 0, (ν x) * (x : ℂ) ^ (s - 1) =
    - (1 / s) * ∫ (x : ℝ) in Ioi 0, (deriv ν x) * (x : ℂ) ^ s := by
  let g (s : ℂ) := fun (x : ℝ)  ↦ x ^ s / s
  have gderiv {s : ℂ} (hs : s ≠ 0) {x: ℝ} (hx : x ∈ Ioi 0) :
      deriv (g s) x = x ^ (s - 1) := by
    have := HasDerivAt.cpow_const (c := s) (hasDerivAt_id (x : ℂ)) (Or.inl hx)
    simp_rw [mul_one, id_eq] at this
    rw [deriv_div_const, deriv.comp_ofReal (e := fun x ↦ x ^ s)]
    · rw [this.deriv, mul_div_right_comm, div_self hs, one_mul]
    · apply hasDerivAt_deriv_iff.mp
      simp only [this.deriv, this]
  calc
    _ =  ∫ (x : ℝ) in Ioi 0, ↑(ν x) * deriv (@g s) x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv (fun x ↦ ↑(ν x)) x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * x ^ s / s := by simp only [mul_div, g]
    _ = _ := ?_
  · rw [setIntegral_congr_fun (by simp)]
    intro _ hx
    simp only [gderiv hs hx]
  · apply PartialIntegration_of_support_in_Icc (ν ·) (g s)
      (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    · simpa only [Function.support_subset_iff, ne_eq, ofReal_eq_zero]
    · exact (Differentiable.ofReal_comp_iff.mpr
        (diffν.differentiable (by norm_num))).differentiableOn
    · refine DifferentiableOn.div_const ?_ s
      intro a ha
      refine DifferentiableAt.comp_ofReal (e := fun x ↦ x ^ s) ?_ |>.differentiableWithinAt
      apply differentiableAt_fun_id.cpow (differentiableAt_const s) <| by exact Or.inl ha
    · simp only [deriv.ofReal_comp']
      exact continuous_ofReal.comp (diffν.continuous_deriv (by norm_num)) |>.continuousOn
    · apply ContinuousOn.congr (f := fun (x : ℝ) ↦ (x : ℂ) ^ (s - 1)) ?_
        fun x hx ↦ gderiv hs hx
      exact Continuous.continuousOn (by continuity) |>.cpow continuousOn_const (by simp)
  · congr; funext; congr
    apply (hasDerivAt_deriv_iff.mpr ?_).ofReal_comp.deriv
    exact diffν.contDiffAt.differentiableAt (by norm_num)
  · simp only [neg_mul, neg_inj]
    conv => lhs; rhs; intro; rw [← mul_one_div, mul_comm]
    rw [integral_const_mul]

lemma MellinOfPsi {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ C > 0, ∀ (σ₁ : ℝ) (_ : 0 < σ₁) (s : ℂ) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2),
    ‖mellin (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
  let f := fun (x : ℝ) ↦ ‖deriv ν x‖
  have cont : ContinuousOn f (Icc (1 / 2) 2) :=
    (Continuous.comp (by continuity) <| diffν.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨a, _, max⟩ := isCompact_Icc.exists_isMaxOn (f := f) (by norm_num) cont
  let σ₂ : ℝ := 2
  let C : ℝ := f a * 2 ^ σ₂ * (3 / 2)
  have mainBnd : ∀ (σ₁ : ℝ), 0 < σ₁ → ∀ (s : ℂ), σ₁ ≤ s.re → s.re ≤ 2 →
      ‖mellin (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
    intro σ₁ σ₁pos s hs₁ hs₂
    have s_ne_zero: s ≠ 0 := fun h ↦ by linarith [zero_re ▸ h ▸ hs₁]
    simp only [mellin, f, MellinOfPsi_aux diffν suppν s_ne_zero, norm_mul, smul_eq_mul, mul_comm]
    gcongr
    · simp
    calc
      _ ≤ ∫ (x : ℝ) in Ioi 0, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ = ∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ ≤ ‖∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖‖ :=
          le_abs_self _
      _ ≤ _ := ?_
    · simp_rw [norm_integral_le_integral_norm]
    · apply SetIntegral.integral_eq_integral_inter_of_support_subset_Icc
      · simp only [Function.support_abs, Function.support_mul, Function.support_ofReal]
        apply subset_trans (by apply inter_subset_left) <| Function.support_deriv_subset_Icc suppν
      · exact (Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num)
    · have := intervalIntegral.norm_integral_le_of_norm_le_const' (C := f a * 2 ^ σ₂)
        (f := fun x ↦ f x * ‖(x : ℂ) ^ s‖) (a := (1 / 2 : ℝ)) ( b := 2) (by norm_num) ?_
      · simp only [Real.norm_eq_abs, norm_real, norm_mul] at this ⊢
        rwa [(by norm_num: |(2 : ℝ) - 1 / 2| = 3 / 2),
            intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at this
      · intro x hx;
        have f_bound := isMaxOn_iff.mp max x hx
        have pow_bound : ‖(x : ℂ) ^ s‖ ≤ 2 ^ σ₂ := by
          rw [norm_cpow_eq_rpow_re_of_pos (by linarith [mem_Icc.mp hx])]
          have xpos : 0 ≤ x := by linarith [(mem_Icc.mp hx).1]
          have h := rpow_le_rpow xpos (mem_Icc.mp hx).2 (by linarith : 0 ≤ s.re)
          exact le_trans h <| rpow_le_rpow_of_exponent_le (by norm_num) hs₂
        convert! mul_le_mul f_bound pow_bound (norm_nonneg _) ?_ using 1 <;> simp [f]
  have Cnonneg : 0 ≤ C := by
    have hh := mainBnd 1 (by norm_num) ((3 : ℂ) / 2) (by norm_num) (by norm_num)
    have hhh : 0 ≤ ‖mellin (fun x ↦ (ν x : ℂ)) ((3 : ℂ) / 2)‖ := by positivity
    have hhhh : 0 < ‖(3 : ℂ) / 2‖⁻¹ := by norm_num
    have := hhh.trans hh
    exact (mul_nonneg_iff_of_pos_right hhhh).mp this
  by_cases CeqZero : C = 0
  · refine ⟨1, by linarith, ?_⟩
    intro ε εpos s hs₁ hs₂
    have := mainBnd ε εpos s hs₁ hs₂
    rw [CeqZero, zero_mul] at this
    have : 0 ≤ 1 * ‖s‖⁻¹ := by positivity
    linarith
  · exact ⟨C, lt_of_le_of_ne Cnonneg fun a ↦ CeqZero (id (Eq.symm a)), mainBnd⟩

noncomputable def DeltaSpike (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun x ↦ ν (x ^ (1 / ε)) / ε

lemma DeltaSpikeMass {ν : ℝ → ℝ} (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ}
    (εpos : 0 < ε) : ∫ x in Ioi 0, ((DeltaSpike ν ε) x) / x = 1 :=
  calc
    _ = ∫ (x : ℝ) in Ioi 0, (|1/ε| * x ^ (1 / ε - 1)) •
      ((fun z ↦ (ν z) / z) (x ^ (1 / ε))) := by
      apply setIntegral_congr_ae measurableSet_Ioi
      filter_upwards with x hx
      simp only [smul_eq_mul, abs_of_pos (one_div_pos.mpr εpos)]
      symm; calc
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε)) * x ^ (1 / ε - 1) * (1 / ε) := by ring
        _ = _ := by rw [rpow_sub hx, rpow_one]
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε) * x ^ (1 / ε) / x) * (1/ ε) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt (rpow_pos_of_pos hx (1/ε)))]
        _ = (ν (x ^ (1 / ε)) / ε / x) := by ring
    _ = 1 := by
      rw [integral_comp_rpow_Ioi (fun z ↦ (ν z) / z), ← mass_one]
      simp only [ne_eq, div_eq_zero_iff, one_ne_zero, εpos.ne', or_self, not_false_eq_true]

lemma DeltaSpikeSupport_aux {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x).support ⊆ Icc (2 ^ (-ε)) (2 ^ ε) := by
  unfold DeltaSpike
  simp only [one_div, Function.support_subset_iff, ne_eq, ite_eq_left_iff, not_lt, div_eq_zero_iff,
    not_forall, exists_prop, mem_Icc, and_imp]
  intro x hx h; push Not at h
  have := suppν <| Function.mem_support.mpr h.1
  simp only [one_div, mem_Icc] at this
  have hl := (le_rpow_inv_iff_of_pos (by norm_num) hx εpos).mp this.1
  rw [inv_rpow (by norm_num) ε, ← rpow_neg (by norm_num)] at hl
  refine ⟨hl, (rpow_inv_le_iff_of_pos ?_ (by norm_num) εpos).mp this.2⟩
  linarith [(by apply rpow_nonneg (by norm_num) : 0 ≤ (2 : ℝ) ^ (-ε))]

lemma DeltaSpikeSupport' {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    DeltaSpike ν ε x ≠ 0 → x ∈ Icc (2 ^ (-ε)) (2 ^ ε) := by
  intro h
  have : (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x) x = DeltaSpike ν ε x := by
    simp [xnonneg]
  rw [← this] at h
  exact (Function.support_subset_iff.mp <| DeltaSpikeSupport_aux εpos suppν) _ h

lemma DeltaSpikeSupport {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    x ∉ Icc (2 ^ (-ε)) (2 ^ ε) → DeltaSpike ν ε x = 0 := by
  contrapose!; exact DeltaSpikeSupport' εpos xnonneg suppν

lemma DeltaSpikeContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ DeltaSpike ν ε x) := by
  apply diffν.continuous.comp (g := ν) _ |>.div_const
  exact continuous_id.rpow_const fun _ ↦ Or.inr <| div_nonneg (by norm_num) εpos.le

lemma DeltaSpikeOfRealContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ (DeltaSpike ν ε x : ℂ)) :=
  continuous_ofReal.comp <| DeltaSpikeContinuous εpos diffν

theorem MellinOfDeltaSpike (ν : ℝ → ℝ) {ε : ℝ} (εpos : ε > 0) (s : ℂ) :
    mellin (fun x ↦ (DeltaSpike ν ε x : ℂ)) s = mellin (fun x ↦ (ν x : ℂ)) (ε * s) := by
  unfold DeltaSpike
  push_cast
  rw [mellin_div_const, mellin_comp_rpow (fun x ↦ (ν x : ℂ)), abs_of_nonneg (by positivity)]
  simp only [one_div, inv_inv, ofReal_inv, div_inv_eq_mul, real_smul]
  rw [mul_div_cancel_left₀ _ (ne_zero_of_re_pos εpos)]
  ring_nf

lemma MellinOfDeltaSpikeAt1_asymp {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    (mass_one : ∫ x in Set.Ioi 0, ν x / x = 1) :
    (fun (ε : ℝ) ↦ (mellin (fun x ↦ (ν x : ℂ)) ε) - 1) =O[𝓝[>]0] id := by
  have diff : DifferentiableWithinAt ℝ
      (fun (ε : ℝ) ↦ mellin (fun x ↦ (ν x : ℂ)) ε - 1) (Ioi 0) 0 := by
    apply DifferentiableAt.differentiableWithinAt
    simp only [(differentiableAt_const _).fun_sub_iff_left]
    refine DifferentiableAt.comp_ofReal ?_
    refine mellin_differentiableAt_of_isBigO_rpow (a := 1) (b := -1) ?_ ?_ (by simp) ?_ (by simp)
    · apply (Continuous.continuousOn ?_).locallyIntegrableOn (by simp)
      have := diffν.continuous; continuity
    · apply Asymptotics.IsBigO.trans_le (g' := fun _ ↦ (0 : ℝ)) ?_ (by simp)
      apply BigO_zero_atTop_of_support_in_Icc (a := 1 / 2) (b := 2)
      rwa [ν.support_ofReal]
    · apply Asymptotics.IsBigO.trans_le (g' := fun _ ↦ (0 : ℝ)) ?_ (by simp)
      apply BigO_zero_atZero_of_support_in_Icc (a := 1 / 2) (b := 2) (ha := (by norm_num))
      rwa [ν.support_ofReal]
  have := ofReal_zero ▸ diff.isBigO_sub
  simp only [sub_sub_sub_cancel_right, sub_zero] at this
  convert! this using 1
  simp only [mellin, zero_sub, cpow_neg_one, smul_eq_mul]
  funext ε
  congr 1
  symm
  calc (∫ (t : ℝ) in Ioi 0, (↑t)⁻¹ * ↑(ν t) : ℂ)
      = ∫ (t : ℝ) in Ioi 0, ((ν t / t : ℝ) : ℂ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => by push_cast; ring)
    _ = ((∫ t in Ioi 0, ν t / t : ℝ) : ℂ) := integral_ofReal
    _ = 1 := by rw [mass_one, ofReal_one]

lemma MellinOf1 (s : ℂ) (h : s.re > 0) :
    mellin ((fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0)) s = 1 / s := by
  convert (hasMellin_one_Ioc h).right
  congr
  simp [indicator]

noncomputable def Smooth1 (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  MellinConvolution (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) (DeltaSpike ν ε)

lemma Smooth1Properties_estimate {ε : ℝ} (εpos : 0 < ε) :
    (1 - 2 ^ (-ε)) / ε < Real.log 2 := by
  apply (div_lt_iff₀' εpos).mpr
  have : 1 - 1 / (2 : ℝ) ^ ε = ((2 : ℝ) ^ ε - 1) / (2 : ℝ) ^ ε := by
    rw [sub_div, div_self (by positivity)]
  rw [← Real.log_rpow (by norm_num), rpow_neg (by norm_num), inv_eq_one_div (2 ^ ε), this]
  set c := (2 : ℝ) ^ ε
  have hc : 1 < c := by
    rw [← rpow_zero (2 : ℝ)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num) εpos
  apply (div_lt_iff₀' (by positivity)).mpr <| lt_sub_iff_add_lt'.mp ?_
  let f := (fun x ↦ x * Real.log x - x)
  rw [(by simp [f] : -1 = f 1), (by simp [f] : c * Real.log c - c = f c)]
  have mono: StrictMonoOn f <| Ici 1 := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · apply continuousOn_id.mul (continuousOn_id.log ?_) |>.sub continuousOn_id
      intro x hx; simp only [mem_Ici] at hx; simp only [id_eq, ne_eq]; linarith
    · intro x hx; simp only [nonempty_Iio, interior_Ici', mem_Ioi] at hx
      dsimp only [f]
      rw [deriv_fun_sub, deriv_fun_mul, Real.deriv_log, deriv_id'', one_mul, mul_inv_cancel₀]
      · simp [log_pos hx]
      · linarith
      · simp only [differentiableAt_fun_id]
      · simp only [differentiableAt_log_iff, ne_eq]; linarith
      · exact differentiableAt_fun_id.mul <| differentiableAt_fun_id.log (by linarith)
      · simp only [differentiableAt_fun_id]
  exact mono (by rw [mem_Ici]) (mem_Ici.mpr <| le_of_lt hc) hc

lemma Smooth1Properties_below_aux {x ε : ℝ} (hx : x ≤ 1 - Real.log 2 * ε) (εpos : 0 < ε) :
    x < 2 ^ (-ε) := by
  calc
    x ≤ 1 - Real.log 2 * ε := hx
    _ < 2 ^ (-ε) := ?_
  rw [sub_lt_iff_lt_add, add_comm, ← sub_lt_iff_lt_add]
  exact (div_lt_iff₀ εpos).mp <| Smooth1Properties_estimate εpos

lemma Smooth1Properties_below {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∃ (c : ℝ), 0 < c ∧ c = Real.log 2 ∧
      ∀ (ε x) (_ : 0 < ε), 0 < x → x ≤ 1 - c * ε → Smooth1 ν ε x = 1 := by
  set c := Real.log 2; use c
  refine ⟨log_pos (by norm_num), rfl, ?_⟩
  intro ε x εpos xpos hx
  have hx2 := Smooth1Properties_below_aux hx εpos
  rewrite [← DeltaSpikeMass mass_one εpos]
  unfold Smooth1 MellinConvolution
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        indicator (Ioc 0 1) (fun y ↦ DeltaSpike ν ε (x / y) / ↑y) y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, DeltaSpike ν ε (x / y) / y := ?_
    _ = _ := integral_comp_div_I0i_haar (fun y ↦ DeltaSpike ν ε y) xpos
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    by_cases h : y ≤ 1 <;> simp [indicator, mem_Ioi.mp hy, h]
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    have : y ≠ 0 := by
      rintro rfl
      simp at hy
    simp only [indicator_apply_eq_self, mem_Ioc, not_and, not_le, div_eq_zero_iff, this, or_false]
    intro hy2; replace hy2 := hy2 <| mem_Ioi.mp hy
    apply DeltaSpikeSupport εpos ?_ suppν
    · simp only [mem_Icc, not_and, not_le]; intro
      linarith [(by apply (div_lt_iff₀ (by linarith)).mpr; nlinarith : x / y < 2 ^ (-ε))]
    · rw [le_div_iff₀ (by linarith), zero_mul]; exact xpos.le

lemma Smooth1Properties_above_aux {x ε : ℝ} (hx : 1 + (2 * Real.log 2) * ε ≤ x)
    (hε : ε ∈ Ioo 0 1) :
    2 ^ ε < x := by
  calc
    x ≥ 1 + (2 * Real.log 2) * ε := hx
    _ > 2 ^ ε := ?_
  refine lt_add_of_sub_left_lt <| (div_lt_iff₀ hε.1).mp ?_
  calc
    2 * Real.log 2 > 2 * (1 - 2 ^ (-ε)) / ε := ?_
    _ > 2 ^ ε * (1 - 2 ^ (-ε)) / ε := ?_
    _ = (2 ^ ε - 1) / ε := ?_
  · field_simp
    exact Smooth1Properties_estimate hε.1
  · have : (2 : ℝ) ^ ε < 2 := by
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hε.2
      rwa [Real.rpow_one] at h
    have pos: 0 < (1 - 2 ^ (-ε)) / ε := by
      refine div_pos ?_ hε.1
      rw [sub_pos]
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (neg_lt_zero.mpr hε.1)
      rwa [Real.rpow_zero] at h
    have := (mul_lt_mul_iff_left₀ pos).mpr this
    ring_nf at this ⊢
    exact this
  · have : (2 : ℝ) ^ ε * (2 : ℝ) ^ (-ε) = (2 : ℝ) ^ (ε - ε) := by
      rw [← rpow_add (by norm_num), add_neg_cancel, sub_self]
    conv => lhs; lhs; ring_nf; rhs; simp [this]

lemma Smooth1Properties_above_aux2 {x y ε : ℝ} (hε : ε ∈ Ioo 0 1) (hy : y ∈ Ioc 0 1)
  (hx2 : 2 ^ ε < x) :
    2 < (x / y) ^ (1 / ε) := by
  obtain ⟨εpos, ε1⟩ := hε
  obtain ⟨ypos, y1⟩ := hy
  calc
    _ > (2 ^ ε / y) ^ (1 / ε) := ?_
    _ = 2 / y ^ (1 / ε) := ?_
    _ ≥ 2 / y := ?_
    _ ≥ 2 := ?_
  · rw [gt_iff_lt, div_rpow, div_rpow, lt_div_iff₀, mul_comm_div, div_self, mul_one]
    <;> try positivity
    · exact rpow_lt_rpow (by positivity) hx2 (by positivity)
    · exact LT.lt.le <| lt_trans (by positivity) hx2
  · rw [div_rpow, ← rpow_mul, mul_div_cancel₀ 1 <| ne_of_gt εpos, rpow_one] <;> positivity
  · have : y ^ (1 / ε) ≤ y := by
      nth_rewrite 2 [← rpow_one y]
      exact rpow_le_rpow_of_exponent_ge ypos y1 (by linarith [one_lt_one_div εpos ε1])
    have pos : 0 < y ^ (1 / ε) := rpow_pos_of_pos ypos _
    rw [ge_iff_le, div_le_iff₀, div_mul_eq_mul_div, le_div_iff₀', mul_comm] <;> try linarith
  · rw [ge_iff_le, le_div_iff₀ <| ypos]; exact (mul_le_iff_le_one_right zero_lt_two).mpr y1

lemma Smooth1Properties_above {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    ∃ (c : ℝ), 0 < c ∧ c = 2 * Real.log 2 ∧
      ∀ (ε x) (_ : ε ∈ Ioo 0 1), 1 + c * ε ≤ x → Smooth1 ν ε x = 0 := by
  set c := 2 * Real.log 2; use c
  constructor
  · simp only [c, zero_lt_two, mul_pos_iff_of_pos_left]; exact log_pos (by norm_num)
  constructor
  · rfl
  intro ε x hε hx
  have hx2 := Smooth1Properties_above_aux hx hε
  unfold Smooth1 MellinConvolution
  simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have ypos := mem_Ioi.mp hy
  by_cases y1 : y ≤ 1
  swap
  · simp [ypos, y1]
  simp only [mem_Ioi.mp hy, y1, and_self, ↓reduceIte, div_eq_zero_iff]; left
  apply DeltaSpikeSupport hε.1 ?_ suppν
  on_goal 1 =>
    simp only [mem_Icc, not_and, not_le]
  on_goal 2 =>
    suffices h : 2 ^ ε < x / y by
      linarith [(by apply rpow_pos_of_pos (by norm_num) : 0 < (2 : ℝ) ^ ε)]
  all_goals
  try intro
  have : x / y = ((x / y) ^ (1 / ε)) ^ ε := by
    rw [← rpow_mul]
    simp only [one_div, inv_mul_cancel₀ (ne_of_gt hε.1), rpow_one]
    apply div_nonneg_iff.mpr; left;
    exact ⟨(le_trans (rpow_pos_of_pos (by norm_num) ε).le) hx2.le, ypos.le⟩
  rw [this]
  refine rpow_lt_rpow (by norm_num) ?_ hε.1
  exact Smooth1Properties_above_aux2 hε ⟨ypos, y1⟩ hx2

lemma DeltaSpikeNonNeg_of_NonNeg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
     {x ε : ℝ} (xpos : 0 < x) (εpos : 0 < ε) :
    0 ≤ DeltaSpike ν ε x := by
  dsimp [DeltaSpike]
  have : 0 < x ^ (1 / ε) := by positivity
  have : 0 ≤ ν (x ^ (1 / ε)) := νnonneg _ this
  positivity

lemma MellinConvNonNeg_of_NonNeg {f g : ℝ → ℝ} (f_nonneg : ∀ x > 0, 0 ≤ f x)
    (g_nonneg : ∀ x > 0, 0 ≤ g x) {x : ℝ} (xpos : 0 < x) :
    0 ≤ MellinConvolution f g x := by
  dsimp [MellinConvolution]
  apply MeasureTheory.setIntegral_nonneg
  · exact measurableSet_Ioi
  · intro y ypos; simp only [mem_Ioi] at ypos
    have : 0 ≤ f y := f_nonneg _ ypos
    have : 0 < x / y := by positivity
    have : 0 ≤ g (x / y) := g_nonneg _ this
    positivity

lemma Smooth1Nonneg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x) {ε x : ℝ}
    (xpos : 0 < x) (εpos : 0 < ε) : 0 ≤ Smooth1 ν ε x := by
  dsimp [Smooth1]
  apply MellinConvNonNeg_of_NonNeg ?_ ?_ xpos
  · intro y hy; by_cases h : y ≤ 1 <;> simp [h, hy]
  · intro y ypos; exact DeltaSpikeNonNeg_of_NonNeg νnonneg ypos εpos

lemma Smooth1LeOne_aux {x ε : ℝ} {ν : ℝ → ℝ} (xpos : 0 < x) (εpos : 0 < ε)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∫ (y : ℝ) in Ioi 0, ν ((x / y) ^ (1 / ε)) / ε / y = 1 := by
    calc
      _ = ∫ (y : ℝ) in Ioi 0, (ν (y ^ (1 / ε)) / ε) / y := ?_
      _ = ∫ (y : ℝ) in Ioi 0, ν y / y := ?_
      _ = 1 := mass_one
    · have := integral_comp_div_I0i_haar (fun y ↦ ν ((x / y) ^ (1 / ε)) / ε) xpos
      convert! this.symm using 1
      congr; funext y; congr; field_simp [mul_comm]
    · have := integral_comp_rpow_I0i_haar_real (fun y ↦ ν y) (one_div_ne_zero εpos.ne')
      rw [← this, abs_of_pos <| one_div_pos.mpr εpos]
      field_simp

lemma Smooth1LeOne {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) {x : ℝ} (xpos : 0 < x) :
    Smooth1 ν ε x ≤ 1 := by
  unfold Smooth1 MellinConvolution DeltaSpike
  have := Smooth1LeOne_aux xpos εpos mass_one
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        (fun y ↦ if y ∈ Ioc 0 1 then 1 else 0) y * (ν ((x / y) ^ (1 / ε)) / ε / y) := ?_
    _ ≤ ∫ (y : ℝ) in Ioi 0, (ν ((x / y) ^ (1 / ε)) / ε) / y := ?_
    _ = 1 := this
  · rw [setIntegral_congr_fun (by simp)]
    simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq, mem_Ioc]
    intro y hy; aesop
  · refine setIntegral_mono_on ?_ (integrable_of_integral_eq_one this) (by simp) ?_
    · refine integrable_of_integral_eq_one this |>.bdd_mul ?_
        (ae_of_all _ <| by aesop)
      have : (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) =
          indicator (Ioc 0 1) (1 : ℝ → ℝ) := by
        aesop
      simp only [mem_Ioc, this, measurableSet_Ioc, aestronglyMeasurable_indicator_iff]
      exact aestronglyMeasurable_one
    · simp only [ite_mul, one_mul, zero_mul]
      intro y hy
      by_cases h : y ≤ 1
      · aesop
      field_simp
      simp only [mem_Ioc, h, and_false, ↓reduceIte, one_div, mul_zero]
      simp only [mem_Ioi] at hy
      apply div_nonneg
      · apply νnonneg; exact rpow_pos_of_pos (div_pos xpos <| mem_Ioi.mp hy) _
      · positivity

lemma MellinOfSmooth1a {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s =
      s⁻¹ * mellin (fun x ↦ (ν x : ℂ)) (ε * s) := by
  let f' : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x
  let f : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x / x
  let g : ℝ → ℂ := fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0
  let F : ℝ × ℝ → ℂ := Function.uncurry fun x y ↦ f y * g (x / y) * (x : ℂ) ^ (s - 1)
  let S := {⟨x, y⟩ : ℝ × ℝ | 0 < x  ∧ x ≤ y ∧ 2 ^ (-ε) ≤ y ∧ y ≤ 2 ^ ε}
  let F' : ℝ × ℝ → ℂ := piecewise S (fun ⟨x, y⟩ ↦ f y * (x : ℂ) ^ (s - 1))
     (fun _ ↦ 0)
  let Tx := Ioc 0 ((2 : ℝ) ^ ε)
  let Ty := Icc ((2 : ℝ) ^ (-ε)) ((2 : ℝ) ^ ε)

  have Seq : S = (Tx ×ˢ Ty) ∩ {(x, y) : ℝ × ℝ | x ≤ y} := by
    ext ⟨x, y⟩; constructor
    · exact fun h ↦ ⟨⟨⟨h.1, le_trans h.2.1 h.2.2.2⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, h.2.1⟩
    · exact fun h ↦  ⟨h.1.1.1, ⟨h.2, h.1.2.1, h.1.2.2⟩⟩
  have SsubI : S ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun z hz ↦ ⟨hz.1, lt_of_lt_of_le (by apply rpow_pos_of_pos; norm_num) hz.2.2.1⟩
  have SsubT: S ⊆ Tx ×ˢ Ty := by simp_rw [Seq, inter_subset_left]
  have Smeas : MeasurableSet S := by
    rw [Seq]; apply MeasurableSet.inter ?_ <| measurableSet_le measurable_fst measurable_snd
    simp [measurableSet_prod, Tx, Ty]

  have int_F: IntegrableOn F (Ioi 0 ×ˢ Ioi 0) := by
    apply IntegrableOn.congr_fun (f := F') ?_ ?_ (by simp [measurableSet_prod]); swap
    · simp only [F, F', f, g, mul_ite, mul_one, mul_zero]
      intro ⟨x, y⟩ hz
      by_cases hS : ⟨x, y⟩ ∈ S <;> simp only [hS, piecewise]
      <;> simp only [mem_prod, mem_Ioi, mem_ofPred_eq, not_and, not_le, S] at hz hS
      · simp [div_pos hz.1 hz.2, (div_le_one hz.2).mpr hS.2.1]
      · by_cases hxy : x / y ≤ 1
        swap
        · simp [hxy]
        have hy : y ∉ Icc (2 ^ (-ε)) (2 ^ ε) := by
          simp only [mem_Icc, not_and, not_le]; exact hS hz.1 <| (div_le_one hz.2).mp hxy
        simp [DeltaSpikeSupport εpos hz.2.le suppν hy]
    · apply Integrable.piecewise Smeas ?_ integrableOn_zero
      simp only [IntegrableOn, Measure.restrict_restrict_of_subset SsubI]
      apply MeasureTheory.Integrable.mono_measure ?_
      · apply MeasureTheory.Measure.restrict_mono' SsubT.eventuallyLE le_rfl
      have : volume.restrict (Tx ×ˢ Ty) = (volume.restrict Tx).prod (volume.restrict Ty) := by
        rw [Measure.prod_restrict, MeasureTheory.Measure.volume_eq_prod]
      erw [this]; conv => lhs; intro; rw [mul_comm]
      apply MeasureTheory.Integrable.mul_prod (f := fun x ↦ (x : ℂ) ^ (s - 1))
        (μ := Measure.restrict volume Tx)
      · simp only [Tx]
        rw [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo,
          intervalIntegral.integrableOn_Ioo_cpow_iff]
        · simp [hs]
        · apply rpow_pos_of_pos (by norm_num)
      · apply (ContinuousOn.div ?_ ?_ ?_).integrableOn_compact isCompact_Icc
        · exact (DeltaSpikeOfRealContinuous εpos diffν).continuousOn
        · exact continuous_ofReal.continuousOn
        · intro x hx; simp only [mem_Icc] at hx; simp only [ofReal_ne_zero]
          linarith [(by apply rpow_pos_of_pos (by norm_num) : (0 : ℝ) < 2 ^ (-ε))]

  have : mellin (MellinConvolution g f') s = mellin g s * mellin f' s := by
    rw [mul_comm, ← MellinConvolutionTransform f' g s
      (by convert int_F using 1; simp only [f', F, f]; field_simp)]
    dsimp [mellin]; rw [setIntegral_congr_fun (by simp)]
    intro x hx; simp_rw [MellinConvolutionSymmetric _ _ <| mem_Ioi.mp hx]

  convert! this using 1
  · congr; funext x; convert! integral_ofReal.symm
    simp only [MellinConvolution, RCLike.ofReal_div, ite_mul, one_mul, zero_mul, @apply_ite ℝ ℂ,
      algebraMap.coe_zero, g]; rfl
  · rw [MellinOf1 s hs, MellinOfDeltaSpike ν εpos s]
    simp

lemma MellinOfSmooth1b {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ (C : ℝ) (_ : 0 < C), ∀ (σ₁ : ℝ) (_ : 0 < σ₁)
    (s) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1),
    ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ := by
  obtain ⟨C, Cpos, hC⟩ := MellinOfPsi diffν suppν
  refine ⟨C, Cpos, ?_⟩
  intro σ₁ σ₁pos s hs1 hs2 ε εpos ε_lt_one
  rw [MellinOfSmooth1a diffν suppν εpos <| lt_of_le_of_lt' hs1 σ₁pos]
  have hh1 : ε * σ₁ ≤ (ε * s).re := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hh2 : (ε * s).re ≤ 2 := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  calc
    ‖s⁻¹ * mellin (fun x ↦ (ν x : ℂ)) (ε * s)‖ =
        ‖s⁻¹‖ * ‖mellin (fun x ↦ (ν x : ℂ)) (ε * s)‖ := by simp
    _                        ≤ ‖s⁻¹‖ * (C * (ε * ‖s‖)⁻¹) := by
      gcongr
      convert! hC (ε * σ₁) (by positivity) (ε * s) hh1 hh2
      simp [abs_eq_self.mpr εpos.le]
    _                        = C * (ε * ‖s‖ ^ 2)⁻¹ := by
      simp only [norm_inv, mul_inv_rev]
      ring

lemma MellinOfSmooth1c {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    (fun ε ↦ mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 - 1) =O[𝓝[>]0] id := by
  have h := MellinOfDeltaSpikeAt1_asymp diffν suppν mass_one
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  use c
  filter_upwards [hc, Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1)] with ε hε hε'
  rw [MellinOfSmooth1a diffν suppν hε'.1 (s := 1) (by norm_num)]
  simp only [inv_one, mul_one, one_mul, id_eq, Real.norm_eq_abs]
  exact hε

lemma Smooth1ContinuousAt {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : SmoothingF.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {y : ℝ} (ypos : 0 < y) :
    ContinuousAt (fun x ↦ Smooth1 SmoothingF ε x) y := by
  apply ContinuousAt.congr
    (f := (fun x ↦ MellinConvolution (DeltaSpike SmoothingF ε)
      (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) x)) _
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply MellinConvolutionSymmetric _ _ hx
  apply continuousAt_of_dominated (bound := (fun x ↦ 2 ^ ε * DeltaSpike SmoothingF ε x))
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · apply Measurable.mul
      · exact Continuous.measurable <| DeltaSpikeContinuous εpos diffSmoothingF
      · apply Measurable.ite _ (by fun_prop) (by fun_prop)
        apply MeasurableSet.congr (s := Ici x) (by measurability)
        ext a
        constructor
        · intro ha
          have apos : 0 < a := lt_of_lt_of_le hx ha
          constructor
          · exact div_pos hx apos
          · exact (div_le_one apos).mpr ha
        · intro ha
          have : 0 < a := (div_pos_iff_of_pos_left hx).mp ha.1
          exact (div_le_one this).mp ha.2
    · fun_prop
  · filter_upwards [lt_mem_nhds ypos] with x hx
    filter_upwards [ae_restrict_mem (by measurability)] with t ht
    simp only [mul_ite, mul_one, mul_zero, RCLike.ofReal_real_eq_id, id_eq, norm_div, norm_eq_abs]
    by_cases! h : DeltaSpike SmoothingF ε t = 0
    · simp [h]
    have := DeltaSpikeSupport' εpos ht.le suppSmoothingF h
    have dsnonneg : 0 ≤ DeltaSpike SmoothingF ε t := by
      apply DeltaSpikeNonNeg_of_NonNeg <;> assumption
    calc
      _ ≤ |DeltaSpike SmoothingF ε t| / |t| := by
        gcongr
        · split_ifs with h
          · apply le_refl
          · exact dsnonneg
      _ ≤ _ := by
        rw [_root_.abs_of_nonneg dsnonneg, mul_comm, div_eq_mul_one_div, _root_.abs_of_pos ht]
        gcongr
        apply (one_div_le ht (by bound)).mpr
        · convert this.1 using 1
          rw [div_eq_iff (by positivity), ← rpow_add (by norm_num), neg_add_cancel, rpow_zero]
  · apply Integrable.const_mul
    apply (integrable_indicator_iff (by measurability)).mp
    apply (integrableOn_iff_integrable_of_support_subset (s := Icc (2 ^ (-ε)) (2 ^ ε)) _).mp
    · apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply ContinuousOn.congr  (f := DeltaSpike SmoothingF ε)
      · apply Continuous.continuousOn
        apply DeltaSpikeContinuous<;> assumption
      · intro x hx
        have : x ∈ Ioi 0 := by
          apply mem_Ioi.mpr
          apply lt_of_lt_of_le (by bound) hx.1
        rw [indicator, if_pos this]
    · unfold indicator
      simp_rw [mem_Ioi]
      apply Function.support_subset_iff.mpr
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp, mem_Icc, and_imp]
      intro x hx
      apply DeltaSpikeSupport' εpos hx.le suppSmoothingF
  · have : ∀ᵐ (a : ℝ) ∂volume.restrict (Ioi 0), a ≠ y := by
      apply ae_iff.mpr
      simp
    filter_upwards [ae_restrict_mem (by measurability), this] with x hx hx2
    simp only [mem_Ioi] at hx
    apply ContinuousAt.div_const
    apply ContinuousAt.mul (by fun_prop)
    have : (fun x_1 ↦ if 0 < x_1 / x ∧ x_1 / x ≤ 1 then 1 else 0) =
        (Ioc 0 x).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      unfold indicator
      simp [div_pos_iff_of_pos_right, div_le_one₀, hx]
    rw [this]
    apply ContinuousOn.continuousAt_indicator (by fun_prop)
    simp [frontier_Ioc hx, ypos.ne', hx2.symm]

lemma Smooth1MellinConvergent {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) : MellinConvergent (fun x ↦ (Smooth1 Ψ ε x : ℂ)) s := by
  apply mellinConvergent_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx

lemma Smooth1MellinDifferentiable {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (fun x ↦ (Smooth1 Ψ ε x : ℂ))) s := by
  apply mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx

end PNT_MellinCalculus
section PNT_MediumPNT
open Set Function Filter Complex Real
open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev ArithmeticFunction.vonMangoldt
namespace Chebyshev
theorem psi_eq_sum_range (x : ℝ) :
    ψ x = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n := by
  rw [psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]
end Chebyshev
theorem LogDerivativeDirichlet (s : ℂ) (hs : 1 < s.re) :
    - deriv riemannZeta s / riemannZeta s = ∑' n, Λ n / (n : ℂ) ^ s := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  dsimp [LSeries, LSeries.term]
  nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b := 0) ?_]
  · simp
  · have := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    dsimp [LSeriesSummable] at this
    convert! this; rename ℕ => n
    by_cases h : n = 0 <;> simp [LSeries.term, h]
noncomputable abbrev SmoothedChebyshevIntegrand
    (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ → ℂ :=
  fun s ↦ (- deriv riemannZeta s) / riemannZeta s *
    mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s * (X : ℂ) ^ s
noncomputable def SmoothedChebyshev (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ :=
  VerticalIntegral' (SmoothedChebyshevIntegrand SmoothingF ε X) ((1 : ℝ) + (Real.log X)⁻¹)
open ComplexConjugate
lemma smoothedChebyshevIntegrand_conj
    {SmoothingF : ℝ → ℝ} {ε X : ℝ} (Xpos : 0 < X) (s : ℂ) :
    SmoothedChebyshevIntegrand SmoothingF ε X (conj s) =
      conj (SmoothedChebyshevIntegrand SmoothingF ε X s) := by
  unfold SmoothedChebyshevIntegrand
  simp only [map_mul, map_div₀, map_neg]
  congr
  · exact deriv_riemannZeta_conj s
  · exact riemannZeta_conj s
  · unfold mellin
    rw[← integral_conj]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x xpos
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
    congr
    nth_rw 1 [← map_one conj]
    rw[← map_sub, Complex.cpow_conj, Complex.conj_ofReal]
    rw[Complex.arg_ofReal_of_nonneg xpos.le]
    exact Real.pi_ne_zero.symm
  · rw[Complex.cpow_conj, Complex.conj_ofReal]
    rw[Complex.arg_ofReal_of_nonneg Xpos.le]
    exact Real.pi_ne_zero.symm
open MeasureTheory
lemma SmoothedChebyshevDirichlet_aux_integrable {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, SmoothingF x / x = 1)
    {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    MeasureTheory.Integrable
      (fun (y : ℝ) ↦ mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ + y * I)) := by
  obtain ⟨c, cpos, hc⟩ := MellinOfSmooth1b diffSmoothingF suppSmoothingF
  apply Integrable.mono' (g := (fun t ↦ c / ε * 1 / (1 + t ^ 2)))
  · apply Integrable.const_mul integrable_inv_one_add_sq
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro x
    have := Smooth1MellinDifferentiable diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
      SmoothingFpos mass_one (s := σ + x * I) (by simp only [add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith) |>.continuousAt
    fun_prop
  · filter_upwards [] with t
    calc
      _≤ c / ε * 1 / (σ^2 + t^2) := by
        convert hc (σ / 2) (by linarith) (σ + t * I) (by simp only [add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, half_le_self_iff]; linarith)
          (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]; linarith) ε εpos  ε_lt_one using 1
        simp only [mul_one, Complex.sq_norm, normSq_apply, add_re, ofReal_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, sub_self, add_zero, add_im, mul_im, zero_add, mul_inv_rev]
        ring_nf
      _ ≤ _ := by
        gcongr; nlinarith
lemma SmoothedChebyshevDirichlet_aux_tsum_integral {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, SmoothingF x / x = 1) {X : ℝ}
    (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε)
    (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    ∫ (t : ℝ),
      ∑' (n : ℕ), (ArithmeticFunction.vonMangoldt n) / (n : ℂ) ^ (σ + t * I) *
        mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
    ∑' (n : ℕ),
      ∫ (t : ℝ), (ArithmeticFunction.vonMangoldt n) / (n : ℂ) ^ (σ + ↑t * I) *
        mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * (X : ℂ) ^ (σ + t * I) := by
  have cont_mellin_smooth : Continuous fun (a : ℝ) ↦
      mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ + ↑a * I) := by
    rw [← continuousOn_univ]
    refine ContinuousOn.comp' ?_ ?_ ?_ (t := {z : ℂ | 0 < z.re })
    · refine continuousOn_of_forall_continuousAt ?_
      intro z hz
      exact (Smooth1MellinDifferentiable diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
        SmoothingFpos mass_one hz).continuousAt
    · fun_prop
    · simp only [mapsTo_univ_iff, mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, forall_const]; linarith
  have abs_two : ∀ a : ℝ, ∀ i : ℕ, ‖(i : ℂ) ^ ((σ : ℂ) + ↑a * I)‖₊ = i ^ σ := by
    intro a i
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, ne_eq]; linarith)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, Real.toNNReal_of_nonneg <| rpow_nonneg (y := σ) (x := i) (by linarith)]
    norm_cast
  rw [MeasureTheory.integral_tsum]
  · have x_neq_zero : X ≠ 0 := by linarith
    intro i
    by_cases i_eq_zero : i = 0
    · simpa [i_eq_zero] using aestronglyMeasurable_const
    · have hc (c : ℂ) (hc : c ≠ 0) : Continuous fun t : ℝ ↦ c ^ ((σ : ℂ) + t * I) :=
        .const_cpow (by fun_prop) (.inl hc)
      exact (((continuous_const.div₀ (hc _ (by simpa)) fun t ↦ by simp [i_eq_zero]).mul
        cont_mellin_smooth).mul (hc _ (by simpa))).aestronglyMeasurable
  · rw [← lt_top_iff_ne_top]
    simp_rw [enorm_mul, enorm_eq_nnnorm, nnnorm_div, ← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, abs_two]
    simp only [nnnorm_real, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    simp_rw [MeasureTheory.lintegral_mul_const' (r := ↑(X ^ σ).toNNReal) (hr := by simp),
      ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top
    conv =>
      arg 1
      arg 1
      intro i
      rw [MeasureTheory.lintegral_const_mul' (hr := by simp)]
    rw [ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top
    · rw [lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      convert (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := σ)
        (by simp only [ofReal_re]; linarith)).norm
      rw [LSeries.term_def]
      split_ifs with h <;> simp[h]
    · simp_rw [← enorm_eq_nnnorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_enorm]
      exact SmoothedChebyshevDirichlet_aux_integrable diffSmoothingF SmoothingFpos suppSmoothingF
            mass_one εpos ε_lt_one σ_gt σ_le |>.hasFiniteIntegral
theorem SmoothedChebyshevDirichlet {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), SmoothingF x / x = 1)
    {X : ℝ} (X_gt : 3 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) :
    SmoothedChebyshev SmoothingF ε X =
      ∑' n, ArithmeticFunction.vonMangoldt n * Smooth1 SmoothingF ε (n / X) := by
  dsimp [SmoothedChebyshev, SmoothedChebyshevIntegrand, VerticalIntegral', VerticalIntegral]
  set σ : ℝ := 1 + (Real.log X)⁻¹
  have log_gt : 1 < Real.log X := logt_gt_one X_gt.le
  have σ_gt : 1 < σ := by
    simp only [σ]
    have : 0 < (Real.log X)⁻¹ := by
      simp only [inv_pos]
      linarith
    linarith
  have σ_le : σ ≤ 2 := by
    simp only [σ]
    have : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ log_gt
    linarith
  calc
    _ = 1 / (2 * π * I) * (I * ∫ (t : ℝ), ∑' n, Λ n / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, ∫ (t : ℝ), Λ n / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, Λ n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π) * (∑' n, Λ n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, Λ n * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, Λ n * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        ((n : ℂ) / X) ^ (-(σ + ↑t * I))) := ?_
    _ = _ := ?_
  · congr; ext t
    rw [LogDerivativeDirichlet]
    · rw [← tsum_mul_right, ← tsum_mul_right]
    · simp [σ_gt]
  · congr
    exact SmoothedChebyshevDirichlet_aux_tsum_integral diffSmoothingF SmoothingFpos
      suppSmoothingF mass_one (by linarith) εpos ε_lt_one σ_gt σ_le
  · field_simp; congr; ext n; rw [← MeasureTheory.integral_const_mul]; congr; ext t
    by_cases n_ne_zero : n = 0
    · simp [n_ne_zero]
    rw [mul_div_assoc, mul_assoc]
    congr
    rw [(div_eq_iff ?_).mpr]
    · have := @mul_cpow_ofReal_nonneg (a := X / (n : ℝ)) (b := (n : ℝ)) (r := σ + I * t) ?_ ?_
      · push_cast at this ⊢
        rw [← this, div_mul_cancel₀]
        · simp only [ne_eq, Nat.cast_eq_zero, n_ne_zero, not_false_eq_true]
      · apply div_nonneg (by linarith : 0 ≤ X); simp
      · simp
    · simp only [ne_eq, cpow_eq_zero_iff, Nat.cast_eq_zero, n_ne_zero, false_and,
        not_false_eq_true]
  · conv => rw [← mul_assoc, div_mul]; lhs; lhs; rhs; simp
  · simp_rw [← tsum_mul_left, ← mul_assoc, mul_comm]
  · have ht (t : ℝ) : -(σ + t * I) = (-1) * (σ + t * I) := by simp
    have hn (n : ℂ) : (n / X) ^ (-1 : ℂ) = X / n := by simp [cpow_neg_one]
    have (n : ℕ) : (log ((n : ℂ) / (X : ℂ)) * -1).im = 0 := by
      simp [Complex.log_im, arg_eq_zero_iff, div_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ X)]
    have h (n : ℕ) (t : ℝ) : ((n : ℂ) / X) ^ ((-1 : ℂ) * (σ + t * I)) =
        ((n / X) ^ (-1 : ℂ)) ^ (σ + ↑t * I) := by
      rw [cpow_mul] <;> {rw [this n]; simp [Real.pi_pos, Real.pi_nonneg]}
    conv => rhs; lhs; intro n; rhs; rhs; rhs; intro t; rhs; rw [ht t, h n t]; lhs; rw [hn]
  · push_cast
    congr
    ext n
    by_cases n_zero : n = 0
    · simp [n_zero]
    have n_pos : 0 < n := by
      simpa only [n_zero, gt_iff_lt, false_or] using (Nat.eq_zero_or_pos n)
    congr
    have := mellinInv_mellin_eq σ (f := fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (x := n / X)
      ?_ ?_ ?_ ?_
    · beta_reduce at this
      dsimp [mellinInv, VerticalIntegral] at this
      convert! this using 4
      · norm_cast
      · rw [mul_comm]
        norm_cast
    · exact div_pos (by exact_mod_cast n_pos) (by linarith : 0 < X)
    · apply Smooth1MellinConvergent diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
        SmoothingFpos mass_one
      simp only [ofReal_re]
      linarith
    · dsimp [VerticalIntegrable]
      apply SmoothedChebyshevDirichlet_aux_integrable diffSmoothingF SmoothingFpos
        suppSmoothingF mass_one εpos ε_lt_one σ_gt σ_le
    · refine ContinuousAt.comp (g := ofReal) RCLike.continuous_ofReal.continuousAt ?_
      exact Smooth1ContinuousAt diffSmoothingF SmoothingFpos suppSmoothingF
        εpos (by positivity)
theorem SmoothedChebyshevClose_aux {Smooth1 : (ℝ → ℝ) → ℝ → ℝ → ℝ} (SmoothingF : ℝ → ℝ)
    (c₁ : ℝ) (c₁_pos : 0 < c₁) (c₁_lt : c₁ < 1)
    (c₂ : ℝ) (c₂_pos : 0 < c₂) (c₂_lt : c₂ < 2)
    (hc₂ : ∀ (ε x : ℝ), ε ∈ Ioo 0 1 → 1 + c₂ * ε ≤ x → Smooth1 SmoothingF ε x = 0)
    (C : ℝ) (C_eq : C = 6 * (3 * c₁ + c₂))
    (ε : ℝ) (ε_pos : 0 < ε) (ε_lt_one : ε < 1)
    (X : ℝ) (X_pos : 0 < X) (X_gt_three : 3 < X)
    (X_bound_1 : 1 ≤ X * ε * c₁) (X_bound_2 : 1 ≤ X * ε * c₂)
    (smooth1BddAbove : ∀ (n : ℕ), 0 < n → Smooth1 SmoothingF ε (↑n / X) ≤ 1)
    (smooth1BddBelow : ∀ (n : ℕ), 0 < n → Smooth1 SmoothingF ε (↑n / X) ≥ 0)
    (smoothIs1 : ∀ (n : ℕ), 0 < n → ↑n ≤ X * (1 - c₁ * ε) →
      Smooth1 SmoothingF ε (↑n / X) = 1)
    (smoothIs0 : ∀ (n : ℕ), 1 + c₂ * ε ≤ ↑n / X → Smooth1 SmoothingF ε (↑n / X) = 0) :
  ‖(↑((∑' (n : ℕ), ArithmeticFunction.vonMangoldt n * Smooth1 SmoothingF ε (↑n / X))) : ℂ) -
      ψ X‖ ≤
    C * ε * X * Real.log X := by
  norm_cast
  let F := Smooth1 SmoothingF ε
  let n₀ := ⌈X * (1 - c₁ * ε)⌉₊
  have n₀_pos : 0 < n₀ := by
    simp only [Nat.ceil_pos, n₀]
    subst C_eq
    simp_all only [mem_Ioo, and_imp, ge_iff_le, implies_true, mul_pos_iff_of_pos_left, sub_pos]
    exact (mul_le_of_le_one_right c₁_pos.le ε_lt_one.le).trans_lt c₁_lt
  have n₀_inside_le_X : X * (1 - c₁ * ε) ≤ X := by
    nth_rewrite 2 [← mul_one X]
    apply mul_le_mul_of_nonneg_left _ X_pos.le
    apply sub_le_self
    positivity
  have n₀_le : n₀ ≤ X * ((1 - c₁ * ε)) + 1 := by
    simp only [n₀]
    exact le_of_lt (Nat.ceil_lt_add_one (by bound))
  have n₀_gt : X * ((1 - c₁ * ε)) ≤ n₀ := by
    simp only [n₀]
    exact Nat.le_ceil (X * (1 - c₁ * ε))
  have sumΛ : Summable (fun (n : ℕ) ↦ Λ n * F (n / X)) := by
    exact (summable_of_ne_finset_zero fun a s=>mul_eq_zero_of_right _
    (hc₂ _ _ (⟨ε_pos, ε_lt_one⟩) ((le_div_iff₀ X_pos).2 (Nat.ceil_le.1 (not_lt.1
    (s ∘ Finset.mem_range.2))))))
  have sumΛn₀ (n₀ : ℕ) : Summable (fun n ↦ Λ (n + n₀) * F ((n + n₀) / X)) := by
    exact_mod_cast sumΛ.comp_injective fun Q => by omega
  rw[← Summable.sum_add_tsum_nat_add' (k := n₀) (mod_cast sumΛn₀ n₀)]
  let n₁ := ⌊X * (1 + c₂ * ε)⌋₊
  have n₁_pos : 0 < n₁ := by
    dsimp only [n₁]
    apply Nat.le_floor
    rw[Nat.succ_eq_add_one, zero_add]
    norm_cast
    apply one_le_mul_of_one_le_of_one_le (by linarith)
    apply le_add_of_nonneg_right
    positivity
  have n₁_ge : X * (1 + c₂ * ε) - 1 ≤ n₁ := by
    simp only [tsub_le_iff_right, n₁]
    exact le_of_lt (Nat.lt_floor_add_one (X * (1 + c₂ * ε)))
  have n₁_le : (n₁ : ℝ) ≤ X * (1 + c₂ * ε) := by
    simp only [n₁]
    exact Nat.floor_le (by bound)
  have n₁_ge_n₀ : n₀ ≤ n₁ := by
    exact_mod_cast le_imp_le_of_le_of_le n₀_le n₁_ge (by linarith)
  have n₁_sub_n₀ : (n₁ : ℝ) - n₀ ≤ X * ε * (c₂ + c₁) := by
    calc
      (n₁ : ℝ) - n₀ ≤ X * (1 + c₂ * ε) - n₀ := by
                        exact sub_le_sub_right n₁_le ↑n₀
       _            ≤ X * (1 + c₂ * ε) - (X * (1 - c₁ * ε)) := by
          exact tsub_le_tsub_left n₀_gt (X * (1 + c₂ * ε))
       _            = X * ε * (c₂ + c₁) := by ring
  rw[show (∑' (n : ℕ), Λ (n + n₀ : ) * F ((n + n₀ : ) / X)) =
      (∑ n ∈ Finset.range (n₁ - n₀), Λ (n + n₀) * F ((n + n₀) / X)) +
      (∑' (n : ℕ), Λ (n + n₁ : ) * F ((n + n₁ : ) / X)) by
    rw[← Summable.sum_add_tsum_nat_add' (k := n₁ - n₀)]
    · congr! 5
      · simp only [Nat.cast_add]
      · omega
      · congr! 1
        norm_cast
        omega
    · convert sumΛn₀ ((n₁ - n₀) + n₀) using 4
      · omega
      · congr! 1
        norm_cast
        omega]
  rw [show(∑' (n : ℕ), Λ (n + n₁) * F (↑(n + n₁) / X)) = Λ (n₁) * F (↑n₁ / X) by
    have : (∑' (n : ℕ), Λ (n + n₁) * F (↑(n + n₁) / X)) =
        Λ (n₁) * F (↑n₁ / X) + (∑' (n : ℕ), Λ (n + 1 + n₁) * F (↑(n + 1 + n₁) / X)) := by
      let fTemp := fun n ↦ Λ (n + n₁) * F ((↑n + ↑n₁) / X)
      have hTemp (n : ℕ): fTemp n = Λ (n + n₁) * F (↑(n + n₁) / X) := by rw[Nat.cast_add]
      rw[← tsum_congr hTemp, ← tsum_congr fun n ↦ (hTemp (n + 1))]
      have : Λ n₁ * F (↑n₁ / X) = fTemp 0 := by
        dsimp only [fTemp]
        rw[← Nat.cast_add, zero_add]
      rw[this]
      exact Summable.tsum_eq_zero_add (sumΛn₀ n₁)
    rw[this]
    apply add_eq_left.mpr
    convert tsum_zero with n
    convert mul_zero _
    apply smoothIs0
    rw[← mul_le_mul_iff_left₀ X_pos]
    rw [(by field_simp : ↑(n + 1 + n₁) / X * X = ↑(n + 1 + n₁)),
      (by ring : (1 + c₂ * ε) * X = 1 + (X * (1 + c₂ * ε) - 1)), Nat.cast_add, Nat.cast_add]
    bound]
  have X_le_floor_add_one : X ≤ ↑⌊X + 1⌋₊ := by
    rw[Nat.floor_add_one (by linarith), Nat.cast_add, Nat.cast_one]
    apply le_trans <| Nat.le_ceil X
    exact_mod_cast Nat.ceil_le_floor_add_one X
  have floor_X_add_one_le_self : ↑⌊X + 1⌋₊ ≤ X + 1 := Nat.floor_le (by positivity)
  rw [show ψ X =
      (∑ x ∈ Finset.range n₀, Λ x) +
      ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), Λ (x + ↑n₀) by
    field_simp
    simp only [add_comm _ n₀]
    rw [← Finset.sum_range_add, Nat.add_sub_of_le, Chebyshev.psi_eq_sum_range,
      Nat.floor_add_one X_pos.le]
    dsimp only [n₀]
    exact Nat.ceil_le.mpr (by linarith)]
  rw [show ∑ n ∈ Finset.range n₀, Λ n * F (↑n / X) =
      ∑ n ∈ Finset.range n₀, Λ n by
    apply Finset.sum_congr rfl
    intro n hn
    obtain rfl|n_zero := eq_or_ne n 0
    · simp only [ArithmeticFunction.map_zero, CharP.cast_eq_zero, zero_div, zero_mul]
    · convert mul_one _
      apply smoothIs1 n (Nat.zero_lt_of_ne_zero n_zero) ?_
      simp only [Finset.mem_range, n₀] at hn
      exact Nat.lt_ceil.mp hn |>.le]
  have vonBnd1 :
    ∀ n ∈ Finset.range (n₁ - n₀), ‖Λ (n + n₀)‖ ≤ Real.log (X * (1 + c₂ * ε)) := by
    intro n hn
    have n_add_n0_le_n1: (n : ℝ) + n₀ ≤ n₁ := by
      apply le_of_lt
      rw[Finset.mem_range] at hn
      rw[← add_lt_add_iff_right (-↑n₀), add_neg_cancel_right, add_comm, ← sub_eq_neg_add]
      exact_mod_cast hn
    have inter1: ‖ Λ (n + n₀)‖ ≤ Real.log (↑n + ↑n₀) := by
      rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Nat.cast_add]
      apply ArithmeticFunction.vonMangoldt_le_log
    have inter2: Real.log (↑n + ↑n₀) ≤ Real.log (↑n₁) := by
      exact_mod_cast Real.log_le_log (by positivity) n_add_n0_le_n1
    have inter3: Real.log (↑n₁) ≤ Real.log (X * (1 + c₂ * ε)) := by
      exact Real.log_le_log (by bound) (by linarith)
    exact le_imp_le_of_le_of_le inter1 inter3 inter2
  have bnd1 :
    ∑ n ∈ Finset.range (n₁ - n₀), ‖Λ (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖
    ≤ (n₁ - n₀) * Real.log (X * (1 + c₂ * ε)) := by
    have : (n₁ - n₀) * Real.log (X * (1 + c₂ * ε)) =
        (∑ n ∈ Finset.range (n₁ - n₀), Real.log (X * (1 + c₂ * ε))) := by
      rw[← Nat.cast_sub]
      · nth_rewrite 1 [← Finset.card_range (n₁ - n₀)]
        rw[Finset.cast_card, Finset.sum_const, smul_one_mul]
        exact Eq.symm (Finset.sum_const (Real.log (X * (1 + c₂ * ε))))
      exact n₁_ge_n₀
    rw [this]
    apply Finset.sum_le_sum
    intro n hn
    rw [← mul_one (Real.log (X * (1 + c₂ * ε)))]
    apply mul_le_mul (vonBnd1 _ hn) _ (norm_nonneg _) (log_nonneg (by bound))
    rw[Real.norm_of_nonneg, ← Nat.cast_add]
    · dsimp only [F]
      apply smooth1BddAbove
      bound
    rw[← Nat.cast_add]
    dsimp only [F]
    apply smooth1BddBelow
    bound
  have bnd2 :
    ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖Λ (x + n₀)‖ ≤ (⌊X + 1⌋₊ - n₀) * Real.log (X + 1) := by
    have : (⌊X + 1⌋₊ - n₀) * Real.log (X + 1) =
        (∑ n ∈ Finset.range (⌊X + 1⌋₊ - n₀), Real.log (X + 1)) := by
      rw[← Nat.cast_sub]
      · nth_rewrite 1 [← Finset.card_range (⌊X + 1⌋₊ - n₀)]
        rw[Finset.cast_card, Finset.sum_const, smul_one_mul]
        exact Eq.symm (Finset.sum_const (Real.log (X + 1)))
      simp only [Nat.ceil_le, n₀]
      exact Preorder.le_trans (X * (1 - c₁ * ε)) X (↑⌊X + 1⌋₊) n₀_inside_le_X
        X_le_floor_add_one
    rw[this]
    apply Finset.sum_le_sum
    intro n hn
    have n_add_n0_le_X_add_one: (n : ℝ) + n₀ ≤ X + 1 := by
      rw[Finset.mem_range] at hn
      rw [← add_le_add_iff_right (-↑n₀), add_assoc, ← sub_eq_add_neg, sub_self, add_zero,
        ← sub_eq_add_neg]
      have temp: (n : ℝ) < ⌊X + 1⌋₊ - n₀ := by
        rw [← Nat.cast_sub, Nat.cast_lt]
        · exact hn
        simp only [Nat.ceil_le, n₀]
        exact le_trans n₀_inside_le_X X_le_floor_add_one
      have : ↑⌊X + 1⌋₊ - ↑n₀ ≤ X + 1 - ↑n₀ := by
        apply sub_le_sub_right floor_X_add_one_le_self
      exact le_of_lt (lt_of_le_of_lt' this temp)
    have inter1: ‖ Λ (n + n₀)‖ ≤ Real.log (↑n + ↑n₀) := by
      rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Nat.cast_add]
      apply ArithmeticFunction.vonMangoldt_le_log
    apply le_trans inter1
    exact_mod_cast Real.log_le_log (by positivity) (n_add_n0_le_X_add_one)
  clear vonBnd1
  have inter1 : Real.log (X * (1 + c₂ * ε)) ≤ Real.log (3 * X) := by
    apply Real.log_le_log (by positivity)
    have const_le_2: 1 + c₂ * ε ≤ 3 := by
      have : (3 : ℝ) = 1 + 2 := by ring
      rw[this]
      apply add_le_add_right
      rw[← mul_one 2]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    rw[mul_comm]
    exact mul_le_mul const_le_2 (by rfl) (by positivity) (by positivity)
  calc
    _ = ‖∑ n ∈ Finset.range (n₁ - n₀), Λ (n + n₀) * F ((↑n + ↑n₀) / X) -
          ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), Λ (x + n₀) + Λ n₁ * F (↑n₁ / X)‖ := by
      congr 1
      ring
    _ ≤ (∑ n ∈ Finset.range (n₁ - n₀), ‖Λ (n + n₀)‖ * ‖F ((↑n + ↑n₀) / X)‖) +
        ∑ x ∈ Finset.range (⌊X + 1⌋₊ - n₀), ‖Λ (x + n₀)‖ +
        ‖Λ n₁‖ * ‖F (↑n₁ / X)‖ := by
      apply norm_add_le_of_le
      · apply norm_sub_le_of_le
        · apply norm_sum_le_of_le
          intro b hb
          exact norm_mul_le_of_le (by rfl) (by rfl)
        apply norm_sum_le_of_le
        intro b hb
        rfl
      exact_mod_cast norm_mul_le_of_le (by rfl) (by rfl)
    _ ≤ 2 * (X * ε * (3 * c₁ + c₂)) * Real.log X + Real.log (3 * X) := by
      apply add_le_add
      · apply le_trans <| add_le_add bnd1 bnd2
        rw [(by ring : 2 * (X * ε * (3 * c₁ + c₂)) = 2 * (X * ε * (c₁ + c₂)) + 4 * (X * ε * c₁)), add_mul]
        apply add_le_add
        · calc
            _ ≤ (X * ε * (c₂ + c₁)) * (Real.log (X) + Real.log (3)) := by
              apply mul_le_mul n₁_sub_n₀ _ (log_nonneg (by linarith)) (by positivity)
              rw[← Real.log_mul (by positivity) (by positivity)]
              nth_rewrite 3 [mul_comm]
              exact inter1
            _ ≤ 2 * ((X * ε * (c₂ + c₁)) * Real.log X) := by
              rw[two_mul, mul_add]
              bound
            _ = _ := by ring
        calc
          _ ≤ 2 * (X * ε * c₁) * (Real.log (X) + Real.log (3)) := by
            apply mul_le_mul _ _ (log_nonneg (by linarith)) (by positivity)
            · rw [(by ring : 2 * (X * ε * c₁) = (X * (1 + ε * c₁)) - (X * (1 - ε * c₁)))]
              apply sub_le_sub
              · apply le_trans floor_X_add_one_le_self
                ring_nf
                rw[add_comm, add_le_add_iff_left]
                exact X_bound_1
              nth_rewrite 2 [mul_comm]
              exact n₀_gt
            rw[← Real.log_mul (by positivity) (by norm_num), mul_comm]
            exact Real.log_le_log (by positivity) (by linarith)
          _ = 2 * (X * ε * c₁ * Real.log X) + 2 * (X * ε * c₁ * Real.log 3) := by ring
          _ ≤ 2 * (X * ε * c₁ * Real.log X) + 2 * (X * ε * c₁ * Real.log X) := by gcongr
          _ = _ := by ring
      · apply le_trans _ inter1
        rw[← mul_one (Real.log (X * (1 + c₂ * ε)))]
        apply mul_le_mul _ _ (norm_nonneg _) (log_nonneg (by bound))
        · rw[Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact le_trans ArithmeticFunction.vonMangoldt_le_log <|
            Real.log_le_log (mod_cast n₁_pos) n₁_le
        rw[Real.norm_of_nonneg <| smooth1BddBelow _ n₁_pos]
        apply smooth1BddAbove _ n₁_pos
    _ ≤ 2 * (X * ε * (3 * c₁ + c₂)) * (Real.log X + (Real.log X + Real.log 3)) := by
      rw [← Real.log_mul (by positivity) (by positivity), mul_comm X 3]
      nth_rewrite 2 [mul_add]
      apply add_le_add_right
      nth_rewrite 1 [← one_mul (Real.log (3 * X))]
      apply mul_le_mul_of_nonneg_right _ (log_nonneg (by linarith))
      linarith
    _ = 4 * (X * ε * (3 * c₁ + c₂)) * Real.log X +
          2 * (X * ε * (3 * c₁ + c₂)) * Real.log 3 := by ring
    _ ≤ 4 * (X * ε * (3 * c₁ + c₂)) * Real.log X +
          2 * (X * ε * (3 * c₁ + c₂)) * Real.log X := by gcongr
    _ = _ := by
      rw [C_eq]
      ring
theorem SmoothedChebyshevClose {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1) :
    ∃ C > 0, ∀ (X : ℝ) (_ : 3 < X) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1) (_ : 2 < X * ε),
    ‖SmoothedChebyshev SmoothingF ε X - ψ X‖ ≤ C * ε * X * Real.log X := by
  obtain ⟨c₁, c₁_pos, c₁_eq, hc₁⟩ := Smooth1Properties_below suppSmoothingF mass_one
  obtain ⟨c₂, c₂_pos, c₂_eq, hc₂⟩ := Smooth1Properties_above suppSmoothingF
  have c₁_lt : c₁ < 1 := by
    rw[c₁_eq]
    exact lt_trans (Real.log_two_lt_d9) (by norm_num)
  have c₂_lt : c₂ < 2 := by
    rw[c₂_eq]
    nth_rewrite 3 [← mul_one 2]
    apply mul_lt_mul'
    · rfl
    · exact lt_trans (Real.log_two_lt_d9) (by norm_num)
    · exact Real.log_nonneg (by norm_num)
    · positivity
  let C : ℝ := 6 * (3 * c₁ + c₂)
  have C_eq : C = 6 * (3 * c₁ + c₂) := rfl
  clear_value C
  have Cpos : 0 < C := by
    rw [C_eq]
    positivity
  refine ⟨C, Cpos, fun X X_ge_C ε εpos ε_lt_one ↦ ?_⟩
  have X_gt_zero : (0 : ℝ) < X := by linarith
  have n_on_X_pos {n : ℕ} (npos : 0 < n) :
      0 < n / X := by
    have : (0 : ℝ) < n := by exact_mod_cast npos
    positivity
  have smooth1BddAbove (n : ℕ) (npos : 0 < n) :
      Smooth1 SmoothingF ε (n / X) ≤ 1 :=
    Smooth1LeOne SmoothingFnonneg mass_one εpos (n_on_X_pos npos)
  have smooth1BddBelow (n : ℕ) (npos : 0 < n) :
      Smooth1 SmoothingF ε (n / X) ≥ 0 :=
    Smooth1Nonneg SmoothingFnonneg (n_on_X_pos npos) εpos
  have smoothIs1 (n : ℕ) (npos : 0 < n) (n_le : n ≤ X * (1 - c₁ * ε)) :
      Smooth1 SmoothingF ε (↑n / X) = 1 := by
    apply hc₁ (ε := ε) (n / X) εpos (n_on_X_pos npos)
    exact (div_le_iff₀' X_gt_zero).mpr n_le
  have smoothIs0 (n : ℕ) (n_le : (1 + c₂ * ε) ≤ n / X) :=
    hc₂ (ε := ε) (n / X) ⟨εpos, ε_lt_one⟩ n_le
  have ε_pos: ε > 0 := by linarith
  have X_pos: X > 0 := by linarith
  have X_gt_three : 3 < X := by linarith
  intro X_bound
  have X_bound_1 : 1 ≤ X * ε * c₁ := by
    rw[c₁_eq, ← div_le_iff₀]
    · have : 1 / Real.log 2 < 2 := by
        nth_rewrite 2 [← one_div_one_div 2]
        rw[one_div_lt_one_div]
        · exact lt_of_le_of_lt (by norm_num) (Real.log_two_gt_d9)
        · exact Real.log_pos (by norm_num)
        norm_num
      exact le_of_lt (gt_trans X_bound this)
    exact Real.log_pos (by norm_num)
  have X_bound_2 : 1 ≤ X * ε * c₂ := by
    rw[c₂_eq, ← div_le_iff₀]
    · have : 1 / (2 * Real.log 2) < 2 := by
        nth_rewrite 3 [← one_div_one_div 2]
        · rw[one_div_lt_one_div, ← one_mul (1 / 2)]
          · apply mul_lt_mul
            · norm_num
            · apply le_of_lt
              exact lt_trans (by norm_num) (Real.log_two_gt_d9)
            repeat norm_num
          · norm_num
            exact Real.log_pos (by norm_num)
          · norm_num
      exact le_of_lt (gt_trans X_bound this)
    norm_num
    exact Real.log_pos (by norm_num)
  rw [SmoothedChebyshevDirichlet diffSmoothingF SmoothingFnonneg suppSmoothingF
    mass_one (by linarith) εpos ε_lt_one]
  convert SmoothedChebyshevClose_aux SmoothingF c₁ c₁_pos c₁_lt c₂ c₂_pos c₂_lt hc₂ C C_eq ε
    ε_pos ε_lt_one X X_pos X_gt_three X_bound_1 X_bound_2 smooth1BddAbove smooth1BddBelow
    smoothIs1 smoothIs0
def LogDerivZetaHasBound (n₁ n₂ : ℝ) (A C : ℝ) : Prop := ∀ (σ : ℝ) (t : ℝ) (_ : 3 < |t|)
    (_ : σ ∈ Ici (1 - A / Real.log |t| ^ n₁)), ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤
    C * Real.log |t| ^ n₂
noncomputable def I₁ (SmoothingF : ℝ → ℝ) (ε X T : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t : ℝ in Iic (-T),
      SmoothedChebyshevIntegrand SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * I)))
noncomputable def I₂ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₁..(1 + (Real.log X)⁻¹),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ - T * I)))
noncomputable def I₃₇ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t in (-T)..T,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * I)))
noncomputable def I₈ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₁..(1 + (Real.log X)⁻¹),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ + T * I)))
noncomputable def I₉ (SmoothingF : ℝ → ℝ) (ε X T : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t : ℝ in Ici T,
      SmoothedChebyshevIntegrand SmoothingF ε X ((1 + (Real.log X)⁻¹) + t * I)))
noncomputable def I₃ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t in (-T)..(-3),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * I)))
noncomputable def I₇ (SmoothingF : ℝ → ℝ) (ε T X σ₁ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * (I * (∫ t in (3 : ℝ)..T,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁ + t * I)))
noncomputable def I₄ (SmoothingF : ℝ → ℝ) (ε X σ₁ σ₂ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₂..σ₁,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ - 3 * I)))
noncomputable def I₆ (SmoothingF : ℝ → ℝ) (ε X σ₁ σ₂ : ℝ) : ℂ :=
  (1 / (2 * π * I)) * ((∫ σ in σ₂..σ₁,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ + 3 * I)))
noncomputable def I₅ (SmoothingF : ℝ → ℝ) (ε X σ₂ : ℝ) : ℂ :=
  (1 / (2 * π * I)) *
    (I * (∫ t in (-3)..3, SmoothedChebyshevIntegrand SmoothingF ε X (σ₂ + t * I)))
theorem realDiff_of_complexDiff {f : ℂ → ℂ} (s : ℂ) (hf : DifferentiableAt ℂ f s) :
    ContinuousAt (fun (x : ℝ) ↦ f (s.re + x * I)) s.im := by
  apply ContinuousAt.comp _ (by fun_prop)
  convert hf.continuousAt
  simp
def LogDerivZetaIsHoloSmall (σ₂ : ℝ) : Prop :=
    HolomorphicOn (fun (s : ℂ) ↦ deriv riemannZeta s / (riemannZeta s))
    (((uIcc σ₂ 2)  ×ℂ (uIcc (-3) 3)) \ {1})
theorem dlog_riemannZeta_bdd_on_vertical_lines_explicit {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) :
  ∀(t : ℝ), ‖(-deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I))‖ ≤ ‖(deriv riemannZeta σ₀ / riemannZeta σ₀)‖ :=
  fun _ ↦ dlog_riemannZeta_bdd_on_vertical_lines_generalized _ _ _ σ₀_gt <| le_refl _
theorem dlog_riemannZeta_bdd_on_vertical_lines {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) :
    ∃ c > 0, ∀(t : ℝ), ‖deriv riemannZeta (σ₀ + t * I) / riemannZeta (σ₀ + t * I)‖ ≤ c := by
  refine ⟨1 + ‖(deriv riemannZeta σ₀ / riemannZeta σ₀)‖, (by positivity), fun t ↦ ?_⟩
  have := dlog_riemannZeta_bdd_on_vertical_lines_explicit σ₀_gt t
  rw [neg_div, norm_neg] at this
  exact le_trans this (lt_one_add _).le
theorem SmoothedChebyshevPull1_aux_integrable {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos : 0 < ε)
    (ε_lt_one : ε < 1)
    {X : ℝ} (X_gt : 3 < X)
    {σ₀ : ℝ} (σ₀_gt : 1 < σ₀) (σ₀_le_2 : σ₀ ≤ 2)
    (suppSmoothingF : support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ (x : ℝ) in Ioi 0, SmoothingF x / x = 1)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    :
    Integrable (fun (t : ℝ) ↦
      SmoothedChebyshevIntegrand SmoothingF ε X (σ₀ + (t : ℂ) * I)) volume := by
  obtain ⟨C, C_pos, hC⟩ := dlog_riemannZeta_bdd_on_vertical_lines σ₀_gt
  let c : ℝ := C * X ^ σ₀
  have : ∀ t, ‖(fun (t : ℝ) ↦ (- deriv riemannZeta (σ₀ + (t : ℂ) * I)) /
    riemannZeta (σ₀ + (t : ℂ) * I) *
    (X : ℂ) ^ (σ₀ + (t : ℂ) * I)) t‖ ≤ c := by
    intro t
    simp only [Complex.norm_mul, c]
    gcongr
    · convert! hC t using 1
      simp
    · rw [Complex.norm_cpow_eq_rpow_re_of_nonneg]
      · simp
      · linarith
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, ne_eq]
        linarith
  convert (SmoothedChebyshevDirichlet_aux_integrable ContDiffSmoothingF SmoothingFnonneg
    suppSmoothingF mass_one ε_pos ε_lt_one σ₀_gt σ₀_le_2).bdd_mul
      (c := c) ?_ (ae_of_all _ this) using 2
  · unfold SmoothedChebyshevIntegrand
    ring
  · apply Continuous.aestronglyMeasurable
    rw [← continuousOn_univ]
    intro t _
    let s := σ₀ + (t : ℂ) * I
    have s_ne_one : s ≠ 1 := by
      intro h
      have : σ₀ = 1 := by
        have := congr_arg Complex.re h
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, one_re, s] at this
        exact this
      linarith [σ₀_gt]
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · have diffζ := differentiableAt_riemannZeta s_ne_one
      apply ContinuousAt.div
      · apply ContinuousAt.neg
        have : DifferentiableAt ℂ (fun s ↦ deriv riemannZeta s) s :=
          differentiableAt_deriv_riemannZeta s_ne_one
        convert realDiff_of_complexDiff (s := σ₀ + (t : ℂ) * I) this <;> simp
      · convert realDiff_of_complexDiff (s := σ₀ + (t : ℂ) * I) diffζ <;> simp
      · apply riemannZeta_ne_zero_of_one_lt_re
        simp [σ₀_gt]
    · apply ContinuousAt.comp _ (by fun_prop)
      apply continuousAt_const_cpow
      norm_cast
      linarith
theorem SmoothedChebyshevPull1 {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos : 0 < ε)
    (ε_lt_one : ε < 1)
    (X : ℝ) (X_gt : 3 < X)
    {T : ℝ} (T_pos : 0 < T) {σ₁ : ℝ}
    (σ₁_pos : 0 < σ₁) (σ₁_lt_one : σ₁ < 1)
    (holoOn : HolomorphicOn (deriv riemannZeta / riemannZeta) ((Icc σ₁ 2) ×ℂ (Icc (-T) T) \ {1}))
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF) :
    SmoothedChebyshev SmoothingF ε X =
      I₁ SmoothingF ε X T -
      I₂ SmoothingF ε T X σ₁ +
      I₃₇ SmoothingF ε T X σ₁ +
      I₈ SmoothingF ε T X σ₁ +
      I₉ SmoothingF ε X T
      + mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) 1 * X := by
  unfold SmoothedChebyshev
  unfold VerticalIntegral'
  have X_eq_gt_one : 1 < 1 + (Real.log X)⁻¹ := by
    nth_rewrite 1 [← add_zero 1]
    bound
  have X_eq_lt_two : (1 + (Real.log X)⁻¹) < 2 := by
    rw[← one_add_one_eq_two]
    gcongr
    exact inv_lt_one_of_one_lt₀ <| logt_gt_one X_gt.le
  have X_eq_le_two : 1 + (Real.log X)⁻¹ ≤ 2 := X_eq_lt_two.le
  rw [verticalIntegral_split_three (a := -T) (b := T)]
  swap
  · exact SmoothedChebyshevPull1_aux_integrable ε_pos ε_lt_one X_gt X_eq_gt_one
      X_eq_le_two suppSmoothingF SmoothingFnonneg mass_one ContDiffSmoothingF
  · have temp : ↑(1 + (Real.log X)⁻¹) = (1 : ℂ) + ↑(Real.log X)⁻¹ := by simp
    unfold I₁
    simp only [smul_eq_mul, mul_add, temp, sub_eq_add_neg, add_assoc, add_left_cancel_iff]
    unfold I₉
    nth_rewrite 6 [add_comm]
    simp only [← add_assoc]
    rw [add_right_cancel_iff,
        ← add_right_inj (1 / (2 * ↑π * I) *
          -VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) (1 + (Real.log X)⁻¹) (-T) T),
        ← mul_add, ← sub_eq_neg_add, sub_self, mul_zero]
    unfold VIntegral I₂ I₃₇ I₈
    simp only [smul_eq_mul, temp, ← add_assoc, ← mul_neg, ← mul_add]
    let fTempRR : ℝ → ℝ → ℂ := fun x ↦ fun y ↦
      SmoothedChebyshevIntegrand SmoothingF ε X ((x : ℝ) + (y : ℝ) * I)
    let fTempC : ℂ → ℂ := fun z ↦ fTempRR z.re z.im
    have : ∫ (y : ℝ) in -T..T,
        SmoothedChebyshevIntegrand SmoothingF ε X (1 + ↑(Real.log X)⁻¹ + ↑y * I) =
        ∫ (y : ℝ) in -T..T, fTempRR (1 + (Real.log X)⁻¹) y := by
        unfold fTempRR
        simp only [temp]
    rw[this]
    have : ∫ (σ₀ : ℝ) in σ₁..1 + (Real.log X)⁻¹,
        SmoothedChebyshevIntegrand SmoothingF ε X (↑σ₀ - ↑T * I) =
        ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x (-T) := by
        unfold fTempRR
        simp only [ofReal_neg, neg_mul, sub_eq_add_neg]
    rw[this]
    have : ∫ (t : ℝ) in -T..T,
        SmoothedChebyshevIntegrand SmoothingF ε X (↑σ₁ + ↑t * I) =
        ∫ (y : ℝ) in -T..T, fTempRR σ₁ y := rfl
    rw[this]
    have : ∫ (σ₀ : ℝ) in σ₁..1 + (Real.log X)⁻¹,
        SmoothedChebyshevIntegrand SmoothingF ε X (↑σ₀ + ↑T * I) =
        ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x T := rfl
    rw[this]
    have : (((I * -∫ (y : ℝ) in -T..T, fTempRR (1 + (Real.log X)⁻¹) y) +
        -∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x (-T)) +
        I * ∫ (y : ℝ) in -T..T, fTempRR σ₁ y) +
        ∫ (x : ℝ) in σ₁..1 + (Real.log X)⁻¹, fTempRR x T =
        -(2 * ↑π * I) * RectangleIntegral' fTempC (σ₁ - T * I) (1 + ↑(Real.log X)⁻¹ + T * I) := by
        unfold RectangleIntegral' RectangleIntegral HIntegral VIntegral fTempC
        simp only [mul_neg, one_div, mul_inv_rev, inv_I, neg_mul, sub_im, ofReal_im, mul_im,
          ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_sub, ofReal_neg, add_re,
          neg_re, mul_re, sub_self, neg_zero, add_im, neg_im, zero_add, sub_re, sub_zero,
          ofReal_inv, one_re, inv_re, normSq_ofReal, div_self_mul_self', one_im, inv_im,
          zero_div, ofReal_add, ofReal_one, smul_eq_mul, neg_neg]
        ring_nf
        simp only [I_sq, neg_mul, one_mul, ne_eq, ofReal_eq_zero, pi_ne_zero, not_false_eq_true,
          mul_inv_cancel_right₀, sub_neg_eq_add, I_pow_three]
        ring_nf
    rw[this]
    field_simp
    rw[mul_comm, eq_comm, neg_add_eq_zero]
    have pInRectangleInterior :
        (Rectangle (σ₁ - ↑T * I) (1 + (Real.log X)⁻¹ + T * I) ∈ nhds 1) := by
      refine rectangle_mem_nhds_iff.mpr ?_
      refine mem_reProdIm.mpr ?_
      simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        sub_zero, ofReal_inv, add_re, one_re, inv_re, normSq_ofReal, div_self_mul_self', add_zero,
        sub_im, mul_im, zero_sub, add_im, one_im, inv_im, neg_zero, zero_div, zero_add]
      constructor
      · unfold uIoo
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        exact mem_Ioo.mpr ⟨σ₁_lt_one, (by linarith)⟩
      · unfold uIoo
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        exact mem_Ioo.mpr ⟨(by linarith), (by linarith)⟩
    apply ResidueTheoremOnRectangleWithSimplePole'
    · simp; linarith
    · simp; linarith
    · simp only [one_div]
      exact pInRectangleInterior
    · apply DifferentiableOn.mul
      · apply DifferentiableOn.mul
        · simp only [re_add_im]
          have : (fun z ↦ -deriv riemannZeta z / riemannZeta z) = -(deriv riemannZeta / riemannZeta) := by ext; simp; ring
          rw [this]
          apply DifferentiableOn.neg
          apply holoOn.mono
          apply Set.sdiff_subset_sdiff_left
          apply reProdIm_subset_iff'.mpr
          left
          simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            sub_zero, one_div, ofReal_inv, add_re, one_re, inv_re, normSq_ofReal,
            div_self_mul_self', add_zero, sub_im, mul_im, zero_sub, add_im, one_im, inv_im,
            neg_zero, zero_div, zero_add]
          constructor <;> apply uIcc_subset_Icc <;> constructor <;> linarith
        · intro s hs
          apply DifferentiableAt.differentiableWithinAt
          simp only [re_add_im]
          apply Smooth1MellinDifferentiable ContDiffSmoothingF suppSmoothingF ⟨ε_pos, ε_lt_one⟩
            SmoothingFnonneg mass_one
          have := mem_reProdIm.mp hs.1 |>.1
          simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            sub_zero, one_div, ofReal_inv, add_re, one_re, inv_re, normSq_ofReal,
            div_self_mul_self', add_zero] at this
          rw [uIcc_of_le (by linarith)] at this
          linarith [this.1]
      · intro s hs
        apply DifferentiableAt.differentiableWithinAt
        simp only [re_add_im]
        apply DifferentiableAt.const_cpow (by fun_prop)
        left
        norm_cast
        linarith
    · let U : Set ℂ := Rectangle (σ₁ - ↑T * I) (1 + (Real.log X)⁻¹ + T * I)
      let f : ℂ → ℂ := fun z ↦ -deriv riemannZeta z / riemannZeta z
      let g : ℂ → ℂ := fun z ↦ mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) z * ↑X ^ z
      unfold fTempC fTempRR SmoothedChebyshevIntegrand
      simp only [re_add_im]
      have g_holc : HolomorphicOn g U := by
        intro u uInU
        apply DifferentiableAt.differentiableWithinAt
        simp only [g]
        apply DifferentiableAt.mul
        · apply Smooth1MellinDifferentiable ContDiffSmoothingF suppSmoothingF ⟨ε_pos, ε_lt_one⟩
            SmoothingFnonneg mass_one
          simp only [ofReal_inv, U] at uInU
          unfold Rectangle at uInU
          rw[Complex.mem_reProdIm] at uInU
          have := uInU.1
          simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            sub_zero, add_re, one_re, inv_re, normSq_ofReal, div_self_mul_self', add_zero] at this
          rw [uIcc_of_le (by linarith)] at this
          linarith [this.1]
        · unfold HPow.hPow instHPow
          apply DifferentiableAt.const_cpow differentiableAt_fun_id
          left
          norm_cast
          linarith
      have f_near_p : (f - fun (z : ℂ) => 1 * (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
        simp only [one_mul, f]
        exact riemannZetaLogDerivResidueBigO
      convert ResidueMult g_holc pInRectangleInterior f_near_p using 1
      ext
      simp [f, g]
      ring
lemma interval_membership (r : ℝ) (a b : ℝ) (h1 : r ∈ Set.Icc (min a b) (max a b)) (h2 : a < b) :
    a ≤ r ∧ r ≤ b := by
  have min_eq : min a b = a := min_eq_left (le_of_lt h2)
  have max_eq : max a b = b := max_eq_right (le_of_lt h2)
  rw [min_eq, max_eq] at h1
  rw [← @mem_Icc]
  exact h1
lemma verticalIntegral_split_three_finite {s a b e σ : ℝ} {f : ℂ → ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ f (σ + t * I)) (Icc s e))
    (hab: s < a ∧ a < b ∧ b < e):
    VIntegral f σ s e =
    VIntegral f σ s a +
    VIntegral f σ a b +
    VIntegral f σ b e := by
  dsimp [VIntegral]
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at hf
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a),
    ← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b)]
  · ring
  all_goals
    apply IntervalIntegrable.mono_set hf
    apply uIcc_subset_uIcc <;> apply mem_uIcc_of_le <;> linarith
lemma verticalIntegral_split_three_finite' {s a b e σ : ℝ} {f : ℂ → ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ f (σ + t * I)) (Icc s e))
    (hab: s < a ∧ a < b ∧ b < e):
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ s e) =
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ s a) +
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ a b) +
    (1 : ℂ) / (2 * π * I) * (VIntegral f σ b e) := by
  have : (1 : ℂ) / (2 * π * I) * (VIntegral f σ s a) +
      (1 : ℂ) / (2 * π * I) * (VIntegral f σ a b) +
      (1 : ℂ) / (2 * π * I) * (VIntegral f σ b e) =
        (1 : ℂ) / (2 * π * I) * ((VIntegral f σ s a) +
    (VIntegral f σ a b) +
    (VIntegral f σ b e)) := by ring
  rw [this]
  clear this
  rw [← verticalIntegral_split_three_finite hf hab]
theorem SmoothedChebyshevPull2_aux1 {T σ₁ : ℝ} (σ₁lt : σ₁ < 1)
  (holoOn : HolomorphicOn (deriv riemannZeta / riemannZeta) (Icc σ₁ 2 ×ℂ Icc (-T) T \ {1})) :
  ContinuousOn (fun (t : ℝ) ↦ -deriv riemannZeta (σ₁ + t * I) / riemannZeta (σ₁ + t * I)) (Icc (-T) T) := by
  rw [show (fun (t : ℝ) ↦ -deriv riemannZeta (↑σ₁ + ↑t * I) / riemannZeta (↑σ₁ + ↑t * I)) =
      -(deriv riemannZeta / riemannZeta) ∘ (fun (t : ℝ) ↦ ↑σ₁ + ↑t * I) by ext; simp; ring_nf]
  apply ContinuousOn.neg
  apply holoOn.continuousOn.comp (by fun_prop)
  intro t ht
  simp only [Set.mem_sdiff, mem_singleton_iff]
  constructor
  · apply mem_reProdIm.mpr
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, left_mem_Icc, ht, and_true]
    linarith
  · intro h
    replace h := congr_arg re h
    simp at h
    linarith
theorem SmoothedChebyshevPull2 {SmoothingF : ℝ → ℝ} {ε : ℝ} (ε_pos : 0 < ε) (ε_lt_one : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (T_pos : 3 < T) {σ₁ σ₂ : ℝ}
    (σ₂_pos : 0 < σ₂) (σ₁_lt_one : σ₁ < 1)
    (σ₂_lt_σ₁ : σ₂ < σ₁)
    (holoOn : HolomorphicOn (deriv riemannZeta / riemannZeta) ((Icc σ₁ 2) ×ℂ (Icc (-T) T) \ {1}))
    (holoOn2 : HolomorphicOn (SmoothedChebyshevIntegrand SmoothingF ε X)
      (Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1}))
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1)
    (diff_SmoothingF : ContDiff ℝ 1 SmoothingF) :
    I₃₇ SmoothingF ε T X σ₁ =
      I₃ SmoothingF ε T X σ₁ -
      I₄ SmoothingF ε X σ₁ σ₂ +
      I₅ SmoothingF ε X σ₂ +
      I₆ SmoothingF ε X σ₁ σ₂ +
      I₇ SmoothingF ε T X σ₁ := by
  let z : ℂ := σ₂ - 3 * I
  let w : ℂ := σ₁ + 3 * I
  have σ₁_pos : 0 < σ₁ := by linarith
  have sub : z.Rectangle w ⊆ Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1} := by
    intro x hx
    obtain ⟨h1, h2⟩ := interval_membership x.re z.re w.re hx.1 (by simpa [z, w] using σ₂_lt_σ₁)
    obtain ⟨h3, h4⟩ := interval_membership x.im z.im w.im hx.2 (by norm_num [z, w])
    simp [z, w] at h1 h2 h3 h4
    exact ⟨⟨⟨h1, by linarith⟩, h3, h4⟩, fun h ↦ by rw [Set.mem_singleton_iff.1 h] at h2; simp at h2; linarith⟩
  have zero_over_box := HolomorphicOn.vanishesOnRectangle holoOn2 sub
  have splitting : I₃₇ SmoothingF ε T X σ₁ =
    I₃ SmoothingF ε T X σ₁ + I₅ SmoothingF ε X σ₁ + I₇ SmoothingF ε T X σ₁ := by
    unfold I₃₇ I₃ I₅ I₇
    apply verticalIntegral_split_three_finite'
    · apply ContinuousOn.integrableOn_Icc
      unfold SmoothedChebyshevIntegrand
      apply ContinuousOn.mul
      · apply ContinuousOn.mul
        · apply SmoothedChebyshevPull2_aux1 σ₁_lt_one holoOn
        · apply continuousOn_of_forall_continuousAt
          intro t t_mem
          have := Smooth1MellinDifferentiable diff_SmoothingF suppSmoothingF ⟨ε_pos, ε_lt_one⟩
            SmoothingFnonneg mass_one (s := ↑σ₁ + ↑t * I) (by simpa)
          simpa using realDiff_of_complexDiff _ this
      · apply continuousOn_of_forall_continuousAt
        intro t t_mem
        apply ContinuousAt.comp
        · refine continuousAt_const_cpow' ?_
          intro h
          have : σ₁ = 0 := by
            have h_real : (↑σ₁ + ↑t * I).re = (0 : ℂ).re := by
              rw [h]
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero, zero_re] at h_real
            exact h_real
          linarith
        ·
          apply ContinuousAt.add
          · exact continuousAt_const
          · apply ContinuousAt.mul
            · apply continuous_ofReal.continuousAt
            · exact continuousAt_const
    · refine ⟨by linarith, by linarith, by linarith⟩
  calc I₃₇ SmoothingF ε T X σ₁ =
        I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) * (0 : ℂ) := by simp
    _ = I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) *
        (RectangleIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z w) := by rw [← zero_over_box]
    _ = I₃₇ SmoothingF ε T X σ₁ - (1 / (2 * π * I)) *
        (HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re z.im
        - HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
        + VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
        - VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp [RectangleIntegral]
    _ = I₃₇ SmoothingF ε T X σ₁ -
        ((1 / (2 * π * I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re z.im
        - (1 / (2 * π * I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
        + (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
        - (1 / (2 * π * I)) *
            VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by ring
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - (1 / (2 * π * I)) * HIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re w.re w.im
    + (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
    - (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp only [one_div, mul_inv_rev, inv_I, neg_mul, HIntegral, sub_im, ofReal_im, mul_im,
        re_ofNat, I_im, mul_one, im_ofNat, I_re, mul_zero, add_zero, zero_sub, ofReal_neg,
        ofReal_ofNat, sub_re, ofReal_re, mul_re, sub_self, sub_zero, add_re, add_im, zero_add,
        sub_neg_eq_add, I₄, sub_right_inj, add_left_inj, neg_inj, mul_eq_mul_left_iff, mul_eq_zero,
        I_ne_zero, inv_eq_zero, ofReal_eq_zero, OfNat.ofNat_ne_zero, or_false, false_or, z, w]
      left
      rfl
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) w.re z.im w.im
    - (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp only [one_div, mul_inv_rev, inv_I, neg_mul, HIntegral, add_im, ofReal_im, mul_im,
        re_ofNat, I_im, mul_one, im_ofNat, I_re, mul_zero, add_zero, zero_add, ofReal_ofNat, sub_re,
        ofReal_re, mul_re, sub_self, sub_zero, add_re, sub_neg_eq_add, sub_im, zero_sub, I₆, w, z]
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - (1 / (2 * π * I)) * VIntegral (SmoothedChebyshevIntegrand SmoothingF ε X) z.re z.im w.im) := by
      simp only [one_div, mul_inv_rev, inv_I, neg_mul, VIntegral, add_re, ofReal_re, mul_re,
        re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self, add_zero, sub_im, ofReal_im,
        mul_im, zero_sub, add_im, zero_add, smul_eq_mul, sub_re, sub_zero, sub_neg_eq_add, I₅,
        w, z]
    _ = I₃₇ SmoothingF ε T X σ₁ - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - I₅ SmoothingF ε X σ₂) := by
      simp only [I₅, one_div, mul_inv_rev, inv_I, neg_mul, VIntegral, sub_re, ofReal_re, mul_re,
        re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self, sub_zero, sub_im, ofReal_im,
        mul_im, add_zero, zero_sub, add_im, zero_add, smul_eq_mul, sub_neg_eq_add, z, w]
    _ = I₃ SmoothingF ε T X σ₁
    + I₅ SmoothingF ε X σ₁
    + I₇ SmoothingF ε T X σ₁
    - (I₄ SmoothingF ε X σ₁ σ₂
    - I₆ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₁
    - I₅ SmoothingF ε X σ₂) := by
      rw [splitting]
    _ = I₃ SmoothingF ε T X σ₁
    - I₄ SmoothingF ε X σ₁ σ₂
    + I₅ SmoothingF ε X σ₂
    + I₆ SmoothingF ε X σ₁ σ₂
    + I₇ SmoothingF ε T X σ₁ := by
      ring
theorem poisson_kernel_integrable (x : ℝ) (hx : x ≠ 0) :
  MeasureTheory.Integrable (fun (t : ℝ) ↦ (‖x + t * I‖^2)⁻¹) := by
  have h1 : ∀ t : ℝ, ‖x + t * I‖^2 = x^2 + t^2 := by
    intro t
    rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  simp_rw [h1]
  apply integrable_comp_mul_left_iff _ hx |>.mp
  have : (fun t ↦ (x ^ 2 + (x * t) ^ 2) ⁻¹) = (fun t ↦ (1 / x ^ 2) * (1 + t ^ 2) ⁻¹) := by
    ext
    field_simp
  rw [this]
  apply integrable_inv_one_add_sq.const_mul
theorem ae_volume_of_contains_compl_singleton_zero
  (s : Set ℝ)
  (h : (univ : Set ℝ) \ {0} ⊆ s) :
  s ∈ (MeasureTheory.ae volume) :=
  mem_ae_iff.2 (measure_mono_null (fun _ hx ↦ Classical.byContradiction fun h0 ↦ hx (h ⟨trivial, h0⟩))
    volume_singleton)
theorem integral_evaluation (x : ℝ) (T : ℝ) (T_large : 3 < T) :
    ∫ (t : ℝ) in Iic (-T), (‖x + t * I‖ ^ 2)⁻¹ ≤ T⁻¹ := by
  have h2 : ∫ t in Iic (-T), (t ^ 2)⁻¹ = T⁻¹ := by
    rw [← integral_comp_neg_Ioi]
    conv => lhs; arg 2; ext x; rw [show ((-x) ^ 2)⁻¹ = x ^ (-2 : ℝ) by simp [zpow_ofNat]]
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
    ring_nf
    rw [rpow_neg_one]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
    (Integrable.of_integral_ne_zero (by rw [h2]; positivity))
    (ae_restrict_of_forall_mem measurableSet_Iic fun t ht ↦ ?_)).trans h2.le
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  exact inv_anti₀ (by nlinarith [mem_Iic.1 ht]) (le_add_of_nonneg_left (sq_nonneg x))
lemma IBound_aux1 (X₀ : ℝ) (X₀pos : X₀ > 0) {k : ℝ} (k_pos : 0 < k) : ∃ C ≥ 1, ∀ X ≥ X₀, Real.log X ^ k ≤ C * X := by
  have ⟨M, hM⟩ := Filter.eventually_atTop.mp (isLittleO_log_rpow_rpow_atTop k zero_lt_one).eventuallyLE
  let f := fun X ↦ Real.log X ^ k / X
  set I := Icc X₀ M with defI
  have : 0 ∉ I := notMem_Icc_of_lt X₀pos
  have f_cont : ContinuousOn f (Icc X₀ M) := by
    unfold f
    refine ContinuousOn.div₀ (ContinuousOn.rpow (continuousOn_log.mono ?_) continuousOn_const (fun _ _ ↦ Or.inr k_pos)) (continuousOn_id' _) (fun x hx h ↦ ?_)
    · simp only [subset_compl_singleton_iff, ← defI, this, not_false_eq_true]
    · rw [← defI, h] at hx
      exact this hx
  have ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn f_cont
  use max C₁ 1, le_max_right C₁ 1
  intro X hX
  have Xpos : X > 0 := lt_of_lt_of_le X₀pos hX
  by_cases hXM : X ≤ M
  · rw[← div_le_iff₀ Xpos]
    calc
      f X ≤ ‖f X‖ := le_norm_self _
      _ ≤ C₁ := hC₁ X ⟨hX, hXM⟩
      _ ≤ max C₁ 1 := le_max_left C₁ 1
  · calc
      Real.log X ^ k ≤ ‖Real.log X ^ k‖ := le_norm_self _
      _ ≤ ‖X ^ 1‖ := by exact_mod_cast hM X (by linarith[hXM])
      _ = 1 * X := by
        rw[pow_one, one_mul]
        apply norm_of_nonneg
        exact Xpos.le
      _ ≤ max C₁ 1 * X := by
        rw[mul_le_mul_iff_left₀ Xpos]
        exact le_max_right C₁ 1
def I1BoundGenProp (SmoothingF : ℝ → ℝ) : Prop := ∃ C > 0, ∀(ε : ℝ) (_ : 0 < ε)
    (_ : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (_ : 3 < T),
    ‖I₁ SmoothingF ε X T‖ ≤ C * X * Real.log X / (ε * T)
theorem I1Bound
    {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2) (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1) :
    I1BoundGenProp SmoothingF := by
  obtain ⟨M, Mpos, hM⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  obtain ⟨K, K0, hK⟩ := triv_bound_zeta
  refine ⟨(K + 1) * M * rexp 1, by positivity, fun ε hε hε1 X hX T hT ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hl : 1 < Real.log X := logt_gt_one hX.le
  have hl0 : 0 < Real.log X := by linarith
  set σ : ℝ := 1 + (Real.log X)⁻¹ with hσ
  have hσ1 : 1 < σ := by linarith [inv_pos.2 hl0]
  have hσ2 : σ ≤ 2 := by linarith [inv_lt_one_of_one_lt₀ hl]
  have hb : ∀ t : ℝ, ‖SmoothedChebyshevIntegrand SmoothingF ε X (σ + t * I)‖ ≤
      (K + 1) * M * rexp 1 * X * Real.log X / ε * (‖(σ : ℂ) + t * I‖ ^ 2)⁻¹ := by
    intro t
    have hz := hK σ t hσ1
    rw [show (σ - 1)⁻¹ = Real.log X by simp [hσ]] at hz
    have hm := hM σ (by linarith) (σ + t * I) (by simp) (by simp; linarith) ε hε hε1
    have hx : ‖(X : ℂ) ^ ((σ : ℂ) + t * I)‖ = rexp 1 * X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0, show ((σ : ℂ) + t * I).re = σ by simp, hσ,
        Real.rpow_one_add' hX0.le (by positivity), Real.rpow_inv_log hX0 (ne_of_gt (by linarith)), mul_comm]
    simp only [SmoothedChebyshevIntegrand, norm_mul, norm_div, norm_neg, hx] at hz ⊢
    calc _ ≤ ((K + 1) * Real.log X) * (M * (ε * ‖(σ : ℂ) + t * I‖ ^ 2)⁻¹) * (rexp 1 * X) := by
          gcongr
          nlinarith [mul_nonneg K0 (by linarith : (0:ℝ) ≤ Real.log X - 1)]
      _ = _ := by ring
  have hint := (SmoothedChebyshevPull1_aux_integrable hε hε1 hX hσ1 hσ2 suppSmoothingF
    SmoothingFnonneg mass_one ContDiffSmoothingF).restrict (s := Iic (-T))
  have hpk := ((poisson_kernel_integrable σ (by linarith : (0:ℝ) < σ).ne').const_mul
    ((K + 1) * M * rexp 1 * X * Real.log X / ε)).restrict (s := Iic (-T))
  have key : ‖∫ t in Iic (-T), SmoothedChebyshevIntegrand SmoothingF ε X (σ + t * I)‖ ≤
      (K + 1) * M * rexp 1 * X * Real.log X / ε * T⁻¹ :=
    (norm_integral_le_integral_norm _).trans <| (integral_mono hint.norm hpk hb).trans <| by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_evaluation σ T hT) (by positivity)
  unfold I₁
  rw [show (1 + ((Real.log X)⁻¹ : ℝ) : ℂ) = (σ : ℂ) by simp [hσ], norm_mul, norm_mul, norm_I, one_mul]
  calc _ ≤ 1 * ((K + 1) * M * rexp 1 * X * Real.log X / ε * T⁻¹) := by
        gcongr
        simp only [one_div, norm_inv, norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs,
          abs_of_pos pi_pos, norm_I, mul_one]
        exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
    _ = _ := by ring
lemma I9I1 {SmoothingF : ℝ → ℝ} {ε X T : ℝ} (Xpos : 0 < X) :
    I₉ SmoothingF ε X T = conj (I₁ SmoothingF ε X T) := by
  unfold I₉ I₁
  simp only [map_mul, map_div₀, conj_I, conj_ofReal, conj_ofNat, map_one]
  rw [neg_mul, mul_neg, ← neg_mul]
  congr
  · ring
  · rw [← integral_conj, ← integral_comp_neg_Ioi, integral_Ici_eq_integral_Ioi]
    apply setIntegral_congr_fun <| measurableSet_Ioi
    intro t ht
    simp only
    rw[← smoothedChebyshevIntegrand_conj Xpos]
    simp
def I9BoundGenProp (SmoothingF : ℝ → ℝ) : Prop := ∃ C > 0, ∀{ε : ℝ} (_ : 0 < ε)
    (_ : ε < 1)
    (X : ℝ) (_ : 3 < X)
    {T : ℝ} (_ : 3 < T),
    ‖I₉ SmoothingF ε X T‖ ≤ C * X * Real.log X / (ε * T)
theorem I9Bound
    {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2) (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFnonneg : ∀ x > 0, 0 ≤ SmoothingF x)
    (mass_one : ∫ x in Ioi 0, SmoothingF x / x = 1) :
    I9BoundGenProp SmoothingF := by
  obtain ⟨C, Cpos, bound⟩ := I1Bound suppSmoothingF ContDiffSmoothingF SmoothingFnonneg mass_one
  refine ⟨C, Cpos, ?_⟩
  intro ε εpos ε_lt_one X X_gt T T_gt
  specialize bound ε εpos ε_lt_one X X_gt T_gt
  rwa [I9I1 (by linarith), norm_conj]
lemma one_add_inv_log {X : ℝ} (X_ge : 3 ≤ X) : (1 + (Real.log X)⁻¹) < 2 := by
  rw[← one_add_one_eq_two]
  refine (add_lt_add_iff_left 1).mpr ?_
  refine inv_lt_one_of_one_lt₀ (logt_gt_one X_ge)
def I2BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀(X : ℝ) (_ : 3 < X) {ε : ℝ} (_ : 0 < ε)
    (_ : ε < 1) {T : ℝ} (_ : 3 < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₂ SmoothingF ε T X σ₁‖ ≤ C * X / (ε * T)
lemma I2GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A C₂ : ℝ} (has_bound : LogDerivZetaHasBound n₁ n₂ A C₂) (C₂pos : 0 < C₂) (A_in : A ∈ Ioc 0 (1 / 2)) :
    I2BoundGenProp n₁ SmoothingF A := by
  obtain ⟨C₁, C₁pos, Mbd⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  obtain ⟨C₃, C₃_gt, hC₃⟩ := IBound_aux1 3 (by norm_num) n₂_pos
  refine ⟨C₁ * C₂ * C₃ * rexp 1, by positivity, fun X hX ε hε hε1 T hT ↦ ?_⟩
  dsimp only
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  have hl : 1 < Real.log X := logt_gt_one hX.le
  have hL : 1 < Real.log T ^ n₁ := Real.one_lt_rpow (logt_gt_one hT.le) n₁_pos
  have ha : A / Real.log T ^ n₁ < 1 / 2 := (div_lt_iff₀ (by linarith)).2 (by nlinarith [A_in.2])
  have ha0 : 0 < A / Real.log T ^ n₁ := div_pos A_in.1 (by linarith)
  have hi : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  have hi0 : 0 < (Real.log X)⁻¹ := inv_pos.2 (by linarith)
  have hb : ∀ σ ∈ uIoc (1 - A / Real.log T ^ n₁) (1 + (Real.log X)⁻¹),
      ‖SmoothedChebyshevIntegrand SmoothingF ε X (σ - T * I)‖ ≤
      C₁ * C₂ * C₃ * rexp 1 * X / (ε * T) := by
    intro σ hσ
    rw [uIoc_of_le (by linarith)] at hσ
    have hz := has_bound σ (-T) (by rw [abs_neg, abs_of_pos hT0]; exact hT)
      (by rw [mem_Ici, abs_neg, abs_of_pos hT0]; linarith [hσ.1])
    rw [abs_neg, abs_of_pos hT0, show (σ : ℂ) + ((-T : ℝ) : ℂ) * I = σ - T * I by push_cast; ring] at hz
    replace hz := hz.trans (mul_le_mul_of_nonneg_left (hC₃ T hT.le) C₂pos.le)
    have hm := Mbd (1 - A / Real.log T ^ n₁) (by linarith) (σ - T * I) (by simp; linarith [hσ.1])
      (by simp; linarith [hσ.2]) ε hε hε1
    have hs : T ^ 2 ≤ ‖(σ : ℂ) - T * I‖ ^ 2 := by
      rw [Complex.sq_norm, show (σ : ℂ) - T * I = σ + (-T : ℝ) * I by push_cast; ring,
        Complex.normSq_add_mul_I]; nlinarith
    have hx : ‖(X : ℂ) ^ ((σ : ℂ) - T * I)‖ ≤ rexp 1 * X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]
      calc _ ≤ X ^ (1 + (Real.log X)⁻¹) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith [hσ.2])
        _ = _ := by rw [Real.rpow_one_add' hX0.le (by positivity),
            Real.rpow_inv_log hX0 (ne_of_gt (by linarith)), mul_comm]
    simp only [SmoothedChebyshevIntegrand, norm_mul, norm_div, norm_neg] at hz ⊢
    calc _ ≤ C₂ * (C₃ * T) * (C₁ * (ε * T ^ 2)⁻¹) * (rexp 1 * X) := by
          gcongr
          exact hm.trans (by gcongr)
      _ = _ := by field_simp
  have h6 : ‖1 / (2 * π * I)‖ * |1 + (Real.log X)⁻¹ - (1 - A / Real.log T ^ n₁)| ≤ 1 := by
    simp only [one_div, norm_inv, norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs,
      abs_of_pos pi_pos, norm_I, mul_one]
    rw [abs_of_pos (by linarith), inv_mul_le_iff₀ (by positivity)]
    linarith [pi_gt_three]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  unfold I₂
  rw [norm_mul]
  calc _ ≤ ‖1 / (2 * π * I)‖ * (C₁ * C₂ * C₃ * rexp 1 * X / (ε * T) *
          |1 + (Real.log X)⁻¹ - (1 - A / Real.log T ^ n₁)|) := by gcongr
    _ = ‖1 / (2 * π * I)‖ * |1 + (Real.log X)⁻¹ - (1 - A / Real.log T ^ n₁)| *
          (C₁ * C₂ * C₃ * rexp 1 * X / (ε * T)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h6
lemma I8I2 {SmoothingF : ℝ → ℝ}
    {X ε T σ₁ : ℝ} (T_gt : 3 < T) :
    I₈ SmoothingF ε X T σ₁ = -conj (I₂ SmoothingF ε X T σ₁) := by
  unfold I₂ I₈
  rw[map_mul, ← neg_mul]
  congr
  · simp[conj_ofNat]
  · rw[← intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only []
    rw[← smoothedChebyshevIntegrand_conj]
    · simp only [map_sub, conj_ofReal, map_mul, conj_I, mul_neg, sub_neg_eq_add]
    · exact lt_trans (by norm_num) T_gt
def I8BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀(X : ℝ) (_ : 3 < X) {ε : ℝ} (_: 0 < ε)
    (_ : ε < 1)
    {T : ℝ} (_ : 3 < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₈ SmoothingF ε T X σ₁‖ ≤ C * X / (ε * T)
lemma I8GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A C₂ : ℝ} (has_bound : LogDerivZetaHasBound n₁ n₂ A C₂) (C₂_pos : 0 < C₂) (A_in : A ∈ Ioc 0 (1 / 2)) :
    I8BoundGenProp n₁ SmoothingF A := by
  obtain ⟨C, hC, i2Bound⟩ := I2GenBound suppSmoothingF ContDiffSmoothingF n₁_pos n₂_pos has_bound C₂_pos A_in
  use C, hC
  intro X hX ε hε0 hε1 T hT σ₁
  let i2Bound := i2Bound X hX hε0 hε1 hT
  rw[I8I2 hX, norm_neg, norm_conj]
  exact i2Bound
lemma Real.log_le_const_mul_rpow {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.log x ≤ c * x ^ (1 / c) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / c)); rw [Real.log_rpow hx] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le; field_simp at h'
  nlinarith [Real.rpow_pos_of_pos hx (1 / c)]
lemma log_pow_over_xsq_integral_bounded :
  ∀ n : ℝ, (n_pos : 0 < n) →
    ∃ C : ℝ, 0 < C ∧ ∀ T > 3, ∫ x in Ioo 3 T, (Real.log x) ^ n / x ^ 2 < C := by
  intro n n_pos
  set c : ℝ := 2 * n with cDef
  have cpos : 0 < c := by linarith
  set g : ℝ → ℝ := fun x => c ^ n * x ^ (-(3 / 2) : ℝ) with gDef
  have g_nonneg : ∀ x ∈ Ioi (3 : ℝ), 0 ≤ g x := by
    intro x hx; simp only [mem_Ioi] at hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have gInt_nonneg : 0 ≤ ∫ x in Ioi (3 : ℝ), g x := setIntegral_nonneg measurableSet_Ioi g_nonneg
  have g_integrable : IntegrableOn g (Ioi 3) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)) _
  have g_mono : ∀ x ∈ Ioi (3 : ℝ), Real.log x ^ n / x ^ 2 ≤ g x := by
    intro x hx; simp only [mem_Ioi] at hx
    have xpos : 0 < x := by linarith
    have logxPos : 0 < Real.log x := by
      rw [Real.log_pos_iff xpos.le]
      linarith
    have logBnd := Real.rpow_le_rpow logxPos.le (Real.log_le_const_mul_rpow cpos xpos) n_pos.le
    rw [Real.mul_rpow cpos.le (Real.rpow_nonneg xpos.le _), ← Real.rpow_mul xpos.le, cDef] at logBnd
    field_simp at logBnd
    have : - ((3 : ℝ) / 2) = (1 / 2) - 2 := by norm_num
    simp only [cDef, gDef, this, Real.rpow_sub xpos, ← mul_div_assoc, rpow_ofNat]
    exact (div_le_div_iff_of_pos_right (sq_pos_iff.mpr (ne_of_gt xpos))).mpr logBnd
  refine ⟨1 + (∫ x in Ioi (3 : ℝ), g x), by linarith, fun T _ => ?_⟩
  calc
    _ ≤ ∫ (x : ℝ) in Ioo 3 T, g x := by
      refine setIntegral_mono_on (IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc
        (ContinuousOn.div (ContinuousOn.rpow_const (ContinuousOn.log (continuousOn_id' _)
        (fun x hx ↦ ?_)) ?_) (ContinuousOn.fun_pow (continuousOn_id' _) _)
        (fun x hx ↦ pow_ne_zero _ ?_))) Ioo_subset_Icc_self)
        (IntegrableOn.mono_set g_integrable Ioo_subset_Ioi_self) measurableSet_Ioo
        (fun x hx ↦ g_mono x hx.1)
      · linarith [hx.1]
      · simp only [mem_Icc, ne_eq, log_eq_zero, not_or, n_pos.le, or_true, implies_true]
      · linarith [hx.1]
    _ ≤ ∫ (x : ℝ) in Ioi 3, g x := by
      refine setIntegral_mono_set g_integrable ?_ (LE.le.eventuallyLE Ioo_subset_Ioi_self)
      exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx ↦ g_nonneg x hx)
  linarith
def I3BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀ (X : ℝ) (_ : 3 < X)
      {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
      {T : ℝ} (_ : 3 < T),
      let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
      ‖I₃ SmoothingF ε T X σ₁‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
theorem I3GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A Cζ : ℝ} (hCζ : LogDerivZetaHasBound n₁ n₂ A Cζ) (Cζpos : 0 < Cζ) (hA : A ∈ Ioc 0 (1 / 2)) :
    I3BoundGenProp n₁ SmoothingF A := by
  obtain ⟨CM, CMpos, CMhyp⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  obtain ⟨Cint, Cintpos, Cinthyp⟩ := log_pow_over_xsq_integral_bounded n₂ n₂_pos
  refine ⟨Cint * CM * Cζ, by positivity, fun X hX ε hε hε1 T hT ↦ ?_⟩
  dsimp only
  have hX0 : 0 < X := by linarith
  have hL : 1 < Real.log T ^ n₁ := Real.one_lt_rpow (logt_gt_one hT.le) n₁_pos
  have ha : A / Real.log T ^ n₁ < 1 / 2 := (div_lt_iff₀ (by linarith)).2 (by nlinarith [hA.2])
  have ha0 : 0 < A / Real.log T ^ n₁ := div_pos hA.1 (by linarith)
  have hne : ∀ x ∈ uIcc (-T) (-3), x ≠ 0 := fun x hx ↦ by
    rw [uIcc_of_le (by linarith)] at hx; exact (by linarith [hx.2] : x < 0).ne
  have cont : ContinuousOn (fun t : ℝ ↦ Real.log |t| ^ n₂ / t ^ 2) (uIcc (-T) (-3)) :=
    ((continuous_abs.continuousOn.log fun x hx ↦ abs_ne_zero.2 (hne x hx)).rpow_const
      fun _ _ ↦ Or.inr n₂_pos.le).div (continuousOn_pow 2) fun x hx ↦ pow_ne_zero 2 (hne x hx)
  have hint : ∫ t in (-T)..(-3), Real.log |t| ^ n₂ / t ^ 2 ≤ Cint := by
    rw [← intervalIntegral.integral_comp_neg]
    simp only [abs_neg, log_abs, even_two, Even.neg_pow]
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    exact (Cinthyp T hT).le
  have hb : ∀ᵐ t, t ∈ Ioc (-T) (-3) → ‖SmoothedChebyshevIntegrand SmoothingF ε X
      ((1 - A / Real.log T ^ n₁ : ℝ) + t * I)‖ ≤
      Cζ * CM * X ^ (1 - A / Real.log T ^ n₁) / ε * (Real.log |t| ^ n₂ / t ^ 2) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (-3 : ℝ))] with t h3 ht
    have ht0 : t < 0 := by linarith [ht.2]
    have h3t : 3 < |t| := by rw [abs_of_neg ht0]; linarith [lt_of_le_of_ne ht.2 h3]
    have hlt : 0 < Real.log |t| := by linarith [logt_gt_one h3t.le]
    have hz := hCζ (1 - A / Real.log T ^ n₁) t h3t (sub_le_sub_left (div_le_div_of_nonneg_left hA.1.le
      (Real.rpow_pos_of_pos hlt _) (Real.rpow_le_rpow hlt.le (Real.log_le_log (by linarith)
      (by rw [abs_of_neg ht0]; linarith [ht.1])) n₁_pos.le)) 1)
    have hm := CMhyp (1 - A / Real.log T ^ n₁) (by linarith) ((1 - A / Real.log T ^ n₁ : ℝ) + t * I)
      (by simp) (by simp; linarith) ε hε hε1
    have hs : t ^ 2 ≤ ‖((1 - A / Real.log T ^ n₁ : ℝ) : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]; nlinarith
    have hx : ‖(X : ℂ) ^ (((1 - A / Real.log T ^ n₁ : ℝ) : ℂ) + t * I)‖ =
        X ^ (1 - A / Real.log T ^ n₁) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]; simp
    have ht2 : t ≠ 0 := ht0.ne
    simp only [SmoothedChebyshevIntegrand, norm_mul, norm_div, norm_neg, hx] at hz ⊢
    calc _ ≤ Cζ * Real.log |t| ^ n₂ * (CM * (ε * t ^ 2)⁻¹) * X ^ (1 - A / Real.log T ^ n₁) := by
          gcongr
          exact hm.trans (by gcongr)
      _ = _ := by ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le (by linarith) hb
    (cont.intervalIntegrable.const_mul (Cζ * CM * X ^ (1 - A / Real.log T ^ n₁) / ε))
  rw [intervalIntegral.integral_const_mul] at hi
  unfold I₃
  rw [norm_mul, norm_mul, norm_I, one_mul]
  calc _ ≤ 1 * (Cζ * CM * X ^ (1 - A / Real.log T ^ n₁) / ε * Cint) := by
        gcongr
        · simp only [one_div, norm_inv, norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs,
            abs_of_pos pi_pos, norm_I, mul_one]
          exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
        · exact hi.trans (mul_le_mul_of_nonneg_left hint (by positivity))
    _ = _ := by
        rw [show (1 : ℝ) - A / Real.log T ^ n₁ = 1 + -A / Real.log T ^ n₁ by ring, Real.rpow_add hX0,
          Real.rpow_one]
        ring
lemma I7I3 {SmoothingF : ℝ → ℝ} {ε X T σ₁ : ℝ} (Xpos : 0 < X) :
    I₇ SmoothingF ε T X σ₁ = conj (I₃ SmoothingF ε T X σ₁) := by
  unfold I₃ I₇
  simp only [map_mul, map_div₀, conj_I, conj_ofReal, conj_ofNat, map_one]
  rw [neg_mul, mul_neg, ← neg_mul]
  congr
  · ring
  · rw [← intervalIntegral_conj, ← intervalIntegral.integral_comp_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only
    rw [← smoothedChebyshevIntegrand_conj Xpos]
    simp
def I7BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀ (X : ℝ) (_ : 3 < X)
      {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
      {T : ℝ} (_ : 3 < T),
      let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
      ‖I₇ SmoothingF ε T X σ₁‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
theorem I7GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {n₁ n₂ : ℝ} (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) {A Cζ : ℝ} (hCζ : LogDerivZetaHasBound n₁ n₂ A Cζ) (Cζpos : 0 < Cζ) (hA : A ∈ Ioc 0 (1 / 2)) :
    I7BoundGenProp n₁ SmoothingF A := by
  obtain ⟨C, Cpos, bound⟩ := I3GenBound suppSmoothingF ContDiffSmoothingF n₁_pos n₂_pos hCζ Cζpos hA
  refine ⟨C, Cpos, fun X X_gt ε εpos ε_lt_one T T_gt ↦ ?_⟩
  specialize bound X X_gt εpos ε_lt_one T_gt
  intro σ₁
  rwa [I7I3 (by linarith), norm_conj]
def I4BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A σ₂ : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 ≤ C) (Tlb : ℝ) (_ : 3 < Tlb),
    ∀ (X : ℝ) (_ : 3 < X)
    {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
    {T : ℝ} (_ : Tlb < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₄ SmoothingF ε X σ₁ σ₂‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
lemma I4GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {σ₂ : ℝ} (h_logDeriv_holo : LogDerivZetaIsHoloSmall σ₂) (hσ₂ : σ₂ ∈ Ioo 0 1)
    {n : ℝ} (n_pos : n > 0) {A : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) :
    I4BoundGenProp n SmoothingF A σ₂ := by
  obtain ⟨σ₂0, σ₂1⟩ := hσ₂
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc σ₂ 1)
    (f := fun σ : ℝ ↦ deriv riemannZeta (σ - 3 * I) / riemannZeta (σ - 3 * I)) <|
    h_logDeriv_holo.continuousOn.comp (by fun_prop) fun σ hσ ↦ ⟨⟨by
      simpa [uIcc_of_le (σ₂1.le.trans one_le_two)] using ⟨hσ.1, by linarith [hσ.2]⟩, by simp⟩,
      fun h ↦ by simpa using congr_arg im h⟩
  obtain ⟨D, Dpos, hD⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  refine ⟨|K| * D, by positivity, max 4 (rexp ((A / (1 - σ₂)) ^ n⁻¹)), by norm_num, ?_⟩
  intro X hX ε hε hε1 T hT
  dsimp only
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith [(le_max_left _ _).trans_lt hT]
  have hL : 0 < Real.log T ^ n := Real.rpow_pos_of_pos (Real.log_pos (by linarith [(le_max_left _ _).trans_lt hT])) n
  have h0 : 0 ≤ A / (1 - σ₂) := div_nonneg hA.1.le (by linarith)
  have h1 : (A / (1 - σ₂)) ^ n⁻¹ < Real.log T :=
    (Real.lt_log_iff_exp_lt hT0).2 ((le_max_right _ _).trans_lt hT)
  have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg h0 _) h1 n_pos
  rw [Real.rpow_inv_rpow h0 n_pos.ne', div_lt_iff₀ (by linarith)] at h2
  have ha0 : 0 < A / Real.log T ^ n := div_pos hA.1 hL
  have ha1 : A / Real.log T ^ n ≤ 1 - σ₂ := (div_le_iff₀ hL).2 (by linarith)
  rw [neg_div]
  generalize A / Real.log T ^ n = a at ha0 ha1 ⊢
  have hb : ∀ σ ∈ uIoc σ₂ (1 - a), ‖SmoothedChebyshevIntegrand SmoothingF ε X (σ - 3 * I)‖ ≤
      |K| * D * X * X ^ (-a) / ε := by
    intro σ hσ
    rw [uIoc_of_le (by linarith)] at hσ
    have hs : 1 ≤ ‖(σ : ℂ) - 3 * I‖ ^ 2 := by
      have := Complex.abs_im_le_norm ((σ : ℂ) - 3 * I)
      simp only [sub_im, ofReal_im, mul_im, re_ofNat, I_im, mul_one, im_ofNat, I_re, mul_zero,
        add_zero, zero_sub, abs_neg] at this
      nlinarith [abs_of_pos (by norm_num : (0:ℝ) < 3)]
    have hm := hD σ₂ σ₂0 (σ - 3 * I) (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) ε hε hε1
    have hx : ‖(X : ℂ) ^ ((σ : ℂ) - 3 * I)‖ ≤ X * X ^ (-a) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0, ← Real.rpow_one_add' hX0.le (ne_of_gt (by linarith))]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith [hσ.2])
    have hk := (hK σ ⟨hσ.1.le, by linarith [hσ.2]⟩).trans (le_abs_self K)
    simp only [SmoothedChebyshevIntegrand, norm_mul, norm_div, norm_neg] at hk ⊢
    calc _ ≤ |K| * (D * (ε * 1)⁻¹) * (X * X ^ (-a)) := by
          gcongr
          exact hm.trans (by gcongr)
      _ = _ := by field_simp
  unfold I₄
  rw [norm_mul]
  calc _ ≤ 1 * (|K| * D * X * X ^ (-a) / ε * |1 - a - σ₂|) := by
        gcongr
        · simp only [one_div, norm_inv, norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs,
            abs_of_pos pi_pos, norm_I, mul_one]
          exact inv_le_one_of_one_le₀ (by nlinarith [pi_gt_three])
        · exact intervalIntegral.norm_integral_le_of_norm_le_const hb
    _ ≤ _ := by
        rw [one_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - a - σ₂)]
        exact mul_le_of_le_one_right (by positivity) (by linarith)
lemma I6I4 {SmoothingF : ℝ → ℝ} {ε X σ₁ σ₂ : ℝ} (Xpos : 0 < X) :
    I₆ SmoothingF ε X σ₁ σ₂ = -conj (I₄ SmoothingF ε X σ₁ σ₂) := by
  unfold I₆ I₄
  simp only [map_mul, map_div₀, conj_ofReal, conj_I, map_one, conj_ofNat]
  rw [← neg_mul]
  congr
  · ring
  · rw [← intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro σ hσ
    simp only
    rw[← smoothedChebyshevIntegrand_conj Xpos]
    simp [conj_ofNat]
def I6BoundGenProp (n : ℝ) (SmoothingF : ℝ → ℝ) (A σ₂ : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 ≤ C) (Tlb : ℝ) (_ : 3 < Tlb),
    ∀ (X : ℝ) (_ : 3 < X)
    {ε : ℝ} (_ : 0 < ε) (_ : ε < 1)
    {T : ℝ} (_ : Tlb < T),
    let σ₁ : ℝ := 1 - A / (Real.log T) ^ n
    ‖I₆ SmoothingF ε X σ₁ σ₂‖ ≤ C * X * X ^ (- A / (Real.log T ^ n)) / ε
lemma I6GenBound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {σ₂ : ℝ} (h_logDeriv_holo : LogDerivZetaIsHoloSmall σ₂) (hσ₂ : σ₂ ∈ Ioo 0 1)
    {n : ℝ} (n_pos : 0 < n) {A : ℝ} (hA : A ∈ Ioc 0 (1 / 2)) :
    I6BoundGenProp n SmoothingF A σ₂ := by
  obtain ⟨C, Cpos, Tlb, Tlb_gt, bound⟩ := I4GenBound suppSmoothingF ContDiffSmoothingF h_logDeriv_holo hσ₂ n_pos hA
  refine ⟨C, Cpos, Tlb, Tlb_gt, fun X X_gt ε εpos ε_lt_one T T_gt ↦ ?_⟩
  specialize bound X X_gt εpos ε_lt_one T_gt
  intro σ₁
  rwa [I6I4 (by linarith), norm_neg, norm_conj]
def I5BoundGenProp (SmoothingF : ℝ → ℝ) (σ₂ : ℝ) : Prop := ∃ (C : ℝ) (_ : 0 < C),
    ∀ (X : ℝ) (_ : 3 < X) {ε : ℝ} (_ : 0 < ε) (_ : ε < 1),
    ‖I₅ SmoothingF ε X σ₂‖ ≤ C * X ^ σ₂ / ε
lemma I5Bound {SmoothingF : ℝ → ℝ}
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (ContDiffSmoothingF : ContDiff ℝ 1 SmoothingF)
    {σ₂ : ℝ} (h_logDeriv_holo : LogDerivZetaIsHoloSmall σ₂) (hσ₂ : σ₂ ∈ Ioo 0 1) :
    I5BoundGenProp SmoothingF σ₂ := by
  obtain ⟨σ₂0, σ₂1⟩ := hσ₂
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-3 : ℝ) 3)
    (f := fun t : ℝ ↦ deriv riemannZeta (σ₂ + t * I) / riemannZeta (σ₂ + t * I)) <|
    h_logDeriv_holo.continuousOn.comp (by fun_prop) fun t ht ↦ ⟨⟨by simp, by
      rw [uIcc_of_le (by norm_num)]; simpa using ht⟩, fun h ↦ by simp [Complex.ext_iff] at h; linarith [h.1]⟩
  obtain ⟨D, Dpos, hD⟩ := MellinOfSmooth1b ContDiffSmoothingF suppSmoothingF
  refine ⟨(|K| + 1) * D / σ₂ ^ 2, by positivity, fun X hX ε hε hε1 ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hb : ∀ t ∈ uIoc (-3 : ℝ) 3, ‖SmoothedChebyshevIntegrand SmoothingF ε X (σ₂ + t * I)‖ ≤
      (|K| + 1) * D / σ₂ ^ 2 * X ^ σ₂ / ε := by
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    have hs : σ₂ ^ 2 ≤ ‖(σ₂ : ℂ) + t * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]; nlinarith [sq_nonneg t]
    have hm := hD σ₂ σ₂0 (σ₂ + t * I) (by simp) (by simp; linarith) ε hε hε1
    have hx : ‖(X : ℂ) ^ ((σ₂ : ℂ) + t * I)‖ ≤ X ^ σ₂ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]; simp
    have hk := (hK t ⟨ht.1.le, ht.2⟩).trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
    simp only [SmoothedChebyshevIntegrand, norm_mul, norm_div, norm_neg] at hk ⊢
    calc _ ≤ (|K| + 1) * (D * (ε * σ₂ ^ 2)⁻¹) * X ^ σ₂ := by
          gcongr
          exact hm.trans (by gcongr)
      _ = _ := by ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show |(3 : ℝ) - -3| = 6 by norm_num] at hi
  have h6 : ‖1 / (2 * π * I)‖ * 6 ≤ 1 := by
    simp only [one_div, norm_inv, norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs,
      abs_of_pos pi_pos, norm_I, mul_one]
    rw [inv_mul_le_iff₀ (by positivity)]; linarith [pi_gt_three]
  unfold I₅
  rw [norm_mul, norm_mul, norm_I, one_mul]
  calc _ ≤ ‖1 / (2 * π * I)‖ * ((|K| + 1) * D / σ₂ ^ 2 * X ^ σ₂ / ε * 6) := by gcongr
    _ = ‖1 / (2 * π * I)‖ * 6 * ((|K| + 1) * D / σ₂ ^ 2 * X ^ σ₂ / ε) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h6
def LogDerivZetaBoundedAndHoloGenProp (n₁ n₂ : ℝ) : Prop := ∃ A C : ℝ, 0 < C ∧ A ∈ Ioc 0 (1 / 2) ∧ LogDerivZetaHasBound n₁ n₂ A C
    ∧ ∀ (T : ℝ) (_ : 3 ≤ T),
    HolomorphicOn (fun (s : ℂ) ↦ deriv riemannZeta s / (riemannZeta s))
    (( (Icc ((1 : ℝ) - A / Real.log T ^ n₁) 2)  ×ℂ (Icc (-T) T) ) \ {1})
lemma LogDerivZetaBoundedAndHoloGen {n₁ n₂ : ℝ}
  (LogDerivZetaBndUnif : LogDerivZetaBndUnifGenProp n₁ n₂)
  (LogDerivZetaHolcLargeT : LogDerivZetaHolcLargeTGenProp n₁) :
  LogDerivZetaBoundedAndHoloGenProp n₁ n₂ := by
  obtain ⟨A₁, A₁_in, C, C_pos, zeta_bnd⟩ := LogDerivZetaBndUnif
  obtain ⟨A₂, A₂_in, holo⟩ := LogDerivZetaHolcLargeT
  refine ⟨min A₁ A₂, C, C_pos, ?_, ?_, ?_⟩
  · exact ⟨lt_min A₁_in.1 A₂_in.1, le_trans (min_le_left _ _) A₁_in.2⟩
  · intro σ T hT hσ
    apply zeta_bnd _ _ hT
    apply mem_Ici.mpr (le_trans _ hσ)
    gcongr
    · bound
    · apply min_le_left
  · intro T hT
    apply (holo _ hT).mono
    intro s hs
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_reProdIm] at hs ⊢
    refine ⟨?_, hs.2⟩
    refine ⟨?_, hs.1.2⟩
    refine ⟨?_, hs.1.1.2⟩
    apply le_trans _ hs.1.1.1
    gcongr
    · bound
    · apply min_le_right
lemma LogDerivZetaBoundedAndHolo99 : LogDerivZetaBoundedAndHoloGenProp 9 9 := by
  exact LogDerivZetaBoundedAndHoloGen LogDerivZetaBndUnif99 LogDerivZetaHolcLargeT9
lemma MellinOfSmooth1cExplicit {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧
    ∀ ε ∈ Ioo 0 ε₀, ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 - 1‖ ≤ c * ε := by
  have := MellinOfSmooth1c diffν suppν mass_one
  rw [Asymptotics.isBigO_iff'] at this
  rcases this with ⟨c, cpos, hc⟩
  unfold Filter.Eventually at hc
  rw [mem_nhdsGT_iff_exists_Ioo_subset] at hc
  rcases hc with ⟨ε₀, ε₀pos, h⟩
  refine ⟨ε₀, c, ε₀pos, cpos, fun ε hε ↦ ?_⟩
  specialize h hε
  rw [mem_ofPred_eq, id_eq, norm_of_nonneg hε.1.le] at h
  exact h
open Filter Topology
lemma x_ε_to_inf (c : ℝ) {B : ℝ} (B_le : B < 1) : Tendsto
    (fun x ↦ x * Real.exp (-c * (Real.log x) ^ B)) atTop atTop := by
  have coeff_to_zero {B : ℝ} (B_le : B < 1) :
      Tendsto (fun x ↦ Real.log x ^ (B - 1)) atTop (𝓝 0) := by
    have B_minus_1_neg : B - 1 < 0 := by linarith
    rw [← Real.zero_rpow (ne_of_lt B_minus_1_neg),
      zero_rpow (ne_of_lt B_minus_1_neg)]
    have one_minus_B_pos : 0 < 1 - B := by linarith
    rw [show B - 1 = -(1 - B) by ring]
    have : ∀ᶠ (x : ℝ) in atTop, Real.log x ^ (-(1 - B)) = (Real.log x ^ ((1 - B)))⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      apply Real.rpow_neg
      exact Real.log_nonneg hx
    rw [tendsto_congr' this]
    apply tendsto_inv_atTop_zero.comp
    apply (tendsto_rpow_atTop one_minus_B_pos).comp
    exact tendsto_log_atTop
  have log_sub_log_pow_inf (c : ℝ) {B : ℝ} (B_le : B < 1) :
      Tendsto (fun (x : ℝ) ↦ Real.log x - c * Real.log x ^ B) atTop atTop := by
    have factor_form : ∀ x > 1, Real.log x - c * Real.log x ^ B =
        Real.log x * (1 - c * Real.log x ^ (B - 1)) := by
      intro x hx
      ring_nf
      congr! 1
      rw [mul_assoc, mul_comm (Real.log x), mul_assoc]
      congr! 1
      have log_pos : 0 < Real.log x := Real.log_pos hx
      rw [(by simp : Real.log x ^ (-1 + B) * Real.log x =
        Real.log x ^ (-1 + B) * (Real.log x) ^ (1 : ℝ))]
      rw [← Real.rpow_add log_pos]
      ring_nf
    have coeff_to_one : Tendsto (fun x ↦ 1 - c * Real.log x ^ (B - 1)) atTop (𝓝 1) := by
      specialize coeff_to_zero B_le
      apply Tendsto.const_mul c at coeff_to_zero
      convert (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℝ))).sub coeff_to_zero
      ring
    have eventually_factored : ∀ᶠ x in atTop, Real.log x - c * Real.log x ^ B =
    Real.log x * (1 - c * Real.log x ^ (B - 1)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact factor_form x hx
    rw [tendsto_congr' eventually_factored]
    apply Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) tendsto_log_atTop  coeff_to_one
  have x_εx_eq (c B : ℝ) : ∀ᶠ (x : ℝ) in atTop, x * rexp (-c * Real.log x ^ B) =
        rexp (Real.log x - c * Real.log x ^ B) := by
    filter_upwards [eventually_gt_atTop 0] with x hx_pos
    conv =>
      enter [1, 1]
      rw [(Real.exp_log hx_pos).symm]
    rw [← Real.exp_add]
    ring_nf
  rw [tendsto_congr' (x_εx_eq c B)]
  exact tendsto_exp_atTop.comp (log_sub_log_pow_inf c B_le)
lemma GenStrengthPNT {n₁ n₂ : ℝ}
  (LogDerivZetaBoundedAndHolo : LogDerivZetaBoundedAndHoloGenProp n₁ n₂)
  (n₁_pos : 0 < n₁) (n₂_pos : 0 < n₂) : ∃ c > 0,
  (ψ - id) =O[atTop]
    fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / (1 + n₁))) := by
  have ⟨ν, ContDiffν, ν_nonneg', ν_supp, ν_massOne'⟩ := SmoothExistence
  have ContDiff1ν : ContDiff ℝ 1 ν := by exact ContDiffν.of_le (by simp)
  have ν_nonneg : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have ν_massOne : ∫ x in Ioi 0, ν x / x = 1 := by rwa [← integral_Ici_eq_integral_Ioi]
  obtain ⟨A, C_bnd, C_bnd_pos, A_in_Ioc, zeta_bnd, holo1⟩ := LogDerivZetaBoundedAndHolo
  obtain ⟨σ₂, σ₂InIoo, holo2⟩ := LogDerivZetaHolcSmallT'
  obtain ⟨c_close, c_close_pos, h_close⟩ := SmoothedChebyshevClose ContDiff1ν ν_supp ν_nonneg ν_massOne
  obtain ⟨ε_main, C_main, ε_main_pos, C_main_pos, h_main⟩  := MellinOfSmooth1cExplicit ContDiff1ν ν_supp ν_massOne
  obtain ⟨c₁, c₁pos, hc₁⟩ := I1Bound ν_supp ContDiff1ν ν_nonneg ν_massOne
  obtain ⟨c₂, c₂pos, hc₂⟩ := I2GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₃, c₃pos, hc₃⟩ := I3GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₅, c₅pos, hc₅⟩ := I5Bound ν_supp ContDiff1ν holo2  σ₂InIoo
  obtain ⟨c₇, c₇pos, hc₇⟩ := I7GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₈, c₈pos, hc₈⟩ := I8GenBound ν_supp ContDiff1ν n₁_pos n₂_pos zeta_bnd C_bnd_pos A_in_Ioc
  obtain ⟨c₉, c₉pos, hc₉⟩ := I9Bound ν_supp ContDiff1ν ν_nonneg ν_massOne
  obtain ⟨c₄, c₄pos, Tlb₄, Tlb₄bnd, hc₄⟩ := I4GenBound ν_supp ContDiff1ν holo2 σ₂InIoo n₁_pos A_in_Ioc
  obtain ⟨c₆, c₆pos, Tlb₆, Tlb₆bnd, hc₆⟩ := I6GenBound ν_supp ContDiff1ν holo2 σ₂InIoo n₁_pos A_in_Ioc
  let C' := c_close + C_main
  let C'' := c₁ + c₂ + c₈ + c₉
  let C''' := c₃ + c₄ + c₆ + c₇
  have hA0 := A_in_Ioc.1
  let c : ℝ := A ^ ((1 : ℝ) / (1 + n₁)) / 4
  have cpos : 0 < c := by simp only [c]; positivity
  refine ⟨c, cpos, ?_⟩
  rw [Asymptotics.isBigO_iff]
  let C : ℝ := C' + C'' + C''' + c₅
  refine ⟨C, ?_⟩
  let c_εx : ℝ := A ^ ((1 : ℝ) / (1 + n₁)) / 2
  have c_εx_pos : 0 < c_εx := by simp only [c_εx]; positivity
  let c_Tx : ℝ := A ^ ((1 : ℝ) / (1 + n₁))
  have c_Tx_pos : 0 < c_Tx := by simp only [c_Tx]; positivity
  let εx := (fun x ↦ Real.exp (-c_εx * (Real.log x) ^ ((1 : ℝ) / (1 + n₁))))
  let Tx := (fun x ↦ Real.exp (c_Tx * (Real.log x) ^ ((1 : ℝ) / (1 + n₁))))
  have one_div_succ_n₁_pos : 0 < (1 : ℝ) / (1 + n₁) := by
    simp only [one_div, inv_pos]
    linarith
  have one_div_succ_n₁_lt_one : (1 : ℝ) / (1 + n₁) < 1 := by
    rw [one_div, inv_lt_one₀ (one_div_pos.mp one_div_succ_n₁_pos)]
    norm_num [n₁_pos]
  have Tx_to_inf : Tendsto Tx atTop atTop := by
    unfold Tx
    apply tendsto_exp_atTop.comp
    apply Tendsto.pos_mul_atTop c_Tx_pos tendsto_const_nhds
    exact (tendsto_rpow_atTop one_div_succ_n₁_pos).comp Real.tendsto_log_atTop
  have ex_to_zero : Tendsto εx atTop (𝓝 0) := by
    unfold εx
    apply Real.tendsto_exp_atBot.comp
    have this (x) : -c_εx * Real.log x ^ ((1 : ℝ) / (1 + n₁)) = -(c_εx * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
      ring
    simp_rw [this]
    rw [tendsto_neg_atBot_iff]
    apply Tendsto.const_mul_atTop c_εx_pos
    exact (tendsto_rpow_atTop one_div_succ_n₁_pos).comp tendsto_log_atTop
  have eventually_εx_lt_one : ∀ᶠ (x : ℝ) in atTop, εx x < 1 := by
    apply (tendsto_order.mp ex_to_zero).2
    norm_num
  have eventually_2_lt : ∀ᶠ (x : ℝ) in atTop, 2 < x * εx x := by
    have := x_ε_to_inf c_εx one_div_succ_n₁_lt_one
    exact this.eventually_gt_atTop 2
  have eventually_T_gt_3 : ∀ᶠ (x : ℝ) in atTop, 3 < Tx x := by
    exact Tx_to_inf.eventually_gt_atTop 3
  have eventually_T_gt_Tlb₄ : ∀ᶠ (x : ℝ) in atTop, Tlb₄ < Tx x := by
    exact Tx_to_inf.eventually_gt_atTop _
  have eventually_T_gt_Tlb₆ : ∀ᶠ (x : ℝ) in atTop, Tlb₆ < Tx x := by
    exact Tx_to_inf.eventually_gt_atTop _
  have eventually_σ₂_lt_σ₁ : ∀ᶠ (x : ℝ) in atTop, σ₂ < 1 - A / (Real.log (Tx x)) ^ n₁ := by
    apply (tendsto_order.mp ?_).1
    · exact σ₂InIoo.2
    have := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop n₁_pos).comp
      (tendsto_log_atTop.comp Tx_to_inf))
    have := Tendsto.const_mul (b := A) this
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub this using 2
    · simp only [comp_apply, div_eq_mul_inv]
    · simp
  have eventually_ε_lt_ε_main : ∀ᶠ (x : ℝ) in atTop, εx x < ε_main := by
    apply (tendsto_order.mp ex_to_zero).2
    assumption
  have event_logX_ge : ∀ᶠ (x : ℝ) in atTop, 1 ≤ Real.log x := by
    apply Real.tendsto_log_atTop.eventually_ge_atTop
  have event_1_aux_1 {const1 const2 : ℝ} (const1pos : 0 < const1) (const2pos : 0 < const2) :
    ∀ᶠ (x : ℝ) in atTop,
    rexp (-const1 * Real.log x ^ const2) * Real.log x ≤
    rexp 0 := by
      have := ((isLittleO_log_rpow_atTop const2pos).bound const1pos)
      have : ∀ᶠ (x : ℝ) in atTop, Real.log (Real.log x) ≤
          const1 * (Real.log x) ^ const2 := by
        have := tendsto_log_atTop.eventually this
        filter_upwards [this, eventually_gt_atTop 10] with x hx x_gt
        convert hx using 1
        · rw [Real.norm_of_nonneg]
          exact Real.log_nonneg (logt_gt_one (by linarith)).le
        · congr! 1
          rw [Real.norm_of_nonneg]
          apply Real.rpow_nonneg
          apply Real.log_nonneg
          linarith
      have loglogx :  ∀ᶠ (x : ℝ) in atTop,
          Real.log x = rexp (Real.log (Real.log x)) := by
        filter_upwards [eventually_gt_atTop 3] with x hx
        rw [Real.exp_log]
        apply Real.log_pos
        linarith
      filter_upwards [loglogx, this] with x loglogx hx
      conv =>
        enter [1, 2]
        rw [loglogx]
      rw [← Real.exp_add]
      apply Real.exp_monotone
      grw [hx]
      simp
  have event_1_aux {const1 const1' const2 : ℝ} (const1bnds : const1' < const1)
    (const2pos : 0 < const2) :
    ∀ᶠ (x : ℝ) in atTop,
    rexp (-const1 * Real.log x ^ const2) * Real.log x ≤
    rexp (-const1' * Real.log x ^ const2) := by
      have : 0 < const1 - const1' := by linarith
      filter_upwards [event_1_aux_1 this const2pos] with x hx
      have : rexp (-const1 * Real.log x ^ const2) * Real.log x
        = rexp (-(const1') * Real.log x ^ const2)
          * rexp (-(const1 - const1') * Real.log x ^ const2) * Real.log x := by
          congr! 1
          rw [← Real.exp_add]
          congr! 1
          ring
      rw [this,
        mul_assoc]
      grw [hx]
      simp
  have event_1 : ∀ᶠ (x : ℝ) in atTop, C' * (εx x) * x * Real.log x ≤
      C' * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold c εx c_εx
    have const1bnd : (A ^ ((1 : ℝ) / (1 + n₁)) / 4) < (A ^ ((1 : ℝ) / (1 + n₁)) / 2) := by
        linarith
    have this (x) :
      C' * rexp (-(A ^ ((1 : ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) * x * Real.log x =
      C' * x * (rexp (-(A ^ ((1 : ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) * Real.log x) := by ring
    simp_rw [this]
    filter_upwards [event_1_aux const1bnd one_div_succ_n₁_pos, eventually_gt_atTop 3] with x x_bnd x_gt
    grw [x_bnd]
  have event_2 : ∀ᶠ (x : ℝ) in atTop, C'' * x * Real.log x / (εx x * Tx x) ≤
      C'' * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold c εx c_εx Tx c_Tx
    set const2 : ℝ := 1 / (1 + n₁)
    have const2bnd : 0 < const2 := one_div_succ_n₁_pos
    set const1 := (A ^ const2 / 2)
    set const1' := (A ^ const2 / 4)
    have this (x) : -(-const1 * Real.log x ^ const2 + A ^ const2 * Real.log x ^ const2) =
      -(A ^ const2 - const1) * Real.log x ^ const2 := by ring
    simp_rw [← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, this]
    have const1bnd : const1' < (A ^ const2 - const1) := by
      unfold const1' const1
      linarith
    filter_upwards [event_1_aux const1bnd const2bnd, eventually_gt_atTop 3] with x x_bnd x_gt
    rw [mul_assoc]
    conv =>
      enter [1, 2]
      rw [mul_comm]
    grw [x_bnd]
  have event_3_aux {const1 const1' const2 : ℝ} (const2_eq : const2 = 1 / (1 + n₁))
    (const1_eq : const1 = (A ^ const2 / 2)) (const1'_eq : const1' = (A ^ const2 / 4)) :
    ∀ᶠ (x : ℝ) in atTop,
      x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ (n₁ : ℝ)) *
      rexp (-(-const1 * Real.log x ^ const2)) ≤
      rexp (-const1' * Real.log x ^ const2) := by
    have : ∀ᶠ (x : ℝ) in atTop, x = rexp (Real.log x) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.exp_log hx]
    filter_upwards [this, eventually_gt_atTop 3] with x hx x_gt_3
    have logxpos : 0 < Real.log x := by apply Real.log_pos; linarith
    conv =>
      enter [1, 1, 1]
      rw [hx]
    rw [← Real.exp_mul, Real.log_exp, Real.mul_rpow]
    · have {y : ℝ} (ypos : 0 < y) : y / (y ^ const2) ^ (n₁ : ℝ) = y ^ const2 := by
        rw [← Real.rpow_mul ypos.le,
          div_eq_mul_inv]
        rw [← Real.rpow_neg ypos.le]
        conv =>
          enter [1, 1]
          rw [← Real.rpow_one y]
        rw [← Real.rpow_add ypos, const2_eq]
        field_simp
        ring_nf
      rw [div_mul_eq_div_div, neg_div, this (A_in_Ioc.1), mul_div]
      conv =>
        enter [1, 1, 1, 1]
        rw [mul_comm]
      rw [← mul_div, this (y := Real.log x) logxpos, ← Real.exp_add]
      apply Real.exp_monotone
      have : -A ^ const2 * Real.log x ^ const2 + -(-const1 * Real.log x ^ const2)
       = (-(A ^ const2 - const1) * Real.log x ^ const2) := by ring
      rw [this]
      gcongr
      rw [const1'_eq, const1_eq]
      have : 0 ≤ A ^ const2 := by
        apply Real.rpow_nonneg A_in_Ioc.1.le
      linarith
    · rw [const2_eq]
      positivity
    · apply Real.rpow_nonneg
      apply Real.log_nonneg
      linarith
  have event_3 : ∀ᶠ (x : ℝ) in atTop, C''' * x * x ^ (-A / Real.log (Tx x) ^ n₁) / (εx x) ≤
      C''' * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold c Tx c_Tx εx c_εx
    set const2 : ℝ := 1 / (1 + n₁) with const2eq
    set const1 := (A ^ const2 / 2) with const1eq
    set const1' := (A ^ const2 / 4) with const1'eq
    conv =>
      enter [1, x, 1]
      rw [div_eq_mul_inv, ← Real.exp_neg]
    filter_upwards [event_3_aux const2eq const1eq const1'eq,
      eventually_gt_atTop 3] with x x_bnd x_gt
    have this (x) : C''' * x * x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ n₁)
        * rexp (-(-const1 * Real.log x ^ const2))
      = C''' * x * (x ^ (-A / Real.log (rexp (A ^ const2 * Real.log x ^ const2)) ^ (n₁ : ℝ))
        * rexp (-(-const1 * Real.log x ^ const2))) := by
      ring
    rw [this]
    grw [x_bnd]
  have event_4_aux4 {pow2 : ℝ} (pow2_neg : pow2 < 0) {c : ℝ} (cpos : 0 < c) (c' : ℝ) :
      Tendsto (fun x ↦ c' * Real.log x ^ pow2) atTop (𝓝 0) := by
    rw [← mul_zero c']
    apply Tendsto.const_mul
    have := tendsto_rpow_neg_atTop (y := -pow2) (by linarith)
    rw [neg_neg] at this
    apply this.comp
    exact Real.tendsto_log_atTop
  have event_4_aux3 {pow2 : ℝ} (pow2_neg : pow2 < 0) {c : ℝ} (cpos : 0 < c) (c' : ℝ) :
      ∀ᶠ (x : ℝ) in atTop, c' * (Real.log x) ^ pow2 < c := by
    apply (event_4_aux4 pow2_neg cpos c').eventually_lt_const
    exact cpos
  have event_4_aux2 {c1 : ℝ} (c1pos : 0 < c1) (c2 : ℝ) {pow1 : ℝ} (pow1_lt : pow1 < 1) :
      ∀ᶠ (x : ℝ) in atTop, 0 ≤ Real.log x * (c1 - c2 * (Real.log x) ^ (pow1 - 1)) := by
    filter_upwards [eventually_gt_atTop 3 , event_4_aux3 (by linarith : pow1 - 1 < 0)
      (by linarith : 0 < c1 / 2) c2] with x x_gt hx
    have : 0 ≤ Real.log x := by
      apply Real.log_nonneg
      linarith
    apply mul_nonneg this
    linarith
  have event_4_aux1 {const1 : ℝ} (const1_lt : const1 < 1) (const2 const3 : ℝ)
      {pow1 : ℝ} (pow1_lt : pow1 < 1) : ∀ᶠ (x : ℝ) in atTop,
      const1 * Real.log x + const2 * Real.log x ^ pow1
        ≤ Real.log x - const3 * Real.log x ^ pow1 := by
    filter_upwards [event_4_aux2 (by linarith : 0 < 1 - const1) (const2 + const3) pow1_lt,
      eventually_gt_atTop 3] with x hx x_gt
    have :
      Real.log x - const3 * Real.log x ^ pow1 - (const1 * Real.log x + const2 * Real.log x ^ pow1)
      = (1 - const1) * Real.log x - (const2 + const3) * Real.log x ^ pow1 := by ring
    rw [← sub_nonneg, this]
    convert hx using 1
    ring_nf
    congr! 1
    · have : Real.log x * const2 * Real.log x ^ (-1 + pow1)
          = const2 * Real.log x ^ pow1 := by
        rw [mul_assoc, mul_comm, mul_assoc]
        congr! 1
        conv =>
          enter [1, 2]
          rw [← Real.rpow_one (Real.log x)]
        rw [← Real.rpow_add (Real.log_pos (by linarith))]
        ring_nf
      rw [this]
    have : Real.log x * const3 * Real.log x ^ (-1 + pow1)
        = const3 * Real.log x ^ pow1 := by
      rw [mul_assoc, mul_comm, mul_assoc]
      congr! 1
      conv =>
        enter [1, 2]
        rw [← Real.rpow_one (Real.log x)]
      rw [← Real.rpow_add (Real.log_pos (by linarith))]
      ring_nf
    rw [this]
  have event_4_aux : ∀ᶠ (x : ℝ) in atTop,
      c₅ * rexp (σ₂ * Real.log x + (A ^ ((1 : ℝ) / (1 + n₁)) / 2) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) ≤
      c₅ * rexp (Real.log x - (A ^ ((1 : ℝ) / (1 + n₁)) / 4) * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    filter_upwards [eventually_gt_atTop 3, event_4_aux1 σ₂InIoo.2 (A ^ ((1 : ℝ) / (1 + n₁)) / 2)
      (A ^ ((1 : ℝ) / (1 + n₁)) / 4) one_div_succ_n₁_lt_one] with x x_gt hx
    rw [mul_le_mul_iff_right₀ c₅pos]
    apply Real.exp_monotone
    convert hx
  have event_4 : ∀ᶠ (x : ℝ) in atTop, c₅ * x ^ σ₂ / (εx x) ≤
      c₅ * x * rexp (-c * Real.log x ^ ((1 : ℝ) / (1 + n₁))) := by
    unfold εx c_εx c
    filter_upwards [event_4_aux, eventually_gt_atTop 0] with x hx xpos
    convert hx using 1
    · rw [← mul_div]
      congr! 1
      rw [div_eq_mul_inv, ← Real.exp_neg]
      conv =>
        enter [1, 1, 1]
        rw [← Real.exp_log xpos]
      rw [← exp_mul, ← Real.exp_add]
      ring_nf
    · rw [mul_assoc]
      congr! 1
      conv =>
        enter [1, 1]
        rw [← Real.exp_log xpos]
      rw [← Real.exp_add]
      ring_nf
  filter_upwards [eventually_gt_atTop 3, eventually_εx_lt_one, eventually_2_lt,
    eventually_T_gt_3, eventually_T_gt_Tlb₄, eventually_T_gt_Tlb₆,
      eventually_σ₂_lt_σ₁, eventually_ε_lt_ε_main, event_logX_ge, event_1, event_2,
      event_3, event_4] with X X_gt_3 ε_lt_one ε_X T_gt_3 T_gt_Tlb₄ T_gt_Tlb₆
      σ₂_lt_σ₁ ε_lt_ε_main logX_ge event_1 event_2 event_3 event_4
  clear eventually_εx_lt_one eventually_2_lt eventually_T_gt_3 eventually_T_gt_Tlb₄
    eventually_T_gt_Tlb₆ eventually_σ₂_lt_σ₁ eventually_ε_lt_ε_main event_logX_ge
  let ε : ℝ := εx X
  have ε_pos : 0 < ε := by positivity
  specialize h_close X X_gt_3 ε ε_pos ε_lt_one ε_X
  let ψ_ε_of_X := SmoothedChebyshev ν ε X
  let T : ℝ := Tx X
  specialize holo1 T T_gt_3.le
  let σ₁ : ℝ := 1 - A / (Real.log T) ^ n₁
  have σ₁pos : 0 < σ₁ := by calc
    1 - A / (Real.log T) ^ n₁ >= 1 - (1/2) / 1 ^ n₁ := by
      gcongr
      · exact A_in_Ioc.2
      · exact (logt_gt_one T_gt_3.le).le
    _ > 0 := by norm_num
  have σ₁_lt_one : σ₁ < 1 := by
    apply sub_lt_self
    apply div_pos A_in_Ioc.1
    bound
  rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at holo2
  have holo2a : HolomorphicOn (SmoothedChebyshevIntegrand ν ε X)
      (Icc σ₂ 2 ×ℂ Icc (-3) 3 \ {1}) := by
    apply DifferentiableOn.mul
    · apply DifferentiableOn.mul
      · rw [(by ext; ring : (fun s ↦ -deriv riemannZeta s / riemannZeta s) = (fun s ↦ -(deriv riemannZeta s / riemannZeta s)))]
        apply DifferentiableOn.neg holo2
      · intro s hs
        apply DifferentiableAt.differentiableWithinAt
        apply Smooth1MellinDifferentiable ContDiff1ν ν_supp ⟨ε_pos, ε_lt_one⟩ ν_nonneg ν_massOne
        linarith [mem_reProdIm.mp hs.1 |>.1.1, σ₂InIoo.1]
    · intro s hs
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.const_cpow (by fun_prop)
      left
      norm_cast
      linarith
  have ψ_ε_diff : ‖ψ_ε_of_X - mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X‖ ≤ ‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖
    + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖ + ‖I₅ ν ε X σ₂‖ + ‖I₆ ν ε X σ₁ σ₂‖ + ‖I₇ ν ε T X σ₁‖
    + ‖I₈ ν ε T X σ₁‖ + ‖I₉ ν ε X T‖ := by
    unfold ψ_ε_of_X
    rw [SmoothedChebyshevPull1 ε_pos ε_lt_one X X_gt_3 (T := T) (by linarith)
      σ₁pos σ₁_lt_one holo1 ν_supp ν_nonneg ν_massOne ContDiff1ν]
    rw [SmoothedChebyshevPull2 ε_pos ε_lt_one X X_gt_3 (T := T) (by linarith)
      σ₂InIoo.1 σ₁_lt_one σ₂_lt_σ₁ holo1 holo2a ν_supp ν_nonneg ν_massOne ContDiff1ν]
    ring_nf
    iterate 5
      apply le_trans (by apply norm_add_le)
      gcongr
    rw [(by ring : I₁ ν ε X T - I₂ ν ε T X σ₁ + I₃ ν ε T X σ₁ - I₄ ν ε X σ₁ σ₂ = (I₁ ν ε X T - I₂ ν ε T X σ₁) + (I₃ ν ε T X σ₁ - I₄ ν ε X σ₁ σ₂))]
    apply le_trans (by apply norm_add_le)
    rw [(by ring : ‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖ + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖ =
      (‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖) + (‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖))]
    gcongr <;> apply le_trans (by apply norm_sub_le) <;> rfl
  specialize h_main ε ⟨ε_pos, ε_lt_ε_main⟩
  have main : ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖ ≤ C_main * ε * X := by
    nth_rewrite 2 [← one_mul X]
    push_cast
    rw [← sub_mul, norm_mul]
    gcongr
    rw [norm_real, norm_of_nonneg (by linarith)]
  specialize hc₁ ε ε_pos ε_lt_one X X_gt_3 T_gt_3
  specialize hc₂ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₃ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₅ X X_gt_3 ε_pos ε_lt_one
  specialize hc₇ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₈ X X_gt_3 ε_pos ε_lt_one T_gt_3
  specialize hc₉ ε_pos ε_lt_one X X_gt_3 T_gt_3
  specialize hc₄ X X_gt_3 ε_pos ε_lt_one T_gt_Tlb₄
  specialize hc₆ X X_gt_3 ε_pos ε_lt_one T_gt_Tlb₆
  clear ν_nonneg ν_massOne ContDiff1ν ν_supp holo2
  have C'bnd : c_close * ε * X * Real.log X + C_main * ε * X ≤ C' * ε * X * Real.log X := by
    have : C_main * ε * X * 1 ≤ C_main * ε * X * Real.log X := by
      gcongr
    linarith
  have C''bnd : c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T) + c₈ * X / (ε * T)
    + c₉ * X * Real.log X / (ε * T) ≤ C'' * X * Real.log X / (ε * T) := by
    unfold C''
    rw [(by ring : (c₁ + c₂ + c₈ + c₉) * X * Real.log X / (ε * T)
      = c₁ * X * Real.log X / (ε * T) + c₂ * X * Real.log X / (ε * T)
        + c₈ * X * Real.log X / (ε * T) + c₉ * X * Real.log X / (ε * T))]
    have : c₂ * X / (ε * T) * 1 ≤ c₂ * X / (ε * T) * Real.log X := by
      gcongr
    have : c₂ * X / (ε * T) ≤ c₂ * X * Real.log X / (ε * T) := by
      ring_nf at this ⊢
      linarith
    grw [this]
    have : c₈ * X / (ε * T) * 1 ≤ c₈ * X / (ε * T) * Real.log X := by
      gcongr
    have : c₈ * X / (ε * T) ≤ c₈ * X * Real.log X / (ε * T) := by
      ring_nf at this ⊢
      linarith
    grw [this]
  have C'''bnd : c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                    + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  ≤ C''' * X * X ^ (-A / Real.log T ^ n₁) / ε := by
    apply le_of_eq
    ring
  calc
    _         = ‖(ψ X - ψ_ε_of_X) + (ψ_ε_of_X - X)‖ := by ring_nf; norm_cast
    _         ≤ ‖ψ X - ψ_ε_of_X‖ + ‖ψ_ε_of_X - X‖ := norm_add_le _ _
    _         = ‖ψ X - ψ_ε_of_X‖ + ‖(ψ_ε_of_X - mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X)
                  + (mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X)‖ := by ring_nf
    _         ≤ ‖ψ X - ψ_ε_of_X‖ + ‖ψ_ε_of_X - mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X‖
                  + ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖ := by
                    rw [add_assoc]
                    gcongr
                    apply norm_add_le
    _         = ‖ψ X - ψ_ε_of_X‖ + ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖
                  + ‖ψ_ε_of_X - mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X‖ := by ring
    _         ≤ ‖ψ X - ψ_ε_of_X‖ + ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - X‖
                  + (‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖ + ‖I₃ ν ε T X σ₁‖ + ‖I₄ ν ε X σ₁ σ₂‖
                  + ‖I₅ ν ε X σ₂‖ + ‖I₆ ν ε X σ₁ σ₂‖ + ‖I₇ ν ε T X σ₁‖ + ‖I₈ ν ε T X σ₁‖
                  + ‖I₉ ν ε X T‖) := by gcongr
    _         ≤ c_close * ε * X * Real.log X + C_main * ε * X
                  + (c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T)
                  + c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                  + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₈ * X / (ε * T)
                  + c₉ * X * Real.log X / (ε * T)) := by
      gcongr
      convert! h_close using 1
      rw [← norm_neg]
      congr
      ring
    _         =  (c_close * ε * X * Real.log X + C_main * ε * X)
                  + ((c₁ * X * Real.log X / (ε * T) + c₂ * X / (ε * T)
                  + c₈ * X / (ε * T)
                  + c₉ * X * Real.log X / (ε * T))
                  + (c₃ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₄ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₆ * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₇ * X * X ^ (-A / Real.log T ^ n₁) / ε)
                  + c₅ * X ^ σ₂ / ε
                  ) := by ring
    _         ≤ C' * ε * X * Real.log X
                  + (C'' * X * Real.log X / (ε * T)
                  + C''' * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                  ) := by
      gcongr
    _        = C' * ε * X * Real.log X
                  + C'' * X * Real.log X / (ε * T)
                  + C''' * X * X ^ (-A / Real.log T ^ n₁) / ε
                  + c₅ * X ^ σ₂ / ε
                    := by ring
    _        ≤ C' * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                  + C'' * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                  + C''' * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                  + c₅ * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                    := by
      gcongr
    _        = C * X * rexp (-c * Real.log X ^ ((1 : ℝ) / (1 + n₁)))
                    := by ring
    _        = _ := by
      rw [Real.norm_of_nonneg]
      · rw [← mul_assoc]
      · positivity
theorem MediumPNT : ∃ c > 0,
    (ψ - id) =O[atTop]
      fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  have := GenStrengthPNT LogDerivZetaBoundedAndHolo99 (by linarith) (by linarith); ring_nf at this
  simpa only [gt_iff_lt, one_div, neg_mul] using this
theorem PNTPort.MediumPNT : ∃ c > 0, (ψ - id) =O[atTop] fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := _root_.MediumPNT
end PNT_MediumPNT

/- Convert the quantitative prime number theorem to a bound for theta. -/
noncomputable section
open Filter Asymptotics MeasureTheory Finset Real
open scoped Topology Classical
namespace PrimeSumAsymptotic

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos402.erdos_402.variants.szegedy_zaharescu_weak.R1.H1.R1.H2.lean#L5435-L5447 (via LTS Wiki)
private theorem exists_mediumPsi_error
    (pnt : ∃ c : ℝ, 0 < c ∧ (Chebyshev.psi - id) =O[atTop]
      fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
      |Chebyshev.psi x - x| ≤
        C * (x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) := by
  obtain ⟨c, hc, hO⟩ := pnt
  obtain ⟨C, hC⟩ := hO.bound
  refine ⟨c, |C|, hc, abs_nonneg C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 0] with x hxO hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg] at hxO
  · exact hxO.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos402.erdos_402.variants.szegedy_zaharescu_weak.R1.H1.R1.H2.lean#L5452-L5473 (via LTS Wiki)
private lemma tendsto_log_pow_mul_mediumDecay (c : ℝ) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ Real.log x ^ k *
      Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) atTop (nhds 0) := by
  have ht : Tendsto (fun x : ℝ ↦ Real.log x ^ ((1 : ℝ) / 10))
      atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)).comp
      Real.tendsto_log_atTop
  have hdecay :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      ((10 * k : ℕ) : ℝ) c hc).comp ht
  apply hdecay.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  change (Real.log x ^ ((1 : ℝ) / 10)) ^ ((10 * k : ℕ) : ℝ) *
      Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) =
    Real.log x ^ k * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))
  congr 1
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hlog]
  congr 1
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos402.erdos_402.variants.szegedy_zaharescu_weak.R1.H1.R1.H2.lean#L5477-L5509 (via LTS Wiki)
theorem logarithmic_error
    (pnt : ∃ c : ℝ, 0 < c ∧ (Chebyshev.psi - id) =O[atTop]
      fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ x : ℝ in atTop,
      |Chebyshev.psi x - x| ≤ δ * x / Real.log x ^ k := by
  obtain ⟨c, C, hc, hC, hpsi⟩ := exists_mediumPsi_error pnt
  have hlim := (tendsto_log_pow_mul_mediumDecay c hc k).const_mul C
  have hlim' : Tendsto (fun x : ℝ ↦ C * (Real.log x ^ k *
      Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)))) atTop (nhds 0) := by
    simpa using hlim
  have hsmall : ∀ᶠ x : ℝ in atTop,
      C * (Real.log x ^ k *
        Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) < δ :=
    (Filter.Eventually.and
      (NormedAddGroup.tendsto_nhds_zero.mp hlim' δ hδ)
      (eventually_ge_atTop 1)).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg] at hx
      · exact hx.1
      · exact mul_nonneg hC (mul_nonneg (pow_nonneg (Real.log_nonneg hx.2) k)
          (Real.exp_pos _).le)
  filter_upwards [hpsi, hsmall, eventually_gt_atTop 1] with x hxpsi hxsmall hx
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 1).trans hx.le
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hlogpow : 0 < Real.log x ^ k := pow_pos hlog k
  apply hxpsi.trans
  apply (le_div_iff₀ hlogpow).2
  calc
    C * (x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) *
        Real.log x ^ k =
        x * (C * (Real.log x ^ k *
          Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)))) := by ring
    _ ≤ x * δ := mul_le_mul_of_nonneg_left hxsmall.le hx0
    _ = δ * x := by ring

theorem sqrt_log_four :
    ∀ᶠ x : ℝ in atTop, 2 * log x ^ 4 ≤ √x := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  have hx0 : 0 ≤ x := by linarith
  have hh : log x ^ 4 ≤ 1 / 2 * √x := by
    rw [Real.sqrt_eq_rpow]
    norm_num [Real.norm_eq_abs, abs_of_nonneg, Real.rpow_nonneg hx0, Real.log_nonneg hx1] at hx
    exact hx
  linarith

theorem theta_rate (pnt : ∃ c : ℝ, 0 < c ∧ (Chebyshev.psi - id) =O[atTop]
      fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ 2 * (x / log x ^ 3) := by
  filter_upwards [logarithmic_error pnt 3 (show (0 : ℝ) < 1 by norm_num),
    sqrt_log_four, eventually_gt_atTop 1] with x hp hx hx1
  rw [one_mul] at hp
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx1
  have he : Chebyshev.psi x - Chebyshev.theta x ≤ x / log x ^ 3 := by
    refine (Chebyshev.psi_sub_theta_le hx1.le).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = √x * (2 * log x ^ 4) := by ring
      _ ≤ √x * √x := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := Real.mul_self_sqrt hx0.le
  have ht := Chebyshev.theta_le_psi x
  rw [abs_le] at hp ⊢
  constructor <;> linarith

theorem cube_mono {t x : ℝ} (ht : 0 < t) (htl : 3 ≤ log t) (htx : t ≤ x) :
    t / log t ^ 3 ≤ x / log x ^ 3 := by
  have hx := ht.trans_le htx
  have hlog := Real.log_le_log ht htx
  have ht0 : 0 < log t := by linarith
  have hx0 := ht0.trans_le hlog
  have h := Real.log_le_sub_one_of_pos (show 0 < log x / log t by positivity)
  rw [Real.log_div hx0.ne' ht0.ne'] at h
  have ha : (log (log x) - log (log t) + 1) * log t ≤ log x :=
    (le_div_iff₀ ht0).mp (by linarith)
  have hb := mul_nonneg (sub_nonneg.mpr (Real.log_le_log ht0 hlog)) (sub_nonneg.mpr htl)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_div ht.ne' (by positivity), Real.log_div hx.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  norm_num
  nlinarith
end PrimeSumAsymptotic
end

/- Abel summation for the identity weight on the primes with a second order primitive. -/
noncomputable section
open Filter Asymptotics MeasureTheory Finset Real
open scoped Topology Classical
namespace PrimeSumAsymptotic

def factor (t : ℝ) := t / log t

def df (t : ℝ) := (log t - 1) / log t ^ 2

def primitive (t : ℝ) := t ^ 2 / (2 * log t) - t ^ 2 / (4 * log t ^ 2)

def dp (t : ℝ) := df t * t + t / (2 * log t ^ 3)

def approxSum (t : ℝ) := t ^ 2 / (2 * log t) + t ^ 2 / (4 * log t ^ 2)

def coeff (k : ℕ) : ℝ := if k.Prime then log k else 0

def partialSum (n : ℕ) := ∑ k ∈ Icc 0 n, factor k * coeff k

theorem theta_sum (t : ℝ) : Chebyshev.theta t = ∑ k ∈ Icc 0 ⌊t⌋₊, coeff k := by
  rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
  rfl

theorem partialSum_eq (n : ℕ) : partialSum n = ∑ p ∈ n.primesLE, (p : ℝ) := by
  rw [Nat.primesLE_eq_filter_Icc_zero, sum_filter, partialSum]
  refine sum_congr rfl ?_
  intro p _
  by_cases hp : p.Prime
  · have hl := log_pos (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
    simp [factor, coeff, hp, hl.ne']
  · simp [coeff, hp]

theorem sum_discrepancy (n : ℕ) :
    |(∑ p ∈ n.primesBelow, (p : ℝ)) - partialSum n| ≤ (n : ℝ) := by
  rw [partialSum_eq, Nat.primesLE, Nat.primesBelow_succ]
  by_cases hp : n.Prime
  · have hn : n ∉ n.primesBelow := Nat.notMem_primesBelow n
    rw [if_pos hp, sum_insert hn]
    rw [show (∑ p ∈ n.primesBelow, (p : ℝ)) - (n + ∑ p ∈ n.primesBelow, (p : ℝ)) =
      -(n : ℝ) by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  · simp [hp]

theorem hasDeriv_factor {t : ℝ} (ht : 1 < t) : HasDerivAt factor (df t) t := by
  have ht0 : 0 < t := by linarith
  have hl := Real.log_pos ht
  have h := (hasDerivAt_id' t).div (Real.hasDerivAt_log ht0.ne') hl.ne'
  convert h using 1 <;> try rfl
  unfold df
  simp [ht0.ne']

theorem hasDeriv_primitive {t : ℝ} (ht : 1 < t) : HasDerivAt primitive (dp t) t := by
  have ht0 : 0 < t := by linarith
  have hl := Real.log_pos ht
  have hu := (hasDerivAt_id' t).pow 2
  have hv := Real.hasDerivAt_log ht0.ne'
  have h₁ := hu.div (hv.const_mul 2) (show 2 * log t ≠ 0 by positivity)
  have h₂ := hu.div ((hv.pow 2).const_mul 4) (show 4 * log t ^ 2 ≠ 0 by positivity)
  convert h₁.sub h₂ using 1 <;> try rfl
  unfold dp df
  norm_num
  field_simp
  ring

theorem val_approx {x : ℝ} (hx : 1 < x) :
    factor x * x - primitive x = approxSum x := by
  have := (Real.log_pos hx).ne'
  unfold factor primitive approxSum
  field_simp
  ring

theorem df_integrable {a b : ℝ} (ha : 1 < a) :
    IntegrableOn (deriv factor) (Set.Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  have hc : ContinuousOn df (Set.Icc a b) := by
    intro t ht
    have ht1 := ha.trans_le ht.1
    have ht0 : 0 < t := by linarith
    have hlog : log t ^ 2 ≠ 0 := pow_ne_zero _ (Real.log_pos ht1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold df
    fun_prop (disch := positivity)
  exact hc.congr (fun t ht => (hasDeriv_factor (ha.trans_le ht.1)).deriv)

theorem dp_integrable {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable dp volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have ht1 := ha.trans_le ht.1
  have ht0 : 0 < t := by linarith
  have hl := Real.log_pos ht1
  apply ContinuousAt.continuousWithinAt
  unfold dp df
  fun_prop (disch := positivity)

theorem abel {a b : ℕ} (ha : 1 < (a : ℝ)) (hab : a ≤ b) :
    partialSum b - partialSum a =
      factor b * Chebyshev.theta b - factor a * Chebyshev.theta a -
      ∫ t in (a : ℝ)..b, deriv factor t * Chebyshev.theta t := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hsub : Icc 0 a ⊆ Icc 0 b := Icc_subset_Icc_right hab
  have hsd : Icc 0 b \ Icc 0 a = Ioc a b := by ext; simp; omega
  unfold partialSum
  rw [← sum_sdiff_eq_sub hsub, hsd, sum_mul_eq_sub_sub_integral_mul' coeff hab
    (fun t ht => (hasDeriv_factor (ha.trans_le ht.1)).differentiableAt) (df_integrable ha),
    intervalIntegral.integral_of_le hab']
  simp only [theta_sum, Nat.floor_natCast]

theorem integral_difference {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, deriv factor t * Chebyshev.theta t - dp t) =
      (∫ t in a..b, deriv factor t * Chebyshev.theta t) - (primitive b - primitive a) := by
  have hθ : IntervalIntegrable (fun t => deriv factor t * Chebyshev.theta t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    simp only [theta_sum]
    exact integrableOn_mul_sum_Icc coeff (by linarith) (df_integrable ha)
  have hdp := dp_integrable ha hab
  rw [intervalIntegral.integral_sub hθ hdp, intervalIntegral.integral_eq_sub_of_hasDerivAt _ hdp]
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  exact hasDeriv_primitive (ha.trans_le ht.1)
end PrimeSumAsymptotic
end

/- Explicit error bound in the two leading terms of the prime sum. -/
noncomputable section
open Filter Asymptotics MeasureTheory Finset Real
open scoped Topology Classical
namespace PrimeSumAsymptotic

theorem integrand_estimate {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hrate : ∀ t : ℝ, a ≤ t → 3 ≤ log t ∧
      |Chebyshev.theta t - t| ≤ 2 * (t / log t ^ 3)) :
    |∫ t in a..b, deriv factor t * Chebyshev.theta t - dp t| ≤ 3 * (b ^ 2 / log b ^ 3) := by
  have hbl : 0 < log b := log_pos (ha.trans_le hab)
  have hb : 0 < b := by linarith
  have h : ∀ t ∈ Set.uIoc a b, ‖deriv factor t * Chebyshev.theta t - dp t‖ ≤
      3 * (b / log b ^ 3) := by
    rw [Set.uIoc_of_le hab]
    intro t ht
    have ht1 := ha.trans ht.1
    have ht0 : 0 < t := by linarith
    have hlog := Real.log_pos ht1
    obtain ⟨hl, he⟩ := hrate t ht.1.le
    have hd : |df t| ≤ 1 := by
      rw [df, abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg _)),
        div_le_iff₀ (by positivity)]
      nlinarith
    have hs := cube_mono ht0 hl ht.2
    rw [Real.norm_eq_abs, (hasDeriv_factor ht1).deriv,
      show df t * Chebyshev.theta t - dp t =
        df t * (Chebyshev.theta t - t) - t / (2 * log t ^ 3) by unfold dp; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (show 0 < t / (2 * log t ^ 3) by positivity)]
    have hcore := mul_le_mul hd he (abs_nonneg _) (by norm_num)
    rw [show t / (2 * log t ^ 3) = (t / log t ^ 3) / 2 by ring]
    linarith [show 0 ≤ t / log t ^ 3 by positivity]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hi
  refine hi.trans ?_
  calc
    _ ≤ 3 * (b / log b ^ 3) * b := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

theorem endpoint_estimate {x : ℝ} (hx : 1 < x) (hl : 3 ≤ log x)
    (he : |Chebyshev.theta x - x| ≤ 2 * (x / log x ^ 3)) :
    |factor x * (Chebyshev.theta x - x)| ≤ 2 * (x ^ 2 / log x ^ 3) := by
  have hl0 := log_pos hx
  have hx0 : 0 < x := by linarith
  have hf : |factor x| ≤ x := by
    unfold factor
    rw [abs_of_pos (by positivity)]
    exact div_le_self hx0.le (by linarith)
  rw [abs_mul]
  exact (mul_le_mul hf he (abs_nonneg _) hx0.le).trans (by ring_nf; exact le_rfl)

theorem eventual_cost : ∀ᶠ x : ℝ in atTop, x ≤ x ^ 2 / log x ^ 3 := by
  filter_upwards [sqrt_log_four, eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with x hx hx2 hlog
  have hx0 : 0 < x := by linarith
  have hlog' : 0 < log x := by linarith
  have hs : log x ^ 3 ≤ x := calc
    _ ≤ log x ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ √x := by linarith [show 0 ≤ Real.log x ^ 4 by positivity]
    _ ≤ _ := by nlinarith [Real.sq_sqrt hx0.le]
  rw [le_div_iff₀ (by positivity), pow_two]
  exact mul_le_mul_of_nonneg_left hs hx0.le

theorem sum_estimate (pnt : ∃ c : ℝ, 0 < c ∧ (Chebyshev.psi - id) =O[atTop]
      fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) :
    ∀ᶠ n : ℕ in atTop, |(∑ p ∈ n.primesBelow, (p : ℝ)) - approxSum n| ≤
      7 * ((n : ℝ) ^ 2 / log n ^ 3) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
    (theta_rate pnt))
  obtain ⟨a, ha'⟩ := exists_nat_gt (max t₀ 1)
  obtain ⟨ha₀, ha⟩ := max_lt_iff.mp ha'
  have hr : ∀ t : ℝ, a ≤ t → 3 ≤ log t ∧
      |Chebyshev.theta t - t| ≤ 2 * (t / log t ^ 3) :=
    fun t ht => ht₀ t (ha₀.le.trans ht)
  let K := partialSum a - factor a * Chebyshev.theta a + primitive a
  have htop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop a, htop.eventually_ge_atTop |K|,
    htop.eventually eventual_cost] with n han hK hcost
  have hb : (a : ℝ) ≤ n := by exact_mod_cast han
  have hn := ha.trans_le hb
  let I := ∫ t in (a : ℝ)..n, deriv factor t * Chebyshev.theta t - dp t
  have hI : |I| ≤ 3 * ((n : ℝ) ^ 2 / log n ^ 3) := integrand_estimate ha hb hr
  have hB := endpoint_estimate hn (hr n hb).1 (hr n hb).2
  have he : partialSum n - approxSum n = factor n * (Chebyshev.theta n - n) + K - I := by
    unfold K I
    rw [integral_difference ha hb, ← val_approx hn]
    linear_combination abel ha han
  have hD := sum_discrepancy n
  rw [abs_le] at hD hK hI hB ⊢
  constructor <;> linarith
end PrimeSumAsymptotic
end

/- Inverting the asymptotic expansion with uniform control of the error. -/
noncomputable section
open Filter Asymptotics MeasureTheory Finset Real
open scoped Topology Classical
namespace PrimeSumAsymptotic

theorem scalar_inverse {u L s : ℝ} (hu : 0 < u) (hl : 8 ≤ L)
    (hs : |s - u * (L ^ 2 / 2 + L / 4)| ≤ 7 * u) :
    |u * L ^ 3 / s - (2 * L - 1)| * L ≤ 60 := by
  have hl0 : 0 < L := by linarith
  have hlo : u * L ^ 2 / 4 ≤ s := by
    have hh : L ^ 2 / 4 ≤ L ^ 2 / 2 + L / 4 - 7 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh hu.le, (abs_le.mp hs).1]
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hlo
  have he : |u * L ^ 3 - (2 * L - 1) * s| ≤ 15 * u * L := by
    have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * L - 1 by linarith)
    rw [← abs_of_nonneg (show 0 ≤ 2 * L - 1 by linarith), ← abs_mul] at hmul
    rw [abs_of_nonneg (show 0 ≤ 2 * L - 1 by linarith), abs_le] at hmul
    rw [abs_le]
    constructor <;> linarith [mul_pos hu hl0]
  rw [div_sub' hs0.ne', mul_comm s (2 * L - 1), abs_div, abs_of_pos hs0, div_mul_eq_mul_div, div_le_iff₀ hs0]
  linarith [mul_le_mul_of_nonneg_right he hl0.le]

theorem inverse_estimate {x s : ℝ} (hx : 0 < x) (hl : 8 ≤ log x)
    (hs : |s - approxSum x| ≤ 7 * (x ^ 2 / log x ^ 3)) :
    |x ^ 2 / s - (2 * log x - 1)| * log x ≤ 60 := by
  have hl0 : 0 < log x := by linarith
  have he : approxSum x = (x ^ 2 / log x ^ 3) * (log x ^ 2 / 2 + log x / 4) := by
    unfold approxSum
    field_simp
  rw [he] at hs
  have h := scalar_inverse (by positivity : 0 < x ^ 2 / log x ^ 3) hl hs
  rwa [div_mul_cancel₀ _ (by positivity : log x ^ 3 ≠ 0)] at h

theorem prime_sum_ratio (pnt : ∃ c : ℝ, 0 < c ∧ (Chebyshev.psi - id) =O[atTop]
      fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |(n : ℝ) ^ 2 / (∑ p ∈ n.primesBelow, (p : ℝ)) - (2 * Real.log n - 1)| * Real.log n ≤ C := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨60, by norm_num, ?_⟩
  filter_upwards [sum_estimate pnt, htop.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp htop).eventually_ge_atTop 8] with n hn hn0 hl
  exact inverse_estimate hn0 hl hn
end PrimeSumAsymptotic
end

/- A Selberg sieve bound for primes in a finite arithmetic progression. -/
section

open scoped Classical

open Finset

namespace HilbertDB.BrunTitchmarsh

variable {ι : Type*} [DecidableEq ι]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L999-L999 (via LTS Wiki)
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1002-L1003 (via LTS Wiki)
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1007-L1008 (via LTS Wiki)
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1011-L1045 (via LTS Wiki)
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L78-L79 (via LTS Wiki)
omit [DecidableEq ι] in
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L81-L83 (via LTS Wiki)
omit [DecidableEq ι] in
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun _ hp => hFun_pos hg0 hg1 (hS hp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1059-L1064 (via LTS Wiki)
omit [DecidableEq ι] in
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L93-L102 (via LTS Wiki)
theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1078-L1115 (via LTS Wiki)
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L144-L168 (via LTS Wiki)
theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (_h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1144-L1187 (via LTS Wiki)
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w]
    ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1190-L1245 (via LTS Wiki)
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L274-L281 (via LTS Wiki)
theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1264-L1328 (via LTS Wiki)
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L361-L372 (via LTS Wiki)
theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1349-L1377 (via LTS Wiki)
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L407-L433 (via LTS Wiki)
theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L435-L467 (via LTS Wiki)
theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1444-L1475 (via LTS Wiki)
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, 0 < q := fun q hq => hS q (mem_insert_of_mem hq)
    have hSc' : (S : Set ℕ).Pairwise Nat.Coprime := hSc.mono (by simp)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => hS' q hq
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      hSc (by simp) (by simp [hq]) (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp, ← ih hS' hSc']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1478-L1478 (via LTS Wiki)
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1481-L1482 (via LTS Wiki)
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1486-L1504 (via LTS Wiki)
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => hS p hp
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS hSc
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1511-L1554 (via LTS Wiki)
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast hQ p hp)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast hQ p hp
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp))
      (hQc.mono (by exact_mod_cast hSQ)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L583-L584 (via LTS Wiki)
theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun _ hS => mem_powerset.mp (mem_filter.mp hS).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L586-L591 (via LTS Wiki)
theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => hQ p (hS.1 hp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L593-L594 (via LTS Wiki)
theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1570-L1581 (via LTS Wiki)
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T := by
  have key : ∀ {S T : Finset ℕ}, S ⊆ Q → T ⊆ Q → ∏ p ∈ S, p = ∏ p ∈ T, p → S ⊆ T := by
    intro S T hS hT h p hp
    by_contra hpT
    have hdvd : p ∣ ∏ q ∈ T, q := h ▸ dvd_prod_of_mem (fun i : ℕ => i) hp
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      hQc (hS hp) (hT hq) (fun e => hpT (e ▸ hq))
    have := Nat.Coprime.eq_one_of_dvd hcop hdvd
    have := hQ2 p (hS hp)
    omega
  exact Subset.antisymm (key hS hT h) (key hT hS h.symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L610-L620 (via LTS Wiki)
theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      exact prod_injOn hQ2 hQc hS.1 hT.1 h)
  simpa using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1598-L1635 (via LTS Wiki)
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have hQ : ∀ p ∈ Q, 0 < p := fun p hp => by have := hQ2 p hp; omega
  have key := selberg_residue N Q hQ hQc C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => hQ p (h₁'.1 (mem_inter.mp hp).1))
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ2 hQc z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1638-L1641 (via LTS Wiki)
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L672-L676 (via LTS Wiki)
theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold hFun
  apply div_nonneg (by positivity)
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1652-L1657 (via LTS Wiki)
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have := geom_sum_Ico_le_of_lt_one (m := 1) (n := K) (x := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  simpa [hFun] using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1661-L1713 (via LTS Wiki)
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  set F := (Ico 1 z).filter (fun m => m.primeFactors = S)
  set φ : ℕ → ((a : ℕ) → a ∈ S → ℕ) := fun m => fun p _ => m.factorization p
  have hF : ∀ m ∈ F, m ≠ 0 ∧ m < z ∧ m.primeFactors = S := by
    intro m hm
    simp only [F, mem_filter, mem_Ico] at hm
    exact ⟨by omega, hm.1.2, hm.2⟩
  have hinj : Set.InjOn φ F := by
    intro m hm m' hm' h
    obtain ⟨h0, -, hpf⟩ := hF m hm
    obtain ⟨h0', -, hpf'⟩ := hF m' hm'
    refine Nat.eq_of_factorization_eq h0 h0' fun p => ?_
    by_cases hp : p ∈ S
    · exact congrFun (congrFun h p) hp
    · have a : p ∉ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
      have b : p ∉ m'.factorization.support := by rw [Nat.support_factorization, hpf']; exact hp
      rw [Finsupp.notMem_support_iff.mp a, Finsupp.notMem_support_iff.mp b]
  have himg : F.image φ ⊆ S.pi (fun _ => Ico 1 z) := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
    obtain ⟨h0, hz, hpf⟩ := hF m hm
    rw [mem_pi]
    intro p hp
    simp only [φ, mem_Ico]
    have hp' : p ∈ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp'),
      (Nat.factorization_lt p h0).trans hz⟩
  have hterm : ∀ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) = 1 / (m : ℝ) := by
    intro m hm
    obtain ⟨h0, -, hpf⟩ := hF m hm
    simp only [φ]
    rw [prod_attach S (fun p => (1 / (p : ℝ)) ^ m.factorization p)]
    have e : (m : ℝ) = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
      rw [hpf]; push_cast; rfl
    rw [e]; simp only [div_pow, one_pow]; rw [prod_div_distrib, prod_const_one]
  have hnn : ∀ f ∈ S.pi (fun _ => Ico 1 z),
      0 ≤ ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) := fun f _ =>
    prod_nonneg fun x _ => by positivity
  calc ∑ m ∈ F, 1 / (m : ℝ)
      = ∑ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) :=
        (sum_congr rfl hterm).symm
    _ = ∑ f ∈ F.image φ, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        (sum_image (f := fun f => ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2)) hinj).symm
    _ ≤ ∑ f ∈ S.pi (fun _ => Ico 1 z), ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        sum_le_sum_of_subset_of_nonneg himg fun f hf _ => hnn f hf
    _ = ∏ p ∈ S, ∑ k ∈ Ico 1 z, (1 / (p : ℝ)) ^ k :=
        (prod_sum S (fun _ => Ico 1 z) (fun p k => (1 / (p : ℝ)) ^ k)).symm
    _ ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p :=
        prod_le_prod (fun p _ => sum_nonneg fun k _ => by positivity)
          (fun p hp => geom_le_hFun (hS p hp).two_le z)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1718-L1735 (via LTS Wiki)
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) := by
  have hmaps : ∀ m ∈ Ico 1 z, m.primeFactors ∈ levelFamily Q z := by
    intro m hm
    rw [mem_Ico] at hm
    have h0 : m ≠ 0 := by omega
    simp only [levelFamily, mem_filter, mem_powerset]
    refine ⟨fun p hp => ?_, ?_⟩
    · have hpp := Nat.prime_of_mem_primeFactors hp
      exact hQz p hpp (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        hm.2)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)) hm.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold selbergG
  refine sum_le_sum fun S hS => ?_
  have hSQ : S ⊆ Q := mem_powerset.mp (mem_filter.mp hS).1
  exact sum_fiber_le_prod S (fun p hp => hQ p (hSQ hp)) z

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1738-L1745 (via LTS Wiki)
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, z = n + 1 := ⟨z - 1, by omega⟩
  have h := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : Ico 1 (n + 1) = Icc 1 n := by ext; simp [mem_Ico, mem_Icc]
  rw [e]; simpa using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1749-L1752 (via LTS Wiki)
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
  (log_le_sum_Ico_inv z hz).trans (harmonic_le_selbergG Q hQ z hQz)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.R1.H2.R1.H1.lean#L783-L828 (via LTS Wiki)
theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  set g : ℕ → ℝ := fun p : ℕ => 1 / (p : ℝ)
  set P := q.primeFactors
  set LF := levelFamily ((range z).filter Nat.Prime) z
  set LFq := levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z
  set H : Finset ℕ → ℝ := fun S => ∏ p ∈ S, hFun g p
  have hH : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 0 ≤ H S := fun S hS =>
    prod_nonneg fun p hp => hFun_inv_nonneg (hS p hp).two_le
  set ψ : Finset ℕ → Finset ℕ × Finset ℕ := fun S => (S ∩ P, S \ P)
  have hinj : Set.InjOn ψ LF := by
    intro S _ T _ h
    simp only [ψ, Prod.mk.injEq] at h
    rw [← sdiff_union_inter S P, ← sdiff_union_inter T P, h.1, h.2]
  have himg : LF.image ψ ⊆ P.powerset ×ˢ LFq := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    simp only [LF, levelFamily, mem_filter, mem_powerset] at hS
    simp only [ψ, mem_product, mem_powerset, LFq, levelFamily, mem_filter]
    refine ⟨inter_subset_right, ?_, ?_⟩
    · intro p hp
      rw [mem_sdiff] at hp
      have h1 := hS.1 hp.1
      rw [mem_filter] at h1 ⊢
      exact ⟨h1.1, h1.2, fun hd => hp.2 (Nat.mem_primeFactors.mpr ⟨h1.2, hd, hq⟩)⟩
    · refine lt_of_le_of_lt ?_ hS.2
      exact prod_le_prod_of_subset_of_one_le' sdiff_subset
        fun p hp _ => (mem_filter.mp (hS.1 hp)).2.one_lt.le
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hLFq : ∀ S ∈ LFq, ∀ p ∈ S, p.Prime := fun S hS p hp => by
    simp only [LFq, levelFamily, mem_filter, mem_powerset] at hS
    exact (mem_filter.mp (hS.1 hp)).2.1
  calc selbergG g LF = ∑ S ∈ LF, H (ψ S).1 * H (ψ S).2 := by
        unfold selbergG; refine sum_congr rfl fun S _ => ?_
        simp only [H, ψ]; rw [prod_inter_mul_prod_sdiff]
    _ = ∑ x ∈ LF.image ψ, H x.1 * H x.2 :=
        (sum_image (f := fun x => H x.1 * H x.2) hinj).symm
    _ ≤ ∑ x ∈ P.powerset ×ˢ LFq, H x.1 * H x.2 :=
        sum_le_sum_of_subset_of_nonneg himg fun x hx _ =>
          mul_nonneg (hH _ fun p hp => hPp p (mem_powerset.mp (mem_product.mp hx).1 hp))
            (hH _ (hLFq _ (mem_product.mp hx).2))
    _ = (∑ A ∈ P.powerset, H A) * ∑ B ∈ LFq, H B := by rw [sum_product, sum_mul_sum]
    _ = _ := by rw [prod_one_add]; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1804-L1816 (via LTS Wiki)
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [h, mul_div_cancel_left₀ _ hq0, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  unfold hFun
  field_simp
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1820-L1836 (via LTS Wiki)
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  have hG := log_le_selbergG ((range z).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2) z hz
    (fun p hp hpz => mem_filter.mpr ⟨mem_range.mpr hpz, hp⟩)
  have hsplit := selbergG_le_prod_mul z q hq
  have hone := prod_one_add_hFun_mul_totient q hq
  have hr : 0 ≤ (Nat.totient q : ℝ) / q := by positivity
  calc (Nat.totient q : ℝ) / q * Real.log z
      ≤ (Nat.totient q : ℝ) / q * selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter Nat.Prime) z) := mul_le_mul_of_nonneg_left hG hr
    _ ≤ (Nat.totient q : ℝ) / q * ((∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)) :=
        mul_le_mul_of_nonneg_left hsplit hr
    _ = _ := by rw [← mul_assoc, mul_comm ((Nat.totient q : ℝ) / q), hone, one_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-115253.lean#L1840-L1896 (via LTS Wiki)
theorem sifted_count (r q N z : ℕ) (_hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 4 := by
  set Q := (range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (mem_filter.mp hp).2.1.two_le
  have hQc : (Q : Set ℕ).Pairwise Nat.Coprime := fun p hp p' hp' hne =>
    (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hp').2.1).mpr hne
  set C : ℕ → ℕ → Prop := fun ℓ j => ℓ ∣ r + q * j
  have hper : ∀ ℓ n, C ℓ n ↔ C ℓ (n % ℓ) := by
    intro ℓ n
    simp only [C]
    have e : r + q * n = (r + q * (n % ℓ)) + ℓ * (q * (n / ℓ)) := by
      conv_lhs => rw [← Nat.mod_add_div n ℓ]
      ring
    rw [e]
    exact Nat.dvd_add_left (dvd_mul_right _ _)
  have hω : ∀ ℓ ∈ Q, omega C ℓ = 1 := by
    intro ℓ hℓ
    have hℓp := (mem_filter.mp hℓ).2.1
    have hcop : Nat.Coprime q ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓp).mpr (mem_filter.mp hℓ).2.2).symm
    have hP : ∀ n, ℓ ∣ n ↔ ℓ ∣ n % ℓ := fun n => (Nat.dvd_mod_iff (dvd_refl ℓ)).symm
    have := card_filter_range_shift (fun t => ℓ ∣ t) hℓp.pos hcop hP r
    unfold omega
    simp only [C]
    rw [this]
    have e : (range ℓ).filter (fun t => ℓ ∣ t) = {0} := by
      ext t
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
      · rintro rfl; exact ⟨hℓp.pos, dvd_zero ℓ⟩
    rw [e, card_singleton]
  have hω0 : ∀ p ∈ Q, 0 < omega C p := fun p hp => by rw [hω p hp]; omega
  have hω1 : ∀ p ∈ Q, omega C p < p := fun p hp => by rw [hω p hp]; have := hQ2 p hp; omega
  have key := selberg_residue_level N z hz Q hQ2 hQc C hper hω0 hω1
  have hG : selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z)
      = selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
    selbergG_congr levelFamily_subset fun p hp => by rw [hω p hp]; simp
  rw [hG] at key
  refine le_trans ?_ key
  have hsub : (range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)
      ⊆ (range N).filter (fun n => ∀ p ∈ Q, ¬ C p n) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, fun ℓ hℓ hd => ?_⟩
    have hℓp := (mem_filter.mp hℓ).2.1
    have hℓz := mem_range.mp (mem_filter.mp hℓ).1
    rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
    · exact hℓp.one_lt.ne' h
    · omega
  have hcR : (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  refine le_of_le_of_eq hcR ?_
  congr 2
  ext n; simp only [mem_filter]

end HilbertDB.BrunTitchmarsh

end

/- A power bound on Euler's totient and an interval form of the Selberg sieve. -/
noncomputable section
open Finset Filter Asymptotics
open scoped Topology Classical
namespace SparsePrimeRoots

open HilbertDB.BrunTitchmarsh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos694.erdos_694.variants.inf_unique.R1.H1.lean#L2306-L2331 (via LTS Wiki)
private lemma self_le_two_pow_omega_mul_totient {z R0 : ℕ} (_hz : 1 ≤ z)
    (hcard : #z.primeFactors ≤ R0) :
    z ≤ 2 ^ R0 * Nat.totient z := by
  have hid := Nat.totient_mul_prod_primeFactors z
  have hprod_pos : 0 < ∏ r ∈ z.primeFactors, (r - 1) :=
    Finset.prod_pos fun r hr => by
      have := (Nat.prime_of_mem_primeFactors hr).two_le
      omega
  have hprod_le : (∏ r ∈ z.primeFactors, r) ≤
      2 ^ (#z.primeFactors) * ∏ r ∈ z.primeFactors, (r - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun r hr => ?_
    have := (Nat.prime_of_mem_primeFactors hr).two_le
    omega
  have hpow_le : 2 ^ (#z.primeFactors) ≤ 2 ^ R0 :=
    Nat.pow_le_pow_right (by norm_num) hcard
  have hmul : z * ∏ r ∈ z.primeFactors, (r - 1) ≤
      (2 ^ R0 * Nat.totient z) * ∏ r ∈ z.primeFactors, (r - 1) := by
    calc z * ∏ r ∈ z.primeFactors, (r - 1)
      _ = Nat.totient z * ∏ r ∈ z.primeFactors, r := hid.symm
      _ ≤ Nat.totient z * (2 ^ (#z.primeFactors) * ∏ r ∈ z.primeFactors, (r - 1)) :=
        Nat.mul_le_mul_left _ hprod_le
      _ ≤ Nat.totient z * (2 ^ R0 * ∏ r ∈ z.primeFactors, (r - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow_le)
      _ = (2 ^ R0 * Nat.totient z) * ∏ r ∈ z.primeFactors, (r - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hprod_pos

theorem omega_prod_bound (q a : ℕ) (hq : 0 < q) (ha : 0 < a) :
    a ^ q.primeFactors.card ≤ a ^ a * q := by
  let s := q.primeFactors.filter (fun p => p < a)
  let t := q.primeFactors.filter (fun p => ¬ p < a)
  have hs : s ⊆ range a := fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  have ht : t ⊆ q.primeFactors := filter_subset _ _
  have hc : s.card + t.card = q.primeFactors.card := card_filter_add_card_filter_not _
  have hp : a ^ t.card ≤ q := by
    calc
      _ = ∏ _p ∈ t, a := (prod_const a).symm
      _ ≤ ∏ p ∈ t, p := Finset.prod_le_prod' (fun p h => not_lt.mp (mem_filter.mp h).2)
      _ ≤ q := Nat.le_of_dvd hq ((prod_dvd_prod_of_subset t q.primeFactors (fun i => i) ht).trans
        (Nat.prod_primeFactors_dvd q))
  rw [← hc, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right ha ((card_le_card hs).trans (card_range _).le)) hp

theorem power_totient : ∃ D : ℕ, ∀ q : ℕ, 0 < q → q ^ 11 ≤ D * q.totient ^ 12 := by
  refine ⟨(2 ^ 12) ^ (2 ^ 12 : ℕ), ?_⟩
  intro q hq
  have hq' := self_le_two_pow_omega_mul_totient hq (le_refl _)
  have hpow : (2 ^ q.primeFactors.card : ℕ) ^ 12 ≤ (2 ^ 12) ^ (2 ^ 12 : ℕ) * q := by
    rw [← pow_mul, mul_comm q.primeFactors.card, pow_mul]
    exact omega_prod_bound q _ hq (by positivity)
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    q ^ 11 * q = q ^ 12 := by rw [← pow_succ]
    _ ≤ _ := Nat.pow_le_pow_left hq' 12
    _ = (2 ^ q.primeFactors.card : ℕ) ^ 12 * q.totient ^ 12 := mul_pow _ _ _
    _ ≤ ((2 ^ 12) ^ (2 ^ 12 : ℕ) * q) * q.totient ^ 12 := Nat.mul_le_mul_right _ hpow
    _ = _ := mul_right_comm _ _ _

theorem strong_phi : ∃ D : ℝ, ∀ R : ℝ, 1 ≤ R → D ≤ R →
    ∀ q : ℕ, R ^ 11 ≤ q → R ^ 10 ≤ (q.totient : ℝ) := by
  obtain ⟨D, hd⟩ := power_totient
  refine ⟨D, ?_⟩
  intro R hR hdR q hq
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < R ^ 11) hq)
  have hb : (q : ℝ) ^ 11 ≤ D * (q.totient : ℝ) ^ 12 := by exact_mod_cast hd q hq0
  have he : (R ^ 10) ^ 12 ≤ (q.totient : ℝ) ^ 12 := by
    apply le_of_mul_le_mul_left _ hR0
    calc
      R * (R ^ 10) ^ 12 = (R ^ 11) ^ 11 := by ring
      _ ≤ (q : ℝ) ^ 11 := pow_le_pow_left₀ (by positivity) hq _
      _ ≤ _ := hb
      _ ≤ _ := mul_le_mul_of_nonneg_right hdR (by positivity)
  by_contra! hh
  exact he.not_gt (pow_lt_pow_left₀ hh (by positivity) (by decide))

def weight (n : ℕ) (A : ℝ) := A * Real.log n

theorem weight_pos {n : ℕ} {A : ℝ} (hn : 2 ≤ n) (hA : 0 < A) : 0 < weight n A :=
  mul_pos hA (Real.log_pos (by exact_mod_cast hn))

theorem weighted_sieve {n q : ℕ} {A : ℝ} (hn : 2 ≤ n) (hA : 0 < A) (hq : A ≤ (q.totient : ℝ))
    (u N : ℕ) :
    (((range N).filter (fun j => (u + q * j).Prime ∧ n ≤ u + q * j)).card : ℝ) * weight n A
      ≤ ↑(N * q) + (n : ℝ) ^ 4 * weight n A := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by intro he; rw [he, Nat.totient_zero, Nat.cast_zero] at hq; linarith)
  let G := selbergG (fun p : ℕ => 1 / (p : ℝ))
    (levelFamily ((range n).filter (fun p => p.Prime ∧ ¬ p ∣ q)) n)
  have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have hqR : 0 < (q : ℝ) := by positivity
  have hw := weight_pos hn hA
  have hG : weight n A ≤ q * G := calc
    weight n A ≤ (q.totient : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right hq hlog.le
    _ = (q : ℝ) * ((q.totient : ℝ) / q * Real.log n) := by field_simp
    _ ≤ (q : ℝ) * G := mul_le_mul_of_nonneg_left
      (totient_mul_log_le_selbergG n q (by omega) hq0.ne') hqR.le
  have hG0 : 0 < G := pos_of_mul_pos_right (hw.trans_le hG) hqR.le
  have hmain : (N : ℝ) / G * weight n A ≤ ((N * q : ℕ) : ℝ) := calc
    _ ≤ (N : ℝ) / G * (q * G) := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by push_cast; field_simp
  refine (mul_le_mul_of_nonneg_right (sifted_count u q N n hq0 hn) hw.le).trans ?_
  rw [add_mul]
  exact add_le_add hmain le_rfl

theorem bound_progression {n q u v : ℕ} {A : ℝ} (hn : 2 ≤ n) (hA : 0 < A)
    (hq : A ≤ (q.totient : ℝ)) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ n ≤ p ∧ u ≤ p ∧ p ≤ v ∧ q ∣ p - u) :
    (P.card : ℝ) * weight n A ≤ ↑(v - u : ℕ) + ((n : ℝ) ^ 4 + 1) * weight n A := by
  let N := (v - u) / q
  let J := (range N).filter (fun j => (u + q * j).Prime ∧ n ≤ u + q * j)
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by intro he; rw [he, Nat.totient_zero, Nat.cast_zero] at hq; linarith)
  have hsub : P ⊆ insert (u + q * N) (J.image (fun j => u + q * j)) := by
    intro p hpP
    obtain ⟨hpr, hl, hu, hv, j, hj⟩ := hp p hpP
    have hrep : u + q * j = p := by rw [← hj, Nat.add_sub_of_le hu]
    have hjle : j ≤ N := (Nat.le_div_iff_mul_le hq0).mpr (by rw [mul_comm, ← hj]; omega)
    rcases hjle.eq_or_lt with rfl | hjlt
    · exact mem_insert.mpr (Or.inl hrep.symm)
    · refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨j, ?_, hrep⟩))
      exact mem_filter.mpr ⟨mem_range.mpr hjlt, by rw [hrep]; exact ⟨hpr, hl⟩⟩
  have hc : (P.card : ℝ) ≤ (J.card : ℝ) + 1 := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  have hlen : ((N * q : ℕ) : ℝ) ≤ ((v - u : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (v - u) q
  have hs : (J.card : ℝ) * weight n A ≤ ↑(N * q : ℕ) + (n : ℝ) ^ 4 * weight n A :=
    weighted_sieve hn hA hq u N
  refine (mul_le_mul_of_nonneg_right hc (weight_pos hn hA).le).trans ?_
  linarith
end SparsePrimeRoots
end

/- Two scales for the prime sieve and rational comparison. -/
noncomputable section
open Finset Filter Asymptotics
open scoped Topology Classical
namespace SparsePrimeRoots

open Real

def scale (m : ℕ) := Nat.nthRoot 40 m + 1

theorem scale_tends : Tendsto scale atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b ^ 40)] with m hm
  exact ((Nat.le_nthRoot_iff (by decide : (40 : ℕ) ≠ 0)).mpr hm).trans (Nat.le_succ _)

theorem scale_le {m : ℕ} (hscale : 2 ^ 40 ≤ scale m) : scale m ^ 39 ≤ m := by
  have hlo : 1 ≤ Nat.nthRoot 40 m := by unfold scale at hscale; omega
  have hpos : 0 < scale m := by unfold scale; omega
  have htop : scale m ≤ 2 * Nat.nthRoot 40 m := by unfold scale; omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    scale m ^ 39 * scale m = scale m ^ 40 := by rw [← pow_succ]
    _ ≤ (2 * Nat.nthRoot 40 m) ^ 40 := Nat.pow_le_pow_left htop _
    _ = (Nat.nthRoot 40 m) ^ 40 * 2 ^ 40 := by rw [mul_pow, mul_comm]
    _ ≤ m * scale m := Nat.mul_le_mul (Nat.pow_nthRoot_le (.inl (by decide))) hscale

def radius (m : ℕ) := (log m) ^ ((1 : ℝ) / 16)

theorem radius_tends : Tendsto radius atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem radius_pow {m : ℕ} (hm : 2 ≤ m) : log m = radius m ^ 16 := by
  have h : 0 ≤ log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  unfold radius
  rw [← Real.rpow_mul_natCast h]
  norm_num

structure Scale (m n : ℕ) (R C : ℝ) : Prop where
  bottom : 2 ≤ m
  level : 8 ≤ n
  upper : m ≤ n ^ 40
  lower : n ^ 39 ≤ m
  radiusLower : 64 ≤ R
  cpos : 1 ≤ C
  room : C ≤ R
  slow : 17 * log R ≤ R
  logeq : log m = R ^ 16
  small : R ^ 32 ≤ n
  totient : ∀ q : ℕ, R ^ 11 ≤ q → R ^ 10 ≤ (q.totient : ℝ)

theorem log_square_small : ∀ᶠ t : ℝ in atTop, (40 * log t) ^ 2 ≤ t := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 / 1600 by norm_num)
  filter_upwards [h, eventually_ge_atTop 1] with t ht ht1
  have ht0 : 0 ≤ t := by linarith
  have hs : log t ^ 2 ≤ (1 / 1600 : ℝ) * t := by
    norm_num [Real.norm_eq_abs, abs_of_nonneg ht0, Real.rpow_two] at ht
    exact ht
  linarith

theorem log_small : ∀ᶠ t : ℝ in atTop, 17 * log t ≤ t := by
  have h := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 17 by norm_num)
  filter_upwards [h, eventually_ge_atTop 1] with t ht ht1
  have ht0 : 0 ≤ t := by linarith
  have hl := log_nonneg ht1
  simp only [Real.norm_eq_abs, abs_of_nonneg hl, id, abs_of_nonneg ht0] at ht
  linarith

theorem relation {m n : ℕ} (hm : 2 ≤ m) (h : m ≤ n ^ 40) :
    log m ≤ 40 * log n := by
  have h1 : 1 < (m : ℝ) := by exact_mod_cast hm
  have hm' : (m : ℝ) ≤ (n : ℝ) ^ 40 := by exact_mod_cast h
  simpa [Real.log_pow] using Real.log_le_log (by linarith : 0 < (m : ℝ)) hm'

theorem scales_exist {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ m : ℕ in atTop, Scale m (scale m) (radius m) C := by
  obtain ⟨D, hd⟩ := strong_phi
  have htop : Tendsto (fun m : ℕ => (scale m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale_tends
  filter_upwards [eventually_ge_atTop 2, scale_tends.eventually_ge_atTop 8,
    scale_tends.eventually_ge_atTop (2 ^ 40), radius_tends.eventually_ge_atTop 64,
    radius_tends.eventually_ge_atTop C, radius_tends.eventually_ge_atTop D,
    radius_tends.eventually log_small, htop.eventually log_square_small] with
    m hm hn hl hr hc hD hs hs'
  have hu : m ≤ scale m ^ 40 := (Nat.lt_pow_nthRoot_add_one (by decide : (40 : ℕ) ≠ 0) m).le
  refine ⟨hm, hn, hu, scale_le hl, hr, hC, hc, hs, radius_pow hm, ?_,
    hd (radius m) (by linarith) hD⟩
  have hlog := Real.log_nonneg (show 1 ≤ (m : ℝ) by exact_mod_cast (show 1 ≤ m by omega))
  calc
    radius m ^ 32 = (log m) ^ 2 := by rw [radius_pow hm, ← pow_mul]
    _ ≤ (40 * log (scale m)) ^ 2 := pow_le_pow_left₀ hlog (relation hm hu) _
    _ ≤ _ := hs'

variable {m n : ℕ} {C R : ℝ}

theorem Scale.one (s : Scale m n R C) : 1 ≤ R := s.cpos.trans s.room

theorem Scale.pos (s : Scale m n R C) : 0 < R := zero_lt_one.trans_le s.one

theorem Scale.mpos (s : Scale m n R C) : (0 : ℝ) < m := by
  exact_mod_cast (show 0 < m from Nat.zero_lt_of_lt s.bottom)

theorem Scale.minLevel (s : Scale m n R C) : 2 ≤ n := le_trans (by decide) s.level

theorem Scale.level_le (s : Scale m n R C) : n ≤ m :=
  (Nat.le_self_pow (by decide : (39 : ℕ) ≠ 0) n).trans s.lower

theorem Scale.small_power (s : Scale m n R C) {j : ℕ} (hj : j ≤ 32) : R ^ j ≤ n :=
  (pow_le_pow_right₀ s.one hj).trans s.small

theorem Scale.logupper (s : Scale m n R C) {t : ℝ} (ht : 0 < t)
    (ht' : t ≤ (m : ℝ) * R ^ 17) : log t ≤ R ^ 16 + R := by
  have h := s.pos
  have hm := s.mpos
  refine (Real.log_le_log ht ht').trans ?_
  rw [Real.log_mul hm.ne' (by positivity), Real.log_pow, s.logeq]
  norm_num
  linarith [s.slow]
end SparsePrimeRoots
end

/- The local slope and its rational approximants are determined by the logarithm of the cutoff. -/
noncomputable section
open Finset Filter Asymptotics
open scoped Topology Classical
namespace SparsePrimeRoots

open Real

structure Point (m : ℕ) (R t p : ℝ) : Prop where
  root : m < p
  cutoff : 0 < t
  cap : t ≤ m * R ^ 17
  low : R ^ 16 ≤ log t
  high : log t ≤ R ^ 16 + R
  left : R ^ 8 ≤ t / p
  right : t / p ≤ 2 * R ^ 8
  top : p ≤ m * R ^ 9
  err : |(t / p) ^ 2 - (2 * log t - 1)| * R ^ 15 ≤ 1

variable {m n : ℕ} {R C t p z : ℝ}

theorem make_point (s : Scale m n R C) (hp : m < p) (ht : 0 < t)
    (hg : C + 3 ≤ log t) (hs : t ≤ C * m * log m)
    (he : |t ^ 2 / p ^ 2 - (2 * log t - 1)| * log t ≤ C) : Point m R t p := by
  have hR := s.pos
  have hm := s.mpos
  have hp0 := hm.trans hp
  have hlog : 0 < log t := by linarith [s.cpos]
  rw [← div_pow] at he
  have h₁ : |(t / p) ^ 2 - (2 * log t - 1)| ≤ 1 := by
    apply le_of_mul_le_mul_right _ hlog
    linarith
  have hbounds := abs_le.mp h₁
  have hratio : 0 < t / p := by positivity
  have ht1 : 1 ≤ t / p := by nlinarith [s.cpos]
  have htm : (m : ℝ) ≤ t := hp.le.trans (by simpa using (le_div_iff₀ hp0).mp ht1)
  have hlo : R ^ 16 ≤ log t := s.logeq.symm.le.trans (Real.log_le_log hm htm)
  have hcap : t ≤ m * R ^ 17 := calc
    _ ≤ C * m * log m := hs
    _ ≤ R * m * log m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right s.room hm.le) (by rw [s.logeq]; positivity)
    _ = _ := by rw [s.logeq]; ring
  have hhi := s.logupper ht hcap
  have hr16 : R ≤ R ^ 16 := by
    simpa only [pow_one] using pow_le_pow_right₀ s.one (show (1 : ℕ) ≤ 16 by decide)
  have hr : (R ^ 8) ^ 2 = R ^ 16 := by ring
  have hl : R ^ 8 ≤ t / p := by nlinarith [s.radiusLower]
  have hu : t / p ≤ 2 * R ^ 8 := by nlinarith [show 0 ≤ R ^ 8 by positivity]
  have htopp : p ≤ m * R ^ 9 := by
    apply le_of_mul_le_mul_left _ (show 0 < R ^ 8 by positivity)
    exact ((le_div_iff₀ hp0).mp hl).trans (hcap.trans (by ring_nf; exact le_rfl))
  refine ⟨hp, ht, hcap, hlo, hhi, hl, hu, htopp, ?_⟩
  apply le_of_mul_le_mul_right _ hR
  rw [mul_assoc, ← pow_succ, one_mul]
  exact (mul_le_mul_of_nonneg_left hlo (abs_nonneg _)).trans (he.trans s.room)

def Near (R t p z : ℝ) : Prop := |z - t / p| * R ^ 32 ≤ 1

theorem near_small (s : Scale m n R C) (hn : Near R t p z) :
    |z - t / p| ≤ 1 :=
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ s.one)).trans hn

theorem near_sq (s : Scale m n R C) (h : Point m R t p) (hn : Near R t p z) :
    |z ^ 2 - (2 * log t - 1)| * R ^ 15 ≤ 2 := by
  have hR := s.pos
  have hr := near_small s hn
  have hs : |z + t / p| ≤ R ^ 17 := by
    have hlo := h.left
    have hhi := h.right
    have hp := one_le_pow₀ s.one (n := 8)
    have hg : 5 * R ^ 8 ≤ R ^ 17 := calc
      _ ≤ R * R ^ 8 := mul_le_mul_of_nonneg_right (by linarith [s.radiusLower]) (by positivity)
      _ = R ^ 9 := by ring
      _ ≤ _ := pow_le_pow_right₀ s.one (by decide)
    rw [abs_le] at hr ⊢
    constructor <;> linarith
  have he : |z ^ 2 - (t / p) ^ 2| * R ^ 15 ≤ 1 := by
    rw [sq_sub_sq, abs_mul]
    calc
      _ ≤ |z - t / p| * R ^ 17 * R ^ 15 := by
        rw [mul_comm |z + t / p|]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (by positivity)
      _ = |z - t / p| * R ^ 32 := by rw [mul_assoc, ← pow_add]
      _ ≤ _ := hn
  have ht := mul_le_mul_of_nonneg_right (abs_sub_le (z ^ 2) ((t / p) ^ 2) (2 * log t - 1))
    (show 0 ≤ R ^ 15 by positivity)
  linarith [h.err]

theorem near_log (s : Scale m n R C) (h : Point m R t p) (hn : Near R t p z) :
    |z ^ 2 - (2 * log t - 1)| ≤ 2 :=
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ s.one)).trans (near_sq s h hn)

theorem near_large (s : Scale m n R C) (h : Point m R t p) (hn : Near R t p z) :
    R ^ 8 ≤ z := by
  have h₁ := (abs_le.mp (near_log s h hn)).1
  have h₂ := (abs_le.mp (near_small s hn)).1
  have hpow : R ≤ R ^ 16 := by
    simpa only [pow_one] using pow_le_pow_right₀ s.one (show (1 : ℕ) ≤ 16 by decide)
  have hz : 0 ≤ z := by linarith [h.left, one_le_pow₀ s.one (n := 8)]
  nlinarith [h.low, s.radiusLower, show (R ^ 8) ^ 2 = R ^ 16 by ring]

theorem near_scaled_error (s : Scale m n R C) (h : Point m R t p) (hn : Near R t p z) :
    |z * p - t| ≤ m := by
  have hp := s.mpos.trans h.root
  have hR := s.pos
  have hpp : p ≤ (m : ℝ) * R ^ 32 :=
    h.top.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.one (by decide)) s.mpos.le)
  rw [show z * p - t = (z - t / p) * p by field_simp, abs_mul, abs_of_pos hp]
  calc
    _ ≤ |z - t / p| * (m * R ^ 32) := mul_le_mul_of_nonneg_left hpp (abs_nonneg _)
    _ = m * (|z - t / p| * R ^ 32) := by ring
    _ ≤ m * (1 : ℝ) := mul_le_mul_of_nonneg_left hn s.mpos.le
    _ = _ := mul_one _
end SparsePrimeRoots
end

/- A single short interval contains all roots admitting small denominator approximations. -/
noncomputable section
open Finset Filter Asymptotics
open scoped Topology Classical
namespace SparsePrimeRoots

open Real

def Exceptional (R t p : ℝ) : Prop :=
  ∃ a b : ℕ, 0 < b ∧ (b : ℝ) ≤ R ^ 3 ∧ Near R t p ((a : ℝ) / b)

variable {m n a b c d : ℕ} {R C t u p q z : ℝ}

theorem order_forced (s : Scale m n R C) (h : Point m R t p) (h' : Point m R u q)
    (hb : 0 < b) (hd : 0 < d) (hb' : (b : ℝ) ≤ R ^ 3) (hd' : (d : ℝ) ≤ R ^ 3)
    (ha : Near R t p ((a : ℝ) / b)) (hc : Near R u q ((c : ℝ) / d)) :
    (a : ℝ) / b ≤ (c : ℝ) / d := by
  let z := (a : ℝ) / b
  let w := (c : ℝ) / d
  have hR := s.pos
  have hb0 : (0 : ℝ) < b := by positivity
  have hd0 : (0 : ℝ) < d := by positivity
  by_contra! hz
  have hg : c * b < a * d := by exact_mod_cast (div_lt_div_iff₀ hd0 hb0).mp hz
  have hunit : (1 : ℝ) ≤ (z - w) * (b * (d : ℝ)) := by
    have hh : (c : ℝ) * b + 1 ≤ (a : ℝ) * d := by exact_mod_cast Nat.succ_le_of_lt hg
    have he : (z - w) * (b * (d : ℝ)) = a * (d : ℝ) - c * (b : ℝ) := by
      unfold z w
      field_simp
    linarith
  have hwz : 0 < z - w := sub_pos.mpr hz
  have hmul : (b : ℝ) * d ≤ R ^ 6 := by
    simpa only [← pow_add] using mul_le_mul hb' hd' hd0.le (by positivity)
  have hgap : R ^ 2 ≤ (z - w) * R ^ 8 := calc
    R ^ 2 = 1 * R ^ 2 := by ring
    _ ≤ (z - w) * (b * (d : ℝ)) * R ^ 2 :=
      mul_le_mul_of_nonneg_right hunit (by positivity)
    _ ≤ (z - w) * R ^ 6 * R ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hwz.le) (by positivity)
    _ = _ := by ring
  have hlo : R ^ 8 ≤ z := near_large s h ha
  have hlo' : R ^ 8 ≤ w := near_large s h' hc
  have hdif : R ^ 2 ≤ z ^ 2 - w ^ 2 := by
    rw [sq_sub_sq, mul_comm (z + w)]
    exact hgap.trans (mul_le_mul_of_nonneg_left (by linarith [show 0 < R ^ 8 by positivity]) hwz.le)
  have hz' : z ^ 2 - (2 * log t - 1) ≤ 2 := (abs_le.mp (near_log s h ha)).2
  have hw' : -2 ≤ w ^ 2 - (2 * log u - 1) := (abs_le.mp (near_log s h' hc)).1
  nlinarith [h.high, h'.low, s.radiusLower]

theorem cutoff_gap (s : Scale m n R C) (h : Point m R t p) (h' : Point m R u q)
    (ht : Near R t p z) (hu : Near R u q z) :
    u - t ≤ 2 * m * R ^ 2 := by
  have hR := s.pos
  have hr : 0 < R ^ 15 := by positivity
  have h₁ := near_sq s h ht
  have h₂ := near_sq s h' hu
  have he : (log u - log t) * R ^ 15 ≤ 2 := by
    have ha := mul_le_mul_of_nonneg_right (le_abs_self (z ^ 2 - (2 * log t - 1))) hr.le
    have hb := mul_le_mul_of_nonneg_right (neg_le_abs (z ^ 2 - (2 * log u - 1))) hr.le
    linarith
  have hc := Real.log_le_sub_one_of_pos (div_pos h.cutoff h'.cutoff)
  rw [Real.log_div h.cutoff.ne' h'.cutoff.ne'] at hc
  have ht' := (le_div_iff₀ h'.cutoff).mp (show log t - log u + 1 ≤ t / u by linarith)
  have hd : u - t ≤ u * (log u - log t) := by linarith
  apply le_of_mul_le_mul_right _ hr
  calc
    _ ≤ u * (log u - log t) * R ^ 15 := mul_le_mul_of_nonneg_right hd hr.le
    _ = u * ((log u - log t) * R ^ 15) := by ring
    _ ≤ u * 2 := mul_le_mul_of_nonneg_left he h'.cutoff.le
    _ ≤ (m : ℝ) * R ^ 17 * 2 := mul_le_mul_of_nonneg_right h'.cap (by norm_num)
    _ = _ := by ring

theorem exceptional_interval (s : Scale m n R C) (h : Point m R t p) (h' : Point m R u q)
    (he : Exceptional R t p) (he' : Exceptional R u q) (hpq : p ≤ q) :
    (q - p) * R ≤ m := by
  obtain ⟨a, b, hb, hb', ha⟩ := he
  obtain ⟨c, d, hd, hd', hc⟩ := he'
  have heq := le_antisymm (order_forced s h h' hb hd hb' hd' ha hc)
    (order_forced s h' h hd hb hd' hb' hc ha)
  rw [← heq] at hc
  let z := (a : ℝ) / b
  have hR := s.pos
  have hm := s.mpos
  have hdif := cutoff_gap s h h' ha hc
  have ht : |z * p - t| ≤ m := near_scaled_error s h ha
  have hu : |z * q - u| ≤ m := near_scaled_error s h' hc
  have hgap : z * (q - p) ≤ 4 * m * R ^ 2 := by
    have hb := le_mul_of_one_le_right hm.le (one_le_pow₀ s.one (n := 2))
    rw [abs_le] at ht hu
    linarith
  have hbig : 4 * R ^ 3 ≤ z := calc
    _ ≤ R * R ^ 3 := mul_le_mul_of_nonneg_right (by linarith [s.radiusLower]) (by positivity)
    _ = R ^ 4 := by ring
    _ ≤ R ^ 8 := pow_le_pow_right₀ s.one (by decide)
    _ ≤ _ := near_large s h ha
  apply le_of_mul_le_mul_right _ (show 0 < 4 * R ^ 2 by positivity)
  calc
    _ = 4 * R ^ 3 * (q - p) := by ring
    _ ≤ z * (q - p) := mul_le_mul_of_nonneg_right hbig (sub_nonneg.mpr hpq)
    _ ≤ _ := hgap.trans (by ring_nf; exact le_rfl)
end SparsePrimeRoots
end

/- Convexity bounds the slope between any two square values. -/
noncomputable section
open Finset Filter Asymptotics
open scoped Topology Classical
namespace SparsePrimeRoots

def root (F : ℕ → ℕ) (x : ℕ) := (F x).sqrt

def step (T : ℕ → ℕ) (x : ℕ) := 2 * T x

def block (T : ℕ → ℕ) (n x : ℕ) := x / n ^ 8 + step T x / n ^ 14

def hitSet (F : ℕ → ℕ) (m : ℕ) := (Icc 1 m).filter
  (fun k => ∃ p : ℕ, p.Prime ∧ m < p ∧ p ^ 2 = F k)

structure Curve (F T : ℕ → ℕ) : Prop where
  inc : StrictMono F
  mono : Monotone T
  base : ∀ x, x ≤ T x
  next : ∀ x, F x + step T x ≤ F (x + 1) ∧ F (x + 1) ≤ F x + step T (x + 1)

structure Hit (m : ℕ) (R : ℝ) (F T : ℕ → ℕ) (x : ℕ) : Prop where
  index : x ≤ m
  sq : F x = root F x ^ 2
  prime : (root F x).Prime
  loc : Point m R (T x) (root F x)

variable {F T : ℕ → ℕ} {m n x y : ℕ} {R C : ℝ}

theorem step_mono (hc : Curve F T) : Monotone (step T) :=
  fun _ _ h => Nat.mul_le_mul_left _ (hc.mono h)

theorem block_mono (hc : Curve F T) (n : ℕ) : Monotone (block T n) := by
  intro x y h
  exact Nat.add_le_add (Nat.div_le_div_right h) (Nat.div_le_div_right (step_mono hc h))

theorem root_mono (hc : Curve F T) : Monotone (root F) :=
  fun _ _ h => Nat.sqrt_le_sqrt (hc.inc.monotone h)

theorem chord_add (hc : Curve F T) (x d : ℕ) :
    F x + d * step T x ≤ F (x + d) ∧
    F (x + d) ≤ F x + d * step T (x + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.succ_mul, Nat.succ_mul, ← add_assoc,
      ← add_assoc (F x) (d * step T (x + d + 1))]
    exact ⟨(Nat.add_le_add ih.1 (step_mono hc (by omega))).trans (hc.next (x + d)).1,
      (hc.next (x + d)).2.trans (Nat.add_le_add
        (ih.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d (step_mono hc (by omega))) _))
        le_rfl)⟩

theorem root_chord (hc : Curve F T) (h : x ≤ y) (hx : Hit m R F T x) (hy : Hit m R F T y) :
    (y - x) * step T x ≤ (root F y - root F x) * (root F x + root F y) ∧
    (root F y - root F x) * (root F x + root F y) ≤ (y - x) * step T y := by
  have he : F y = F x + (root F y - root F x) * (root F x + root F y) := by
    rw [hx.sq, hy.sq]
    generalize hd : root F y - root F x = d
    have hd' : root F x + d = root F y := hd ▸ Nat.add_sub_of_le (root_mono hc h)
    rw [← hd']
    ring
  have hh := chord_add hc x (y - x)
  rw [Nat.add_sub_of_le h, he] at hh
  exact ⟨Nat.le_of_add_le_add_left hh.1, Nat.le_of_add_le_add_left hh.2⟩

theorem Hit.root_gt (hx : Hit m R F T x) : m < root F x := by
  exact_mod_cast hx.loc.root

theorem Hit.root_floor (hx : Hit m R F T x) (s : Scale m n R C) : n ^ 37 ≤ root F x :=
  (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) s.level) (by decide : (37 : ℕ) ≤ 39)).trans
    (s.lower.trans hx.root_gt.le)

theorem Hit.slow (hx : Hit m R F T x) (s : Scale m n R C) : step T x ≤ n ^ 43 := by
  have hh : (T x : ℝ) ≤ m * (n : ℝ) :=
    hx.loc.cap.trans (mul_le_mul_of_nonneg_left (s.small_power (by decide)) s.mpos.le)
  have hm : T x ≤ m * n := by exact_mod_cast hh
  have hn := s.minLevel
  have he : 2 ≤ n ^ 2 := by nlinarith
  calc
    step T x ≤ n ^ 2 * (n ^ 40 * n) :=
      Nat.mul_le_mul he (hm.trans (Nat.mul_le_mul_right _ s.upper))
    _ = _ := by ring

theorem hits_eventually (hc : Curve F T) (hC : 1 ≤ C)
    (hlim : ∀ᶠ k : ℕ in atTop,
      (T k : ℝ) ≤ C * k * Real.log k ∧
      |(T k : ℝ) ^ 2 / F k - (2 * Real.log (T k) - 1)| * Real.log (T k) ≤ C) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ hitSet F m, Hit m (radius m) F T x := by
  have htop : Tendsto T atTop atTop := tendsto_atTop_mono hc.base tendsto_id
  have hr : Tendsto (fun x => (T x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp htop
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.and ((hr.eventually_gt_atTop 0).and
    ((Real.tendsto_log_atTop.comp hr).eventually_ge_atTop (C + 3))))
  filter_upwards [scales_exist hC, eventually_ge_atTop (F K), hlim] with m hs hm hm'
  intro x hx
  obtain ⟨hx, p, hp, hmp, he⟩ := mem_filter.mp hx
  have hrp : root F x = p := by rw [root, ← he, pow_two, Nat.sqrt_eq]
  have hxm := (mem_Icc.mp hx).2
  have hxl : K ≤ x := by
    apply hc.inc.le_iff_le.mp
    exact hm.trans (hmp.le.trans ((Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) p).trans he.le))
  obtain ⟨⟨_, herror⟩, hpos, hlog⟩ := hK x hxl
  rw [← he, Nat.cast_pow] at herror
  refine ⟨hxm, by rw [hrp, he], hrp.symm ▸ hp, ?_⟩
  rw [hrp]
  exact make_point hs (by exact_mod_cast hmp) hpos hlog
    (le_trans (by exact_mod_cast hc.mono hxm) hm'.1) herror
end SparsePrimeRoots
end

/- Collinearity within a block and the large numerator of a nonexceptional chord. -/
noncomputable section
open Finset Filter Asymptotics
open scoped Topology Classical
namespace SparsePrimeRoots

variable {m n x y : ℕ} {R C : ℝ} {F T : ℕ → ℕ}

theorem div_gap {d x y : ℕ} (hd : 0 < d) (he : x / d = y / d) : y - x ≤ d := by
  have hy := Nat.mod_add_div y d
  rw [← he] at hy
  have hx := Nat.mul_div_le x d
  have hr := Nat.mod_lt y hd
  omega

theorem block_gap (hc : Curve F T) (hn : 2 ≤ n) (h : x ≤ y)
    (hw : block T n x = block T n y) : y - x ≤ n ^ 8 ∧ step T y ≤ step T x + n ^ 14 := by
  have ha : x / n ^ 8 ≤ y / n ^ 8 := Nat.div_le_div_right h
  have hb : step T x / n ^ 14 ≤ step T y / n ^ 14 := Nat.div_le_div_right (step_mono hc h)
  unfold block at hw
  have hx := div_gap (show 0 < n ^ 8 by positivity) (show x / n ^ 8 = y / n ^ 8 by omega)
  have hg := div_gap (show 0 < n ^ 14 by positivity)
    (show step T x / n ^ 14 = step T y / n ^ 14 by omega)
  omega

theorem bounded_block (s : Scale m n R C) (hx : Hit m R F T x) :
    block T n x ≤ 2 * n ^ 32 := by
  have hn := s.minLevel
  have hx' : x / n ^ 8 ≤ n ^ 32 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (show 0 < n ^ 8 by positivity)).2
    rw [Nat.succ_mul, ← pow_add]
    exact lt_of_le_of_lt (hx.index.trans s.upper) (Nat.lt_add_of_pos_right (by positivity))
  have hg : step T x / n ^ 14 ≤ n ^ 32 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (show 0 < n ^ 14 by positivity)).2
    rw [Nat.succ_mul, ← pow_add]
    exact lt_of_le_of_lt ((hx.slow s).trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (Nat.lt_add_of_pos_right (by positivity))
  exact (Nat.add_le_add hx' hg).trans (two_mul _).ge

structure Short (n p g v h : ℕ) : Prop where
  run : h ≤ n ^ 8
  rise : v ≤ n ^ 14
  below : h * g ≤ v * (2 * p + n ^ 14)
  above : 2 * p * v ≤ h * (g + n ^ 14)

theorem short_of_block (s : Scale m n R C) (hc : Curve F T)
    (hx : Hit m R F T x) (hy : Hit m R F T y)
    (h : x ≤ y) (hw : block T n x = block T n y) :
    Short n (root F x) (step T x) (root F y - root F x) (y - x) := by
  have hn := s.minLevel
  obtain ⟨hh, hg⟩ := block_gap hc hn h hw
  obtain ⟨lo, hi⟩ := root_chord hc h hx hy
  have hp := hx.root_floor s
  have hr : root F y - root F x ≤ n ^ 14 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n ^ 37 by positivity)
    calc
      (root F y - root F x) * n ^ 37 ≤ (root F y - root F x) * (root F x + root F y) :=
        Nat.mul_le_mul_left _ (hp.trans (Nat.le_add_right _ _))
      _ ≤ (y - x) * step T y := hi
      _ ≤ n ^ 8 * n ^ 43 := Nat.mul_le_mul hh (hy.slow s)
      _ = n ^ 14 * n ^ 37 := by rw [← pow_add, ← pow_add]
  have hxy := root_mono hc h
  refine ⟨hh, hr, lo.trans (Nat.mul_le_mul_left _ (by omega)), ?_⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (show 2 * root F x ≤ root F x + root F y by omega)).trans
    (hi.trans (Nat.mul_le_mul_left _ hg))

theorem short_compare {n p g v h w k : ℕ} (hn : 2 ≤ n) (hp : n ^ 37 ≤ p)
    (hv : Short n p g v h) (hw : Short n p g w k) : v * k ≤ w * h := by
  have he : n ^ 14 * h * (w + k) < 2 * p := by
    have hk : k ≤ n ^ 14 := hw.run.trans (Nat.pow_le_pow_right (by omega) (by decide))
    calc
      n ^ 14 * h * (w + k) ≤ n ^ 14 * n ^ 8 * (n ^ 14 + n ^ 14) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hv.run) (Nat.add_le_add hw.rise hk)
      _ = 2 * n ^ 36 := by ring
      _ < 2 * n ^ 37 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_right (by omega) (by decide)) (by decide)
      _ ≤ 2 * p := Nat.mul_le_mul_left _ hp
  have hc : 2 * p * (v * k) < 2 * p * (w * h + 1) := calc
    2 * p * (v * k) = 2 * p * v * k := by ring
    _ ≤ h * (g + n ^ 14) * k := Nat.mul_le_mul_right _ hv.above
    _ = k * g * h + n ^ 14 * h * k := by ring
    _ ≤ w * (2 * p + n ^ 14) * h + n ^ 14 * h * k :=
      Nat.add_le_add (Nat.mul_le_mul_right h hw.below) le_rfl
    _ = 2 * p * (w * h) + n ^ 14 * h * (w + k) := by ring
    _ < 2 * p * (w * h + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left he _
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hc)

theorem short_near {v h t p : ℕ} (s : Scale m n R C) (hp : m < p) (hh : 0 < h)
    (hs : Short n p (2 * t) v h) : Near R t p ((v : ℝ) / h) := by
  have hn := s.minLevel
  have hh14 : h ≤ n ^ 14 := hs.run.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hᵥ : v * p ≤ t * h + n ^ 28 := by
    have hi := hs.above
    have he : h * n ^ 14 ≤ n ^ 28 :=
      (Nat.mul_le_mul_right _ hh14).trans (by rw [← pow_add])
    nlinarith only [hi, he, Nat.zero_le (n ^ 28)]
  have hₜ : t * h ≤ v * p + n ^ 28 := by
    have hi := hs.below
    have he : v * n ^ 14 ≤ n ^ 28 :=
      (Nat.mul_le_mul_right _ hs.rise).trans (by rw [← pow_add])
    nlinarith only [hi, he, Nat.zero_le (n ^ 28)]
  have hdist : |(v : ℝ) * p - t * (h : ℝ)| ≤ (n : ℝ) ^ 28 := by
    have h₁ : (v : ℝ) * p ≤ t * (h : ℝ) + (n : ℝ) ^ 28 := by exact_mod_cast hᵥ
    have h₂ : (t : ℝ) * h ≤ v * (p : ℝ) + (n : ℝ) ^ 28 := by exact_mod_cast hₜ
    rw [abs_le]
    constructor <;> linarith
  have hh0 : (0 : ℝ) < h := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hR := s.pos
  unfold Near
  rw [div_sub_div _ _ hh0.ne' hp0.ne', abs_div, abs_of_pos (mul_pos hh0 hp0),
    div_mul_eq_mul_div, div_le_iff₀ (mul_pos hh0 hp0), one_mul]
  rw [mul_comm (h : ℝ) (t : ℝ)]
  refine (mul_le_mul hdist s.small (by positivity) (by positivity)).trans ?_
  have he : n ^ 28 * n ≤ h * p := by
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (by omega) (by decide : (29 : ℕ) ≤ 39)).trans
      (s.lower.trans (hp.le.trans (Nat.le_mul_of_pos_left _ hh)))
  exact_mod_cast he

theorem primitive_ratio {v h : ℕ} (hh : 0 < h) :
    ∃ a b : ℕ, 0 < b ∧ (v : ℝ) / h = (a : ℝ) / b ∧
      ∀ w k : ℕ, v * k = w * h → a ∣ w := by
  let d := v.gcd h
  have hd : 0 < d := Nat.gcd_pos_of_pos_right v hh
  have h₁ : d ∣ v := Nat.gcd_dvd_left v h
  have h₂ : d ∣ h := Nat.gcd_dvd_right v h
  have hb : 0 < h / d := Nat.div_pos (Nat.le_of_dvd hh h₂) hd
  refine ⟨v / d, h / d, hb, ?_, ?_⟩
  · apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    have he : v * (h / d) = (v / d) * h := by
      apply Nat.eq_of_mul_eq_mul_right hd
      rw [mul_assoc, Nat.div_mul_cancel h₂, mul_right_comm (v / d) h d, Nat.div_mul_cancel h₁]
    exact_mod_cast he
  intro w k he
  have hc : Nat.Coprime (v / d) (h / d) := Nat.coprime_div_gcd_div_gcd hd
  apply hc.dvd_of_dvd_mul_right
  refine ⟨k, Nat.eq_of_mul_eq_mul_right hd ?_⟩
  calc
    w * (h / d) * d = w * h := by rw [mul_assoc, Nat.div_mul_cancel h₂]
    _ = v * k := he.symm
    _ = v / d * k * d := by rw [mul_right_comm, Nat.div_mul_cancel h₁]

theorem large_numerator {a b : ℕ} (s : Scale m n R C) (hx : Hit m R F T x)
    (hex : ¬ Exceptional R (T x) (root F x)) (hb : 0 < b)
    (hn : Near R (T x) (root F x) ((a : ℝ) / b)) : R ^ 11 ≤ a := by
  have hR := s.pos
  have hg : R ^ 3 < (b : ℝ) := not_le.mp (fun h => hex ⟨a, b, hb, h, hn⟩)
  have hl := near_large s hx.loc hn
  have he := (le_div_iff₀ (show 0 < (b : ℝ) by positivity)).mp hl
  calc
    R ^ 11 = R ^ 8 * R ^ 3 := by ring
    _ ≤ R ^ 8 * b := mul_le_mul_of_nonneg_left hg.le (by positivity)
    _ ≤ _ := he
end SparsePrimeRoots
end

/- Apply the sieve to the unique exceptional interval and to each remaining block. -/
noncomputable section
open Finset Filter Asymptotics
open scoped Topology Classical
namespace SparsePrimeRoots

variable {m n x y : ℕ} {R C : ℝ} {F T : ℕ → ℕ}

def Ordinary (m : ℕ) (R : ℝ) (F T : ℕ → ℕ) (x : ℕ) : Prop :=
  Hit m R F T x ∧ ¬ Exceptional R (T x) (root F x)

theorem block_modulus {a : ℕ} {s : Finset ℕ} (σ : Scale m n R C) (hc : Curve F T)
    (hg : ∀ x ∈ s, Ordinary m R F T x) (ha : a ∈ s) (hle : ∀ x ∈ s, a ≤ x)
    (hw : ∀ x ∈ s, block T n a = block T n x) :
    ∃ q : ℕ, R ^ 10 ≤ (q.totient : ℝ) ∧ ∀ x ∈ s, q ∣ root F x - root F a := by
  have ga := (hg a ha).1
  by_cases ht : ∃ y ∈ s, a < y
  · obtain ⟨y, hy, hay⟩ := ht
    have sy := short_of_block σ hc ga (hg y hy).1 hay.le (hw y hy)
    have hh := Nat.sub_pos_of_lt hay
    have hs := short_near σ ga.root_gt hh sy
    obtain ⟨q, b, hb, heq, hdvd⟩ := primitive_ratio (v := root F y - root F a) hh
    rw [heq] at hs
    have hq := large_numerator σ ga (hg a ha).2 hb hs
    refine ⟨q, σ.totient q hq, ?_⟩
    intro x hx
    have sx := short_of_block σ hc ga (hg x hx).1 (hle x hx) (hw x hx)
    have hp := ga.root_floor σ
    exact hdvd _ (x - a) (le_antisymm (short_compare σ.minLevel hp sy sx)
      (short_compare σ.minLevel hp sx sy))
  · obtain ⟨q, hq⟩ := exists_nat_ge (R ^ 11)
    refine ⟨q, σ.totient q hq, ?_⟩
    intro x hx
    have h : x = a := le_antisymm (not_lt.mp (fun h => ht ⟨x, hx, h⟩)) (hle x hx)
    simp [h]

theorem sieve_roots {a v q : ℕ} {s : Finset ℕ} {A : ℝ}
    (σ : Scale m n R C) (hc : Curve F T) (hA : 0 < A) (hq : A ≤ (q.totient : ℝ))
    (hg : ∀ x ∈ s, Hit m R F T x) (ha : a ∈ s) (hle : ∀ x ∈ s, a ≤ x)
    (hv : ∀ x ∈ s, root F x ≤ v) (hdiv : ∀ x ∈ s, q ∣ root F x - root F a) :
    (s.card : ℝ) * weight n A ≤ (v : ℝ) - root F a + ((n : ℝ) ^ 4 + 1) * weight n A := by
  have hinj : Set.InjOn (root F) s := by
    intro x hx y hy he
    apply hc.inc.injective
    rw [(hg x hx).sq, (hg y hy).sq, he]
  have h := bound_progression σ.minLevel hA hq (u := root F a) (v := v) (s.image (root F)) (by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact ⟨(hg x hx).prime, σ.level_le.trans (hg x hx).root_gt.le,
      root_mono hc (hle x hx), hv x hx, hdiv x hx⟩)
  rwa [card_image_of_injOn hinj, Nat.cast_sub (hv a ha)] at h

theorem bound_block {a v : ℕ} {s : Finset ℕ} (σ : Scale m n R C) (hc : Curve F T)
    (hg : ∀ x ∈ s, Ordinary m R F T x) (ha : a ∈ s) (hle : ∀ x ∈ s, a ≤ x)
    (hw : ∀ x ∈ s, block T n a = block T n x) (hv : ∀ x ∈ s, root F x ≤ v) :
    (s.card : ℝ) * weight n (R ^ 10) ≤
    (v : ℝ) - root F a + ((n : ℝ) ^ 4 + 1) * weight n (R ^ 10) := by
  obtain ⟨q, hq, hdiv⟩ := block_modulus σ hc hg ha hle hw
  exact sieve_roots σ hc (pow_pos σ.pos 10) hq (fun x hx => (hg x hx).1) ha hle hv hdiv

theorem sum_blocks (σ : Scale m n R C) (hc : Curve F T) (W : ℕ) :
    ∀ (s : Finset ℕ) (v : ℕ), (∀ x ∈ s, Ordinary m R F T x) →
    (∀ x ∈ s, block T n x < W) → (∀ x ∈ s, root F x ≤ v) →
    (s.card : ℝ) * weight n (R ^ 10) ≤ (v : ℝ) + W * ((n : ℝ) ^ 4 + 1) * weight n (R ^ 10) := by
  induction W with
  | zero =>
    intro s v _ hw _
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => Nat.not_lt_zero _ (hw x hx)
    simp [he]
  | succ W ih =>
    intro s v hg hw hv
    let t := s.filter (fun x => block T n x = W)
    let r := s.filter (fun x => ¬ block T n x = W)
    have hcard : t.card + r.card = s.card := card_filter_add_card_filter_not (fun x => block T n x = W)
    have hrg : ∀ x ∈ r, Ordinary m R F T x := fun x hx => hg x (mem_filter.mp hx).1
    have hrw : ∀ x ∈ r, block T n x < W := by
      intro x hx
      obtain ⟨hxs, he⟩ := mem_filter.mp hx
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (hw x hxs)) he
    have hcut : ∃ u : ℕ, (∀ x ∈ r, root F x ≤ u) ∧
        (t.card : ℝ) * weight n (R ^ 10) ≤ (v : ℝ) - u + ((n : ℝ) ^ 4 + 1) * weight n (R ^ 10) := by
      by_cases ht : t.Nonempty
      · let a := t.min' ht
        have ha : a ∈ t := min'_mem t ht
        have haw : block T n a = W := (mem_filter.mp ha).2
        refine ⟨root F a, ?_, bound_block σ hc (fun x hx => hg x (mem_filter.mp hx).1) ha
          (fun x hx => min'_le t x hx) (fun x hx => haw.trans (mem_filter.mp hx).2.symm)
          (fun x hx => hv x (mem_filter.mp hx).1)⟩
        intro x hx
        apply root_mono hc
        exact le_of_not_ge fun h => (hrw x hx).not_ge (haw ▸ block_mono hc n h)
      · refine ⟨v, fun x hx => hv x (mem_filter.mp hx).1, ?_⟩
        rw [not_nonempty_iff_eq_empty.mp ht, card_empty, Nat.cast_zero, zero_mul, sub_self, zero_add]
        exact mul_nonneg (by positivity) (weight_pos σ.minLevel (pow_pos σ.pos 10)).le
    obtain ⟨u, hu, ht⟩ := hcut
    have hr := ih r u hrg hrw hu
    rw [← hcard, Nat.cast_add, Nat.cast_succ]
    linarith

theorem exceptional_count (σ : Scale m n R C) (hc : Curve F T) (s : Finset ℕ)
    (hg : ∀ x ∈ s, Hit m R F T x) (he : ∀ x ∈ s, Exceptional R (T x) (root F x)) :
    (s.card : ℝ) * (R * Real.log n) ≤ m + ((n : ℝ) ^ 4 + 1) * (R * Real.log n) := by
  have hR := σ.pos
  have hn : 1 < (n : ℝ) := by exact_mod_cast σ.minLevel
  have hlog := Real.log_pos hn
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := min'_mem _ _
    have hb : b ∈ s := max'_mem _ _
    have hle : ∀ x ∈ s, a ≤ x := fun x hx => min'_le _ _ hx
    have hv : ∀ x ∈ s, root F x ≤ root F b := fun x hx => root_mono hc (le_max' _ _ hx)
    have hw := exceptional_interval σ (hg a ha).loc (hg b hb).loc (he a ha) (he b hb)
      (by exact_mod_cast hv a ha)
    have h := sieve_roots σ hc (A := 1) (q := 1) (by norm_num) (by simp) hg ha hle hv
      (fun _ _ => one_dvd _)
    unfold weight at h
    linarith [mul_le_mul_of_nonneg_right h hR.le]
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero, zero_mul]
    positivity

theorem ordinary_count (σ : Scale m n R C) (hc : Curve F T) (s : Finset ℕ)
    (hg : ∀ x ∈ s, Ordinary m R F T x) :
    (s.card : ℝ) * (R * Real.log n) ≤ m +
      (2 * (n : ℝ) ^ 32 + 1) * ((n : ℝ) ^ 4 + 1) * (R * Real.log n) := by
  have hR := σ.pos
  have hw := sum_blocks σ hc (2 * n ^ 32 + 1) s ⌊m * R ^ 9⌋₊ hg
    (fun x hx => Nat.lt_succ_of_le (bounded_block σ (hg x hx).1))
    (fun x hx => Nat.le_floor (hg x hx).1.loc.top)
  have hv := Nat.floor_le (show 0 ≤ (m : ℝ) * R ^ 9 by positivity)
  unfold weight at hw
  push_cast at hw
  apply le_of_mul_le_mul_right _ (show 0 < R ^ 9 by positivity)
  linarith
end SparsePrimeRoots
end

/- The two counts and the block errors give the required little o estimate. -/
noncomputable section
open Finset Filter Asymptotics
open scoped Topology Classical
namespace SparsePrimeRoots

variable {m n x y : ℕ} {R C : ℝ} {F T : ℕ → ℕ}

theorem total_error (s : Scale m n R C) :
    (2 * (n : ℝ) ^ 32 + 2) * ((n : ℝ) ^ 4 + 1) * (R * Real.log n) ≤ m := by
  have hn : (8 : ℝ) ≤ n := by exact_mod_cast s.level
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hlog := Real.log_nonneg hn1
  have hr := s.pos
  have hrn : R ≤ (n : ℝ) := by simpa only [pow_one] using s.small_power (by decide : 1 ≤ 32)
  have hl : Real.log n ≤ (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  have h₁ : 2 * (n : ℝ) ^ 32 + 2 ≤ 4 * (n : ℝ) ^ 32 := by
    linarith [one_le_pow₀ hn1 (n := 32)]
  have h₂ : (n : ℝ) ^ 4 + 1 ≤ 2 * (n : ℝ) ^ 4 := by
    linarith [one_le_pow₀ hn1 (n := 4)]
  calc
    _ ≤ (4 * (n : ℝ) ^ 32) * (2 * (n : ℝ) ^ 4) * ((n : ℝ) * n) :=
      mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
        (mul_le_mul hrn hl hlog (by positivity)) (by positivity) (by positivity)
    _ = 8 * (n : ℝ) ^ 38 := by ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ 38 := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (n : ℝ) ^ 39 := by ring
    _ ≤ _ := by exact_mod_cast s.lower

theorem all_hits (σ : Scale m n R C) (hc : Curve F T) (s : Finset ℕ)
    (hg : ∀ x ∈ s, Hit m R F T x) :
    (s.card : ℝ) * (R * Real.log n) ≤ 3 * m := by
  let e := fun x => Exceptional R (T x) (root F x)
  have he := exceptional_count σ hc (s.filter e) (fun x hx => hg x (mem_filter.mp hx).1)
    (fun _ hx => (mem_filter.mp hx).2)
  have ho := ordinary_count σ hc (s.filter (fun x => ¬ e x))
    (fun x hx => ⟨hg x (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
  rw [← card_filter_add_card_filter_not (s := s) e, Nat.cast_add]
  linarith [total_error σ]

theorem sparse_curve (hc : Curve F T) (hC : 1 ≤ C)
    (hlim : ∀ᶠ k : ℕ in atTop,
      (T k : ℝ) ≤ C * k * Real.log k ∧
      |(T k : ℝ) ^ 2 / F k - (2 * Real.log (T k) - 1)| * Real.log (T k) ≤ C) :
    (fun m : ℕ => ((hitSet F m).card : ℝ)) =o[atTop]
      (fun m : ℕ => (m : ℝ) / (2 * Real.log m)) := by
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [scales_exist hC, hits_eventually hc hC hlim, radius_tends.eventually_ge_atTop
    (240 / ε)] with m hs hg hr
  have hb := all_hits hs hc _ hg
  have hlarge : (240 : ℝ) ≤ ε * radius m := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hr
  have hlog := relation hs.bottom hs.upper
  have hlm := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hs.bottom)
  have hcard : (0 : ℝ) ≤ (hitSet F m).card := Nat.cast_nonneg _
  simp only [Real.norm_eq_abs, abs_of_nonneg hcard,
    abs_of_nonneg (show (0 : ℝ) ≤ m / (2 * Real.log m) by positivity)]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2 * Real.log m)]
  apply le_of_mul_le_mul_right _ hs.pos
  calc
    _ ≤ ((hitSet F m).card : ℝ) * (2 * (40 * Real.log (scale m))) * radius m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog (by norm_num)) hcard) hs.pos.le
    _ = 80 * (((hitSet F m).card : ℝ) * (radius m * Real.log (scale m))) := by ring
    _ ≤ 80 * (3 * m) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = 240 * (m : ℝ) := by ring
    _ ≤ ε * radius m * m := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = ε * m * radius m := by ring

theorem counting_estimate : ∀ (F T : ℕ → ℕ), StrictMono F → Monotone T → (∀ k, k ≤ T k) →
    (∀ k, F k + 2 * T k ≤ F (k + 1) ∧ F (k + 1) ≤ F k + 2 * T (k + 1)) →
    (∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      (T k : ℝ) ≤ C * k * Real.log k ∧
      |(T k : ℝ) ^ 2 / F k - (2 * Real.log (T k) - 1)| * Real.log (T k) ≤ C) →
    (fun m : ℕ => (((Icc 1 m).filter
      (fun k => ∃ p : ℕ, p.Prime ∧ m < p ∧ p ^ 2 = F k)).card : ℝ))
      =o[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m)) := by
  rintro F T hf ht hk hj ⟨C, hC, hlim⟩
  exact sparse_curve (F := F) (T := T) ⟨hf, ht, hk, hj⟩ hC hlim

end SparsePrimeRoots
end

/- A weighted upper bound in any short progression with a large common difference. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

open HilbertDB.BrunTitchmarsh

theorem phi_square (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (¬ 2 ∣ n → n ≤ n.totient ^ 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp
    by_cases he : 2 ∣ n
    · refine ⟨?_, fun h => (h he).elim⟩
      obtain ⟨m, rfl⟩ := he
      have hm := ih m (by omega)
      by_cases h : 2 ∣ m
      · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h]
        nlinarith [hm.1]
      · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]
        simpa using Nat.mul_le_mul_left 2 (hm.2 h)
    have ho : n ≤ n.totient ^ 2 := by
      obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
      have hp2 : 3 ≤ p := by
        have : p ≠ 2 := fun h => he (by rw [h]; exact dvd_mul_right _ _)
        have := hp.two_le
        omega
      have hpm : p ≤ p.totient ^ 2 := by
        rw [Nat.totient_prime hp]
        have : p = p - 1 + 1 := by omega
        nlinarith [show 2 ≤ p - 1 by omega]
      have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
      have hlt : m < p * m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm0
      have hm := (ih m hlt).2 (fun h => he (dvd_mul_of_dvd_right h p))
      refine (Nat.mul_le_mul hpm hm).trans ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.totient_super_multiplicative p m) 2
    exact ⟨by omega, fun _ => ho⟩

def weight (n A : ℕ) := (A : ℝ) * Real.log n

theorem weight_pos {n A : ℕ} (hn : 2 ≤ n) (hA : 0 < A) : 0 < weight n A :=
  mul_pos (Nat.cast_pos.mpr hA) (Real.log_pos (by exact_mod_cast hn))

theorem weighted_sieve {n A q : ℕ} (hn : 2 ≤ n) (hA : 0 < A) (hq : 2 * A ^ 2 ≤ q)
    (u N : ℕ) :
    (((range N).filter (fun j => (u + q * j).Prime ∧ n ≤ u + q * j)).card : ℝ) * weight n A
      ≤ ↑(N * q) + (n : ℝ) ^ 4 * weight n A := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hp : A ≤ q.totient := by
    have hh := (phi_square q).1
    by_contra! h
    have := Nat.pow_lt_pow_left h (show (2 : ℕ) ≠ 0 by decide)
    omega
  let G := selbergG (fun p : ℕ => 1 / (p : ℝ))
    (levelFamily ((range n).filter (fun p => p.Prime ∧ ¬ p ∣ q)) n)
  have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have hqR : 0 < (q : ℝ) := by positivity
  have hw := weight_pos hn hA
  have hG : weight n A ≤ q * G := calc
    weight n A ≤ (q.totient : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hlog.le
    _ = (q : ℝ) * ((q.totient : ℝ) / q * Real.log n) := by field_simp
    _ ≤ (q : ℝ) * G := mul_le_mul_of_nonneg_left
      (totient_mul_log_le_selbergG n q (by omega) hq0.ne') hqR.le
  have hG0 : 0 < G := pos_of_mul_pos_right (hw.trans_le hG) hqR.le
  have hmain : (N : ℝ) / G * weight n A ≤ ((N * q : ℕ) : ℝ) := calc
    _ ≤ (N : ℝ) / G * (q * G) := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by push_cast; field_simp
  refine (mul_le_mul_of_nonneg_right (sifted_count u q N n hq0 hn) hw.le).trans ?_
  rw [add_mul]
  exact add_le_add hmain le_rfl

theorem bound_progression {n A q u v : ℕ} (hn : 2 ≤ n) (hA : 0 < A)
    (hq : 2 * A ^ 2 ≤ q) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ n ≤ p ∧ u ≤ p ∧ p ≤ v ∧ q ∣ p - u) :
    (P.card : ℝ) * weight n A ≤ ↑(v - u : ℕ) + ((n : ℝ) ^ 4 + 1) * weight n A := by
  let N := (v - u) / q
  let J := (range N).filter (fun j => (u + q * j).Prime ∧ n ≤ u + q * j)
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hsub : P ⊆ insert (u + q * N) (J.image (fun j => u + q * j)) := by
    intro p hpP
    obtain ⟨hpr, hl, hu, hv, j, hj⟩ := hp p hpP
    have hrep : u + q * j = p := by rw [← hj, Nat.add_sub_of_le hu]
    have hjle : j ≤ N := (Nat.le_div_iff_mul_le hq0).mpr (by rw [mul_comm, ← hj]; omega)
    rcases hjle.eq_or_lt with rfl | hjlt
    · exact mem_insert.mpr (Or.inl hrep.symm)
    · refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨j, ?_, hrep⟩))
      exact mem_filter.mpr ⟨mem_range.mpr hjlt, by rw [hrep]; exact ⟨hpr, hl⟩⟩
  have hc : (P.card : ℝ) ≤ (J.card : ℝ) + 1 := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  have hlen : ((N * q : ℕ) : ℝ) ≤ ((v - u : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (v - u) q
  have hs : (J.card : ℝ) * weight n A ≤ ↑(N * q : ℕ) + (n : ℝ) ^ 4 * weight n A :=
    weighted_sieve hn hA hq u N
  refine (mul_le_mul_of_nonneg_right hc (weight_pos hn hA).le).trans ?_
  linarith
end PrimeSquareSlices
end

/- Chords of the sum of the first 2k primes and growth of the square root. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

def mass (k : ℕ) := S (2 * k)

def jump (k : ℕ) := Nat.nth Nat.Prime (2 * k) + Nat.nth Nat.Prime (2 * k + 1)

def rt (k : ℕ) := (mass k).sqrt

theorem jump_mono : Monotone jump := by
  have hp : Monotone (Nat.nth Nat.Prime) := Nat.nth_monotone Nat.infinite_setOfPred_prime
  intro x y h
  exact Nat.add_le_add (hp (by omega)) (hp (by omega))

theorem mass_step (k : ℕ) : mass (k + 1) = mass k + jump k := by
  unfold mass S jump
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ]
  exact add_assoc _ _ _

theorem mass_strict : StrictMono mass := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [mass_step]
  exact Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.prime_nth_prime _).pos _)

theorem rt_mono : Monotone rt := fun _ _ h => Nat.sqrt_le_sqrt (mass_strict.monotone h)

theorem chord_add (x d : ℕ) :
    mass x + d * jump x ≤ mass (x + d) ∧
    mass (x + d) ≤ mass x + d * jump (x + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, mass_step (x + d), Nat.succ_mul, Nat.succ_mul, ← add_assoc,
      ← add_assoc (mass x) (d * jump (x + d + 1))]
    exact ⟨Nat.add_le_add ih.1 (jump_mono (by omega)),
      Nat.add_le_add (ih.2.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left d (jump_mono (by omega))) _)) (jump_mono (by omega))⟩

theorem chord {x y : ℕ} (h : x ≤ y) :
    mass x + (y - x) * jump x ≤ mass y ∧
    mass y ≤ mass x + (y - x) * jump y := by
  simpa only [Nat.add_sub_of_le h] using chord_add x (y - x)

theorem root_strict {x y : ℕ} (h : x < y) (hx : mass x = rt x ^ 2)
    (hy : mass y = rt y ^ 2) : rt x < rt y := by
  by_contra! h'
  have hlt := mass_strict h
  rw [hx, hy] at hlt
  exact hlt.not_ge (Nat.pow_le_pow_left h' 2)

theorem root_chord {x y : ℕ} (h : x ≤ y) (hx : mass x = rt x ^ 2)
    (hy : mass y = rt y ^ 2) :
    (y - x) * jump x ≤ (rt y - rt x) * (rt x + rt y) ∧
    (rt y - rt x) * (rt x + rt y) ≤ (y - x) * jump y := by
  have he : mass y = mass x + (rt y - rt x) * (rt x + rt y) := by
    rw [hx, hy]
    generalize hd : rt y - rt x = d
    have hd' : rt x + d = rt y := hd ▸ Nat.add_sub_of_le (rt_mono h)
    rw [← hd']
    ring
  have hc := chord h
  rw [he] at hc
  exact ⟨Nat.le_of_add_le_add_left hc.1, Nat.le_of_add_le_add_left hc.2⟩

theorem mass_floor (k : ℕ) : k * Nat.nth Nat.Prime k ≤ mass k := by
  unfold mass S
  rw [two_mul, sum_range_add]
  have hp : Monotone (Nat.nth Nat.Prime) := Nat.nth_monotone Nat.infinite_setOfPred_prime
  refine le_trans ?_ (Nat.le_add_left _ _)
  calc
    k * Nat.nth Nat.Prime k = ∑ _j ∈ range k, Nat.nth Nat.Prime k := by simp
    _ ≤ _ := sum_le_sum (fun j _ => hp (Nat.le_add_right _ j))

theorem index_le_root (k : ℕ) : k ≤ rt k := by
  apply Nat.le_sqrt.mpr
  exact (Nat.mul_le_mul_left k ((Nat.le_add_right k 2).trans (Nat.add_two_le_nth_prime k))).trans
    (mass_floor k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a235112.R1.lean#L17-L21 (via LTS Wiki)
theorem counting_nth_prime (k : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime k)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq k)

theorem prime_growth (B : ℕ) : ∀ᶠ k : ℕ in atTop, B * k ≤ Nat.nth Nat.Prime k := by
  have hp : Tendsto (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      exact_mod_cast (Nat.le_add_right k 2).trans (Nat.add_two_le_nth_prime k))
      tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hp
  filter_upwards [hp.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by simp)),
    hlog.eventually_ge_atTop (B * (Real.log 4 + 1))] with k hπ hlarge
  let p : ℝ := (Nat.nth Nat.Prime k : ℝ)
  have hlarge' : (B : ℝ) * (Real.log 4 + 1) ≤ Real.log p := hlarge
  have hlogp : 0 < Real.log p := Real.log_pos (by
    unfold p
    exact_mod_cast (Nat.prime_nth_prime k).one_lt)
  have hπ' : (k : ℝ) + 1 ≤ (Real.log 4 + 1) * p / Real.log p := by
    simpa [p, counting_nth_prime] using hπ
  have hbound : (B : ℝ) * k ≤ p := by
    apply le_of_mul_le_mul_right _ hlogp
    calc
      (B : ℝ) * k * Real.log p ≤ B * (((k : ℝ) + 1) * Real.log p) := by
        rw [mul_assoc]
        gcongr
        linarith
      _ ≤ B * ((Real.log 4 + 1) * p) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hlogp).mp hπ') (Nat.cast_nonneg B)
      _ ≤ p * Real.log p := by
        rw [← mul_assoc, mul_comm p]
        exact mul_le_mul_of_nonneg_right hlarge' (Nat.cast_nonneg _)
  unfold p at hbound
  exact_mod_cast hbound

theorem root_growth (B : ℕ) : ∀ᶠ k : ℕ in atTop, B * k ≤ rt k := by
  filter_upwards [prime_growth (B ^ 2)] with k hk
  apply Nat.le_sqrt.mpr
  calc
    B * k * (B * k) = k * (B ^ 2 * k) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left k hk).trans (mass_floor k)

theorem jump_lower {x B : ℕ} (hpos : 0 < x) (hx : mass x = rt x ^ 2)
    (hB : B * x ≤ rt x) : B * rt x ≤ jump x := by
  have h : mass x ≤ x * jump x := by
    have hc := (chord (Nat.zero_le x)).2
    have hz : mass 0 = 0 := by simp [mass, S]
    simpa [hz] using hc
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    x * (B * rt x) = B * x * rt x := by ring
    _ ≤ rt x * rt x := Nat.mul_le_mul_right _ hB
    _ = mass x := by rw [hx, pow_two]
    _ ≤ _ := h
end PrimeSquareSlices
end

/- Within a block the rational slopes of all chords from the first hit coincide. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

def block (n x : ℕ) := x / n ^ 8 + jump x / n ^ 14

theorem block_mono (n : ℕ) : Monotone (block n) := by
  intro x y h
  exact Nat.add_le_add (Nat.div_le_div_right h) (Nat.div_le_div_right (jump_mono h))

structure Good (n B x : ℕ) : Prop where
  lower : n ^ 37 ≤ x
  upper : x ≤ n ^ 40
  slow : jump x ≤ n ^ 43
  sq : mass x = rt x ^ 2
  prime : (rt x).Prime
  high : rt x ≤ n ^ 40
  steep : 3 * B * x ≤ rt x

theorem div_gap {d x y : ℕ} (hd : 0 < d) (he : x / d = y / d) : y - x ≤ d := by
  have hy := Nat.mod_add_div y d
  rw [← he] at hy
  have hx := Nat.mul_div_le x d
  have hr := Nat.mod_lt y hd
  omega

theorem block_gap {n x y : ℕ} (hn : 2 ≤ n) (h : x ≤ y)
    (hw : block n x = block n y) : y - x ≤ n ^ 8 ∧ jump y ≤ jump x + n ^ 14 := by
  have ha : x / n ^ 8 ≤ y / n ^ 8 := Nat.div_le_div_right h
  have hb : jump x / n ^ 14 ≤ jump y / n ^ 14 := Nat.div_le_div_right (jump_mono h)
  unfold block at hw
  have hx := div_gap (show 0 < n ^ 8 by positivity) (show x / n ^ 8 = y / n ^ 8 by omega)
  have hg := div_gap (show 0 < n ^ 14 by positivity)
    (show jump x / n ^ 14 = jump y / n ^ 14 by omega)
  omega

theorem bounded_block {n B x : ℕ} (hn : 2 ≤ n) (hx : Good n B x) :
    block n x ≤ 2 * n ^ 32 := by
  have hx' : x / n ^ 8 ≤ n ^ 32 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (show 0 < n ^ 8 by positivity)).2
    rw [Nat.succ_mul, ← pow_add]
    exact lt_of_le_of_lt hx.upper (Nat.lt_add_of_pos_right (by positivity))
  have hg : jump x / n ^ 14 ≤ n ^ 32 := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (show 0 < n ^ 14 by positivity)).2
    rw [Nat.succ_mul, ← pow_add]
    exact lt_of_le_of_lt (hx.slow.trans (Nat.pow_le_pow_right (by omega) (by decide)))
      (Nat.lt_add_of_pos_right (by positivity))
  exact (Nat.add_le_add hx' hg).trans (two_mul _).ge

structure Short (n p g v h : ℕ) : Prop where
  run : h ≤ n ^ 8
  rise : v ≤ n ^ 14
  below : h * g ≤ v * (2 * p + n ^ 14)
  above : 2 * p * v ≤ h * (g + n ^ 14)

theorem short_of_block {n B x y : ℕ} (hn : 2 ≤ n) (hx : Good n B x) (hy : Good n B y)
    (h : x ≤ y) (hw : block n x = block n y) :
    Short n (rt x) (jump x) (rt y - rt x) (y - x) := by
  obtain ⟨hh, hg⟩ := block_gap hn h hw
  obtain ⟨lo, hi⟩ := root_chord h hx.sq hy.sq
  have hp := hx.lower.trans (index_le_root x)
  have hr : rt y - rt x ≤ n ^ 14 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n ^ 37 by positivity)
    calc
      (rt y - rt x) * n ^ 37 ≤ (rt y - rt x) * (rt x + rt y) :=
        Nat.mul_le_mul_left _ (hp.trans (Nat.le_add_right _ _))
      _ ≤ (y - x) * jump y := hi
      _ ≤ n ^ 8 * n ^ 43 := Nat.mul_le_mul hh hy.slow
      _ = n ^ 14 * n ^ 37 := by rw [← pow_add, ← pow_add]
  have hxy := rt_mono h
  refine ⟨hh, hr, lo.trans (Nat.mul_le_mul_left _ (by omega)), ?_⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (show 2 * rt x ≤ rt x + rt y by omega)).trans
    (hi.trans (Nat.mul_le_mul_left _ hg))

theorem short_compare {n p g v h w k : ℕ} (hn : 2 ≤ n) (hp : n ^ 37 ≤ p)
    (hv : Short n p g v h) (hw : Short n p g w k) : v * k ≤ w * h := by
  have he : n ^ 14 * h * (w + k) < 2 * p := by
    have hk : k ≤ n ^ 14 := hw.run.trans (Nat.pow_le_pow_right (by omega) (by decide))
    calc
      n ^ 14 * h * (w + k) ≤ n ^ 14 * n ^ 8 * (n ^ 14 + n ^ 14) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hv.run) (Nat.add_le_add hw.rise hk)
      _ = 2 * n ^ 36 := by ring
      _ < 2 * n ^ 37 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_right (by omega) (by decide)) (by decide)
      _ ≤ 2 * p := Nat.mul_le_mul_left _ hp
  have hc : 2 * p * (v * k) < 2 * p * (w * h + 1) := calc
    2 * p * (v * k) = 2 * p * v * k := by ring
    _ ≤ h * (g + n ^ 14) * k := Nat.mul_le_mul_right _ hv.above
    _ = k * g * h + n ^ 14 * h * k := by ring
    _ ≤ w * (2 * p + n ^ 14) * h + n ^ 14 * h * k :=
      Nat.add_le_add (Nat.mul_le_mul_right h hw.below) le_rfl
    _ = 2 * p * (w * h) + n ^ 14 * h * (w + k) := by ring
    _ < 2 * p * (w * h + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left he _
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hc)

theorem short_steep {n B x v h : ℕ} (hn : 2 ≤ n) (hx : Good n B x)
    (hs : Short n (rt x) (jump x) v h) : B * h ≤ v := by
  have hpos : 0 < x := lt_of_lt_of_le (by positivity) hx.lower
  have hp := hx.lower.trans (index_le_root x)
  have hsmall : n ^ 14 ≤ rt x := (Nat.pow_le_pow_right (by omega) (by decide)).trans hp
  have ht := jump_lower hpos hx.sq hx.steep
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3 * rt x from Nat.mul_pos (by decide) hx.prime.pos)
  calc
    B * h * (3 * rt x) = h * (3 * B * rt x) := by ring
    _ ≤ h * jump x := Nat.mul_le_mul_left _ ht
    _ ≤ v * (2 * rt x + n ^ 14) := hs.below
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem modulus {v h B : ℕ} (hh : 0 < h) (hv : B * h ≤ v) :
    ∃ q : ℕ, B ≤ q ∧ ∀ w k : ℕ, v * k = w * h → q ∣ w := by
  let d := v.gcd h
  have hd : 0 < d := Nat.gcd_pos_of_pos_right v hh
  have h₁ : d ∣ v := Nat.gcd_dvd_left v h
  have h₂ : d ∣ h := Nat.gcd_dvd_right v h
  refine ⟨v / d, (Nat.le_div_iff_mul_le hd).mpr
    ((Nat.mul_le_mul_left _ (Nat.le_of_dvd hh h₂)).trans hv), ?_⟩
  intro w k he
  have hc : Nat.Coprime (v / d) (h / d) := Nat.coprime_div_gcd_div_gcd hd
  apply hc.dvd_of_dvd_mul_right
  refine ⟨k, Nat.eq_of_mul_eq_mul_right hd ?_⟩
  calc
    w * (h / d) * d = w * h := by rw [mul_assoc, Nat.div_mul_cancel h₂]
    _ = v * k := he.symm
    _ = v / d * k * d := by rw [mul_right_comm, Nat.div_mul_cancel h₁]
end PrimeSquareSlices
end

/- Count within each block, then telescope the lengths of the root intervals. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

theorem block_modulus {n B a : ℕ} {s : Finset ℕ} (hn : 2 ≤ n)
    (hg : ∀ x ∈ s, Good n B x) (ha : a ∈ s) (hle : ∀ x ∈ s, a ≤ x)
    (hw : ∀ x ∈ s, block n a = block n x) :
    ∃ q : ℕ, B ≤ q ∧ ∀ x ∈ s, q ∣ rt x - rt a := by
  by_cases ht : ∃ y ∈ s, a < y
  · obtain ⟨y, hy, hay⟩ := ht
    have sy := short_of_block hn (hg a ha) (hg y hy) hay.le (hw y hy)
    obtain ⟨q, hq, hc⟩ := modulus (Nat.sub_pos_of_lt hay) (short_steep hn (hg a ha) sy)
    refine ⟨q, hq, ?_⟩
    intro x hx
    have sx := short_of_block hn (hg a ha) (hg x hx) (hle x hx) (hw x hx)
    have hp := (hg a ha).lower.trans (index_le_root a)
    exact hc _ (x - a) (le_antisymm (short_compare hn hp sy sx) (short_compare hn hp sx sy))
  · refine ⟨B, le_rfl, ?_⟩
    intro x hx
    have h : x = a := le_antisymm (not_lt.mp (fun h => ht ⟨x, hx, h⟩)) (hle x hx)
    simp [h]

theorem bound_block {n A a v : ℕ} {s : Finset ℕ} (hn : 2 ≤ n) (hA : 0 < A)
    (hg : ∀ x ∈ s, Good n (2 * A ^ 2) x) (ha : a ∈ s) (hle : ∀ x ∈ s, a ≤ x)
    (hw : ∀ x ∈ s, block n a = block n x) (hv : ∀ x ∈ s, rt x ≤ v) :
    (s.card : ℝ) * weight n A ≤ (v : ℝ) - rt a + ((n : ℝ) ^ 4 + 1) * weight n A := by
  obtain ⟨q, hq, hdiv⟩ := block_modulus hn hg ha hle hw
  have hinj : Set.InjOn rt s := by
    intro x hx y hy he
    apply mass_strict.injective
    rw [(hg x hx).sq, (hg y hy).sq, he]
  have h := bound_progression hn hA hq (u := rt a) (v := v) (s.image rt) (by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    have hl : n ≤ rt x :=
      (Nat.le_self_pow (by decide : (37 : ℕ) ≠ 0) n).trans ((hg x hx).lower.trans (index_le_root x))
    exact ⟨(hg x hx).prime, hl, rt_mono (hle x hx), hv x hx, hdiv x hx⟩)
  rwa [card_image_of_injOn hinj, Nat.cast_sub (hv a ha)] at h

theorem sum_blocks {n A : ℕ} (hn : 2 ≤ n) (hA : 0 < A) (W : ℕ) :
    ∀ (s : Finset ℕ) (v : ℕ), (∀ x ∈ s, Good n (2 * A ^ 2) x) →
    (∀ x ∈ s, block n x < W) → (∀ x ∈ s, rt x ≤ v) →
    (s.card : ℝ) * weight n A ≤ (v : ℝ) + W * ((n : ℝ) ^ 4 + 1) * weight n A := by
  induction W with
  | zero =>
    intro s v _ hw _
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => Nat.not_lt_zero _ (hw x hx)
    simp [he]
  | succ W ih =>
    intro s v hg hw hv
    let t := s.filter (fun x => block n x = W)
    let r := s.filter (fun x => ¬ block n x = W)
    have hcard : t.card + r.card = s.card := card_filter_add_card_filter_not (fun x => block n x = W)
    have hrg : ∀ x ∈ r, Good n (2 * A ^ 2) x := fun x hx => hg x (mem_filter.mp hx).1
    have hrw : ∀ x ∈ r, block n x < W := by
      intro x hx
      obtain ⟨hxs, he⟩ := mem_filter.mp hx
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (hw x hxs)) he
    have hcut : ∃ u : ℕ, (∀ x ∈ r, rt x ≤ u) ∧
        (t.card : ℝ) * weight n A ≤ (v : ℝ) - u + ((n : ℝ) ^ 4 + 1) * weight n A := by
      by_cases ht : t.Nonempty
      · let a := t.min' ht
        have ha : a ∈ t := min'_mem t ht
        have haw : block n a = W := (mem_filter.mp ha).2
        refine ⟨rt a, ?_, bound_block hn hA (fun x hx => hg x (mem_filter.mp hx).1) ha
          (fun x hx => min'_le t x hx) (fun x hx => haw.trans (mem_filter.mp hx).2.symm)
          (fun x hx => hv x (mem_filter.mp hx).1)⟩
        intro x hx
        apply rt_mono
        exact le_of_not_ge fun h => (hrw x hx).not_ge (haw ▸ block_mono n h)
      · refine ⟨v, fun x hx => hv x (mem_filter.mp hx).1, ?_⟩
        rw [not_nonempty_iff_eq_empty.mp ht, card_empty, Nat.cast_zero, zero_mul, sub_self, zero_add]
        exact mul_nonneg (by positivity) (weight_pos hn hA).le
    obtain ⟨u, hu, ht⟩ := hcut
    have hr := ih r u hrg hrw hu
    rw [← hcard, Nat.cast_add, Nat.cast_succ]
    linarith
end PrimeSquareSlices
end

/- Discard short ends of the index interval and control the total error from the sieve. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

def hits (m : ℕ) := (Icc 1 m).filter
  (fun k => ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ p ^ 2 = S (2 * k))

theorem hit_spec {m x : ℕ} (hx : x ∈ hits m) :
    x ≤ m ∧ (rt x).Prime ∧ rt x ≤ m ∧ mass x = rt x ^ 2 := by
  obtain ⟨hx, p, hpr, hp, he⟩ := mem_filter.mp hx
  have hm : mass x = p ^ 2 := he.symm
  have hr : rt x = p := by rw [rt, hm, pow_two, Nat.sqrt_eq]
  rw [hr]
  exact ⟨(mem_Icc.mp hx).2, hpr, hp, hm⟩

def core (n m : ℕ) := (hits m).filter (fun x => n ^ 37 ≤ x ∧ jump x ≤ n ^ 43)

theorem trim {m n : ℕ} (hn : 2 ≤ n) (hm : m ≤ n ^ 40) :
    (hits m).card ≤ (core n m).card + n ^ 37 + (n ^ 37 + 1) := by
  by_cases h : (hits m).Nonempty
  · let t := (hits m).max' h
    have ht := hit_spec (max'_mem (hits m) h)
    have hmT : mass t ≤ n ^ 37 * n ^ 43 := by
      have he : mass t = rt t ^ 2 := ht.2.2.2
      rw [he, ← pow_add]
      exact (Nat.pow_le_pow_left (ht.2.2.1.trans hm) 2).trans (by rw [← pow_mul])
    have hsub : hits m ⊆ core n m ∪ range (n ^ 37) ∪ Icc (t - n ^ 37) t := by
      intro x hx
      have hxt : x ≤ t := le_max' (hits m) x hx
      rw [mem_union, mem_union, mem_range, mem_Icc]
      by_cases hlo : n ^ 37 ≤ x
      · by_cases hslow : jump x ≤ n ^ 43
        · exact Or.inl (Or.inl (mem_filter.mpr ⟨hx, hlo, hslow⟩))
        · have he : t - x ≤ n ^ 37 := by
            apply Nat.le_of_mul_le_mul_right _ (show 0 < n ^ 43 by positivity)
            calc
              (t - x) * n ^ 43 ≤ (t - x) * jump x :=
                Nat.mul_le_mul_left _ (not_le.mp hslow).le
              _ ≤ mass x + (t - x) * jump x := Nat.le_add_left _ _
              _ ≤ mass t := (chord hxt).1
              _ ≤ _ := hmT
          exact Or.inr ⟨by omega, hxt⟩
      · exact Or.inl (Or.inr (not_le.mp hlo))
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · simpa only [card_range] using card_union_le (core n m) (range (n ^ 37))
    · rw [Nat.card_Icc]; omega
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

theorem accounted {n : ℝ} (hn : 1 ≤ n) :
    (2 * n ^ 32 + 1) * (n ^ 4 + 1) + n ^ 37 + (n ^ 37 + 1) ≤ 9 * n ^ 37 := by
  have hn32 := one_le_pow₀ hn (n := 32)
  have hn4 := one_le_pow₀ hn (n := 4)
  have hn37 := one_le_pow₀ hn (n := 37)
  have hh : (2 * n ^ 32 + 1) * (n ^ 4 + 1) ≤ 6 * n ^ 37 := calc
    _ ≤ (3 * n ^ 32) * (2 * n ^ 4) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    _ = 6 * n ^ 36 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by decide)) (by norm_num)
  linarith

theorem weighted_total {n m A : ℕ} (hn : 2 ≤ n) (hA : 0 < A) (hm : m ≤ n ^ 40)
    (hsteep : ∀ x : ℕ, n ^ 37 ≤ x → 3 * (2 * A ^ 2) * x ≤ rt x) :
    ((hits m).card : ℝ) * weight n A ≤ m + 9 * (n : ℝ) ^ 37 * weight n A := by
  have hg : ∀ x ∈ core n m, Good n (2 * A ^ 2) x := by
    intro x hx
    obtain ⟨hx, hl, hs⟩ := mem_filter.mp hx
    obtain ⟨hxm, hp, hu, he⟩ := hit_spec hx
    exact ⟨hl, hxm.trans hm, hs, he, hp, hu.trans hm, hsteep x hl⟩
  have hc := sum_blocks hn hA (2 * n ^ 32 + 1) (core n m) m hg
    (fun x hx => Nat.lt_succ_of_le (bounded_block hn (hg x hx)))
    (fun _ hx => (hit_spec (mem_filter.mp hx).1).2.2.1)
  have he : ((hits m).card : ℝ) ≤ ((core n m).card : ℝ) + n ^ 37 + ((n : ℝ) ^ 37 + 1) := by
    exact_mod_cast trim hn hm
  have hw := (weight_pos hn hA).le
  have hcost := mul_le_mul_of_nonneg_right
    (accounted (n := (n : ℝ)) (by exact_mod_cast (show 1 ≤ n by omega))) hw
  push_cast at hc
  exact (mul_le_mul_of_nonneg_right he hw).trans (by linarith)
end PrimeSquareSlices
end

/- Choice of scale and the little o estimate for roots at most m. -/
noncomputable section
open Finset Filter Asymptotics MathOverflow434111
open scoped Classical Topology
namespace PrimeSquareSlices

def scale (m : ℕ) := Nat.nthRoot 40 m + 1

theorem scale_tends : Tendsto scale atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b ^ 40)] with m hm
  exact ((Nat.le_nthRoot_iff (by decide : (40 : ℕ) ≠ 0)).mpr hm).trans (Nat.le_succ _)

theorem scale_le {m : ℕ} (hscale : 2 ^ 40 ≤ scale m) : scale m ^ 39 ≤ m := by
  have hlo : 1 ≤ Nat.nthRoot 40 m := by unfold scale at hscale; omega
  have hpos : 0 < scale m := by unfold scale; omega
  have htop : scale m ≤ 2 * Nat.nthRoot 40 m := by unfold scale; omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    scale m ^ 39 * scale m = scale m ^ 40 := by rw [← pow_succ]
    _ ≤ (2 * Nat.nthRoot 40 m) ^ 40 := Nat.pow_le_pow_left htop _
    _ = (Nat.nthRoot 40 m) ^ 40 * 2 ^ 40 := by rw [mul_pow, mul_comm]
    _ ≤ m * scale m := Nat.mul_le_mul (Nat.pow_nthRoot_le (.inl (by decide))) hscale

theorem twice_total {n m A : ℕ} (hn : 2 ≤ n) (hA : 0 < A) (ha : 9 * A ≤ n)
    (hm : m ≤ n ^ 40) (hl : n ^ 39 ≤ m)
    (hsteep : ∀ x : ℕ, n ^ 37 ≤ x → 3 * (2 * A ^ 2) * x ≤ rt x) :
    ((hits m).card : ℝ) * weight n A ≤ 2 * m := by
  have hnR : (0 : ℝ) < n := by positivity
  have hr : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hnR]
  have hbudget : 9 * (n : ℝ) ^ 37 * weight n A ≤ m := calc
    _ = (9 * A) * (n : ℝ) ^ 37 * Real.log n := by unfold weight; ring
    _ ≤ (n : ℝ) * n ^ 37 * n := by
      have har : 9 * (A : ℝ) ≤ n := by exact_mod_cast ha
      have hlog := (Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)).le
      exact mul_le_mul (mul_le_mul_of_nonneg_right har (by positivity)) hr hlog (by positivity)
    _ = (n : ℝ) ^ 39 := by ring
    _ ≤ _ := by exact_mod_cast hl
  linarith [weighted_total hn hA hm hsteep]

theorem hits_small :
    (fun m : ℕ => ((hits m).card : ℝ)) =o[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m)) := by
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨A, hA⟩ := exists_nat_gt (160 / ε)
  have hA0 : 0 < A := by
    exact_mod_cast (show (0 : ℝ) < A from lt_trans (by positivity) hA)
  have hbig : (160 : ℝ) ≤ ε * A := by simpa [mul_comm] using ((div_lt_iff₀ hε).mp hA).le
  obtain ⟨K, hK⟩ := eventually_atTop.1 (root_growth (3 * (2 * A ^ 2)))
  filter_upwards [eventually_ge_atTop 2, scale_tends.eventually_ge_atTop 2,
    scale_tends.eventually_ge_atTop (2 ^ 40), scale_tends.eventually_ge_atTop (9 * A),
    scale_tends.eventually_ge_atTop K] with m hm2 hn2 hn40 ha hk
  let n := scale m
  have hm : m ≤ n ^ 40 := (Nat.lt_pow_nthRoot_add_one (by decide : (40 : ℕ) ≠ 0) m).le
  have hst : ∀ x : ℕ, n ^ 37 ≤ x → 3 * (2 * A ^ 2) * x ≤ rt x := fun x hx =>
    hK x (hk.trans ((Nat.le_self_pow (by decide : (37 : ℕ) ≠ 0) n).trans hx))
  have hb := twice_total hn2 hA0 ha hm (scale_le hn40) hst
  have hmR : 1 < (m : ℝ) := by exact_mod_cast hm2
  have hlm := Real.log_pos hmR
  have hlog : Real.log m ≤ 40 * Real.log n := by
    have hm' : (m : ℝ) ≤ (n : ℝ) ^ 40 := by exact_mod_cast hm
    simpa [Real.log_pow] using Real.log_le_log (by linarith : 0 < (m : ℝ)) hm'
  have hc : (0 : ℝ) ≤ (hits m).card := Nat.cast_nonneg _
  simp only [Real.norm_eq_abs, abs_of_nonneg hc,
    abs_of_nonneg (show (0 : ℝ) ≤ m / (2 * Real.log m) by positivity)]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2 * Real.log m)]
  apply le_of_mul_le_mul_right _ (show 0 < (A : ℝ) by positivity)
  calc
    _ ≤ ((hits m).card : ℝ) * (2 * (40 * Real.log n)) * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog (by norm_num)) hc) (by positivity)
    _ = 80 * (((hits m).card : ℝ) * weight n A) := by unfold weight; ring
    _ ≤ 80 * (2 * m) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = 160 * (m : ℝ) := by ring
    _ ≤ ε * A * m := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = ε * m * A := by ring
end PrimeSquareSlices
end

namespace PrimePowerCount

open MathOverflow434111 Filter Asymptotics Finset
open scoped Topology Classical Nat.Prime

/- The estimate for exponents at least three is due to @JJYYY-JJY. We drop the residue restriction in the final counting argument. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ef64575e28027599f213e330bb2b0ac4aefb7e28/reductions/MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R1.H1.R1.H2.R1.lean#L15-L335
private theorem primeCounting_nth (n : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]
  change Nat.primeCounting' (Nat.nth Nat.Prime n) + _ = _
  simp

private theorem nth_prime_upper : ∃ B > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) ≤
      B * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by
  let B : ℝ := 2 / Real.log 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hnT : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hpT : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by exact_mod_cast (Nat.add_two_le_nth_prime n).trans' (Nat.le_add_right n 2))
      tendsto_natCast_atTop_atTop
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 4 by positivity)
  refine ⟨4 * B, by positivity, ?_⟩
  filter_upwards [hpT.eventually hlog, hpT.eventually_ge_atTop 4,
    hnT.eventually_ge_atTop (2 * B)] with n hsmall hlarge hn
  let p : ℝ := Nat.nth Nat.Prime n
  have hp4 : 4 ≤ p := hlarge
  have hp : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hsmall' : Real.log p ≤ Real.log 2 / 4 * p := by
    simpa [p, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (Real.log_pos hp1)] using hsmall
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogadd : Real.log (p + 1) ≤ p * Real.log 2 / 2 := calc
    Real.log (p + 1) ≤ Real.log (2 * p) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp.ne'
    _ ≤ p * Real.log 2 / 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp4) hl2.le]
  have hcheb : (p * Real.log 2 - Real.log (p + 1)) / Real.log p ≤ (n : ℝ) + 1 := by
    simpa [p, primeCounting_nth] using Chebyshev.pi_ge (Nat.nth Nat.Prime n)
  have hlogp := Real.log_pos hp1
  have hearly : p ≤ B * ((n : ℝ) + 1) * Real.log p := by
    have hmul := (div_le_iff₀ hlogp).mp hcheb
    dsimp [B]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl2]
    linarith
  have hl := Real.log_le_rpow_div hp.le (show (0 : ℝ) < 1 / 2 by norm_num)
  have hsq : p ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) = p := by
    rw [← Real.rpow_add hp, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hrpos := Real.rpow_pos_of_pos hp (1 / 2 : ℝ)
  have hnn : 0 ≤ (n : ℝ) + 1 := by positivity
  have hs : p ^ (1 / 2 : ℝ) ≤ 2 * B * ((n : ℝ) + 1) := by
    apply (mul_le_mul_iff_right₀ hrpos).mp
    rw [hsq]
    calc p ≤ B * ((n : ℝ) + 1) * Real.log p := hearly
      _ ≤ B * ((n : ℝ) + 1) * (p ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hl (mul_nonneg hB.le hnn)
      _ = _ := by ring
  have hps : Real.log p ≤ 4 * Real.log ((n : ℝ) + 1) := by
    have hle : 2 * B * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ (2 : ℕ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) hnn]
    have hrl := Real.log_le_log hrpos (hs.trans hle)
    rw [Real.log_rpow hp, Real.log_pow] at hrl
    norm_num at hrl
    linarith
  calc p ≤ B * ((n : ℝ) + 1) * Real.log p := hearly
    _ ≤ B * ((n : ℝ) + 1) * (4 * Real.log ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hps (mul_nonneg hB.le hnn)
    _ = _ := by ring

private theorem strictMono_S : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [S, S, Finset.sum_range_succ]
  have := Nat.add_two_le_nth_prime n
  omega

private theorem S_even_lower (k : ℕ) : k ^ 2 ≤ S (2 * k) := by
  have hsub : Finset.Ico k (2 * k) ⊆ Finset.range (2 * k) := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  calc k ^ 2 = ∑ _i ∈ Finset.Ico k (2 * k), k := by
        simp [Nat.card_Ico, show 2 * k - k = k by omega, pow_two]
    _ ≤ ∑ i ∈ Finset.Ico k (2 * k), Nat.nth Nat.Prime i := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.mem_Ico.mp hi).1.trans (Nat.le_add_right i 2 |>.trans (Nat.add_two_le_nth_prime i))
    _ ≤ S (2 * k) := Finset.sum_le_sum_of_subset hsub

private theorem S_even_growth : ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    (k : ℝ) ^ 2 ≤ (S (2 * k) : ℝ) ∧
    (S (2 * k) : ℝ) ≤ C * (k : ℝ) ^ 2 * Real.log k := by
  obtain ⟨B, hB, hb⟩ := nth_prime_upper
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  refine ⟨16 * B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 2)] with k hk
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hn : N ≤ 2 * k - 1 := by omega
  have hnum : (↑(2 * k - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by
    exact_mod_cast (show 2 * k - 1 + 1 = 2 * k by omega)
  have hlog : Real.log (2 * (k : ℝ)) ≤ 2 * Real.log k := by
    have hreal : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have h := Real.log_le_log (show 0 < 2 * (k : ℝ) by positivity)
      (show 2 * (k : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) by
        nlinarith [mul_nonneg (sub_nonneg.mpr hreal) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hsum : S (2 * k) ≤ (2 * k) * Nat.nth Nat.Prime (2 * k - 1) := by
    unfold S
    calc ∑ i ∈ Finset.range (2 * k), Nat.nth Nat.Prime i
        ≤ ∑ _i ∈ Finset.range (2 * k), Nat.nth Nat.Prime (2 * k - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by
            have := Finset.mem_range.mp hi
            omega)
      _ = _ := by simp
  refine ⟨by exact_mod_cast S_even_lower k, ?_⟩
  have hpn := hN _ hn
  rw [hnum] at hpn
  calc (S (2 * k) : ℝ) ≤ 2 * (k : ℝ) * (Nat.nth Nat.Prime (2 * k - 1) : ℝ) := by
        exact_mod_cast hsum
    _ ≤ 2 * (k : ℝ) * (B * (2 * (k : ℝ)) * Real.log (2 * (k : ℝ))) := by gcongr
    _ ≤ 2 * (k : ℝ) * (B * (2 * (k : ℝ)) * (2 * Real.log k)) := by gcongr
    _ ≤ _ := by
      have hklog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      rw [show 2 * (k : ℝ) * (B * (2 * (k : ℝ)) * (2 * Real.log k)) =
        8 * B * (k : ℝ) ^ 2 * Real.log k by ring]
      gcongr
      linarith

private theorem S_even_subpower {d : ℝ} (hd : 0 < d) : ∀ᶠ m : ℕ in atTop,
    (S (2 * m) : ℝ) ≤ (m : ℝ) ^ (2 + d) := by
  obtain ⟨C, hC, hg⟩ := S_even_growth
  have hl := (isLittleO_log_rpow_atTop hd).bound (inv_pos.mpr hC)
  have hl' := tendsto_natCast_atTop_atTop.eventually hl
  filter_upwards [hg, hl', eventually_ge_atTop 2] with m hm hlog hm2
  have hx : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hlog' : Real.log (m : ℝ) ≤ C⁻¹ * (m : ℝ) ^ d := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx.le),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)] using hlog
  have hcancel : C * Real.log (m : ℝ) ≤ (m : ℝ) ^ d := by
    calc C * Real.log (m : ℝ) ≤ C * (C⁻¹ * (m : ℝ) ^ d) := by gcongr
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  calc (S (2 * m) : ℝ) ≤ C * (m : ℝ) ^ 2 * Real.log m := hm.2
    _ = (m : ℝ) ^ 2 * (C * Real.log m) := by ring
    _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ d := by gcongr
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity : 0 < (m : ℝ))]
      norm_num

private theorem S_even_coarse : ∀ᶠ m : ℕ in atTop,
    (S (2 * m) : ℝ) ≤ (m : ℝ) ^ (5 / 2 : ℝ) := by
  rw [← show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num]
  exact S_even_subpower (show (0 : ℝ) < 1 / 2 by norm_num)

private theorem high_power_box {m p a : ℕ} (hm : 2 ≤ m) (hp : 2 ≤ p) (ha : 3 ≤ a)
    (hpow : ((p ^ a : ℕ) : ℝ) ≤ (m : ℝ) ^ (5 / 2 : ℝ)) :
    (p : ℝ) ≤ (m : ℝ) ^ (5 / 6 : ℝ) ∧
      (a : ℝ) ≤ (5 / 2 / Real.log 2) * Real.log m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hp3a : (p : ℝ) ^ (3 : ℕ) ≤ ((p ^ a : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < p) ha
  have hp3 := hp3a.trans hpow
  have heq : ((m : ℝ) ^ (5 / 6 : ℝ)) ^ (3 : ℕ) = (m : ℝ) ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]
    norm_num
  have htwoa : (2 : ℝ) ^ a ≤ ((p ^ a : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_left hp a
  have htwo := htwoa.trans hpow
  have hlog := Real.log_le_log (show 0 < (2 : ℝ) ^ a by positivity) htwo
  rw [Real.log_pow, Real.log_rpow hmpos] at hlog
  refine ⟨le_of_not_gt fun ht => (not_lt_of_ge hp3) ?_, ?_⟩
  · rw [← heq]
    exact pow_lt_pow_left₀ ht (Real.rpow_nonneg hmpos.le _) (by decide)
  · rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    exact hlog

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R1.H1.R1.H2.R1.lean#L186-L233 (via LTS Wiki)
private theorem higher_count_upper : ∃ K > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    (((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card : ℝ) ≤ K * (m : ℝ) ^ (5 / 6 : ℝ) * Real.log m := by
  classical
  let D : ℝ := 5 / 2 / Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨2 * (D + (Real.log 2)⁻¹), by positivity, ?_⟩
  filter_upwards [S_even_coarse, eventually_ge_atTop 2] with m hm hm2
  let Q : ℝ := (m : ℝ) ^ (5 / 6 : ℝ)
  let T : ℝ := D * Real.log (m : ℝ)
  let ixs := (Finset.Icc 1 m).filter fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k)
  let box := (Finset.range (⌊Q⌋₊ + 1)) ×ˢ (Finset.range (⌊T⌋₊ + 1))
  have hi : Function.Injective (fun k : ℕ => S (2 * k)) :=
    strictMono_S.injective.comp (fun a b h => by omega)
  have hsub : ixs.image (fun k => S (2 * k)) ⊆ box.image (fun q => q.1 ^ q.2) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hk, p, a, hp, ha, hpa⟩ := Finset.mem_filter.mp hk
    have hkm := (Finset.mem_Icc.mp hk).2
    have hS : (S (2 * k) : ℝ) ≤ (S (2 * m) : ℝ) := by
      exact_mod_cast strictMono_S.monotone (Nat.mul_le_mul_left 2 hkm)
    obtain ⟨hpb, hab⟩ := high_power_box hm2 hp.two_le ha (by simpa [hpa] using hS.trans hm)
    exact Finset.mem_image.mpr ⟨(p, a), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpb)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hab))⟩, hpa⟩
  have hc : ((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card ≤ (⌊Q⌋₊ + 1) * (⌊T⌋₊ + 1) := by
    change ixs.card ≤ _
    rw [← Finset.card_image_of_injective ixs hi]
    calc _ ≤ (box.image (fun q => q.1 ^ q.2)).card := Finset.card_le_card hsub
      _ ≤ box.card := Finset.card_image_le
      _ = _ := by simp [box]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hf : 1 ≤ Q := Real.one_le_rpow hm1 (by norm_num)
  have hlog := (Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ m by exact_mod_cast hm2))
  have hg : 1 ≤ (Real.log 2)⁻¹ * Real.log m := by
    rwa [inv_mul_eq_div, le_div_iff₀ hl2, one_mul]
  have hT : 0 ≤ T := mul_nonneg hD.le (Real.log_nonneg hm1)
  have hQ : (↑⌊Q⌋₊ : ℝ) + 1 ≤ 2 * Q := by linarith [Nat.floor_le (zero_le_one.trans hf)]
  have hT' : (↑⌊T⌋₊ : ℝ) + 1 ≤ (D + (Real.log 2)⁻¹) * Real.log m := by
    rw [add_mul]
    change (↑⌊T⌋₊ : ℝ) + 1 ≤ T + _
    exact add_le_add (Nat.floor_le hT) hg
  calc (((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card : ℝ) ≤ (↑⌊Q⌋₊ + 1) * (↑⌊T⌋₊ + 1) := by exact_mod_cast hc
    _ ≤ (2 * Q) * ((D + (Real.log 2)⁻¹) * Real.log m) := by gcongr
    _ = _ := by ring

private theorem higher_compare :
    (fun x : ℝ => x ^ (5 / 6 : ℝ) * Real.log x) =o[atTop]
      (fun x => x / Real.log x) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 6 by norm_num)).tendsto_div_nhds_zero
  apply (isLittleO_iff_tendsto' ?_).mpr
  · apply hlog.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx' : 0 < x := by linarith
    have hxpow := Real.rpow_pos_of_pos hx' (1 / 6 : ℝ)
    have hxl := Real.log_pos hx
    rw [Real.rpow_two]
    have hprod : x ^ (5 / 6 : ℝ) * x ^ (1 / 6 : ℝ) = x := by
      rw [← Real.rpow_add hx', show (5 / 6 : ℝ) + 1 / 6 = 1 by norm_num, Real.rpow_one]
    field_simp [hx'.ne', hxpow.ne', hxl.ne']
    linear_combination -hprod
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx)
    exact fun he => False.elim (hpos.ne' he)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R1.H1.R1.H2.R1.lean#L254-L268 (via LTS Wiki)
private theorem higher_count_negligible :
    (fun m : ℕ => (((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card : ℝ)) =o[atTop]
      (fun m => (m : ℝ) / Real.log m) := by
  obtain ⟨K, hK, h⟩ := higher_count_upper
  have hb : (fun m : ℕ => (((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card : ℝ)) =O[atTop]
      (fun m => (m : ℝ) ^ (5 / 6 : ℝ) * Real.log m) := by
    refine (IsBigOWith.of_bound (c := K) ?_).isBigO
    filter_upwards [h, eventually_ge_atTop 2] with m hm hm2
    have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlog),
      ← mul_assoc]
  exact hb.trans_isLittleO (higher_compare.comp_tendsto tendsto_natCast_atTop_atTop)

private theorem three_way_bound (m : ℕ) :
    ((Finset.Icc 1 m).filter (fun k =>
      IsPrimePow (S (2 * k)) ∧ ¬ (S (2 * k)).Prime)).card ≤
      ((Finset.Icc 1 m).filter (fun k => ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ p ^ 2 = S (2 * k))).card +
      ((Finset.Icc 1 m).filter (fun k => ∃ p : ℕ, p.Prime ∧ m < p ∧ p ^ 2 = S (2 * k))).card +
      ((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card := by
  let I := Finset.Icc 1 m
  let small := I.filter (fun k => ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ p ^ 2 = S (2 * k))
  let large := I.filter (fun k => ∃ p : ℕ, p.Prime ∧ m < p ∧ p ^ 2 = S (2 * k))
  let higher := I.filter (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))
  have hsub : (I.filter (fun k =>
      IsPrimePow (S (2 * k)) ∧ ¬ (S (2 * k)).Prime)) ⊆
      small ∪ large ∪ higher := by
    intro k hk
    obtain ⟨hki, hpow, hnonprime⟩ := Finset.mem_filter.mp hk
    obtain ⟨p, a, hprime, hapos, hpa⟩ := (isPrimePow_nat_iff _).mp hpow
    by_cases h : 3 ≤ a
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hki, p, a, hprime, h, hpa⟩))
    have ha : a = 2 := by
      by_contra hne
      have ha1 : a = 1 := by omega
      rw [ha1, pow_one] at hpa
      exact hnonprime (hpa ▸ hprime)
    rw [ha] at hpa
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    by_cases hpm : p ≤ m
    · exact Or.inl (Finset.mem_filter.mpr ⟨hki, p, hprime, hpm, hpa⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hki, p, hprime, lt_of_not_ge hpm, hpa⟩)
  calc _ ≤ (small ∪ large ∪ higher).card := Finset.card_le_card hsub
    _ ≤ (small ∪ large).card + higher.card := Finset.card_union_le _ _
    _ ≤ small.card + large.card + higher.card := Nat.add_le_add_right (Finset.card_union_le _ _) _

/-- The count of square hits whose prime root exceeds the upper index. -/
def Large : Prop :=
  (fun m : ℕ => (((Finset.Icc 1 m).filter
    (fun k => ∃ p : ℕ, p.Prime ∧ m < p ∧ p ^ 2 = S (2 * k))).card : ℝ))
    =o[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos950.erdos_950.variants.sum_primes.R2.lean#L54-L69 (via LTS Wiki)
lemma sum_primes_by_rank (x : ℕ) (F : ℕ → ℝ) :
    (∑ p ∈ x.primesBelow, F p) = ∑ i ∈ range (π' x), F (Nat.nth Nat.Prime i) := by
  classical
  let a := Nat.nth Nat.Prime
  have ha : StrictMono a := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have heq : x.primesBelow = (range (π' x)).image a := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpx, hpr⟩ := Nat.mem_primesBelow.mp hp
      exact mem_image.mpr ⟨π' p, mem_range.mpr (Nat.count_strict_mono hpr hpx), Nat.nth_count hpr⟩
    · intro hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      exact Nat.mem_primesBelow.mpr ⟨Nat.nth_lt_of_lt_count (mem_range.mp hi), Nat.prime_nth_prime i⟩
  rw [heq, sum_image]
  exact fun _ _ _ _ h => ha.injective h

theorem height_at_cut (k : ℕ) :
    (∑ p ∈ (Nat.nth Nat.Prime (2 * k)).primesBelow, (p : ℝ)) = S (2 * k) := by
  rw [sum_primes_by_rank, Nat.primeCounting'_nth_eq, S, Nat.cast_sum]

theorem scale_upper : ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
    (Nat.nth Nat.Prime (2 * k) : ℝ) ≤ D * k * Real.log k := by
  obtain ⟨B, hB, hb⟩ := nth_prime_upper
  obtain ⟨K, hK⟩ := eventually_atTop.1 hb
  refine ⟨6 * B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 3] with k hk hk3
  have hkr : 3 ≤ (k : ℝ) := by exact_mod_cast hk3
  have hk1 : 1 ≤ (k : ℝ) := by linarith
  have hc := hK (2 * k) (by omega)
  push_cast at hc
  have hlog : Real.log (2 * k + 1) ≤ 2 * Real.log k := by
    have ht := Real.log_le_log (by positivity : (0 : ℝ) < 2 * k + 1)
      (show (2 : ℝ) * k + 1 ≤ (k : ℝ) ^ 2 by nlinarith)
    simpa [Real.log_pow] using ht
  refine hc.trans ?_
  calc
    _ ≤ B * (3 * k) * (2 * Real.log k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hB.le) hlog
        (Real.log_nonneg (by linarith)) (by positivity)
    _ = _ := by ring

theorem large_sparse : Large := by
  have hsum := PrimeSumAsymptotic.prime_sum_ratio MediumPNT
  have hcurve := SparsePrimeRoots.counting_estimate
  let T := fun k => Nat.nth Nat.Prime (2 * k)
  have hp : Monotone (Nat.nth Nat.Prime) := Nat.nth_monotone Nat.infinite_setOfPred_prime
  have ht : ∀ k : ℕ, k ≤ T k := fun k => le_trans (by omega) (Nat.add_two_le_nth_prime (2 * k))
  have hstep : ∀ k : ℕ, S (2 * (k + 1)) =
      S (2 * k) + (T k + Nat.nth Nat.Prime (2 * k + 1)) := by
    intro k
    unfold T S
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, add_assoc]
  apply hcurve (fun k => S (2 * k)) T _ _ ht
  · intro k
    have hlo : T k ≤ Nat.nth Nat.Prime (2 * k + 1) := hp (by omega)
    have hhi : Nat.nth Nat.Prime (2 * k + 1) ≤ T (k + 1) := hp (by omega)
    rw [hstep]
    omega
  · obtain ⟨C, hC, hc⟩ := hsum
    obtain ⟨D, hD, hd⟩ := scale_upper
    have hTop : Tendsto T atTop atTop := tendsto_atTop_mono ht tendsto_id
    refine ⟨C + D + 1, by linarith, ?_⟩
    filter_upwards [hTop.eventually hc, hd, eventually_ge_atTop 2] with k hk hdk hk2
    have hl : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
    change |(T k : ℝ) ^ 2 / (∑ p ∈ (Nat.nth Nat.Prime (2 * k)).primesBelow, (p : ℝ)) -
      (2 * Real.log (T k) - 1)| * Real.log (T k) ≤ C at hk
    rw [height_at_cut] at hk
    exact ⟨hdk.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)) hl), hk.trans (by linarith)⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    rw [hstep]
    exact Nat.lt_add_of_pos_right (Nat.add_pos_left (Nat.prime_nth_prime _).pos _)
  · intro x y h
    exact hp (Nat.mul_le_mul_left 2 h)

theorem proper_powers :
    (fun m : ℕ => (((Finset.Icc 1 m).filter (fun k =>
      IsPrimePow (S (2 * k)) ∧ ¬ (S (2 * k)).Prime)).card : ℝ)) =o[atTop]
      (fun m : ℕ => (m : ℝ) / (2 * Real.log m)) := by
  have hsmall := PrimeSquareSlices.hits_small
  unfold PrimeSquareSlices.hits at hsmall
  have hlarge := large_sparse
  unfold Large at hlarge
  have hhigh : (fun m : ℕ => (((Finset.Icc 1 m).filter
      (fun k => ∃ p a : ℕ, p.Prime ∧ 3 ≤ a ∧ p ^ a = S (2 * k))).card : ℝ)) =o[atTop]
      (fun m : ℕ => (m : ℝ) / (2 * Real.log m)) := by
    refine (higher_count_negligible.const_mul_right (show (1 / 2 : ℝ) ≠ 0 by norm_num)).congr'
      EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hlog := (Real.log_pos hm1).ne'
    field_simp
  refine (IsBigO.of_bound' (Eventually.of_forall fun m => ?_)).trans_isLittleO ((hsmall.add hlarge).add hhigh)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (by exact_mod_cast three_way_bound m : (_ : ℝ) ≤ _).trans (Real.le_norm_self _)

end PrimePowerCount

open Filter Asymptotics MathOverflow434111
open scoped Classical

theorem OMA.solution : OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1.H2 := by
  unfold OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H1_R1.H2
  refine (IsBigO.of_bound' (Eventually.of_forall fun m => ?_)).trans_isLittleO
    PrimePowerCount.proper_powers
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hkm, hp, hnp, _⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hkm, hp, hnp⟩
