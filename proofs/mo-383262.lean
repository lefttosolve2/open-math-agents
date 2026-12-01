import OMAStatements.S_mo_383262

-- Problem: is $\sum_{i=1}^{n}\sum_{j=1}^{n}|a_{i}+a_{j}|\cdot p_{i}p_{j}\ge \sum_{i=1}^{n}p_{i}|a_{i}|$?
-- Upstream: formal-conjectures statements/mo-383262.lean:0 (declaration OMA.S_mo_383262.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

import Mathlib

/-!
Proof of OMA.S_mo_383262.main: for complex a i and probability weights p i,
sum i, p i * ‖a i‖ ≤ sum i, sum j, ‖a i + a j‖ * (p i * p j).

Route (following the MathOverflow thread 383262): the real case of the thread
uses |a| + |b| - |a + b| <= 2 min |a| |b| plus Cauchy-Schwarz bookkeeping.
Here the complex case is handled pointwise through the two real coordinates,
which turns the Cauchy-Schwarz step into two separate real weighted
Cauchy-Schwarz steps.

Key pointwise bound: for all complex a b,
  ‖a‖ + ‖b‖ - ‖a + b‖ ≤ u a * u b - (X a * X b + Y a * Y b)
where u z = √‖z‖, X z = z.re / u z, Y z = z.im / u z.
Summing against the weights p i p j, the double sums telescope to
  2 * sum p ‖a‖ - sum p p ‖a + a‖ ≤ U * U - (A * A + B * B)
with U = sum p u (a ·), A = sum p X (a ·), B = sum p Y (a ·); the right side
is at most U * U, and weighted Cauchy-Schwarz bounds U * U by sum p ‖a‖.
-/

open Finset

namespace M383262

/-- u z is the square root of the norm of z. -/
noncomputable def u (z : ℂ) : ℝ := Real.sqrt ‖z‖

/-- X z is the real part of z divided by the square root of its norm. -/
noncomputable def X (z : ℂ) : ℝ := z.re / u z

/-- Y z is the imaginary part of z divided by the square root of its norm. -/
noncomputable def Y (z : ℂ) : ℝ := z.im / u z

/-- Pure real algebra core of the pointwise bound. -/
theorem real_key (x y s t d : ℝ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hs0 : 0 ≤ s) (ht0 : 0 < t)
    (ht2 : t * t = x * y) (hs2 : s * s = x * x + y * y + 2 * d) (htri : s ≤ x + y) :
    x + y - s ≤ t - d / t := by
  have ham : 2 * t ≤ x + y := by
    have e : (x + y - 2 * t) * (x + y + 2 * t) = (x - y) * (x - y) := by
      linear_combination (-4) * ht2
    have h3 : 0 ≤ (x + y - 2 * t) * (x + y + 2 * t) := by
      rw [e]
      exact mul_self_nonneg (x - y)
    have h4 : 0 < x + y + 2 * t := by linarith
    have h5 : 0 ≤ x + y - 2 * t := (mul_nonneg_iff_of_pos_right h4).mp h3
    linarith
  have hR : (x * y - d) / t = t - d / t := by
    rw [← ht2, sub_div, mul_div_cancel_left₀ _ ht0.ne']
  rw [← hR, le_div_iff₀ ht0]
  have hf1 : 0 ≤ x + y - s := by linarith
  have hf2 : 0 ≤ x + y + s - 2 * t := by linarith
  have key_id : (x + y - s) * (x + y + s - 2 * t)
      = 2 * ((x * y - d) - (x + y - s) * t) := by
    linear_combination (-1) * hs2
  have hnn : 0 ≤ (x + y - s) * (x + y + s - 2 * t) := mul_nonneg hf1 hf2
  rw [key_id] at hnn
  linarith

/-- The pointwise key inequality. -/
theorem key (a b : ℂ) :
    ‖a‖ + ‖b‖ - ‖a + b‖ ≤ u a * u b - (X a * X b + Y a * Y b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [u, X, Y]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [u, X, Y]
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hud : X a * X b + Y a * Y b = (a.re * b.re + a.im * b.im) / (u a * u b) := by
    simp only [X, Y]
    field_simp
  rw [hud]
  have ht0 : 0 < u a * u b :=
    mul_pos (Real.sqrt_pos.mpr hna) (Real.sqrt_pos.mpr hnb)
  have ht2 : (u a * u b) * (u a * u b) = ‖a‖ * ‖b‖ := by
    have h1 : (u a * u b) * (u a * u b) = (u a * u a) * (u b * u b) := by ring
    have h2 : u a * u a = ‖a‖ := Real.mul_self_sqrt (norm_nonneg a)
    have h3 : u b * u b = ‖b‖ := Real.mul_self_sqrt (norm_nonneg b)
    rw [h1, h2, h3]
  have hs2 : ‖a + b‖ * ‖a + b‖
      = ‖a‖ * ‖a‖ + ‖b‖ * ‖b‖ + 2 * (a.re * b.re + a.im * b.im) := by
    have e1 : ‖a + b‖ * ‖a + b‖ = (a + b).re * (a + b).re + (a + b).im * (a + b).im := by
      rw [show ‖a + b‖ * ‖a + b‖ = ‖a + b‖ ^ 2 from (pow_two (‖a + b‖)).symm,
        Complex.sq_norm, Complex.normSq_apply]
    have e2 : ‖a‖ * ‖a‖ = a.re * a.re + a.im * a.im := by
      rw [show ‖a‖ * ‖a‖ = ‖a‖ ^ 2 from (pow_two (‖a‖)).symm, Complex.sq_norm,
        Complex.normSq_apply]
    have e3 : ‖b‖ * ‖b‖ = b.re * b.re + b.im * b.im := by
      rw [show ‖b‖ * ‖b‖ = ‖b‖ ^ 2 from (pow_two (‖b‖)).symm, Complex.sq_norm,
        Complex.normSq_apply]
    rw [e1, Complex.add_re, Complex.add_im, e2, e3]
    ring
  exact real_key ‖a‖ ‖b‖ ‖a + b‖ (u a * u b) (a.re * b.re + a.im * b.im)
    (norm_nonneg a) (norm_nonneg b) (norm_nonneg (a + b)) ht0 ht2 hs2 (norm_add_le a b)

/-- Weighted Cauchy-Schwarz for finite real sums. -/
theorem wcs (n : ℕ) (w x : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * x i) * (∑ i, w i * x i) ≤ (∑ i, w i) * ∑ i, w i * x i * x i := by
  have ptw : ∀ i j, 2 * ((w i * w j) * (x i * x j))
      ≤ (w i * w j) * (x i * x i) + (w i * w j) * (x j * x j) := by
    intro i j
    have hww : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
    have h2 : 2 * (x i * x j) ≤ x i * x i + x j * x j := by
      nlinarith [sq_nonneg (x i - x j)]
    calc 2 * ((w i * w j) * (x i * x j)) = (w i * w j) * (2 * (x i * x j)) := by ring
      _ ≤ (w i * w j) * (x i * x i + x j * x j) := mul_le_mul_of_nonneg_left h2 hww
      _ = (w i * w j) * (x i * x i) + (w i * w j) * (x j * x j) := by ring
  have s2 : ∑ i, ∑ j, 2 * ((w i * w j) * (x i * x j))
      ≤ ∑ i, ∑ j, ((w i * w j) * (x i * x i) + (w i * w j) * (x j * x j)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ptw i j
  have s3 : ∑ i, ∑ j, 2 * ((w i * w j) * (x i * x j))
      = 2 * ((∑ i, w i * x i) * (∑ j, w j * x j)) := by
    have hrw : ∀ i j, 2 * ((w i * w j) * (x i * x j))
        = 2 * ((w i * x i) * (w j * x j)) := fun i j => by ring
    have hpush : ∀ i, ∑ j, 2 * ((w i * x i) * (w j * x j))
        = 2 * ∑ j, (w i * x i) * (w j * x j) :=
      fun i => (Finset.mul_sum univ (fun j => (w i * x i) * (w j * x j)) (2 : ℝ)).symm
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hrw i j)),
      Finset.sum_congr rfl (fun i _ => hpush i), ← Finset.mul_sum, ← sum_mul_sum]
  have s4 : ∑ i, ∑ j, ((w i * w j) * (x i * x i) + (w i * w j) * (x j * x j))
      = 2 * ((∑ i, w i) * ∑ i, w i * x i * x i) := by
    have split : ∑ i, ∑ j, ((w i * w j) * (x i * x i) + (w i * w j) * (x j * x j))
        = ∑ i, ∑ j, (w i * w j) * (x i * x i) + ∑ i, ∑ j, (w i * w j) * (x j * x j) := by
      simp [Finset.sum_add_distrib]
    rw [split]
    have h1 : ∑ i, ∑ j, (w i * w j) * (x i * x i)
        = (∑ i, w i * x i * x i) * ∑ j, w j := by
      rw [sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i, ∑ j, (w i * w j) * (x j * x j)
        = (∑ i, w i) * ∑ j, w j * x j * x j := by
      rw [sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
    ring
  rw [s3, s4] at s2
  linarith

end M383262

open M383262

theorem OMA.solution : type_of% @OMA.S_mo_383262.main := by
  intro n a p hp hsum
  -- pointwise key inequality summed with weights
  have hkey : ∀ i j, ‖a i‖ + ‖a j‖ - ‖a i + a j‖
      ≤ u (a i) * u (a j) - (X (a i) * X (a j) + Y (a i) * Y (a j)) := fun i j => key _ _
  have hw2 : ∀ i j, 0 ≤ p i * p j := fun i j => mul_nonneg (hp i) (hp j)
  have sumLHS : ∑ i, ∑ j, (p i * p j) * (‖a i‖ + ‖a j‖ - ‖a i + a j‖)
      ≤ ∑ i, ∑ j, (p i * p j) * (u (a i) * u (a j)
        - (X (a i) * X (a j) + Y (a i) * Y (a j))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hkey i j) (hw2 i j)
  -- bookkeeping: the left double sum is 2 * L - S
  have eL : ∑ i, ∑ j, (p i * p j) * (‖a i‖ + ‖a j‖ - ‖a i + a j‖)
      = 2 * (∑ i, p i * ‖a i‖) - ∑ i, ∑ j, ‖a i + a j‖ * (p i * p j) := by
    have inner : ∀ i, ∑ j, (p i * p j) * (‖a i‖ + ‖a j‖ - ‖a i + a j‖)
        = (∑ j, (p i * p j) * (‖a i‖ + ‖a j‖))
          - (∑ j, (p i * p j) * ‖a i + a j‖) := by
      intro i
      have hrw : ∀ j, (p i * p j) * (‖a i‖ + ‖a j‖ - ‖a i + a j‖)
          = (p i * p j) * (‖a i‖ + ‖a j‖) - (p i * p j) * ‖a i + a j‖ := fun j => by ring
      rw [Finset.sum_congr rfl (fun j _ => hrw j), Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun i _ => inner i), Finset.sum_sub_distrib]
    -- split the first double sum into two
    have split : ∑ i, ∑ j, (p i * p j) * (‖a i‖ + ‖a j‖)
        = ∑ i, ∑ j, (p i * p j) * ‖a i‖ + ∑ i, ∑ j, (p i * p j) * ‖a j‖ := by
      simp [Finset.sum_add_distrib, mul_add]
    have hshape : ∑ i, ∑ j, (p i * p j) * ‖a i + a j‖
        = ∑ i, ∑ j, ‖a i + a j‖ * (p i * p j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hA : ∑ i, ∑ j, (p i * p j) * ‖a i‖
        = (∑ i, p i) * ∑ i, p i * ‖a i‖ := by
      have innerA : ∀ i, ∑ j, (p i * p j) * ‖a i‖
          = (∑ j, p j) * (p i * ‖a i‖) := by
        intro i
        rw [Finset.sum_congr rfl (fun j _ => show (p i * p j) * ‖a i‖
          = p j * (p i * ‖a i‖) from by ring), Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun i _ => innerA i), Finset.mul_sum]
    have hB : ∑ i, ∑ j, (p i * p j) * ‖a j‖
        = (∑ i, p i) * ∑ i, p i * ‖a i‖ := by
      have innerB : ∀ i, ∑ j, (p i * p j) * ‖a j‖
          = p i * ∑ j, p j * ‖a j‖ := by
        intro i
        rw [Finset.sum_congr rfl (fun j _ => show (p i * p j) * ‖a j‖
          = p i * (p j * ‖a j‖) from by ring), ← Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun i _ => innerB i), ← Finset.sum_mul]
    rw [split, hshape, hA, hB, hsum]
    ring
  -- bookkeeping: the right double sum is U*U - (A*A + B*B)
  have eR : ∑ i, ∑ j, (p i * p j) * (u (a i) * u (a j)
        - (X (a i) * X (a j) + Y (a i) * Y (a j)))
      = (∑ i, p i * u (a i)) * (∑ i, p i * u (a i))
        - ((∑ i, p i * X (a i)) * (∑ i, p i * X (a i))
          + (∑ i, p i * Y (a i)) * (∑ i, p i * Y (a i))) := by
    have hrw : ∀ i j, (p i * p j) * (u (a i) * u (a j)
        - (X (a i) * X (a j) + Y (a i) * Y (a j)))
        = (p i * p j) * (u (a i) * u (a j))
          - (p i * p j) * (X (a i) * X (a j) + Y (a i) * Y (a j)) := fun i j => by ring
    have inner : ∀ i, ∑ j, (p i * p j) * (u (a i) * u (a j)
        - (X (a i) * X (a j) + Y (a i) * Y (a j)))
        = (∑ j, (p i * p j) * (u (a i) * u (a j)))
          - (∑ j, (p i * p j) * (X (a i) * X (a j) + Y (a i) * Y (a j))) := by
      intro i
      rw [Finset.sum_congr rfl (fun j _ => hrw i j), Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun i _ => inner i), Finset.sum_sub_distrib]
    -- split the second double sum into two
    have split : ∑ i, ∑ j, (p i * p j) * (X (a i) * X (a j) + Y (a i) * Y (a j))
        = ∑ i, ∑ j, (p i * p j) * (X (a i) * X (a j))
          + ∑ i, ∑ j, (p i * p j) * (Y (a i) * Y (a j)) := by
      simp [Finset.sum_add_distrib, mul_add]
    have hU : ∑ i, ∑ j, (p i * p j) * (u (a i) * u (a j))
        = (∑ i, p i * u (a i)) * (∑ j, p j * u (a j)) := by
      rw [sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hX : ∑ i, ∑ j, (p i * p j) * (X (a i) * X (a j))
        = (∑ i, p i * X (a i)) * (∑ j, p j * X (a j)) := by
      rw [sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hY : ∑ i, ∑ j, (p i * p j) * (Y (a i) * Y (a j))
        = (∑ i, p i * Y (a i)) * (∑ j, p j * Y (a j)) := by
      rw [sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [split, hU, hX, hY]
  -- weighted Cauchy-Schwarz for U
  have hu2 : ∀ i, u (a i) * u (a i) = ‖a i‖ := fun i => Real.mul_self_sqrt (norm_nonneg (a i))
  have hcs : (∑ i, p i * u (a i)) * (∑ i, p i * u (a i))
      ≤ (∑ i, p i) * ∑ i, p i * u (a i) * u (a i) := wcs n p (fun i => u (a i)) hp
  have hsummand : ∑ i, p i * u (a i) * u (a i) = ∑ i, p i * ‖a i‖ :=
    Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hu2 i]
  rw [hsum, hsummand] at hcs
  -- A*A + B*B is nonnegative
  have hab : 0 ≤ (∑ i, p i * X (a i)) * (∑ i, p i * X (a i))
      + (∑ i, p i * Y (a i)) * (∑ i, p i * Y (a i)) :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  -- assemble
  rw [eL, eR] at sumLHS
  linarith
