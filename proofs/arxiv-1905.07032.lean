import OMAStatements.S_arxiv_1905_07032
import Mathlib

open MeasureTheory Set

noncomputable section

namespace OMA.S_arxiv_1905_07032

private abbrev t₀ : ℝ := 2 * Real.pi / 3

private lemma cosN_eq_ofReal (n : ℕ) (x : ℝ) :
    cosN n x = (Real.cos ((n : ℝ) * x) : ℂ) := by
  simp only [cosN, Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast]

private lemma sinN_eq_ofReal (n : ℕ) (x : ℝ) :
    sinN n x = (Real.sin ((n : ℝ) * x) : ℂ) := by
  simp only [sinN, Complex.ofReal_sin, Complex.ofReal_mul, Complex.ofReal_natCast]

private lemma sin_int_mul_t₀ (k : ℤ) :
    Real.sin ((k : ℝ) * t₀) =
      if k % 3 = 0 then 0 else if k % 3 = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2) := by
  have hk : k = 3 * (k / 3) + k % 3 := by omega
  have hper : Real.sin ((k : ℝ) * t₀) = Real.sin (((k % 3 : ℤ) : ℝ) * t₀) := by
    conv_lhs => rw [hk]
    push_cast
    have hmul : (3 * (k / 3 : ℤ) + (k % 3 : ℤ)) * t₀ =
        ((k % 3 : ℤ) : ℝ) * t₀ + ((k / 3 : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [t₀]; ring
    rw [hmul, Real.sin_add_int_mul_two_pi]
  rw [hper]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h | h | h
  · simp [h]
  · simp only [h, Int.cast_one, one_mul, one_ne_zero, ↓reduceIte, t₀]
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  · simp only [h, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte,
      Int.cast_ofNat, t₀]
    rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]

private lemma cos_int_mul_t₀ (k : ℤ) :
    Real.cos ((k : ℝ) * t₀) = if k % 3 = 0 then 1 else -(1 / 2) := by
  have hk : k = 3 * (k / 3) + k % 3 := by omega
  have hper : Real.cos ((k : ℝ) * t₀) = Real.cos (((k % 3 : ℤ) : ℝ) * t₀) := by
    conv_lhs => rw [hk]
    push_cast
    have hmul : (3 * (k / 3 : ℤ) + (k % 3 : ℤ)) * t₀ =
        ((k % 3 : ℤ) : ℝ) * t₀ + ((k / 3 : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [t₀]; ring
    rw [hmul, Real.cos_add_int_mul_two_pi]
  rw [hper]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h | h | h
  · simp [h]
  · simp only [h, Int.cast_one, one_mul, one_ne_zero, ↓reduceIte, t₀]
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  · simp only [h, show (2 : ℤ) ≠ 0 by decide, ↓reduceIte, Int.cast_ofNat, t₀]
    rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]

private lemma integral_cos_mul_sin_symm (t : ℝ) (n m : ℕ) :
    ∫ x in (-t)..t, Real.cos ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -t) (b := t)
    (fun x => Real.cos ((n : ℝ) * x) * Real.sin ((m : ℝ) * x))
  simp only [neg_neg, mul_neg, Real.cos_neg, Real.sin_neg, mul_neg, intervalIntegral.integral_neg] at h
  linarith

private lemma integral_cos_mul_cos_symm (t : ℝ) {n m : ℕ} (hnm : n ≠ m) :
    ∫ x in (-t)..t, Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) =
      Real.sin (((n : ℝ) - (m : ℝ)) * t) / ((n : ℝ) - (m : ℝ)) +
      Real.sin (((n : ℝ) + (m : ℝ)) * t) / ((n : ℝ) + (m : ℝ)) := by
  have hdiff_ne : (n : ℝ) - (m : ℝ) ≠ 0 := by
    intro h; exact hnm (Nat.cast_injective (sub_eq_zero.mp h))
  have hsum_ne : (n : ℝ) + (m : ℝ) ≠ 0 := by
    have : 0 < n + m := by omega
    exact_mod_cast this.ne'
  let F : ℝ → ℝ := fun x =>
    Real.sin (((n : ℝ) - (m : ℝ)) * x) / (2 * ((n : ℝ) - (m : ℝ))) +
    Real.sin (((n : ℝ) + (m : ℝ)) * x) / (2 * ((n : ℝ) + (m : ℝ)))
  have hderiv : ∀ x ∈ Set.uIcc (-t) t,
      HasDerivAt F (Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x)) x := by
    intro x _
    have hd1 : HasDerivAt (fun y => Real.sin (((n : ℝ) - (m : ℝ)) * y) / (2 * ((n : ℝ) - (m : ℝ))))
        (Real.cos (((n : ℝ) - (m : ℝ)) * x) * ((n : ℝ) - (m : ℝ)) / (2 * ((n : ℝ) - (m : ℝ)))) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul _)).div_const _
    have hd2 : HasDerivAt (fun y => Real.sin (((n : ℝ) + (m : ℝ)) * y) / (2 * ((n : ℝ) + (m : ℝ))))
        (Real.cos (((n : ℝ) + (m : ℝ)) * x) * ((n : ℝ) + (m : ℝ)) / (2 * ((n : ℝ) + (m : ℝ)))) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul _)).div_const _
    have hcos_sub : Real.cos (((n : ℝ) - (m : ℝ)) * x) =
        Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) +
        Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) := by
      rw [sub_mul, Real.cos_sub]
    have hcos_add : Real.cos (((n : ℝ) + (m : ℝ)) * x) =
        Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) -
        Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) := by
      rw [add_mul, Real.cos_add]
    have hval : Real.cos (((n : ℝ) - (m : ℝ)) * x) * ((n : ℝ) - (m : ℝ)) / (2 * ((n : ℝ) - (m : ℝ))) +
        Real.cos (((n : ℝ) + (m : ℝ)) * x) * ((n : ℝ) + (m : ℝ)) / (2 * ((n : ℝ) + (m : ℝ))) =
        Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) := by
      rw [hcos_sub, hcos_add]
      field_simp
      ring
    rw [← hval]
    exact hd1.add hd2
  have hint : IntervalIntegrable (fun x => Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x))
      volume (-t) t :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_neg, Real.sin_neg]
  field_simp
  ring

private lemma integral_sin_mul_sin_symm (t : ℝ) {n m : ℕ} (hnm : n ≠ m) :
    ∫ x in (-t)..t, Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) =
      Real.sin (((n : ℝ) - (m : ℝ)) * t) / ((n : ℝ) - (m : ℝ)) -
      Real.sin (((n : ℝ) + (m : ℝ)) * t) / ((n : ℝ) + (m : ℝ)) := by
  have hdiff_ne : (n : ℝ) - (m : ℝ) ≠ 0 := by
    intro h; exact hnm (Nat.cast_injective (sub_eq_zero.mp h))
  have hsum_ne : (n : ℝ) + (m : ℝ) ≠ 0 := by
    have : 0 < n + m := by omega
    exact_mod_cast this.ne'
  let G : ℝ → ℝ := fun x =>
    Real.sin (((n : ℝ) - (m : ℝ)) * x) / (2 * ((n : ℝ) - (m : ℝ))) -
    Real.sin (((n : ℝ) + (m : ℝ)) * x) / (2 * ((n : ℝ) + (m : ℝ)))
  have hderiv : ∀ x ∈ Set.uIcc (-t) t,
      HasDerivAt G (Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x)) x := by
    intro x _
    have hd1 : HasDerivAt (fun y => Real.sin (((n : ℝ) - (m : ℝ)) * y) / (2 * ((n : ℝ) - (m : ℝ))))
        (Real.cos (((n : ℝ) - (m : ℝ)) * x) * ((n : ℝ) - (m : ℝ)) / (2 * ((n : ℝ) - (m : ℝ)))) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul _)).div_const _
    have hd2 : HasDerivAt (fun y => Real.sin (((n : ℝ) + (m : ℝ)) * y) / (2 * ((n : ℝ) + (m : ℝ))))
        (Real.cos (((n : ℝ) + (m : ℝ)) * x) * ((n : ℝ) + (m : ℝ)) / (2 * ((n : ℝ) + (m : ℝ)))) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        ((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul _)).div_const _
    have hcos_sub : Real.cos (((n : ℝ) - (m : ℝ)) * x) =
        Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) +
        Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) := by
      rw [sub_mul, Real.cos_sub]
    have hcos_add : Real.cos (((n : ℝ) + (m : ℝ)) * x) =
        Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) -
        Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) := by
      rw [add_mul, Real.cos_add]
    have hval : Real.cos (((n : ℝ) - (m : ℝ)) * x) * ((n : ℝ) - (m : ℝ)) / (2 * ((n : ℝ) - (m : ℝ))) -
        Real.cos (((n : ℝ) + (m : ℝ)) * x) * ((n : ℝ) + (m : ℝ)) / (2 * ((n : ℝ) + (m : ℝ))) =
        Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) := by
      rw [hcos_sub, hcos_add]
      field_simp
      ring
    rw [← hval]
    exact hd1.sub hd2
  have hint : IntervalIntegrable (fun x => Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x))
      volume (-t) t :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G, mul_neg, Real.sin_neg]
  field_simp
  ring

private lemma inner_trig_eq {f g : Arc t₀} {n m : ℕ} {A B C D : ℂ}
    (hf : (f : ℝ → ℂ) =ᵐ[arcMeasure t₀] trig n A B)
    (hg : (g : ℝ → ℂ) =ᵐ[arcMeasure t₀] trig m C D) (hnm : n ≠ m) :
    inner ℂ f g =
      starRingEnd ℂ A * C * ((Real.sin (((n : ℝ) - (m : ℝ)) * t₀) / ((n : ℝ) - (m : ℝ)) +
        Real.sin (((n : ℝ) + (m : ℝ)) * t₀) / ((n : ℝ) + (m : ℝ)) : ℝ) : ℂ) +
      starRingEnd ℂ B * D * ((Real.sin (((n : ℝ) - (m : ℝ)) * t₀) / ((n : ℝ) - (m : ℝ)) -
        Real.sin (((n : ℝ) + (m : ℝ)) * t₀) / ((n : ℝ) + (m : ℝ)) : ℝ) : ℂ) := by
  have ht0 : -t₀ ≤ t₀ := by simp only [t₀]; linarith [Real.pi_pos]
  rw [L2.inner_def]
  have hae : (fun x => inner ℂ (f x) (g x)) =ᵐ[arcMeasure t₀]
      fun x =>
        (starRingEnd ℂ A * C) * ((Real.cos ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) : ℝ) : ℂ) +
        (starRingEnd ℂ A * D) * ((Real.cos ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) : ℝ) : ℂ) +
        (starRingEnd ℂ B * C) * ((Real.sin ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) : ℝ) : ℂ) +
        (starRingEnd ℂ B * D) * ((Real.sin ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) : ℝ) : ℂ) := by
    filter_upwards [hf, hg] with x hfx hgx
    rw [hfx, hgx]
    simp only [trig, cosN_eq_ofReal, sinN_eq_ofReal, RCLike.inner_apply', map_add, map_mul,
      Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [integral_congr_ae hae, arcMeasure, ← intervalIntegral.integral_of_le ht0]
  have hcont : ∀ (u v : ℝ → ℝ), Continuous u → Continuous v →
      IntervalIntegrable (fun x => ((u x * v x : ℝ) : ℂ)) volume (-t₀) t₀ := fun u v hu hv =>
    (Complex.continuous_ofReal.comp (hu.mul hv)).intervalIntegrable _ _
  have hc_n : Continuous (fun x : ℝ => Real.cos ((n : ℝ) * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hc_m : Continuous (fun x : ℝ => Real.cos ((m : ℝ) * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hs_n : Continuous (fun x : ℝ => Real.sin ((n : ℝ) * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hs_m : Continuous (fun x : ℝ => Real.sin ((m : ℝ) * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have i1 := (hcont _ _ hc_n hc_m).const_mul (starRingEnd ℂ A * C)
  have i2 := (hcont _ _ hc_n hs_m).const_mul (starRingEnd ℂ A * D)
  have i3 := (hcont _ _ hs_n hc_m).const_mul (starRingEnd ℂ B * C)
  have i4 := (hcont _ _ hs_n hs_m).const_mul (starRingEnd ℂ B * D)
  rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
    intervalIntegral.integral_add (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hcs1 := integral_cos_mul_sin_symm t₀ n m
  have hcs2 : ∫ x in (-t₀)..t₀, Real.sin ((n : ℝ) * x) * Real.cos ((m : ℝ) * x) = 0 := by
    have := integral_cos_mul_sin_symm t₀ m n
    simpa only [mul_comm] using this
  rw [integral_cos_mul_cos_symm t₀ hnm, integral_sin_mul_sin_symm t₀ hnm, hcs1, hcs2]
  simp

private def sgn3 (m : ℕ) : ℂ := if m % 3 = 1 then 1 else -1

private lemma orth_mod3_nonzero {f g : Arc t₀} {n m : ℕ} {A B C D : ℂ}
    (hf : (f : ℝ → ℂ) =ᵐ[arcMeasure t₀] trig n A B)
    (hg : (g : ℝ → ℂ) =ᵐ[arcMeasure t₀] trig m C D)
    (hnm : n ≠ m) (hn : n % 3 ≠ 0) (hm : m % 3 ≠ 0) (horth : inner ℂ f g = 0) :
    starRingEnd ℂ A * C = sgn3 n * sgn3 m * (starRingEnd ℂ B * D) := by
  have h := inner_trig_eq hf hg hnm
  rw [horth] at h
  have hsub : ((n : ℝ) - (m : ℝ)) = (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) := by push_cast; ring
  have hadd : ((n : ℝ) + (m : ℝ)) = (((n : ℤ) + (m : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hsub, hadd, sin_int_mul_t₀, sin_int_mul_t₀] at h
  have hsqrt : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hdiff_ne : ((n : ℝ) - (m : ℝ) : ℂ) ≠ 0 := by
    have : (n : ℝ) - (m : ℝ) ≠ 0 := fun h0 => hnm (Nat.cast_injective (sub_eq_zero.mp h0))
    exact_mod_cast this
  have hsum_ne : ((n : ℝ) + (m : ℝ) : ℂ) ≠ 0 := by
    have : 0 < n + m := by omega
    exact_mod_cast this.ne'
  have hcases : (n % 3 = 1 ∧ m % 3 = 1) ∨ (n % 3 = 2 ∧ m % 3 = 2) ∨
      (n % 3 = 1 ∧ m % 3 = 2) ∨ (n % 3 = 2 ∧ m % 3 = 1) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm1 : ((n : ℤ) - (m : ℤ)) % 3 = 0 := by omega
    have hm2 : ((n : ℤ) + (m : ℤ)) % 3 = 2 := by omega
    simp only [hm1, hm2, ↓reduceIte, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
      zero_div, zero_add, neg_div, sub_neg_eq_add, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat] at h
    simp only [sgn3, h1, h2, ↓reduceIte, one_mul]
    have hfac : ((Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) + (m : ℂ))) *
        (starRingEnd ℂ B * D - starRingEnd ℂ A * C) = 0 := by
      push_cast at h ⊢; linear_combination -h
    have hnz : (Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) + (m : ℂ)) ≠ 0 := by
      apply div_ne_zero (div_ne_zero hsqrt (by norm_num))
      push_cast at hsum_ne; exact hsum_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hnz) |>.symm
  · have hm1 : ((n : ℤ) - (m : ℤ)) % 3 = 0 := by omega
    have hm2 : ((n : ℤ) + (m : ℤ)) % 3 = 1 := by omega
    simp only [hm1, hm2, ↓reduceIte, show (1 : ℤ) ≠ 0 by decide, zero_div, zero_add, zero_sub,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] at h
    simp only [sgn3, h1, h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, neg_mul, mul_neg, neg_neg,
      one_mul]
    have hfac : ((Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) + (m : ℂ))) *
        (starRingEnd ℂ A * C - starRingEnd ℂ B * D) = 0 := by
      push_cast at h ⊢; linear_combination -h
    have hnz : (Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) + (m : ℂ)) ≠ 0 := by
      apply div_ne_zero (div_ne_zero hsqrt (by norm_num))
      push_cast at hsum_ne; exact hsum_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hnz)
  · have hm1 : ((n : ℤ) - (m : ℤ)) % 3 = 2 := by omega
    have hm2 : ((n : ℤ) + (m : ℤ)) % 3 = 0 := by omega
    simp only [hm1, hm2, ↓reduceIte, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
      zero_div, add_zero, sub_zero, neg_div, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat] at h
    simp only [sgn3, h1, h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, one_mul, neg_mul]
    have hfac : ((Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) - (m : ℂ))) *
        (starRingEnd ℂ A * C + starRingEnd ℂ B * D) = 0 := by
      push_cast at h ⊢; linear_combination h
    have hnz : (Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) - (m : ℂ)) ≠ 0 := by
      apply div_ne_zero (div_ne_zero hsqrt (by norm_num))
      push_cast at hdiff_ne; exact hdiff_ne
    have h0 := (mul_eq_zero.mp hfac).resolve_left hnz
    linear_combination h0
  · have hm1 : ((n : ℤ) - (m : ℤ)) % 3 = 1 := by omega
    have hm2 : ((n : ℤ) + (m : ℤ)) % 3 = 0 := by omega
    simp only [hm1, hm2, ↓reduceIte, show (1 : ℤ) ≠ 0 by decide, zero_div, add_zero, sub_zero,
      Complex.ofReal_div, Complex.ofReal_ofNat] at h
    simp only [sgn3, h1, h2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, mul_one, neg_mul]
    have hfac : ((Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) - (m : ℂ))) *
        (starRingEnd ℂ A * C + starRingEnd ℂ B * D) = 0 := by
      push_cast at h ⊢; linear_combination -h
    have hnz : (Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) - (m : ℂ)) ≠ 0 := by
      apply div_ne_zero (div_ne_zero hsqrt (by norm_num))
      push_cast at hdiff_ne; exact hdiff_ne
    have h0 := (mul_eq_zero.mp hfac).resolve_left hnz
    linear_combination h0

private lemma orth_mod3_zero {f g : Arc t₀} {n m : ℕ} {A B C D : ℂ}
    (hf : (f : ℝ → ℂ) =ᵐ[arcMeasure t₀] trig n A B)
    (hg : (g : ℝ → ℂ) =ᵐ[arcMeasure t₀] trig m C D)
    (hn : n % 3 = 0) (hm : m % 3 ≠ 0) (horth : inner ℂ f g = 0) :
    (m : ℂ) * starRingEnd ℂ A * C + (n : ℂ) * starRingEnd ℂ B * D = 0 := by
  have hnm : n ≠ m := by omega
  have h := inner_trig_eq hf hg hnm
  rw [horth] at h
  have hsub : ((n : ℝ) - (m : ℝ)) = (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) := by push_cast; ring
  have hadd : ((n : ℝ) + (m : ℝ)) = (((n : ℤ) + (m : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hsub, hadd, sin_int_mul_t₀, sin_int_mul_t₀] at h
  have hsqrt : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hdiff_ne : ((n : ℂ) - (m : ℂ)) ≠ 0 := by
    intro h0; exact hnm (Nat.cast_injective (sub_eq_zero.mp h0))
  have hsum_ne : ((n : ℂ) + (m : ℂ)) ≠ 0 := by
    have : 0 < n + m := by omega
    exact_mod_cast this.ne'
  have hcases : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcases with hm1 | hm2
  · have hd1 : ((n : ℤ) - (m : ℤ)) % 3 = 2 := by omega
    have hd2 : ((n : ℤ) + (m : ℤ)) % 3 = 1 := by omega
    simp only [hd1, hd2, ↓reduceIte, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
      show (1 : ℤ) ≠ 0 by decide] at h
    have hcoeff : (Real.sqrt 3 : ℂ) / (((n : ℂ) - (m : ℂ)) * ((n : ℂ) + (m : ℂ))) *
        ((m : ℂ) * starRingEnd ℂ A * C + (n : ℂ) * starRingEnd ℂ B * D) = 0 := by
      push_cast at h ⊢
      have h1 : (-(Real.sqrt 3 / 2 : ℂ) / ((n : ℂ) - (m : ℂ)) +
          (Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) + (m : ℂ))) =
          -(Real.sqrt 3 : ℂ) * (m : ℂ) / (((n : ℂ) - (m : ℂ)) * ((n : ℂ) + (m : ℂ))) := by
        field_simp; ring
      have h2 : (-(Real.sqrt 3 / 2 : ℂ) / ((n : ℂ) - (m : ℂ)) -
          (Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) + (m : ℂ))) =
          -(Real.sqrt 3 : ℂ) * (n : ℂ) / (((n : ℂ) - (m : ℂ)) * ((n : ℂ) + (m : ℂ))) := by
        field_simp; ring
      linear_combination h + starRingEnd ℂ A * C * h1 + starRingEnd ℂ B * D * h2
    exact (mul_eq_zero.mp hcoeff).resolve_left
      (div_ne_zero hsqrt (mul_ne_zero hdiff_ne hsum_ne))
  · have hd1 : ((n : ℤ) - (m : ℤ)) % 3 = 1 := by omega
    have hd2 : ((n : ℤ) + (m : ℤ)) % 3 = 2 := by omega
    simp only [hd1, hd2, ↓reduceIte, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide,
      show (1 : ℤ) ≠ 0 by decide] at h
    have hcoeff : (Real.sqrt 3 : ℂ) / (((n : ℂ) - (m : ℂ)) * ((n : ℂ) + (m : ℂ))) *
        ((m : ℂ) * starRingEnd ℂ A * C + (n : ℂ) * starRingEnd ℂ B * D) = 0 := by
      push_cast at h ⊢
      have h1 : ((Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) - (m : ℂ)) +
          -(Real.sqrt 3 / 2 : ℂ) / ((n : ℂ) + (m : ℂ))) =
          (Real.sqrt 3 : ℂ) * (m : ℂ) / (((n : ℂ) - (m : ℂ)) * ((n : ℂ) + (m : ℂ))) := by
        field_simp; ring
      have h2 : ((Real.sqrt 3 : ℂ) / 2 / ((n : ℂ) - (m : ℂ)) -
          -(Real.sqrt 3 / 2 : ℂ) / ((n : ℂ) + (m : ℂ))) =
          (Real.sqrt 3 : ℂ) * (n : ℂ) / (((n : ℂ) - (m : ℂ)) * ((n : ℂ) + (m : ℂ))) := by
        field_simp; ring
      linear_combination -h - starRingEnd ℂ A * C * h1 - starRingEnd ℂ B * D * h2
    exact (mul_eq_zero.mp hcoeff).resolve_left
      (div_ne_zero hsqrt (mul_ne_zero hdiff_ne hsum_ne))

private lemma memLp_indicator_Ioc (a b : ℝ) (c : ℂ) :
    MemLp (Set.indicator (Ioc a b) (fun _ => c)) 2 (arcMeasure t₀) := by
  have hmes : MeasurableSet (Ioc a b) := measurableSet_Ioc
  refine MemLp.indicator hmes ?_
  have hfin : arcMeasure t₀ Set.univ < ⊤ := by
    simp only [arcMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (arcMeasure t₀) := ⟨hfin⟩
  exact memLp_const c

private lemma inner_indicator_trig (a b : ℝ) (hab : -t₀ ≤ a ∧ a ≤ b ∧ b ≤ t₀)
    (c : ℂ) (f : Arc t₀) (g : ℝ → ℂ)
    (hf : (f : ℝ → ℂ) =ᵐ[arcMeasure t₀] g) :
    inner ℂ ((memLp_indicator_Ioc a b c).toLp _) f =
      starRingEnd ℂ c * ∫ x in a..b, g x := by
  rw [L2.inner_def]
  have h1 := (memLp_indicator_Ioc a b c).coeFn_toLp
  have hae : (fun x => inner ℂ (((memLp_indicator_Ioc a b c).toLp _) x) (f x)) =ᵐ[arcMeasure t₀]
      fun x => Set.indicator (Ioc a b) (fun y => starRingEnd ℂ c * g y) x := by
    filter_upwards [h1, hf] with x hx1 hxf
    rw [hx1, hxf]
    by_cases hmem : x ∈ Ioc a b
    · simp [Set.indicator_of_mem hmem, mul_comm]
    · simp [Set.indicator_of_notMem hmem]
  rw [integral_congr_ae hae, arcMeasure,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc hab.1 hab.2.2),
    ← intervalIntegral.integral_of_le hab.2.1, intervalIntegral.integral_const_mul]

private lemma step_anti_orth_mod3_zero (a b : ℝ) (hab : -t₀ ≤ a ∧ a ≤ b ∧ b ≤ 0)
    (f : Arc t₀) (n : ℕ) (A B : ℂ) (hn : n % 3 = 0)
    (hf : (f : ℝ → ℂ) =ᵐ[arcMeasure t₀] trig n A B) :
    inner ℂ ((memLp_indicator_Ioc a b 1).toLp _ - (memLp_indicator_Ioc (a + t₀) (b + t₀) 1).toLp _) f = 0 := by
  have hab1 : -t₀ ≤ a ∧ a ≤ b ∧ b ≤ t₀ := ⟨hab.1, hab.2.1, by linarith [show 0 ≤ t₀ by simp only [t₀]; positivity]⟩
  have hab2 : -t₀ ≤ a + t₀ ∧ a + t₀ ≤ b + t₀ ∧ b + t₀ ≤ t₀ := ⟨by linarith, by linarith, by linarith⟩
  rw [inner_sub_left, inner_indicator_trig a b hab1 1 f _ hf,
    inner_indicator_trig (a + t₀) (b + t₀) hab2 1 f _ hf]
  simp only [map_one, one_mul]
  rw [← intervalIntegral.integral_comp_add_right (fun x => trig n A B x) t₀]
  have hper : ∀ x : ℝ, trig n A B (x + t₀) = trig n A B x := by
    intro x
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    simp only [trig, cosN_eq_ofReal, sinN_eq_ofReal]
    have harg : ((3 * k : ℕ) : ℝ) * (x + t₀) = ((3 * k : ℕ) : ℝ) * x + (k : ℤ) * (2 * Real.pi) := by
      simp only [t₀]; push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  simp_rw [hper]
  exact sub_self _

private lemma trig_ident_zero {n : ℕ} (hn : n % 3 ≠ 0) (α : ℂ) (x : ℝ) :
    let g : ℝ → ℂ := fun y => sgn3 n * α * cosN n y + sinN n y
    g (x + t₀) + g (-x - t₀) + (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2) * g x +
      (1 / 2 - α * (Real.sqrt 3 : ℂ) / 2) * g (-x) = 0 := by
  intro g
  have hcos_neg : ∀ y : ℝ, cosN n (-y) = cosN n y := fun y => by
    simp only [cosN_eq_ofReal, mul_neg, Real.cos_neg]
  have hsin_neg : ∀ y : ℝ, sinN n (-y) = -sinN n y := fun y => by
    simp only [sinN_eq_ofReal, mul_neg, Real.sin_neg, Complex.ofReal_neg]
  have hgx : g (x + t₀) + g (-x - t₀) = 2 * sgn3 n * α * cosN n (x + t₀) := by
    have hneg : -x - t₀ = -(x + t₀) := by ring
    simp only [g, hneg, hcos_neg, hsin_neg]
    ring
  have hcomb : (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2) * g x +
      (1 / 2 - α * (Real.sqrt 3 : ℂ) / 2) * g (-x) =
      sgn3 n * α * cosN n x + α * (Real.sqrt 3 : ℂ) * sinN n x := by
    simp only [g, hcos_neg, hsin_neg]
    ring
  have hcos_shift : cosN n (x + t₀) =
      -(1 / 2 : ℂ) * cosN n x - sgn3 n * ((Real.sqrt 3 : ℂ) / 2) * sinN n x := by
    simp only [cosN_eq_ofReal, sinN_eq_ofReal]
    rw [mul_add, Real.cos_add]
    have hncos : Real.cos ((n : ℝ) * t₀) = -(1 / 2) := by
      have h := cos_int_mul_t₀ (n : ℤ)
      have hmod : (n : ℤ) % 3 ≠ 0 := by omega
      simpa [hmod] using h
    have hnsin : Real.sin ((n : ℝ) * t₀) = if n % 3 = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2) := by
      have h := sin_int_mul_t₀ (n : ℤ)
      have hmod0 : (n : ℤ) % 3 ≠ 0 := by omega
      have hmod1 : ((n : ℤ) % 3 = 1) ↔ (n % 3 = 1) := by omega
      simpa [hmod0, hmod1] using h
    rw [hncos, hnsin]
    simp only [sgn3]
    split_ifs <;> push_cast <;> ring
  have hsgn2 : sgn3 n * sgn3 n = 1 := by
    simp only [sgn3]; split_ifs <;> ring
  rw [hgx, add_assoc, hcomb, hcos_shift]
  linear_combination -(α * (Real.sqrt 3 : ℂ) * sinN n x) * hsgn2

private lemma four_piece_orth (α : ℂ) {f : Arc t₀} {n : ℕ} {B : ℂ} (hn : n % 3 ≠ 0)
    (hf : (f : ℝ → ℂ) =ᵐ[arcMeasure t₀] trig n (sgn3 n * α * B) B) :
    let h : Arc t₀ :=
      (memLp_indicator_Ioc (-t₀) (-t₀ / 2) 1).toLp _ +
      (memLp_indicator_Ioc (-t₀ / 2) 0 (starRingEnd ℂ (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2))).toLp _ +
      (memLp_indicator_Ioc 0 (t₀ / 2) (starRingEnd ℂ (1 / 2 - α * (Real.sqrt 3 : ℂ) / 2))).toLp _ +
      (memLp_indicator_Ioc (t₀ / 2) t₀ 1).toLp _
    inner ℂ h f = 0 := by
  intro h
  have ht0_pos : 0 < t₀ := by simp only [t₀]; positivity
  simp only [h, inner_add_left]
  rw [inner_indicator_trig (-t₀) (-t₀ / 2) ⟨le_rfl, by linarith, by linarith⟩ 1 f _ hf,
    inner_indicator_trig (-t₀ / 2) 0 ⟨by linarith, by linarith, by linarith⟩ _ f _ hf,
    inner_indicator_trig 0 (t₀ / 2) ⟨by linarith, by linarith, by linarith⟩ _ f _ hf,
    inner_indicator_trig (t₀ / 2) t₀ ⟨by linarith, by linarith, le_rfl⟩ 1 f _ hf]
  simp only [map_one, one_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  let g : ℝ → ℂ := fun y => sgn3 n * α * cosN n y + sinN n y
  have hfg : ∀ y : ℝ, trig n (sgn3 n * α * B) B y = B * g y := fun y => by
    simp only [trig, g]; ring
  simp_rw [hfg, intervalIntegral.integral_const_mul]
  have hg_cont : Continuous g := by unfold g cosN sinN; fun_prop
  have hi1 : ∫ x in (-t₀)..(-t₀ / 2), g x = ∫ x in (-t₀ / 2)..0, g (-x - t₀) := by
    have h1 := intervalIntegral.integral_comp_neg (a := t₀ / 2) (b := t₀) g
    have h2 := intervalIntegral.integral_comp_add_right (fun y => g (-y)) t₀ (a := -t₀ / 2) (b := 0)
    rw [show -t₀ / 2 + t₀ = t₀ / 2 by ring, show (0 : ℝ) + t₀ = t₀ by ring] at h2
    simp_rw [show ∀ x : ℝ, -(x + t₀) = -x - t₀ by intro x; ring] at h2
    rw [h2, h1, show -(t₀ / 2) = -t₀ / 2 by ring]
  have hi3 : ∫ x in (0 : ℝ)..(t₀ / 2), g x = ∫ x in (-t₀ / 2)..0, g (-x) := by
    have h := intervalIntegral.integral_comp_neg (a := -t₀ / 2) (b := 0) g
    rw [neg_zero, show -(-t₀ / 2) = t₀ / 2 by ring] at h
    exact h.symm
  have hi4 : ∫ x in (t₀ / 2)..t₀, g x = ∫ x in (-t₀ / 2)..0, g (x + t₀) := by
    have h := intervalIntegral.integral_comp_add_right g t₀ (a := -t₀ / 2) (b := 0)
    have h3 : -t₀ / 2 + t₀ = t₀ / 2 := by ring
    have h4 : 0 + t₀ = t₀ := by ring
    rw [h3, h4] at h
    exact h.symm
  rw [hi1, hi3, hi4]
  have hint_g1 : IntervalIntegrable (fun x => g (x + t₀)) volume (-t₀ / 2) 0 :=
    (hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hint_g2 : IntervalIntegrable (fun x => g (-x - t₀)) volume (-t₀ / 2) 0 :=
    (hg_cont.comp (continuous_neg.sub continuous_const)).intervalIntegrable _ _
  have hint_g3 : IntervalIntegrable (fun x => (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2) * g x) volume (-t₀ / 2) 0 :=
    (continuous_const.mul hg_cont).intervalIntegrable _ _
  have hint_g4 : IntervalIntegrable (fun x => (1 / 2 - α * (Real.sqrt 3 : ℂ) / 2) * g (-x)) volume (-t₀ / 2) 0 :=
    (continuous_const.mul (hg_cont.comp continuous_neg)).intervalIntegrable _ _
  have hsum_int :
      (∫ x in (-t₀ / 2)..0, g (x + t₀)) + (∫ x in (-t₀ / 2)..0, g (-x - t₀)) +
      (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2) * (∫ x in (-t₀ / 2)..0, g x) +
      (1 / 2 - α * (Real.sqrt 3 : ℂ) / 2) * (∫ x in (-t₀ / 2)..0, g (-x)) = 0 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint_g1 hint_g2,
      ← intervalIntegral.integral_add (hint_g1.add hint_g2) hint_g3,
      ← intervalIntegral.integral_add ((hint_g1.add hint_g2).add hint_g3) hint_g4]
    have hzero : ∀ x : ℝ, g (x + t₀) + g (-x - t₀) +
        (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2) * g x +
        (1 / 2 - α * (Real.sqrt 3 : ℂ) / 2) * g (-x) = 0 := fun x => trig_ident_zero hn α x
    simp_rw [hzero]
    exact intervalIntegral.integral_zero
  linear_combination B * hsum_int

private lemma not_hasRestrictedEigenbasis_t₀ : ¬ HasRestrictedEigenbasis t₀ := by
  rintro ⟨ι, b, hb⟩
  choose freq A B hrep using hb
  have ht0_pos : 0 < t₀ := by simp only [t₀]; positivity
  have hbnz : ∀ i : ι, b i ≠ 0 := fun i h0 => by
    have := b.orthonormal.1 i
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hfreq_ne_zero_ab : ∀ i : ι, A i ≠ 0 ∨ B i ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    have h0 : (b i : ℝ → ℂ) =ᵐ[arcMeasure t₀] (0 : Arc t₀) := by
      filter_upwards [hrep i, Lp.coeFn_zero ℂ 2 (arcMeasure t₀)] with x hx hz
      rw [hx, hz, trig, h.1, h.2]
      simp
    exact hbnz i (Lp.ext_iff.mpr h0)
  by_cases h3 : ∃ i1 i2 i3 : ι,
      freq i1 % 3 ≠ 0 ∧ freq i2 % 3 ≠ 0 ∧ freq i3 % 3 ≠ 0 ∧
      freq i1 ≠ freq i2 ∧ freq i1 ≠ freq i3 ∧ freq i2 ≠ freq i3
  · obtain ⟨i1, i2, i3, hf1, hf2, hf3, h12, h13, h23⟩ := h3
    have horth12 : starRingEnd ℂ (A i1) * A i2 = sgn3 (freq i1) * sgn3 (freq i2) * (starRingEnd ℂ (B i1) * B i2) :=
      orth_mod3_nonzero (hrep i1) (hrep i2) h12 hf1 hf2 (b.orthonormal.2 (fun h => h12 (congrArg freq h)))
    have horth13 : starRingEnd ℂ (A i1) * A i3 = sgn3 (freq i1) * sgn3 (freq i3) * (starRingEnd ℂ (B i1) * B i3) :=
      orth_mod3_nonzero (hrep i1) (hrep i3) h13 hf1 hf3 (b.orthonormal.2 (fun h => h13 (congrArg freq h)))
    have horth23 : starRingEnd ℂ (A i2) * A i3 = sgn3 (freq i2) * sgn3 (freq i3) * (starRingEnd ℂ (B i2) * B i3) :=
      orth_mod3_nonzero (hrep i2) (hrep i3) h23 hf2 hf3 (b.orthonormal.2 (fun h => h23 (congrArg freq h)))
    have hsgn_ne : ∀ m, sgn3 m ≠ 0 := fun m => by simp only [sgn3]; split_ifs <;> norm_num
    have hsgn_sq : ∀ m, sgn3 m * sgn3 m = 1 := fun m => by simp only [sgn3]; split_ifs <;> ring
    have hsgn_conj : ∀ m, starRingEnd ℂ (sgn3 m) = sgn3 m := fun m => by simp only [sgn3]; split_ifs <;> simp
    have hAB_nz : ∀ i j k : ι,
        freq i % 3 ≠ 0 → freq j % 3 ≠ 0 → freq k % 3 ≠ 0 →
        freq i ≠ freq j → freq i ≠ freq k → freq j ≠ freq k →
        A i ≠ 0 ∧ B i ≠ 0 := by
      intro i j k hfi hfj hfk hij hik hjk
      have hij' := orth_mod3_nonzero (hrep i) (hrep j) hij hfi hfj (b.orthonormal.2 (fun h => hij (congrArg freq h)))
      have hik' := orth_mod3_nonzero (hrep i) (hrep k) hik hfi hfk (b.orthonormal.2 (fun h => hik (congrArg freq h)))
      have hjk' := orth_mod3_nonzero (hrep j) (hrep k) hjk hfj hfk (b.orthonormal.2 (fun h => hjk (congrArg freq h)))
      constructor
      · intro hAi
        have hBi : B i ≠ 0 := (hfreq_ne_zero_ab i).resolve_left (not_not.mpr hAi)
        rw [hAi, map_zero, zero_mul] at hij' hik'
        have hBj : B j = 0 := by
          have := (mul_eq_zero.mp hij'.symm).resolve_left (mul_ne_zero (hsgn_ne _) (hsgn_ne _))
          exact (mul_eq_zero.mp this).resolve_left (by simp [hBi])
        have hBk : B k = 0 := by
          have := (mul_eq_zero.mp hik'.symm).resolve_left (mul_ne_zero (hsgn_ne _) (hsgn_ne _))
          exact (mul_eq_zero.mp this).resolve_left (by simp [hBi])
        have hAj : A j ≠ 0 := (hfreq_ne_zero_ab j).resolve_right (not_not.mpr hBj)
        have hAk : A k ≠ 0 := (hfreq_ne_zero_ab k).resolve_right (not_not.mpr hBk)
        rw [hBj, hBk, map_zero, zero_mul, mul_zero] at hjk'
        exact mul_ne_zero (by simp [hAj]) hAk hjk'
      · intro hBi
        have hAi : A i ≠ 0 := (hfreq_ne_zero_ab i).resolve_right (not_not.mpr hBi)
        rw [hBi, map_zero, zero_mul, mul_zero] at hij' hik'
        have hAj : A j = 0 := (mul_eq_zero.mp hij').resolve_left (by simp [hAi])
        have hAk : A k = 0 := (mul_eq_zero.mp hik').resolve_left (by simp [hAi])
        have hBj : B j ≠ 0 := (hfreq_ne_zero_ab j).resolve_left (not_not.mpr hAj)
        have hBk : B k ≠ 0 := (hfreq_ne_zero_ab k).resolve_left (not_not.mpr hAk)
        rw [hAj, hAk, map_zero, zero_mul] at hjk'
        have := (mul_eq_zero.mp hjk'.symm).resolve_left (mul_ne_zero (hsgn_ne _) (hsgn_ne _))
        exact mul_ne_zero (by simp [hBj]) hBk this
    obtain ⟨hA1, hB1⟩ := hAB_nz i1 i2 i3 hf1 hf2 hf3 h12 h13 h23
    obtain ⟨hA2, hB2⟩ := hAB_nz i2 i1 i3 hf2 hf1 hf3 h12.symm h23 h13
    obtain ⟨hA3, hB3⟩ := hAB_nz i3 i1 i2 hf3 hf1 hf2 h13.symm h23.symm h12
    let q1 : ℂ := sgn3 (freq i1) * (A i1 / B i1)
    let q2 : ℂ := sgn3 (freq i2) * (A i2 / B i2)
    let q3 : ℂ := sgn3 (freq i3) * (A i3 / B i3)
    have hq_rel : ∀ (x y : ι),
        starRingEnd ℂ (A x) * A y = sgn3 (freq x) * sgn3 (freq y) * (starRingEnd ℂ (B x) * B y) →
        B x ≠ 0 → B y ≠ 0 →
        starRingEnd ℂ (sgn3 (freq x) * (A x / B x)) * (sgn3 (freq y) * (A y / B y)) = 1 := by
      intro x y hxy hBx hBy
      rw [map_mul, map_div₀, hsgn_conj]
      have hBx' : starRingEnd ℂ (B x) ≠ 0 := by simp [hBx]
      have h1 : sgn3 (freq x) * (starRingEnd ℂ (A x) / starRingEnd ℂ (B x)) *
          (sgn3 (freq y) * (A y / B y)) =
          sgn3 (freq x) * sgn3 (freq y) * (starRingEnd ℂ (A x) * A y) /
          (starRingEnd ℂ (B x) * B y) := by ring
      rw [h1, hxy]
      have h2 : sgn3 (freq x) * sgn3 (freq y) * (sgn3 (freq x) * sgn3 (freq y) * (starRingEnd ℂ (B x) * B y)) =
          (sgn3 (freq x) * sgn3 (freq x)) * (sgn3 (freq y) * sgn3 (freq y)) * (starRingEnd ℂ (B x) * B y) := by ring
      rw [h2, hsgn_sq, hsgn_sq, one_mul, one_mul, div_self (mul_ne_zero hBx' hBy)]
    have hq12 : starRingEnd ℂ q1 * q2 = 1 := hq_rel i1 i2 horth12 hB1 hB2
    have hq13 : starRingEnd ℂ q1 * q3 = 1 := hq_rel i1 i3 horth13 hB1 hB3
    have hq23 : starRingEnd ℂ q2 * q3 = 1 := hq_rel i2 i3 horth23 hB2 hB3
    have hq1_ne : starRingEnd ℂ q1 ≠ 0 := fun h0 => by rw [h0, zero_mul] at hq12; exact zero_ne_one hq12
    have hq23_eq : q2 = q3 := mul_left_cancel₀ hq1_ne (hq12.trans hq13.symm)
    have hq2_unit : starRingEnd ℂ q2 * q2 = 1 := by rw [← hq23_eq] at hq23; exact hq23
    have hq2_ne : q2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq2_unit; exact zero_ne_one hq2_unit
    have hq1_eq_q2 : q1 = q2 := by
      have hconj_eq : starRingEnd ℂ q1 = starRingEnd ℂ q2 :=
        mul_right_cancel₀ hq2_ne (hq12.trans hq2_unit.symm)
      simpa using congrArg (starRingEnd ℂ) hconj_eq
    let α : ℂ := q1
    have hα_unit : starRingEnd ℂ α * α = 1 := by
      change starRingEnd ℂ q1 * q1 = 1
      rw [hq1_eq_q2]; exact hq2_unit
    have hα_ne : α ≠ 0 := fun h0 => by rw [h0, mul_zero] at hα_unit; exact zero_ne_one hα_unit
    have hA_eq_all : ∀ i : ι, freq i % 3 ≠ 0 → A i = sgn3 (freq i) * α * B i := by
      intro i hfi
      have hrel : ∃ r : ι, freq r % 3 ≠ 0 ∧ freq r ≠ freq i ∧ B r ≠ 0 ∧ sgn3 (freq r) * (A r / B r) = α := by
        by_cases h : freq i1 ≠ freq i
        · exact ⟨i1, hf1, h, hB1, rfl⟩
        · exact ⟨i2, hf2, fun h' => h12 ((not_ne_iff.mp h).trans h'.symm), hB2, hq1_eq_q2.symm⟩
      obtain ⟨r, hfr, hri, hBr, hqr⟩ := hrel
      have horth_ri := orth_mod3_nonzero (hrep r) (hrep i) hri hfr hfi
        (b.orthonormal.2 (fun h => hri (congrArg freq h)))
      have hAr : A r = sgn3 (freq r) * α * B r := by
        have h1 : A r / B r = sgn3 (freq r) * α := by
          calc A r / B r = (sgn3 (freq r) * sgn3 (freq r)) * (A r / B r) := by rw [hsgn_sq, one_mul]
            _ = sgn3 (freq r) * (sgn3 (freq r) * (A r / B r)) := by ring
            _ = sgn3 (freq r) * α := by rw [hqr]
        exact (div_eq_iff hBr).mp h1
      rw [hAr, map_mul, map_mul, hsgn_conj] at horth_ri
      have hBr' : starRingEnd ℂ (B r) ≠ 0 := by simp [hBr]
      have hcancel : starRingEnd ℂ (B r) * (sgn3 (freq r) * starRingEnd ℂ α * A i -
          sgn3 (freq r) * sgn3 (freq i) * B i) = 0 := by
        linear_combination horth_ri
      have hlin := sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hBr')
      have hlin2 : sgn3 (freq r) * (starRingEnd ℂ α * A i - sgn3 (freq i) * B i) = 0 := by
        linear_combination hlin
      have hlin3 := sub_eq_zero.mp ((mul_eq_zero.mp hlin2).resolve_left (hsgn_ne _))
      linear_combination α * hlin3 - A i * hα_unit
    have hno_mod3_zero : ∀ i : ι, freq i % 3 ≠ 0 := by
      intro i hfi0
      have h1 := orth_mod3_zero (hrep i) (hrep i1) hfi0 hf1
        (b.orthonormal.2 (fun h => hf1 (h ▸ hfi0)))
      have h2 := orth_mod3_zero (hrep i) (hrep i2) hfi0 hf2
        (b.orthonormal.2 (fun h => hf2 (h ▸ hfi0)))
      rw [hA_eq_all i1 hf1] at h1
      rw [hA_eq_all i2 hf2] at h2
      have h1' : B i1 * ((freq i1 : ℂ) * sgn3 (freq i1) * α * starRingEnd ℂ (A i) +
          (freq i : ℂ) * starRingEnd ℂ (B i)) = 0 := by linear_combination h1
      have h2' : B i2 * ((freq i2 : ℂ) * sgn3 (freq i2) * α * starRingEnd ℂ (A i) +
          (freq i : ℂ) * starRingEnd ℂ (B i)) = 0 := by linear_combination h2
      have e1 := (mul_eq_zero.mp h1').resolve_left hB1
      have e2 := (mul_eq_zero.mp h2').resolve_left hB2
      have hsub : ((freq i1 : ℂ) * sgn3 (freq i1) - (freq i2 : ℂ) * sgn3 (freq i2)) *
          (α * starRingEnd ℂ (A i)) = 0 := by linear_combination e1 - e2
      have hne_ms : (freq i1 : ℂ) * sgn3 (freq i1) - (freq i2 : ℂ) * sgn3 (freq i2) ≠ 0 := by
        simp only [sgn3]
        split_ifs with c1 c2 c2
        · simp only [mul_one, sub_ne_zero]; exact_mod_cast h12
        · have hpos : 0 < freq i1 + freq i2 := by omega
          have : (freq i1 : ℂ) * 1 - (freq i2 : ℂ) * -1 = ((freq i1 + freq i2 : ℕ) : ℂ) := by
            push_cast; ring
          rw [this]; exact_mod_cast hpos.ne'
        · have hpos : 0 < freq i1 + freq i2 := by omega
          have : (freq i1 : ℂ) * -1 - (freq i2 : ℂ) * 1 = -((freq i1 + freq i2 : ℕ) : ℂ) := by
            push_cast; ring
          rw [this, neg_ne_zero]; exact_mod_cast hpos.ne'
        · have : (freq i1 : ℂ) * -1 - (freq i2 : ℂ) * -1 = -((freq i1 : ℂ) - (freq i2 : ℂ)) := by ring
          rw [this, neg_ne_zero, sub_ne_zero]; exact_mod_cast h12
      have hAi0 : A i = 0 := by
        have h := (mul_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hne_ms)).resolve_left hα_ne
        simpa using congrArg (starRingEnd ℂ) h
      rw [hAi0, map_zero, mul_zero, zero_add] at e1
      by_cases hfi_eq0 : freq i = 0
      · have h0 : (b i : ℝ → ℂ) =ᵐ[arcMeasure t₀] (0 : Arc t₀) := by
          filter_upwards [hrep i, Lp.coeFn_zero ℂ 2 (arcMeasure t₀)] with x hx hz
          rw [hx, hz, trig, hAi0, hfi_eq0, sinN]
          simp
        exact hbnz i (Lp.ext_iff.mpr h0)
      · have hBi0 : B i = 0 := by
          have h := (mul_eq_zero.mp e1).resolve_left (Nat.cast_ne_zero.mpr hfi_eq0)
          simpa using congrArg (starRingEnd ℂ) h
        rcases hfreq_ne_zero_ab i with h | h
        · exact h hAi0
        · exact h hBi0
    let h : Arc t₀ :=
      (memLp_indicator_Ioc (-t₀) (-t₀ / 2) 1).toLp _ +
      (memLp_indicator_Ioc (-t₀ / 2) 0 (starRingEnd ℂ (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2))).toLp _ +
      (memLp_indicator_Ioc 0 (t₀ / 2) (starRingEnd ℂ (1 / 2 - α * (Real.sqrt 3 : ℂ) / 2))).toLp _ +
      (memLp_indicator_Ioc (t₀ / 2) t₀ 1).toLp _
    have hh_orth : ∀ i : ι, inner ℂ (b i) h = 0 := by
      intro i
      have h1 : inner ℂ h (b i) = 0 := by
        have hrep' : (b i : ℝ → ℂ) =ᵐ[arcMeasure t₀] trig (freq i) (sgn3 (freq i) * α * B i) (B i) := by
          rw [← hA_eq_all i (hno_mod3_zero i)]
          exact hrep i
        exact four_piece_orth α (hno_mod3_zero i) hrep'
      rw [← inner_conj_symm, h1, map_zero]
    have hh_eq0 : h = 0 := by
      apply b.repr.injective
      ext i
      rw [map_zero, b.repr_apply_apply, hh_orth i]
      rfl
    have hinner_pos : inner ℂ ((memLp_indicator_Ioc (t₀ / 2) t₀ 1).toLp _) h = ((t₀ / 2 : ℝ) : ℂ) := by
      have hae : (h : ℝ → ℂ) =ᵐ[arcMeasure t₀]
          (Set.indicator (Ioc (-t₀) (-t₀ / 2)) (fun _ => (1 : ℂ)) +
          Set.indicator (Ioc (-t₀ / 2) 0) (fun _ => starRingEnd ℂ (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2)) +
          Set.indicator (Ioc 0 (t₀ / 2)) (fun _ => starRingEnd ℂ (1 / 2 - α * (Real.sqrt 3 : ℂ) / 2)) +
          Set.indicator (Ioc (t₀ / 2) t₀) (fun _ => (1 : ℂ))) := by
        filter_upwards [
          Lp.coeFn_add ((memLp_indicator_Ioc (-t₀) (-t₀ / 2) 1).toLp _ +
            (memLp_indicator_Ioc (-t₀ / 2) 0 (starRingEnd ℂ (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2))).toLp _ +
            (memLp_indicator_Ioc 0 (t₀ / 2) (starRingEnd ℂ (1 / 2 - α * (Real.sqrt 3 : ℂ) / 2))).toLp _)
            ((memLp_indicator_Ioc (t₀ / 2) t₀ 1).toLp _),
          Lp.coeFn_add ((memLp_indicator_Ioc (-t₀) (-t₀ / 2) 1).toLp _ +
            (memLp_indicator_Ioc (-t₀ / 2) 0 (starRingEnd ℂ (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2))).toLp _)
            ((memLp_indicator_Ioc 0 (t₀ / 2) (starRingEnd ℂ (1 / 2 - α * (Real.sqrt 3 : ℂ) / 2))).toLp _),
          Lp.coeFn_add ((memLp_indicator_Ioc (-t₀) (-t₀ / 2) 1).toLp _)
            ((memLp_indicator_Ioc (-t₀ / 2) 0 (starRingEnd ℂ (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2))).toLp _),
          (memLp_indicator_Ioc (-t₀) (-t₀ / 2) 1).coeFn_toLp,
          (memLp_indicator_Ioc (-t₀ / 2) 0 (starRingEnd ℂ (1 / 2 + α * (Real.sqrt 3 : ℂ) / 2))).coeFn_toLp,
          (memLp_indicator_Ioc 0 (t₀ / 2) (starRingEnd ℂ (1 / 2 - α * (Real.sqrt 3 : ℂ) / 2))).coeFn_toLp,
          (memLp_indicator_Ioc (t₀ / 2) t₀ 1).coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
        simp only [h, Pi.add_apply] at h1 h2 h3 ⊢
        rw [h1, h2, h3, h4, h5, h6, h7]
      rw [L2.inner_def]
      have hae2 : (fun x => inner ℂ (((memLp_indicator_Ioc (t₀ / 2) t₀ 1).toLp _) x) (h x)) =ᵐ[arcMeasure t₀]
          Set.indicator (Ioc (t₀ / 2) t₀) (fun _ => (1 : ℂ)) := by
        filter_upwards [(memLp_indicator_Ioc (t₀ / 2) t₀ 1).coeFn_toLp, hae] with x hx1 hxh
        rw [hx1, hxh]
        by_cases hm : x ∈ Ioc (t₀ / 2) t₀
        · have hm1 : x ∉ Ioc (-t₀) (-t₀ / 2) := fun h' => by linarith [hm.1, h'.2]
          have hm2 : x ∉ Ioc (-t₀ / 2) 0 := fun h' => by linarith [hm.1, h'.2]
          have hm3 : x ∉ Ioc 0 (t₀ / 2) := fun h' => by linarith [hm.1, h'.2]
          simp [Set.indicator_of_mem hm, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2,
            Set.indicator_of_notMem hm3]
        · simp [Set.indicator_of_notMem hm]
      rw [integral_congr_ae hae2, arcMeasure, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (by linarith) le_rfl),
        ← intervalIntegral.integral_of_le (by linarith)]
      simp only [intervalIntegral.integral_const, mul_one, Complex.real_smul]
      push_cast; ring
    rw [hh_eq0, inner_zero_right] at hinner_pos
    have ht0_ne : ((t₀ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : t₀ / 2 ≠ 0)
    exact ht0_ne hinner_pos.symm
  · -- At most 2 distinct frequencies mod 3 != 0
    have hex2 : ∃ m1 m2 : ℕ, ∀ i : ι, freq i % 3 ≠ 0 → freq i = m1 ∨ freq i = m2 := by
      by_cases h1 : ∃ i1 : ι, freq i1 % 3 ≠ 0
      · obtain ⟨i1, hi1⟩ := h1
        by_cases h2 : ∃ i2 : ι, freq i2 % 3 ≠ 0 ∧ freq i2 ≠ freq i1
        · obtain ⟨i2, hi2, hne⟩ := h2
          refine ⟨freq i1, freq i2, fun i hfi => ?_⟩
          by_contra hnot
          push Not at hnot
          exact h3 ⟨i1, i2, i, hi1, hi2, hfi, hne.symm, Ne.symm hnot.1, Ne.symm hnot.2⟩
        · refine ⟨freq i1, freq i1, fun i hfi => ?_⟩
          push Not at h2
          exact Or.inl (h2 i hfi)
      · push Not at h1
        exact ⟨0, 0, fun i hfi => absurd (h1 i) hfi⟩
    obtain ⟨m1, m2, hm12⟩ := hex2
    let a : Fin 5 → ℝ := fun r => -((r : ℕ) + 1 : ℝ) * (t₀ / 5)
    let b' : Fin 5 → ℝ := fun r => -(r : ℕ) * (t₀ / 5)
    let u : Fin 5 → Arc t₀ := fun r =>
      (memLp_indicator_Ioc (a r) (b' r) 1).toLp _ -
      (memLp_indicator_Ioc (a r + t₀) (b' r + t₀) 1).toLp _
    have hab_r : ∀ r : Fin 5, -t₀ ≤ a r ∧ a r ≤ b' r ∧ b' r ≤ 0 := by
      intro r
      have hr : ((r : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ r.isLt
      have hr0 : (0 : ℝ) ≤ (r : ℕ) := Nat.cast_nonneg _
      refine ⟨?_, ?_, ?_⟩ <;> simp only [a, b'] <;> nlinarith
    have hu_orth_mod0 : ∀ (r : Fin 5) (i : ι), freq i % 3 = 0 → inner ℂ (u r) (b i) = 0 :=
      fun r i hfi => step_anti_orth_mod3_zero (a r) (b' r) (hab_r r) (b i) (freq i) (A i) (B i) hfi (hrep i)
    have hfin : IsFiniteMeasure (arcMeasure t₀) := ⟨by
      simp only [arcMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    have hmem_cont : ∀ (g : ℝ → ℂ), Continuous g → MemLp g 2 (arcMeasure t₀) := fun g hg => by
      have hbd : ∃ C : ℝ, ∀ x ∈ Icc (-t₀) t₀, ‖g x‖ ≤ C := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
        exact ⟨C, hC⟩
      obtain ⟨C, hC⟩ := hbd
      refine MemLp.of_bound hg.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC x ⟨hx.1.le, hx.2⟩
    let c1Lp : Arc t₀ := (hmem_cont (cosN m1) (by unfold cosN; fun_prop)).toLp _
    let s1Lp : Arc t₀ := (hmem_cont (sinN m1) (by unfold sinN; fun_prop)).toLp _
    let c2Lp : Arc t₀ := (hmem_cont (cosN m2) (by unfold cosN; fun_prop)).toLp _
    let s2Lp : Arc t₀ := (hmem_cont (sinN m2) (by unfold sinN; fun_prop)).toLp _
    let g4 : Fin 4 → Arc t₀ := ![c1Lp, s1Lp, c2Lp, s2Lp]
    let L : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
      { toFun := fun c k => ∑ r : Fin 5, c r * inner ℂ (g4 k) (u r)
        map_add' := fun c1 c2 => by ext k; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun s c => by ext k; simp [mul_assoc, Finset.mul_sum] }
    have hrank : Module.finrank ℂ (Fin 4 → ℂ) < Module.finrank ℂ (Fin 5 → ℂ) := by
      simp
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let h : Arc t₀ := ∑ r : Fin 5, c r • u r
    have hh_inner_g4 : ∀ k : Fin 4, inner ℂ (g4 k) h = 0 := by
      intro k
      have hk := congrFun (LinearMap.mem_ker.mp hc_ker) k
      simpa only [h, L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, inner_sum,
        inner_smul_right] using hk
    have hh_orth : ∀ i : ι, inner ℂ (b i) h = 0 := by
      intro i
      by_cases hfi : freq i % 3 = 0
      · simp only [h, inner_sum, inner_smul_right]
        refine Finset.sum_eq_zero fun r _ => ?_
        have h1 : inner ℂ (b i) (u r) = 0 := by
          rw [← inner_conj_symm, hu_orth_mod0 r i hfi, map_zero]
        rw [h1, mul_zero]
      · have hbi_eq : b i = A i • (if freq i = m1 then c1Lp else c2Lp) +
            B i • (if freq i = m1 then s1Lp else s2Lp) := by
          rcases hm12 i hfi with h1 | h2
          · simp only [h1, ↓reduceIte]
            apply Lp.ext_iff.mpr
            filter_upwards [hrep i, Lp.coeFn_add (A i • c1Lp) (B i • s1Lp),
              Lp.coeFn_smul (A i) c1Lp, Lp.coeFn_smul (B i) s1Lp,
              (hmem_cont (cosN m1) (by unfold cosN; fun_prop)).coeFn_toLp,
              (hmem_cont (sinN m1) (by unfold sinN; fun_prop)).coeFn_toLp] with x hx ha hs1 hs2 hc1 hs1'
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs1 hs2 ⊢
            rw [hx, ha, hs1, hs2, hc1, hs1', trig, h1]
          · by_cases h1 : freq i = m1
            · simp only [h1, ↓reduceIte]
              apply Lp.ext_iff.mpr
              filter_upwards [hrep i, Lp.coeFn_add (A i • c1Lp) (B i • s1Lp),
                Lp.coeFn_smul (A i) c1Lp, Lp.coeFn_smul (B i) s1Lp,
                (hmem_cont (cosN m1) (by unfold cosN; fun_prop)).coeFn_toLp,
                (hmem_cont (sinN m1) (by unfold sinN; fun_prop)).coeFn_toLp] with x hx ha hs1 hs2 hc1 hs1'
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs1 hs2 ⊢
              rw [hx, ha, hs1, hs2, hc1, hs1', trig, h1]
            · simp only [h1, ↓reduceIte]
              apply Lp.ext_iff.mpr
              filter_upwards [hrep i, Lp.coeFn_add (A i • c2Lp) (B i • s2Lp),
                Lp.coeFn_smul (A i) c2Lp, Lp.coeFn_smul (B i) s2Lp,
                (hmem_cont (cosN m2) (by unfold cosN; fun_prop)).coeFn_toLp,
                (hmem_cont (sinN m2) (by unfold sinN; fun_prop)).coeFn_toLp] with x hx ha hs1 hs2 hc2 hs2'
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs1 hs2 ⊢
              rw [hx, ha, hs1, hs2, hc2, hs2', trig, h2]
        rw [hbi_eq, inner_add_left, inner_smul_left, inner_smul_left]
        split_ifs
        · rw [show c1Lp = g4 0 from rfl, show s1Lp = g4 1 from rfl, hh_inner_g4 0, hh_inner_g4 1]
          simp
        · rw [show c2Lp = g4 2 from rfl, show s2Lp = g4 3 from rfl, hh_inner_g4 2, hh_inner_g4 3]
          simp
    have hh_eq0 : h = 0 := by
      apply b.repr.injective
      ext i
      rw [map_zero, b.repr_apply_apply, hh_orth i]
      rfl
    have hc_exists : ∃ r0 : Fin 5, c r0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    obtain ⟨r0, hr0⟩ := hc_exists
    have hinner_r0 : inner ℂ ((memLp_indicator_Ioc (a r0) (b' r0) 1).toLp _) h =
        c r0 * ((t₀ / 5 : ℝ) : ℂ) := by
      have hterm : ∀ r : Fin 5,
          inner ℂ ((memLp_indicator_Ioc (a r0) (b' r0) 1).toLp _) (u r) =
            if r = r0 then ((t₀ / 5 : ℝ) : ℂ) else 0 := by
        intro r
        rw [L2.inner_def]
        have hae : (fun x => inner ℂ (((memLp_indicator_Ioc (a r0) (b' r0) 1).toLp _) x) ((u r) x)) =ᵐ[arcMeasure t₀]
            if r = r0 then Set.indicator (Ioc (a r0) (b' r0)) (fun _ => (1 : ℂ)) else 0 := by
          filter_upwards [(memLp_indicator_Ioc (a r0) (b' r0) 1).coeFn_toLp,
            Lp.coeFn_sub ((memLp_indicator_Ioc (a r) (b' r) 1).toLp _)
              ((memLp_indicator_Ioc (a r + t₀) (b' r + t₀) 1).toLp _),
            (memLp_indicator_Ioc (a r) (b' r) 1).coeFn_toLp,
            (memLp_indicator_Ioc (a r + t₀) (b' r + t₀) 1).coeFn_toLp] with x hx0 hsub h1 h2
          simp only [u, Pi.sub_apply] at hsub ⊢
          rw [hx0, hsub, h1, h2]
          by_cases hrr0 : r = r0
          · subst hrr0
            simp only [↓reduceIte]
            by_cases hm : x ∈ Ioc (a r) (b' r)
            · have hm2 : x ∉ Ioc (a r + t₀) (b' r + t₀) := fun h' => by
                have := hab_r r
                linarith [hm.2, h'.1]
              simp [Set.indicator_of_mem hm, Set.indicator_of_notMem hm2]
            · simp [Set.indicator_of_notMem hm]
          · simp only [hrr0, ↓reduceIte, Pi.zero_apply]
            by_cases hm : x ∈ Ioc (a r0) (b' r0)
            · have hm2 : x ∉ Ioc (a r + t₀) (b' r + t₀) := fun h' => by
                have := hab_r r
                have := hab_r r0
                linarith [hm.2, h'.1]
              have hm1 : x ∉ Ioc (a r) (b' r) := fun h' => by
                have hne : (r : ℕ) ≠ (r0 : ℕ) := fun h' => hrr0 (Fin.ext h')
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hle : ((r : ℕ) + 1 : ℝ) ≤ (r0 : ℕ) := by exact_mod_cast hlt
                  simp only [a, b'] at hm h'
                  nlinarith [hm.2, h'.1]
                · have hle : ((r0 : ℕ) + 1 : ℝ) ≤ (r : ℕ) := by exact_mod_cast hgt
                  simp only [a, b'] at hm h'
                  nlinarith [hm.1, h'.2]
              simp [Set.indicator_of_mem hm, Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
            · simp [Set.indicator_of_notMem hm]
        rw [integral_congr_ae hae]
        split_ifs
        · rw [arcMeasure, integral_indicator measurableSet_Ioc,
            Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (hab_r r0).1 (by linarith [(hab_r r0).2.2])),
            ← intervalIntegral.integral_of_le (hab_r r0).2.1]
          simp only [intervalIntegral.integral_const, mul_one, Complex.real_smul, a, b']
          push_cast; ring
        · simp
      simp only [h, inner_sum, inner_smul_right, hterm, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [hh_eq0, inner_zero_right] at hinner_r0
    have hnz : c r0 * ((t₀ / 5 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero hr0 (by exact_mod_cast (by linarith : t₀ / 5 ≠ 0))
    exact hnz hinner_r0.symm

lemma solution_aux : ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧ ¬ HasRestrictedEigenbasis t :=
  ⟨t₀, by simp only [t₀]; positivity, by simp only [t₀]; linarith [Real.pi_pos],
    not_hasRestrictedEigenbasis_t₀⟩

end OMA.S_arxiv_1905_07032

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07032.main := OMA.S_arxiv_1905_07032.solution_aux
