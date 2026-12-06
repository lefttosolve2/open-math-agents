import OMAStatements.S_mo_365502

open Real Set OMA.S_mo_365502
open scoped BigOperators Interval

private lemma frequency_pos (k : ℕ) : 0 < frequency k := by
  unfold frequency
  positivity

private lemma mode_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (mode k) (Real.sqrt 2 * (-Real.sin (frequency k * x) * frequency k)) x := by
  have h := ((hasDerivAt_id x).const_mul (frequency k)).cos.const_mul (Real.sqrt 2)
  change HasDerivAt (fun y : ℝ => Real.sqrt 2 * Real.cos (frequency k * y)) _ x
  simpa only [id_eq, mul_one] using h

private lemma second_deriv (k : ℕ) (x : ℝ) :
    -deriv (deriv (mode k)) x = eigenvalue k * mode k x := by
  have hf : deriv (mode k) =
      fun x => Real.sqrt 2 * (-Real.sin (frequency k * x) * frequency k) :=
    funext fun x => (mode_deriv k x).deriv
  have h := (((hasDerivAt_id x).const_mul (frequency k)).sin.neg.mul_const
    (frequency k)).const_mul (Real.sqrt 2)
  have hh := h.deriv
  simp only [Pi.neg_apply, id_eq, mul_one] at hh
  rw [hf, hh]
  unfold eigenvalue mode
  ring

private lemma mode_periodic (k : ℕ) : Function.Periodic (mode k) 1 := by
  intro x
  unfold mode
  have h : frequency k * (x + 1) = frequency k * x + (↑(k + 1) : ℝ) * (2 * π) := by
    simp [frequency, Nat.cast_add]
    ring
  rw [h, Real.cos_add_nat_mul_two_pi]

private lemma mode_normalized (k : ℕ) : (∫ x in (0 : ℝ)..1, mode k x ^ 2) = 1 := by
  simp only [mode, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
    (f := fun x => Real.cos x ^ 2) (frequency_pos k).ne']
  have hsin : Real.sin (frequency k) = 0 := by
    have h : frequency k = (↑(k + 1) : ℝ) * (2 * π) := by
      simp [frequency, Nat.cast_add]
      ring
    rw [h]
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 (k + 1)
  rw [mul_zero, mul_one, integral_cos_sq]
  simp only [hsin, mul_zero, Real.sin_zero, sub_zero, zero_add, smul_eq_mul]
  field_simp [(frequency_pos k).ne']

private lemma zeta_continuous : Continuous localZeta := by
  unfold localZeta
  apply continuous_tsum (u := fun k : ℕ => 2 / (2 * π) ^ 2 * (1 / (↑(k + 1) : ℝ) ^ 2))
  · intro k
    unfold mode
    fun_prop
  · exact ((summable_nat_add_iff 1).2 hasSum_zeta_two.summable).mul_left _
  · intro k x
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hcos : Real.cos (frequency k * x) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (frequency k * x), sq_nonneg (Real.sin (frequency k * x))]
    unfold mode eigenvalue
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 / frequency k ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        linarith
      _ = _ := by
        rw [frequency, mul_pow, div_mul_eq_div_div]
        ring

private lemma summand (x : ℝ) (k : ℕ) :
    mode k x ^ 2 / eigenvalue k =
      ((2 * π) ^ 2)⁻¹ * (1 / (↑(k + 1) : ℝ) ^ 2 +
        1 / (↑(k + 1) : ℝ) ^ 2 * Real.cos (2 * π * ↑(k + 1) * (2 * x))) := by
  have h : (2 * π * ↑(k + 1) * (2 * x)) = 2 * (frequency k * x) := by
    unfold frequency
    push_cast
    ring
  rw [h, Real.cos_two_mul]
  unfold mode eigenvalue frequency
  rw [mul_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hk : (↑(k + 1) : ℝ) ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hk]
  ring

private lemma zeta_right {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    localZeta x = x ^ 2 - x / 2 + 1 / 12 := by
  have h₂ : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc := hasSum_one_div_nat_pow_mul_cos (k := 1) (by decide) h₂
  have hc' : HasSum (fun k : ℕ => 1 / (k : ℝ) ^ 2 * Real.cos (2 * π * k * (2 * x)))
      (π ^ 2 * ((2 * x) ^ 2 - 2 * x + 1 / 6)) := by
    convert hc using 1
    change π ^ 2 * ((2 * x) ^ 2 - 2 * x + 1 / 6) =
      (-1 : ℝ) ^ 2 * (2 * π) ^ 2 / 2 / (2 : ℝ) * bernoulliFun 2 (2 * x)
    rw [bernoulliFun_two]
    ring
  calc
    localZeta x = ((2 * π) ^ 2)⁻¹ * (π ^ 2 / 6 + π ^ 2 * ((2 * x) ^ 2 - 2 * x + 1 / 6)) := by
      let f := fun k : ℕ => 1 / (k : ℝ) ^ 2 +
        1 / (k : ℝ) ^ 2 * Real.cos (2 * π * k * (2 * x))
      have hf : HasSum f (π ^ 2 / 6 + π ^ 2 * ((2 * x) ^ 2 - 2 * x + 1 / 6)) :=
        hasSum_zeta_two.add hc'
      have hf₀ : f 0 = 0 := by simp [f]
      have h := hf.summable.sum_add_tsum_nat_add 1
      have ht : (∑' k : ℕ, f (k + 1)) = π ^ 2 / 6 + π ^ 2 * ((2 * x) ^ 2 - 2 * x + 1 / 6) := by
        simpa only [Finset.sum_range_one, hf₀, zero_add, hf.tsum_eq] using h
      unfold localZeta
      simp_rw [summand]
      rw [tsum_mul_left]
      exact congrArg (((2 * π) ^ 2)⁻¹ * ·) ht
    _ = _ := by field_simp [Real.pi_ne_zero]; ring

private lemma zeta_even (x : ℝ) : localZeta (-x) = localZeta x := by
  simp [localZeta, mode, mul_neg, Real.cos_neg]

private lemma zeta_nondiff : ¬ DifferentiableAt ℝ localZeta 0 := by
  intro h
  have hh : HasDerivAt localZeta (deriv localZeta 0) (-0) := by simpa using h.hasDerivAt
  have he := hh.comp 0 (hasDerivAt_neg (0 : ℝ))
  have he' : HasDerivAt localZeta (-(deriv localZeta 0)) 0 := by
    simpa [Function.comp_def, zeta_even] using he
  have hd : deriv localZeta 0 = 0 := by linarith [he'.deriv]
  have hp : HasDerivAt (fun x : ℝ => x ^ 2 - x / 2 + 1 / 12) (-(1 / 2)) 0 := by
    have hi : HasDerivAt (fun x : ℝ => x) 1 0 := hasDerivAt_id 0
    simpa only [zero_pow (by decide : 1 ≠ 0), Nat.cast_ofNat, mul_zero, zero_mul, zero_sub, Pi.sub_apply, Pi.pow_apply]
      using ((hi.pow 2).sub (hi.div_const 2)).add_const (1 / 12)
  have hs : (0 : ℝ) ∈ Icc 0 (1 / 2) := by norm_num
  have hw := hp.hasDerivWithinAt.congr_of_mem (fun y hy => zeta_right hy) hs
  have hu := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) 0 hs
  have hbad : derivWithin localZeta (Icc 0 (1 / 2)) 0 = deriv localZeta 0 :=
    h.hasDerivAt.hasDerivWithinAt.derivWithin hu
  rw [hw.derivWithin hu, hd] at hbad
  norm_num at hbad

private lemma spectrum_exhaustive (l : ℝ) (hl : 0 < l) (f : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (per : Function.Periodic f 1) (nonzero : f ≠ 0)
    (eqn : ∀ x, -deriv (deriv f) x = l * f x) :
    ∃ k, l = eigenvalue k := by
  let a := Real.sqrt l
  have ha : 0 < a := Real.sqrt_pos.2 hl
  have haa : a ^ 2 = l := Real.sq_sqrt hl.le
  let A (x : ℝ) := f x * Real.cos (a * x) - deriv f x * Real.sin (a * x) / a
  let B (x : ℝ) := f x * Real.sin (a * x) + deriv f x * Real.cos (a * x) / a
  have hder (x : ℝ) : HasDerivAt (deriv f) (-(a ^ 2 * f x)) x := by
    have h := (hf' x).hasDerivAt
    have hval : deriv (deriv f) x = -(a ^ 2 * f x) := by
      rw [haa]
      linarith [eqn x]
    simpa only [hval] using h
  have ht (x : ℝ) : HasDerivAt (fun y : ℝ => a * y) a x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul a
  have hA (x : ℝ) : HasDerivAt A 0 x := by
    have h := (((hf x).hasDerivAt.mul (ht x).cos).sub
      (((hder x).mul (ht x).sin).div_const a))
    have hv : deriv f x * Real.cos (a * x) + f x * (-Real.sin (a * x) * a) -
        (-(a ^ 2 * f x) * Real.sin (a * x) + deriv f x * (Real.cos (a * x) * a)) / a = 0 := by
      field_simp [ha.ne']
      ring
    rw [hv] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => show A y = _ from rfl)
  have hB (x : ℝ) : HasDerivAt B 0 x := by
    have h := (((hf x).hasDerivAt.mul (ht x).sin).add
      (((hder x).mul (ht x).cos).div_const a))
    have hv : deriv f x * Real.sin (a * x) + f x * (Real.cos (a * x) * a) +
        (-(a ^ 2 * f x) * Real.cos (a * x) + deriv f x * (-Real.sin (a * x) * a)) / a = 0 := by
      field_simp [ha.ne']
      ring
    rw [hv] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => show B y = _ from rfl)
  have constA (x : ℝ) : A x = A 0 :=
    is_const_of_deriv_eq_zero (fun y => (hA y).differentiableAt) (fun y => (hA y).deriv) x 0
  have constB (x : ℝ) : B x = B 0 :=
    is_const_of_deriv_eq_zero (fun y => (hB y).differentiableAt) (fun y => (hB y).deriv) x 0
  have hfp : Function.Periodic (deriv f) 1 := by
    intro x
    have ht₁ := ((hf (x + 1)).hasDerivAt.comp x ((hasDerivAt_id x).add_const 1))
    have hperiod : (f ∘ (fun t : ℝ => t + 1)) = f := funext per
    change HasDerivAt (f ∘ (fun t : ℝ => t + 1)) (deriv f (x + 1) * 1) x at ht₁
    rw [hperiod, mul_one] at ht₁
    exact ht₁.deriv.symm
  have ha1 : f 0 * Real.cos a - (deriv f 0 / a) * Real.sin a = f 0 := by
    have h := constA 1
    have h0 : f 1 = f 0 := by simpa only [zero_add] using per 0
    have h1 : deriv f 1 = deriv f 0 := by simpa only [zero_add] using hfp 0
    dsimp [A] at h
    rw [mul_one, mul_zero, Real.sin_zero, Real.cos_zero, mul_one, mul_zero, zero_div,
      sub_zero, h0, h1] at h
    rw [div_mul_eq_mul_div]
    exact h
  have ha2 : f 0 * Real.sin a + (deriv f 0 / a) * Real.cos a = deriv f 0 / a := by
    have h := constB 1
    have h0 : f 1 = f 0 := by simpa only [zero_add] using per 0
    have h1 : deriv f 1 = deriv f 0 := by simpa only [zero_add] using hfp 0
    dsimp [B] at h
    rw [mul_one, mul_zero, Real.sin_zero, Real.cos_zero, mul_zero, mul_one,
      zero_add, h0, h1] at h
    rw [div_mul_eq_mul_div]
    exact h
  have hpair : 0 < f 0 ^ 2 + (deriv f 0 / a) ^ 2 := by
    by_contra! hn
    have h₀ : f 0 = 0 := by nlinarith only [hn, sq_nonneg (deriv f 0 / a)]
    have h₁ : deriv f 0 / a = 0 := by nlinarith only [hn, sq_nonneg (f 0)]
    apply nonzero
    funext x
    have hAx := constA x
    have hBx := constB x
    have hz : deriv f 0 = 0 := (div_eq_zero_iff.mp h₁).resolve_right ha.ne'
    dsimp [A, B] at hAx hBx
    simp only [h₀, hz, mul_zero, Real.sin_zero, Real.cos_zero, zero_mul, zero_div,
      sub_zero, zero_add] at hAx hBx
    have hcancel : f x = A x * Real.cos (a*x) + B x * Real.sin (a*x) := by
      dsimp [A, B]
      calc
        _ = f x * (Real.sin (a*x)^2 + Real.cos (a*x)^2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = _ := by ring
    have hAz : A x = 0 := hAx
    have hBz : B x = 0 := hBx
    rw [hcancel, hAz, hBz]
    simp
  have hcos : Real.cos a = 1 := by
    have he : (f 0 ^ 2 + (deriv f 0 / a) ^ 2) * (Real.cos a - 1) = 0 := by
      linear_combination (f 0) * ha1 + (deriv f 0 / a) * ha2
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hpair.ne')
  obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff a).mp hcos
  have hjreal : 0 < (j : ℝ) := by
    apply pos_of_mul_pos_left (b := 2 * π)
    · rwa [hj]
    · positivity
  have hjpos : 0 < j := by exact_mod_cast hjreal
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j = (k + 1 : ℕ) := by
    refine ⟨j.toNat - 1, ?_⟩
    have hcast := Int.toNat_of_nonneg hjpos.le
    omega
  refine ⟨k, ?_⟩
  unfold eigenvalue frequency
  rw [hk, Int.cast_natCast] at hj
  rw [← haa, ← hj, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_365502.main := by
  refine ⟨?_, ?_, spectrum_exhaustive, zeta_continuous, zeta_nondiff⟩
  · intro k
    exact ⟨pow_pos (frequency_pos k) 2, mode_periodic k, second_deriv k, mode_normalized k⟩
  · intro a b hab
    have hfreq : frequency a < frequency b := by
      unfold frequency
      apply mul_lt_mul_of_pos_left _ (by positivity)
      exact_mod_cast Nat.add_lt_add_right hab 1
    unfold eigenvalue
    nlinarith [frequency_pos a, frequency_pos b]
