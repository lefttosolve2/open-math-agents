import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Layer 29 (`H1`): Exact `L²([1/2, 5/2])` Harmonic Mode Orthogonality & Dual Envelope Bound

Proves `OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1` (`0 sorryAx`) via exact `L²([1/2, 5/2])` orthogonality of
`{exp(-2π i k N u)}_{k ∈ I}` (`Real.sin_int_mul_pi` at half-integer endpoints `1/2` and `5/2`),
`|w(u)| ≤ 16/9`, and `|Real.log u| ≤ 3/2` (`Real.log_le_sub_one_of_pos`).
-/

open Complex Finset MeasureTheory
open scoped BigOperators

private lemma harmonic_pair_integral
    (N k₁ k₂ : ℕ) (hN1 : 1 ≤ N) :
    (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      Real.cos (2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u)) =
      if k₁ = k₂ then (2 : ℝ) else 0 := by
  by_cases hEq : k₁ = k₂
  · subst hEq
    simp only [sub_self, zero_mul, mul_zero, Real.cos_zero, ↓reduceIte]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · simp only [hEq, ↓reduceIte]
    let m : ℤ := ((k₂ : ℤ) - (k₁ : ℤ)) * (N : ℤ)
    have hm_cast : ((m : ℤ) : ℝ) = ((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ) := by
      dsimp only [m]; push_cast; ring
    by_cases hm0 : m = 0
    · exfalso
      have hMul0 := Int.mul_eq_zero.mp hm0
      rcases hMul0 with hk | hN0
      · have : (k₂ : ℤ) = (k₁ : ℤ) := sub_eq_zero.mp hk
        exact hEq (Int.ofNat.inj this.symm)
      · have hN_zero : N = 0 := Int.ofNat.inj hN0
        omega
    · let ω : ℝ := 2 * Real.pi * (m : ℝ)
      have hω_ne : ω ≠ 0 := by
        dsimp only [ω]
        exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm0)
      let Φ : ℝ → ℝ := fun u => Real.sin (ω * u) / ω
      have hDeriv : ∀ u : ℝ, HasDerivAt Φ (Real.cos (ω * u)) u := by
        intro u
        have hArg : HasDerivAt (fun x : ℝ => ω * x) ω u :=
          ((hasDerivAt_id' u).const_mul ω).congr_deriv (by ring)
        exact (hArg.sin.div_const ω).congr_deriv (by field_simp [hω_ne])
      have hCont : Continuous (fun u : ℝ => Real.cos (ω * u)) := by fun_prop
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (1 / 2 : ℝ)) (b := (5 / 2 : ℝ)) (fun u _ => hDeriv u)
        (hCont.intervalIntegrable (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
      have hRewrite :
          (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
            Real.cos (2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u)) =
          ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), Real.cos (ω * u) := by
        refine intervalIntegral.integral_congr (fun u _ => ?_)
        dsimp only [ω]
        rw [hm_cast]
      rw [hRewrite, hFTC]
      dsimp only [Φ]
      have hArg5 : ω * (5 / 2 : ℝ) = (((5 * m : ℤ) : ℝ) * Real.pi) := by
        dsimp only [ω]; push_cast; ring
      have hArg1 : ω * (1 / 2 : ℝ) = (((m : ℤ) : ℝ) * Real.pi) := by
        dsimp only [ω]; ring
      rw [hArg5, hArg1, Real.sin_int_mul_pi (5 * m), Real.sin_int_mul_pi m]
      ring

private lemma harmonic_sum_l2_orthogonality
    (N : ℕ) (I : Finset ℕ) (hN1 : 1 ≤ N) :
    (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      ‖∑ k ∈ I,
        Complex.exp (((-2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ)) =
      2 * (I.card : ℝ) := by
  have hPointwise : ∀ u : ℝ,
      ‖∑ k ∈ I,
        Complex.exp (((-2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ) =
      ∑ k₁ ∈ I, ∑ k₂ ∈ I,
        Real.cos (2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u) := by
    intro u
    let e : ℕ → ℂ := fun k =>
      Complex.exp (((-2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)
    change ‖∑ k ∈ I, e k‖ ^ (2 : ℕ) = _
    have hNormRe : ‖∑ k ∈ I, e k‖ ^ (2 : ℕ) = ((∑ k₁ ∈ I, e k₁) * star (∑ k₂ ∈ I, e k₂)).re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re]
    rw [hNormRe, star_sum, Finset.sum_mul]
    have hReSum : (∑ k₁ ∈ I, e k₁ * ∑ k₂ ∈ I, star (e k₂)).re =
        ∑ k₁ ∈ I, ∑ k₂ ∈ I, (e k₁ * star (e k₂)).re := by
      simp_rw [Finset.mul_sum, Complex.re_sum]
    rw [hReSum]
    refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => ?_))
    dsimp only [e]
    have hStar :
        star (Complex.exp (((-2 * Real.pi * (k₂ : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((2 * Real.pi * (k₂ : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      push_cast
      ring
    rw [hStar, ← Complex.exp_add]
    have hPhase :
        ((-2 * Real.pi * (k₁ : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I +
          ((2 * Real.pi * (k₂ : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hPhase, Complex.exp_ofReal_mul_I_re]
  have hIntEq :
      (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ‖∑ k ∈ I,
          Complex.exp (((-2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ)) =
      ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ k₁ ∈ I, ∑ k₂ ∈ I,
          Real.cos (2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u) :=
    intervalIntegral.integral_congr (fun u _ => hPointwise u)
  rw [hIntEq]
  have hSwap1 :
      (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ k₁ ∈ I, ∑ k₂ ∈ I,
          Real.cos (2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u)) =
      ∑ k₁ ∈ I, ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ k₂ ∈ I, Real.cos (2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u) := by
    refine intervalIntegral.integral_finsetSum (fun k₁ _ => ?_)
    refine (continuous_finsetSum I (fun k₂ _ => ?_)).intervalIntegrable
      (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ)
    fun_prop
  rw [hSwap1]
  have hEachOuter : ∀ k₁ ∈ I,
      (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ∑ k₂ ∈ I, Real.cos (2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u)) = 2 := by
    intro k₁ hk₁
    have hSwap2 :
        (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ∑ k₂ ∈ I, Real.cos (2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u)) =
        ∑ k₂ ∈ I, ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          Real.cos (2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u) :=
      intervalIntegral.integral_finsetSum (fun (k₂ : ℕ) _ =>
        (by fun_prop : Continuous (fun u : ℝ =>
          Real.cos (2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u))).intervalIntegrable
          (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
    rw [hSwap2]
    have hPair : ∀ k₂ ∈ I,
        (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          Real.cos (2 * Real.pi * (((k₂ : ℝ) - (k₁ : ℝ)) * (N : ℝ)) * u)) =
        if k₁ = k₂ then (2 : ℝ) else 0 := by
      intro k₂ _
      by_cases hEq : k₁ = k₂
      · subst hEq
        simp only [sub_self, zero_mul, mul_zero, Real.cos_zero, ↓reduceIte]
        rw [intervalIntegral.integral_const, smul_eq_mul]
        norm_num
      · have hN_ne : N ≠ 0 := by omega
        have h := harmonic_pair_integral N k₁ k₂ hN1
        simpa [hEq] using h
    rw [Finset.sum_congr rfl hPair]
    simp [hk₁]
  rw [Finset.sum_congr rfl hEachOuter, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma w_and_log_bounds_on_band
    {u : ℝ} (hu : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) :
    let w : ℝ := (16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ)
    (0 ≤ w ∧ w ≤ 2) ∧ |Real.log u| ≤ 3 / 2 := by
  have hu1 : (1 / 2 : ℝ) ≤ u := hu.1
  have hu2 : u ≤ (5 / 2 : ℝ) := hu.2
  have huPos : 0 < u := by linarith
  have hProdNN : 0 ≤ (u - 1 / 2) * (5 / 2 - u) :=
    mul_nonneg (by linarith) (by linarith)
  have hProdLe1 : (u - 1 / 2) * (5 / 2 - u) ≤ 1 := by
    nlinarith [sq_nonneg (u - 3 / 2)]
  have hSqLe1 : ((u - 1 / 2) * (5 / 2 - u)) ^ (2 : ℕ) ≤ 1 := by
    nlinarith
  have hwNN : 0 ≤ (16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ) := by
    positivity
  have hwLe2 : (16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ) ≤ 2 := by
    have hEq : (16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ) =
        (16 / 9 : ℝ) * ((u - 1 / 2) * (5 / 2 - u)) ^ (2 : ℕ) := by ring
    linarith
  have hLogUp : Real.log u ≤ 3 / 2 := by
    have h1 := Real.log_le_sub_one_of_pos huPos
    linarith
  have hLogLo : -(3 / 2 : ℝ) ≤ Real.log u := by
    have hInvPos : 0 < u⁻¹ := inv_pos.mpr huPos
    have h1 := Real.log_le_sub_one_of_pos hInvPos
    rw [Real.log_inv] at h1
    have hInvLe2 : u⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ huPos]
      linarith
    linarith
  exact ⟨⟨hwNN, hwLe2⟩, abs_le.mpr ⟨hLogLo, hLogUp⟩⟩

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N D σ c hN2 hLD hσ w L K_lo K_hi I F₀ F₁
  have hN1 : 1 ≤ N := by omega
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDPos : 0 < D := lt_of_lt_of_le (by positivity) hLD
  let S : ℝ → ℂ := fun u =>
    ∑ k ∈ I, Complex.exp (((-2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)
  have hContS : Continuous S := by
    dsimp only [S]
    refine continuous_finsetSum I (fun k _ => ?_)
    fun_prop
  have hCont_w : Continuous w := by dsimp only [w]; fun_prop
  have hCont_L : Continuous L := by
    dsimp only [L]
    exact Continuous.log (continuous_id.max continuous_const) (fun _ => by positivity)
  have hContF0 : Continuous F₀ := by
    dsimp only [F₀]
    refine (((continuous_const.mul (Complex.continuous_ofReal.comp hCont_w)).mul ?_).mul hContS)
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul hCont_L)).mul continuous_const)
  have hContF1 : Continuous F₁ := by
    dsimp only [F₁]
    exact (hContF0.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul hCont_L))).mul continuous_const
  have hF0Bound :
      (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖F₀ u‖ ^ (2 : ℕ)) ≤
        8 * (N : ℝ) ^ (2 : ℕ) * (I.card : ℝ) := by
    have hMono :
        (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖F₀ u‖ ^ (2 : ℕ)) ≤
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), (4 * (N : ℝ) ^ (2 : ℕ)) * ‖S u‖ ^ (2 : ℕ) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((Continuous.pow (Continuous.norm hContF0) 2).intervalIntegrable
          (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
        ((continuous_const.fun_mul (Continuous.pow (Continuous.norm hContS) 2)).intervalIntegrable
          (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
        (fun u hu => ?_)
      obtain ⟨⟨hwNN, hwLe2⟩, _⟩ := w_and_log_bounds_on_band hu
      have hNormF0 : ‖F₀ u‖ = (N : ℝ) * (w u) * ‖S u‖ := by
        dsimp only [F₀, S]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hNPos.le,
          Complex.norm_real, Real.norm_of_nonneg hwNN, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hNormF0]
      have hwNN' : 0 ≤ w u := hwNN
      have hwLe2' : w u ≤ 2 := hwLe2
      have hSqW : (w u) ^ (2 : ℕ) ≤ 4 := by nlinarith
      calc ((N : ℝ) * w u * ‖S u‖) ^ (2 : ℕ)
          = (w u) ^ (2 : ℕ) * ((N : ℝ) ^ (2 : ℕ) * ‖S u‖ ^ (2 : ℕ)) := by ring
        _ ≤ 4 * ((N : ℝ) ^ (2 : ℕ) * ‖S u‖ ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_right hSqW (by positivity)
        _ = (4 * (N : ℝ) ^ (2 : ℕ)) * ‖S u‖ ^ (2 : ℕ) := by ring
    rw [intervalIntegral.integral_const_mul,
      harmonic_sum_l2_orthogonality N I hN1] at hMono
    exact hMono.trans_eq (by ring)
  have hF1Bound :
      (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖F₁ u‖ ^ (2 : ℕ)) ≤
        18 * (N : ℝ) ^ (2 : ℕ) * (I.card : ℝ) := by
    have hMono :
        (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖F₁ u‖ ^ (2 : ℕ)) ≤
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), (9 * (N : ℝ) ^ (2 : ℕ)) * ‖S u‖ ^ (2 : ℕ) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((Continuous.pow (Continuous.norm hContF1) 2).intervalIntegrable
          (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
        ((continuous_const.fun_mul (Continuous.pow (Continuous.norm hContS) 2)).intervalIntegrable
          (μ := volume) (1 / 2 : ℝ) (5 / 2 : ℝ))
        (fun u hu => ?_)
      obtain ⟨⟨hwNN, hwLe2⟩, hLogLe⟩ := w_and_log_bounds_on_band hu
      have hu1 : (1 / 2 : ℝ) ≤ u := hu.1
      have hLuEq : L u = Real.log u := by
        dsimp only [L]; rw [max_eq_left (by linarith)]
      have hNormF1 : ‖F₁ u‖ = (N : ℝ) * (w u) * |Real.log u| * ‖S u‖ := by
        dsimp only [F₁, F₀, S]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hNPos.le,
          Complex.norm_real, Real.norm_of_nonneg hwNN,
          Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul, hLuEq,
          Complex.norm_I, mul_one]
        ring
      rw [hNormF1]
      have hProdLe3 : w u * |Real.log u| ≤ 3 := by
        calc w u * |Real.log u| ≤ 2 * (3 / 2 : ℝ) :=
              mul_le_mul hwLe2 hLogLe (abs_nonneg _) zero_le_two
          _ = 3 := by ring
      have hProdNN : 0 ≤ w u * |Real.log u| := mul_nonneg hwNN (abs_nonneg _)
      have hSq9 : (w u * |Real.log u|) ^ (2 : ℕ) ≤ 9 := by nlinarith
      calc ((N : ℝ) * w u * |Real.log u| * ‖S u‖) ^ (2 : ℕ)
          = (w u * |Real.log u|) ^ (2 : ℕ) * ((N : ℝ) ^ (2 : ℕ) * ‖S u‖ ^ (2 : ℕ)) := by ring
        _ ≤ 9 * ((N : ℝ) ^ (2 : ℕ) * ‖S u‖ ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_right hSq9 (by positivity)
        _ = (9 * (N : ℝ) ^ (2 : ℕ)) * ‖S u‖ ^ (2 : ℕ) := by ring
    rw [intervalIntegral.integral_const_mul,
      harmonic_sum_l2_orthogonality N I hN1] at hMono
    exact hMono.trans_eq (by ring)
  have hCardLe : (I.card : ℝ) ≤ 4 * D / (Real.pi * (N : ℝ)) := by
    have hCardNat : I.card ≤ K_hi := by
      dsimp only [I]
      rw [Nat.card_Icc]
      have hKlo1 : 1 ≤ K_lo := by dsimp only [K_lo]; omega
      omega
    have hKhiLe : (K_hi : ℝ) ≤ 4 * D / (Real.pi * (N : ℝ)) :=
      Nat.floor_le (by positivity)
    exact (by exact_mod_cast hCardNat : (I.card : ℝ) ≤ (K_hi : ℝ)).trans hKhiLe
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hComb :
      128 * (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖F₀ u‖ ^ (2 : ℕ)) +
        64 * (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ‖F₁ u‖ ^ (2 : ℕ)) ≤
      2176 * (N : ℝ) ^ (2 : ℕ) * (I.card : ℝ) := by
    linarith
  have hN2Card :
      2176 * (N : ℝ) ^ (2 : ℕ) * (I.card : ℝ) ≤ 3500 * (N : ℝ) * D := by
    calc 2176 * (N : ℝ) ^ (2 : ℕ) * (I.card : ℝ)
        ≤ 2176 * (N : ℝ) ^ (2 : ℕ) * (4 * D / (Real.pi * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hCardLe (by positivity)
      _ = (8704 / Real.pi) * ((N : ℝ) * D) := by
          field_simp [Real.pi_pos.ne', hNPos.ne']; ring
      _ ≤ 3500 * ((N : ℝ) * D) := by
          have hFrac : 8704 / Real.pi ≤ 3500 := by
            rw [div_le_iff₀ Real.pi_pos]; linarith
          exact mul_le_mul_of_nonneg_right hFrac (by positivity)
      _ = 3500 * (N : ℝ) * D := by ring
  exact hComb.trans hN2Card
