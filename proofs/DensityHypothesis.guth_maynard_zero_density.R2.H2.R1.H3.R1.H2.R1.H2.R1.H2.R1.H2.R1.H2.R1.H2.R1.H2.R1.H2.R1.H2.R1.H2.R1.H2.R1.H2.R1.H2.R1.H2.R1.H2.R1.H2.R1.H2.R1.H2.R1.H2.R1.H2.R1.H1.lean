import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Truncated Poisson Reflection onto the Stationary Dual Band

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`) via `Real.tsum_eq_tsum_fourier_of_rpow_decay`,
`Real.fourier_real_eq_integral_exp_smul`, and telescoping majorization of all non-stationary
continuous dual modes `k ∉ [K_lo, K_hi]`.
-/

open Complex Finset Filter Topology MeasureTheory
open scoped BigOperators

private noncomputable def wEnv (u : ℝ) : ℝ :=
  (16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ)

private lemma wEnv_continuous : Continuous wEnv := by
  unfold wEnv
  continuity

private lemma wEnv_half : wEnv (1 / 2) = 0 := by
  unfold wEnv; norm_num

private lemma wEnv_five_halves : wEnv (5 / 2) = 0 := by
  unfold wEnv; norm_num

private noncomputable def fPrimal (N : ℕ) (Δ x : ℝ) : ℂ :=
  if (N : ℝ) / 2 < x ∧ x < 5 * (N : ℝ) / 2 then
    ((wEnv (x / (N : ℝ)) : ℝ) : ℂ) * Complex.exp (((Δ * Real.log x : ℝ) : ℂ) * Complex.I)
  else 0

private lemma norm_fPrimal_le (N : ℕ) (Δ x : ℝ) :
    ‖fPrimal N Δ x‖ ≤ |wEnv (x / (N : ℝ))| := by
  unfold fPrimal
  split_ifs
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · rw [norm_zero]; exact abs_nonneg _

private lemma continuous_fPrimal (N : ℕ) (Δ : ℝ) (hN2 : 2 ≤ N) :
    Continuous (fPrimal N Δ) := by
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNNe : (N : ℝ) ≠ 0 := hNPos.ne'
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy x₀ ((N : ℝ) / 2) with hLtLo | rfl | hGtLo
  · have hEv : fPrimal N Δ =ᶠ[𝓝 x₀] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds hLtLo] with x hx
      have hx' : ¬ ((N : ℝ) / 2 < x ∧ x < 5 * (N : ℝ) / 2) := fun h => not_lt_of_gt hx h.1
      unfold fPrimal; exact if_neg hx'
    exact continuousAt_const.congr_of_eventuallyEq hEv
  · have hZero : fPrimal N Δ ((N : ℝ) / 2) = 0 := by
      unfold fPrimal; exact if_neg (fun h => lt_irrefl _ h.1)
    rw [ContinuousAt, hZero, tendsto_zero_iff_norm_tendsto_zero]
    have hUpper : Tendsto (fun x : ℝ => |wEnv (x / (N : ℝ))|) (𝓝 ((N : ℝ) / 2)) (𝓝 0) := by
      have hCont : Continuous (fun x : ℝ => |wEnv (x / (N : ℝ))|) :=
        continuous_abs.comp (wEnv_continuous.comp (continuous_id.div_const (N : ℝ)))
      have hVal : |wEnv (((N : ℝ) / 2) / (N : ℝ))| = 0 := by
        have hDiv : ((N : ℝ) / 2) / (N : ℝ) = 1 / 2 := by field_simp [hNNe]
        rw [hDiv, wEnv_half, abs_zero]
      exact hVal ▸ hCont.tendsto ((N : ℝ) / 2)
    exact squeeze_zero (fun _ => norm_nonneg _) (norm_fPrimal_le N Δ) hUpper
  · rcases lt_trichotomy x₀ (5 * (N : ℝ) / 2) with hLtHi | rfl | hGtHi
    · have hFormulaCont : ContinuousAt
          (fun x : ℝ => ((wEnv (x / (N : ℝ)) : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log x : ℝ) : ℂ) * Complex.I)) x₀ := by
        have hx0Pos : 0 < x₀ := lt_trans (div_pos hNPos (by norm_num)) hGtLo
        have h1 : ContinuousAt (fun x : ℝ => ((wEnv (x / (N : ℝ)) : ℝ) : ℂ)) x₀ :=
          (Complex.continuous_ofReal.comp
            (wEnv_continuous.comp (continuous_id.div_const (N : ℝ)))).continuousAt
        have hLog : ContinuousAt (fun x : ℝ => (((Δ * Real.log x : ℝ) : ℂ) * Complex.I)) x₀ :=
          ((Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.mul (Real.continuousAt_log hx0Pos.ne'))).mul continuousAt_const)
        exact h1.mul (Complex.continuous_exp.continuousAt.comp hLog)
      have hEv : fPrimal N Δ =ᶠ[𝓝 x₀]
          (fun x : ℝ => ((wEnv (x / (N : ℝ)) : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log x : ℝ) : ℂ) * Complex.I)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hGtLo, hLtHi⟩] with x hx
        unfold fPrimal; exact if_pos hx
      exact hFormulaCont.congr_of_eventuallyEq hEv
    · have hZero : fPrimal N Δ (5 * (N : ℝ) / 2) = 0 := by
        unfold fPrimal; exact if_neg (fun h => lt_irrefl _ h.2)
      rw [ContinuousAt, hZero, tendsto_zero_iff_norm_tendsto_zero]
      have hUpper : Tendsto (fun x : ℝ => |wEnv (x / (N : ℝ))|) (𝓝 (5 * (N : ℝ) / 2)) (𝓝 0) := by
        have hCont : Continuous (fun x : ℝ => |wEnv (x / (N : ℝ))|) :=
          continuous_abs.comp (wEnv_continuous.comp (continuous_id.div_const (N : ℝ)))
        have hVal : |wEnv ((5 * (N : ℝ) / 2) / (N : ℝ))| = 0 := by
          have hDiv : (5 * (N : ℝ) / 2) / (N : ℝ) = 5 / 2 := by field_simp [hNNe]
          rw [hDiv, wEnv_five_halves, abs_zero]
        exact hVal ▸ hCont.tendsto (5 * (N : ℝ) / 2)
      exact squeeze_zero (fun _ => norm_nonneg _) (norm_fPrimal_le N Δ) hUpper
    · have hEv : fPrimal N Δ =ᶠ[𝓝 x₀] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hGtHi] with x hx
        have hx' : ¬ ((N : ℝ) / 2 < x ∧ x < 5 * (N : ℝ) / 2) := fun h => not_lt_of_gt hx h.2
        unfold fPrimal; exact if_neg hx'
      exact continuousAt_const.congr_of_eventuallyEq hEv

private lemma fPrimal_isBigO_cocompact (N : ℕ) (Δ : ℝ) :
    fPrimal N Δ =O[Filter.cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  have hMem : (Set.Icc (-(3 * (N : ℝ))) (3 * (N : ℝ)))ᶜ ∈ Filter.cocompact ℝ :=
    isCompact_Icc.compl_mem_cocompact
  filter_upwards [hMem] with x hx
  have hOut : ¬ ((N : ℝ) / 2 < x ∧ x < 5 * (N : ℝ) / 2) := by
    intro hIn
    apply hx
    have hNN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact ⟨by linarith [hIn.1], by linarith [hIn.2]⟩
  have hZero : fPrimal N Δ x = 0 := by unfold fPrimal; exact if_neg hOut
  simp [hZero]

private lemma cpow_ofNat_mul_I {n : ℕ} (hn : 0 < n) (Δ : ℝ) :
    (n : ℂ) ^ ((Δ : ℂ) * Complex.I) =
      Complex.exp (((Δ * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC]
  have hLog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    simp [Complex.ofReal_log hnR.le]
  rw [hLog]
  congr 1
  push_cast
  ring

private lemma fourier_fPrimal_eq (N : ℕ) (Δ y : ℝ) (hN2 : 2 ≤ N) :
    FourierTransform.fourier (fPrimal N Δ) y =
      ((N : ℝ) : ℂ) * (N : ℂ) ^ ((Δ : ℂ) * Complex.I) *
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((wEnv u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - 2 * Real.pi * y * (N : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
  have hNPosNat : 0 < N := by omega
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNPosNat
  have hNNe : (N : ℝ) ≠ 0 := hNPos.ne'
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]
  let gv : ℝ → ℂ := fun v =>
    Complex.exp (((-2 * Real.pi * v * y : ℝ) : ℂ) * Complex.I) * fPrimal N Δ v
  change (∫ v : ℝ, gv v) = _
  have hSupp : ∀ v ∉ Set.Ioc ((N : ℝ) / 2) (5 * (N : ℝ) / 2), gv v = 0 := by
    intro v hv
    have hNot : ¬ ((N : ℝ) / 2 < v ∧ v < 5 * (N : ℝ) / 2) := by
      intro hIn; exact hv ⟨hIn.1, hIn.2.le⟩
    dsimp only [gv]
    unfold fPrimal
    rw [if_neg hNot, mul_zero]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hSupp,
    ← intervalIntegral.integral_of_le (by linarith : (N : ℝ) / 2 ≤ 5 * (N : ℝ) / 2)]
  have hSub := intervalIntegral.integral_comp_mul_left gv hNNe (a := (1 / 2 : ℝ)) (b := (5 / 2 : ℝ))
  have hA : (N : ℝ) * (1 / 2 : ℝ) = (N : ℝ) / 2 := by ring
  have hB : (N : ℝ) * (5 / 2 : ℝ) = 5 * (N : ℝ) / 2 := by ring
  rw [hA, hB] at hSub
  have hScale : ∫ v in ((N : ℝ) / 2)..(5 * (N : ℝ) / 2), gv v =
      ((N : ℝ) : ℂ) * ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), gv ((N : ℝ) * u) := by
    have hMul := congr_arg (fun z : ℂ => ((N : ℝ) : ℂ) * z) hSub
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hNNe), one_mul] at hMul
    exact hMul.symm
  rw [hScale]
  have hPoint : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2 : ℝ),
      gv ((N : ℝ) * u) =
        (N : ℂ) ^ ((Δ : ℂ) * Complex.I) *
          (((wEnv u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - 2 * Real.pi * y * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] at hu
    rcases eq_or_lt_of_le hu.1 with rfl | hGt
    · have h1 : (N : ℝ) * (1 / 2 : ℝ) = (N : ℝ) / 2 := by ring
      dsimp only [gv]; unfold fPrimal
      rw [h1, if_neg (fun h => lt_irrefl _ h.1), mul_zero, wEnv_half]
      simp
    · rcases eq_or_lt_of_le hu.2 with rfl | hLt
      · have h2 : (N : ℝ) * (5 / 2 : ℝ) = 5 * (N : ℝ) / 2 := by ring
        dsimp only [gv]; unfold fPrimal
        rw [h2, if_neg (fun h => lt_irrefl _ h.2), mul_zero, wEnv_five_halves]
        simp
      · have hIn : (N : ℝ) / 2 < (N : ℝ) * u ∧ (N : ℝ) * u < 5 * (N : ℝ) / 2 :=
          ⟨by nlinarith, by nlinarith⟩
        have huPos : (0 : ℝ) < u := lt_trans (by norm_num) hGt
        dsimp only [gv]; unfold fPrimal
        rw [if_pos hIn]
        have hDiv : ((N : ℝ) * u) / (N : ℝ) = u := mul_div_cancel_left₀ u hNNe
        rw [hDiv, Real.log_mul hNNe huPos.ne', cpow_ofNat_mul_I hNPosNat Δ]
        have hExp :
            Complex.exp (((-2 * Real.pi * ((N : ℝ) * u) * y : ℝ) : ℂ) * Complex.I) *
              (((wEnv u : ℝ) : ℂ) *
                Complex.exp (((Δ * (Real.log (N : ℝ) + Real.log u) : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (((Δ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I) *
              (((wEnv u : ℝ) : ℂ) *
                Complex.exp (((Δ * Real.log u - 2 * Real.pi * y * (N : ℝ) * u : ℝ) : ℂ) *
                  Complex.I)) := by
          calc Complex.exp (((-2 * Real.pi * ((N : ℝ) * u) * y : ℝ) : ℂ) * Complex.I) *
                (((wEnv u : ℝ) : ℂ) *
                  Complex.exp (((Δ * (Real.log (N : ℝ) + Real.log u) : ℝ) : ℂ) * Complex.I))
              = ((wEnv u : ℝ) : ℂ) *
                  (Complex.exp (((-2 * Real.pi * ((N : ℝ) * u) * y : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (((Δ * (Real.log (N : ℝ) + Real.log u) : ℝ) : ℂ) * Complex.I)) := by
                  ring
            _ = ((wEnv u : ℝ) : ℂ) *
                  Complex.exp (((-2 * Real.pi * ((N : ℝ) * u) * y : ℝ) : ℂ) * Complex.I +
                    ((Δ * (Real.log (N : ℝ) + Real.log u) : ℝ) : ℂ) * Complex.I) := by
                  rw [← Complex.exp_add]
            _ = ((wEnv u : ℝ) : ℂ) *
                  Complex.exp (((Δ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I +
                    ((Δ * Real.log u - 2 * Real.pi * y * (N : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
                  congr 2; push_cast; ring
            _ = ((wEnv u : ℝ) : ℂ) *
                  (Complex.exp (((Δ * Real.log (N : ℝ) : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (((Δ * Real.log u - 2 * Real.pi * y * (N : ℝ) * u : ℝ) : ℂ) *
                      Complex.I)) := by
                  rw [Complex.exp_add]
            _ = _ := by ring
        exact hExp
  rw [intervalIntegral.integral_congr hPoint, intervalIntegral.integral_const_mul, ← mul_assoc]

private lemma norm_fourier_fPrimal_le
    (hNonStat : ∀ (Δ Ω : ℝ), 0 < Δ → (Ω ≤ Δ / 5 ∨ 4 * Δ ≤ Ω) →
      let w : ℝ → ℝ := fun u => (16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ)
      ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((w u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - Ω * u : ℝ) : ℂ) * Complex.I)‖ ≤
        310000 / (Δ + |Ω|) ^ (2 : ℕ))
    (N : ℕ) (Δ y : ℝ) (hN2 : 2 ≤ N) (hΔ : 0 < Δ)
    (hCond : 2 * Real.pi * y * (N : ℝ) ≤ Δ / 5 ∨ 4 * Δ ≤ 2 * Real.pi * y * (N : ℝ)) :
    ‖FourierTransform.fourier (fPrimal N Δ) y‖ ≤
      310000 * (N : ℝ) / (Δ + 2 * Real.pi * |y| * (N : ℝ)) ^ (2 : ℕ) := by
  have hNPosNat : 0 < N := by omega
  have hNNN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [fourier_fPrimal_eq N Δ y hN2, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hNNN,
    cpow_ofNat_mul_I hNPosNat Δ, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hB := hNonStat Δ (2 * Real.pi * y * (N : ℝ)) hΔ hCond
  have hAbs : |2 * Real.pi * y * (N : ℝ)| = 2 * Real.pi * |y| * (N : ℝ) := by
    have hPiPos : 0 ≤ 2 * Real.pi := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hPiPos, abs_of_nonneg hNNN]
  change (N : ℝ) * ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      ((wEnv u : ℝ) : ℂ) *
        Complex.exp (((Δ * Real.log u - (2 * Real.pi * y * (N : ℝ)) * u : ℝ) : ℂ) * Complex.I)‖ ≤ _
  have hB' : ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      ((wEnv u : ℝ) : ℂ) *
        Complex.exp (((Δ * Real.log u - (2 * Real.pi * y * (N : ℝ)) * u : ℝ) : ℂ) * Complex.I)‖ ≤
      310000 / (Δ + 2 * Real.pi * |y| * (N : ℝ)) ^ (2 : ℕ) := by
    rw [← hAbs]; exact hB
  calc (N : ℝ) * _ ≤ (N : ℝ) * (310000 / (Δ + 2 * Real.pi * |y| * (N : ℝ)) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hB' hNNN
    _ = 310000 * (N : ℝ) / (Δ + 2 * Real.pi * |y| * (N : ℝ)) ^ (2 : ℕ) := by ring

private lemma fourier_fPrimal_isBigO_cocompact
    (hNonStat : ∀ (Δ Ω : ℝ), 0 < Δ → (Ω ≤ Δ / 5 ∨ 4 * Δ ≤ Ω) →
      let w : ℝ → ℝ := fun u => (16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ)
      ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((w u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - Ω * u : ℝ) : ℂ) * Complex.I)‖ ≤
        310000 / (Δ + |Ω|) ^ (2 : ℕ))
    (N : ℕ) (Δ : ℝ) (hN2 : 2 ≤ N) (hΔ : 0 < Δ) :
    FourierTransform.fourier (fPrimal N Δ) =O[Filter.cocompact ℝ] fun y : ℝ => |y| ^ (-2 : ℝ) := by
  let M : ℝ := max 1 (4 * Δ / (Real.pi * (N : ℝ)) + 1)
  refine Asymptotics.IsBigO.of_bound (310000 * (N : ℝ)) ?_
  have hMem : (Set.Icc (-M) M)ᶜ ∈ Filter.cocompact ℝ := isCompact_Icc.compl_mem_cocompact
  filter_upwards [hMem] with y hy
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 4 * Δ / (Real.pi * (N : ℝ)) + 1 ≤ M := le_max_right _ _
  have hyOut : y < -M ∨ M < y := by
    rcases lt_or_ge y (-M) with hL | hGe
    · exact Or.inl hL
    · rcases le_or_gt y M with hLe | hR
      · exact False.elim (hy ⟨hGe, hLe⟩)
      · exact Or.inr hR
  have hAbsY1 : 1 ≤ |y| := by
    rcases hyOut with hL | hR
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hCond : 2 * Real.pi * y * (N : ℝ) ≤ Δ / 5 ∨ 4 * Δ ≤ 2 * Real.pi * y * (N : ℝ) := by
    rcases hyOut with hL | hR
    · left
      have hyNeg : y < 0 := by linarith
      have hProdNeg : 2 * Real.pi * y * (N : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hyNeg.le) hNPos.le
      linarith
    · right
      have hGt : 4 * Δ / (Real.pi * (N : ℝ)) < y := by linarith
      have hPiNPos : 0 < Real.pi * (N : ℝ) := mul_pos Real.pi_pos hNPos
      have hMul := (div_lt_iff₀ hPiNPos).mp hGt
      nlinarith
  have hB := norm_fourier_fPrimal_le hNonStat N Δ y hN2 hΔ hCond
  have hDenGe : |y| ≤ Δ + 2 * Real.pi * |y| * (N : ℝ) := by
    have hCoeff : (1 : ℝ) ≤ 2 * Real.pi * (N : ℝ) := by nlinarith
    have h12 := mul_le_mul_of_nonneg_right hCoeff (abs_nonneg y)
    linarith
  have hSqGe : |y| ^ (2 : ℕ) ≤ (Δ + 2 * Real.pi * |y| * (N : ℝ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (abs_nonneg y) hDenGe 2
  have hAbsPos : 0 < |y| := lt_of_lt_of_le zero_lt_one hAbsY1
  have hRpow : ‖|y| ^ (-2 : ℝ)‖ = (|y| ^ (2 : ℕ))⁻¹ := by
    have hPosR : 0 < |y| ^ (-2 : ℝ) := Real.rpow_pos_of_pos hAbsPos _
    rw [Real.norm_of_nonneg hPosR.le, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (abs_nonneg y), Real.rpow_natCast]
  rw [hRpow]
  calc ‖FourierTransform.fourier (fPrimal N Δ) y‖
      ≤ 310000 * (N : ℝ) / (Δ + 2 * Real.pi * |y| * (N : ℝ)) ^ (2 : ℕ) := hB
    _ ≤ 310000 * (N : ℝ) / |y| ^ (2 : ℕ) :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hAbsPos 2) hSqGe
    _ = 310000 * (N : ℝ) * (|y| ^ (2 : ℕ))⁻¹ := div_eq_mul_inv _ _

private lemma primal_tsum_eq_sum (N : ℕ) (Δ : ℝ) (hN2 : 2 ≤ N) :
    (∑' n : ℤ, fPrimal N Δ ((0 : ℝ) + (n : ℝ))) =
      ∑ m ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
        ((wEnv ((m : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (m : ℂ) ^ ((Δ : ℂ) * Complex.I) := by
  simp_rw [zero_add]
  let S : Finset ℕ := Finset.Ioc (N / 2) ((5 * N) / 2)
  let SZ : Finset ℤ := S.image Int.ofNat
  have hSupp : ∀ n : ℤ, n ∉ SZ → fPrimal N Δ (n : ℝ) = 0 := by
    intro n hn
    unfold fPrimal
    refine if_neg (fun hIn => hn ?_)
    have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnPosR : (0 : ℝ) < (n : ℝ) := lt_trans (div_pos hNPos (by norm_num)) hIn.1
    have hnPos : 0 < n := by exact_mod_cast hnPosR
    lift n to ℕ using hnPos.le
    rw [Int.cast_natCast] at hIn
    refine Finset.mem_image.mpr ⟨n, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
    · have h1 : (N : ℝ) < 2 * (n : ℝ) := by linarith [hIn.1]
      have h1Nat : N < 2 * n := by exact_mod_cast h1
      omega
    · have h2 : 2 * (n : ℝ) < 5 * (N : ℝ) := by linarith [hIn.2]
      have h2Nat : 2 * n < 5 * N := by exact_mod_cast h2
      omega
  rw [tsum_eq_sum hSupp]
  have hInj : Set.InjOn Int.ofNat (S : Set ℕ) := fun _ _ _ _ h => Int.ofNat.inj h
  rw [Finset.sum_image hInj]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmIoc := Finset.mem_Ioc.mp hm
  have hmPos : 0 < m := by omega
  have hNNe : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < N by omega)).ne'
  have hLoNat : N < 2 * m := by omega
  have hLoR : (N : ℝ) / 2 < (m : ℝ) := by
    have h : (N : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hLoNat
    linarith
  have hHiNat : 2 * m ≤ 5 * N := by omega
  rcases eq_or_lt_of_le hHiNat with hEq | hLt
  · have hEqR : 2 * (m : ℝ) = 5 * (N : ℝ) := by exact_mod_cast hEq
    have hVal : (m : ℝ) = 5 * (N : ℝ) / 2 := by linarith
    have hDiv : (m : ℝ) / (N : ℝ) = 5 / 2 := by rw [hVal]; field_simp [hNNe]
    have hCast : ((Int.ofNat m : ℤ) : ℝ) = (m : ℝ) := by simp
    rw [hCast]; unfold fPrimal
    rw [if_neg (fun h => by linarith [h.2]), hDiv, wEnv_five_halves]
    simp
  · have hLtR : (m : ℝ) < 5 * (N : ℝ) / 2 := by
      have h : 2 * (m : ℝ) < 5 * (N : ℝ) := by exact_mod_cast hLt
      linarith
    have hCast : ((Int.ofNat m : ℤ) : ℝ) = (m : ℝ) := by simp
    rw [hCast]; unfold fPrimal
    rw [if_pos ⟨hLoR, hLtR⟩, cpow_ofNat_mul_I hmPos Δ]

private lemma tail_majorant_sum_le (N : ℕ) (Δ : ℝ) (hN2 : 2 ≤ N) (hΔ : 0 < Δ) :
    let b : ℕ → ℝ := fun m =>
      310000 * (N : ℝ) / (Δ + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (N : ℝ)) ^ (2 : ℕ)
    Summable b ∧ (∑' m : ℕ, b m) ≤ 310000 / (2 * Real.pi * Δ) := by
  intro b
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℕ → ℝ := fun m => 310000 / (2 * Real.pi * (Δ + 2 * Real.pi * (m : ℝ) * (N : ℝ)))
  have haPos : ∀ m : ℕ, 0 < a m := by
    intro m; dsimp only [a]; positivity
  have hbNN : ∀ m : ℕ, 0 ≤ b m := by
    intro m; dsimp only [b]; positivity
  have hStep : ∀ m : ℕ, b m ≤ a m - a (m + 1) := by
    intro m
    let u₀ : ℝ := Δ + 2 * Real.pi * (m : ℝ) * (N : ℝ)
    let u₁ : ℝ := Δ + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (N : ℝ)
    have hu0Pos : 0 < u₀ := by dsimp only [u₀]; positivity
    have hu1Pos : 0 < u₁ := by dsimp only [u₁]; positivity
    have hu1Eq : u₁ = u₀ + 2 * Real.pi * (N : ℝ) := by
      dsimp only [u₀, u₁]; push_cast; ring
    have hu0Le1 : u₀ ≤ u₁ := by rw [hu1Eq]; linarith [mul_pos Real.pi_pos hNPos]
    have hDiff : a m - a (m + 1) = 310000 * (N : ℝ) / (u₀ * u₁) := by
      change 310000 / (2 * Real.pi * u₀) - 310000 / (2 * Real.pi * u₁) = _
      have hPiNe : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
      field_simp [hPiNe, hu0Pos.ne', hu1Pos.ne']
      rw [hu1Eq]; ring
    rw [hDiff]
    change 310000 * (N : ℝ) / u₁ ^ (2 : ℕ) ≤ 310000 * (N : ℝ) / (u₀ * u₁)
    have hProdLe : u₀ * u₁ ≤ u₁ ^ (2 : ℕ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hu0Le1 hu1Pos.le
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hu0Pos hu1Pos) hProdLe
  have hRange : ∀ M : ℕ, ∑ m ∈ Finset.range M, b m ≤ 310000 / (2 * Real.pi * Δ) := by
    intro M
    have hTel : ∑ m ∈ Finset.range M, b m ≤ a 0 - a M := by
      induction M with
      | zero => simp
      | succ M ih =>
          rw [Finset.sum_range_succ]
          linarith [ih, hStep M]
    have ha0 : a 0 = 310000 / (2 * Real.pi * Δ) := by
      dsimp only [a]; simp
    linarith [hTel, haPos M, ha0]
  exact ⟨summable_of_sum_range_le hbNN hRange, Real.tsum_le_of_sum_range_le hbNN hRange⟩

private lemma nonstat_cond_outside_band
    (N : ℕ) (D Δ : ℝ) (hN2 : 2 ≤ N) (hLD : (Real.pi / 2) * (N : ℝ) ≤ D)
    (hDΔ : D < Δ) (hΔ2D : Δ ≤ 2 * D)
    (k : ℤ)
    (hkOut : k ∉ (Finset.Icc (Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1)
      (Nat.floor (4 * D / (Real.pi * (N : ℝ))))).image Int.ofNat) :
    2 * Real.pi * (k : ℝ) * (N : ℝ) ≤ Δ / 5 ∨
      4 * Δ ≤ 2 * Real.pi * (k : ℝ) * (N : ℝ) := by
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDPos : 0 < D := lt_of_lt_of_le (by positivity) hLD
  have hΔPos : 0 < Δ := lt_trans hDPos hDΔ
  by_cases hkLe0 : k ≤ 0
  · left
    have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hkLe0
    have hProd : 2 * Real.pi * (k : ℝ) * (N : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hkR) hNPos.le
    linarith
  · have hkGt0 : 0 < k := lt_of_not_ge hkLe0
    lift k to ℕ using hkGt0.le
    rw [Int.cast_natCast]
    have hkNotIcc : k ∉ Finset.Icc (Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1)
        (Nat.floor (4 * D / (Real.pi * (N : ℝ)))) := by
      intro hIn; exact hkOut (Finset.mem_image.mpr ⟨k, hIn, rfl⟩)
    rw [Finset.mem_Icc, not_and_or] at hkNotIcc
    rcases hkNotIcc with hLtLo | hGtHi
    · left
      have hkLeFloor : k ≤ Nat.floor (D / (10 * Real.pi * (N : ℝ))) := by omega
      have hkLeR : (k : ℝ) ≤ (Nat.floor (D / (10 * Real.pi * (N : ℝ))) : ℝ) := by
        exact_mod_cast hkLeFloor
      have hFloorLe : (Nat.floor (D / (10 * Real.pi * (N : ℝ))) : ℝ) ≤
          D / (10 * Real.pi * (N : ℝ)) :=
        Nat.floor_le (by positivity)
      have hkBound : (k : ℝ) ≤ D / (10 * Real.pi * (N : ℝ)) := le_trans hkLeR hFloorLe
      have hMul := mul_le_mul_of_nonneg_left hkBound (show 0 ≤ 2 * Real.pi * (N : ℝ) by positivity)
      have hSimp : (2 * Real.pi * (N : ℝ)) * (D / (10 * Real.pi * (N : ℝ))) = D / 5 := by
        have hPiNe : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hPiNe, hNPos.ne']
        ring
      linarith
    · right
      have hkGtFloor : Nat.floor (4 * D / (Real.pi * (N : ℝ))) < k := by omega
      have hLtK : 4 * D / (Real.pi * (N : ℝ)) < (k : ℝ) := Nat.lt_of_floor_lt hkGtFloor
      have hPiNPos : 0 < Real.pi * (N : ℝ) := mul_pos Real.pi_pos hNPos
      have hMul := (div_lt_iff₀ hPiNPos).mp hLtK
      nlinarith

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hNonStat N D Δ hN2 hLD hDΔ hΔ2D
  dsimp only
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hDPos : 0 < D := lt_of_lt_of_le (by positivity) hLD
  have hΔPos : 0 < Δ := lt_trans hDPos hDΔ
  let K_lo : ℕ := Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1
  let K_hi : ℕ := Nat.floor (4 * D / (Real.pi * (N : ℝ)))
  let S : Finset ℕ := Finset.Icc K_lo K_hi
  let SZ : Finset ℤ := S.image Int.ofNat
  let F : ℤ → ℂ := fun k => FourierTransform.fourier (fPrimal N Δ) (k : ℝ)
  let gBand : ℤ → ℂ := fun k => if k ∈ SZ then F k else 0
  let gRem : ℤ → ℂ := fun k => if k ∈ SZ then 0 else F k
  let B : ℤ → ℝ := fun k =>
    310000 * (N : ℝ) / (Δ + 2 * Real.pi * |(k : ℝ)| * (N : ℝ)) ^ (2 : ℕ)
  -- 1. Apply Poisson summation at x = 0
  have hPoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay
    (continuous_fPrimal N Δ hN2) (by norm_num : (1 : ℝ) < 2)
    (fPrimal_isBigO_cocompact N Δ)
    (fourier_fPrimal_isBigO_cocompact hNonStat N Δ hN2 hΔPos) (0 : ℝ)
  have hChar0 : ∀ k : ℤ,
      FourierTransform.fourier (fPrimal N Δ) (k : ℝ) * (fourier k) ((0 : ℝ) : UnitAddCircle) =
        F k := by
    intro k
    rw [fourier_coe_apply]
    simp [F]
  simp_rw [hChar0] at hPoisson
  rw [primal_tsum_eq_sum N Δ hN2] at hPoisson
  -- 2. Identify ∑' gBand with the stationary band sum
  have hBandSupp : ∀ k : ℤ, k ∉ SZ → gBand k = 0 := fun k hk => if_neg hk
  have hSumBand : Summable gBand := summable_of_ne_finset_zero hBandSupp
  have hBandEq : (∑' k : ℤ, gBand k) =
      ((N : ℝ) : ℂ) * (N : ℂ) ^ ((Δ : ℂ) * Complex.I) *
        ∑ k ∈ S,
          ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
            ((wEnv u : ℝ) : ℂ) *
              Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
                Complex.I) := by
    rw [tsum_eq_sum hBandSupp]
    have hInj : Set.InjOn Int.ofNat (S : Set ℕ) := fun _ _ _ _ h => Int.ofNat.inj h
    rw [Finset.sum_image hInj, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkMem : Int.ofNat k ∈ SZ := Finset.mem_image.mpr ⟨k, hk, rfl⟩
    dsimp only [gBand, F]
    rw [if_pos hkMem]
    have hCast : ((Int.ofNat k : ℤ) : ℝ) = (k : ℝ) := by simp
    rw [hCast, fourier_fPrimal_eq N Δ (k : ℝ) hN2]
  -- 3. Bound gRem by B and establish Summable
  have hRemLeB : ∀ k : ℤ, ‖gRem k‖ ≤ B k := by
    intro k
    dsimp only [gRem, B, F]
    split_ifs with hkIn
    · rw [norm_zero]; positivity
    · exact norm_fourier_fPrimal_le hNonStat N Δ (k : ℝ) hN2 hΔPos
        (nonstat_cond_outside_band N D Δ hN2 hLD hDΔ hΔ2D k hkIn)
  obtain ⟨hTailSum, hTailLe⟩ := tail_majorant_sum_le N Δ hN2 hΔPos
  have hBPosEq : (fun m : ℕ => B ((m : ℤ) + 1)) =
      (fun m : ℕ => 310000 * (N : ℝ) / (Δ + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (N : ℝ)) ^ (2 : ℕ)) := by
    ext m; dsimp only [B]
    push_cast; rw [abs_of_nonneg (by positivity)]
  have hBNegEq : (fun m : ℕ => B (-((m : ℤ) + 1))) =
      (fun m : ℕ => 310000 * (N : ℝ) / (Δ + 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (N : ℝ)) ^ (2 : ℕ)) := by
    ext m; dsimp only [B]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have hSumBPos1 : Summable (fun m : ℕ => B ((m : ℤ) + 1)) := hBPosEq ▸ hTailSum
  have hSumBNat : Summable (fun m : ℕ => B (m : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hSumBPos1
  have hSumBNeg1 : Summable (fun m : ℕ => B (-((m : ℤ) + 1))) := hBNegEq ▸ hTailSum
  have hSumB : Summable B := Summable.of_nat_of_neg_add_one hSumBNat hSumBNeg1
  have hSumNormRem : Summable (fun k : ℤ => ‖gRem k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hRemLeB hSumB
  have hSumRem : Summable gRem := Summable.of_norm_bounded hSumB hRemLeB
  have hFEqAdd : F = fun k => gBand k + gRem k := by
    ext k; dsimp only [gBand, gRem]; split_ifs <;> simp
  have hTsumSplit : (∑' k : ℤ, F k) = (∑' k : ℤ, gBand k) + (∑' k : ℤ, gRem k) := by
    rw [hFEqAdd]; exact Summable.tsum_add hSumBand hSumRem
  have hDiffEq :
      (∑ m ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
        ((wEnv ((m : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (m : ℂ) ^ ((Δ : ℂ) * Complex.I)) -
      (((N : ℝ) : ℂ) * (N : ℂ) ^ ((Δ : ℂ) * Complex.I) *
        ∑ k ∈ S,
          ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
            ((wEnv u : ℝ) : ℂ) *
              Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
                Complex.I)) =
      ∑' k : ℤ, gRem k := by
    rw [hPoisson, hTsumSplit, ← hBandEq]
    ring
  -- 4. Sum B over ℤ and conclude ≤ 200000
  have hBTsum : (∑' k : ℤ, B k) =
      (∑' m : ℕ, B ((m : ℤ) + 1)) + B 0 + (∑' m : ℕ, B (-((m : ℤ) + 1))) :=
    tsum_of_add_one_of_neg_add_one hSumBPos1 hSumBNeg1
  have hB0 : B 0 = 310000 * (N : ℝ) / Δ ^ (2 : ℕ) := by
    dsimp only [B]; simp
  have hBTotLe : (∑' k : ℤ, B k) ≤ 200000 := by
    rw [hBTsum, hBPosEq, hBNegEq, hB0]
    have hΔGe : (3 / 2 : ℝ) * (N : ℝ) < Δ := by nlinarith
    have hΔ3 : 3 < Δ := by nlinarith
    have hTerm0 : 310000 * (N : ℝ) / Δ ^ (2 : ℕ) ≤ 310000 * (2 / 9 : ℝ) := by
      have hSqGe : (9 / 2 : ℝ) * (N : ℝ) ≤ Δ ^ (2 : ℕ) := by nlinarith
      rw [div_le_iff₀ (pow_pos hΔPos 2)]
      nlinarith
    have hTermTail : 310000 / (2 * Real.pi * Δ) ≤ 310000 / 18 := by
      have hDen : (18 : ℝ) ≤ 2 * Real.pi * Δ := by nlinarith
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hDen
    linarith [hTailLe, hTerm0, hTermTail]
  change ‖(∑ m ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
      ((wEnv ((m : ℝ) / (N : ℝ)) : ℝ) : ℂ) * (m : ℂ) ^ ((Δ : ℂ) * Complex.I)) -
    (((N : ℝ) : ℂ) * (N : ℂ) ^ ((Δ : ℂ) * Complex.I) *
      ∑ k ∈ S,
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((wEnv u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
              Complex.I))‖ ≤ 200000
  rw [hDiffEq]
  calc ‖∑' k : ℤ, gRem k‖
      ≤ ∑' k : ℤ, ‖gRem k‖ := norm_tsum_le_tsum_norm hSumNormRem
    _ ≤ ∑' k : ℤ, B k := Summable.tsum_le_tsum hRemLeB hSumNormRem hSumB
    _ ≤ 200000 := hBTotLe
