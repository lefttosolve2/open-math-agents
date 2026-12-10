import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Non-Stationary Continuous Dual Mode Annihilation (`Ω ≤ Δ / 5` & `Ω ≥ 4 Δ`)

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.
-/

open MeasureTheory

private noncomputable def wEnv (u : ℝ) : ℝ :=
  (16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ)

private noncomputable def wEnv1 (u : ℝ) : ℝ :=
  -(64 / 9 : ℝ) * (u - 3 / 2) * (1 - (u - 3 / 2) ^ (2 : ℕ))

private noncomputable def wEnv2 (u : ℝ) : ℝ :=
  -(64 / 9 : ℝ) * (1 - 3 * (u - 3 / 2) ^ (2 : ℕ))

private lemma wEnv_eq_centered (u : ℝ) :
    wEnv u = (16 / 9 : ℝ) * (1 - (u - 3 / 2) ^ (2 : ℕ)) ^ (2 : ℕ) := by
  dsimp [wEnv]
  ring

private lemma hasDerivAt_wEnv (u : ℝ) : HasDerivAt wEnv (wEnv1 u) u := by
  have hEq : wEnv = fun x => (16 / 9 : ℝ) * (1 - (x - 3 / 2) ^ (2 : ℕ)) ^ (2 : ℕ) := by
    ext x; exact wEnv_eq_centered x
  rw [hEq]
  have h1 : HasDerivAt (fun x : ℝ => x - 3 / 2) 1 u := (hasDerivAt_id u).sub_const (3 / 2)
  have h2 : HasDerivAt (fun x : ℝ => 1 - (x - 3 / 2) ^ (2 : ℕ))
      (0 - ((2 : ℕ) * (u - 3 / 2) ^ (2 - 1) * 1)) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (h1.pow 2)
  have h3 := (h2.pow 2).const_mul (16 / 9 : ℝ)
  exact h3.congr_deriv (by dsimp [wEnv1]; ring)

private lemma hasDerivAt_wEnv1 (u : ℝ) : HasDerivAt wEnv1 (wEnv2 u) u := by
  have h1 : HasDerivAt (fun x : ℝ => x - 3 / 2) 1 u := (hasDerivAt_id u).sub_const (3 / 2)
  have h2 : HasDerivAt (fun x : ℝ => 1 - (x - 3 / 2) ^ (2 : ℕ))
      (0 - ((2 : ℕ) * (u - 3 / 2) ^ (2 - 1) * 1)) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (h1.pow 2)
  have h3 := ((h1.const_mul (-(64 / 9 : ℝ))).mul h2)
  exact h3.congr_deriv (by dsimp [wEnv2]; ring)

private lemma wEnv_endpoint_zeros :
    wEnv (1 / 2) = 0 ∧ wEnv (5 / 2) = 0 ∧ wEnv1 (1 / 2) = 0 ∧ wEnv1 (5 / 2) = 0 := by
  dsimp [wEnv, wEnv1]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma wEnv_bounds_on_Icc {u : ℝ} (hu : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) :
    |wEnv u| ≤ 2 ∧ |wEnv1 u| ≤ 8 ∧ |wEnv2 u| ≤ 15 := by
  rcases hu with ⟨hLo, hHi⟩
  let y : ℝ := u - 3 / 2
  have hyLo : -1 ≤ y := by dsimp [y]; linarith
  have hyHi : y ≤ 1 := by dsimp [y]; linarith
  have hySqLe1 : y ^ (2 : ℕ) ≤ 1 := by nlinarith
  have hySqNN : 0 ≤ y ^ (2 : ℕ) := sq_nonneg y
  have hOneSubNN : 0 ≤ 1 - y ^ (2 : ℕ) := by linarith
  have hOneSubLe1 : 1 - y ^ (2 : ℕ) ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [wEnv_eq_centered]
    have hwNN : 0 ≤ (16 / 9 : ℝ) * (1 - y ^ (2 : ℕ)) ^ (2 : ℕ) := by positivity
    rw [abs_of_nonneg hwNN]
    have hSqLe1 : (1 - y ^ (2 : ℕ)) ^ (2 : ℕ) ≤ 1 := by nlinarith
    nlinarith
  · have hEq : wEnv1 u = -(64 / 9 : ℝ) * y * (1 - y ^ (2 : ℕ)) := rfl
    rw [hEq, abs_mul, abs_mul, show |-(64 / 9 : ℝ)| = 64 / 9 by norm_num,
      abs_of_nonneg hOneSubNN]
    have hyAbs : |y| ≤ 1 := abs_le.mpr ⟨hyLo, hyHi⟩
    have hProd : |y| * (1 - y ^ (2 : ℕ)) ≤ 1 := mul_le_one₀ hyAbs hOneSubNN hOneSubLe1
    nlinarith
  · have hEq : wEnv2 u = -(64 / 9 : ℝ) * (1 - 3 * y ^ (2 : ℕ)) := rfl
    rw [hEq, abs_mul, show |-(64 / 9 : ℝ)| = 64 / 9 by norm_num]
    have hMid : |1 - 3 * y ^ (2 : ℕ)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith

private lemma phase_deriv_lower_bound {Δ Ω u : ℝ} (hΔ : 0 < Δ)
    (hNonStat : Ω ≤ Δ / 5 ∨ 4 * Δ ≤ Ω)
    (hu : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) :
    (Δ + |Ω|) / 6 ≤ |Δ / u - Ω| := by
  rcases hu with ⟨hLo, hHi⟩
  have huPos : 0 < u := lt_of_lt_of_le (by norm_num) hLo
  rcases hNonStat with hLow | hHigh
  · have hDivGe : (2 / 5 : ℝ) * Δ ≤ Δ / u := by
      rw [mul_comm, ← mul_div_assoc]
      have h1 : Δ * 2 / 5 ≤ Δ / u ↔ 2 * u ≤ 5 := by
        rw [div_le_div_iff₀ (by norm_num) huPos]
        constructor <;> intro h <;> nlinarith
      exact h1.mpr (by linarith)
    by_cases hΩ0 : Ω ≤ 0
    · have hAbsΩ : |Ω| = -Ω := abs_of_nonpos hΩ0
      have hPosG : 0 ≤ Δ / u - Ω := by linarith
      rw [abs_of_nonneg hPosG, hAbsΩ]
      linarith
    · push Not at hΩ0
      have hAbsΩ : |Ω| = Ω := abs_of_pos hΩ0
      have hPosG : 0 ≤ Δ / u - Ω := by linarith
      rw [abs_of_nonneg hPosG, hAbsΩ]
      linarith
  · have hDivLe : Δ / u ≤ 2 * Δ := by
      rw [div_le_iff₀ huPos]
      nlinarith
    have hΩPos : 0 < Ω := by linarith
    have hAbsΩ : |Ω| = Ω := abs_of_pos hΩPos
    have hNegG : Δ / u - Ω ≤ 0 := by linarith
    rw [abs_of_nonpos hNegG, hAbsΩ]
    linarith

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro Δ Ω hΔ hNonStat
  dsimp only
  let B : ℝ := (Δ + |Ω|) / 6
  have hBPos : 0 < B := by dsimp [B]; positivity
  have hΔLe6B : Δ ≤ 6 * B := by
    dsimp [B]
    linarith [abs_nonneg Ω]
  let Φ : ℝ → ℝ := fun u => Δ * Real.log u - Ω * u
  let g : ℝ → ℝ := fun u => Δ / u - Ω
  let g1 : ℝ → ℝ := fun u => -(Δ / u ^ (2 : ℕ))
  let g2 : ℝ → ℝ := fun u => 2 * Δ / u ^ (3 : ℕ)
  let c1 : ℝ → ℝ := fun u => wEnv u / g u
  let c1' : ℝ → ℝ := fun u => (wEnv1 u * g u - wEnv u * g1 u) / (g u) ^ (2 : ℕ)
  let c1'' : ℝ → ℝ := fun u =>
    ((wEnv2 u * g u - wEnv u * g2 u) * (g u) ^ (2 : ℕ) -
      (wEnv1 u * g u - wEnv u * g1 u) * (2 * g u * g1 u)) / ((g u) ^ (2 : ℕ)) ^ (2 : ℕ)
  let c2 : ℝ → ℝ := fun u => c1' u / g u
  let c2' : ℝ → ℝ := fun u => (c1'' u * g u - c1' u * g1 u) / (g u) ^ (2 : ℕ)
  let E : ℝ → ℂ := fun u => Complex.exp (((Φ u : ℝ) : ℂ) * Complex.I)
  let A : ℝ → ℂ := fun u => (-Complex.I * ((c1 u : ℝ) : ℂ) + ((c2 u : ℝ) : ℂ)) * E u
  let A' : ℝ → ℂ := fun u => (((wEnv u + c2' u : ℝ) : ℂ)) * E u

  have hgBnd : ∀ u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ), B ≤ |g u| ∧ g u ≠ 0 := by
    intro u hu
    have hle := phase_deriv_lower_bound hΔ hNonStat hu
    refine ⟨hle, ?_⟩
    intro hg0
    change B ≤ |g u| at hle
    have h0 : |g u| = 0 := by simp [hg0]
    linarith

  have hHasDerivA : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2 : ℝ), HasDerivAt A (A' u) u := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro u hu
    have huPos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    have huNe : u ≠ 0 := huPos.ne'
    have hgNe : g u ≠ 0 := (hgBnd u hu).2
    have hw := hasDerivAt_wEnv u
    have hw1 := hasDerivAt_wEnv1 u
    have hg : HasDerivAt g (g1 u) u := by
      have hd := ((hasDerivAt_const u Δ).div (hasDerivAt_id u) huNe).sub_const Ω
      exact hd.congr_deriv (by dsimp [g1]; ring)
    have hg1 : HasDerivAt g1 (g2 u) u := by
      have hEq : g1 = fun x => (-Δ) / x ^ (2 : ℕ) := by ext x; dsimp [g1]; ring
      rw [hEq]
      have hd := (hasDerivAt_const u (-Δ)).div ((hasDerivAt_id u).pow 2) (pow_ne_zero 2 huNe)
      exact hd.congr_deriv (by dsimp [g2]; field_simp [huNe]; ring)
    have hc1 : HasDerivAt c1 (c1' u) u := hw.div hg hgNe
    have hc1_num : HasDerivAt (fun x => wEnv1 x * g x - wEnv x * g1 x)
        (wEnv2 u * g u - wEnv u * g2 u) u := by
      have hd := (hw1.mul hg).sub (hw.mul hg1)
      exact hd.congr_deriv (by ring)
    have hgSq : HasDerivAt (fun x => (g x) ^ (2 : ℕ)) (2 * g u * g1 u) u := by
      have hd := hg.pow 2
      exact hd.congr_deriv (by ring)
    have hc1' : HasDerivAt c1' (c1'' u) u := hc1_num.div hgSq (pow_ne_zero 2 hgNe)
    have hc2 : HasDerivAt c2 (c2' u) u := hc1'.div hg hgNe
    have hΦ : HasDerivAt Φ (g u) u := by
      have hd := ((Real.hasDerivAt_log huNe).const_mul Δ).sub ((hasDerivAt_id u).const_mul Ω)
      exact hd.congr_deriv (by dsimp [g]; ring)
    have hE : HasDerivAt E (E u * (((g u : ℝ) : ℂ) * Complex.I)) u := by
      have hC : HasDerivAt (fun x => ((Φ x : ℝ) : ℂ) * Complex.I)
          ((((g u : ℝ) : ℂ) * Complex.I)) u :=
        (hΦ.ofReal_comp).mul_const Complex.I
      exact hC.cexp
    have hCoef : HasDerivAt (fun x => -Complex.I * ((c1 x : ℝ) : ℂ) + ((c2 x : ℝ) : ℂ))
        (-Complex.I * ((c1' u : ℝ) : ℂ) + ((c2' u : ℝ) : ℂ)) u :=
      ((hc1.ofReal_comp).const_mul (-Complex.I)).add (hc2.ofReal_comp)
    have hProd := hCoef.mul hE
    refine hProd.congr_deriv ?_
    symm
    dsimp [A']
    have hc1_cancel : ((c1 u : ℝ) : ℂ) * ((g u : ℝ) : ℂ) = ((wEnv u : ℝ) : ℂ) := by
      dsimp [c1]
      push_cast
      exact div_mul_cancel₀ _ (by exact_mod_cast hgNe)
    have hc2_cancel : ((c2 u : ℝ) : ℂ) * ((g u : ℝ) : ℂ) = ((c1' u : ℝ) : ℂ) := by
      dsimp [c2]
      push_cast
      exact div_mul_cancel₀ _ (by exact_mod_cast hgNe)

    calc (((wEnv u + c2' u : ℝ) : ℂ)) * E u
        = (((wEnv u : ℝ) : ℂ) + ((c2' u : ℝ) : ℂ)) * E u := by push_cast; ring
      _ = (-Complex.I * ((c1' u : ℝ) : ℂ) + ((c2' u : ℝ) : ℂ) +
            ((c1 u : ℝ) : ℂ) * ((g u : ℝ) : ℂ) +
            Complex.I * (((c2 u : ℝ) : ℂ) * ((g u : ℝ) : ℂ))) * E u := by
          rw [hc1_cancel, hc2_cancel]
          ring
      _ = ((-Complex.I * ((c1' u : ℝ) : ℂ) + ((c2' u : ℝ) : ℂ)) * E u +
            (-Complex.I * ((c1 u : ℝ) : ℂ) + ((c2 u : ℝ) : ℂ)) *
              (E u * (((g u : ℝ) : ℂ) * Complex.I))) := by
          ring_nf
          rw [Complex.I_sq]
          ring

  have hContW : ContinuousOn wEnv (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) :=
    fun u _ => (hasDerivAt_wEnv u).continuousAt.continuousWithinAt
  have hContE : ContinuousOn E (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) := by
    intro u hu
    have huNe : u ≠ 0 := (lt_of_lt_of_le (by norm_num) hu.1).ne'
    have hΦ : HasDerivAt Φ (g u) u := by
      have hd := ((Real.hasDerivAt_log huNe).const_mul Δ).sub ((hasDerivAt_id u).const_mul Ω)
      exact hd.congr_deriv (by dsimp [g]; ring)
    exact (((hΦ.ofReal_comp).mul_const Complex.I).cexp).continuousAt.continuousWithinAt
  have hContC2' : ContinuousOn c2' (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) := by
    have hCw : ContinuousOn wEnv (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) := hContW
    have hCw1 : ContinuousOn wEnv1 (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) :=
      fun u _ => (hasDerivAt_wEnv1 u).continuousAt.continuousWithinAt
    have hCw2 : ContinuousOn wEnv2 (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) := by
      unfold wEnv2
      fun_prop
    have hCg : ContinuousOn g (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) := by
      dsimp [g]
      exact (continuousOn_const.div continuousOn_id (fun u hu => (lt_of_lt_of_le (by norm_num) hu.1).ne')).sub continuousOn_const
    have hCg1 : ContinuousOn g1 (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) := by
      dsimp [g1]
      exact (continuousOn_const.div (continuousOn_id.pow 2) (fun u hu => pow_ne_zero 2 (lt_of_lt_of_le (by norm_num) hu.1).ne')).neg
    have hCg2 : ContinuousOn g2 (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) := by
      dsimp [g2]
      exact continuousOn_const.div (continuousOn_id.pow 3) (fun u hu => pow_ne_zero 3 (lt_of_lt_of_le (by norm_num) hu.1).ne')
    have hCc1' : ContinuousOn c1' (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) :=
      ((hCw1.mul hCg).sub (hCw.mul hCg1)).div (hCg.pow 2) (fun u hu => pow_ne_zero 2 (hgBnd u hu).2)
    have hCc1'' : ContinuousOn c1'' (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) :=
      (((hCw2.mul hCg).sub (hCw.mul hCg2)).mul (hCg.pow 2) |>.sub
        (((hCw1.mul hCg).sub (hCw.mul hCg1)).mul ((continuousOn_const.mul hCg).mul hCg1))).div
        ((hCg.pow 2).pow 2) (fun u hu => pow_ne_zero 2 (pow_ne_zero 2 (hgBnd u hu).2))
    exact ((hCc1''.mul hCg).sub (hCc1'.mul hCg1)).div (hCg.pow 2) (fun u hu => pow_ne_zero 2 (hgBnd u hu).2)
  have hContA' : ContinuousOn A' (Set.uIcc (1 / 2 : ℝ) (5 / 2 : ℝ)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact (Complex.continuous_ofReal.comp_continuousOn (hContW.add hContC2')).mul hContE
  have hIntA' : IntervalIntegrable A' volume (1 / 2 : ℝ) (5 / 2 : ℝ) :=
    hContA'.intervalIntegrable
  have hIntW : IntervalIntegrable (fun u => ((wEnv u : ℝ) : ℂ) * E u) volume (1 / 2 : ℝ) (5 / 2 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    exact (Complex.continuous_ofReal.comp_continuousOn hContW).mul hContE
  have hIntC2' : IntervalIntegrable (fun u => ((c2' u : ℝ) : ℂ) * E u) volume (1 / 2 : ℝ) (5 / 2 : ℝ) := by
    have hEq : (fun u => ((c2' u : ℝ) : ℂ) * E u) =
        fun u => A' u - ((wEnv u : ℝ) : ℂ) * E u := by
      ext u
      dsimp [A']
      push_cast
      ring
    rw [hEq]
    exact hIntA'.sub hIntW

  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hHasDerivA hIntA'
  rcases wEnv_endpoint_zeros with ⟨hwLo, hwHi, hw1Lo, hw1Hi⟩
  have hALo : A (1 / 2) = 0 := by
    dsimp [A, c1, c2, c1']
    rw [hwLo, hw1Lo]
    simp
  have hAHi : A (5 / 2) = 0 := by
    dsimp [A, c1, c2, c1']
    rw [hwHi, hw1Hi]
    simp
  rw [hAHi, hALo, sub_zero] at hFTC
  have hSplitInt :
      (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), A' u) =
        (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ((wEnv u : ℝ) : ℂ) * E u) +
        (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ((c2' u : ℝ) : ℂ) * E u) := by
    have hSumEq : A' = fun u => ((wEnv u : ℝ) : ℂ) * E u + ((c2' u : ℝ) : ℂ) * E u := by
      ext u; dsimp [A']; push_cast; ring
    rw [hSumEq, intervalIntegral.integral_add hIntW hIntC2']
  have hIBP :
      (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ((wEnv u : ℝ) : ℂ) * E u) =
        -(∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ((c2' u : ℝ) : ℂ) * E u) := by
    rw [hSplitInt] at hFTC
    exact eq_neg_of_add_eq_zero_left hFTC

  have hPointwise : ∀ u ∈ Set.uIoc (1 / 2 : ℝ) (5 / 2 : ℝ),
      ‖((c2' u : ℝ) : ℂ) * E u‖ ≤ 4239 / B ^ (2 : ℕ) := by
    rw [Set.uIoc_of_le (by norm_num)]
    intro u huIoc
    have hu : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ) := ⟨huIoc.1.le, huIoc.2⟩
    have huPos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    rcases hgBnd u hu with ⟨hBLeG, hgNe⟩
    rcases wEnv_bounds_on_Icc hu with ⟨hwBnd, hw1Bnd, hw2Bnd⟩
    have hNormE : ‖E u‖ = 1 := Complex.norm_exp_ofReal_mul_I (Φ u)
    rw [norm_mul, hNormE, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hc2'_simp :
        c2' u = (wEnv2 u * (g u) ^ (2 : ℕ) - 3 * wEnv1 u * g u * g1 u -
          wEnv u * g u * g2 u + 3 * wEnv u * (g1 u) ^ (2 : ℕ)) / (g u) ^ (4 : ℕ) := by
      dsimp [c2', c1'', c1']
      field_simp [hgNe]
      ring
    have hg1Abs : |g1 u| ≤ 24 * |g u| := by
      dsimp [g1]
      rw [abs_neg, abs_of_pos (by positivity : 0 < Δ / u ^ (2 : ℕ))]
      have h1 : Δ / u ^ (2 : ℕ) ≤ 4 * Δ := by
        rw [div_le_iff₀ (by positivity)]
        have huSq : (1 / 4 : ℝ) ≤ u ^ (2 : ℕ) := by nlinarith [hu.1]
        nlinarith
      linarith
    have hg2Abs : |g2 u| ≤ 96 * |g u| := by
      dsimp [g2]
      rw [abs_of_pos (by positivity : 0 < 2 * Δ / u ^ (3 : ℕ))]
      have h1 : 2 * Δ / u ^ (3 : ℕ) ≤ 16 * Δ := by
        rw [div_le_iff₀ (by positivity)]
        have huCub : (1 / 8 : ℝ) ≤ u ^ (3 : ℕ) := by
          have huSq : (1 / 4 : ℝ) ≤ u ^ (2 : ℕ) := by nlinarith [hu.1]
          nlinarith [hu.1]
        nlinarith
      linarith
    have hNumAbs :
        |wEnv2 u * (g u) ^ (2 : ℕ) - 3 * wEnv1 u * g u * g1 u -
          wEnv u * g u * g2 u + 3 * wEnv u * (g1 u) ^ (2 : ℕ)| ≤
        4239 * |g u| ^ (2 : ℕ) := by
      have hA1 : |wEnv2 u * (g u) ^ (2 : ℕ)| ≤ 15 * |g u| ^ (2 : ℕ) := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_right hw2Bnd (sq_nonneg _)
      have hA2 : |3 * wEnv1 u * g u * g1 u| ≤ 576 * |g u| ^ (2 : ℕ) := by
        calc |3 * wEnv1 u * g u * g1 u|
            = 3 * |wEnv1 u| * |g u| * |g1 u| := by
              rw [abs_mul, abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
          _ ≤ 3 * 8 * |g u| * (24 * |g u|) := by
              have h8 : 3 * |wEnv1 u| * |g u| ≤ 3 * 8 * |g u| := by
                nlinarith [abs_nonneg (g u)]
              exact mul_le_mul h8 hg1Abs (abs_nonneg _) (by positivity)
          _ = 576 * |g u| ^ (2 : ℕ) := by ring
      have hA3 : |wEnv u * g u * g2 u| ≤ 192 * |g u| ^ (2 : ℕ) := by
        calc |wEnv u * g u * g2 u|
            = |wEnv u| * |g u| * |g2 u| := by rw [abs_mul, abs_mul]
          _ ≤ 2 * |g u| * (96 * |g u|) := by
              have h2 : |wEnv u| * |g u| ≤ 2 * |g u| :=
                mul_le_mul_of_nonneg_right hwBnd (abs_nonneg _)
              exact mul_le_mul h2 hg2Abs (abs_nonneg _) (by positivity)
          _ = 192 * |g u| ^ (2 : ℕ) := by ring
      have hA4 : |3 * wEnv u * (g1 u) ^ (2 : ℕ)| ≤ 3456 * |g u| ^ (2 : ℕ) := by
        have hg1Sq : |g1 u| ^ (2 : ℕ) ≤ (24 * |g u|) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (abs_nonneg _) hg1Abs 2
        calc |3 * wEnv u * (g1 u) ^ (2 : ℕ)|
            = 3 * |wEnv u| * |g1 u| ^ (2 : ℕ) := by
              rw [abs_mul, abs_mul, abs_pow, show |(3 : ℝ)| = 3 by norm_num]
          _ ≤ 3 * 2 * (24 * |g u|) ^ (2 : ℕ) := by
              have h6 : 3 * |wEnv u| ≤ 3 * 2 := by linarith
              exact mul_le_mul h6 hg1Sq (sq_nonneg _) (by norm_num)
          _ = 3456 * |g u| ^ (2 : ℕ) := by ring
      have hTri1 := abs_add_le
        (wEnv2 u * (g u) ^ (2 : ℕ) - 3 * wEnv1 u * g u * g1 u - wEnv u * g u * g2 u)
        (3 * wEnv u * (g1 u) ^ (2 : ℕ))
      have hTri2 := abs_sub
        (wEnv2 u * (g u) ^ (2 : ℕ) - 3 * wEnv1 u * g u * g1 u)
        (wEnv u * g u * g2 u)
      have hTri3 := abs_sub
        (wEnv2 u * (g u) ^ (2 : ℕ))
        (3 * wEnv1 u * g u * g1 u)
      linarith
    have hgPos : 0 < |g u| := lt_of_lt_of_le hBPos hBLeG
    rw [hc2'_simp, abs_div, abs_pow]
    calc _ ≤ (4239 * |g u| ^ (2 : ℕ)) / |g u| ^ (4 : ℕ) :=
          div_le_div_of_nonneg_right hNumAbs (by positivity)
      _ = 4239 / |g u| ^ (2 : ℕ) := by field_simp [hgPos.ne']
      _ ≤ 4239 / B ^ (2 : ℕ) := by
          have hBSqLe : B ^ (2 : ℕ) ≤ |g u| ^ (2 : ℕ) :=
            pow_le_pow_left₀ hBPos.le hBLeG 2
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hBSqLe

  change ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), ((wEnv u : ℝ) : ℂ) * E u‖ ≤
    310000 / (Δ + |Ω|) ^ (2 : ℕ)
  rw [hIBP, norm_neg]
  have hIntBnd := intervalIntegral.norm_integral_le_of_norm_le_const hPointwise
  have hLen : |(5 / 2 : ℝ) - 1 / 2| = 2 := by norm_num
  rw [hLen] at hIntBnd
  have hConstB : 4239 / B ^ (2 : ℕ) * 2 ≤ 310000 / (Δ + |Ω|) ^ (2 : ℕ) := by
    have hSumPos : 0 < Δ + |Ω| := by linarith [abs_nonneg Ω]
    have hEq : 4239 / B ^ (2 : ℕ) * 2 = 305208 / (Δ + |Ω|) ^ (2 : ℕ) := by
      dsimp [B]
      field_simp [hSumPos.ne']
      ring
    rw [hEq]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact hIntBnd.trans hConstB
