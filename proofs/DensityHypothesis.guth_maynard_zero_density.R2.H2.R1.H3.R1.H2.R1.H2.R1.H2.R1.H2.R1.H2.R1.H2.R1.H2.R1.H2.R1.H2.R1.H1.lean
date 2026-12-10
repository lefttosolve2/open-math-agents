import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of the Discrete Fejér–Dirichlet Cosine Kernel Package

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`:
1. Elementary FTC bounds `1 / 2 ≤ cos x` for `|x| ≤ 1 / 2` and `x / 2 ≤ sin x` for `0 ≤ x ≤ 1 / 2`.
2. Exact trigonometric telescoping `2 sin θ ∑_{j < J} cos((2j + 1) θ) = sin(2 J θ)`.
3. Pointwise envelope `|ψ(u)| ≤ 1` everywhere and `|ψ(u)| ≤ 16 N / |u|` on `16 N ≤ |u| ≤ R`,
   yielding `∫_{-R}^{R} (1 - u² / R²) ψ(u)² du ≤ 32 N + 16 N + 16 N = 64 N`.
-/

open Finset MeasureTheory Set
open scoped BigOperators

private lemma cos_ge_half_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ Real.cos x := by
  have hNonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → (1 / 2 : ℝ) ≤ Real.cos t := by
    intro t ht0 htHalf
    have hDeriv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => -Real.cos v) (Real.sin u) u := by
      intro u
      have h := (Real.hasDerivAt_cos u).neg
      have hEq : - -Real.sin u = Real.sin u := neg_neg _
      rwa [hEq] at h
    have hFTC : (∫ u in (0 : ℝ)..t, Real.sin u) = (-Real.cos t) - (-Real.cos 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hDeriv u)
        (Real.continuous_sin.intervalIntegrable _ _)
    have hLe : (∫ u in (0 : ℝ)..t, Real.sin u) ≤ ∫ _u in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht0 (Real.continuous_sin.intervalIntegrable _ _)
        intervalIntegrable_const (fun u _ => Real.sin_le_one u)
    rw [hFTC, Real.cos_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hLe
    linarith
  rcases le_total 0 x with hx0 | hxNeg
  · exact hNonneg x hx0 (by rwa [abs_of_nonneg hx0] at hx)
  · rw [← Real.cos_neg]
    exact hNonneg (-x) (by linarith) (by rwa [abs_of_nonpos hxNeg] at hx)

private lemma sin_ge_half_of_nonneg_le_half {x : ℝ} (hx0 : 0 ≤ x) (hxHalf : x ≤ 1 / 2) :
    x / 2 ≤ Real.sin x := by
  have hFTC : (∫ u in (0 : ℝ)..x, Real.cos u) = Real.sin x - Real.sin 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => Real.hasDerivAt_sin u)
      (Real.continuous_cos.intervalIntegrable _ _)
  have hGe : (∫ _u in (0 : ℝ)..x, (1 / 2 : ℝ)) ≤ ∫ u in (0 : ℝ)..x, Real.cos u := by
    apply intervalIntegral.integral_mono_on hx0 intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _)
    intro u hu
    simp only [Set.mem_Icc] at hu
    apply cos_ge_half_of_abs_le_half
    rw [abs_of_nonneg hu.1]
    linarith [hu.2]
  rw [hFTC, Real.sin_zero, sub_zero, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hGe
  linarith

private lemma two_sin_sum_cos_odd (θ : ℝ) :
    ∀ J : ℕ,
      (2 * Real.sin θ) * (∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) =
        Real.sin ((2 * (J : ℝ)) * θ) := by
  intro J
  induction J with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    -- Use `sin(A + B) - sin(A - B) = 2 cos A sin B` with `A = (2m + 1)θ`, `B = θ`
    have hAPlus : ((2 * ((m + 1 : ℕ) : ℝ)) * θ) = (((2 * m + 1 : ℕ) : ℝ) * θ) + θ := by
      push_cast; ring
    have hAMinus : ((2 * (m : ℝ)) * θ) = (((2 * m + 1 : ℕ) : ℝ) * θ) - θ := by
      push_cast; ring
    rw [hAPlus, hAMinus, Real.sin_add, Real.sin_sub]
    ring

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N hN2
  let J : ℕ := 64 * N ^ (3 : ℕ)
  let R : ℝ := 16 * (N : ℝ) ^ (3 : ℕ)
  let η : ℝ := 1 / (1024 * (N : ℝ) ^ (4 : ℕ))
  let ψ : ℝ → ℝ := fun u =>
    (1 / (J : ℝ)) * ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)
  have hNPos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNNe : (N : ℝ) ≠ 0 := hNPos.ne'
  have hJPosNat : 0 < J := by
    dsimp [J]
    have : 0 < N := by omega
    positivity
  have hJPos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJPosNat
  have hJNe : (J : ℝ) ≠ 0 := hJPos.ne'
  have hJR : (J : ℝ) = 64 * (N : ℝ) ^ (3 : ℕ) := by dsimp [J]; push_cast; ring
  have hηPos : 0 < η := by dsimp [η]; positivity
  have hJη : (J : ℝ) * η = 1 / (16 * (N : ℝ)) := by
    rw [hJR]; dsimp [η]; field_simp [hNNe]; ring
  have hLower : ∀ u : ℝ, |u| ≤ 3 * (N : ℝ) → (1 / 2 : ℝ) ≤ ψ u := by
    intro u hu
    have hTermGe : ∀ j ∈ Finset.range J,
        (1 / 2 : ℝ) ≤ Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u) := by
      intro j hj
      have hjLt : j < J := Finset.mem_range.mp hj
      have hOddLe : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * (J : ℝ) := by
        have hNat : 2 * j + 1 ≤ 2 * J := by omega
        exact_mod_cast hNat
      apply cos_ge_half_of_abs_le_half
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hηPos]
      calc
        ((2 * j + 1 : ℕ) : ℝ) * η * |u| ≤ (2 * (J : ℝ)) * η * (3 * (N : ℝ)) := by
          have h1 : ((2 * j + 1 : ℕ) : ℝ) * η ≤ (2 * (J : ℝ)) * η :=
            mul_le_mul_of_nonneg_right hOddLe hηPos.le
          exact mul_le_mul h1 hu (abs_nonneg _) (by positivity)
        _ = 6 * ((J : ℝ) * η) * (N : ℝ) := by ring
        _ = 3 / 8 := by rw [hJη]; field_simp [hNNe]; ring
        _ ≤ 1 / 2 := by norm_num
    have hSumGe : (J : ℝ) * (1 / 2 : ℝ) ≤
        ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u) := by
      calc
        (J : ℝ) * (1 / 2 : ℝ) = ∑ _j ∈ Finset.range J, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u) :=
          Finset.sum_le_sum hTermGe
    dsimp [ψ]
    calc
      (1 / 2 : ℝ) = (1 / (J : ℝ)) * ((J : ℝ) * (1 / 2 : ℝ)) := by field_simp [hJNe]
      _ ≤ (1 / (J : ℝ)) * ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u) :=
        mul_le_mul_of_nonneg_left hSumGe (by positivity)
  refine ⟨hLower, ?_⟩
  -- Pointwise bounds on `ψ` and integrand `g u = (1 - u² / R²) * (ψ u)²`
  let g : ℝ → ℝ := fun u => (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) * (ψ u) ^ (2 : ℕ)
  have hψCont : Continuous ψ := by
    dsimp [ψ]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hgCont : Continuous g :=
    (continuous_const.sub ((continuous_pow 2).div_const _)).mul (hψCont.pow 2)
  have hψEven : ∀ u : ℝ, ψ (-u) = ψ u := by
    intro u; dsimp [ψ]; congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [mul_neg, Real.cos_neg]
  have hgEven : ∀ u : ℝ, g (-u) = g u := by
    intro u; dsimp [g]; rw [hψEven, neg_sq]
  have hψAbsLe1 : ∀ u : ℝ, |ψ u| ≤ 1 := by
    intro u
    dsimp [ψ]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (J : ℝ))]
    have hSumAbs : |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)| ≤ (J : ℝ) := by
      calc
        |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)|
          ≤ ∑ j ∈ Finset.range J, |Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range J, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
        _ = (J : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    calc
      (1 / (J : ℝ)) * |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)|
        ≤ (1 / (J : ℝ)) * (J : ℝ) := mul_le_mul_of_nonneg_left hSumAbs (by positivity)
      _ = 1 := one_div_mul_cancel hJNe
  have hRPos : 0 < R := by dsimp [R]; positivity
  have h16NLeR : 16 * (N : ℝ) ≤ R := by
    dsimp [R]
    have hNGe2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    nlinarith [sq_nonneg ((N : ℝ) - 2)]
  have hParaLe1 : ∀ u ∈ Set.Icc (-R) R, 0 ≤ 1 - u ^ (2 : ℕ) / R ^ (2 : ℕ) ∧
      1 - u ^ (2 : ℕ) / R ^ (2 : ℕ) ≤ 1 := by
    intro u hu
    simp only [Set.mem_Icc] at hu
    have huSq : u ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := by nlinarith
    have hDivLe1 : u ^ (2 : ℕ) / R ^ (2 : ℕ) ≤ 1 :=
      (div_le_one (sq_pos_of_pos hRPos)).mpr huSq
    have hDivNN : 0 ≤ u ^ (2 : ℕ) / R ^ (2 : ℕ) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hgTail : ∀ u ∈ Set.Icc (16 * (N : ℝ)) R, g u ≤ (256 * (N : ℝ) ^ (2 : ℕ)) / u ^ (2 : ℕ) := by
    intro u hu
    simp only [Set.mem_Icc] at hu
    have huPos : 0 < u := lt_of_lt_of_le (by positivity) hu.1
    have hθ0 : 0 ≤ η * u := mul_nonneg hηPos.le huPos.le
    have hθHalf : η * u ≤ 1 / 2 := by
      calc
        η * u ≤ η * R := mul_le_mul_of_nonneg_left hu.2 hηPos.le
        _ = 1 / (64 * (N : ℝ)) := by dsimp [η, R]; field_simp [hNNe]; ring
        _ ≤ 1 / (64 * 2) := by
          apply one_div_le_one_div_of_le (by norm_num)
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          linarith
        _ ≤ 1 / 2 := by norm_num
    have hSinGe : (η * u) / 2 ≤ Real.sin (η * u) := sin_ge_half_of_nonneg_le_half hθ0 hθHalf
    have h2SinPos : 0 < 2 * Real.sin (η * u) := by
      have : 0 < η * u := mul_pos hηPos huPos
      linarith
    have hTele : (2 * Real.sin (η * u)) *
        (∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)) =
        Real.sin ((2 * (J : ℝ)) * (η * u)) := by
      have hCongr : (∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)) =
          ∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * (η * u)) := by
        apply Finset.sum_congr rfl; intro j _; ring_nf
      rw [hCongr, two_sin_sum_cos_odd (η * u) J]
    have hψTail : |ψ u| ≤ (16 * (N : ℝ)) / u := by
      have hAbsTele : (2 * Real.sin (η * u)) *
          |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)| ≤ 1 := by
        have hL : |(2 * Real.sin (η * u)) *
            (∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u))| ≤ 1 := by
          rw [hTele]; exact Real.abs_sin_le_one _
        rwa [abs_mul, abs_of_pos h2SinPos] at hL
      have hSumBound : |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)| ≤
          1 / (η * u) := by
        have h1 : (η * u) *
            |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)| ≤ 1 := by
          calc
            (η * u) * |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)|
              ≤ (2 * Real.sin (η * u)) *
                  |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)| :=
                mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            _ ≤ 1 := hAbsTele
        exact (le_div_iff₀' (mul_pos hηPos huPos)).mpr h1
      dsimp [ψ]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (J : ℝ))]
      calc
        (1 / (J : ℝ)) * |∑ j ∈ Finset.range J, Real.cos (((2 * j + 1 : ℕ) : ℝ) * η * u)|
          ≤ (1 / (J : ℝ)) * (1 / (η * u)) :=
            mul_le_mul_of_nonneg_left hSumBound (by positivity)
        _ = 1 / (((J : ℝ) * η) * u) := by ring
        _ = (16 * (N : ℝ)) / u := by rw [hJη]; field_simp [hNNe, huPos.ne']
    have hPara := hParaLe1 u ⟨by linarith, hu.2⟩
    have hψSq : (ψ u) ^ (2 : ℕ) ≤ ((16 * (N : ℝ)) / u) ^ (2 : ℕ) := by
      rw [← sq_abs (ψ u)]
      exact pow_le_pow_left₀ (abs_nonneg _) hψTail 2
    dsimp [g]
    calc
      (1 - u ^ (2 : ℕ) / R ^ (2 : ℕ)) * (ψ u) ^ (2 : ℕ)
        ≤ 1 * ((16 * (N : ℝ)) / u) ^ (2 : ℕ) :=
          mul_le_mul hPara.2 hψSq (sq_nonneg _) zero_le_one
      _ = (256 * (N : ℝ) ^ (2 : ℕ)) / u ^ (2 : ℕ) := by ring
  -- Split `∫_{-R}^{R} g` into `[-R, -16N]`, `[-16N, 16N]`, `[16N, R]`
  have hSplit1 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := -R) (b := -(16 * (N : ℝ))) (c := R)
    (hgCont.intervalIntegrable (μ := volume) _ _) (hgCont.intervalIntegrable (μ := volume) _ _)
  have hSplit2 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := -(16 * (N : ℝ))) (b := 16 * (N : ℝ)) (c := R)
    (hgCont.intervalIntegrable (μ := volume) _ _) (hgCont.intervalIntegrable (μ := volume) _ _)
  have hMidLe : (∫ u in (-(16 * (N : ℝ)))..(16 * (N : ℝ)), g u) ≤ 32 * (N : ℝ) := by
    have hLe1 : ∀ u ∈ Set.Icc (-(16 * (N : ℝ))) (16 * (N : ℝ)), g u ≤ 1 := by
      intro u hu
      simp only [Set.mem_Icc] at hu
      have hPara := hParaLe1 u ⟨by linarith, by linarith⟩
      have hSqLe1 : (ψ u) ^ (2 : ℕ) ≤ 1 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hψAbsLe1 u) 2
        rwa [sq_abs, one_pow] at h
      dsimp [g]
      nlinarith [hPara.1, hPara.2, sq_nonneg (ψ u)]
    calc
      (∫ u in (-(16 * (N : ℝ)))..(16 * (N : ℝ)), g u)
        ≤ ∫ _u in (-(16 * (N : ℝ)))..(16 * (N : ℝ)), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) (hgCont.intervalIntegrable _ _)
            intervalIntegrable_const hLe1
      _ = 32 * (N : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hRightLe : (∫ u in (16 * (N : ℝ))..R, g u) ≤ 16 * (N : ℝ) := by
    let maj : ℝ → ℝ := fun u => (256 * (N : ℝ) ^ (2 : ℕ)) / u ^ (2 : ℕ)
    let ant : ℝ → ℝ := fun u => -((256 * (N : ℝ) ^ (2 : ℕ)) / u)
    have hMajContOn : ContinuousOn maj (Set.uIcc (16 * (N : ℝ)) R) := by
      rw [Set.uIcc_of_le h16NLeR]
      intro u hu
      have huNe : u ≠ 0 := (lt_of_lt_of_le (by positivity) hu.1).ne'
      exact (continuousOn_const.div (continuous_pow 2).continuousOn fun x hx =>
        pow_ne_zero 2 (lt_of_lt_of_le (by positivity) hx.1).ne') u hu
    have hAntDeriv : ∀ x ∈ Set.uIcc (16 * (N : ℝ)) R, HasDerivAt ant (maj x) x := by
      rw [Set.uIcc_of_le h16NLeR]
      intro x hx
      have hxNe : x ≠ 0 := (lt_of_lt_of_le (by positivity) hx.1).ne'
      have hInv : HasDerivAt (fun v : ℝ => v⁻¹) (-(x ^ (2 : ℕ))⁻¹) x := hasDerivAt_inv hxNe
      have hMul := (hInv.const_mul (256 * (N : ℝ) ^ (2 : ℕ))).neg
      have hFn : (-fun y : ℝ => 256 * (N : ℝ) ^ (2 : ℕ) * y⁻¹) = ant := by
        ext y; simp only [Pi.neg_apply, ant]; ring
      have hVal : -(256 * (N : ℝ) ^ (2 : ℕ) * -(x ^ (2 : ℕ))⁻¹) = maj x := by
        dsimp [maj]; ring
      rwa [hFn, hVal] at hMul
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hAntDeriv
      (hMajContOn.intervalIntegrable (μ := volume))
    calc
      (∫ u in (16 * (N : ℝ))..R, g u)
        ≤ ∫ u in (16 * (N : ℝ))..R, maj u :=
          intervalIntegral.integral_mono_on h16NLeR (hgCont.intervalIntegrable (μ := volume) _ _)
            (hMajContOn.intervalIntegrable (μ := volume)) hgTail
      _ = ant R - ant (16 * (N : ℝ)) := hFTC
      _ = 16 * (N : ℝ) - (256 * (N : ℝ) ^ (2 : ℕ)) / R := by
          dsimp [ant]; field_simp [hNNe, hRPos.ne']; ring
      _ ≤ 16 * (N : ℝ) := by
          have : 0 ≤ (256 * (N : ℝ) ^ (2 : ℕ)) / R := by positivity
          linarith
  have hLeftEqRight : (∫ u in (-R)..(-(16 * (N : ℝ))), g u) = ∫ u in (16 * (N : ℝ))..R, g u := by
    have hComp : (∫ u in (16 * (N : ℝ))..R, g (-u)) = ∫ u in (-R)..(-(16 * (N : ℝ))), g u :=
      intervalIntegral.integral_comp_neg g
    simp only [hgEven] at hComp
    exact hComp.symm
  linarith [hSplit1, hSplit2, hMidLe, hRightLe, hLeftEqRight]
