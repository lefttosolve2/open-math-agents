import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 21: Truncated Poisson Summation onto the Single Stationary Dual Band (`D / (10π N) < k ≤ 4 D / (π N)`)

Applies Poisson's summation formula (`Real.tsum_eq_tsum_fourier_of_rpow_decay`) combined with
`Layer 20`'s unconditional non-stationary quadratic decay bound to replace the discrete length-`2N`
sum `∑_{n ∈ (N/2, 5N/2]} w(n/N) n^(iΔ)` by the reflected continuous dual oscillatory sum restricted
strictly to the stationary harmonic window `k ∈ [⌊D / (10π N)⌋ + 1, ⌊4 D / (π N)⌋]` with uniform
`O(1)` remainder `≤ 200000` (`0 sorryAx` in `H1`).

Using `Layer 19`'s pigeonhole ceiling `|W'| ≤ 5 D`, the `200000 · |W'|` remainder is absorbed
directly into `500000 · √|W'| √D N^(1/5)`, permanently eliminating both the primal Dirichlet kernel
and `Layer 20`'s auxiliary hypothesis from `H2`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional truncated Poisson reflection replacing the discrete `(N/2, 5N/2]` sum by the
stationary dual harmonic band `Icc (⌊D / (10π N)⌋ + 1) ⌊4 D / (π N)⌋` up to `O(1)` error `200000`. -/
def H1 : Prop :=
  (∀ (Δ Ω : ℝ),0 < Δ → (Ω ≤ Δ/5 ∨ 4*Δ ≤ Ω) → let w := fun (u:ℝ) => (16/9 : ℝ)*(u-1/2)^2*(5/2-u)^2; ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp (((Δ*Real.log u-Ω*u : ℝ) : ℂ)*I)‖ ≤ 310000/(Δ + |Ω|)^2) → ∀ (N:ℕ) (D Δ : ℝ),2 ≤ N → (π/2)*(N:ℝ) ≤ D → D < Δ → Δ ≤ 2*D → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;let a₀ := Nat.floor (D/(10*π*(N:ℝ)))+1;let a₁ := Nat.floor (4*D/(π*(N:ℝ))); ‖(∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^((Δ : ℂ)*I))-(((N:ℝ) : ℂ)*(N:ℂ)^((Δ : ℂ)*I) * ∑ k ∈ Icc a₀ a₁, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp (((Δ*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I))‖ ≤ 200000


/-- Reflected dual stationary-band Guth–Maynard core: in the single-octave `[0, 4 D]` bilinear form,
the primal sum is completely replaced by the dual stationary integral over
`k ∈ Icc (⌊D / (10π N)⌋ + 1) ⌊4 D / (π N)⌋`. -/
def H2 : Prop :=
  ∀ η : ℝ,0 < η → ∃ B₃ t₀ : ℝ,1 ≤ B₃ ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (T:ℝ) (W : Finset ℝ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(∀ u : ℝ → ℂ,2 ≤ #W → T < (#W : ℝ)*(N:ℝ)^(8/5 : ℝ) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → (∑ n ∈ Ioc N (2*N), ‖∑ t ∈ W,u t*(n:ℂ)^((t:ℂ)*I)‖ ^ 2) ≤ B₃*T^η*((N:ℝ) + √(#W : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W : ℝ) * √T*(N:ℝ)^(1/5 : ℝ))) ∧ (∀ (D:ℝ) (W' : Finset ℝ) (u₁ u₂ : ℝ → ℂ),(π/2)*(N:ℝ) ≤ D → D ≤ T → D < (#W' : ℝ)*(N:ℝ)^(8/5 : ℝ) → 2 ≤ #W' → #W' ≤ #W → (#W' : ℝ) ≤ 5*D → (∀ x ∈ W', ∀ y ∈ W',x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W',0 ≤ x ∧ x ≤ 4*D) → (∑ t ∈ W', ‖u₁ t‖ ^ 2 ≤ 1) → (∑ t ∈ W', ‖u₂ t‖ ^ 2 ≤ 1) → let a₀ := Nat.floor (D/(10*π*(N:ℝ)))+1;let a₁ := Nat.floor (4*D/(π*(N:ℝ)));(∑ r ∈ W', ∑ s ∈ W',(star (u₁ r)*u₂ s*(if D < s-r ∧ s-r ≤ 2*D then ((N:ℝ) : ℂ)*(N:ℂ)^(((s-r : ℝ) : ℂ)*I) * ∑ k ∈ Icc a₀ a₁, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp ((((s-r)*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I) else 0)).re) ≤ B₃*T^(η/2)*((N:ℝ) + √(#W' : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))


lemma bilinear_kernel_perturbation_le
    (D : ℝ) (W' : Finset ℝ) (u₁ u₂ : ℝ → ℂ) (Kp Kd : ℝ → ℂ)
    (hu1 : ∑ t ∈ W', ‖u₁ t‖ ^ (2 : ℕ) ≤ 1)
    (hu2 : ∑ t ∈ W', ‖u₂ t‖ ^ (2 : ℕ) ≤ 1)
    (hDiff : ∀ Δ : ℝ, D < Δ → Δ ≤ 2 * D → ‖Kp Δ - Kd Δ‖ ≤ 200000) :
    (∑ t₁ ∈ W', ∑ t₂ ∈ W',
      (star (u₁ t₁) * u₂ t₂ * (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then Kp (t₂ - t₁) else 0)).re) ≤
    (∑ t₁ ∈ W', ∑ t₂ ∈ W',
      (star (u₁ t₁) * u₂ t₂ * (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then Kd (t₂ - t₁) else 0)).re) +
      200000 * (W'.card : ℝ) := by
  have hSplit :
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        (star (u₁ t₁) * u₂ t₂ * (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then Kp (t₂ - t₁) else 0)).re) =
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        (star (u₁ t₁) * u₂ t₂ * (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then Kd (t₂ - t₁) else 0)).re) +
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        (star (u₁ t₁) * u₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then Kp (t₂ - t₁) - Kd (t₂ - t₁) else 0)).re) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t₁ _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t₂ _ => ?_)
    by_cases hCond : D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D
    · rw [if_pos hCond, if_pos hCond, if_pos hCond, ← Complex.add_re]
      congr 1
      ring
    · rw [if_neg hCond, if_neg hCond, if_neg hCond]
      simp
  have hErrPoint : ∀ t₁ ∈ W', ∀ t₂ ∈ W',
      (star (u₁ t₁) * u₂ t₂ *
        (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then Kp (t₂ - t₁) - Kd (t₂ - t₁) else 0)).re ≤
      200000 * ‖u₁ t₁‖ * ‖u₂ t₂‖ := by
    intro t₁ _ t₂ _
    let z : ℂ := if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then Kp (t₂ - t₁) - Kd (t₂ - t₁) else 0
    have hzNorm : ‖z‖ ≤ 200000 := by
      dsimp only [z]
      split_ifs with hCond
      · exact hDiff (t₂ - t₁) hCond.1 hCond.2
      · rw [norm_zero]; norm_num
    calc (star (u₁ t₁) * u₂ t₂ * z).re
        ≤ ‖star (u₁ t₁) * u₂ t₂ * z‖ := Complex.re_le_norm _
      _ = ‖u₁ t₁‖ * ‖u₂ t₂‖ * ‖z‖ := by rw [norm_mul, norm_mul, norm_star]
      _ ≤ ‖u₁ t₁‖ * ‖u₂ t₂‖ * 200000 :=
          mul_le_mul_of_nonneg_left hzNorm (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 200000 * ‖u₁ t₁‖ * ‖u₂ t₂‖ := by ring
  have hL1_1 : ∑ t ∈ W', ‖u₁ t‖ ≤ Real.sqrt (W'.card : ℝ) := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq W' (fun t => ‖u₁ t‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hCS
    have hSq : (∑ t ∈ W', ‖u₁ t‖) ^ (2 : ℕ) ≤ (Real.sqrt (W'.card : ℝ)) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hCS.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu1)
    nlinarith [Finset.sum_nonneg (fun t (_ : t ∈ W') => norm_nonneg (u₁ t)),
      Real.sqrt_nonneg (W'.card : ℝ)]
  have hL1_2 : ∑ t ∈ W', ‖u₂ t‖ ≤ Real.sqrt (W'.card : ℝ) := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq W' (fun t => ‖u₂ t‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hCS
    have hSq : (∑ t ∈ W', ‖u₂ t‖) ^ (2 : ℕ) ≤ (Real.sqrt (W'.card : ℝ)) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hCS.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu2)
    nlinarith [Finset.sum_nonneg (fun t (_ : t ∈ W') => norm_nonneg (u₂ t)),
      Real.sqrt_nonneg (W'.card : ℝ)]
  have hProdL1 : (∑ t₁ ∈ W', ‖u₁ t₁‖) * (∑ t₂ ∈ W', ‖u₂ t₂‖) ≤ (W'.card : ℝ) := by
    have hMul := mul_le_mul hL1_1 hL1_2
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Real.sqrt_nonneg _)
    rwa [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hMul
  have hErrSum :
      (∑ t₁ ∈ W', ∑ t₂ ∈ W',
        (star (u₁ t₁) * u₂ t₂ *
          (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then Kp (t₂ - t₁) - Kd (t₂ - t₁) else 0)).re) ≤
      200000 * (W'.card : ℝ) := by
    calc _ ≤ ∑ t₁ ∈ W', ∑ t₂ ∈ W', 200000 * ‖u₁ t₁‖ * ‖u₂ t₂‖ :=
          Finset.sum_le_sum (fun t₁ ht₁ => Finset.sum_le_sum (fun t₂ ht₂ => hErrPoint t₁ ht₁ t₂ ht₂))
      _ = 200000 * ((∑ t₁ ∈ W', ‖u₁ t₁‖) * (∑ t₂ ∈ W', ‖u₂ t₂‖)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t₁ _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t₂ _ => ?_)
          ring
      _ ≤ 200000 * (W'.card : ℝ) := mul_le_mul_of_nonneg_left hProdL1 (by norm_num)
  rw [hSplit]
  exact add_le_add le_rfl hErrSum

lemma poisson_err_absorb_le
    (N : ℕ) (T D η : ℝ) (W' : Finset ℝ)
    (hN2 : 2 ≤ N) (hT1 : 1 ≤ T) (hη : 0 < η) (hDPos : 0 < D)
    (h5D : (W'.card : ℝ) ≤ 5 * D) :
    200000 * (W'.card : ℝ) ≤
      500000 * T ^ (η / 2) *
        ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) := by
  have hTpowHalf1 : 1 ≤ T ^ (η / 2) := Real.one_le_rpow hT1 (half_pos hη).le
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNrpow1 : 1 ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
  have hSqrtCardLe : Real.sqrt (W'.card : ℝ) ≤ (5 / 2 : ℝ) * Real.sqrt D := by
    have hSq : (Real.sqrt (W'.card : ℝ)) ^ (2 : ℕ) ≤ ((5 / 2 : ℝ) * Real.sqrt D) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, Real.sq_sqrt hDPos.le]
      linarith
    nlinarith [Real.sqrt_nonneg (W'.card : ℝ), Real.sqrt_nonneg D]
  have hCardToSD : 200000 * (W'.card : ℝ) ≤ 500000 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D) := by
    have hEqW : Real.sqrt (W'.card : ℝ) * Real.sqrt (W'.card : ℝ) = (W'.card : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hMul := mul_le_mul_of_nonneg_left hSqrtCardLe (Real.sqrt_nonneg (W'.card : ℝ))
    calc 200000 * (W'.card : ℝ)
        = 200000 * (Real.sqrt (W'.card : ℝ) * Real.sqrt (W'.card : ℝ)) := by rw [hEqW]
      _ ≤ 200000 * (Real.sqrt (W'.card : ℝ) * ((5 / 2 : ℝ) * Real.sqrt D)) :=
          mul_le_mul_of_nonneg_left hMul (by norm_num)
      _ = 500000 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D) := by ring
  have h1 : Real.sqrt (W'.card : ℝ) * Real.sqrt D * 1 ≤
      Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) :=
    mul_le_mul_of_nonneg_left hNrpow1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hNN1 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNN2 : (0 : ℝ) ≤ Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hNN1 _)
  have hSDLeX' : Real.sqrt (W'.card : ℝ) * Real.sqrt D ≤
      (N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) := by linarith
  have hX'NN : 0 ≤ (N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) :=
    le_trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hSDLeX'
  calc 200000 * (W'.card : ℝ) ≤ 500000 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D) := hCardToSD
    _ ≤ 500000 * ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hSDLeX' (by norm_num)
    _ = (500000 * 1) * ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) := by ring
    _ ≤ (500000 * T ^ (η / 2)) * ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTpowHalf1 (by norm_num)) hX'NN

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hPoissonImp hDualCore hNonStat η hη
  have hPoisson := hPoissonImp hNonStat
  obtain ⟨B₃, T₀, hB3, hT0, hCore⟩ := hDualCore η hη
  refine ⟨B₃ + 500000, T₀, by linarith, hT0, ?_⟩
  intro N T W hN2 hTT0 hLong hSep hInT
  dsimp only
  obtain ⟨hDyad, hDualOct⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
  have hT1 : 1 ≤ T := le_trans hT0 hTT0
  refine ⟨?_, ?_⟩
  · intro u hCard2 hTSparse huUnit
    have hXNN : 0 ≤ (N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ) :=
      add_nonneg (add_nonneg (Nat.cast_nonneg N)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    have h1 := hDyad u hCard2 hTSparse huUnit
    have hLe : B₃ * T ^ η ≤ (B₃ + 500000) * T ^ η :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
    exact h1.trans (mul_le_mul_of_nonneg_right hLe hXNN)
  · intro D W' u₁ u₂ hLD hDT hDSparse hCard2 hCardW h5D hSep' hIn4D hu1 hu2
    have hMainDual := hDualOct D W' u₁ u₂ hLD hDT hDSparse hCard2 hCardW h5D hSep' hIn4D hu1 hu2
    have hPert := bilinear_kernel_perturbation_le D W' u₁ u₂
      (fun Δ => ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
        ((((16 / 9 : ℝ) * ((n : ℝ) / (N : ℝ) - 1 / 2) ^ (2 : ℕ) *
          (5 / 2 - (n : ℝ) / (N : ℝ)) ^ (2 : ℕ) : ℝ) : ℂ)) * (n : ℂ) ^ ((Δ : ℂ) * Complex.I))
      (fun Δ => ((N : ℝ) : ℂ) * (N : ℂ) ^ ((Δ : ℂ) * Complex.I) *
        ∑ k ∈ Finset.Icc (Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1)
            (Nat.floor (4 * D / (Real.pi * (N : ℝ)))),
          ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
            ((((16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ) : ℝ) : ℂ)) *
              Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
                Complex.I))
      hu1 hu2 (fun Δ h1 h2 => hPoisson N D Δ hN2 hLD h1 h2)
    have hDPos : 0 < D := lt_of_lt_of_le (mul_pos (div_pos Real.pi_pos (by norm_num))
      (Nat.cast_pos.mpr (by omega))) hLD
    have hAbs := poisson_err_absorb_le N T D η W' hN2 hT1 hη hDPos h5D
    exact (hPert.trans (add_le_add hMainDual hAbs)).trans_eq (by ring)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
