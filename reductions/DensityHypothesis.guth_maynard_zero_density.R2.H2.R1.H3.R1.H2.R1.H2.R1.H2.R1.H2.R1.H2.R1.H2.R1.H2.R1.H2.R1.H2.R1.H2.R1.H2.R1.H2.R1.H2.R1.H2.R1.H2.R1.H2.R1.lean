import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 17: Positive-Shift Folding, Self-Adjoint Hollow-Gram Square, & Cubic Bootstrap

Enters the strictly long-time (`(π / 2) N < T`) Guth–Maynard core (`DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`) and establishes
three unconditional structural theorems (`H1`, `0 sorryAx`):
1. **Hermitian Positive-Shift Folding**: folds `|t₂ - t₁| > L` into `2 ×` the strictly positive
   shift cone `t₂ - t₁ > L` using `star(n^(iΔ)) = n^(-iΔ)` for real envelope weights.
2. **Self-Adjoint Hollow-Gram Operator Square Bound**: proves via finite-sum Cauchy–Schwarz (without
   spectral decomposition) that `∑_{t₁ ∈ W} ‖(H u)(t₁)‖² ≤ Λ² + N²` whenever the dyadic Dirichlet
   operator satisfies `‖M_W v‖₂² ≤ Λ ‖v‖₂²`.
3. **Cubic Bootstrap AM–GM Closure**: extracts the cube root and solves the quadratic in `√|W|` to
   recover `|W| ≤ C (N² V⁻² + N^(18/5) V⁻⁴ + T N^(12/5) V⁻⁴)` with zero exponent loss.

This eliminates `V`, `C_diag`, `u`, `h`, and all negative shifts `t₂ - t₁ < -(π / 2) N` from `H2`,
isolating the clean bilinear spectral bound on `Ioc N (2 * N)` and the positive-shift super-Nyquist
cone `(π / 2) N < t₂ - t₁`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional positive-shift folding, self-adjoint hollow-Gram square bound, and cubic AM–GM
bootstrap inequality. -/
def H1 : Prop :=
  (∀ (W : Finset ℝ) (h : ℝ → ℂ) (L : ℝ) (J : Finset ℕ) (a : ℕ → ℝ),
    0 ≤ L → (∀ n ∈ J, 1 ≤ n) →
    (∑ t₁ ∈ W, ∑ t₂ ∈ W,
      (star (h t₁) * h t₂ *
        (if L < |t₂ - t₁| then
          ∑ n ∈ J, ((a n : ℝ) : ℂ) * (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
        else 0)).re) =
    2 * ∑ t₁ ∈ W, ∑ t₂ ∈ W,
      (star (h t₁) * h t₂ *
        (if L < t₂ - t₁ then
          ∑ n ∈ J, ((a n : ℝ) : ℂ) * (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
        else 0)).re) ∧
  (∀ (N : ℕ) (Λ : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),
    0 ≤ Λ →
    (∑ t ∈ W, ‖u t‖ ^ (2 : ℕ) = 1) →
    (∀ v : ℝ → ℂ,
      (∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, v t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤
        Λ * ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ)) →
    let I := Finset.Ioc N (2 * N)
    let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
      ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
    let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
    (∑ t₁ ∈ W, ‖h t₁‖ ^ (2 : ℕ)) ≤ Λ ^ (2 : ℕ) + (N : ℝ) ^ (2 : ℕ)) ∧
  (∀ (N : ℕ) (W_card V T C_diag B : ℝ),
    1 ≤ N → 0 ≤ W_card → 0 < V → 1 ≤ T → 0 < C_diag → 1 ≤ B →
    let Λ : ℝ := B * ((N : ℝ) + Real.sqrt W_card * (N : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt W_card * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ))
    W_card ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
      (C_diag * (N : ℝ) + 2 * Λ) * (Λ ^ (2 : ℕ) + (N : ℝ) ^ (2 : ℕ)) →
    W_card ≤ 64 * (C_diag + 3) ^ (2 : ℕ) * B ^ (2 : ℕ) *
      ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
        (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
        T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)))

/-- Pure bilinear spectral bound in the strictly long-time (`(π / 2) N < T`) and strictly positive
super-Nyquist (`(π / 2) N < t₂ - t₁`) regime. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ B₀ T₀ : ℝ, 1 ≤ B₀ ∧ 1 ≤ T₀ ∧
      ∀ (N : ℕ) (T : ℝ) (W : Finset ℝ),
        2 ≤ N → T₀ ≤ T → (Real.pi / 2) * (N : ℝ) < T →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        let Λ : ℝ := B₀ * T ^ η *
          ((N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
            Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ))
        let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
        (∀ v : ℝ → ℂ,
          (∑ n ∈ Finset.Ioc N (2 * N),
            ‖∑ t ∈ W, v t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤
            Λ * ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ)) ∧
        (∀ v : ℝ → ℂ,
          (∑ t₁ ∈ W, ∑ t₂ ∈ W,
            (star (v t₁) * v t₂ *
              (if (Real.pi / 2) * (N : ℝ) < t₂ - t₁ then
                ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
                  ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                    (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
              else 0)).re) ≤
            Λ * ∑ t ∈ W, ‖v t‖ ^ (2 : ℕ))

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro ⟨hFold, hGramSq, hBootstrap⟩ hSpec C_diag hCdiag ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨B₀, T₀, hB0, hT0, hCore⟩ := hSpec (ε / 2) hε2
  refine ⟨64 * (C_diag + 3) ^ (2 : ℕ) * B₀ ^ (2 : ℕ), T₀, by positivity, hT0, ?_⟩
  intro N V T W u hN2 hTT0 hLong hV _hV75 _hVN _hLarge hSep hInT huNorm
  dsimp only
  intro hEnergy
  have hN1 : 1 ≤ N := by omega
  have hT1 : 1 ≤ T := le_trans hT0 hTT0
  have hTPos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  obtain ⟨hDyad, hPosCone⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
  let B : ℝ := B₀ * T ^ (ε / 2)
  have hTpowGe1 : 1 ≤ T ^ (ε / 2) := Real.one_le_rpow hT1 hε2.le
  have hBGe1 : 1 ≤ B := by
    dsimp [B]
    nlinarith
  let Λ : ℝ := B * ((N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
    Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ))
  have hΛNN : 0 ≤ Λ := by
    dsimp [Λ]
    positivity
  let I := Finset.Ioc N (2 * N)
  let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
    ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
  let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
  let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
  have hSqBound : (∑ t₁ ∈ W, ‖h t₁‖ ^ (2 : ℕ)) ≤ Λ ^ (2 : ℕ) + (N : ℝ) ^ (2 : ℕ) :=
    hGramSq N Λ W u hΛNN huNorm hDyad
  have hJ1 : ∀ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2), 1 ≤ n := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    omega
  have hFolded := hFold W h ((Real.pi / 2) * (N : ℝ)) (Finset.Ioc (N / 2) ((5 * N) / 2))
    (fun n => w ((n : ℝ) / (N : ℝ))) (by positivity) hJ1
  have hConeH := hPosCone h
  have hCombCubic :
      (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
        (C_diag * (N : ℝ) + 2 * Λ) * (Λ ^ (2 : ℕ) + (N : ℝ) ^ (2 : ℕ)) := by
    have hRHS1 :
        C_diag * (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ (2 : ℕ)) +
          (∑ t₁ ∈ W, ∑ t₂ ∈ W,
            (star (h t₁) * h t₂ *
              (if (Real.pi / 2) * (N : ℝ) < |t₂ - t₁| then
                ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
                  ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                    (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
              else 0)).re) ≤
        (C_diag * (N : ℝ) + 2 * Λ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ (2 : ℕ)) := by
      rw [hFolded]
      linarith
    have hRHS2 :
        (C_diag * (N : ℝ) + 2 * Λ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ (2 : ℕ)) ≤
          (C_diag * (N : ℝ) + 2 * Λ) * (Λ ^ (2 : ℕ) + (N : ℝ) ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left hSqBound (by positivity)
    exact hEnergy.trans (hRHS1.trans hRHS2)
  have hBoot := hBootstrap N (W.card : ℝ) V T C_diag B hN1 (Nat.cast_nonneg _) hV hT1 hCdiag hBGe1
    hCombCubic
  have hBSq : B ^ (2 : ℕ) = B₀ ^ (2 : ℕ) * T ^ ε := by
    dsimp [B]
    rw [mul_pow, ← Real.rpow_natCast (T ^ (ε / 2)) 2, ← Real.rpow_mul hTPos.le]
    congr 2
    ring
  rw [hBSq] at hBoot
  linarith [show 64 * (C_diag + 3) ^ (2 : ℕ) * (B₀ ^ (2 : ℕ) * T ^ ε) *
      ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
        (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
        T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) =
    64 * (C_diag + 3) ^ (2 : ℕ) * B₀ ^ (2 : ℕ) * T ^ ε *
      ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
        (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
        T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) by ring]

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
