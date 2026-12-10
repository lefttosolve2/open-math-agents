import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 5: Sub-Nyquist Non-Stationary Schur Elimination

Eliminates the sub-Nyquist off-diagonal regime `0 < |t₂ - t₁| ≤ (π / 2) N` in Guth & Maynard
(`arXiv:2405.20552`, Section 4, Lemma 4.3):
1. **`H1` (`0 sorryAx`):** Proves the universal `1`-separated inverse-square Schur bound:
   for any `1`-separated finite set `W ⊆ ℝ` (`∑_{t₂ ≠ t₁} |t₂ - t₁|^{-2} ≤ 4`), any kernel
   satisfying `‖K(t₁, t₂)‖ ≤ B / (t₂ - t₁)²` on `0 < |t₂ - t₁| ≤ L` contributes at most
   `4 B ∑_{t ∈ W} ‖h(t)‖²` to the Hermitian quadratic form.
2. **`H2`:** Combines the `C¹`-envelope integration-by-parts bound
   `‖K_smooth(t₁, t₂)‖ ≤ C_NS · N / (t₂ - t₁)²` (`0 < |t₂ - t₁| ≤ (π / 2) N`, strictly below
   the first Poisson stationary threshold `π N`) with the super-Nyquist (`|t₂ - t₁| > (π / 2) N`)
   stationary-phase cubic energy bound.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Universal `1`-separated inverse-square Schur quadratic-form bound. -/
def H1 : Prop :=
  ∀ (W : Finset ℝ) (h : ℝ → ℂ) (K : ℝ → ℝ → ℂ) (B L : ℝ),
    0 ≤ B →
    (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
    (∀ t₁ ∈ W, ∀ t₂ ∈ W, t₁ ≠ t₂ → |t₂ - t₁| ≤ L →
      ‖K t₁ t₂‖ ≤ B / (t₂ - t₁) ^ (2 : ℕ)) →
    (∑ t₁ ∈ W, ∑ t₂ ∈ W,
      (star (h t₁) * h t₂ *
        (if t₁ ≠ t₂ ∧ |t₂ - t₁| ≤ L then K t₁ t₂ else 0)).re) ≤
      4 * B * ∑ t₁ ∈ W, ‖h t₁‖ ^ 2

/-- Sub-Nyquist integration-by-parts decay of the quartic-smoothed kernel (`0 < |t₂ - t₁| ≤ π N`)
plus super-Nyquist (`|t₂ - t₁| > π N`) Guth–Maynard large-values bound. -/
def H2 : Prop :=
  (∃ C_NS : ℝ, 0 < C_NS ∧
    ∀ (N : ℕ) (t₁ t₂ : ℝ),
      2 ≤ N → t₁ ≠ t₂ → |t₂ - t₁| ≤ (Real.pi / 2) * (N : ℝ) →
      let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
      ‖∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
          ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)‖ ≤
        (C_NS * (N : ℝ)) / (t₂ - t₁) ^ (2 : ℕ)) ∧
  (∀ C_diag : ℝ, 0 < C_diag → ∀ ε : ℝ, 0 < ε →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ (N : ℕ) (V T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),
        2 ≤ N → T₀ ≤ T → (N : ℝ) < T → 0 < V →
        2 * (N : ℝ) ^ (7 / 5 : ℝ) < V ^ 2 → V ≤ (N : ℝ) →
        2 * (N : ℝ) ^ (2 : ℕ) < (W.card : ℝ) * V ^ 2 →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        (∑ t ∈ W, ‖u t‖ ^ 2 = 1) →
        let I := Finset.Ioc N (2 * N)
        let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
          ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
        let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
        let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
        (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
          C_diag * (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
            ∑ t₁ ∈ W, ∑ t₂ ∈ W,
              (star (h t₁) * h t₂ *
                (if (Real.pi / 2) * (N : ℝ) < |t₂ - t₁| then
                  ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
                    ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                      (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
                else 0)).re →
        (W.card : ℝ) ≤ C * T ^ ε *
          ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
            (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
            T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)))

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hSchur ⟨⟨C_NS, hCNS, hIBP⟩, hSuper⟩ ε hε
  let C_diag : ℝ := 16 / 3 + 4 * C_NS
  have hCDiagPos : 0 < C_diag := by dsimp [C_diag]; positivity
  obtain ⟨C, T₀, hC, hT0, hCore⟩ := hSuper C_diag hCDiagPos ε hε
  refine ⟨C, T₀, hC, hT0, ?_⟩
  intro N V T W u hN2 hT hNT hV hV75 hVN hDiag hSep hBase huNorm
  dsimp only
  intro hSmoothedLe
  let I := Finset.Ioc N (2 * N)
  let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
    ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
  let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
  let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
  let K_sm : ℝ → ℝ → ℂ := fun t₁ t₂ =>
    ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
      ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
        (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
  let L : ℝ := (Real.pi / 2) * (N : ℝ)
  have hLPos : 0 < L := by
    have hNPosR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    dsimp [L]
    positivity
  have hPointSplit : ∀ t₁ t₂ : ℝ,
      (if t₁ = t₂ then (0 : ℂ) else K_sm t₁ t₂) =
        (if t₁ ≠ t₂ ∧ |t₂ - t₁| ≤ L then K_sm t₁ t₂ else 0) +
          (if L < |t₂ - t₁| then K_sm t₁ t₂ else 0) := by
    intro t₁ t₂
    by_cases hEq : t₁ = t₂
    · subst hEq
      have hNotGt : ¬ L < 0 := by linarith
      simp [hNotGt]
    · by_cases hLe : |t₂ - t₁| ≤ L
      · have hNotGt : ¬ L < |t₂ - t₁| := not_lt.mpr hLe
        simp [hEq, hLe, hNotGt]
      · have hGt : L < |t₂ - t₁| := lt_of_not_ge hLe
        simp [hEq, hLe, hGt]
  have hSumSplit :
      (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (h t₁) * h t₂ * (if t₁ = t₂ then 0 else K_sm t₁ t₂)).re) =
      (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (h t₁) * h t₂ * (if t₁ ≠ t₂ ∧ |t₂ - t₁| ≤ L then K_sm t₁ t₂ else 0)).re) +
      (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (h t₁) * h t₂ * (if L < |t₂ - t₁| then K_sm t₁ t₂ else 0)).re) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t₁ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t₂ _
    rw [hPointSplit t₁ t₂, mul_add, Complex.add_re]
  have hNearLe :
      (∑ t₁ ∈ W, ∑ t₂ ∈ W,
        (star (h t₁) * h t₂ * (if t₁ ≠ t₂ ∧ |t₂ - t₁| ≤ L then K_sm t₁ t₂ else 0)).re) ≤
        4 * (C_NS * (N : ℝ)) * ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 :=
    hSchur W h K_sm (C_NS * (N : ℝ)) L (by positivity) hSep
      (fun t₁ _ t₂ _ hne hle => hIBP N t₁ t₂ hN2 hne hle)
  have hMerged :
      (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
        C_diag * (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W,
            (star (h t₁) * h t₂ * (if L < |t₂ - t₁| then K_sm t₁ t₂ else 0)).re := by
    have hEqC : (16 / 3 : ℝ) * (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
        4 * (C_NS * (N : ℝ)) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) =
          C_diag * (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) := by
      dsimp [C_diag]; ring
    change (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
      (16 / 3 : ℝ) * (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          (star (h t₁) * h t₂ * (if t₁ = t₂ then 0 else K_sm t₁ t₂)).re at hSmoothedLe
    rw [hSumSplit] at hSmoothedLe
    linarith [hSmoothedLe, hNearLe, hEqC]
  have hApp := hCore N V T W u hN2 hT hNT hV hV75 hVN hDiag hSep hBase huNorm
  dsimp only at hApp
  exact hApp hMerged

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
