import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-!
# Guth–Maynard Theorem 1.1 — Layer 4: Boundary-Free Quartic Envelope Smoothing & Smoothed Gram Transfer

Prepares the non-stationary phase integration-by-parts step (Guth & Maynard,
`arXiv:2405.20552`, Section 4, Lemma 4.3) by replacing the sharp dyadic indicator
`Ioc N (2 * N)` with the explicit `C¹`-vanishing quartic polynomial envelope
`w(x) = (16 / 9) * (x - 1 / 2)² * (5 / 2 - x)²` supported on `[1 / 2, 5 / 2]`:
1. **`H1` (`0 sorryAx`):** Proves double-zero boundary vanishing
   `w(1/2) = w(5/2) = deriv w (1/2) = deriv w (5/2) = 0`, majorizes `1 ≤ w(n / N)`
   on `Ioc N (2 * N) ⊆ Ioc (N / 2) ((5 * N) / 2)` and `0 ≤ w(n / N) ≤ 16 / 9` across
   the entire support window `Ioc (N / 2) ((5 * N) / 2)`, bounds the diagonal weight
   by `(16 / 3) * N`, and transfers the sixth-moment frequency energy to the smoothed
   hollow-Gram kernel `H_smooth(t₁, t₂)`.
2. **`H2`:** Reduces Guth–Maynard Theorem 1.1 to bounding `|W|` under this boundary-free
   smoothed hollow-Gram cubic inequality on `Ioc (N / 2) ((5 * N) / 2)`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-- Boundary-free quartic envelope smoothing of the sixth-moment frequency energy into
the `C¹`-vanishing smoothed Gram kernel on `Ioc (N / 2) ((5 * N) / 2)`. -/
def H1 : Prop :=
  let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
  w (1 / 2) = 0 ∧ w (5 / 2) = 0 ∧ deriv w (1 / 2) = 0 ∧ deriv w (5 / 2) = 0 ∧
    ∀ (N : ℕ) (W : Finset ℝ) (f : ℝ → ℂ), 0 < N →
      (∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      (16 / 3 : ℝ) * (N : ℝ) * (∑ t ∈ W, ‖f t‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          (star (f t₁) * f t₂ *
            (if t₁ = t₂ then 0 else
              ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
                ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                  (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I))).re

/-- Guth–Maynard Theorem 1.1 reduced to the boundary-free smoothed hollow-Gram cubic
energy bound on `Ioc (N / 2) ((5 * N) / 2)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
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
          (16 / 3 : ℝ) * (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
            ∑ t₁ ∈ W, ∑ t₂ ∈ W,
              (star (h t₁) * h t₂ *
                (if t₁ = t₂ then 0 else
                  ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
                    ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                      (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I))).re →
        (W.card : ℝ) ≤ C * T ^ ε *
          ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
            (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
            T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ))

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 ε hε
  obtain ⟨_hw1, _hw2, _hdw1, _hdw2, hSmooth⟩ := h1
  obtain ⟨C, T₀, hC, hT0, hCore⟩ := h2 ε hε
  refine ⟨C, T₀, hC, hT0, ?_⟩
  intro N V T W u hN2 hT hNT hV hV75 hVN hDiag hSep hBase huNorm
  dsimp only
  intro hFreqLe _hCubic
  have hNpos : 0 < N := by omega
  let I := Finset.Ioc N (2 * N)
  let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
    ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
  let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
  have hSm := hFreqLe.trans (hSmooth N W h hNpos)
  have hApp := hCore N V T W u hN2 hT hNT hV hV75 hVN hDiag hSep hBase huNorm
  dsimp only at hApp
  exact hApp hSm

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
