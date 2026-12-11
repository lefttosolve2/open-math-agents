import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1

/-!
# Guth–Maynard Theorem 1.1 — Layer 3: Centered Cubic Operator-Gram Inequality (Lemma 4.2)

Implements the centered cubic power / Schatten-6 step of L. Guth and J. Maynard
(`arXiv:2405.20552`, Section 4, Lemma 4.2) directly on the unit-energy dual vector `u`
without losing singular-value concentration:
1. **`H1` (Centered Cubic Hollow-Gram Inequality & Frequency Positivity Identity):**
   For the zero-diagonal `|W| × |W|` Gram matrix
   `H(t₁, t₂) = ∑_{N < n ≤ 2N} n^{i(t₂ - t₁)}` (`t₁ ≠ t₂`) and `h = H u`, proves both
   `|W|³ * V⁶ / (4 * N³) ≤ N * ∑_{t ∈ W} ‖h(t)‖² + ∑_{t₁, t₂ ∈ W} Re(star(h(t₁)) * h(t₂) * H(t₁, t₂))`
   and the exact frequency-domain representation
   `N * ∑_{t ∈ W} ‖h(t)‖² + ∑_{t₁, t₂ ∈ W} Re(star(h(t₁)) * h(t₂) * H(t₁, t₂)) = ∑_{N < n ≤ 2N} ‖∑_{t ∈ W} h(t) n^{it}‖²`.
2. **`H2`:** Reduces Guth–Maynard Theorem 1.1 to bounding `|W|` under this cubic
   hollow-Gram / third-moment phase energy inequality.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-- Guth–Maynard Lemma 4.2 in operator-Gram form: centered sixth-power lower bound
`|W|³ * V⁶ / (4 * N³)` controlled by the cubic hollow-Gram form `N ‖H u‖₂² + Re⟨H u, H(H u)⟩`,
which equals the nonnegative frequency-square sum `∑_{N < n ≤ 2N} ‖∑_{t ∈ W} (H u)(t) n^{it}‖²`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (V : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),
    0 < N → 0 < V → 2 * (N : ℝ) ^ (2 : ℕ) < (W.card : ℝ) * V ^ 2 →
    (∑ t ∈ W, ‖u t‖ ^ 2 = 1) →
    (W.card : ℝ) * V ^ 2 / (N : ℝ) ≤
      ∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 →
    let I := Finset.Ioc N (2 * N)
    let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
      ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
    let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
    (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
      (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re ∧
      (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re =
        ∑ n ∈ I, ‖∑ t₁ ∈ W, h t₁ * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)‖ ^ 2

/-- Guth–Maynard Theorem 1.1 reduced to the centered cubic hollow-Gram / sixth-moment
regime (`|W|³ * V⁶ / (4 * N³) ≤ ‖M_W^* H u‖₂²`). -/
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
        (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
          ∑ n ∈ I, ‖∑ t₁ ∈ W, h t₁ * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)‖ ^ 2 →
        (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
          (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
            ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re →
        (W.card : ℝ) ≤ C * T ^ ε *
          ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
            (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
            T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ))

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 ε hε
  obtain ⟨C, T₀, hC, hT0, hCore⟩ := h2 ε hε
  refine ⟨C, T₀, hC, hT0, ?_⟩
  intro N V T W u hN2 hT hNT hV hV75 hVN hDiag hSep hBase huNorm huL2 _huOff
  have hNpos : 0 < N := by omega
  obtain ⟨hCubic, hFreqEq⟩ := h1 N V W u hNpos hV hDiag huNorm huL2
  have hFreqLe : (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
      ∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t₁ ∈ W, (∑ t₂ ∈ W,
            (if t₁ = t₂ then 0 else
              ∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂) *
          (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)‖ ^ 2 :=
    hCubic.trans_eq hFreqEq
  exact hCore N V T W u hN2 hT hNT hV hV75 hVN hDiag hSep hBase huNorm hFreqLe hCubic

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1
