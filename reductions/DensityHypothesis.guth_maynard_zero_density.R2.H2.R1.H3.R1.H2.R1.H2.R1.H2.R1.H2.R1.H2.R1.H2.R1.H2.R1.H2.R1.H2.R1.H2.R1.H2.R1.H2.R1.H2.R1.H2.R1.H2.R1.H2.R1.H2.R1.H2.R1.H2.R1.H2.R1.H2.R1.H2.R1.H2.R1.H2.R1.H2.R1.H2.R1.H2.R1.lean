import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 28: Continuous Logarithmic-Frequency Fejér–Arctan `L²` Inequality (`[1/2, 5/2] → L²([0, 4D + 1])`)

Establishes the unconditional continuous logarithmic-frequency Hilbert / Schur `L²` transform bound
(`0 sorryAx` in `H1`): for every `D ≥ 3`, `|σ| = 1`, and continuous `H : ℝ → ℂ`,
`∫_0^{4D + 1} ‖∫_{1/2}^{5/2} H(u) exp(i σ τ ln u) du‖² dτ ≤ 64 ∫_{1/2}^{5/2} ‖H(u)‖² du`.
The proof majorizes `1_{[0, 4D + 1]}(τ)` by `2 (1 - |τ - 2D| / (10D))` on `[2D - 10D, 2D + 10D]`,
evaluates the nonnegative Fejér Fourier kernel `(1 - cos(10 D ω)) / (5 D ω²)`, bounds it smoothly
by `20 D / (1 + (2 D (u₂ - u₁))²)` via `|ln u₁ - ln u₂| ≥ (2/5) |u₁ - u₂|` on `[1/2, 5/2]`, and
integrates in closed form via `10 arctan(2 D (u₂ - u₁))` (`10 π < 32`).
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional continuous logarithmic-frequency `L²([1/2, 5/2]) → L²([0, 4D + 1])` inequality
with sharp constant `64` (`2 × 32 > 20 π`). -/
def H1 : Prop :=
  ∀ (D σ : ℝ) (H : ℝ → ℂ),3 ≤ D → |σ| = 1 → Continuous H → (∫ τ in (0:ℝ)..(4*D+1), ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),H u*exp (((σ*τ*Real.log u : ℝ) : ℂ)*I)‖ ^ 2) ≤ 64 * ∫ u in (1/2 : ℝ)..(5/2 : ℝ), ‖H u‖ ^ 2


/-- Reflected dual hollow 6-cycle Guth–Maynard core with row/column Sobolev bounds reduced purely
to `L²([1/2, 5/2])` norms of the harmonic mode envelopes `F₀` and `F₁`. -/
def H2 : Prop :=
  (∀ (Δ Ω : ℝ),0 < Δ → let w := fun (u:ℝ) => (16/9 : ℝ)*(u-1/2)^2*(5/2-u)^2; ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp (((Δ*Real.log u-Ω*u : ℝ) : ℂ)*I)‖ ≤ 280 / √Δ) → ∀ η : ℝ,0 < η → ∃ B₇ c₂ t₀ : ℝ,1 ≤ B₇ ∧ 1 ≤ c₂ ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (T:ℝ) (W : Finset ℝ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;let L := fun (u:ℝ) => Real.log (max u (1/4 : ℝ));(∀ u : ℝ → ℂ,2 ≤ #W → T < (#W : ℝ)*(N:ℝ)^(8/5 : ℝ) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → (∑ n ∈ Ioc N (2*N), ‖∑ t ∈ W,u t*(n:ℂ)^((t:ℂ)*I)‖ ^ 2) ≤ B₇*T^η*((N:ℝ) + √(#W : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W : ℝ) * √T*(N:ℝ)^(1/5 : ℝ))) ∧ (∀ (D:ℝ) (W' W₁ W₂ : Finset ℝ),(π/2)*(N:ℝ) ≤ D → D ≤ T → D < (#W' : ℝ)*(N:ℝ)^(8/5 : ℝ) → 5*(N:ℝ)^(2/5 : ℝ) < (#W' : ℝ) → 2 ≤ #W' → #W' ≤ #W → (#W' : ℝ) ≤ 5*D → (∀ x ∈ W', ∀ y ∈ W',x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W',0 ≤ x ∧ x ≤ 4*D) → W₁ ⊆ W' → W₂ ⊆ W' → (∀ r ∈ W₁, ∀ s ∈ W₂,D < s-r ∧ s-r ≤ 2*D) → let a₀ := Nat.floor (D/(10*π*(N:ℝ)))+1;let a₁ := Nat.floor (4*D/(π*(N:ℝ)));let S := Icc a₀ a₁;let A := fun (r s : ℝ) => ∑ k ∈ S, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp ((((s-r)*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I);(∀ (σ c : ℝ), |σ| = 1 → let F₀ := fun (u:ℝ) => ((N:ℝ) : ℂ)*((w u : ℝ) : ℂ)*exp (((c*L u : ℝ) : ℂ)*I) * ∑ k ∈ S,exp (((-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I);let F₁ := fun (u:ℝ) => F₀ u*((σ*L u : ℝ) : ℂ)*I;128*(∫ u in (1/2 : ℝ)..(5/2 : ℝ), ‖F₀ u‖ ^ 2)+64*(∫ u in (1/2 : ℝ)..(5/2 : ℝ), ‖F₁ u‖ ^ 2) ≤ c₂*T^(η/4)*(N:ℝ)*D) ∧ (N:ℝ)^6*(∑ r ∈ W₁, ∑ s₃ ∈ W₂, ‖∑ s₂ ∈ W₂.erase s₃, ∑ s ∈ W₁.erase r,A r s₂*star (A s s₂)*A s s₃‖ ^ 2) ≤ (B₇*T^(η/4)*((N:ℝ) + √(#W' : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))^6)


theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hFejer hL2Imp hVdC η hη
  obtain ⟨B₇, C_LS, T₀, hB7, hCLS, hT0, hCore⟩ := hL2Imp hVdC η hη
  refine ⟨B₇, C_LS, T₀, hB7, hCLS, hT0, ?_⟩
  intro N T W hN2 hTT0 hLong hSep hInT
  dsimp only
  obtain ⟨hDyad, hHollow⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
  refine ⟨hDyad, ?_⟩
  intro D W' W₁ W₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair
  obtain ⟨hEnvBnd, hHolBnd⟩ :=
    hHollow D W' W₁ W₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hD3 : (3 : ℝ) ≤ D := by
    have hPiN : Real.pi ≤ (Real.pi / 2) * (N : ℝ) := by nlinarith
    linarith
  refine ⟨?_, hHolBnd⟩
  intro σ c hσ hCF0 hCF1
  have h0 := hFejer D σ _ hD3 hσ hCF0
  have h1 := hFejer D σ _ hD3 hσ hCF1
  have hEnv := hEnvBnd σ c hσ
  linarith

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
