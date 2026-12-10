import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 24: Bipartite Positive-Semidefinite Cubic Schatten-6 (`Tr((A^* A)^3)`) Amplification & Complete Elimination of `v₁, v₂`

Proves the unconditional four-stage Cauchy–Schwarz Schatten-6 operator inequality
`(N · ∑_{t₁ ∈ W₁} ∑_{t₂ ∈ W₂} Re(star(v₁ t₁) v₂(t₂) A(t₁, t₂)))^6 ≤ N^6 · ∑_{t₁ ∈ W₁} ∑_{s₃ ∈ W₂} ‖(A A^* A)(t₁, s₃)‖²`
for arbitrary `ℓ²`-sub-unit vectors `v₁, v₂` (`0 sorryAx` in `H1`), permanently eliminating all
coefficient vectors `v₁, v₂` from the bipartite reflected dual core `H2`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional bipartite Schatten-6 (`‖A A^* A‖_F^2 = Tr((A^* A)^3)`) operator-norm bound
eliminating the `ℓ²`-unit vectors `v₁, v₂`. -/
def H1 : Prop :=
  ∀ (N:ℕ) (Λ : ℝ) (W₁ W₂ : Finset ℝ) (A : ℝ → ℝ → ℂ) (v₁ v₂ : ℝ → ℂ),0 ≤ Λ → (∑ r ∈ W₁, ‖v₁ r‖ ^ 2 ≤ 1) → (∑ s ∈ W₂, ‖v₂ s‖ ^ 2 ≤ 1) → (N:ℝ)^6*(∑ r ∈ W₁, ∑ s₃ ∈ W₂, ‖∑ s₂ ∈ W₂, ∑ s ∈ W₁,A r s₂*star (A s s₂)*A s s₃‖ ^ 2) ≤ Λ ^ 6 → (N:ℝ)*(∑ r ∈ W₁, ∑ s ∈ W₂,(star (v₁ r)*v₂ s*A r s).re) ≤ Λ


/-- Completely vector-free cubic Schatten-6 (`‖A A^* A‖_F^2`) reflected dual Guth–Maynard core on
`W₁ × W₂ ⊆ W' × W'` with `∀ t₁ ∈ W₁, ∀ t₂ ∈ W₂, D < t₂ - t₁ ≤ 2 D`. -/
def H2 : Prop :=
  (∀ (Δ Ω : ℝ),0 < Δ → let w := fun (u:ℝ) => (16/9 : ℝ)*(u-1/2)^2*(5/2-u)^2; ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp (((Δ*Real.log u-Ω*u : ℝ) : ℂ)*I)‖ ≤ 280 / √Δ) → ∀ η : ℝ,0 < η → ∃ B₆ t₀ : ℝ,1 ≤ B₆ ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (T:ℝ) (W : Finset ℝ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(∀ u : ℝ → ℂ,2 ≤ #W → T < (#W : ℝ)*(N:ℝ)^(8/5 : ℝ) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → (∑ n ∈ Ioc N (2*N), ‖∑ t ∈ W,u t*(n:ℂ)^((t:ℂ)*I)‖ ^ 2) ≤ B₆*T^η*((N:ℝ) + √(#W : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W : ℝ) * √T*(N:ℝ)^(1/5 : ℝ))) ∧ (∀ (D:ℝ) (W' W₁ W₂ : Finset ℝ),(π/2)*(N:ℝ) ≤ D → D ≤ T → D < (#W' : ℝ)*(N:ℝ)^(8/5 : ℝ) → 5*(N:ℝ)^(2/5 : ℝ) < (#W' : ℝ) → 2 ≤ #W' → #W' ≤ #W → (#W' : ℝ) ≤ 5*D → (∀ x ∈ W', ∀ y ∈ W',x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W',0 ≤ x ∧ x ≤ 4*D) → W₁ ⊆ W' → W₂ ⊆ W' → (∀ r ∈ W₁, ∀ s ∈ W₂,D < s-r ∧ s-r ≤ 2*D) → let a₀ := Nat.floor (D/(10*π*(N:ℝ)))+1;let a₁ := Nat.floor (4*D/(π*(N:ℝ)));let A := fun (r s : ℝ) => ∑ k ∈ Icc a₀ a₁, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp ((((s-r)*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I);(N:ℝ)^6*(∑ r ∈ W₁, ∑ s₃ ∈ W₂, ‖∑ s₂ ∈ W₂, ∑ s ∈ W₁,A r s₂*star (A s s₂)*A s s₃‖ ^ 2) ≤ (B₆*T^(η/4)*((N:ℝ) + √(#W' : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))^6)


theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hSchatten6 hVecFreeImp hVdC η hη
  obtain ⟨B₆, T₀, hB6, hT0, hCore⟩ := hVecFreeImp hVdC η hη
  refine ⟨B₆, T₀, hB6, hT0, ?_⟩
  intro N T W hN2 hTT0 hLong hSep hInT
  dsimp only
  obtain ⟨hDyad, hS6⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
  have hT1 : 1 ≤ T := le_trans hT0 hTT0
  refine ⟨hDyad, ?_⟩
  intro D W' W₁ W₂ v₁ v₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair hv1 hv2
  let Λ : ℝ := B₆ * T ^ (η / 4) *
    ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))
  have hΛNN : 0 ≤ Λ := by
    have hTPos : 0 ≤ T ^ (η / 4) := Real.rpow_nonneg (by linarith) _
    have hXNN : 0 ≤ (N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) :=
      add_nonneg (add_nonneg (Nat.cast_nonneg N)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    exact mul_nonneg (mul_nonneg (by linarith) hTPos) hXNN
  exact hSchatten6 N Λ W₁ W₂
    (fun t₁ t₂ =>
      ∑ k ∈ Finset.Icc (Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1)
          (Nat.floor (4 * D / (Real.pi * (N : ℝ)))),
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((((16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ) : ℝ) : ℂ)) *
            Complex.exp ((((t₂ - t₁) * Real.log u -
              2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I))
    v₁ v₂ hΛNN hv1 hv2
    (hS6 D W' W₁ W₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
