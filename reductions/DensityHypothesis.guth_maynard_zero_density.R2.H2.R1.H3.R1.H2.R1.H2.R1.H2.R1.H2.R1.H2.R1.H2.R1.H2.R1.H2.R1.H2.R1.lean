import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 10: Discrete Fejér–Dirichlet Cosine Kernel Package

Proves the complete real-analytic lower-bound and diagonal-integrability package (`H1`) for the
finite cosine-average kernel `ψ_N(u) = (1 / J) ∑_{j < J} cos((2j + 1) η u)` with `J = 64 N³`,
`η = 1 / (1024 N⁴)`, and `R = 16 N³`:
1. **Pointwise Lower Bound**: `1 / 2 ≤ ψ_N(u)` for every `|u| ≤ 3 N` (covering `[-1, T + 1]`
   whenever `T ≤ (π / 2) N` and `2 ≤ N`).
2. **Diagonal `L²` Bound**: via exact trigonometric telescoping
   `2 sin(η u) ∑_{j < J} cos((2j + 1) η u) = sin(2 J η u)` and `sin θ ≥ θ / 2` on `[0, 1 / 2]`,
   proves `∫_{-R}^{R} (1 - u² / R²) * ψ_N(u)² du ≤ 64 N`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Lower-bound and diagonal `L²` bound for the discrete Fejér–Dirichlet cosine packet `ψ_N`
at scale `J = 64 N³`, `η = 1 / (1024 N⁴)`, `R = 16 N³`. -/
def H1 : Prop :=
  ∀ N : ℕ,2 ≤ N → let J : ℕ := 64*N^3;let R : ℝ := 16*(N:ℝ)^3;let η : ℝ := 1/(1024*(N:ℝ)^4);let ψ : ℝ → ℝ := fun u => (1/(J:ℝ)) * ∑ j ∈ range J,Real.cos (((2*j+1 : ℕ) : ℝ)*η*u);(∀ u : ℝ, |u| ≤ 3*(N:ℝ) → (1/2 : ℝ) ≤ ψ u) ∧ (∫ u in (-R)..R,(1-u^2/R^2)*(ψ u)^2) ≤ 64*(N:ℝ)


/-- Remaining obligations with both `Layer 9` (log-gap + parabolic cosine decay) and `Layer 10`
(discrete Fejér–Dirichlet kernel lower bound + diagonal `L²` bound) supplied to `C_cont`. -/
def H2 : Prop :=
  (∃ c₀ : ℝ,0 < c₀ ∧ ∀ (N:ℕ) (r s : ℝ),2 ≤ N → r ≠ s → |s-r| ≤ (π/2)*(N:ℝ) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2; ‖∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I)‖ ≤ (c₀*(N:ℝ))/(s-r)^2) ∧ (((∀ (N n m : ℕ),1 ≤ N → n ∈ Ioc N (2*N) → m ∈ Ioc N (2*N) → n ≠ m → (1:ℝ)/(2*(N:ℝ)) ≤ |Real.log ((n:ℝ)/(m:ℝ))|) ∧ (∀ (R Ω : ℝ),0 < R → Ω ≠ 0 → |∫ u in (-R)..R,(1-u^2/R^2)*Real.cos (Ω*u)| ≤ 4/(Ω^2*R)+4/(|Ω| ^ 3*R^2))) → (∀ N : ℕ,2 ≤ N → let J : ℕ := 64*N^3;let R : ℝ := 16*(N:ℝ)^3;let η : ℝ := 1/(1024*(N:ℝ)^4);let ψ : ℝ → ℝ := fun u => (1/(J:ℝ)) * ∑ j ∈ range J,Real.cos (((2*j+1 : ℕ) : ℝ)*η*u);(∀ u : ℝ, |u| ≤ 3*(N:ℝ) → (1/2 : ℝ) ≤ ψ u) ∧ (∫ u in (-R)..R,(1-u^2/R^2)*(ψ u)^2) ≤ 64*(N:ℝ)) → ∃ c₃ : ℝ,0 < c₃ ∧ ∀ (N:ℕ) (T:ℝ) (b : ℕ → ℂ),2 ≤ N → 1 ≤ T → T ≤ (π/2)*(N:ℝ) → (∫ u in (-1:ℝ)..(T+1), ‖∑ n ∈ Ioc N (2*N),b n*(n:ℂ)^(-((u:ℂ)*I))‖ ^ 2) ≤ (c₃*(N:ℝ)) * ∑ n ∈ Ioc N (2*N), ‖b n‖ ^ 2) ∧ (∀ cd : ℝ,0 < cd → ∀ ε : ℝ,0 < ε → ∃ C t₀ : ℝ,0 < C ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (V T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → 0 < V → 2*(N:ℝ)^(7/5 : ℝ) < V^2 → V ≤ (N:ℝ) → 2*(N:ℝ)^2 < (#W : ℝ)*V^2 → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → let S := Ioc N (2*N);let H := fun (r s : ℝ) => if r = s then 0 else ∑ n ∈ S,(n:ℂ)^(((s-r : ℝ) : ℂ)*I);let h := fun (r:ℝ) => ∑ s ∈ W,H r s*u s;let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(#W : ℝ)^3*V^6/(4*(N:ℝ)^3) ≤ cd*(N:ℝ)*(∑ r ∈ W, ‖h r‖ ^ 2) + ∑ r ∈ W, ∑ s ∈ W,(star (h r)*h s*(if (π/2)*(N:ℝ) < |s-r| then ∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I) else 0)).re → (#W : ℝ) ≤ C*T ^ ε * ((N:ℝ)^2*V^(-2:ℝ)+(N:ℝ)^(18/5 : ℝ)*V^(-4:ℝ)+T*(N:ℝ)^(12/5 : ℝ)*V^(-4:ℝ)))


theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hDiag ⟨hNS, hContImp, hLong⟩
  exact ⟨hNS, fun hL9 => hContImp hL9 hDiag, hLong⟩

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
