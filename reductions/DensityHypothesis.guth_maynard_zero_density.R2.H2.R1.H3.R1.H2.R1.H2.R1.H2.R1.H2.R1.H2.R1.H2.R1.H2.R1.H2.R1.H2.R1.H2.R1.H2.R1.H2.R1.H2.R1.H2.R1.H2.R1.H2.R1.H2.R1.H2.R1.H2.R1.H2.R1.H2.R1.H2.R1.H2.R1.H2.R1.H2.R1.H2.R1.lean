import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 27: Leibniz Differentiation Under the Dual Mode Integral & Logarithmic Oscillatory Transform Reorganization

Unconditionally differentiates the reflected dual mode sum
`τ ↦ N · ∑_{k ∈ I} ∫_{1/2}^{5/2} w(u) exp(i((σ τ + c) ln u - 2π k N u)) du`
under the integral sign and reorganizes both the kernel and its `τ`-derivative into single
logarithmic oscillatory transforms `∫_{1/2}^{5/2} F_m(u) exp(i σ τ ln u) du` (`m ∈ {0, 1}`)
with globally continuous envelopes `F_0, F_1 : ℝ → ℂ` (`0 sorryAx` in `H1`). Applying `H1` to
`(σ, c) = (1, -t₁)` (rows) and `(σ, c) = (-1, s₃)` (columns) discharges the differentiability and
continuity existential obligations in Layer 26's `H2`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional mode-sum Fubini reorganization and Leibniz differentiation under `[1/2, 5/2]`
for the reflected dual kernel along both row (`σ = 1`) and column (`σ = -1`) slices. -/
def H1 : Prop :=
  ∀ (N:ℕ) (S : Finset ℕ) (σ c : ℝ),let w := fun (u:ℝ) => (16/9 : ℝ)*(u-1/2)^2*(5/2-u)^2;let L := fun (u:ℝ) => Real.log (max u (1/4 : ℝ));let F₀ := fun (u:ℝ) => ((N:ℝ) : ℂ)*((w u : ℝ) : ℂ)*exp (((c*L u : ℝ) : ℂ)*I) * ∑ k ∈ S,exp (((-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I);let F₁ := fun (u:ℝ) => F₀ u*((σ*L u : ℝ) : ℂ)*I;let G := fun (τ : ℝ) => ((N:ℝ) : ℂ) * ∑ k ∈ S, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp ((((σ*τ+c)*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I);let G' := fun (τ : ℝ) => ∫ u in (1/2 : ℝ)..(5/2 : ℝ),F₁ u*exp (((σ*τ*Real.log u : ℝ) : ℂ)*I);Continuous F₀ ∧ Continuous F₁ ∧ (∀ τ : ℝ,G τ = ∫ u in (1/2 : ℝ)..(5/2 : ℝ),F₀ u*exp (((σ*τ*Real.log u : ℝ) : ℂ)*I)) ∧ (∀ τ : ℝ,HasDerivAt G (G' τ) τ) ∧ Continuous G'


/-- Reflected dual hollow 6-cycle Guth–Maynard core with row/column Sobolev bounds expressed purely
as continuous `L²([0, 4D + 1])` norms of logarithmic oscillatory transforms. -/
def H2 : Prop :=
  (∀ (Δ Ω : ℝ),0 < Δ → let w := fun (u:ℝ) => (16/9 : ℝ)*(u-1/2)^2*(5/2-u)^2; ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp (((Δ*Real.log u-Ω*u : ℝ) : ℂ)*I)‖ ≤ 280 / √Δ) → ∀ η : ℝ,0 < η → ∃ B₇ c₂ t₀ : ℝ,1 ≤ B₇ ∧ 1 ≤ c₂ ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (T:ℝ) (W : Finset ℝ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;let L := fun (u:ℝ) => Real.log (max u (1/4 : ℝ));(∀ u : ℝ → ℂ,2 ≤ #W → T < (#W : ℝ)*(N:ℝ)^(8/5 : ℝ) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → (∑ n ∈ Ioc N (2*N), ‖∑ t ∈ W,u t*(n:ℂ)^((t:ℂ)*I)‖ ^ 2) ≤ B₇*T^η*((N:ℝ) + √(#W : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W : ℝ) * √T*(N:ℝ)^(1/5 : ℝ))) ∧ (∀ (D:ℝ) (W' W₁ W₂ : Finset ℝ),(π/2)*(N:ℝ) ≤ D → D ≤ T → D < (#W' : ℝ)*(N:ℝ)^(8/5 : ℝ) → 5*(N:ℝ)^(2/5 : ℝ) < (#W' : ℝ) → 2 ≤ #W' → #W' ≤ #W → (#W' : ℝ) ≤ 5*D → (∀ x ∈ W', ∀ y ∈ W',x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W',0 ≤ x ∧ x ≤ 4*D) → W₁ ⊆ W' → W₂ ⊆ W' → (∀ r ∈ W₁, ∀ s ∈ W₂,D < s-r ∧ s-r ≤ 2*D) → let a₀ := Nat.floor (D/(10*π*(N:ℝ)))+1;let a₁ := Nat.floor (4*D/(π*(N:ℝ)));let S := Icc a₀ a₁;let A := fun (r s : ℝ) => ∑ k ∈ S, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp ((((s-r)*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I);(∀ (σ c : ℝ), |σ| = 1 → let F₀ := fun (u:ℝ) => ((N:ℝ) : ℂ)*((w u : ℝ) : ℂ)*exp (((c*L u : ℝ) : ℂ)*I) * ∑ k ∈ S,exp (((-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I);let F₁ := fun (u:ℝ) => F₀ u*((σ*L u : ℝ) : ℂ)*I;Continuous F₀ → Continuous F₁ → 2*(∫ τ in (0:ℝ)..(4*D+1), ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),F₀ u*exp (((σ*τ*Real.log u : ℝ) : ℂ)*I)‖ ^ 2)+(∫ τ in (0:ℝ)..(4*D+1), ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),F₁ u*exp (((σ*τ*Real.log u : ℝ) : ℂ)*I)‖ ^ 2) ≤ c₂*T^(η/4)*(N:ℝ)*D) ∧ (N:ℝ)^6*(∑ r ∈ W₁, ∑ s₃ ∈ W₂, ‖∑ s₂ ∈ W₂.erase s₃, ∑ s ∈ W₁.erase r,A r s₂*star (A s s₂)*A s s₃‖ ^ 2) ≤ (B₇*T^(η/4)*((N:ℝ) + √(#W' : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))^6)


theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hLeibniz hOscImp hVdC η hη
  obtain ⟨B₇, C_LS, T₀, hB7, hCLS, hT0, hCore⟩ := hOscImp hVdC η hη
  refine ⟨B₇, C_LS, T₀, hB7, hCLS, hT0, ?_⟩
  intro N T W hN2 hTT0 hLong hSep hInT
  dsimp only
  obtain ⟨hDyad, hHollow⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
  refine ⟨hDyad, ?_⟩
  intro D W' W₁ W₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair
  obtain ⟨hOscBnd, hHolBnd⟩ :=
    hHollow D W' W₁ W₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair
  let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
  let K_lo : ℕ := Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1
  let K_hi : ℕ := Nat.floor (4 * D / (Real.pi * (N : ℝ)))
  let I : Finset ℕ := Finset.Icc K_lo K_hi
  let A : ℝ → ℝ → ℂ := fun t₁ t₂ =>
    ∑ k ∈ I,
      ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ((w u : ℝ) : ℂ) *
          Complex.exp ((((t₂ - t₁) * Real.log u -
            2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)
  refine ⟨?_, ?_, hHolBnd⟩
  · intro t₁ _ht₁
    let L : ℝ → ℝ := fun u => Real.log (max u (1 / 4 : ℝ))
    let F₀ : ℝ → ℂ := fun u =>
      ((N : ℝ) : ℂ) * ((w u : ℝ) : ℂ) *
        Complex.exp ((((-t₁) * L u : ℝ) : ℂ) * Complex.I) *
        ∑ k ∈ I, Complex.exp (((-2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)
    obtain ⟨hCF0, hCF1, hGEq, hGDeriv, hCG'⟩ := hLeibniz N I 1 (-t₁)
    have hFunEq : (fun τ : ℝ => ((N : ℝ) : ℂ) * A t₁ τ) =
        (fun τ : ℝ => ((N : ℝ) : ℂ) *
          ∑ k ∈ I,
            ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
              ((w u : ℝ) : ℂ) *
                Complex.exp ((((1 * τ + (-t₁)) * Real.log u -
                  2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)) := by
      funext τ
      dsimp only [A]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      have hAlg : (τ - t₁) * Real.log u = (1 * τ + (-t₁)) * Real.log u := by ring
      rw [hAlg]
    refine ⟨_, ?_, hCG', ?_⟩
    · intro τ
      rw [hFunEq]
      exact hGDeriv τ
    · have hIntEq :
          (∫ τ in (0 : ℝ)..(4 * D + 1), ‖((N : ℝ) : ℂ) * A t₁ τ‖ ^ (2 : ℕ)) =
          (∫ τ in (0 : ℝ)..(4 * D + 1),
            ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
              F₀ u * Complex.exp (((1 * τ * Real.log u : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ)) := by
        refine intervalIntegral.integral_congr (fun τ _ => ?_)
        rw [congrFun hFunEq τ]
        exact congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) (hGEq τ)
      rw [hIntEq]
      exact hOscBnd 1 (-t₁) (by norm_num) hCF0 hCF1
  · intro s₃ _hs₃
    let L : ℝ → ℝ := fun u => Real.log (max u (1 / 4 : ℝ))
    let F₀ : ℝ → ℂ := fun u =>
      ((N : ℝ) : ℂ) * ((w u : ℝ) : ℂ) *
        Complex.exp (((s₃ * L u : ℝ) : ℂ) * Complex.I) *
        ∑ k ∈ I, Complex.exp (((-2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)
    obtain ⟨hCF0, hCF1, hGEq, hGDeriv, hCG'⟩ := hLeibniz N I (-1) s₃
    have hFunEq : (fun τ : ℝ => ((N : ℝ) : ℂ) * A τ s₃) =
        (fun τ : ℝ => ((N : ℝ) : ℂ) *
          ∑ k ∈ I,
            ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
              ((w u : ℝ) : ℂ) *
                Complex.exp (((((-1) * τ + s₃) * Real.log u -
                  2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)) := by
      funext τ
      dsimp only [A]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      have hAlg : (s₃ - τ) * Real.log u = ((-1) * τ + s₃) * Real.log u := by ring
      rw [hAlg]
    refine ⟨_, ?_, hCG', ?_⟩
    · intro τ
      rw [hFunEq]
      exact hGDeriv τ
    · have hIntEq :
          (∫ τ in (0 : ℝ)..(4 * D + 1), ‖((N : ℝ) : ℂ) * A τ s₃‖ ^ (2 : ℕ)) =
          (∫ τ in (0 : ℝ)..(4 * D + 1),
            ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
              F₀ u * Complex.exp ((((-1) * τ * Real.log u : ℝ) : ℂ) * Complex.I)‖ ^ (2 : ℕ)) := by
        refine intervalIntegral.integral_congr (fun τ _ => ?_)
        rw [congrFun hFunEq τ]
        exact congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) (hGEq τ)
      rw [hIntEq]
      exact hOscBnd (-1) s₃ (by norm_num) hCF0 hCF1

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
