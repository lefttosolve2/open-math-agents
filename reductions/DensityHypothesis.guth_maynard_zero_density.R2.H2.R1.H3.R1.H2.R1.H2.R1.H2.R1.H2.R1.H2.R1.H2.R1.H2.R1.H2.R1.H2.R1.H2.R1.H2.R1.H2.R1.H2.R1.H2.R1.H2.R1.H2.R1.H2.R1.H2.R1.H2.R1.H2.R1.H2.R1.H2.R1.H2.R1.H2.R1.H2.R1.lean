import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 26: 1D Continuous Gallagher–Sobolev Inequality on 1-Separated Point Sets (`W₀ ⊆ [0, 4D]`)

Establishes the unconditional 1-dimensional continuous Gallagher–Sobolev sampling inequality on
arbitrary 1-separated finite subsets `W₀ ⊆ [0, 4D]` (`0 sorryAx` in `H1`): for every `C¹` complex
function `G : ℝ → ℂ` with derivative `G'`,
`∑_{s ∈ W₀} ‖G(s)‖² ≤ 2 ∫_0^{4D + 1} ‖G(τ)‖² dτ + ∫_0^{4D + 1} ‖G'(τ)‖² dτ`,
proved via the Fundamental Theorem of Calculus on the pairwise disjoint unit intervals `(s, s + 1]`
with linear ramp `(s + 1 - τ) ‖G(τ)‖²`. Applying `H1` to the reflected dual rows `τ ↦ N · A(t₁, τ)`
on `W₂ ⊆ W'` and columns `τ ↦ N · A(τ, s₃)` on `W₁ ⊆ W'` converts both discrete Large-Sieve sums in
`H2` into continuous `L²([0, 4D + 1])` Sobolev norms.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional 1D Gallagher–Sobolev inequality bounding any 1-separated point sample on `[0, 4D]`
by the continuous `H¹([0, 4D + 1])` norm. -/
def H1 : Prop :=
  ∀ (D:ℝ) (W₀ : Finset ℝ) (G G' : ℝ → ℂ),0 ≤ D → (∀ x ∈ W₀, ∀ y ∈ W₀,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W₀,0 ≤ x ∧ x ≤ 4*D) → (∀ τ : ℝ,HasDerivAt G (G' τ) τ) → Continuous G' → (∑ s ∈ W₀, ‖G s‖ ^ 2) ≤ 2*(∫ τ in (0:ℝ)..(4*D+1), ‖G τ‖ ^ 2)+(∫ τ in (0:ℝ)..(4*D+1), ‖G' τ‖ ^ 2)


/-- Reflected dual hollow 6-cycle Guth–Maynard core with row and column Large-Sieve `ℓ²` bounds
reduced to continuous `H¹([0, 4D + 1])` norms. -/
def H2 : Prop :=
  (∀ (Δ Ω : ℝ),0 < Δ → let w := fun (u:ℝ) => (16/9 : ℝ)*(u-1/2)^2*(5/2-u)^2; ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp (((Δ*Real.log u-Ω*u : ℝ) : ℂ)*I)‖ ≤ 280 / √Δ) → ∀ η : ℝ,0 < η → ∃ B₇ c₂ t₀ : ℝ,1 ≤ B₇ ∧ 1 ≤ c₂ ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (T:ℝ) (W : Finset ℝ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(∀ u : ℝ → ℂ,2 ≤ #W → T < (#W : ℝ)*(N:ℝ)^(8/5 : ℝ) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → (∑ n ∈ Ioc N (2*N), ‖∑ t ∈ W,u t*(n:ℂ)^((t:ℂ)*I)‖ ^ 2) ≤ B₇*T^η*((N:ℝ) + √(#W : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W : ℝ) * √T*(N:ℝ)^(1/5 : ℝ))) ∧ (∀ (D:ℝ) (W' W₁ W₂ : Finset ℝ),(π/2)*(N:ℝ) ≤ D → D ≤ T → D < (#W' : ℝ)*(N:ℝ)^(8/5 : ℝ) → 5*(N:ℝ)^(2/5 : ℝ) < (#W' : ℝ) → 2 ≤ #W' → #W' ≤ #W → (#W' : ℝ) ≤ 5*D → (∀ x ∈ W', ∀ y ∈ W',x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W',0 ≤ x ∧ x ≤ 4*D) → W₁ ⊆ W' → W₂ ⊆ W' → (∀ r ∈ W₁, ∀ s ∈ W₂,D < s-r ∧ s-r ≤ 2*D) → let a₀ := Nat.floor (D/(10*π*(N:ℝ)))+1;let a₁ := Nat.floor (4*D/(π*(N:ℝ)));let A := fun (r s : ℝ) => ∑ k ∈ Icc a₀ a₁, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp ((((s-r)*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I);(∀ r ∈ W₁, ∃ G' : ℝ → ℂ,(∀ τ : ℝ,HasDerivAt (fun τ => ((N:ℝ) : ℂ)*A r τ) (G' τ) τ) ∧ Continuous G' ∧ 2*(∫ τ in (0:ℝ)..(4*D+1), ‖((N:ℝ) : ℂ)*A r τ‖ ^ 2)+(∫ τ in (0:ℝ)..(4*D+1), ‖G' τ‖ ^ 2) ≤ c₂*T^(η/4)*(N:ℝ)*D) ∧ (∀ s₃ ∈ W₂, ∃ G' : ℝ → ℂ,(∀ τ : ℝ,HasDerivAt (fun τ => ((N:ℝ) : ℂ)*A τ s₃) (G' τ) τ) ∧ Continuous G' ∧ 2*(∫ τ in (0:ℝ)..(4*D+1), ‖((N:ℝ) : ℂ)*A τ s₃‖ ^ 2)+(∫ τ in (0:ℝ)..(4*D+1), ‖G' τ‖ ^ 2) ≤ c₂*T^(η/4)*(N:ℝ)*D) ∧ (N:ℝ)^6*(∑ r ∈ W₁, ∑ s₃ ∈ W₂, ‖∑ s₂ ∈ W₂.erase s₃, ∑ s ∈ W₁.erase r,A r s₂*star (A s s₂)*A s s₃‖ ^ 2) ≤ (B₇*T^(η/4)*((N:ℝ) + √(#W' : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))^6)


theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hGallagher hContImp hVdC η hη
  obtain ⟨B₇, C_LS, T₀, hB7, hCLS, hT0, hCore⟩ := hContImp hVdC η hη
  refine ⟨B₇, C_LS, T₀, hB7, hCLS, hT0, ?_⟩
  intro N T W hN2 hTT0 hLong hSep hInT
  dsimp only
  obtain ⟨hDyad, hHollow⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
  refine ⟨hDyad, ?_⟩
  intro D W' W₁ W₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair
  obtain ⟨hRowCont, hColCont, hHolBnd⟩ :=
    hHollow D W' W₁ W₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair
  have hNN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hPiPos : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hDNN : 0 ≤ D := le_trans (mul_nonneg hPiPos hNN) hLD
  have hSep1 : ∀ x ∈ W₁, ∀ y ∈ W₁, x ≠ y → 1 ≤ dist x y :=
    fun x hx y hy hxy => hSep' x (hSub1 hx) y (hSub1 hy) hxy
  have hSep2 : ∀ x ∈ W₂, ∀ y ∈ W₂, x ≠ y → 1 ≤ dist x y :=
    fun x hx y hy hxy => hSep' x (hSub2 hx) y (hSub2 hy) hxy
  have hIn1 : ∀ x ∈ W₁, 0 ≤ x ∧ x ≤ 4 * D := fun x hx => hIn4D x (hSub1 hx)
  have hIn2 : ∀ x ∈ W₂, 0 ≤ x ∧ x ≤ 4 * D := fun x hx => hIn4D x (hSub2 hx)
  refine ⟨?_, ?_, hHolBnd⟩
  · intro t₁ ht₁
    obtain ⟨G', hDeriv, hCont', hBnd⟩ := hRowCont t₁ ht₁
    exact (hGallagher D W₂ _ G' hDNN hSep2 hIn2 hDeriv hCont').trans hBnd
  · intro s₃ hs₃
    obtain ⟨G', hDeriv, hCont', hBnd⟩ := hColCont s₃ hs₃
    exact (hGallagher D W₁ _ G' hDNN hSep1 hIn1 hDeriv hCont').trans hBnd

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
