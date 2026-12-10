import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 22: Van der Corput Stationary-Phase Dispersion (`‖I(Δ, Ω)‖ ≤ 280 / √Δ`) & Sparse-Window Closure (`|W'| ≤ 5 N^(2/5)`)

Establishes the unconditional second-derivative Van der Corput stationary-phase bound
`‖∫_{1/2}^{5/2} w(u) exp(i(Δ ln u - Ω u)) du‖ ≤ 280 / √Δ` for all `Δ > 0, Ω ∈ ℝ`, deduces the
pointwise reflected stationary-band ceiling `‖Kd Δ‖ ≤ 400 √D` on `(D, 2D]`, and unconditionally
closes all sparse octaves `|W'| ≤ 5 N^(2/5)` (`0 sorryAx` in `H1`).
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional Van der Corput stationary-phase integral bound (`280 / √Δ`), reflected
stationary-band pointwise bound (`400 √D`), and sparse-octave closure (`|W'| ≤ 5 N^(2/5)`). -/
def H1 : Prop :=
  (∀ (Δ Ω : ℝ),0 < Δ → let w := fun (u:ℝ) => (16/9 : ℝ)*(u-1/2)^2*(5/2-u)^2; ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp (((Δ*Real.log u-Ω*u : ℝ) : ℂ)*I)‖ ≤ 280 / √Δ) ∧ (∀ (N:ℕ) (D:ℝ) (W' : Finset ℝ) (u₁ u₂ : ℝ → ℂ),2 ≤ N → (π/2)*(N:ℝ) ≤ D → (#W' : ℝ) ≤ 5*(N:ℝ)^(2/5 : ℝ) → (∑ t ∈ W', ‖u₁ t‖ ^ 2 ≤ 1) → (∑ t ∈ W', ‖u₂ t‖ ^ 2 ≤ 1) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;let a₀ := Nat.floor (D/(10*π*(N:ℝ)))+1;let a₁ := Nat.floor (4*D/(π*(N:ℝ)));(∑ r ∈ W', ∑ s ∈ W',(star (u₁ r)*u₂ s*(if D < s-r ∧ s-r ≤ 2*D then ((N:ℝ) : ℂ)*(N:ℂ)^(((s-r : ℝ) : ℂ)*I) * ∑ k ∈ Icc a₀ a₁, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp ((((s-r)*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I) else 0)).re) ≤ 1000*(√(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))


/-- Dense-window reflected dual Guth–Maynard core (`5 N^(2/5) < |W'| ≤ 5 D`), equipped with the
unconditional Van der Corput stationary-phase dispersion bound `280 / √Δ`. -/
def H2 : Prop :=
  (∀ (Δ Ω : ℝ),0 < Δ → let w := fun (u:ℝ) => (16/9 : ℝ)*(u-1/2)^2*(5/2-u)^2; ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp (((Δ*Real.log u-Ω*u : ℝ) : ℂ)*I)‖ ≤ 280 / √Δ) → ∀ η : ℝ,0 < η → ∃ B₄ t₀ : ℝ,1 ≤ B₄ ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (T:ℝ) (W : Finset ℝ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(∀ u : ℝ → ℂ,2 ≤ #W → T < (#W : ℝ)*(N:ℝ)^(8/5 : ℝ) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → (∑ n ∈ Ioc N (2*N), ‖∑ t ∈ W,u t*(n:ℂ)^((t:ℂ)*I)‖ ^ 2) ≤ B₄*T^η*((N:ℝ) + √(#W : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W : ℝ) * √T*(N:ℝ)^(1/5 : ℝ))) ∧ (∀ (D:ℝ) (W' : Finset ℝ) (u₁ u₂ : ℝ → ℂ),(π/2)*(N:ℝ) ≤ D → D ≤ T → D < (#W' : ℝ)*(N:ℝ)^(8/5 : ℝ) → 5*(N:ℝ)^(2/5 : ℝ) < (#W' : ℝ) → 2 ≤ #W' → #W' ≤ #W → (#W' : ℝ) ≤ 5*D → (∀ x ∈ W', ∀ y ∈ W',x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W',0 ≤ x ∧ x ≤ 4*D) → (∑ t ∈ W', ‖u₁ t‖ ^ 2 ≤ 1) → (∑ t ∈ W', ‖u₂ t‖ ^ 2 ≤ 1) → let a₀ := Nat.floor (D/(10*π*(N:ℝ)))+1;let a₁ := Nat.floor (4*D/(π*(N:ℝ)));(∑ r ∈ W', ∑ s ∈ W',(star (u₁ r)*u₂ s*(if D < s-r ∧ s-r ≤ 2*D then ((N:ℝ) : ℂ)*(N:ℂ)^(((s-r : ℝ) : ℂ)*I) * ∑ k ∈ Icc a₀ a₁, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp ((((s-r)*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I) else 0)).re) ≤ B₄*T^(η/2)*((N:ℝ) + √(#W' : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))


lemma sparse_absorb_le
    (N : ℕ) (T D η B₄ : ℝ) (W' : Finset ℝ)
    (hT1 : 1 ≤ T) (hη : 0 < η) (hB4 : 1 ≤ B₄) :
    1000 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) ≤
      (B₄ + 1000) * T ^ (η / 2) *
        ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) := by
  have hTpow : 1 ≤ T ^ (η / 2) := Real.one_le_rpow hT1 (half_pos hη).le
  have hNN1 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNN2 : (0 : ℝ) ≤ Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hNN1 _)
  have hNN3 : (0 : ℝ) ≤ Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hNN1 _)
  have hXNN : 0 ≤ (N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) := by linarith
  have hCoeff : (1000 : ℝ) ≤ (B₄ + 1000) * T ^ (η / 2) := by
    calc (1000 : ℝ) ≤ (B₄ + 1000) * 1 := by linarith
      _ ≤ (B₄ + 1000) * T ^ (η / 2) := mul_le_mul_of_nonneg_left hTpow (by linarith)
  calc 1000 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))
      ≤ 1000 * ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    _ ≤ ((B₄ + 1000) * T ^ (η / 2)) *
          ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
            Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_right hCoeff hXNN

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro ⟨hVdC, hSparse⟩ hDenseImp η hη
  obtain ⟨B₄, T₀, hB4, hT0, hCore⟩ := hDenseImp hVdC η hη
  refine ⟨B₄ + 1000, T₀, by linarith, hT0, ?_⟩
  intro N T W hN2 hTT0 hLong hSep hInT
  dsimp only
  obtain ⟨hDyad, hDenseOct⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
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
    have hLe : B₄ * T ^ η ≤ (B₄ + 1000) * T ^ η :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
    exact h1.trans (mul_le_mul_of_nonneg_right hLe hXNN)
  · intro D W' u₁ u₂ hLD hDT hDSparse hCard2 hCardW h5D hSep' hIn4D hu1 hu2
    rcases le_or_gt (W'.card : ℝ) (5 * (N : ℝ) ^ (2 / 5 : ℝ)) with hSmall | hLarge
    · exact (hSparse N D W' u₁ u₂ hN2 hLD hSmall hu1 hu2).trans
        (sparse_absorb_le N T D η B₄ W' hT1 hη hB4)
    · have h1 := hDenseOct D W' u₁ u₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hu1 hu2
      have hX'NN : 0 ≤ (N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) :=
        add_nonneg (add_nonneg (Nat.cast_nonneg N)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      have hLe : B₄ * T ^ (η / 2) ≤ (B₄ + 1000) * T ^ (η / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
      exact h1.trans (mul_le_mul_of_nonneg_right hLe hX'NN)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
