import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 12: Small-Shift Closure & Sub-Nyquist Jordan Chord Lower Bound

Splits the sub-Nyquist smooth kernel bound `C_NS` (`0 < |t₂ - t₁| ≤ (π / 2) N`) at `|t₂ - t₁| ≤ 2`
and establishes the uniform non-vanishing discrete phase-difference lower bound across all of
`Ioc (N / 2) ((5 * N + 2) / 2)` (`H1`):
1. **Small-Shift Closure (`|Δ| ≤ 2`)**: `‖∑_{n ∈ Ioc (N / 2) ((5 * N) / 2)} w(n / N) n^{iΔ}‖ ≤ 24 N / Δ²`.
2. **Sub-Nyquist Jordan Chord Bound (`|Δ| ≤ (π / 2) N`)**: for every `n` with `N / 2 < n` and
   `n + 1 ≤ 3 * N`, `|Δ * ln((n + 1) / n)| ≤ π` and
   `(2 / (3 * π)) * (|Δ| / N) ≤ ‖(n + 1)^{iΔ} - n^{iΔ}‖`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Small-shift (`|Δ| ≤ 2`) kernel closure and uniform Jordan chord lower bound on
`(n + 1)^{iΔ} - n^{iΔ}` throughout the sub-Nyquist window `|Δ| ≤ (π / 2) N`. -/
def H1 : Prop :=
  (∀ (N:ℕ) (Δ : ℝ),2 ≤ N → Δ ≠ 0 → |Δ| ≤ 2 → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2; ‖∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^((Δ : ℂ)*I)‖ ≤ (24*(N:ℝ))/Δ^2) ∧ (∀ (N n : ℕ) (Δ : ℝ),2 ≤ N → N/2 < n → n+1 ≤ 3*N → |Δ| ≤ (π/2)*(N:ℝ) → (2/(3*π))*(|Δ| / (N:ℝ)) ≤ ‖((n+1 : ℕ) : ℂ)^((Δ : ℂ)*I)-(n:ℂ)^((Δ : ℂ)*I)‖)


/-- Medium-shift (`2 < |Δ| ≤ (π / 2) N`) sub-Nyquist kernel bound equipped with the Jordan chord
lower bound, together with the strictly long-time (`(π / 2) N < T`) Guth–Maynard core. -/
def H2 : Prop :=
  ((∀ (N n : ℕ) (Δ : ℝ),2 ≤ N → N/2 < n → n+1 ≤ 3*N → |Δ| ≤ (π/2)*(N:ℝ) → (2/(3*π))*(|Δ| / (N:ℝ)) ≤ ‖((n+1 : ℕ) : ℂ)^((Δ : ℂ)*I)-(n:ℂ)^((Δ : ℂ)*I)‖) → ∃ c₁ : ℝ,0 < c₁ ∧ ∀ (N:ℕ) (Δ : ℝ),2 ≤ N → 2 < |Δ| → |Δ| ≤ (π/2)*(N:ℝ) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2; ‖∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^((Δ : ℂ)*I)‖ ≤ (c₁*(N:ℝ))/Δ^2) ∧ (∀ cd : ℝ,0 < cd → ∀ ε : ℝ,0 < ε → ∃ C t₀ : ℝ,0 < C ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (V T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → 0 < V → 2*(N:ℝ)^(7/5 : ℝ) < V^2 → V ≤ (N:ℝ) → 2*(N:ℝ)^2 < (#W : ℝ)*V^2 → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → let S := Ioc N (2*N);let H := fun (r s : ℝ) => if r = s then 0 else ∑ n ∈ S,(n:ℂ)^(((s-r : ℝ) : ℂ)*I);let h := fun (r:ℝ) => ∑ s ∈ W,H r s*u s;let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(#W : ℝ)^3*V^6/(4*(N:ℝ)^3) ≤ cd*(N:ℝ)*(∑ r ∈ W, ‖h r‖ ^ 2) + ∑ r ∈ W, ∑ s ∈ W,(star (h r)*h s*(if (π/2)*(N:ℝ) < |s-r| then ∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I) else 0)).re → (#W : ℝ) ≤ C*T ^ ε * ((N:ℝ)^2*V^(-2:ℝ)+(N:ℝ)^(18/5 : ℝ)*V^(-4:ℝ)+T*(N:ℝ)^(12/5 : ℝ)*V^(-4:ℝ)))


theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro ⟨hSmall, hJordan⟩ ⟨hMedImp, hLong⟩
  obtain ⟨C_med, hCmedPos, hMed⟩ := hMedImp hJordan
  refine ⟨⟨max 24 C_med, by positivity, ?_⟩, hLong⟩
  intro N t₁ t₂ hN2 hNe hSubNyq
  have hΔNe : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hNe.symm
  have hNPos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hSqPos : 0 < (t₂ - t₁) ^ (2 : ℕ) := sq_pos_of_ne_zero hΔNe
  rcases le_or_gt |t₂ - t₁| 2 with hLe2 | hGt2
  · have hb := hSmall N (t₂ - t₁) hN2 hΔNe hLe2
    have hMax : (24 : ℝ) * (N : ℝ) ≤ max 24 C_med * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left 24 C_med) hNPos
    exact hb.trans (div_le_div_of_nonneg_right hMax hSqPos.le)
  · have hb := hMed N (t₂ - t₁) hN2 hGt2 hSubNyq
    have hMax : C_med * (N : ℝ) ≤ max 24 C_med * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right 24 C_med) hNPos
    exact hb.trans (div_le_div_of_nonneg_right hMax hSqPos.le)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
