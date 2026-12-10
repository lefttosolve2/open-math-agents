import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 13: Two-Level Discrete Oscillatory Summation-by-Parts Pincher

Establishes the general two-level discrete oscillatory summation-by-parts ("pincher-in-pincher")
inequality (`H1`): whenever a unit-bounded sequence `z : ℕ → ℂ` (`‖z k‖ ≤ 1`) satisfies the
integrating-factor identity `z k = q k * (z (k + 1) - z k)` on `range M` (`2 ≤ M`), two nested
applications of discrete summation by parts combined with the exact discrete second Leibniz rule
`Δ²(W q)_k = (Δ²W_k) q_{k+2} + 2 (ΔW_k) (Δq_{k+1}) + W_k (Δ²q_k)` bound `‖∑_{k < M} W_k z_k‖`
purely in terms of the boundary values and first/second finite differences of `W` and `q`.

This reduces `C_med` in `H2` to elementary finite-difference bounds on the quartic polynomial
`w(x) = (16 / 9) (x - 1 / 2)² (5 / 2 - x)²` and the reciprocal chord `q_k = ((n_{k+1}/n_k)^{iΔ} - 1)⁻¹`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Universal Two-Level Discrete Oscillatory Pincher Inequality on `range M` (`2 ≤ M`). -/
def H1 : Prop :=
  ∀ (M:ℕ) (W z q : ℕ → ℂ) (e b d₁ d₂ p₀ p₁ p₂ : ℝ),2 ≤ M → 0 ≤ e → 0 ≤ b → 0 ≤ d₁ → 0 ≤ d₂ → 0 ≤ p₀ → 0 ≤ p₁ → 0 ≤ p₂ → (∀ k ≤ M, ‖z k‖ ≤ 1) → (∀ k < M,z k = q k*(z (k+1)-z k)) → ‖W 0‖ ≤ e → ‖W (M-1)‖ ≤ e → (∀ k < M, ‖W k‖ ≤ b) → (∀ k < M-1, ‖W (k+1)-W k‖ ≤ d₁) → (∀ k < M-2, ‖W (k+2)-2*W (k+1)+W k‖ ≤ d₂) → (∀ k < M, ‖q k‖ ≤ p₀) → (∀ k < M-1, ‖q (k+1)-q k‖ ≤ p₁) → (∀ k < M-2, ‖q (k+2)-2*q (k+1)+q k‖ ≤ p₂) → ‖∑ k ∈ range M,W k*z k‖ ≤ 2*e*p₀+2*(d₁*p₀+b*p₁)*p₀+((M-2 : ℕ) : ℝ)*((d₂*p₀+2*d₁*p₁+b*p₂)*p₀+(d₁*p₀+b*p₁)*p₁)


/-- Medium-shift (`2 < |Δ| ≤ (π / 2) N`) finite-difference verification equipped with both the
Jordan chord lower bound (`Layer 12`) and the two-level oscillatory pincher (`Layer 13`), plus
the strictly long-time (`(π / 2) N < T`) Guth–Maynard core. -/
def H2 : Prop :=
  ((∀ (N n : ℕ) (Δ : ℝ),2 ≤ N → N/2 < n → n+1 ≤ 3*N → |Δ| ≤ (π/2)*(N:ℝ) → (2/(3*π))*(|Δ| / (N:ℝ)) ≤ ‖((n+1 : ℕ) : ℂ)^((Δ : ℂ)*I)-(n:ℂ)^((Δ : ℂ)*I)‖) → (∀ (M:ℕ) (W z q : ℕ → ℂ) (e b d₁ d₂ p₀ p₁ p₂ : ℝ),2 ≤ M → 0 ≤ e → 0 ≤ b → 0 ≤ d₁ → 0 ≤ d₂ → 0 ≤ p₀ → 0 ≤ p₁ → 0 ≤ p₂ → (∀ k ≤ M, ‖z k‖ ≤ 1) → (∀ k < M,z k = q k*(z (k+1)-z k)) → ‖W 0‖ ≤ e → ‖W (M-1)‖ ≤ e → (∀ k < M, ‖W k‖ ≤ b) → (∀ k < M-1, ‖W (k+1)-W k‖ ≤ d₁) → (∀ k < M-2, ‖W (k+2)-2*W (k+1)+W k‖ ≤ d₂) → (∀ k < M, ‖q k‖ ≤ p₀) → (∀ k < M-1, ‖q (k+1)-q k‖ ≤ p₁) → (∀ k < M-2, ‖q (k+2)-2*q (k+1)+q k‖ ≤ p₂) → ‖∑ k ∈ range M,W k*z k‖ ≤ 2*e*p₀+2*(d₁*p₀+b*p₁)*p₀+((M-2 : ℕ) : ℝ)*((d₂*p₀+2*d₁*p₁+b*p₂)*p₀+(d₁*p₀+b*p₁)*p₁)) → ∃ c₁ : ℝ,0 < c₁ ∧ ∀ (N:ℕ) (Δ : ℝ),2 ≤ N → 2 < |Δ| → |Δ| ≤ (π/2)*(N:ℝ) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2; ‖∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^((Δ : ℂ)*I)‖ ≤ (c₁*(N:ℝ))/Δ^2) ∧ (∀ cd : ℝ,0 < cd → ∀ ε : ℝ,0 < ε → ∃ C t₀ : ℝ,0 < C ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (V T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → 0 < V → 2*(N:ℝ)^(7/5 : ℝ) < V^2 → V ≤ (N:ℝ) → 2*(N:ℝ)^2 < (#W : ℝ)*V^2 → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → let S := Ioc N (2*N);let H := fun (r s : ℝ) => if r = s then 0 else ∑ n ∈ S,(n:ℂ)^(((s-r : ℝ) : ℂ)*I);let h := fun (r:ℝ) => ∑ s ∈ W,H r s*u s;let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(#W : ℝ)^3*V^6/(4*(N:ℝ)^3) ≤ cd*(N:ℝ)*(∑ r ∈ W, ‖h r‖ ^ 2) + ∑ r ∈ W, ∑ s ∈ W,(star (h r)*h s*(if (π/2)*(N:ℝ) < |s-r| then ∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I) else 0)).re → (#W : ℝ) ≤ C*T ^ ε * ((N:ℝ)^2*V^(-2:ℝ)+(N:ℝ)^(18/5 : ℝ)*V^(-4:ℝ)+T*(N:ℝ)^(12/5 : ℝ)*V^(-4:ℝ)))


theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hOscIBP ⟨hMedImp, hLong⟩
  exact ⟨fun hJordan => hMedImp hJordan hOscIBP, hLong⟩

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
