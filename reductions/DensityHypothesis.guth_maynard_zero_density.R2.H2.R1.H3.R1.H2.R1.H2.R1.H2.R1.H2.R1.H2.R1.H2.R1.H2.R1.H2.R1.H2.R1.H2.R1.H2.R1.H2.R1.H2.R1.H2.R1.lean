import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 15: Discrete Log-Step & Unit-Circle Second-Difference Package

Establishes the phase-regularity package (`H1`) bounding first and second differences of the
reciprocal chord `q_k = ((n_{k+1} / n_k)^{iΔ} - 1)⁻¹`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Discrete logarithmic 1st/2nd difference bounds and unit-circle exponential 1st/2nd difference
estimates. -/
def H1 : Prop :=
  (∀ (N n : ℕ),1 ≤ N → N ≤ 2*n → |Real.log (↑(n+2) / ↑(n+1) : ℝ)-Real.log (↑(n+1)/(n:ℝ))| ≤ 4/(N:ℝ)^2 ∧ |Real.log (↑(n+3) / ↑(n+2) : ℝ)-2*Real.log (↑(n+2) / ↑(n+1) : ℝ)+Real.log (↑(n+1)/(n:ℝ))| ≤ 16/(N:ℝ)^3) ∧ (∀ α : ℝ, ‖exp ((α : ℂ)*I)-1‖ ≤ |α|) ∧ (∀ α β : ℝ, ‖(exp ((α : ℂ)*I)-1)+(exp (((-β : ℝ) : ℂ)*I)-1)‖ ≤ α ^ 2 + β ^ 2 + |α - β|)


/-- Remaining obligations with the Jordan chord lower bound, instantiated quartic pincher, and
phase-regularity package supplied directly to `C_med`, plus the strictly long-time core. -/
def H2 : Prop :=
  let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;((∀ (N n : ℕ) (Δ : ℝ),2 ≤ N → N/2 < n → n+1 ≤ 3*N → |Δ| ≤ (π/2)*(N:ℝ) → (2/(3*π))*(|Δ| / (N:ℝ)) ≤ ‖((n+1 : ℕ) : ℂ)^((Δ : ℂ)*I)-(n:ℂ)^((Δ : ℂ)*I)‖) → (∀ (N:ℕ) (z q : ℕ → ℂ) (p₀ p₁ p₂ : ℝ),2 ≤ N → 0 ≤ p₀ → 0 ≤ p₁ → 0 ≤ p₂ → let M := (5*N)/2-N/2;(∀ k ≤ M, ‖z k‖ ≤ 1) → (∀ k < M,z k = q k*(z (k+1)-z k)) → (∀ k < M, ‖q k‖ ≤ p₀) → (∀ k < M-1, ‖q (k+1)-q k‖ ≤ p₁) → (∀ k < M-2, ‖q (k+2)-2*q (k+1)+q k‖ ≤ p₂) → M ≤ 3*N ∧ (∀ f : ℕ → ℂ,(∑ n ∈ Ioc (N/2) ((5*N)/2),f n) = ∑ k ∈ range M,f (N/2+1+k)) ∧ ‖∑ k ∈ range M,((w (↑(N/2+1+k)/(N:ℝ)) : ℝ) : ℂ)*z k‖ ≤ 2*(8/(N:ℝ)^2)*p₀+2*((8/(N:ℝ))*p₀+2*p₁)*p₀+((M-2 : ℕ) : ℝ)*(((16/(N:ℝ)^2)*p₀+2*(8/(N:ℝ))*p₁+2*p₂)*p₀+((8/(N:ℝ))*p₀+2*p₁)*p₁)) → ((∀ (N n : ℕ),1 ≤ N → N ≤ 2*n → |Real.log (↑(n+2) / ↑(n+1) : ℝ)-Real.log (↑(n+1)/(n:ℝ))| ≤ 4/(N:ℝ)^2 ∧ |Real.log (↑(n+3) / ↑(n+2) : ℝ)-2*Real.log (↑(n+2) / ↑(n+1) : ℝ)+Real.log (↑(n+1)/(n:ℝ))| ≤ 16/(N:ℝ)^3) ∧ (∀ α : ℝ, ‖exp ((α : ℂ)*I)-1‖ ≤ |α|) ∧ (∀ α β : ℝ, ‖(exp ((α : ℂ)*I)-1)+(exp (((-β : ℝ) : ℂ)*I)-1)‖ ≤ α ^ 2 + β ^ 2 + |α - β|)) → ∃ c₁ : ℝ,0 < c₁ ∧ ∀ (N:ℕ) (Δ : ℝ),2 ≤ N → 2 < |Δ| → |Δ| ≤ (π/2)*(N:ℝ) → ‖∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^((Δ : ℂ)*I)‖ ≤ (c₁*(N:ℝ))/Δ^2) ∧ (∀ cd : ℝ,0 < cd → ∀ ε : ℝ,0 < ε → ∃ C t₀ : ℝ,0 < C ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (V T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → 0 < V → 2*(N:ℝ)^(7/5 : ℝ) < V^2 → V ≤ (N:ℝ) → 2*(N:ℝ)^2 < (#W : ℝ)*V^2 → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → let S := Ioc N (2*N);let H := fun (r s : ℝ) => if r = s then 0 else ∑ n ∈ S,(n:ℂ)^(((s-r : ℝ) : ℂ)*I);let h := fun (r:ℝ) => ∑ s ∈ W,H r s*u s;(#W : ℝ)^3*V^6/(4*(N:ℝ)^3) ≤ cd*(N:ℝ)*(∑ r ∈ W, ‖h r‖ ^ 2) + ∑ r ∈ W, ∑ s ∈ W,(star (h r)*h s*(if (π/2)*(N:ℝ) < |s-r| then ∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I) else 0)).re → (#W : ℝ) ≤ C*T ^ ε * ((N:ℝ)^2*V^(-2:ℝ)+(N:ℝ)^(18/5 : ℝ)*V^(-4:ℝ)+T*(N:ℝ)^(12/5 : ℝ)*V^(-4:ℝ)))

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hPhasePkg ⟨hMedImp, hLong⟩
  exact ⟨fun hJordan hEnvPincher => hMedImp hJordan hEnvPincher hPhasePkg, hLong⟩

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
