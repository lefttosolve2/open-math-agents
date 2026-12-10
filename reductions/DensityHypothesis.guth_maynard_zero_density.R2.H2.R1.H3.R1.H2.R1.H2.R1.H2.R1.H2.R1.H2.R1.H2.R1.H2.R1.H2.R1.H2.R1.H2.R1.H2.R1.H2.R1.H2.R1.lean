import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 14: Quartic Envelope Boundary & Finite-Difference Instantiation

Establishes the discrete quartic envelope finite-difference package (`H1`) on `range M`
(`M = (5 * N) / 2 - N / 2`, `2 ≤ N`) and actively instantiates Layer 13's two-level discrete
oscillatory summation-by-parts inequality with `(E_W, B_W, D₁W, D₂W) = (8/N², 2, 8/N, 16/N²)`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Complete discrete regularity and boundary package for the quartic envelope `w(n / N)` on
`Ioc (N / 2) ((5 * N) / 2)` (`2 ≤ N`). -/
def H1 : Prop :=
  ∀ N : ℕ,2 ≤ N → let M := (5*N)/2-N/2;let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;let W := fun (k:ℕ) => ((w (↑(N/2+1+k)/(N:ℝ)) : ℝ) : ℂ);2 ≤ M ∧ M ≤ 3*N ∧ (∀ f : ℕ → ℂ,(∑ n ∈ Ioc (N/2) ((5*N)/2),f n) = ∑ k ∈ range M,f (N/2+1+k)) ∧ ‖W 0‖ ≤ 8/(N:ℝ)^2 ∧ ‖W (M-1)‖ ≤ 8/(N:ℝ)^2 ∧ (∀ k < M, ‖W k‖ ≤ 2) ∧ (∀ k < M-1, ‖W (k+1)-W k‖ ≤ 8/(N:ℝ)) ∧ (∀ k < M-2, ‖W (k+2)-2*W (k+1)+W k‖ ≤ 16/(N:ℝ)^2)


/-- Medium-shift (`2 < |Δ| ≤ (π / 2) N`) kernel bound equipped with the instantiated quartic
two-level oscillatory pincher, plus the strictly long-time (`(π / 2) N < T`) Guth–Maynard core. -/
def H2 : Prop :=
  let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;((∀ (N n : ℕ) (Δ : ℝ),2 ≤ N → N/2 < n → n+1 ≤ 3*N → |Δ| ≤ (π/2)*(N:ℝ) → (2/(3*π))*(|Δ| / (N:ℝ)) ≤ ‖((n+1 : ℕ) : ℂ)^((Δ : ℂ)*I)-(n:ℂ)^((Δ : ℂ)*I)‖) → (∀ (N:ℕ) (z q : ℕ → ℂ) (p₀ p₁ p₂ : ℝ),2 ≤ N → 0 ≤ p₀ → 0 ≤ p₁ → 0 ≤ p₂ → let M := (5*N)/2-N/2;(∀ k ≤ M, ‖z k‖ ≤ 1) → (∀ k < M,z k = q k*(z (k+1)-z k)) → (∀ k < M, ‖q k‖ ≤ p₀) → (∀ k < M-1, ‖q (k+1)-q k‖ ≤ p₁) → (∀ k < M-2, ‖q (k+2)-2*q (k+1)+q k‖ ≤ p₂) → M ≤ 3*N ∧ (∀ f : ℕ → ℂ,(∑ n ∈ Ioc (N/2) ((5*N)/2),f n) = ∑ k ∈ range M,f (N/2+1+k)) ∧ ‖∑ k ∈ range M,((w (↑(N/2+1+k)/(N:ℝ)) : ℝ) : ℂ)*z k‖ ≤ 2*(8/(N:ℝ)^2)*p₀+2*((8/(N:ℝ))*p₀+2*p₁)*p₀+((M-2 : ℕ) : ℝ)*(((16/(N:ℝ)^2)*p₀+2*(8/(N:ℝ))*p₁+2*p₂)*p₀+((8/(N:ℝ))*p₀+2*p₁)*p₁)) → ∃ c₁ : ℝ,0 < c₁ ∧ ∀ (N:ℕ) (Δ : ℝ),2 ≤ N → 2 < |Δ| → |Δ| ≤ (π/2)*(N:ℝ) → ‖∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^((Δ : ℂ)*I)‖ ≤ (c₁*(N:ℝ))/Δ^2) ∧ (∀ cd : ℝ,0 < cd → ∀ ε : ℝ,0 < ε → ∃ C t₀ : ℝ,0 < C ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (V T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → 0 < V → 2*(N:ℝ)^(7/5 : ℝ) < V^2 → V ≤ (N:ℝ) → 2*(N:ℝ)^2 < (#W : ℝ)*V^2 → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → let S := Ioc N (2*N);let H := fun (r s : ℝ) => if r = s then 0 else ∑ n ∈ S,(n:ℂ)^(((s-r : ℝ) : ℂ)*I);let h := fun (r:ℝ) => ∑ s ∈ W,H r s*u s;(#W : ℝ)^3*V^6/(4*(N:ℝ)^3) ≤ cd*(N:ℝ)*(∑ r ∈ W, ‖h r‖ ^ 2) + ∑ r ∈ W, ∑ s ∈ W,(star (h r)*h s*(if (π/2)*(N:ℝ) < |s-r| then ∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I) else 0)).re → (#W : ℝ) ≤ C*T ^ ε * ((N:ℝ)^2*V^(-2:ℝ)+(N:ℝ)^(18/5 : ℝ)*V^(-4:ℝ)+T*(N:ℝ)^(12/5 : ℝ)*V^(-4:ℝ)))

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hEnv ⟨hMedImp, hLong⟩
  refine ⟨fun hJordan hOscIBP => hMedImp hJordan ?_, hLong⟩
  intro N z q p₀ p₁ p₂ hN2 hp0 hp1 hp2 M hzNorm hzRec hqB hqD1 hqD2
  let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
  obtain ⟨hM2, hM3N, hReindex, hW0, hWM1, hWB, hWD1, hWD2⟩ := hEnv N hN2
  refine ⟨hM3N, hReindex, ?_⟩
  exact hOscIBP M (fun k => ((w (((N / 2 + 1 + k : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ)) z q
    (8 / (N : ℝ) ^ (2 : ℕ)) 2 (8 / (N : ℝ)) (16 / (N : ℝ) ^ (2 : ℕ)) p₀ p₁ p₂
    hM2 (by positivity) (by positivity) (by positivity) (by positivity) hp0 hp1 hp2
    hzNorm hzRec hW0 hWM1 hWB hWD1 hWD2 hqB hqD1 hqD2

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
