import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 7: `TT*` Hollow-Gram Operator Duality in the Compressed Regime

Eliminates the quadratic hollow-Gram operator hypothesis `∑_{t ∈ W} ‖h(t)‖² ≤ C_op N²` in
`DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` by
reducing it via exact `TT*` Parseval duality (`H1`, `0 sorryAx`) to the linear dyadic
Montgomery–Vaughan `L²` mean-value estimate on `Ioc N (2 * N)`:
1. **`H1` (`0 sorryAx`):** Proves that whenever `∑_{t ∈ W} ‖∑_{n ∈ I} a_n n^{-it}‖² ≤ K_MV ∑_{n ∈ I} ‖a_n‖²`
   holds on `I = Ioc N (2 * N)` (`0 ≤ K_MV`), the hollow-Gram image `h(t₁) = ∑_{t₂ ∈ W} H(t₁, t₂) u(t₂)`
   of any unit vector `∑_{t ∈ W} ‖u(t)‖² = 1` satisfies
   `∑_{t₁ ∈ W} ‖h(t₁)‖² ≤ 2 * K_MV ^ 2 + 2 * N ^ 2`.
2. **`H2`:** Retains only the linear dyadic `L²` mean-value bound (`T ≤ (π / 2) N`), the
   sub-Nyquist envelope bound, and the strictly long-time (`(π / 2) N < T`) Guth–Maynard core.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Abstract `TT*` hollow-Gram operator norm bound from linear `L²` mean-value control. -/
def H1 : Prop :=
  ∀ (N:ℕ) (K_MV : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),0 < N → 0 ≤ K_MV → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → (∀ a : ℕ → ℂ,(∑ t ∈ W, ‖∑ n ∈ Ioc N (2*N),a n*(n:ℂ)^(-((t:ℂ)*I))‖ ^ 2) ≤ K_MV * ∑ n ∈ Ioc N (2*N), ‖a n‖ ^ 2) → let S := Ioc N (2*N);let H := fun (r s : ℝ) => if r = s then 0 else ∑ n ∈ S,(n:ℂ)^(((s-r : ℝ) : ℂ)*I);let h := fun (r:ℝ) => ∑ s ∈ W,H r s*u s; ∑ r ∈ W, ‖h r‖ ^ 2 ≤ 2*K_MV^2+2*(N:ℝ)^2


/-- Sub-Nyquist kernel bound, linear dyadic Montgomery–Vaughan `L²` bound on `T ≤ (π / 2) N`,
and strictly long-time (`(π / 2) N < T`) Guth–Maynard core. -/
def H2 : Prop :=
  (∃ c₀ : ℝ,0 < c₀ ∧ ∀ (N:ℕ) (r s : ℝ),2 ≤ N → r ≠ s → |s-r| ≤ (π/2)*(N:ℝ) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2; ‖∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I)‖ ≤ (c₀*(N:ℝ))/(s-r)^2) ∧ (∃ C_MV : ℝ,0 < C_MV ∧ ∀ (N:ℕ) (T:ℝ) (W : Finset ℝ) (a : ℕ → ℂ),2 ≤ N → 1 ≤ T → T ≤ (π/2)*(N:ℝ) → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∑ t ∈ W, ‖∑ n ∈ Ioc N (2*N),a n*(n:ℂ)^(-((t:ℂ)*I))‖ ^ 2) ≤ (C_MV*(N:ℝ)) * ∑ n ∈ Ioc N (2*N), ‖a n‖ ^ 2) ∧ (∀ cd : ℝ,0 < cd → ∀ ε : ℝ,0 < ε → ∃ C t₀ : ℝ,0 < C ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (V T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → 0 < V → 2*(N:ℝ)^(7/5 : ℝ) < V^2 → V ≤ (N:ℝ) → 2*(N:ℝ)^2 < (#W : ℝ)*V^2 → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → let S := Ioc N (2*N);let H := fun (r s : ℝ) => if r = s then 0 else ∑ n ∈ S,(n:ℂ)^(((s-r : ℝ) : ℂ)*I);let h := fun (r:ℝ) => ∑ s ∈ W,H r s*u s;let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(#W : ℝ)^3*V^6/(4*(N:ℝ)^3) ≤ cd*(N:ℝ)*(∑ r ∈ W, ‖h r‖ ^ 2) + ∑ r ∈ W, ∑ s ∈ W,(star (h r)*h s*(if (π/2)*(N:ℝ) < |s-r| then ∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I) else 0)).re → (#W : ℝ) ≤ C*T ^ ε * ((N:ℝ)^2*V^(-2:ℝ)+(N:ℝ)^(18/5 : ℝ)*V^(-4:ℝ)+T*(N:ℝ)^(12/5 : ℝ)*V^(-4:ℝ)))


theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hDual ⟨hNS, ⟨C_MV, hCMV, hLinMV⟩, hLong⟩
  refine ⟨hNS, ⟨2 * C_MV ^ (2 : ℕ) + 2, by positivity, ?_⟩, hLong⟩
  intro N T W u hN2 hT1 hComp hSep hBase huNorm
  have hNPos : 0 < N := by omega
  have hNPosR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNPos
  have hApp := hDual N (C_MV * (N : ℝ)) W u hNPos (by positivity) huNorm
    (fun a => hLinMV N T W a hN2 hT1 hComp hSep hBase)
  dsimp only at hApp ⊢
  calc
    (∑ t₁ ∈ W,
        ‖∑ t₂ ∈ W,
          (if t₁ = t₂ then 0 else
            ∑ n ∈ Finset.Ioc N (2 * N),
              (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) * u t₂‖ ^ 2)
      ≤ 2 * (C_MV * (N : ℝ)) ^ (2 : ℕ) + 2 * (N : ℝ) ^ (2 : ℕ) := hApp
    _ = (2 * C_MV ^ (2 : ℕ) + 2) * (N : ℝ) ^ (2 : ℕ) := by ring

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
