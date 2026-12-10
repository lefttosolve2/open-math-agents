import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 8: Phase-Centered Gallagher–Sobolev Bridge (Zero Log Loss)

Reduces the discrete `1`-separated dyadic Montgomery–Vaughan `L²` inequality (`C_MV` on
`T ≤ (π / 2) N`) in `Layer 7` to the **continuous** `L²` integral on `[-1, T + 1]` without
losing a single logarithm:
1. **`H1`:** By centering the Dirichlet polynomial at frequency `N`,
   `G(u) = (N : ℂ)^{iu} * F(u) = ∑_{n ∈ Ioc N (2 * N)} a_n * (n / N)^{-iu}`, we preserve
   `‖G(u)‖ = ‖F(u)‖` while shrinking every derivative multiplier to
   `0 ≤ ln(n / N) ≤ ln 2 < 1` (`‖a_n * ln(n / N)‖ ≤ ‖a_n‖`). Combining the 1D quadratic
   Gallagher–Sobolev inequality `‖G(t)‖² ≤ ∫_{t - 1/2}^{t + 1/2} (2 ‖G(u)‖² + ‖G'(u)‖²) du`
   with `1`-separated unit-interval packing inside `[-1, T + 1]` yields
   `∑_{t ∈ W} ‖F(t)‖² ≤ 3 * K_cont * ∑_{n ∈ Ioc N (2 * N)} ‖a_n‖²`.
2. **`H2`:** Isolates the continuous `L²` integral bound on `[-1, T + 1]`, the sub-Nyquist
   envelope bound, and the strictly long-time (`(π / 2) N < T`) Guth–Maynard core.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Phase-centered Gallagher–Sobolev discrete-to-continuous `L²` transfer on `Ioc N (2 * N)`
with zero logarithmic loss (`3 * K_cont`). -/
def H1 : Prop :=
  ∀ (N:ℕ) (T K_cont : ℝ) (W : Finset ℝ),1 ≤ N → 0 ≤ T → 0 ≤ K_cont → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∀ b : ℕ → ℂ,(∫ u in (-1:ℝ)..(T+1), ‖∑ n ∈ Ioc N (2*N),b n*(n:ℂ)^(-((u:ℂ)*I))‖ ^ 2) ≤ K_cont * ∑ n ∈ Ioc N (2*N), ‖b n‖ ^ 2) → ∀ a : ℕ → ℂ,(∑ t ∈ W, ‖∑ n ∈ Ioc N (2*N),a n*(n:ℂ)^(-((t:ℂ)*I))‖ ^ 2) ≤ (3*K_cont) * ∑ n ∈ Ioc N (2*N), ‖a n‖ ^ 2


/-- Sub-Nyquist kernel bound, continuous `L²` mean-value integral on `[-1, T + 1]` (`T ≤ (π / 2) N`),
and strictly long-time (`(π / 2) N < T`) Guth–Maynard core. -/
def H2 : Prop :=
  (∃ c₀ : ℝ,0 < c₀ ∧ ∀ (N:ℕ) (r s : ℝ),2 ≤ N → r ≠ s → |s-r| ≤ (π/2)*(N:ℝ) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2; ‖∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I)‖ ≤ (c₀*(N:ℝ))/(s-r)^2) ∧ (∃ c₃ : ℝ,0 < c₃ ∧ ∀ (N:ℕ) (T:ℝ) (b : ℕ → ℂ),2 ≤ N → 1 ≤ T → T ≤ (π/2)*(N:ℝ) → (∫ u in (-1:ℝ)..(T+1), ‖∑ n ∈ Ioc N (2*N),b n*(n:ℂ)^(-((u:ℂ)*I))‖ ^ 2) ≤ (c₃*(N:ℝ)) * ∑ n ∈ Ioc N (2*N), ‖b n‖ ^ 2) ∧ (∀ cd : ℝ,0 < cd → ∀ ε : ℝ,0 < ε → ∃ C t₀ : ℝ,0 < C ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (V T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → 0 < V → 2*(N:ℝ)^(7/5 : ℝ) < V^2 → V ≤ (N:ℝ) → 2*(N:ℝ)^2 < (#W : ℝ)*V^2 → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → let S := Ioc N (2*N);let H := fun (r s : ℝ) => if r = s then 0 else ∑ n ∈ S,(n:ℂ)^(((s-r : ℝ) : ℂ)*I);let h := fun (r:ℝ) => ∑ s ∈ W,H r s*u s;let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(#W : ℝ)^3*V^6/(4*(N:ℝ)^3) ≤ cd*(N:ℝ)*(∑ r ∈ W, ‖h r‖ ^ 2) + ∑ r ∈ W, ∑ s ∈ W,(star (h r)*h s*(if (π/2)*(N:ℝ) < |s-r| then ∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I) else 0)).re → (#W : ℝ) ≤ C*T ^ ε * ((N:ℝ)^2*V^(-2:ℝ)+(N:ℝ)^(18/5 : ℝ)*V^(-4:ℝ)+T*(N:ℝ)^(12/5 : ℝ)*V^(-4:ℝ)))


theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hSob ⟨hNS, ⟨C_cont, hCcont, hContMV⟩, hLong⟩
  refine ⟨hNS, ⟨3 * C_cont, by positivity, ?_⟩, hLong⟩
  intro N T W a hN2 hT1 hComp hSep hBase
  have hN1 : 1 ≤ N := by omega
  have hT0 : 0 ≤ T := by linarith
  have hNPosR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hApp := hSob N T (C_cont * (N : ℝ)) W hN1 hT0 (by positivity) hSep hBase
    (fun b => hContMV N T b hN2 hT1 hComp) a
  calc
    (∑ t ∈ W,
        ‖∑ n ∈ Finset.Ioc N (2 * N),
          a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2)
      ≤ (3 * (C_cont * (N : ℝ))) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := hApp
    _ = (3 * C_cont * (N : ℝ)) * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2 := by ring

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
