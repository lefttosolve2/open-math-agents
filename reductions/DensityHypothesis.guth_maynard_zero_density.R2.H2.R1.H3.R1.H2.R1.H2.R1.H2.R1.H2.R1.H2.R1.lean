import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 6: Boundary-Free Abel Fragmentation & Compressed-Regime Closure

Advances `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`:
1. **`H1` (`0 sorryAx`):**
   * **Boundary-Free Discrete Abel Summation by Parts:** For any discrete envelope `W : ℕ → ℂ`
     vanishing at endpoints `a ≤ b` (`W a = 0`, `W b = 0`) and any oscillatory partial sums
     `S : ℕ → ℂ`, `∑_{n ∈ Ico a b} W n * (S (n + 1) - S n) = - ∑_{n ∈ Ico a b} (W (n + 1) - W n) * S (n + 1)`.
   * **Unconditional Closure of the Compressed Regime `T ≤ (π / 2) N`:** Whenever `T ≤ (π / 2) N`,
     every super-Nyquist pair `(π / 2) N < |t₂ - t₁|` on `W ⊆ [0, T]` vanishes identically (`= 0`),
     so combining `|W|³ V⁶ / (4 N³) ≤ C_diag N ∑ ‖h‖²` with Montgomery–Vaughan's operator square
     bound `∑_{t ∈ W} ‖h(t)‖² ≤ C_op N²` yields `|W| ≤ (4 C_diag C_op + 1) N² V⁻²` unconditionally!
2. **`H2`:** Isolates the discrete envelope difference bound together with the strictly
   long-time regime `(π / 2) N < T` (`N < (2 / π) T`).
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Boundary-free discrete Abel summation by parts + unconditional cubic closure of the
compressed high-frequency regime `T ≤ (π / 2) N`. -/
def H1 : Prop :=
  (∀ (a b : ℕ) (W S : ℕ → ℂ),a ≤ b → W a = 0 → W b = 0 → (∑ n ∈ Finset.Ico a b,W n*(S (n+1)-S n)) = - ∑ n ∈ Finset.Ico a b,(W (n+1)-W n)*S (n+1)) ∧ (∀ (N:ℕ) (V T cd C_op : ℝ) (W : Finset ℝ) (h : ℝ → ℂ) (K_sm : ℝ → ℝ → ℂ),0 < N → 0 < V → 0 < cd → 0 < C_op → T ≤ (π/2)*(N:ℝ) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∑ r ∈ W, ‖h r‖ ^ 2 ≤ C_op*(N:ℝ)^2) → (#W : ℝ)^3*V^6/(4*(N:ℝ)^3) ≤ cd*(N:ℝ)*(∑ r ∈ W, ‖h r‖ ^ 2) + ∑ r ∈ W, ∑ s ∈ W,(star (h r)*h s*(if (π/2)*(N:ℝ) < |s-r| then K_sm r s else 0)).re → (#W : ℝ) ≤ (4*cd*C_op+1)*(N:ℝ)^2*V^(-2:ℝ))


/-- Sub-Nyquist discrete non-stationary kernel bound, operator `L²` bound in the compressed
regime `T ≤ (π / 2) N`, and strictly long-time (`(π / 2) N < T`) Guth–Maynard core. -/
def H2 : Prop :=
  (∃ c₀ : ℝ,0 < c₀ ∧ ∀ (N:ℕ) (r s : ℝ),2 ≤ N → r ≠ s → |s-r| ≤ (π/2)*(N:ℝ) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2; ‖∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I)‖ ≤ (c₀*(N:ℝ))/(s-r)^2) ∧ (∃ C_op : ℝ,0 < C_op ∧ ∀ (N:ℕ) (T:ℝ) (W : Finset ℝ) (u : ℝ → ℂ),2 ≤ N → 1 ≤ T → T ≤ (π/2)*(N:ℝ) → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → let S := Ioc N (2*N);let H := fun (r s : ℝ) => if r = s then 0 else ∑ n ∈ S,(n:ℂ)^(((s-r : ℝ) : ℂ)*I);let h := fun (r:ℝ) => ∑ s ∈ W,H r s*u s; ∑ r ∈ W, ‖h r‖ ^ 2 ≤ C_op*(N:ℝ)^2) ∧ (∀ cd : ℝ,0 < cd → ∀ ε : ℝ,0 < ε → ∃ C t₀ : ℝ,0 < C ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (V T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → 0 < V → 2*(N:ℝ)^(7/5 : ℝ) < V^2 → V ≤ (N:ℝ) → 2*(N:ℝ)^2 < (#W : ℝ)*V^2 → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → let S := Ioc N (2*N);let H := fun (r s : ℝ) => if r = s then 0 else ∑ n ∈ S,(n:ℂ)^(((s-r : ℝ) : ℂ)*I);let h := fun (r:ℝ) => ∑ s ∈ W,H r s*u s;let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(#W : ℝ)^3*V^6/(4*(N:ℝ)^3) ≤ cd*(N:ℝ)*(∑ r ∈ W, ‖h r‖ ^ 2) + ∑ r ∈ W, ∑ s ∈ W,(star (h r)*h s*(if (π/2)*(N:ℝ) < |s-r| then ∑ n ∈ Ioc (N/2) ((5*N)/2),((w ((n:ℝ)/(N:ℝ)) : ℝ) : ℂ)*(n:ℂ)^(((s-r : ℝ) : ℂ)*I) else 0)).re → (#W : ℝ) ≤ C*T ^ ε * ((N:ℝ)^2*V^(-2:ℝ)+(N:ℝ)^(18/5 : ℝ)*V^(-4:ℝ)+T*(N:ℝ)^(12/5 : ℝ)*V^(-4:ℝ)))


theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨_hAbel, hCompressed⟩ ⟨hNS, ⟨C_op, hCop, hOpBound⟩, hLongTime⟩
  refine ⟨hNS, ?_⟩
  intro C_diag hCDiag ε hε
  obtain ⟨C_long, T₀, hClong, hT0, hLong⟩ := hLongTime C_diag hCDiag ε hε
  let C_comp : ℝ := 4 * C_diag * C_op + 1
  refine ⟨max C_long C_comp, T₀, by positivity, hT0, ?_⟩
  intro N V T W u hN2 hT hNT hV hV75 hVN hDiag hSep hBase huNorm
  dsimp only
  intro hIneq
  have hT1 : 1 ≤ T := hT0.trans hT
  have hTPos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  rcases le_or_gt T ((Real.pi / 2) * (N : ℝ)) with hComp | hSuper
  · -- Compressed regime `T ≤ (π / 2) N`: closed unconditionally by `hCompressed`!
    let I := Finset.Ioc N (2 * N)
    let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
      ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
    let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
    let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    let K_sm : ℝ → ℝ → ℂ := fun t₁ t₂ =>
      ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
        ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
    have hOp := hOpBound N T W u hN2 hT1 hComp hSep hBase huNorm
    have hWLe := hCompressed N V T C_diag C_op W h K_sm (by omega) hV hCDiag hCop
      hComp hBase hOp hIneq
    have hOneLeTε : (1 : ℝ) ≤ T ^ ε := Real.one_le_rpow hT1 hε.le
    have hExtraNN : 0 ≤ (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
        T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ) := by positivity
    have hCLe : C_comp ≤ max C_long C_comp * T ^ ε := by
      calc
        C_comp ≤ max C_long C_comp := le_max_right _ _
        _ ≤ max C_long C_comp * T ^ ε :=
            le_mul_of_one_le_right (by positivity) hOneLeTε
    calc
      (W.card : ℝ)
        ≤ C_comp * ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ)) := by
            dsimp [C_comp]; linarith [hWLe]
      _ ≤ (max C_long C_comp * T ^ ε) * ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hCLe (by positivity)
      _ ≤ max C_long C_comp * T ^ ε *
            ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
              (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
              T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)) := by
            have hSub : (N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) ≤
                (N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
                  (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
                  T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ) := by linarith
            exact mul_le_mul_of_nonneg_left hSub (by positivity)
  · -- Strictly long-time regime `(π / 2) N < T`: handed to `hLong`
    have hApp := hLong N V T W u hN2 hT hSuper hV hV75 hVN hDiag hSep hBase huNorm
    dsimp only at hApp
    have hBound := hApp hIneq
    have hCLe : C_long ≤ max C_long C_comp := le_max_left _ _
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCLe (by positivity)) (by positivity))

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
