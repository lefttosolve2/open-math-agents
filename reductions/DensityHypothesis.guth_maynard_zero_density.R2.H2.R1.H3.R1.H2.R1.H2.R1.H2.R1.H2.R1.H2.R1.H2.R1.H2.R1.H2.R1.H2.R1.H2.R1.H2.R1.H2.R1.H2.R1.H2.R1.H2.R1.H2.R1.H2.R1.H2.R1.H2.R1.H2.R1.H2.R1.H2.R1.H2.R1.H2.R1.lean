import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 25: Non-Backtracking Hollow 6-Cycle / 4-Vertex Z-Path Isolation & Scissors Elimination of Degenerate Collisions (`|W'| ≶ N^(6/5)`)

Splits the cubic matrix product `(A A^* A)(t₁, s₃)` into degenerate backtracking collisions
(`t₂ = t₁ ∨ s₂ = s₃`) and strictly non-backtracking hollow 4-vertex Z-paths
(`t₂ ∈ W₁.erase t₁`, `s₂ ∈ W₂.erase s₃`, with `W₁ ∩ W₂ = ∅` so all four vertices `(t₁, s₂, t₂, s₃)`
are pairwise distinct). Using a sharp two-regime scissors at `|W'| = N^(6/5)` — combining Layer 22's
Van der Corput dispersion ceiling (`‖N · A‖ ≤ 400 √D`) for `|W'| ≤ N^(6/5)` with the row/column
Large-Sieve `ℓ²` ceiling (`∑ ‖N · A‖² ≤ C_LS N D`) for `|W'| > N^(6/5)` (where `N^(9/5) < |W'|^2`) —
`H1` unconditionally eliminates all backtracking collisions (`0 sorryAx`).
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional decomposition of `‖A A^* A‖_F^2` into strictly non-backtracking hollow Z-paths
plus two-regime scissors elimination (`|W'| ≤ N^(6/5)` vs `|W'| > N^(6/5)`) of all backtracking
collisions `t₂ = t₁ ∨ s₂ = s₃`. -/
def H1 : Prop :=
  ∀ (N:ℕ) (D c₂ : ℝ) (W' W₁ W₂ : Finset ℝ) (A : ℝ → ℝ → ℂ),2 ≤ N → (π/2)*(N:ℝ) ≤ D → 1 ≤ c₂ → W₁ ⊆ W' → W₂ ⊆ W' → (∀ t₁ ∈ W₁, ∀ s ∈ W₂, ‖((N:ℝ) : ℂ)*A t₁ s‖ ≤ 400 * √D) → (∀ t₁ ∈ W₁, ∑ s ∈ W₂, ‖((N:ℝ) : ℂ)*A t₁ s‖ ^ 2 ≤ c₂*(N:ℝ)*D) → (∀ s₃ ∈ W₂, ∑ t ∈ W₁, ‖((N:ℝ) : ℂ)*A t s₃‖ ^ 2 ≤ c₂*(N:ℝ)*D) → (N:ℝ)^6*(∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ‖∑ s₂ ∈ W₂, ∑ t₂ ∈ W₁,A t₁ s₂*star (A t₂ s₂)*A t₂ s₃‖ ^ 2) ≤ ((1200+4*c₂)*(√(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))^6+2*(N:ℝ)^6*(∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ‖∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁,A t₁ s₂*star (A t₂ s₂)*A t₂ s₃‖ ^ 2)


/-- Purely non-backtracking hollow 6-cycle (`t₂ ∈ W₁.erase t₁`, `s₂ ∈ W₂.erase s₃`) reflected dual
Guth–Maynard core equipped with the 1D dual row/column Large-Sieve `ℓ²` bound. -/
def H2 : Prop :=
  (∀ (Δ Ω : ℝ),0 < Δ → let w := fun (u:ℝ) => (16/9 : ℝ)*(u-1/2)^2*(5/2-u)^2; ‖∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp (((Δ*Real.log u-Ω*u : ℝ) : ℂ)*I)‖ ≤ 280 / √Δ) → ∀ η : ℝ,0 < η → ∃ B₇ c₂ t₀ : ℝ,1 ≤ B₇ ∧ 1 ≤ c₂ ∧ 1 ≤ t₀ ∧ ∀ (N:ℕ) (T:ℝ) (W : Finset ℝ),2 ≤ N → t₀ ≤ T → (π/2)*(N:ℝ) < T → (∀ x ∈ W, ∀ y ∈ W,x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W,0 ≤ x ∧ x ≤ T) → let w := fun (x:ℝ) => (16/9 : ℝ)*(x-1/2)^2*(5/2-x)^2;(∀ u : ℝ → ℂ,2 ≤ #W → T < (#W : ℝ)*(N:ℝ)^(8/5 : ℝ) → (∑ t ∈ W, ‖u t‖ ^ 2 = 1) → (∑ n ∈ Ioc N (2*N), ‖∑ t ∈ W,u t*(n:ℂ)^((t:ℂ)*I)‖ ^ 2) ≤ B₇*T^η*((N:ℝ) + √(#W : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W : ℝ) * √T*(N:ℝ)^(1/5 : ℝ))) ∧ (∀ (D:ℝ) (W' W₁ W₂ : Finset ℝ),(π/2)*(N:ℝ) ≤ D → D ≤ T → D < (#W' : ℝ)*(N:ℝ)^(8/5 : ℝ) → 5*(N:ℝ)^(2/5 : ℝ) < (#W' : ℝ) → 2 ≤ #W' → #W' ≤ #W → (#W' : ℝ) ≤ 5*D → (∀ x ∈ W', ∀ y ∈ W',x ≠ y → 1 ≤ dist x y) → (∀ x ∈ W',0 ≤ x ∧ x ≤ 4*D) → W₁ ⊆ W' → W₂ ⊆ W' → (∀ t₁ ∈ W₁, ∀ t₂ ∈ W₂,D < t₂-t₁ ∧ t₂-t₁ ≤ 2*D) → let a₀ := Nat.floor (D/(10*π*(N:ℝ)))+1;let a₁ := Nat.floor (4*D/(π*(N:ℝ)));let A := fun (t₁ t₂ : ℝ) => ∑ k ∈ Icc a₀ a₁, ∫ u in (1/2 : ℝ)..(5/2 : ℝ),((w u : ℝ) : ℂ)*exp ((((t₂-t₁)*Real.log u-2*π*(k:ℝ)*(N:ℝ)*u : ℝ) : ℂ)*I);(∀ t₁ ∈ W₁, ∑ s ∈ W₂, ‖((N:ℝ) : ℂ)*A t₁ s‖ ^ 2 ≤ c₂*T^(η/4)*(N:ℝ)*D) ∧ (∀ s₃ ∈ W₂, ∑ t ∈ W₁, ‖((N:ℝ) : ℂ)*A t s₃‖ ^ 2 ≤ c₂*T^(η/4)*(N:ℝ)*D) ∧ (N:ℝ)^6*(∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂, ‖∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁,A t₁ s₂*star (A t₂ s₂)*A t₂ s₃‖ ^ 2) ≤ (B₇*T^(η/4)*((N:ℝ) + √(#W' : ℝ)*(N:ℝ)^(4/5 : ℝ) + √(#W' : ℝ) * √D*(N:ℝ)^(1/5 : ℝ)))^6)


lemma mode_sum_pointwise_le
    (hVdC : ∀ (Δ Ω : ℝ), 0 < Δ →
      let w : ℝ → ℝ := fun u => (16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ)
      ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((w u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - Ω * u : ℝ) : ℂ) * Complex.I)‖ ≤
        280 / Real.sqrt Δ)
    (N : ℕ) (D Δ : ℝ) (hN2 : 2 ≤ N) (hLD : (Real.pi / 2) * (N : ℝ) ≤ D) (hDΔ : D < Δ) :
    let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    let K_lo : ℕ := Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1
    let K_hi : ℕ := Nat.floor (4 * D / (Real.pi * (N : ℝ)))
    ‖((N : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc K_lo K_hi,
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((w u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
              Complex.I)‖ ≤ 400 * Real.sqrt D := by
  intro w K_lo K_hi
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDPos : 0 < D := lt_of_lt_of_le (by positivity) hLD
  have hΔPos : 0 < Δ := lt_trans hDPos hDΔ
  have hSqrtDPos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDPos
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hNPos.le]
  have hSumLe : ‖∑ k ∈ Finset.Icc K_lo K_hi,
      ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ((w u : ℝ) : ℂ) *
          Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
            Complex.I)‖ ≤ (K_hi : ℝ) * (280 / Real.sqrt D) := by
    calc _ ≤ ∑ k ∈ Finset.Icc K_lo K_hi,
            ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
              ((w u : ℝ) : ℂ) *
                Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
                  Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc K_lo K_hi, (280 / Real.sqrt D) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have h1 := hVdC Δ (2 * Real.pi * (k : ℝ) * (N : ℝ)) hΔPos
          have h2 : 280 / Real.sqrt Δ ≤ 280 / Real.sqrt D :=
            div_le_div_of_nonneg_left (by norm_num) hSqrtDPos (Real.sqrt_le_sqrt hDΔ.le)
          exact h1.trans h2
      _ = ((Finset.Icc K_lo K_hi).card : ℝ) * (280 / Real.sqrt D) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K_hi : ℝ) * (280 / Real.sqrt D) := by
          have hCardNat : (Finset.Icc K_lo K_hi).card ≤ K_hi := by
            rw [Nat.card_Icc]
            have hKlo1 : 1 ≤ K_lo := by dsimp only [K_lo]; omega
            omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCardNat) (by positivity)
  have hKhiLe : (K_hi : ℝ) ≤ 4 * D / (Real.pi * (N : ℝ)) := Nat.floor_le (by positivity)
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  calc (N : ℝ) * _ ≤ (N : ℝ) * ((K_hi : ℝ) * (280 / Real.sqrt D)) :=
        mul_le_mul_of_nonneg_left hSumLe hNPos.le
    _ ≤ (N : ℝ) * ((4 * D / (Real.pi * (N : ℝ))) * (280 / Real.sqrt D)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hKhiLe (by positivity)) hNPos.le
    _ = (1120 / Real.pi) * (D / Real.sqrt D) := by
        field_simp [Real.pi_pos.ne', hNPos.ne', hSqrtDPos.ne']; ring
    _ = (1120 / Real.pi) * Real.sqrt D := by rw [Real.div_sqrt]
    _ ≤ 400 * Real.sqrt D := by
        have hCoeff : 1120 / Real.pi ≤ 400 := by
          rw [div_le_iff₀ Real.pi_pos]; linarith
        exact mul_le_mul_of_nonneg_right hCoeff hSqrtDPos.le

lemma hollow_combine_pow6_le
    (N : ℕ) (T D η B₇ C_LS : ℝ) (W' : Finset ℝ)
    (hT1 : 1 ≤ T) (hη : 0 < η) (hB7 : 1 ≤ B₇) (hCLS : 1 ≤ C_LS) :
    let X' : ℝ := (N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)
    ((1200 + 4 * (C_LS * T ^ (η / 4))) *
        (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ) +
      2 * (B₇ * T ^ (η / 4) * X') ^ (6 : ℕ) ≤
    ((2 * B₇ + 1200 + 4 * C_LS) * T ^ (η / 4) * X') ^ (6 : ℕ) := by
  intro X'
  have hη4 : 0 < η / 4 := by linarith
  have hTpow : 1 ≤ T ^ (η / 4) := Real.one_le_rpow hT1 hη4.le
  have hNN1 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNN2 : (0 : ℝ) ≤ Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hNN1 _)
  have hNN3 : (0 : ℝ) ≤ Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hNN1 _)
  have h3LeX' : Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ) ≤ X' := by
    dsimp only [X']; linarith
  have hX'NN : 0 ≤ X' := le_trans hNN3 h3LeX'
  have hC1 : (1200 + 4 * (C_LS * T ^ (η / 4))) ≤ (1200 + 4 * C_LS) * T ^ (η / 4) := by
    nlinarith
  have hBase1 : (1200 + 4 * (C_LS * T ^ (η / 4))) *
      (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) ≤
      (1200 + 4 * C_LS) * T ^ (η / 4) * X' := by
    calc (1200 + 4 * (C_LS * T ^ (η / 4))) *
          (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))
        ≤ ((1200 + 4 * C_LS) * T ^ (η / 4)) *
          (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hC1 hNN3
      _ ≤ ((1200 + 4 * C_LS) * T ^ (η / 4)) * X' :=
          mul_le_mul_of_nonneg_left h3LeX' (by positivity)
  have hPow1 : ((1200 + 4 * (C_LS * T ^ (η / 4))) *
      (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ) ≤
      ((1200 + 4 * C_LS) * T ^ (η / 4) * X') ^ (6 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hBase1 6
  have hPow2 : 2 * (B₇ * T ^ (η / 4) * X') ^ (6 : ℕ) ≤
      (2 * B₇ * T ^ (η / 4) * X') ^ (6 : ℕ) := by
    have hEq : (2 * B₇ * T ^ (η / 4) * X') ^ (6 : ℕ) =
        64 * (B₇ * T ^ (η / 4) * X') ^ (6 : ℕ) := by ring
    rw [hEq]
    have hNNPow : 0 ≤ (B₇ * T ^ (η / 4) * X') ^ (6 : ℕ) := by positivity
    linarith
  have hAddPow : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ^ (6 : ℕ) + v ^ (6 : ℕ) ≤ (u + v) ^ (6 : ℕ) := by
    intro u v hu hv
    have hExpand : (u + v) ^ (6 : ℕ) - (u ^ (6 : ℕ) + v ^ (6 : ℕ)) =
        6 * u ^ (5 : ℕ) * v + 15 * u ^ (4 : ℕ) * v ^ (2 : ℕ) +
        20 * u ^ (3 : ℕ) * v ^ (3 : ℕ) + 15 * u ^ (2 : ℕ) * v ^ (4 : ℕ) +
        6 * u * v ^ (5 : ℕ) := by ring
    have hRemNN : 0 ≤ 6 * u ^ (5 : ℕ) * v + 15 * u ^ (4 : ℕ) * v ^ (2 : ℕ) +
        20 * u ^ (3 : ℕ) * v ^ (3 : ℕ) + 15 * u ^ (2 : ℕ) * v ^ (4 : ℕ) +
        6 * u * v ^ (5 : ℕ) := by positivity
    linarith
  have hTNN : 0 ≤ T ^ (η / 4) := Real.rpow_nonneg (by linarith) _
  have haNN : 0 ≤ (1200 + 4 * C_LS) * T ^ (η / 4) * X' :=
    mul_nonneg (mul_nonneg (by linarith) hTNN) hX'NN
  have hbNN : 0 ≤ 2 * B₇ * T ^ (η / 4) * X' :=
    mul_nonneg (mul_nonneg (by linarith) hTNN) hX'NN
  have hBinom := hAddPow _ _ haNN hbNN
  have hABEq : (1200 + 4 * C_LS) * T ^ (η / 4) * X' + 2 * B₇ * T ^ (η / 4) * X' =
      (2 * B₇ + 1200 + 4 * C_LS) * T ^ (η / 4) * X' := by ring
  rw [hABEq] at hBinom
  exact (add_le_add hPow1 hPow2).trans hBinom

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hScissors hHollowImp hVdC η hη
  obtain ⟨B₇, C_LS, T₀, hB7, hCLS, hT0, hCore⟩ := hHollowImp hVdC η hη
  let B₆ : ℝ := 2 * B₇ + 1200 + 4 * C_LS
  have hB6Ge1 : 1 ≤ B₆ := by dsimp only [B₆]; linarith
  refine ⟨B₆, T₀, hB6Ge1, hT0, ?_⟩
  intro N T W hN2 hTT0 hLong hSep hInT
  dsimp only
  obtain ⟨hDyad, hHollow⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
  have hT1 : 1 ≤ T := le_trans hT0 hTT0
  have hη4 : 0 < η / 4 := by linarith
  refine ⟨?_, ?_⟩
  · intro u hCard2 hTSparse huUnit
    have hXNN : 0 ≤ (N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ) :=
      add_nonneg (add_nonneg (Nat.cast_nonneg N)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    have hLe : B₇ * T ^ η ≤ B₆ * T ^ η :=
      mul_le_mul_of_nonneg_right (by dsimp only [B₆]; linarith) (Real.rpow_nonneg (by linarith) _)
    exact (hDyad u hCard2 hTSparse huUnit).trans (mul_le_mul_of_nonneg_right hLe hXNN)
  · intro D W' W₁ W₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair
    obtain ⟨hRow, hCol, hHolBnd⟩ :=
      hHollow D W' W₁ W₂ hLD hDT hDSparse hLarge hCard2 hCardW h5D hSep' hIn4D hSub1 hSub2 hPair
    have hCLS_T : 1 ≤ C_LS * T ^ (η / 4) := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ C_LS * T ^ (η / 4) :=
          mul_le_mul hCLS (Real.one_le_rpow hT1 hη4.le) zero_le_one (by linarith)
    let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    let K_lo : ℕ := Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1
    let K_hi : ℕ := Nat.floor (4 * D / (Real.pi * (N : ℝ)))
    let A : ℝ → ℝ → ℂ := fun t₁ t₂ =>
      ∑ k ∈ Finset.Icc K_lo K_hi,
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((w u : ℝ) : ℂ) *
            Complex.exp ((((t₂ - t₁) * Real.log u -
              2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) * Complex.I)
    have hStep := hScissors N D (C_LS * T ^ (η / 4)) W' W₁ W₂ A hN2 hLD hCLS_T hSub1 hSub2
      (fun t₁ ht₁ s hs => mode_sum_pointwise_le hVdC N D (s - t₁) hN2 hLD (hPair t₁ ht₁ s hs).1)
      (fun t₁ ht₁ => (hRow t₁ ht₁).trans_eq (by ring))
      (fun s₃ hs₃ => (hCol s₃ hs₃).trans_eq (by ring))
    have hHol2 :
        2 * (N : ℝ) ^ (6 : ℕ) *
          (∑ t₁ ∈ W₁, ∑ s₃ ∈ W₂,
            ‖∑ s₂ ∈ W₂.erase s₃, ∑ t₂ ∈ W₁.erase t₁,
              A t₁ s₂ * star (A t₂ s₂) * A t₂ s₃‖ ^ (2 : ℕ)) ≤
        2 * (B₇ * T ^ (η / 4) *
          ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
            Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hHolBnd zero_le_two
    have hAdd := add_le_add
      (le_refl (((1200 + 4 * (C_LS * T ^ (η / 4))) *
        (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))) ^ (6 : ℕ)))
      hHol2
    exact (hStep.trans hAdd).trans (hollow_combine_pow6_le N T D η B₇ C_LS W' hT1 hη hB7 hCLS)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
