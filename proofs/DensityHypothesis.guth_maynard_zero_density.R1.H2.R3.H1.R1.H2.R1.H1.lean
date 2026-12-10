import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Huxley's Subinterval Partition & Critical-Scale Exponent Balance

Proves `DensityHypothesis.guth_maynard_zero_density.R1.H2.R3.H1.R1.H2.R1.H1`:
1. Sets the optimal subinterval length `T₀ = (V² / (2 B_off))² > 0` so `√T₀ · B_off = V² / 2`,
   collapsing the local Halász bound on every `[j T₀, (j + 1) T₀]` to
   `|W_j| ≤ 2 B_diag / V²`.
2. Covers `[0, 4T]` by `Q = ⌊4T / T₀⌋₊ + 1 ≤ 1 + 4T / T₀` subintervals via `x ↦ ⌊x / T₀⌋₊`,
   bounding `|W| ≤ Q · (2 B_diag / V²) ≤ 2 B_diag / V² + 32 T B_diag B_off² / V⁶`.
3. Verifies both Huxley exponent identities at `L = T^{1 / (3q - 1)}` (`4 / 5 ≤ q < 1`).
-/

open Finset
open scoped BigOperators

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro W T V B_diag B_off hT hV hBdiag hBoff hRange hLoc
    let s₀ : ℝ := V ^ (2 : ℕ) / (2 * B_off)
    have hs₀Pos : 0 < s₀ := by dsimp [s₀]; positivity
    let T₀ : ℝ := s₀ ^ (2 : ℕ)
    have hT₀Pos : 0 < T₀ := pow_pos hs₀Pos 2
    have hSqrtT₀ : Real.sqrt T₀ * B_off = V ^ (2 : ℕ) / 2 := by
      dsimp [T₀]
      rw [Real.sqrt_sq hs₀Pos.le]
      dsimp [s₀]
      field_simp [hBoff.ne']
    have hSubBound : ∀ j : ℕ,
        ((W.filter (fun x => (j : ℝ) * T₀ ≤ x ∧ x ≤ (j : ℝ) * T₀ + T₀)).card : ℝ) ≤
          2 * B_diag / V ^ (2 : ℕ) := by
      intro j
      let Wj := W.filter (fun x => (j : ℝ) * T₀ ≤ x ∧ x ≤ (j : ℝ) * T₀ + T₀)
      have h1 := hLoc ((j : ℝ) * T₀) T₀ hT₀Pos
      change (Wj.card : ℝ) * V ^ (2 : ℕ) ≤
        B_diag + (Wj.card : ℝ) * Real.sqrt T₀ * B_off at h1
      rw [mul_assoc, hSqrtT₀] at h1
      have hHalf : (Wj.card : ℝ) * (V ^ (2 : ℕ) / 2) ≤ B_diag := by linarith
      have hV2Pos : 0 < V ^ (2 : ℕ) := pow_pos hV 2
      rw [le_div_iff₀ hV2Pos]
      linarith
    let Q : ℕ := ⌊4 * T / T₀⌋₊ + 1
    have hCover : W ⊆ (Finset.range Q).biUnion
        (fun j => W.filter (fun x => (j : ℝ) * T₀ ≤ x ∧ x ≤ (j : ℝ) * T₀ + T₀)) := by
      intro x hx
      obtain ⟨hx0, hx4T⟩ := hRange x hx
      let j : ℕ := ⌊x / T₀⌋₊
      have hjLt : j < Q := by
        dsimp [j, Q]
        have hLe : x / T₀ ≤ 4 * T / T₀ := div_le_div_of_nonneg_right hx4T hT₀Pos.le
        have hFlLe : ⌊x / T₀⌋₊ ≤ ⌊4 * T / T₀⌋₊ := Nat.floor_mono hLe
        omega
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_range.mpr hjLt, Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩⟩
      · have h1 : (j : ℝ) ≤ x / T₀ := Nat.floor_le (div_nonneg hx0 hT₀Pos.le)
        rwa [le_div_iff₀ hT₀Pos] at h1
      · have h2 : x / T₀ ≤ (j : ℝ) + 1 := (Nat.lt_floor_add_one (x / T₀)).le
        have h3 := (div_le_iff₀ hT₀Pos).mp h2
        linarith
    have hCardNat : W.card ≤ ∑ j ∈ Finset.range Q,
        (W.filter (fun x => (j : ℝ) * T₀ ≤ x ∧ x ≤ (j : ℝ) * T₀ + T₀)).card :=
      (Finset.card_le_card hCover).trans Finset.card_biUnion_le
    have hCardReal : (W.card : ℝ) ≤ (Q : ℝ) * (2 * B_diag / V ^ (2 : ℕ)) := by
      have hCast : (W.card : ℝ) ≤ ∑ j ∈ Finset.range Q,
          ((W.filter (fun x => (j : ℝ) * T₀ ≤ x ∧ x ≤ (j : ℝ) * T₀ + T₀)).card : ℝ) := by
        exact_mod_cast hCardNat
      calc
        (W.card : ℝ) ≤ ∑ j ∈ Finset.range Q,
            ((W.filter (fun x => (j : ℝ) * T₀ ≤ x ∧ x ≤ (j : ℝ) * T₀ + T₀)).card : ℝ) := hCast
        _ ≤ ∑ _j ∈ Finset.range Q, (2 * B_diag / V ^ (2 : ℕ)) :=
            Finset.sum_le_sum fun j _ => hSubBound j
        _ = (Q : ℝ) * (2 * B_diag / V ^ (2 : ℕ)) := by simp
    have hQLe : (Q : ℝ) ≤ 1 + 4 * T / T₀ := by
      dsimp [Q]
      push_cast
      have hFl : (⌊4 * T / T₀⌋₊ : ℝ) ≤ 4 * T / T₀ := Nat.floor_le (by positivity)
      linarith
    calc
      (W.card : ℝ) ≤ (Q : ℝ) * (2 * B_diag / V ^ (2 : ℕ)) := hCardReal
      _ ≤ (1 + 4 * T / T₀) * (2 * B_diag / V ^ (2 : ℕ)) :=
          mul_le_mul_of_nonneg_right hQLe (by positivity)
      _ = 2 * B_diag / V ^ (2 : ℕ) +
            32 * T * B_diag * B_off ^ (2 : ℕ) / V ^ (6 : ℕ) := by
          dsimp [T₀, s₀]
          field_simp [hV.ne', hBoff.ne']
          ring
  · intro q T hq45 _hq1 hT
    have hDenPos : 0 < 3 * q - 1 := by linarith
    have hDenNe : 3 * q - 1 ≠ 0 := hDenPos.ne'
    dsimp only
    constructor
    · rw [← Real.rpow_mul hT.le, ← Real.rpow_mul hT.le]
      congr 1
      ring
    · nth_rewrite 1 [← Real.rpow_one T]
      rw [← Real.rpow_mul hT.le, ← Real.rpow_add hT]
      congr 1
      rw [eq_div_iff hDenNe, add_mul, one_mul, one_div_mul_eq_div,
        div_mul_cancel₀ _ hDenNe]
      ring
