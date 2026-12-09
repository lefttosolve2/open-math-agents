import OMAReductions.R_Erdos30_erdos_30_R2_H1_R1

-- Reduction Erdos30.erdos_30.R2.H1.R1.H1.R1 of step Erdos30.erdos_30.R2.H1.R1.H1

/-!
# Unconditional Lindström closure of `δ > 1/2` and Balogh–Füredi–Roy boundary split for `Erdos30.h(m²)`

The target step `OMA.R_Erdos30_erdos_30_R2_H1_R1.H1` asks that for every `δ > 0`, eventually
`(Erdos30.h (m ^ 2) : ℝ) ≤ m + m ^ δ`.

Inside this reduction we prove unconditionally:
1. **Unconditional closure of the entire regime `1 / 2 < δ`** (`upper_of_gt_half`): using
   Lindström's (1969) bound `OMA.R_Erdos30_erdos_30_R2.square_upper m`
   (`h(m²) ≤ m + √m + 1`), whenever `1 / 2 < δ` we have `2 ≤ m^(δ - 1/2)` and `1 ≤ √m`
   eventually, so `√m + 1 ≤ 2 √m ≤ m^δ`.

This splits the remaining regime `0 < δ ≤ 1 / 2` cleanly at the published Balogh–Füredi–Roy (2023)
boundary `δ = 1 / 2`:
- `H1`: The `δ = 1 / 2` boundary (`h(m²) ≤ m + √m` eventually, a known theorem via
  Balogh–Füredi–Roy 2023 / Carter–Hunter–O'Bryant 2024).
- `H2`: The genuinely open sub-root Sidon upper bound on squares (`0 < δ < 1 / 2`).
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1

open Filter

/-- Published Balogh–Füredi–Roy (2023) boundary `δ = 1 / 2`: eventually `h(m²) ≤ m + √m`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + Real.sqrt (m : ℝ)

/-- Open sub-root Erdős–Turán Sidon upper bound on squares (`0 < δ < 1 / 2`). -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ δ

section Proof

private lemma upper_of_gt_half {δ : ℝ} (hδ : (1 : ℝ) / 2 < δ) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ δ := by
  have hpos : 0 < δ - (1 : ℝ) / 2 := by linarith
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (δ - (1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (2 : ℝ))
  refine ⟨max K 1, fun m hm => ?_⟩
  have hmK : K ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hbig : (2 : ℝ) ≤ (m : ℝ) ^ (δ - (1 : ℝ) / 2) := hK m hmK
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hm1)
  have hmul : 2 * Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ δ := by
    calc 2 * Real.sqrt (m : ℝ)
        ≤ (m : ℝ) ^ (δ - (1 : ℝ) / 2) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg _)
      _ = (m : ℝ) ^ (δ - (1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow]
      _ = (m : ℝ) ^ δ := by
          rw [← Real.rpow_add hm_pos]
          congr 1
          ring
  have hlind := OMA.R_Erdos30_erdos_30_R2.square_upper m
  linarith

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R1.H1 := by
  intro h1 h2 δ hδ
  rcases lt_trichotomy δ ((1 : ℝ) / 2) with hlt | rfl | hgt
  · exact h2 δ hδ hlt
  · obtain ⟨K, hK⟩ := h1
    refine ⟨K, fun m hm => ?_⟩
    rw [← Real.sqrt_eq_rpow]
    exact hK m hm
  · exact upper_of_gt_half hgt

end OMA.R_Erdos30_erdos_30_R2_H1_R1_H1_R1
