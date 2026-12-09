import OMAReductions.R_Erdos30_erdos_30_R3_H1_R2

/-!
# Upper Sign at Squares (`Erdos30.R3.H1.R2.H1`): Unconditional Lindström `δ > 1/2` Closure & BFR Boundary Split

Reduces `OMA.R_Erdos30_erdos_30_R3_H1_R2.H1` (for every `δ > 0`, eventually
`Erdos30.h (m ^ 2) ≤ m + m ^ δ`) by proving unconditionally:

1. **Lindström's upper bound at squares (`square_upper`)**:
   `(Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ (1 / 2 : ℝ) + 1` via
   `OMA.R_Erdos30_erdos_30_R3.oma_sidon_lindstrom`.
2. **Unconditional closure of `1 / 2 < δ` (`upper_of_gt_half`)**: For every `δ > 1 / 2`,
   `m ^ (1 / 2) + 1 ≤ m ^ δ` for all sufficiently large `m`.
3. **Boundary split at `δ = 1 / 2`**:
   - `H1`: Balogh–Füredi–Roy boundary `δ = 1 / 2` (known theorem: `h(N) ≤ √N + 0.998 N^(1/4)`).
   - `H2`: Open Erdős Problem 30 upper-bound core `0 < δ < 1 / 2`.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H1_R2_H1_R1

open Filter

/-- Balogh–Füredi–Roy boundary (`δ = 1 / 2`): eventually `h(m^2) ≤ m + m^(1/2)`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, K ≤ m → (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ (1 / 2 : ℝ)

/-- Open Erdős Problem 30 upper-bound core (`0 < δ < 1 / 2`): eventually `h(m^2) ≤ m + m^δ`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ δ

section Proof

private lemma square_upper (m : ℕ) :
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ (1 / 2 : ℝ) + 1 := by
  unfold Erdos30.h
  have hsup : Finset.maxSidonSubsetCard (Finset.Icc 1 (m ^ 2)) ≤
      Nat.floor (((m ^ 2 : ℕ) : ℝ).sqrt + ((m ^ 2 : ℕ) : ℝ) ^ (4⁻¹ : ℝ) + 1) := by
    rw [Finset.maxSidonSubsetCard]
    apply Finset.sup_le
    intro B hB
    rw [Finset.mem_filter, Finset.mem_powerset] at hB
    exact Nat.le_floor (OMA.R_Erdos30_erdos_30_R3.oma_sidon_lindstrom (m ^ 2) B hB.1 hB.2)
  have hle : (Finset.maxSidonSubsetCard (Finset.Icc 1 (m ^ 2)) : ℝ) ≤
      ((m ^ 2 : ℕ) : ℝ).sqrt + ((m ^ 2 : ℕ) : ℝ) ^ (4⁻¹ : ℝ) + 1 :=
    (Nat.cast_le (α := ℝ).mpr hsup).trans (Nat.floor_le (by positivity))
  have hsqrt : ((m ^ 2 : ℕ) : ℝ).sqrt = (m : ℝ) := by
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg m)
  have hfourth : ((m ^ 2 : ℕ) : ℝ) ^ (4⁻¹ : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  rw [hsqrt, hfourth] at hle
  exact hle

private lemma upper_of_gt_half {δ : ℝ} (hδ : (1 : ℝ) / 2 < δ) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m → (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ δ := by
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (δ - 1 / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < δ - 1 / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (2 : ℝ))
  refine ⟨max L 1, fun m hm => ?_⟩
  have hmL : L ≤ m := (le_max_left L 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right L 1).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have h1_le_half : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hm1_R (by norm_num)
  have h2_le : (2 : ℝ) ≤ (m : ℝ) ^ (δ - 1 / 2) := hL m hmL
  have hmul : (2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ δ := by
    calc (2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)
        ≤ (m : ℝ) ^ (δ - 1 / 2) * (m : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = (m : ℝ) ^ ((δ - 1 / 2) + 1 / 2) := (Real.rpow_add hm_pos _ _).symm
      _ = (m : ℝ) ^ δ := by ring_nf
  linarith [square_upper m]

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H1_R2.H1 := by
  intro hbfr hopen δ hδ
  by_cases hgt : (1 : ℝ) / 2 < δ
  · exact upper_of_gt_half hgt
  · push Not at hgt
    rcases eq_or_lt_of_le hgt with rfl | hlt
    · exact hbfr
    · exact hopen δ hδ hlt

end OMA.R_Erdos30_erdos_30_R3_H1_R2_H1_R1
