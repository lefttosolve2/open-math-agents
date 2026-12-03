import OMAStatements.S_mo_354390
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-354390`: from `α ^ 3 - 2 * α ^ 2 + α - 1 = 0`, we have
`α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0` for every `n : ℕ`. Writing
`b = ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋`, the floor bounds
`⌊x⌋ ≤ x < ⌊x⌋ + 1` imply `-2 < (b : ℝ) < 3`, hence `b ∈ Finset.Icc (-2 : ℤ) 3`, so the product
`∏ i ∈ Finset.Icc (-2 : ℤ) 3, (b - i)` vanishes. -/

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α _ hα n
  set b : ℤ := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋
  have hrec : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    calc α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n
        = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by
            simp only [pow_add, pow_one]
            ring
      _ = 0 := by rw [hα, mul_zero]
  have hf0 : (⌊α ^ n⌋ : ℝ) ≤ α ^ n := Int.floor_le _
  have hc0 : α ^ n < (⌊α ^ n⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hf1 : (⌊α ^ (n + 1)⌋ : ℝ) ≤ α ^ (n + 1) := Int.floor_le _
  have hc1 : α ^ (n + 1) < (⌊α ^ (n + 1)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hf2 : (⌊α ^ (n + 2)⌋ : ℝ) ≤ α ^ (n + 2) := Int.floor_le _
  have hc2 : α ^ (n + 2) < (⌊α ^ (n + 2)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hf3 : (⌊α ^ (n + 3)⌋ : ℝ) ≤ α ^ (n + 3) := Int.floor_le _
  have hc3 : α ^ (n + 3) < (⌊α ^ (n + 3)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hb_cast : (b : ℝ) =
      (⌊α ^ (n + 3)⌋ : ℝ) - 2 * (⌊α ^ (n + 2)⌋ : ℝ) +
        (⌊α ^ (n + 1)⌋ : ℝ) - (⌊α ^ n⌋ : ℝ) := by
    simp only [b, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have hloR : (-2 : ℝ) < (b : ℝ) := by linarith
  have hhiR : (b : ℝ) < (3 : ℝ) := by linarith
  have hlo : (-2 : ℤ) ≤ b := le_of_lt (by exact_mod_cast hloR)
  have hhi : b ≤ (3 : ℤ) := le_of_lt (by exact_mod_cast hhiR)
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hlo, hhi⟩) (sub_self b)
