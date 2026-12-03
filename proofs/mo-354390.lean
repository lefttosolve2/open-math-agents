import OMAStatements.S_mo_354390
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro a _ ha n
  let D : ℤ := ⌊a ^ (n + 3)⌋ - 2 * ⌊a ^ (n + 2)⌋ + ⌊a ^ (n + 1)⌋ - ⌊a ^ n⌋
  have hrec : a ^ (n + 3) - 2 * a ^ (n + 2) + a ^ (n + 1) - a ^ n = 0 := by
    rw [pow_add, pow_add, pow_add]
    linear_combination a ^ n * ha
  have hlo (k : ℕ) : (⌊a ^ k⌋ : ℝ) ≤ a ^ k := Int.floor_le _
  have hhi (k : ℕ) : a ^ k < (⌊a ^ k⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hD : (D : ℝ) = (⌊a ^ (n+3)⌋ : ℝ) - 2 * (⌊a ^ (n+2)⌋ : ℝ)
      + (⌊a ^ (n+1)⌋ : ℝ) - (⌊a ^ n⌋ : ℝ) := by simp [D]
  have h₁ : (-2 : ℝ) ≤ (D : ℝ) := by
    rw [hD]
    linarith [hhi (n+3), hlo (n+2), hhi (n+1), hlo n]
  have h₂ : (D : ℝ) ≤ 3 := by
    rw [hD]
    linarith [hlo (n+3), hhi (n+2), hlo (n+1), hhi n]
  change ∏ i ∈ Icc (-2 : ℤ) 3, (D - i) = 0
  exact Finset.prod_eq_zero (mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩) (sub_self _)
