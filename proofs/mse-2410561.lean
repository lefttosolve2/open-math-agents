import OMAStatements.S_mse_2410561
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2410561.main := by
  intro F _ _ abv x hx
  have h1 : x ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one x hx
  have h2 : abv x ^ (Fintype.card F - 1) = 1 := by
    rw [← abv.map_pow, h1, abv.map_one]
  have hc : Fintype.card F - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  exact (pow_eq_one_iff_of_nonneg (abv.nonneg x) hc).mp h2
