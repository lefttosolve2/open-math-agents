import OMAStatements.S_mo_205953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  constructor
  · unfold OMA.S_mo_205953.values
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b h
    simp only at h
    have h3 : a ^ 3 = b ^ 3 := by omega
    exact Nat.pow_left_injective (by norm_num : (3 : ℕ) ≠ 0) h3
  · intro n
    constructor
    · intro h
      by_contra hc
      have h1 : t ^ 3 < n ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      omega
    · intro h
      have h1 : n ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left h 3
      omega
