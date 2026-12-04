import OMAStatements.S_mse_2015577
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2015577.main := by
  intro n hn
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e : 2 * (j + 1) * (2 * (j + 1) + 1) / 2 - 1 = (2 * j + 1) * (j + 2) := by
      have h2 : 2 * (j + 1) * (2 * (j + 1) + 1) = 2 * ((2 * j + 1) * (j + 2) + 1) := by ring
      rw [h2, Nat.mul_div_cancel_left _ (by norm_num), Nat.add_sub_cancel]
    rw [e, Nat.prime_mul_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
    · rintro (h | h)
      · have hj : j = 0 := by omega
        subst hj
        right
        norm_num
      · omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e : (2 * (j + 1) + 1) * (2 * (j + 1) + 1 + 1) / 2 - 1 = (j + 1) * (2 * j + 5) := by
      have h2 : (2 * (j + 1) + 1) * (2 * (j + 1) + 1 + 1) = 2 * ((j + 1) * (2 * j + 5) + 1) := by ring
      rw [h2, Nat.mul_div_cancel_left _ (by norm_num), Nat.add_sub_cancel]
    rw [e, Nat.prime_mul_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega
    · rintro (h | h)
      · omega
      · have hj : j = 0 := by omega
        subst hj
        right
        norm_num
