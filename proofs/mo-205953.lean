import OMAStatements.S_mo_205953
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  refine ⟨?_, fun n => ?_⟩
  · unfold OMA.S_mo_205953.values
    rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
    intro a b h
    simp only at h
    have : a ^ 3 = b ^ 3 := by omega
    exact Nat.pow_left_injective (by norm_num) this
  · constructor
    · intro h
      by_contra hc
      push_neg at hc
      have : t ^ 3 < n ^ 3 := Nat.pow_lt_pow_left hc (by norm_num)
      omega
    · intro h
      have := Nat.pow_le_pow_left h 3
      omega
