import OMAStatements.S_mo_205953

open OMA.S_mo_205953

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  have hi : Function.Injective (fun n : ℕ => 2*n^3+1) := by
    intro a b h
    apply Nat.pow_left_injective (by decide : 3 ≠ 0)
    dsimp at h ⊢
    omega
  constructor
  · simp [values, Finset.card_image_of_injective, hi]
  · intro n
    constructor
    · intro h
      by_contra hn
      have ht : t < n := by omega
      have hp := Nat.pow_lt_pow_left ht (by decide : 3 ≠ 0)
      omega
    · intro h
      have hp := Nat.pow_le_pow_left h 3
      omega