import OMAStatements.S_mo_205953

namespace OMA.P_mo_205953

open OMA.S_mo_205953

theorem solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  have hmono : ∀ a b : ℕ, 2 * a ^ 3 + 1 ≤ 2 * b ^ 3 + 1 ↔ a ≤ b := by
    intro a b
    constructor
    · intro h
      by_contra hlt
      have hba : b + 1 ≤ a := by omega
      have hpow : (b + 1) ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hba 3
      have hgt : b ^ 3 < (b + 1) ^ 3 := by
        have : (b + 1) ^ 3 = b ^ 3 + 3 * b ^ 2 + 3 * b + 1 := by ring
        omega
      omega
    · intro h
      have hpow : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left h 3
      omega
  refine ⟨?_, fun n => hmono n t⟩
  dsimp only [values]
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact le_antisymm ((hmono a b).mp hab.le) ((hmono b a).mp hab.ge)

end OMA.P_mo_205953

theorem OMA.solution : type_of% @OMA.S_mo_205953.main :=
  OMA.P_mo_205953.solution
