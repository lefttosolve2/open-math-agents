import OMAStatements.S_mo_394498
import Mathlib

namespace OMA.P394498

lemma bnd (k j : ℕ) (hk : k ≤ 100) (h : k + 1 = 2 ^ j) : j < 8 := by
  by_contra hj
  have : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma chk : ∀ k < 101, ((2 * k + 2) ∣ Nat.choose (2 * k + 2 - 2) k ↔
    ¬ ∃ j < 8, k + 1 = 2 ^ j) := by
  decide +kernel

end OMA.P394498

open OMA.S_mo_394498 in
theorem OMA.solution : type_of% @OMA.S_mo_394498.main := by
  intro k hk
  have h := OMA.P394498.chk k (by omega)
  have e : (∃ j : ℕ, k + 1 = 2 ^ j) ↔ ∃ j < 8, k + 1 = 2 ^ j := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, OMA.P394498.bnd k j hk hj, hj⟩
    · rintro ⟨j, -, hj⟩; exact ⟨j, hj⟩
  rw [e]
  exact h
