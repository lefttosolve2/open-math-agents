import OMAStatements.S_mse_1833495
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1833495.main := by
  intro x y
  have h11 : ∀ k : ℕ, (11 ^ k % 120 = 1 ∧ k % 2 = 0) ∨ (11 ^ k % 120 = 11 ∧ k % 2 = 1) := by
    intro k
    induction k with
    | zero => left; norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  have h3 : ∀ k : ℕ, 10 ^ k % 3 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      omega
  constructor
  · intro h
    have hx3 := h3 x
    rcases h11 y with ⟨hy, _⟩ | ⟨hy, _⟩
    · omega
    · rcases (by omega : x = 0 ∨ x = 1 ∨ 2 ≤ x) with hx | hx | hx
      · rw [hx, pow_zero] at h
        omega
      · subst hx
        refine ⟨rfl, ?_⟩
        rw [pow_one] at h
        have e : 11 ^ y = 11 ^ 1 := by omega
        exact Nat.pow_right_injective (by norm_num) e
      · have h4 : 4 ∣ 10 ^ x := by
          obtain ⟨j, rfl⟩ : ∃ j, x = j + 2 := ⟨x - 2, by omega⟩
          rw [pow_add]
          exact Dvd.dvd.mul_left (by norm_num) _
        omega
  · rintro ⟨rfl, rfl⟩
    norm_num
