import OMAStatements.S_mse_1826356
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1826356.main := by
  have key : ∀ a b c d : ℕ, a ≤ c → 2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1) → a = c ∧ b = d := by
    intro a b c d hac h
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hac
    rw [pow_add, mul_assoc] at h
    have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
    rcases e with _ | e
    · rw [pow_zero, one_mul] at h2
      omega
    · rw [pow_succ, mul_comm (2 ^ e) 2, mul_assoc] at h2
      omega
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h0 : 2 ^ a * (2 * b + 1) - 1 = 2 ^ c * (2 * d + 1) - 1 := h
    have p1 : 0 < 2 ^ a * (2 * b + 1) := by positivity
    have p2 : 0 < 2 ^ c * (2 * d + 1) := by positivity
    have h' : 2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1) := by omega
    rcases le_total a c with hac | hca
    · obtain ⟨rfl, rfl⟩ := key a b c d hac h'
      rfl
    · obtain ⟨rfl, rfl⟩ := key c d a b hca h'.symm
      rfl
  · intro n
    obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
    obtain ⟨j, rfl⟩ := hm
    refine ⟨(k, j), ?_⟩
    show 2 ^ k * (2 * j + 1) - 1 = n
    omega
