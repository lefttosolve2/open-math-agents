import OMAStatements.S_mse_3427795
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3427795.main := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, h⟩
    rcases (by omega : n ≤ 6 ∨ 7 ≤ n) with h6 | h7
    · interval_cases n <;> first | rfl | (norm_num [Nat.factorial] at h)
    · exfalso
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
      rw [show k + 7 - 1 = k + 6 by omega] at h
      have e : Nat.factorial (k + 6) = (k + 6) * ((k + 5) * ((k + 4) * Nat.factorial (k + 3))) := by
        rw [show k + 6 = (k + 5) + 1 by omega, Nat.factorial_succ, show k + 5 = (k + 4) + 1 by omega,
          Nat.factorial_succ, show k + 4 = (k + 3) + 1 by omega, Nat.factorial_succ]
      have hF := Nat.factorial_pos (k + 3)
      have hb : (k + 6) * ((k + 5) * (k + 4)) ≤ (k + 6) * ((k + 5) * ((k + 4) * Nat.factorial (k + 3))) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        exact Nat.le_mul_of_pos_right _ hF
      rw [e] at h
      nlinarith
  · rintro rfl
    norm_num [Nat.factorial]
