import OMAStatements.S_mse_4354383
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4354383.main := by
  intro p n hp hn
  have hp2 := hp.two_le
  constructor
  · intro h
    have h2 : p + n ∣ p ^ 2 := by
      have e : p * (p + n) = p * n + p ^ 2 := by ring
      have h3 : p + n ∣ p * n + p ^ 2 := by
        rw [← e]
        exact dvd_mul_left _ _
      exact (Nat.dvd_add_right h).mp h3
    obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).mp h2
    interval_cases i
    · rw [pow_zero] at he
      omega
    · rw [pow_one] at he
      omega
    · have e2 : n = p ^ 2 - p := by omega
      rw [e2, Nat.mul_sub_one, sq]
  · rintro rfl
    refine ⟨p - 1, ?_⟩
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
