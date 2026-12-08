import OMAStatements.S_mse_164852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_164852.main := by
  have L : ∀ a c m : ℕ, 0 < a → a < c → c ≤ m → a * c ∣ Nat.factorial m := by
    intro a c m ha hac hcm
    have h2 : a * c ∣ Nat.factorial c := by
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      rw [Nat.factorial_succ, mul_comm a]
      exact Nat.mul_dvd_mul_left (d + 1) (Nat.dvd_factorial ha (by omega))
    exact h2.trans (Nat.factorial_dvd_factorial hcm)
  intro n hn hp h4
  obtain ⟨a, ⟨b, hb⟩, ha2, han⟩ := Nat.exists_dvd_of_not_prime2 hn hp
  have hb2 : 2 ≤ b := by
    by_contra h
    push_neg at h
    interval_cases b <;> omega
  have hbn : b < n := by rw [hb]; nlinarith
  rcases lt_trichotomy a b with h | h | h
  · have := L a b (n - 1) (by omega) h (by omega)
    rwa [← hb] at this
  · rw [← h] at hb
    have ha3 : 3 ≤ a := by
      by_contra h'
      have : a = 2 := by omega
      rw [this] at hb
      omega
    have h2a : 2 * a + 1 ≤ n := by rw [hb]; nlinarith
    have := L a (2 * a) (n - 1) (by omega) (by omega) (by omega)
    exact (show n ∣ a * (2 * a) from ⟨2, by rw [hb]; ring⟩).trans this
  · have := L b a (n - 1) (by omega) h (by omega)
    rw [mul_comm, ← hb] at this
    exact this
