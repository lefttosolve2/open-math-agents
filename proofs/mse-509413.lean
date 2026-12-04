import OMAStatements.S_mse_509413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_509413.main := by
  intro n hn
  have key : Nat.factorial (3 * n) = Nat.choose (3 * n) n * Nat.choose (2 * n) n * (Nat.factorial n) ^ 3 := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have e1 : 3 * n - n = 2 * n := by omega
    have e2 : 2 * n - n = n := by omega
    rw [e1] at h1
    rw [e2] at h2
    rw [← h1, ← h2]
    ring
  rw [key, Nat.mul_div_cancel _ (pow_pos (Nat.factorial_pos n) 3)]
  have h3 : 3 ∣ Nat.choose (3 * n) n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hs := Nat.add_one_mul_choose_eq (3 * k + 2) k
    have e : 3 * (k + 1) = 3 * k + 2 + 1 := by ring
    rw [e]
    have hk : Nat.choose (3 * k + 2 + 1) (k + 1) = 3 * Nat.choose (3 * k + 2) k := by
      have hpos : 0 < k + 1 := by omega
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [← hs]
      ring
    rw [hk]
    exact Dvd.intro _ rfl
  have h2 : 2 ∣ Nat.choose (2 * n) n := by
    have h := Nat.two_dvd_centralBinom_of_one_le hn
    rwa [Nat.centralBinom_eq_two_mul_choose] at h
  obtain ⟨x, hx⟩ := h3
  obtain ⟨y, hy⟩ := h2
  rw [hx, hy]
  exact ⟨x * y, by ring⟩
