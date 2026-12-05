import OMAStatements.S_mse_468062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_468062.main := by
  intro n hn hnp
  have L : ∀ a b N : ℕ, 0 < a → a < b → b ≤ N → a * b ∣ Nat.factorial N := by
    intro a b N ha hab hbN
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have h1 : a ∣ Nat.factorial c := Nat.dvd_factorial ha (by omega)
    have h2 : a * (c + 1) ∣ Nat.factorial (c + 1) := by
      rw [Nat.factorial_succ, mul_comm (c + 1)]
      exact mul_dvd_mul h1 dvd_rfl
    exact h2.trans (Nat.factorial_dvd_factorial hbN)
  have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hsq : (Nat.minFac n) ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  generalize Nat.minFac n = p at hp hsq hm
  subst hm
  have hp2 := hp.two_le
  have hpm : p ≤ m := by nlinarith
  rcases Nat.lt_or_ge p m with h | h
  · have hm1 : m + 1 ≤ p * m := by nlinarith
    exact L p m (p * m - 1) hp.pos h (by omega)
  · obtain rfl : m = p := le_antisymm h hpm
    have hp3 : 3 ≤ m := by nlinarith
    have h3 : 2 * m + 1 ≤ m * m := by nlinarith
    have hd : m * m ∣ m * (2 * m) := ⟨2, by ring⟩
    exact hd.trans (L m (2 * m) (m * m - 1) (by omega) (by omega) (by omega))
