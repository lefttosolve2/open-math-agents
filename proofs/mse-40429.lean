import OMAStatements.S_mse_40429
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_40429.main := by
  refine ⟨?_, ?_⟩
  · intro p hp h5
    have n2 : p % 2 ≠ 0 := fun h => by
      have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
      omega
    have n3 : p % 3 ≠ 0 := fun h => by
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have n5 : p % 5 ≠ 0 := fun h => by
      have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)
      omega
    have m16 : p ^ 4 % 16 = 1 := by
      have key : ∀ r < 16, r % 2 ≠ 0 → r ^ 4 % 16 = 1 := by decide
      rw [Nat.pow_mod]
      apply key _ (Nat.mod_lt _ (by norm_num))
      rwa [Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 16)]
    have m3 : p ^ 4 % 3 = 1 := by
      have key : ∀ r < 3, r ≠ 0 → r ^ 4 % 3 = 1 := by decide
      rw [Nat.pow_mod]
      exact key _ (Nat.mod_lt _ (by norm_num)) n3
    have m5 : p ^ 4 % 5 = 1 := by
      have key : ∀ r < 5, r ≠ 0 → r ^ 4 % 5 = 1 := by decide
      rw [Nat.pow_mod]
      exact key _ (Nat.mod_lt _ (by norm_num)) n5
    apply Nat.dvd_of_mod_eq_zero
    generalize p ^ 4 = q at m16 m3 m5 ⊢
    omega
  · intro d hd
    have a : d ∣ 2400 := by simpa using hd 7 (by norm_num) (by norm_num)
    have b : d ∣ 14640 := by simpa using hd 11 (by norm_num) (by norm_num)
    have c : d ∣ Nat.gcd 2400 14640 := Nat.dvd_gcd a b
    rw [show Nat.gcd 2400 14640 = 240 by norm_num] at c
    exact Nat.le_of_dvd (by norm_num) c
