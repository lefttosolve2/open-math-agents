import OMAStatements.S_mse_804499
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_804499.main := by
  have hF := Nat.factorial_mul_descFactorial (show 20 ≤ 200 by norm_num)
  rw [show 200 - 20 = 180 from rfl] at hF
  have hX : Nat.factorial 200 / Nat.factorial 180 = Nat.descFactorial 200 20 := by
    rw [← hF]
    exact Nat.mul_div_cancel_left _ (Nat.factorial_pos _)
  have hdiv : Nat.descFactorial 200 20 ∣ Nat.factorial 200 := Dvd.intro_left _ hF
  have hp199 : Nat.Prime 199 := by norm_num
  rw [hX]
  refine ⟨?_, hp199, ?_, ?_⟩
  · rw [Nat.minFac_eq_two_iff]
    refine ⟨100 * Nat.descFactorial 199 19, ?_⟩
    rw [show (200 : ℕ) = 199 + 1 from rfl, show (20 : ℕ) = 19 + 1 from rfl, Nat.succ_descFactorial_succ]
    ring
  · have h199 : 199 ∣ Nat.factorial 200 := (Nat.Prime.dvd_factorial hp199).mpr (by norm_num)
    rw [← hF] at h199
    rcases (Nat.Prime.dvd_mul hp199).mp h199 with h | h
    · have := (Nat.Prime.dvd_factorial hp199).mp h
      omega
    · exact h
  · intro p hp hpd
    have h200 := (Nat.Prime.dvd_factorial hp).mp (hpd.trans hdiv)
    by_contra hc
    have e : p = 200 := by omega
    subst e
    norm_num at hp
