import OMAStatements.S_mse_1838130
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1838130.main := by
  intro a b ha _
  have ha0 : 0 < a := ha.pos
  have h1 := Nat.gcd_dvd_left (2 ^ a + 1) (2 ^ (Nat.gcd a b) - 1)
  have h2 := Nat.gcd_dvd_right (2 ^ a + 1) (2 ^ (Nat.gcd a b) - 1)
  have h3 : 2 ^ (Nat.gcd a b) - 1 ∣ 2 ^ a - 1 := by
    have := Nat.sub_dvd_pow_sub_pow (2 ^ (Nat.gcd a b)) 1 (a / Nat.gcd a b)
    rwa [one_pow, ← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)] at this
  generalize Nat.gcd (2 ^ a + 1) (2 ^ (Nat.gcd a b) - 1) = g at h1 h2 ⊢
  have h4 := h2.trans h3
  have hp : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have e : 2 ^ a + 1 = (2 ^ a - 1) + 2 := by omega
  rw [e] at h1
  have h5 : g ∣ 2 := (Nat.dvd_add_right h4).mp h1
  have h6 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  rcases (Nat.dvd_prime Nat.prime_two).mp h5 with h | h
  · exact h
  · subst h
    exfalso
    rw [← e] at h1
    omega
