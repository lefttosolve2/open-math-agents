import OMAStatements.S_mo_402900
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.P_mo_402900

open OMA.S_mo_402900

private lemma not_dvd_of_prime_gt {m s p : ℕ} (hp : p.Prime) (hgt : p < m + s)
    (hprime : (m + s).Prime) : (m + s) % p ≠ 0 := by
  intro hmod
  have hdvd : p ∣ m + s := Nat.dvd_of_mod_eq_zero hmod
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h1 | hself
  · exact hp.ne_one h1
  · omega

theorem solution :
    ∀ m : ℕ, 7 ≤ m → (∀ s ∈ offsets, Nat.Prime (m + s)) →
      m % 2 = 0 ∧ m % 3 = 1 ∧ m % 5 = 3 ∧ m % 7 = 1 := by
  intro m hm h
  have h1 : (m + 1).Prime := h 1 (by decide)
  have h31 : (m + 31).Prime := h 31 (by decide)
  have h33 : (m + 33).Prime := h 33 (by decide)
  have h39 : (m + 39).Prime := h 39 (by decide)
  have h63 : (m + 63).Prime := h 63 (by decide)
  have h91 : (m + 91).Prime := h 91 (by decide)
  have h159 : (m + 159).Prime := h 159 (by decide)
  have h169 : (m + 169).Prime := h 169 (by decide)
  have h219 : (m + 219).Prime := h 219 (by decide)
  have h235 : (m + 235).Prime := h 235 (by decide)
  have h2_1 := not_dvd_of_prime_gt Nat.prime_two (by omega) h1
  have h3_1 := not_dvd_of_prime_gt Nat.prime_three (by omega) h1
  have h3_33 := not_dvd_of_prime_gt Nat.prime_three (by omega) h33
  have h5_1 := not_dvd_of_prime_gt Nat.prime_five (by omega) h1
  have h5_33 := not_dvd_of_prime_gt Nat.prime_five (by omega) h33
  have h5_39 := not_dvd_of_prime_gt Nat.prime_five (by omega) h39
  have h5_235 := not_dvd_of_prime_gt Nat.prime_five (by omega) h235
  have h7_1 := not_dvd_of_prime_gt (by decide : Nat.Prime 7) (by omega) h1
  have h7_31 := not_dvd_of_prime_gt (by decide : Nat.Prime 7) (by omega) h31
  have h7_33 := not_dvd_of_prime_gt (by decide : Nat.Prime 7) (by omega) h33
  have h7_39 := not_dvd_of_prime_gt (by decide : Nat.Prime 7) (by omega) h39
  have h7_63 := not_dvd_of_prime_gt (by decide : Nat.Prime 7) (by omega) h63
  have h7_159 := not_dvd_of_prime_gt (by decide : Nat.Prime 7) (by omega) h159
  have h7_219 := not_dvd_of_prime_gt (by decide : Nat.Prime 7) (by omega) h219
  omega

end OMA.P_mo_402900

theorem OMA.solution : type_of% @OMA.S_mo_402900.main :=
  OMA.P_mo_402900.solution
