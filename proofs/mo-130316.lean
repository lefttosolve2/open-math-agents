import OMAStatements.S_mo_130316

/-!
# Arithmetic obstruction to 3^a - 2^b
Credit (first proof): @jaredwilder
-/

theorem OMA.solution : type_of% @OMA.S_mo_130316.main := by
  intro a b n ha hb he
  have := Nat.odd_iff.1 (Odd.pow (by decide : Odd 3) : Odd (3 ^ a))
  have := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hb.ne')
  have := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 ha.ne')
  have := mt (Nat.prime_three.dvd_of_dvd_pow (n := b) (m := 2)) (by omega)
  omega
