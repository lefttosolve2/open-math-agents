import OMAStatements.S_mo_390480

open OMA.S_mo_390480

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hg n
  have hcop : Nat.Coprime g p := by
    show Nat.gcd g p = 1
    rcases hp.eq_one_or_self_of_dvd (Nat.gcd g p) (Nat.gcd_dvd_right g p) with h | h
    · exact h
    · exfalso
      apply hg
      rw [← h]
      exact Nat.gcd_dvd_left g p
  have hfermat_eq : g ^ (p - 1) % p = 1 % p := by
    have hEuler : g ^ Nat.totient p ≡ 1 [MOD p] := Nat.ModEq.pow_totient hcop
    have htot : Nat.totient p = p - 1 := Nat.totient_prime hp
    rw [htot] at hEuler
    simpa [Nat.ModEq] using hEuler
  have hmod : g ^ (n + (p - 1)) % p = g ^ n % p := by
    calc
      g ^ (n + (p - 1)) % p = (g ^ n * g ^ (p - 1)) % p := by rw [pow_add]
      _ = (g ^ n % p * (g ^ (p - 1) % p)) % p := by rw [Nat.mul_mod]
      _ = (g ^ n % p * (1 % p)) % p := by rw [hfermat_eq]
      _ = (g ^ n % p * 1) % p := by rw [Nat.mod_eq_of_lt hp.one_lt]
      _ = (g ^ n % p) % p := by rw [mul_one]
      _ = g ^ n % p := Nat.mod_mod _ _
  unfold OMA.S_mo_390480.a
  rw [hmod]
