import OMAStatements.S_mo_390480

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hg n
  unfold OMA.S_mo_390480.a
  have hc : Nat.Coprime g p :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hg)
  have h1 : g ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hc
    rwa [Nat.totient_prime hp] at this
  have h2 : g ^ (n + (p - 1)) ≡ g ^ n * 1 [MOD p] := by
    rw [pow_add]; exact Nat.ModEq.mul_left _ h1
  have h3 : g ^ (n + (p - 1)) % p = g ^ n % p := by
    simpa [Nat.ModEq] using h2
  rw [h3]
