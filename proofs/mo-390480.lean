import OMAStatements.S_mo_390480

theorem OMA.solution : type_of% @OMA.S_mo_390480.main := by
  intro p g hp hpg n
  unfold OMA.S_mo_390480.a
  congr 2
  have hcop : Nat.Coprime g p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpg))
  have hf : g ^ (p - 1) ≡ 1 [MOD p] := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at this
  have : g ^ (n + (p - 1)) ≡ g ^ n [MOD p] := by
    rw [pow_add]
    simpa using (Nat.ModEq.refl (g ^ n)).mul hf
  exact this
