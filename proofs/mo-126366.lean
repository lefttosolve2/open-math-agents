import OMAStatements.S_mo_126366

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp hpa
  have hc : Nat.Coprime a p := (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
  have h := Nat.ModEq.pow_totient hc
  rwa [Nat.totient_prime hp] at h
