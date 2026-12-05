import OMAStatements.S_mo_455736

-- Problem: mo-455736
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hm hpl
  by_contra hcon
  push_neg at hcon
  obtain ⟨h2, h3⟩ := hcon
  have h3' : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3' with h | h
  · have hd : 3 ∣ 2*p+1 := by omega
    have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpl).1 hd
    omega
  · have hd : 3 ∣ 2*p-1 := by omega
    have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hm).1 hd
    omega
