import OMAStatements.S_oeis_a253108

-- Problem: oeis-a253108
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a253108.main := by
  intro k hk hp
  have hbig : 49 ≤ OMA.S_oeis_a253108.P k := by
    unfold OMA.S_oeis_a253108.P
    have h1 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
    have h2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
    omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hd : 5 ∣ OMA.S_oeis_a253108.P k := by
      obtain ⟨q, rfl⟩ : ∃ q, k = 5 * q + 3 := ⟨k / 5, by omega⟩
      exact ⟨100*q^3 + 250*q^2 + 212*q + 61, by unfold OMA.S_oeis_a253108.P; ring⟩
    have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 hd
    omega
  · have hd : 7 ∣ OMA.S_oeis_a253108.P k := by
      obtain ⟨q, rfl⟩ : ∃ q, k = 7 * q + 1 := ⟨k / 7, by omega⟩
      exact ⟨196*q^3 + 182*q^2 + 60*q + 7, by unfold OMA.S_oeis_a253108.P; ring⟩
    have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 hd
    omega
  · have hd : 11 ∣ OMA.S_oeis_a253108.P k := by
      obtain ⟨q, rfl⟩ : ∃ q, k = 11 * q := ⟨k / 11, by omega⟩
      exact ⟨484*q^3 + 154*q^2 + 20*q + 1, by unfold OMA.S_oeis_a253108.P; ring⟩
    have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 hd
    omega
