import OMAStatements.S_mo_515546

theorem OMA.solution : type_of% @OMA.S_mo_515546.main := by
  intro n k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk2, hkn⟩ := hk
  set p := k.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hple : p ≤ n := le_trans (Nat.minFac_le (by omega)) hkn
  constructor
  · intro h
    have h1 : p ∣ n.factorial := Nat.dvd_factorial hpp.pos hple
    have h2 : p ∣ n.factorial + k := dvd_add h1 hpk
    rcases h.eq_one_or_self_of_dvd p h2 with h3 | h3
    · exact hpp.one_lt.ne' h3
    · have : k < n.factorial + k := by have := Nat.factorial_pos n; omega
      have := Nat.le_of_dvd (by omega) hpk
      omega
  · intro h
    have h1 : p ∣ primorial n := by
      unfold primorial
      apply Finset.dvd_prod_of_mem
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hpp⟩
    have h2 : p ∣ primorial n + k := dvd_add h1 hpk
    rcases h.eq_one_or_self_of_dvd p h2 with h3 | h3
    · exact hpp.one_lt.ne' h3
    · have : k < primorial n + k := by have := primorial_pos n; omega
      have := Nat.le_of_dvd (by omega) hpk
      omega
