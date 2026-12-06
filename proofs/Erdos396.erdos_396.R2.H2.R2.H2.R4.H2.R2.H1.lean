import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R2.H1 := by
  intro n k p hkn hkp hp hdvd
  rw [Nat.descFactorial_eq_prod_range] at hdvd
  obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hdvd
  rw [Finset.mem_range] at hj
  obtain ⟨q, hq⟩ := hpj
  have hjk : j ≤ k := by omega
  have hn : n = p * q + j := by rw [← hq]; omega
  have hjp : j < p := by omega
  have hp0 : 0 < p := hp.pos
  have hdiv : n / p = q := by
    rw [hn, Nat.mul_add_div hp0, Nat.div_eq_of_lt hjp, add_zero]
  have hmod : n % p = j := by
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hjp]
  refine ⟨j, hjk, q, hn, ?_⟩
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | zero =>
      left
      simpa [hmod] using hr
    | succ s =>
      right
      refine ⟨s, ?_⟩
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, hdiv] at hr
  · rintro (h | ⟨s, hs⟩)
    · exact ⟨0, by simpa [hmod] using h⟩
    · refine ⟨s + 1, ?_⟩
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
