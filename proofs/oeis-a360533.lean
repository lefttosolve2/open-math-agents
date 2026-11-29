import OMAStatements.S_oeis_a360533

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a360533.main) := by
  intro h
  have hinf := h 1 ⟨0, by norm_num⟩
  have hsub : {p : ℕ | p.Prime ∧ ∃ r c : ℕ, 1 ≤ r ∧ 1 ≤ c ∧
      (c : ℤ) - (r : ℤ) = 1 ∧ OMA.S_oeis_a360533.entry r c = p} ⊆ {2} := by
    intro p ⟨hp, r, c, hr, hc, hcr, he⟩
    have hc_eq : c = r + 1 := by omega
    subst hc_eq
    have he2 : OMA.S_oeis_a360533.entry r (r + 1) = 2 * (r * r) := by
      unfold OMA.S_oeis_a360533.entry
      have h1 : r + (r + 1) - 2 = 2 * r - 1 := by omega
      have h2 : r + (r + 1) - 1 = 2 * r := by omega
      rw [h1, h2]
      have hdiv : (2 * r - 1) * (2 * r) / 2 = (2 * r - 1) * r := by
        have : (2 * r - 1) * (2 * r) = (2 * r - 1) * r * 2 := by ring
        rw [this, Nat.mul_div_cancel _ (by norm_num)]
      rw [hdiv]
      have h2r : 1 ≤ 2 * r := by omega
      zify [h2r]
      ring
    rw [he2] at he
    have hdvd : 2 ∣ p := ⟨r * r, he.symm⟩
    have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    simp [hp2]
  exact hinf ((Set.finite_singleton 2).subset hsub)
