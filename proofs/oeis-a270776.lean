import OMAStatements.S_oeis_a270776

theorem OMA.solution : type_of% @OMA.S_oeis_a270776.main := by
  intro n k ε hn _ _ _ _
  have hne : {q : ℕ | q.Prime ∧ n ^ (q - 1) % q ^ 2 ≠ 1}.Nonempty := by
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    refine ⟨n.minFac, hp, ?_⟩
    have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
    generalize n.minFac = q at hp hdvd ⊢
    by_cases h2 : q = 2
    · subst h2
      norm_num
      omega
    · have h3 : 3 ≤ q := by
        have := hp.two_le
        omega
      have h4 : q ^ 2 ∣ n ^ (q - 1) :=
        (pow_dvd_pow q (by omega : 2 ≤ q - 1)).trans (pow_dvd_pow_of_dvd hdvd (q - 1))
      intro h
      have := Nat.mod_eq_zero_of_dvd h4
      omega
  exact ⟨sInf {q : ℕ | q.Prime ∧ n ^ (q - 1) % q ^ 2 ≠ 1}, Nat.sInf_mem hne,
    fun q hq => Nat.sInf_le hq⟩
