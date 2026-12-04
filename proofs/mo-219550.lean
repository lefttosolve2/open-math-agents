import OMAStatements.S_mo_219550

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro d hd h5 h7
  have h3 : 3 ∣ d := by
    rw [Nat.dvd_iff_mod_eq_zero]
    by_contra hn
    have hrem : d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hrem with hrem | hrem
    · have hdiv : 3 ∣ 5 + d := by omega
      have heq := (Nat.dvd_prime_two_le h5 (by decide : 2 ≤ 3)).mp hdiv
      omega
    · have hdiv : 3 ∣ 7 + d := by omega
      have heq := (Nat.dvd_prime_two_le h7 (by decide : 2 ≤ 3)).mp hdiv
      omega
  exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp hd) h3
