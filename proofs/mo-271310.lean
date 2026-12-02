import OMAStatements.S_mo_271310

theorem OMA.solution : type_of% @OMA.S_mo_271310.main := by
  intro k _ p hsym
  refine ⟨p.coeff 0, ?_⟩
  ext d
  by_cases hd : d = 0
  · subst hd
    simp [MvPolynomial.coeff_C]
  · simp only [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
    by_contra hne
    have hsupp : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
    have hex : ∃ i : ℕ, d i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd (Finsupp.ext hall)
    obtain ⟨i, hi⟩ := hex
    let j : ℕ := (insert i p.vars).sup id + 1
    have hj_not_mem : j ∉ p.vars := by
      intro hmem
      have hle : j ≤ (insert i p.vars).sup id :=
        Finset.le_sup (f := id) (Finset.mem_insert_of_mem hmem)
      omega
    let d' : ℕ →₀ ℕ := Finsupp.mapDomain (Equiv.swap i j) d
    have hcoeff : p.coeff d' = p.coeff d := by
      calc p.coeff d'
          = (MvPolynomial.rename (Equiv.swap i j) p).coeff d' := by rw [hsym i j]
        _ = p.coeff d := MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap i j).injective p d
    have hsupp' : d' ∈ p.support := MvPolynomial.mem_support_iff.mpr (hcoeff.symm ▸ hne)
    have hdj : d' j ≠ 0 := by
      have hval : d' j = d i := by
        simpa [d'] using Finsupp.mapDomain_apply (Equiv.swap i j).injective d i
      rw [hval]
      exact hi
    have hj_vars : j ∈ p.vars := by
      rw [MvPolynomial.mem_vars]
      exact ⟨d', hsupp', Finsupp.mem_support_iff.mpr hdj⟩
    exact hj_not_mem hj_vars
