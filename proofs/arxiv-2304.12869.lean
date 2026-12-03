import OMAStatements.S_arxiv_2304_12869

open OMA.S_arxiv_2304_12869

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_12869.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ ρ σ p n m hp hn hm hpn ⟨d,hd⟩ he
  have hle : cyclotomic (p*n) ≤ cyclotomic (p*m) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    have h : Complex.exp (2 * ↑Real.pi * Complex.I / (↑(p*n) : ℂ)) =
        (Complex.exp (2 * ↑Real.pi * Complex.I / (↑(p*m) : ℂ)))^d := by
      rw [← Complex.exp_nat_mul]
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hd0 : (d : ℂ) ≠ 0 := by
        exact_mod_cast (show d ≠ 0 by intro e; simp [e] at hd; omega)
      congr 1
      rw [hd]
      push_cast
      field_simp <;> ring
    rw [Set.mem_singleton_iff.mp hz,h]
    have hm' : Complex.exp (2 * ↑Real.pi * Complex.I / (↑(p*m) : ℂ)) ∈ cyclotomic (p*m) := by
      unfold cyclotomic
      exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    exact pow_mem hm' d
  have h := congrArg (fun F => cyclotomic (p*m) ⊔ F) he
  simpa only [← sup_assoc,sup_eq_left.mpr hle] using h
