import OMAStatements.S_arxiv_2202_05706

open OMA.S_arxiv_2202_05706 SimpleGraph

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706.main := by
  intro V _ T w lv _ _
  refine ⟨?_, ?_⟩
  · let φ : compatibility w lv ≃g
        inversionGraph (fun i => (Fintype.card V : ℤ) - lv (w.symm i)) :=
      { toEquiv := w
        map_rel_iff' := by
          intro u v
          simp only [compatibility, inversionGraph, Equiv.symm_apply_apply]
          omega }
    exact ⟨φ, fun _ => rfl⟩
  · intro root parent hlv hproot _ _
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
    constructor
    · rintro ⟨h1, _, hdesc, hadj, hcmp⟩
      refine ⟨h1, hdesc, ?_, hadj⟩
      rcases hcmp with hlt | ⟨heq, hlvlt⟩
      · exact hlt
      · have hp : p.2 = p.1 := w.injective heq
        rw [hp] at hlvlt
        exact absurd hlvlt (lt_irrefl _)
    · rintro ⟨h1, hdesc, hlt, hadj⟩
      refine ⟨h1, ?_, hdesc, hadj, Or.inl hlt⟩
      intro hp2
      rcases hdesc with ⟨k, _, hk⟩
      rw [hp2, Function.iterate_fixed hproot k] at hk
      exact h1 hk.symm
