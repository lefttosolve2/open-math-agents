import OMAStatements.S_mo_436325

open OMA.S_mo_436325

theorem OMA.solution : type_of% @OMA.S_mo_436325.main := by
  intro n G _ _ ρ P Q x
  constructor
  · intro h y hy i
    have hp : MvPolynomial.eval y (P i) = 0 := by
      simpa using (h (fun _ => 0) hy : ∀ j,
        MvPolynomial.eval y (P j) = (fun _ : Fin n => (0 : ℂ)) j *
          MvPolynomial.eval y (Q j)) i
    have hq : MvPolynomial.eval y (P i) = MvPolynomial.eval y (Q i) := by
      simpa using (h (fun _ => 1) hy : ∀ j,
        MvPolynomial.eval y (P j) = (fun _ : Fin n => (1 : ℂ)) j *
          MvPolynomial.eval y (Q j)) i
    exact ⟨hp, hq.symm.trans hp⟩
  · intro h a y hy i
    obtain ⟨hp, hq⟩ := (h hy : ∀ j,
      MvPolynomial.eval y (P j) = 0 ∧ MvPolynomial.eval y (Q j) = 0) i
    simp [hp, hq]
