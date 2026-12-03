import OMAStatements.S_mo_439858

theorem OMA.solution : type_of% @OMA.S_mo_439858.main := by
  intro n D e f P hP heval
  refine ⟨MvPolynomial.rename e P, ?_, ?_⟩
  · intro h0
    apply hP
    exact MvPolynomial.rename_injective e e.injective (by rw [h0, map_zero])
  · intro z
    rw [MvPolynomial.eval_rename]
    exact heval z
