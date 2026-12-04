import OMAStatements.S_mo_439858

theorem OMA.solution : type_of% @OMA.S_mo_439858.main := by
  intro n D e f P hP hz
  refine ⟨MvPolynomial.rename e P, ?_, fun z => ?_⟩
  · intro h
    apply hP
    exact MvPolynomial.rename_injective e e.injective (by rw [h, map_zero])
  · rw [MvPolynomial.eval_rename]
    exact hz z
