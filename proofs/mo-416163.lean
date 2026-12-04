import OMAStatements.S_mo_416163

open OMA.S_mo_416163

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  constructor
  · intro g a hg
    have h₁ : hyper (act1 g a) = g.det ^ 2 * hyper a := by
      simp only [hyper, act1, Fin.sum_univ_two, Matrix.det_fin_two]
      ring
    have h₂ : hyper (act2 g a) = g.det ^ 2 * hyper a := by
      simp only [hyper, act2, Fin.sum_univ_two, Matrix.det_fin_two]
      ring
    have h₃ : hyper (act3 g a) = g.det ^ 2 * hyper a := by
      simp only [hyper, act3, Fin.sum_univ_two, Matrix.det_fin_two]
      ring
    simpa only [hg, one_pow, one_mul] using And.intro h₁ (And.intro h₂ h₃)
  · let b : Tensor := fun i j k => if i = j ∧ j = k then 1 else 0
    refine ⟨fun _ _ _ => 0, b, ?_⟩
    norm_num [hyper, b]
