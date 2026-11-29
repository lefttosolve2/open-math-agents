import OMAStatements.S_mo_316946

open OMA.S_mo_316946
open scoped InnerProductSpace ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_316946.main := by
  intro H _ _ _ T k
  rintro _ ⟨lam, ⟨f, hf, hlam⟩, rfl⟩
  refine ⟨f, hf, fun j r => ?_⟩
  have h1 := hlam j r
  have h2 := hlam r j
  have h3 : ⟪f r, (ContinuousLinearMap.adjoint T) (f j)⟫_ℂ = conj ⟪f j, T (f r)⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  simp only [ContinuousLinearMap.add_apply, inner_add_right, h3, h1, h2]
  by_cases hjr : j = r
  · subst hjr; simp
  · have : r ≠ j := fun h => hjr h.symm
    simp [hjr, this]
