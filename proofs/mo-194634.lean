import OMAStatements.S_mo_194634

namespace OMA.P_mo_194634

theorem solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x hφ
  refine ⟨?_, by ring⟩
  have h1 : HasDerivAt (fun y : ℝ => c * Real.exp (-φ y)) (c * (Real.exp (-φ x) * -d)) x :=
    ((hφ.fun_neg).exp).const_mul c
  rwa [show c * (Real.exp (-φ x) * -d) = -d * (c * Real.exp (-φ x)) by ring] at h1

end OMA.P_mo_194634

theorem OMA.solution : type_of% @OMA.S_mo_194634.main :=
  OMA.P_mo_194634.solution
