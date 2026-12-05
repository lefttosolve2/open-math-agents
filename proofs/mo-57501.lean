import OMAStatements.S_mo_57501
open OMA.S_mo_57501

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, h2, h3⟩
  have qi_sq : qi*qi = -1 := by
    change (⟨0,1,0,0⟩ : QuaternionAlgebra ℚ (-1) 0 (-1)) * ⟨0,1,0,0⟩ = ⟨-1,0,0,0⟩
    rw [QuaternionAlgebra.mk_mul_mk]
    norm_num
  have qeq : q = -1 := by simpa [qi_sq] using h3
  subst q
  have bad := congrArg QuaternionAlgebra.re h1
  change ((⟨0,0,1,0⟩ : QuaternionAlgebra ℚ (-1) 0 (-1)) * ⟨0,0,1,0⟩ * ⟨-1,0,0,0⟩).re =
    ((⟨0,0,1,0⟩ : QuaternionAlgebra ℚ (-1) 0 (-1)) * ⟨0,1,0,0⟩ * (⟨0,0,1,0⟩ * ⟨0,1,0,0⟩)).re at bad
  simp only [QuaternionAlgebra.mk_mul_mk] at bad
  norm_num at bad