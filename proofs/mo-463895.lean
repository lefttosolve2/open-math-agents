import OMAStatements.S_mo_463895

/-!
`M q = !![0, 1; q, 0]` squares to `q • 1` by a direct computation. If `a • 1 + b • M q = 0`, the
entries `(0, 0)` and `(0, 1)` of this matrix are `a` and `b`, so both vanish.
-/

open OMA.S_mo_463895

theorem OMA.solution : type_of% @OMA.S_mo_463895.main := by
  intro q
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · intro a b h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [M] at h00 h01
    exact ⟨h00, h01⟩
