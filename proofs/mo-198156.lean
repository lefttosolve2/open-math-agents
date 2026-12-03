import OMAStatements.S_mo_198156

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa using h
  · intro x y hs
    refine ⟨by nlinarith, ?_⟩
    constructor
    · intro h
      have hy : y = 0 := by linarith
      rw [hy] at hs
      have hx : (x-1)*(x+1) = 0 := by nlinarith
      exact ⟨(mul_eq_zero.mp hx).imp (fun h => by linarith) (fun h => by linarith),hy⟩
    · rintro ⟨_,rfl⟩
      simp
