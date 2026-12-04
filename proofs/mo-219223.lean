import OMAStatements.S_mo_219223

theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  apply Set.ssubset_iff_exists.mpr
  constructor
  · intro x hx i j hij
    exact hε.trans (hx i j hij)
  · let x : Fin 2 → ℝ := ![0, ε]
    refine ⟨x, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [x, Real.dist_eq, abs_of_nonneg hε.le, hε] at hij ⊢
    · intro hx
      have h := hx (0 : Fin 2) 1 (by decide)
      simp [x, Real.dist_eq, abs_of_nonneg hε.le] at h
