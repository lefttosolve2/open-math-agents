import OMAStatements.S_mo_380878

open OMA.S_mo_380878

theorem OMA.solution : type_of% @OMA.S_mo_380878.main := by
  constructor
  · refine ⟨1, by norm_num, ?_⟩
    intro q _ h i j
    by_cases hij : i = j
    · subst j
      simp
    · exact h i j hij
  · let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[0, 1], !₂[0, 0]]
    refine ⟨v, ?_, ?_⟩
    · intro i j _
      fin_cases i <;> fin_cases j <;>
        norm_num [p, v, PiLp.inner_apply, Fin.sum_univ_two, PiLp.toLp_apply, real_inner_comm]
    · rintro ⟨a, b, h⟩
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) (h 0)
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) (h 1)
      have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) (h 2)
      change (0 : ℝ) = a * 0 + b 1 at h0
      change (1 : ℝ) = a * 1 + b 1 at h1
      change (0 : ℝ) = a * 2 + b 1 at h2
      linarith
