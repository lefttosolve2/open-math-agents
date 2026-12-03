import OMAStatements.S_mo_219223

open OMA.S_mo_219223 in
theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  apply Set.ssubset_iff_exists.mpr
  refine ⟨fun x hx i j hij => hε.trans (hx i j hij), ?_⟩
  let x : Fin 2 → ℝ := ![0, ε / 2]
  refine ⟨x, ?_, ?_⟩
  · have hp : 0 < ε / 2 := by positivity
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x, Real.dist_eq, abs_of_pos hp, hε.ne']
  · intro hx
    have h := hx 0 1 (by decide)
    simp [x, Real.dist_eq, abs_of_nonneg (show 0 ≤ ε / 2 by positivity)] at h
    linarith
