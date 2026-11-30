import OMAStatements.S_mo_472437

/- Mixi Andrew, MathOverflow question 472437. See also answer 472566.
   Singleton counterexample: the only comparison has exact fit. -/
open OMA.S_mo_472437

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472437.main) := by
  intro h
  let p : Fin 1 → Fin 1 → ℝ := fun _ _ => 1 / 2
  have hp : IsPreference (inferInstance : PartialOrder (Fin 1)) p := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      norm_num [p, Set.mem_Icc]
    · intro i j
      norm_num [p]
    · intro i
      rfl
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
  obtain ⟨c, hc, hb⟩ := h 1 inferInstance p hp
  have hz := hb (fun _ => 0)
  norm_num [loss, p, Real.sigmoid_zero] at hz
  exact (not_lt_of_ge hz) hc
