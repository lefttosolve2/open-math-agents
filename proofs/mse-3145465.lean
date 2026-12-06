import OMAStatements.S_mse_3145465

open OMA.S_mse_3145465

theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  have hsound : ∀ C, Marked D C → ∀ x, satisfiesClause C x → ∃ A ∈ D, satisfiesClause A x := by
    intro C hM
    induction hM with
    | input hmem =>
      exact fun x hx => ⟨_, hmem, hx⟩
    | child i b _ _ ih =>
      intro x hx
      exact ih x (fun l hl => hx l (List.mem_cons_of_mem _ hl))
    | merge i _ _ ihT ihF =>
      intro x hx
      cases hxi : x i
      · exact ihF x fun l hl => by
          rcases List.mem_cons.mp hl with rfl | hl
          · exact hxi
          · exact hx l hl
      · exact ihT x fun l hl => by
          rcases List.mem_cons.mp hl with rfl | hl
          · exact hxi
          · exact hx l hl
  refine ⟨hsound, fun hall x => ?_⟩
  let i0 : Fin (n + 3) := ⟨0, by omega⟩
  let i1 : Fin (n + 3) := ⟨1, by omega⟩
  let i2 : Fin (n + 3) := ⟨2, by omega⟩
  let C : Clause n := [(i0, x i0), (i1, x i1), (i2, x i2)]
  have hnodup : (C.map Prod.fst).Nodup := by
    simp [C, i0, i1, i2, Fin.ext_iff]
  have hsat : satisfiesClause C x := by
    intro l hl
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> rfl
  exact hsound C (hall C rfl hnodup) x hsat
