import OMAStatements.S_mse_3145465

open OMA.S_mse_3145465

theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  have hsound : ∀ C, Marked D C → ∀ x, satisfiesClause C x →
      ∃ A ∈ D, satisfiesClause A x := by
    intro C hC
    induction hC with
    | input hmem =>
        intro x hx
        exact ⟨_, hmem, hx⟩
    | child _i _b _hmarked _hlen ih =>
        intro x hx
        apply ih x
        intro l hl
        exact hx l (List.mem_cons_of_mem _ hl)
    | merge i _ht _hf iht ihf =>
        intro x hx
        cases hxi : x i with
        | false =>
            apply ihf x
            intro l hl
            rcases List.mem_cons.mp hl with rfl | hl
            · simpa using hxi
            · exact hx l hl
        | true =>
            apply iht x
            intro l hl
            rcases List.mem_cons.mp hl with rfl | hl
            · simpa using hxi
            · exact hx l hl
  refine ⟨hsound, ?_⟩
  intro hmark x
  let i0 : Fin (n + 3) := ⟨0, by omega⟩
  let i1 : Fin (n + 3) := ⟨1, by omega⟩
  let i2 : Fin (n + 3) := ⟨2, by omega⟩
  let C : Clause n := [(i0, x i0), (i1, x i1), (i2, x i2)]
  have hlen : C.length = 3 := by
    simp [C]
  have hnodup : (C.map Prod.fst).Nodup := by
    simp [C, i0, i1, i2, Fin.ext_iff]
  have hsat : satisfiesClause C x := by
    simp [satisfiesClause, C]
  exact hsound C (hmark C hlen hnodup) x hsat
