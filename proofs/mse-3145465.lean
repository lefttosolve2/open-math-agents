import OMAStatements.S_mse_3145465

open OMA.S_mse_3145465 in
theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  have part1 : ∀ C, Marked D C → ∀ x, satisfiesClause C x → ∃ A ∈ D, satisfiesClause A x := by
    intro C hC
    induction hC with
    | input h => exact fun x hx => ⟨_, h, hx⟩
    | child i b _ _ ih =>
      intro x hx
      exact ih x (fun l hl => hx l (List.mem_cons_of_mem _ hl))
    | merge i _ _ ih1 ih2 =>
      rename_i C _ _
      intro x hx
      cases hxi : x i with
      | true =>
        apply ih1 x
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hxi
        · exact hx l hl
      | false =>
        apply ih2 x
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hxi
        · exact hx l hl
  refine ⟨part1, ?_⟩
  intro hall x
  let i0 : Fin (n+3) := ⟨0, by omega⟩
  let i1 : Fin (n+3) := ⟨1, by omega⟩
  let i2 : Fin (n+3) := ⟨2, by omega⟩
  let C : Clause n := [(i0, x i0), (i1, x i1), (i2, x i2)]
  have hlen : C.length = 3 := rfl
  have hnd : (C.map Prod.fst).Nodup := by
    simp [C, i0, i1, i2, Fin.ext_iff]
  apply part1 C (hall C hlen hnd) x
  intro l hl
  simp only [C, List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl
