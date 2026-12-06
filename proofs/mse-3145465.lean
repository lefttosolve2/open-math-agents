import OMAStatements.S_mse_3145465

open OMA.S_mse_3145465

theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  have hsound : ∀ C, Marked D C → ∀ x, satisfiesClause C x → ∃ A ∈ D, satisfiesClause A x := by
    intro C hM
    induction hM with
    | input h =>
      intro x hx
      exact ⟨_, h, hx⟩
    | child i b _ _ ih =>
      intro x hx
      exact ih x (fun l hl => hx l (List.mem_cons_of_mem _ hl))
    | merge i _ _ ihT ihF =>
      intro x hx
      cases hxi : x i
      · apply ihF x
        intro l hl
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact hxi
        · exact hx l hl
      · apply ihT x
        intro l hl
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact hxi
        · exact hx l hl
  refine ⟨hsound, ?_⟩
  intro hmark x
  let c0 : Fin (n + 3) := ⟨0, by omega⟩
  let c1 : Fin (n + 3) := ⟨1, by omega⟩
  let c2 : Fin (n + 3) := ⟨2, by omega⟩
  let C : Clause n := [(c0, x c0), (c1, x c1), (c2, x c2)]
  have hlen : C.length = 3 := rfl
  have hnodup : (C.map Prod.fst).Nodup := by
    dsimp [C]
    have h01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp only [c0, c1, Fin.val_mk] at this; omega
    have h02 : c0 ≠ c2 := fun h => by have := congrArg Fin.val h; simp only [c0, c2, Fin.val_mk] at this; omega
    have h12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; simp only [c1, c2, Fin.val_mk] at this; omega
    simp [List.nodup_cons, h01, h02, h12]
  refine hsound C (hmark C hlen hnodup) x ?_
  intro l hl
  dsimp [C] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl
