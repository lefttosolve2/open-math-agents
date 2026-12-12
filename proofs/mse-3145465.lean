import OMAStatements.S_mse_3145465

/-!
# mse-3145465: soundness and completeness of the marking procedure

(1) Induction on `Marked`. An input clause is its own witness. If `x` satisfies `(i, b) :: C`, it
satisfies `C`. If `x` satisfies `C`, it satisfies `(i, x i) :: C`, which is one of the two merged
premises. (2) For any `x`, the 3-clause `[(0, x 0), (1, x 1), (2, x 2)]` has distinct variables, so it
is marked and satisfied by `x`, and (1) gives an input clause satisfied by `x`.
-/

-- Problem: Math.SE 3145465 (a marking procedure for covering assignments by clauses)
-- Credit: @SulkBash

open OMA.S_mse_3145465

theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  have part1 : ∀ C, Marked D C → ∀ x, satisfiesClause C x → ∃ A ∈ D, satisfiesClause A x := by
    intro C hC
    induction hC with
    | input hmem => exact fun x hx => ⟨_, hmem, hx⟩
    | child i b _ _ ih =>
      intro x hx
      exact ih x (fun l hl => hx l (List.mem_cons_of_mem _ hl))
    | merge i _ _ ih1 ih2 =>
      intro x hx
      cases hxi : x i
      · apply ih2 x
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hxi
        · exact hx l hl
      · apply ih1 x
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hxi
        · exact hx l hl
  refine ⟨part1, fun hall x => ?_⟩
  let i0 : Fin (n + 3) := ⟨0, by omega⟩
  let i1 : Fin (n + 3) := ⟨1, by omega⟩
  let i2 : Fin (n + 3) := ⟨2, by omega⟩
  have hnd : ([(i0, x i0), (i1, x i1), (i2, x i2)].map Prod.fst).Nodup := by
    simp [i0, i1, i2, Fin.ext_iff]
  apply part1 _ (hall _ rfl hnd) x
  intro l hl
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl
