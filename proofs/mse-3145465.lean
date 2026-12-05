import OMAStatements.S_mse_3145465

open OMA.S_mse_3145465

private theorem sound {n : ℕ} {D : List (Clause n)} {C : Clause n} (h : Marked D C)
    (x : Fin (n+3) → Bool) (hx : satisfiesClause C x) : ∃ A ∈ D, satisfiesClause A x := by
  induction h with
  | input h => exact ⟨_,h,hx⟩
  | child i b h hlen ih =>
    exact ih (fun l hl => hx l (List.mem_cons_of_mem _ hl))
  | @merge C i ht hf iht ihf =>
    have hcons (b : Bool) (he : x i = b) : satisfiesClause ((i,b)::C) x := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact he
      · exact hx l hl
    cases hxi : x i
    · exact ihf (hcons false hxi)
    · exact iht (hcons true hxi)

theorem OMA.solution : type_of% @OMA.S_mse_3145465.main := by
  intro n D
  refine ⟨fun C h x hx => sound h x hx,?_⟩
  intro h x
  let a : Fin (n+3) := ⟨0,by omega⟩
  let b : Fin (n+3) := ⟨1,by omega⟩
  let c : Fin (n+3) := ⟨2,by omega⟩
  let C : Clause n := [(a,x a),(b,x b),(c,x c)]
  have hn : (C.map Prod.fst).Nodup := by
    simp [C,a,b,c,Fin.mk.injEq]
  apply sound (h C rfl hn) x
  intro l hl
  simp [C] at hl
  rcases hl with rfl | rfl | rfl <;> rfl