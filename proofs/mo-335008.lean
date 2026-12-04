import OMAStatements.S_mo_335008

namespace OMA.P_mo_335008

open OMA.S_mo_335008

theorem solution : type_of% @OMA.S_mo_335008.main := by
  let D : Diagram :=
    { stage := fun i => if (ofLex i).1 = 0 then {false} else Set.univ
      pointed := fun i => by
        by_cases h : (ofLex i).1 = 0
        · simp [h]
        · simp [h]
      inclusion := fun i j hij => by
        by_cases hi : (ofLex i).1 = 0
        · by_cases hj : (ofLex j).1 = 0
          · simp [hi, hj]
          · simp [hi, hj]
        · have hj : (ofLex j).1 ≠ 0 := by
            have hle : (ofLex i).1 ≤ (ofLex j).1 := by
              rcases (Prod.Lex.le_iff.mp hij) with hlt | ⟨heq, _⟩
              · exact hlt.le
              · exact heq.le
            intro hj0
            rw [hj0] at hle
            exact hi (Fin.le_zero_iff.mp hle)
          simp [hi, hj]
      factorsAtSuccessor := fun i => by
        dsimp only [next]
        simp }
  refine ⟨D, fun hsurj => ?_⟩
  let target : Quot (Transition D) :=
    Quot.mk _ ⟨toLex ((1 : Fin 2), (0 : ℕ)), ⟨true, by simp [D]⟩⟩
  obtain ⟨x, hx⟩ := hsurj target
  let invariant : Quot (Transition D) → Bool :=
    Quot.lift (fun v : Vertex D => v.2.val) (fun _ _ h => h.2)
  have hval := congrArg invariant hx
  have hfalse : x.val = false := by
    have hmem := x.property
    simp [D, first] at hmem
    exact hmem
  dsimp only [componentAtFirst, target, invariant] at hval
  rw [hfalse] at hval
  exact Bool.noConfusion hval

end OMA.P_mo_335008

theorem OMA.solution : type_of% @OMA.S_mo_335008.main :=
  OMA.P_mo_335008.solution
