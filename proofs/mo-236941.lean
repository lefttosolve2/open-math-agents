import OMAStatements.S_mo_236941

open OMA.S_mo_236941

theorem OMA.solution : type_of% @OMA.S_mo_236941.main := by
  intro G _ S H K h _ _
  let p := Subgroup.quotientMapOfLE h
  have project (g : G) (x : G ⧸ H) : p (g • x) = g • p x := by
    induction x using Quotient.inductionOn with
    | _ x => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro y
    induction y using Quotient.inductionOn with
    | _ g => exact ⟨(g : G ⧸ H), rfl⟩
  · rintro r a b ⟨w, hw, hs, rfl⟩
    exact ⟨w, hw, hs, (project w.prod a).symm⟩
  · constructor
    · rintro ⟨A, B, _, bound⟩
      refine ⟨B, ?_⟩
      intro a b hab
      have hz : Reach S K 0 (p a) (p b) :=
        ⟨[], by simp, by simp, by simpa using hab⟩
      simpa using bound 0 a b hz
    · rintro ⟨D, fiber⟩
      refine ⟨1, D, by decide, ?_⟩
      rintro r a b ⟨w, hw, hs, he⟩
      obtain ⟨v, hv, ht, hend⟩ :=
        fiber (w.prod • a) b ((project w.prod a).trans he)
      refine ⟨v ++ w, ?_, ?_, ?_⟩
      · simp only [List.length_append, Nat.one_mul]
        omega
      · intro s hmem
        exact (List.mem_append.mp hmem).elim (ht s) (hs s)
      · simpa only [List.prod_append, mul_smul] using hend
