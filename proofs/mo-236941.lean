import OMAStatements.S_mo_236941

open OMA.S_mo_236941

theorem OMA.solution : type_of% @OMA.S_mo_236941.main := by
  intro G _ S H K h _ _
  let p := Subgroup.quotientMapOfLE h
  have hp (g : G) (a : G ⧸ H) : p (g • a) = g • p a := by
    induction a using Quotient.inductionOn
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro b
    induction b using Quotient.inductionOn with
    | h x => exact ⟨QuotientGroup.mk x, rfl⟩
  · intro r a b
    rintro ⟨w, hr, hw, rfl⟩
    exact ⟨w, hr, hw, (hp _ _).symm⟩
  · constructor
    · rintro ⟨A, B, _, hab⟩
      refine ⟨B, fun a b heq => ?_⟩
      have hzero : Reach S K 0 (p a) (p b) :=
        ⟨[], by simp, by simp, by simpa using heq⟩
      simpa using hab 0 a b hzero
    · rintro ⟨D, hD⟩
      refine ⟨1, D, le_rfl, ?_⟩
      rintro r a b ⟨w, hr, hw, hwb⟩
      have heq : p (w.prod • a) = p b := (hp _ _).trans hwb
      obtain ⟨u, hu, hus, hub⟩ := hD _ _ heq
      refine ⟨u ++ w, ?_, ?_, ?_⟩
      · simp only [List.length_append, one_mul]
        omega
      · intro s hs
        exact (List.mem_append.mp hs).elim (hus s) (hw s)
      · rw [List.prod_append, mul_smul, hub]
