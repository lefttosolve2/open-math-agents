import OMAStatements.S_mo_335008

-- Proof against a statement another account has sent (pull request 155064); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335008.main)`.

open OMA.S_mo_335008 in
theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  let st : Index → Set Bool := fun i => if (ofLex i).1 = 0 then {false} else Set.univ
  have hmono : Monotone st := by
    intro i j hij
    simp only [st]
    by_cases hi : (ofLex i).1 = 0
    · rw [if_pos hi]
      split_ifs <;> simp
    · rw [if_neg hi]
      have hj : (ofLex j).1 ≠ 0 := by
        intro hj
        have h1 : (ofLex i).1 ≤ (ofLex j).1 := (Prod.Lex.le_iff.mp hij).elim (fun h => h.le) (fun h => h.1.le)
        rw [hj] at h1
        exact hi (Fin.le_zero_iff.mp h1)
      rw [if_neg hj]
  let D : Diagram :=
    { stage := st
      pointed := fun i => by simp only [st]; split_ifs <;> simp
      inclusion := hmono
      factorsAtSuccessor := fun i => by simp only [st, next, ofLex_toLex]; exact subset_refl _ }
  refine ⟨D, fun hsurj => ?_⟩
  let val : Quot (Transition D) → Bool := Quot.lift (fun v => v.2.val) (fun a b h => h.2)
  have hj : true ∈ D.stage (toLex (1, 0)) := by simp [D, st]
  obtain ⟨x, hx⟩ := hsurj (Quot.mk _ ⟨toLex (1, 0), ⟨true, hj⟩⟩)
  have h1 := congrArg val hx
  simp only [val, componentAtFirst] at h1
  have hxf : x.val = false := by
    have := x.2
    simpa [D, st, first] using this
  rw [hxf] at h1
  exact Bool.false_ne_true h1
