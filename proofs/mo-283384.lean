import OMAStatements.S_mo_283384

open OMA.S_mo_283384

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283384.main) := by
  intro hmain
  have hsimple : IsSimpleAddGroup (ZMod 2) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isSimpleAddGroup_of_prime_card (Nat.card_zmod 2)
  have hext1 : Extension (ZMod 2) (ZMod 4) (ZMod 2) := by
    let i : ZMod 2 →+ ZMod 4 :=
      { toFun := fun x => if x = 0 then 0 else 2
        map_zero' := by decide
        map_add' := by decide }
    let p : ZMod 4 →+ ZMod 2 :=
      { toFun := fun x => if x = 0 ∨ x = 2 then 0 else 1
        map_zero' := by decide
        map_add' := by decide }
    refine ⟨i, p, ?_, ?_, ?_⟩
    · decide
    · intro y
      fin_cases y
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · decide
  have hext2 : Extension (ZMod 2) (ZMod 2 × ZMod 2) (ZMod 2) := by
    refine ⟨AddMonoidHom.inl (ZMod 2) (ZMod 2), AddMonoidHom.snd (ZMod 2) (ZMod 2), ?_, ?_, ?_⟩
    · intro a b h
      exact congrArg Prod.fst h
    · intro y
      exact ⟨(0, y), rfl⟩
    · intro ⟨a, b⟩
      constructor
      · intro hb
        exact ⟨a, Prod.ext rfl hb.symm⟩
      · rintro ⟨n, h⟩
        exact (congrArg Prod.snd h).symm
  obtain ⟨e⟩ := hmain (ZMod 2) (ZMod 2) (ZMod 4) (ZMod 2 × ZMod 2) hext1 hext2 (ZMod 2)
  have e1 : H1Trivial (ZMod 4) (ZMod 2) ≃ ZMod 2 :=
    { toFun := fun f => f.1 1
      invFun := fun c => ⟨fun x => if x = 0 ∨ x = 2 then 0 else c, by
        fin_cases c <;> decide⟩
      left_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext
        funext x
        have h0 : f 0 = 0 := by
          have := hf 0 0
          simp only [add_zero] at this
          have hsub := congrArg (· - f 0) this
          simpa using hsub.symm
        have h2 : f 2 = 0 := by
          have h11 : f (1 + 1) = f 1 + f 1 := hf 1 1
          change f 2 = f 1 + f 1 at h11
          rw [h11]
          generalize f 1 = a
          fin_cases a <;> decide
        have h3 : f 3 = f 1 := by
          have h21 : f (2 + 1) = f 2 + f 1 := hf 2 1
          change f 3 = f 2 + f 1 at h21
          rw [h21, h2, zero_add]
        fin_cases x
        · exact h0.symm
        · rfl
        · exact h2.symm
        · exact h3.symm
      right_inv := fun _ => rfl }
  have e2 : H1Trivial (ZMod 2 × ZMod 2) (ZMod 2) ≃ (ZMod 2 × ZMod 2) :=
    { toFun := fun f => (f.1 (1, 0), f.1 (0, 1))
      invFun := fun c => ⟨fun x => (if x.1 = 0 then 0 else c.1) + (if x.2 = 0 then 0 else c.2), by
        rcases c with ⟨c1, c2⟩
        fin_cases c1 <;> fin_cases c2 <;> decide⟩
      left_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext
        funext ⟨x, y⟩
        have h00 : f (0, 0) = 0 := by
          have := hf (0, 0) (0, 0)
          simp only [Prod.mk_add_mk, add_zero] at this
          have hsub := congrArg (· - f (0, 0)) this
          simpa using hsub.symm
        have h11 : f (1, 1) = f (1, 0) + f (0, 1) := by
          have := hf (1, 0) (0, 1)
          simpa using this
        fin_cases x <;> fin_cases y
        · exact (add_zero _).trans h00.symm
        · exact zero_add _
        · exact add_zero _
        · exact h11.symm
      right_inv := by
        rintro ⟨c1, c2⟩
        fin_cases c1 <;> fin_cases c2 <;> rfl }
  have e24 : ZMod 2 ≃ ZMod 2 × ZMod 2 := e1.symm.trans (e.trans e2)
  have hcard := Fintype.card_congr e24
  simp at hcard
