import OMAStatements.S_arxiv_1812_03714

private inductive Two : Type
  | a
  | b
  deriving DecidableEq

private instance : Fintype Two where
  elems := {Two.a, Two.b}
  complete := fun x => by cases x <;> simp

private instance : PartialOrder Two where
  le := Eq
  lt := fun _ _ => False
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ h1 h2 => h1.trans h2
  le_antisymm := fun _ _ h _ => h
  lt_iff_le_not_ge := fun x y => by
    constructor
    · intro h; exact h.elim
    · rintro ⟨rfl, hne⟩; exact hne rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro hmain
  have hiff := hmain Two
  have hrhs : ∀ f g : Two, (∃ j : Two, IsLUB ({f, g} : Set Two) j) ∨
      upperBounds ({f, g} : Set Two) = ∅ := by
    intro f g
    by_cases hfg : f = g
    · subst hfg
      left
      refine ⟨f, ?_, ?_⟩
      · intro x hx
        rcases hx with rfl | rfl <;> exact le_rfl
      · intro x hx
        exact hx (Or.inl rfl)
    · right
      ext x
      simp only [upperBounds, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 : f = x := hx (Or.inl rfl)
      have h2 : g = x := hx (Or.inr rfl)
      exact hfg (h1.trans h2.symm)
  obtain ⟨m, hm, _⟩ := hiff.mpr hrhs Two.a Two.b
  have h1 : m = Two.a := hm (Or.inl rfl)
  have h2 : m = Two.b := hm (Or.inr rfl)
  exact Two.noConfusion (h1.symm.trans h2)
