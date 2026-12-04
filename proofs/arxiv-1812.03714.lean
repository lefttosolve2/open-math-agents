import OMAStatements.S_arxiv_1812_03714

namespace OMA.P_arxiv_1812_03714

open OMA.S_arxiv_1812_03714

private inductive Two : Type
  | a
  | b
  deriving DecidableEq

private instance : Fintype Two where
  elems := {Two.a, Two.b}
  complete x := by cases x <;> simp

private instance : PartialOrder Two where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 _ := h1

theorem disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro h
  have hrhs : ∀ f g : Two,
      (∃ j, IsLUB ({f, g} : Set Two) j) ∨ upperBounds ({f, g} : Set Two) = ∅ := by
    intro f g
    by_cases hfg : f = g
    · subst hfg
      left
      refine ⟨f, ?_, ?_⟩
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> rfl
      · intro x hx
        exact hx (Set.mem_insert f _)
    · right
      ext x
      simp only [upperBounds, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 : f = x := hx (Set.mem_insert f _)
      have h2 : g = x := hx (Set.mem_insert_of_mem f (Set.mem_singleton g))
      exact hfg (h1.trans h2.symm)
  have hlhs := (h Two).mpr hrhs
  obtain ⟨m, hm, -⟩ := hlhs Two.a Two.b
  have h1 : m = Two.a := hm (Set.mem_insert Two.a _)
  have h2 : m = Two.b := hm (Set.mem_insert_of_mem Two.a (Set.mem_singleton Two.b))
  have hab : Two.a = Two.b := h1.symm.trans h2
  cases hab

end OMA.P_arxiv_1812_03714

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) :=
  OMA.P_arxiv_1812_03714.disproof
