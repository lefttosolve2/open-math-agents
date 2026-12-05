import OMAStatements.S_arxiv_1812_03714
import Mathlib

/-- A two-point type carrying the discrete (antichain) order. -/
def OMA.T2 : Type := Bool

instance OMA.T2.instFintype : Fintype OMA.T2 := inferInstanceAs (Fintype Bool)

instance OMA.T2.instPO : PartialOrder OMA.T2 where
  le a b := a = b
  lt a b := a = b ∧ ¬ b = a
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h
  lt_iff_le_not_ge _ _ := Iff.rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro h
  have key := (h OMA.T2).2
  have hR : ∀ f g : OMA.T2, (∃ j, IsLUB ({f, g} : Set OMA.T2) j) ∨
      upperBounds ({f, g} : Set OMA.T2) = ∅ := by
    intro f g
    by_cases hfg : f = g
    · subst hfg
      left
      refine ⟨f, ?_, ?_⟩
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hx
        exact hx
      · intro x hx
        exact hx (Set.mem_insert f _)
    · right
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 : f = x := hx (Set.mem_insert f _)
      have h2 : g = x := hx (Set.mem_insert_of_mem f rfl)
      exact hfg (h1.trans h2.symm)
  obtain ⟨m, hm⟩ := key hR (true : Bool) (false : Bool)
  have h1 : m = (true : Bool) := hm.1 (Set.mem_insert _ _)
  have h2 : m = (false : Bool) := hm.1 (Set.mem_insert_of_mem _ rfl)
  exact Bool.noConfusion ((h1.symm.trans h2 : (true : Bool) = false))
