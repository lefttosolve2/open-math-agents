import OMAStatements.S_arxiv_1812_03714
import Mathlib

-- The "if" direction of Proposition PropCaractMeetSemiLattice (arXiv:1812.03714) fails for the finite
-- poset of nonempty subsets of {0, 1} under inclusion: every two elements have the join f ∪ g, but
-- {0} and {1} have no common lower bound, so their meet does not exist. (The thesis' proof takes the
-- join of the common lower bounds, which is empty here.)

namespace OMA.Proof_arxiv_1812_03714

abbrev P := {s : Finset (Fin 2) // s.Nonempty}

lemma joins (f g : P) : IsLUB ({f, g} : Set P) ⟨f.1 ∪ g.1, f.2.mono Finset.subset_union_left⟩ := by
  constructor
  · intro x hx
    rcases hx with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  · intro u hu
    have h1 : f ≤ u := hu (by simp)
    have h2 : g ≤ u := hu (by simp)
    exact Finset.union_subset h1 h2

lemma no_meet : ¬ ∃ m, IsGLB ({⟨{0}, by simp⟩, ⟨{1}, by simp⟩} : Set P) m := by
  rintro ⟨m, hm, -⟩
  have h1 : m ≤ ⟨{0}, by simp⟩ := hm (by simp)
  have h2 : m ≤ ⟨{1}, by simp⟩ := hm (by simp)
  obtain ⟨x, hx⟩ := m.2
  have a := h1 hx
  have b := h2 hx
  simp at a b
  omega

end OMA.Proof_arxiv_1812_03714

open OMA.Proof_arxiv_1812_03714 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro h
  have := (h P).2 (fun f g => Or.inl ⟨_, joins f g⟩)
  exact no_meet (this _ _)
