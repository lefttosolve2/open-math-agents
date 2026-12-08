import OMAStatements.S_mo_435157
import Mathlib

/-!
Take the empty subspace of the real line. Its nonempty compact subsets and its
pairs of points give vacuous conditions. Extending its identity over the real line
would supply a point of the empty subspace.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435157.main := by
  let X := (∅ : Set ℝ)
  refine ⟨↥X, inferInstance, ?_, inferInstance, ?_, ?_⟩
  · exact ⟨isEmptyElim, fun a => isEmptyElim a, fun x => isEmptyElim x⟩
  · exact fun x => isEmptyElim x
  · intro h
    obtain ⟨g, _⟩ := h ℝ X id LipschitzWith.id
    exact (g 0).property
