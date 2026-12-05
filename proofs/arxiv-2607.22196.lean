import OMAStatements.S_arxiv_2607_22196
import Mathlib

/-!
An injection of the natural numbers into the finite subsets of `X` shows that `X` is infinite
(a finite type has finitely many subsets). Choose an injective sequence of points of `X`; the
singletons of its terms are nonempty and pairwise disjoint.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  intro X F
  have hX : Infinite X := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have hF : Infinite (Finset X) := Infinite.of_injective F F.injective
    exact not_finite (Finset X)
  refine ⟨fun n => {Infinite.natEmbedding X n}, fun n => Finset.singleton_nonempty _, ?_⟩
  intro a b hab
  show Disjoint ({Infinite.natEmbedding X a} : Finset X) {Infinite.natEmbedding X b}
  rw [Finset.disjoint_singleton]
  exact fun h => hab ((Infinite.natEmbedding X).injective h)
