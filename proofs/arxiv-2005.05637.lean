import OMAStatements.S_arxiv_2005_05637
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_05637.main := by
  intro R A V _ _ _ edge c conn
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ⟨u, v, _, rfl⟩
    have key : ∀ u v, Relation.EqvGen edge u v →
        c v - c u ∈ Algebra.adjoin R {x : A | ∃ u v, edge u v ∧ x = c v - c u} := by
      intro u v h
      induction h with
      | rel a b h => exact Algebra.subset_adjoin ⟨a, b, h, rfl⟩
      | refl a => rw [sub_self]; exact Subalgebra.zero_mem _
      | symm a b _ ih =>
        have := Subalgebra.neg_mem _ ih
        rwa [neg_sub] at this
      | trans a b c' _ _ ih1 ih2 =>
        have := Subalgebra.add_mem _ ih1 ih2
        have e : c c' - c a = c b - c a + (c c' - c b) := by ring
        rw [e]
        exact this
    exact key u v (conn u v)
  · apply Algebra.adjoin_le
    rintro x ⟨u, v, h, rfl⟩
    by_cases huv : u = v
    · subst huv
      rw [sub_self]
      exact Subalgebra.zero_mem _
    · exact Algebra.subset_adjoin ⟨u, v, huv, rfl⟩
