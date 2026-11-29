import OMAStatements.S_mo_117570
import Mathlib

/-!
# MO 117570: the set `{x | x³ = x}` of a nonzero commutative ring carries a group structure

As in the answer at the source, every nonempty type carries a group structure. A finite type
with `k + 1` elements is in bijection with the additive group `Fin (k + 1)`. An infinite type `α`
has the cardinality of the free abelian group `α →₀ ℤ`. Transport the group structure along the
bijection. The set `T = {x | x³ = x}` contains `0`, so it is nonempty.
-/

namespace OMA.P117570

/-- Every nonempty type carries a group structure. -/
lemma nonempty_group (α : Type) [Nonempty α] : Nonempty (Group α) := by
  classical
  rcases finite_or_infinite α with hfin | hinf
  · haveI := Fintype.ofFinite α
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card α = k + 1 :=
      ⟨Fintype.card α - 1, by have := Fintype.card_pos (α := α); omega⟩
    let e : α ≃ Multiplicative (Fin (k + 1)) :=
      (Fintype.equivFinOfCardEq hk).trans Multiplicative.ofAdd
    exact ⟨e.group⟩
  · have h : Cardinal.mk (α →₀ ℤ) = Cardinal.mk α := by
      rw [Cardinal.mk_finsupp_of_infinite]
      exact max_eq_left (by rw [Cardinal.mk_int]; exact Cardinal.aleph0_le_mk α)
    obtain ⟨e⟩ := Cardinal.eq.1 h
    exact ⟨(e.symm.trans Multiplicative.ofAdd).group⟩

theorem main' : ∀ (R : Type) [CommRing R] [Nontrivial R],
    Nonempty (Group {x : R // x ^ 3 = x}) := by
  intro R _ _
  haveI : Nonempty {x : R // x ^ 3 = x} := ⟨⟨0, by ring⟩⟩
  exact nonempty_group _

end OMA.P117570

theorem OMA.solution : type_of% @OMA.S_mo_117570.main := OMA.P117570.main'
