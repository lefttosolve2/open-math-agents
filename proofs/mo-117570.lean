import OMAStatements.S_mo_117570
import Mathlib

/-!
# The solutions of `x^3 = x` in a commutative ring carry a group structure

The set contains `0`, and every nonempty type carries a group structure:
* a finite type with `n > 0` elements is in bijection with the cyclic group `Fin n`;
* an infinite type `α` is in bijection with the finitely supported functions `α →₀ ZMod 2`,
  which form a group and have the cardinality of `α`.
The group structure is transported along the bijection. It need not be related to the ring
operations.
-/

open Cardinal in
/-- Every nonempty type carries a group structure. -/
theorem OMA.group117570 (α : Type) [Nonempty α] : Nonempty (Group α) := by
  rcases finite_or_infinite α with hf | hi
  · have hpos : 0 < Nat.card α := Nat.card_pos
    have hne : NeZero (Nat.card α) := ⟨hpos.ne'⟩
    exact ⟨((Finite.equivFin α).trans Multiplicative.ofAdd).group⟩
  · have h1 : #(α →₀ ZMod 2) = max #α #(ZMod 2) := Cardinal.mk_finsupp_of_infinite α (ZMod 2)
    have h2 : #(ZMod 2) ≤ #α := (Cardinal.mk_le_aleph0).trans (Cardinal.aleph0_le_mk α)
    rw [max_eq_left h2] at h1
    obtain ⟨e⟩ := Cardinal.eq.mp h1
    exact ⟨(e.symm.trans Multiplicative.ofAdd).group⟩

theorem OMA.solution : type_of% @OMA.S_mo_117570.main := by
  intro R _ _
  have h0 : Nonempty {x : R // x ^ 3 = x} := ⟨⟨0, by simp⟩⟩
  exact OMA.group117570 _
