import Mathlib

/-!
# A forbidden configuration for consistent lattices

Source: https://arxiv.org/abs/2611.11154, Lemma 2.1.
Authors: Peng He and Xue-ping Wang.

The configuration from Figure 1 is specified by its ambient meets,
joins, covers, and incomparabilities. Strong coatomicity is the
finite-length property used to extend a strict lower bound to a cover.
-/

namespace OMA.S_arxiv_2611_11154

def IrreducibleAbove {L : Type} [Lattice L] (x j : L) : Prop :=
  ∀ a b, x ≤ a → x ≤ b → a ⊔ b = j → a = j ∨ b = j

def Consistent {L : Type} [Lattice L] [OrderBot L] : Prop :=
  ∀ j : L, IrreducibleAbove ⊥ j → ∀ x : L, IrreducibleAbove x (x ⊔ j)

def HasObstruction (L : Type) [Lattice L] [OrderBot L] : Prop :=
  ∃ j t a b : L, j ≠ ⊥ ∧ IrreducibleAbove ⊥ j ∧
    a ⋖ t ⊔ j ∧ b ⋖ t ⊔ j ∧ a ⊓ b = t ∧ a ⊔ b = t ⊔ j ∧
    ¬ j ≤ a ∧ ¬ a ≤ j ∧ ¬ j ≤ b ∧ ¬ b ≤ j

theorem main : ∀ (L : Type) [Lattice L] [OrderBot L] [IsStronglyCoatomic L],
    Consistent (L := L) ↔ ¬ HasObstruction L := by
  sorry

end OMA.S_arxiv_2611_11154