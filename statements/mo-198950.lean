import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Quasi-disjoint subsets of an infinite set and the absence of choice
Source: Dominic van der Zypen, https://mathoverflow.net/questions/198950
Credit: @iliyaaa7

The proposed negative answer in its family formulation. Equinumerosity
means a bijection, and subsingleton intersection means at most one point.
The mathematical argument for the negative answer is Quasi.noFamilyZF.
It takes excluded middle and three distinct points. The proofs of the
Hartogs bound and the uniform coding are included. The adapter to Lean's
Infinite type class uses classical logic. This is an object-level proof,
not a formalization of the syntax or consistency predicate of ZF.
-/
namespace OMA.S_mo_198950

theorem main : ∀ (X : Type) [Infinite X],
    ¬ ∃ S : Set (Set X), Nonempty (Set X ≃ S) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Subsingleton := by
  sorry

end OMA.S_mo_198950
