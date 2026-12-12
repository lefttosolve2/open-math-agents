import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Quasi-disjoint subsets of an infinite set and the absence of choice
Source: Dominic van der Zypen, https://mathoverflow.net/questions/198950
Credit: @iliyaaa7

The proposed negative answer in its family formulation. Equinumerosity
means a bijection, and subsingleton intersection means at most one point.
This is the object-level assertion in Lean. The source explicitly requires
a ZF argument. The companion proof isolates the recursion in
Quasi.obstruction, with explicit ordinal and coding inputs, without
Classical.choice. The paper supplies those inputs in ZF. The closed Lean
instantiation uses choice and alone does not settle the metatheoretic issue.
-/
namespace OMA.S_mo_198950

theorem main : ∀ (X : Type) [Infinite X],
    ¬ ∃ S : Set (Set X), Nonempty (Set X ≃ S) ∧
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Subsingleton := by
  sorry

end OMA.S_mo_198950
