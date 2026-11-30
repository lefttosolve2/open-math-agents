import Mathlib

/-! # The finite-range criterion for pointwise operator families
A family `A(s)` preserves finite-range functions under pointwise application
exactly when each orbit `s ↦ A(s)(x)` has finite range. This settles the
finite-range part of the criterion in the question; measurable level sets
must be checked separately for Borel simple functions.
Source: https://mathoverflow.net/questions/308418
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_308418

theorem main : ∀ (S X Y : Type) (A : S → X → Y),
    (∀ g : S → X, (Set.range g).Finite → (Set.range (fun s => A s (g s))).Finite) ↔
    (∀ x : X, (Set.range (fun s => A s x)).Finite) := by sorry

end OMA.S_mo_308418