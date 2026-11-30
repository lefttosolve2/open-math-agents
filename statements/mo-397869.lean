import Mathlib

/-!
# The second Brauer–Thrall conjecture for connected Artin algebras

Source: https://mathoverflow.net/questions/397869

The author proposes taking the Artin algebra to be infinite and connected
in a follow-up comment. The usual infinite representation type hypothesis
of Brauer–Thrall II is implicit in the question. Length is composition
length over the algebra.
-/

namespace OMA.S_mo_397869

universe u v

/-- A connected ring has only the two trivial central idempotents. -/
def IsConnectedRing (A : Type u) [Ring A] : Prop :=
  ∀ e : A, e * e = e → (∀ a : A, a * e = e * a) → e = 0 ∨ e = 1

/-- An indecomposable module is nonzero and has no nontrivial direct sum decomposition. -/
def IsIndecomposable {A : Type u} [Ring A] (M : ModuleCat.{u} A) : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- An infinite family of pairwise nonisomorphic finitely generated indecomposable modules. -/
def IsIndecomposableFamily {A : Type u} [Ring A] (M : ℕ → ModuleCat.{u} A) : Prop :=
  (∀ i, Module.Finite A (M i) ∧ IsIndecomposable (M i)) ∧
    Pairwise (fun i j => ¬ Nonempty (M i ≃ₗ[A] M j))

theorem main :
    ∀ (R : Type v) [CommRing R] [IsArtinianRing R]
      (A : Type u) [Ring A] [Algebra R A] [Module.Finite R A] [Infinite A],
      IsConnectedRing A →
      (∃ M : ℕ → ModuleCat.{u} A, IsIndecomposableFamily M) →
      Set.Infinite {n : ℕ | ∃ M : ℕ → ModuleCat.{u} A,
        IsIndecomposableFamily M ∧ ∀ i, Module.length A (M i) = (n : ℕ∞)} := by
  sorry

end OMA.S_mo_397869
