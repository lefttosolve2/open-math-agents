import Mathlib

/-!
# Maps between minimal algebras

MathOverflow question 485994 and answer 486152.
https://mathoverflow.net/questions/485994
https://mathoverflow.net/a/486152

For k > 0, the degree-k generator space of a connected free graded-commutative algebra
identifies with the degree-k indecomposables: the homogeneous component modulo the span of
products of positive-degree elements. A graded map induces a linear map on these quotients.
A surjective graded map is surjective both on indecomposables and on the subalgebras generated
in degrees at most k. The argument only uses the underlying graded algebras.
-/

namespace OMA.S_mo_485994

def decomposables {A : Type*} [Ring A] [Algebra ℚ A]
    (G : ℕ → Submodule ℚ A) (k : ℕ) : Submodule ℚ (G k) :=
  Submodule.span ℚ {z | ∃ (i j : ℕ) (x : G i) (y : G j),
    0 < i ∧ 0 < j ∧ i + j = k ∧ (z : A) = (x : A) * (y : A)}

def stageGenerators {A : Type*} [Ring A] [Algebra ℚ A]
    (G : ℕ → Submodule ℚ A) (k : ℕ) : Set A :=
  {x | ∃ i ≤ k, x ∈ G i}

theorem main :
    ∀ (A B : Type*) [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
      (G : ℕ → Submodule ℚ A) (H : ℕ → Submodule ℚ B)
      [GradedAlgebra G] [GradedAlgebra H]
      (f : A →ₐ[ℚ] B) (hf : ∀ i x, x ∈ G i → f x ∈ H i) (k : ℕ),
      ∃ g : (G k ⧸ decomposables G k) →ₗ[ℚ] (H k ⧸ decomposables H k),
        (∀ x : G k, g ((decomposables G k).mkQ x) =
          (decomposables H k).mkQ ⟨f x, hf k x x.property⟩) ∧
        (Function.Surjective f →
          Function.Surjective g ∧
          (Algebra.adjoin ℚ (stageGenerators G k)).map f =
            Algebra.adjoin ℚ (stageGenerators H k)) := by
  sorry

end OMA.S_mo_485994
