import Mathlib

/-!
# Self-embedding of the affine Artin group of type A₂

MathOverflow question by José Gálvez Mateos, https://mathoverflow.net/questions/514413

The three generators are indexed by `Fin 3`. For each pair of distinct generators the
length-three braid relation is imposed, using the left side times the inverse of the
right side as a relator in `PresentedGroup`. Addition of one to a generator index
cycles the three indices, so the images of the generators specify the automorphism
called φ in the question.

The title asks whether a subgroup of the form Hα can be a proper copy of the ambient
Artin group. The endomorphism `ψ` has generator images α, φ(α), and φ²(α), so the
braid relations for those images hold and its range is exactly Hα. Injectivity says
the kernel N from the post is trivial, and lack of surjectivity makes Hα proper.
-/

namespace OMA.S_mo_514413

private def braidRelators : Set (FreeGroup (Fin 3)) :=
  {r | ∃ i j : Fin 3, i < j ∧
    r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹}

abbrev ArtinGroup := PresentedGroup braidRelators

def generator (i : Fin 3) : ArtinGroup := PresentedGroup.of i

theorem main :
    ∃ (rotate : ArtinGroup ≃* ArtinGroup) (α : ArtinGroup) (ψ : ArtinGroup →* ArtinGroup),
      (∀ i : Fin 3, rotate (generator i) = generator (i + 1)) ∧
      ψ (generator 0) = α ∧
      ψ (generator 1) = rotate α ∧
      ψ (generator 2) = rotate (rotate α) ∧
      Function.Injective ψ ∧ ¬ Function.Surjective ψ := by
  sorry

end OMA.S_mo_514413
