import Mathlib

/-!
# Test words in free profinite groups

Source: https://mathoverflow.net/questions/473053/test-words-in-free-profinite-groups
Credit: @bufoproover

An element g of a group G is a test element if every endomorphism of G
that fixes g is an automorphism. Let F₂ be the free group on x₁ and x₂,
represented by `FreeGroup (Fin 2)`, with x₁ indexed by 0 and x₂ by 1.
Identify each word with its image under the canonical map into the
profinite completion of F₂.

Is a word w a test element of F₂ if and only if its image is a test
element of the profinite completion of F₂? The equivalence is asserted
for every word, including the identity, not just for the nonidentity
words in the commutator subgroup mentioned as a possible restricted case.
On the discrete side all group endomorphisms are allowed; on the
profinite side only continuous group endomorphisms are allowed.
In both cases an endomorphism counts as an automorphism exactly when
it is bijective, since a continuous bijection of a profinite group
onto itself has continuous inverse.
-/

namespace OMA.S_mo_473053

def IsTestElement {G : Type*} [Group G] (g : G) : Prop :=
  ∀ f : G →* G, f g = g → Function.Bijective f

def IsProfiniteTestElement (P : ProfiniteGrp) (g : P) : Prop :=
  ∀ f : ContinuousMonoidHom P P, f g = g → Function.Bijective f

theorem main :
    ∀ w : FreeGroup (Fin 2),
      IsTestElement w ↔
        IsProfiniteTestElement
          (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup (Fin 2))))
          (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of (FreeGroup (Fin 2))) w) := by
  sorry

end OMA.S_mo_473053
