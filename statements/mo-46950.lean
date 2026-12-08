import Mathlib

/-!
# Group rings of infinite products of groups

Source: https://mathoverflow.net/questions/46950
Credit: @bufoproover

Given a family of groups `G i` indexed by an arbitrary infinite set `I`,
is there a ring-theoretic construction of `R[∏ i, G i]` from the factor
group rings `R[G i]`? The coefficient ring `R` is unital and need not be
commutative. The group product is the full Cartesian product with pointwise
multiplication, and elements of a group ring are finite sums of basis elements.

For two factors, `R[G × H]` is isomorphic to `R[G][H]` and, when `R` is
commutative, to the tensor product of `R[G]` and `R[H]` over `R`. In the
infinite case the map to the inverse limit over finite coordinate subsets
need not be surjective. The same issue occurs for the infinite tensor product
in the sense used by the source, which allows a pure tensor with an entry at
every index.

The question allows a richer category, suggesting augmented algebras as an
example. The affirmative assertion uses this allowance: the input is the
indexed family of rings with their coefficient embeddings and with the
canonical bialgebra structures on the centralizers of the coefficients.
For `R[G]` that centralizer is `Z(R)[G]`, where `Z(R)` is the center of `R`.
Its comultiplication sends each group basis element `g` to `g ⊗ g`, and its
counit sends `g` to `1`. The construction is not given the groups or
identifications with a group basis. For fixed `R` and `I`, one operation
must work on every presentation of the enriched inputs, with output
isomorphic as a ring to the requested group ring. No categorical product
formula is required.
-/

namespace OMA.S_mo_46950

abbrev CoefficientCentralizer {R : Type*} [Ring R] {A : RingCat} (ι : R →+* A) :=
  ↥(Subring.centralizer (Set.range (fun r : R => ι r)))

abbrev EnrichedRing.{u, v} (R : Type u) [Ring R] :=
  Σ (A : RingCat.{v}) (ι : R →+* A),
    Bialgebra ↥(Subring.center R) (CoefficientCentralizer ι)

def PresentsGroupRing {R : Type*} [Ring R] (A : EnrichedRing R)
    (G : Type*) [Group G] : Prop :=
  letI := A.2.2
  ∃ (e : MonoidAlgebra R G ≃+* A.1)
    (b : BialgEquiv ↥(Subring.center R)
      (MonoidAlgebra ↥(Subring.center R) G) (CoefficientCentralizer A.2.1)),
    (∀ r : R, e (MonoidAlgebra.single 1 r) = A.2.1 r) ∧
      ∀ (g : G) (z : ↥(Subring.center R)),
        (b (MonoidAlgebra.single g z)).val =
          e (MonoidAlgebra.single g (z : R))

def GroupRingConstruction.{u, v, w} : Prop :=
  ∀ (R : Type u) [Ring R] (I : Type v) [Infinite I],
    ∃ build : (I → EnrichedRing.{u, max u w} R) → RingCat.{max u (max v w)},
      ∀ (G : I → Type w) [∀ i, Group (G i)]
        (A : I → EnrichedRing.{u, max u w} R),
        (∀ i : I, PresentsGroupRing (A i) (G i)) →
          Nonempty (↥(build A) ≃+* MonoidAlgebra R ((i : I) → G i))

theorem main : GroupRingConstruction := by
  sorry

end OMA.S_mo_46950
