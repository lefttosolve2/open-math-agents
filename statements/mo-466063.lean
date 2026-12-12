import Mathlib

/-!
# A quotient test for simultaneous epimorphisms
https://mathoverflow.net/questions/466063

Use the minimal left almost split map at the start of the given AR sequence.
The finite product is the finite direct sum. We use the Krull-Schmidt
description of indecomposable finite length summands by local endomorphism
rings. The theorem works over arbitrary rings with these data.

The test uses only M and the ambient module category. In each Hom(M,X)
the nonsections must be generated additively by maps with nonzero kernel,
i.e. maps through proper quotients of M. No AR translate, middle term or
irreducible maps are needed to state the test. We also give an obstruction
when a fixed nonzero element lies in every nonzero submodule, as for the
terminal vertex vector of an interval on a linearly oriented type A quiver.
The last clause uses coordinates on the support of any such interval.
The scalar multiples of paths from each support vertex to the last act
as the indicated single-entry matrices, including the length-zero path.
This applies to all interval lengths without needing the classification
of type A representations in the proof.
-/

namespace OMA.S_mo_466063
universe u v
variable {R : Type u} [Ring R] {M X : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup X] [Module R X]

def SectionMap (g : M →ₗ[R] X) : Prop :=
  ∃ r : X →ₗ[R] M, ∀ x, r (g x) = x

structure MinimalLeftAlmostSplit (a : M →ₗ[R] X) : Prop where
  nonsection : ¬ SectionMap a
  factor : ∀ (Y : Type v) [AddCommGroup Y] [Module R Y] [Module.Finite R Y]
    (g : M →ₗ[R] Y), ¬ SectionMap g → ∃ b : X →ₗ[R] Y, ∀ x, b (a x) = g x
  minimal : ∀ b : X →ₗ[R] X, (∀ x, b (a x) = a x) → Function.Bijective b

theorem main :
    ∀ {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    [IsNoetherian R M] {ι : Type} [Fintype ι] (E : ι → Type v)
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] [∀ i, Module.Finite R (E i)]
    [∀ i, IsLocalRing (Module.End R (E i))]
    (f : ∀ i, M →ₗ[R] E i) (ha : MinimalLeftAlmostSplit (LinearMap.pi f))
    (hin : Function.Injective (LinearMap.pi f)),
    ((∀ i, Function.Surjective (f i)) ↔
      ∀ (Y : Type v) [AddCommGroup Y] [Module R Y] [Module.Finite R Y]
        (g : M →ₗ[R] Y), ¬ SectionMap g →
        g ∈ AddSubmonoid.closure {h : M →ₗ[R] Y | LinearMap.ker h ≠ ⊥}) ∧
    ((∃ x : M, x ≠ 0 ∧ ∀ S : Submodule R M, S ≠ ⊥ → x ∈ S) →
      ∃ i, ¬ Function.Surjective (f i)) ∧
    (∀ (K : Type v) [Field K] (n : ℕ) (e : M ≃+ (Fin (n + 1) → K)),
      (∀ (j : Fin (n + 1)) (c : K), ∃ r : R, ∀ y : M,
        e (r • y) = Pi.single (Fin.last n) (c * e y j)) →
      ∃ i, ¬ Function.Surjective (f i)) := by
  sorry

end OMA.S_mo_466063
