import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Galois-equivariant algebraic quotients of pro-algebraic groups over `ℚ_p`

Let `𝒢 = Spec A` be a pro-algebraic group (affine group scheme) over `ℚ_p`, represented by a
commutative `ℚ_p`-Hopf algebra `A`, equipped with a continuous action of the absolute Galois group
`G_K = Gal(K^sep / K)` of a field `K` (where continuity is with respect to the Krull topology on
`G_K` and the inverse-limit `p`-adic topology on geometric points `𝒢(Q̄_p)`).

MathOverflow 482901 (posed by David Corwin) asks whether `𝒢` can always be expressed
`G_K`-equivariantly as the inverse limit of algebraic groups (finite-type affine group schemes
over `ℚ_p`) with continuous `G_K`-action; equivalently, whether for every non-identity point
`g ∈ 𝒢` there exists a `G_K`-equivariant normal subgroup scheme `𝒩 ⊴ 𝒢` with finite-type quotient
`𝒢 / 𝒩` such that `g ∉ 𝒩`.

Under Cartier duality between affine group schemes over `ℚ_p` and commutative `ℚ_p`-Hopf algebras,
`G_K`-equivariant faithfully flat quotients `𝒢 ↠ ℋ = Spec H` onto finite-type affine group schemes
`ℋ` over `ℚ_p` with continuous `G_K`-action correspond to `G_K`-stable finite-type Hopf
subalgebras `B ≤ A` (faithfully flat inside `A`) with continuous restricted `G_K`-action, an
equivariant cofiltered inverse limit `𝒢 ≅ lim_B Spec B` corresponds to `A` being the directed
union of such `B`, and `g ∉ ker(𝒢 ↠ Spec B)` corresponds to `g|_B ≠ 1|_B`.

Source: https://mathoverflow.net/questions/482901
-/

namespace OMA.S_mo_482901

universe u v w

/-- The identity `R`-point `1 ∈ 𝒢(R) = Hom_{ℚ_p-alg}(A, R)` of the affine group scheme `𝒢 = Spec A`,
given by the counit `A → ℚ_p → R`. -/
noncomputable def schemeOne (p : ℕ) [Fact p.Prime] (A : Type v) [CommRing A] [Bialgebra ℚ_[p] A]
    (R : Type w) [CommRing R] [Algebra ℚ_[p] R] : A →ₐ[ℚ_[p]] R :=
  (Algebra.ofId ℚ_[p] R).comp (Bialgebra.counitAlgHom ℚ_[p] A)

/-- The inverse-limit `p`-adic topology on geometric points `𝒢(Q̄_p) = Hom_{ℚ_p-alg}(A, Q̄_p)`,
induced by pointwise evaluation into `PadicAlgCl p`. -/
noncomputable abbrev geomPointsTopology (p : ℕ) [Fact p.Prime]
    (A : Type v) [CommRing A] [Algebra ℚ_[p] A] :
    TopologicalSpace (A →ₐ[ℚ_[p]] PadicAlgCl p) :=
  TopologicalSpace.induced (fun x : A →ₐ[ℚ_[p]] PadicAlgCl p => (x : A → PadicAlgCl p))
    Pi.topologicalSpace

/-- A homomorphism `ρ : G_K →* (A →ₐc[ℚ_p] A)` defines a continuous action of the absolute Galois
group `G_K = Gal(K^sep / K)` by `ℚ_p`-group-scheme automorphisms of `𝒢 = Spec A` when the induced
left action `(σ, x) ↦ x ∘ ρ(σ⁻¹)` on `𝒢(Q̄_p)` is continuous for the Krull topology on `G_K` and
the inverse-limit `p`-adic topology on `𝒢(Q̄_p)`. -/
def IsContinuousGaloisAction (p : ℕ) [Fact p.Prime] (K : Type u) [Field K]
    (A : Type v) [CommRing A] [HopfAlgebra ℚ_[p] A]
    (ρ : Gal(SeparableClosure K/K) →* (A →ₐc[ℚ_[p]] A)) : Prop :=
  letI : TopologicalSpace (A →ₐ[ℚ_[p]] PadicAlgCl p) := geomPointsTopology p A
  Continuous fun q : Gal(SeparableClosure K/K) × (A →ₐ[ℚ_[p]] PadicAlgCl p) =>
    q.2.comp (ρ q.1⁻¹).toAlgHom

/-- A `ℚ_p`-subalgebra `B ≤ A` represents a `G_K`-equivariant algebraic-group quotient
`𝒢 = Spec A ↠ ℋ = Spec H` (with `G_K`-equivariant normal subgroup scheme kernel `𝒩 = ker(𝒢 ↠ ℋ)`)
if `B` is finitely generated over `ℚ_p`, `A` is faithfully flat over `B`, and `B` is the image of
an injective `G_K`-equivariant bialgebra (hence Hopf algebra) homomorphism `ι : H →ₐc[ℚ_p] A` from
a finite-type commutative `ℚ_p`-Hopf algebra `H` carrying a continuous `G_K`-action. -/
def IsEquivariantAlgQuotient (p : ℕ) [Fact p.Prime] (K : Type u) [Field K]
    {A : Type v} [CommRing A] [HopfAlgebra ℚ_[p] A]
    (ρ : Gal(SeparableClosure K/K) →* (A →ₐc[ℚ_[p]] A))
    (B : Subalgebra ℚ_[p] A) : Prop :=
  Algebra.FiniteType ℚ_[p] B ∧
    Module.FaithfullyFlat B A ∧
    ∃ (H : Type v) (_ : CommRing H) (_ : HopfAlgebra ℚ_[p] H) (_ : Algebra.FiniteType ℚ_[p] H)
      (ι : H →ₐc[ℚ_[p]] A) (ρH : Gal(SeparableClosure K/K) →* (H →ₐc[ℚ_[p]] H)),
      Function.Injective ι ∧
      AlgHom.range ι.toAlgHom = B ∧
      IsContinuousGaloisAction p K H ρH ∧
      ∀ (σ : Gal(SeparableClosure K/K)) (h : H), ι (ρH σ h) = ρ σ (ι h)

/-- Every pro-algebraic group `𝒢 = Spec A` over `ℚ_p` with a continuous action of the absolute
Galois group `G_K` of a field `K` is the `G_K`-equivariant cofiltered inverse limit of its
`G_K`-equivariant finite-type algebraic-group quotients over `ℚ_p` (dually, the coordinate rings of
its `G_K`-equivariant finite-type quotients form a nonempty directed system of subalgebras whose
union is `A`), and every non-identity `R`-point `g ∈ 𝒢(R)` over any commutative `ℚ_p`-algebra `R`
lies outside the normal subgroup kernel of some `G_K`-equivariant finite-type quotient of `𝒢`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K]
      (A : Type v) [CommRing A] [HopfAlgebra ℚ_[p] A]
      (ρ : Gal(SeparableClosure K/K) →* (A →ₐc[ℚ_[p]] A)),
      IsContinuousGaloisAction p K A ρ →
        ({B : Subalgebra ℚ_[p] A | IsEquivariantAlgQuotient p K ρ B}.Nonempty ∧
          DirectedOn (· ≤ ·) {B : Subalgebra ℚ_[p] A | IsEquivariantAlgQuotient p K ρ B} ∧
          (⨆ B ∈ {B : Subalgebra ℚ_[p] A | IsEquivariantAlgQuotient p K ρ B}, B) = ⊤) ∧
        ∀ (R : Type w) [CommRing R] [Algebra ℚ_[p] R] (g : A →ₐ[ℚ_[p]] R),
          g ≠ schemeOne p A R →
            ∃ B : Subalgebra ℚ_[p] A,
              IsEquivariantAlgQuotient p K ρ B ∧
              g.comp B.val ≠ (schemeOne p A R).comp B.val := by
  sorry

end OMA.S_mo_482901
