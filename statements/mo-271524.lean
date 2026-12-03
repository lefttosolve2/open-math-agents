import Mathlib

/-!
Source: https://mathoverflow.net/questions/271524

For a fixed modulus, the question asks why taking the kernel of the
Artin map gives an inclusion-reversing bijection. Number field extensions
are taken inside one algebraic closure. The ideal group away from the
fixed modulus and its ray principal subgroup are inputs. The eligible
fields are the finite abelian extensions unramified away from the
modulus. Closure under compositum, surjectivity of the Artin maps, and
compatibility with restriction are the standard arithmetic inputs.
The compatibility equation is written on elements using automorphisms
of the algebraic closure. Admission of the modulus is the requirement
that the ray principal subgroup lie in the Artin kernel. Congruence
subgroups are precisely the subgroups containing that principal subgroup.

The assumed existence of a field for every congruence subgroup is
the direction supplied by Takagi existence in the post. The theorem
proves the order comparison and injectivity needed to turn that
surjectivity into an order-reversing bijection. The MathOverflow reply
already explains the order comparison using restriction and splitting
of primes.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_271524

open NumberField

abbrev Ideals (K : Type) [Field K] [NumberField K] :=
  (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ

abbrev Fields (K : Type) [Field K] := IntermediateField K (AlgebraicClosure K)

structure ArtinMaps (K : Type) [Field K] [NumberField K] (I : Subgroup (Ideals K)) where
  eligible : Set (Fields K)
  finite : ∀ L : eligible, FiniteDimensional K L.val
  galois : ∀ L : eligible, IsGalois K L.val
  abelian : ∀ L : eligible, IsMulCommutative (L.val ≃ₐ[K] L.val)
  compositum : ∀ L M : eligible, L.val ⊔ M.val ∈ eligible
  artin : ∀ L : eligible, I →* (L.val ≃ₐ[K] L.val)
  surjective : ∀ L, Function.Surjective (artin L)
  restricts : ∀ {L T : eligible}, L.val ≤ T.val →
    ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (a : I),
      (∀ x : T.val, ((artin T a x : T.val) : AlgebraicClosure K) = σ x) →
      ∀ x : L.val, ((artin L a x : L.val) : AlgebraicClosure K) = σ x

variable {K : Type} [Field K] [NumberField K] {I : Subgroup (Ideals K)}

def Admitted (A : ArtinMaps K I) (P : Subgroup I) :=
  {L : A.eligible // P ≤ (A.artin L).ker}

def Congruence (P : Subgroup I) :=
  {H : Subgroup I // P ≤ H}

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (I : Subgroup (Ideals K))
      (A : ArtinMaps K I) (P : Subgroup I),
      (∀ H : Congruence P, ∃ L : Admitted A P, (A.artin L.val).ker = H.val) →
      (∀ L M : Admitted A P, L.val.val ≤ M.val.val ↔
        (A.artin M.val).ker ≤ (A.artin L.val).ker) ∧
      Function.Bijective (fun L : Admitted A P => (⟨(A.artin L.val).ker, L.property⟩ : Congruence P)) := by
  sorry

end OMA.S_mo_271524
