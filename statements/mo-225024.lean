import Mathlib

/-!
# Characterizing regular Galois extensions of ℚ(t) by their specializations

Source: MathOverflow question 225024, https://mathoverflow.net/questions/225024

Let `E` and `F` be two regular Galois extensions of `ℚ(t)` with the same Galois group `G`, and for
`t₀ ∈ ℚ` let `E_{t₀}` and `F_{t₀}` be the residue fields obtained by specializing `t ↦ t₀`, i.e. the
residue fields of places of `E` (resp. `F`) lying above the place `t ↦ t₀` of `ℚ(t)`. (As noted in
the comments, these places are conjugate and the residue fields are Galois over `ℚ`, so the
specialization is well defined.) The question asks:

If `{E_{t₀} ∣ t₀ ∈ ℚ} = {F_{t₀} ∣ t₀ ∈ ℚ}`, can we conclude that `E` and `F` are the same up to
some automorphism of `ℚ(t)` (extended to `E`), i.e. that the set of specializations fixes the
regular extension up to `PGL₂`-equivalence?

Automorphisms must be allowed: `ℚ(√t)` and `ℚ(√(t-1))` have the same specializations.

`main` states the positive answer; a disproof is a pair `E`, `F` with the same specializations
that are not equivalent under any automorphism of `ℚ(t)`.

Formalization.
* `ℚ(t)` is `RatFunc ℚ`. An extension is a field `E` with `Algebra (RatFunc ℚ) E` (and the
  compatible `ℚ`-algebra structure), finite and Galois over `ℚ(t)`. Regular means that `ℚ` is
  algebraically closed in `E`: every element of `E` algebraic over `ℚ` lies in `ℚ`.
* Same group `G`: the Galois groups `E ≃ₐ[ℚ(t)] E` and `F ≃ₐ[ℚ(t)] F` are isomorphic.
* The place `t ↦ t₀` of `ℚ(t)` has valuation ring `localRingAt t₀`, the rational functions
  `p / q` with `q(t₀) ≠ 0`. A place of `E` above it is a valuation subring `V` of `E` with
  `V ∩ ℚ(t) = localRingAt t₀`, and the specialization is the residue field of `V`.
* Number fields that are Galois over `ℚ` are equal inside an algebraic closure of `ℚ` exactly
  when they are isomorphic, so equality of the two sets of specializations is stated as: every
  specialization of `E` is isomorphic to some specialization of `F`, and conversely.
* Equality up to an automorphism of `ℚ(t)`: there are a field automorphism `σ` of `ℚ(t)` and a
  field isomorphism `φ : E ≃ F` with `φ ∘ ι_E = ι_F ∘ σ`, where `ι` are the structure maps.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_225024

def localRingAt (t₀ : ℚ) : Set (RatFunc ℚ) :=
  {f | ∃ p q : Polynomial ℚ, q.eval t₀ ≠ 0 ∧
    f = algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q}

def IsPlaceAbove {E : Type} [Field E] [Algebra (RatFunc ℚ) E] (V : ValuationSubring E)
    (t₀ : ℚ) : Prop :=
  ∀ f : RatFunc ℚ, algebraMap (RatFunc ℚ) E f ∈ V ↔ f ∈ localRingAt t₀

def SpecializationsContained (E F : Type) [Field E] [Algebra (RatFunc ℚ) E] [Field F]
    [Algebra (RatFunc ℚ) F] : Prop :=
  ∀ (t₀ : ℚ) (V : ValuationSubring E), IsPlaceAbove V t₀ →
    ∃ (t₁ : ℚ) (W : ValuationSubring F), IsPlaceAbove W t₁ ∧
      Nonempty (IsLocalRing.ResidueField V ≃+* IsLocalRing.ResidueField W)

def IsRegularExt (E : Type) [Field E] [Algebra ℚ E] : Prop :=
  ∀ x : E, IsAlgebraic ℚ x → x ∈ Set.range (algebraMap ℚ E)

theorem main :
    ∀ (E F : Type) [Field E] [Algebra ℚ E] [Algebra (RatFunc ℚ) E]
      [IsScalarTower ℚ (RatFunc ℚ) E] [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F]
      [IsScalarTower ℚ (RatFunc ℚ) F],
      FiniteDimensional (RatFunc ℚ) E → IsGalois (RatFunc ℚ) E → IsRegularExt E →
      FiniteDimensional (RatFunc ℚ) F → IsGalois (RatFunc ℚ) F → IsRegularExt F →
      Nonempty ((E ≃ₐ[RatFunc ℚ] E) ≃* (F ≃ₐ[RatFunc ℚ] F)) →
      SpecializationsContained E F → SpecializationsContained F E →
      ∃ (σ : RatFunc ℚ ≃+* RatFunc ℚ) (φ : E ≃+* F),
        ∀ f : RatFunc ℚ, φ (algebraMap (RatFunc ℚ) E f) = algebraMap (RatFunc ℚ) F (σ f) := by
  sorry

end OMA.S_mo_225024
