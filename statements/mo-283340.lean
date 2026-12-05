import Mathlib

/-!
# Lifting restricted derivations to the restricted universal central extension

Source: https://mathoverflow.net/questions/283340

**Question.** A perfect Lie algebra `L` has a universal central extension `L̂`, and every derivation
of `L` lifts to a derivation of `L̂`. Now let `(𝔏, [p])` be a restricted Lie algebra over a field
of characteristic `p > 0`. A derivation `D` of `𝔏` is restricted if
`D(a^{[p]}) = (ad a)^{p-1}(D(a))` for every `a ∈ 𝔏`. If `𝔏` is perfect, then `𝔏` admits a
restricted universal central extension `𝔏̂` (R. Kurdiani, Universal central extensions of
restricted Lie algebras). Is it true that every restricted derivation of `𝔏` can be lifted to a
restricted derivation of `𝔏̂`?

The post has no answer. `main` states the positive answer: for every perfect restricted Lie
algebra `𝔏`, every restricted universal central extension `u : 𝔏̂ → 𝔏` and every restricted
derivation `D` of `𝔏` there is a restricted derivation `D̂` of `𝔏̂` with `u ∘ D̂ = D ∘ u`. A
disproof is one such triple `(𝔏, u, D)` for which `D` has no restricted lift.

Formalization.
* `p` is a prime and the base field `F` has characteristic `p`.
* `IsRestricted F p L pmap` says that `pmap` is a `p`-map making `L` a restricted Lie algebra. We
  use Jacobson's characterization: there is an injective linear map `φ` from `L` into an
  associative `F`-algebra `A` with `φ ⁅x, y⁆ = φ x φ y - φ y φ x` (a Lie algebra map for the
  commutator bracket) and `φ(x^{[p]}) = φ(x)^p`. This
  is equivalent to the axioms `(λx)^{[p]} = λ^p x^{[p]}`, `ad(x^{[p]}) = (ad x)^p` and Jacobson's
  formula for `(x + y)^{[p]}` (the map into the restricted enveloping algebra is injective).
* Following Kurdiani (Definition 3.1 and the definition of universality), a central
  `p`-extension of `L` is a surjective restricted Lie algebra map `π : E → L` from a restricted
  Lie algebra `E` whose kernel is central in `E`, and `u : U → L` is universal if it is a central
  `p`-extension such that every central `p`-extension `π : E → L` receives a unique restricted Lie
  algebra map `g : U → E` with `π ∘ g = u`. Restricted Lie algebras and their extensions live in
  `Type`.
* Perfect is read as in the first sentence of the post: `[L, L] = L`, i.e. the brackets span `L`
  (this implies the restricted notion of perfectness used by Kurdiani, so the restricted
  universal central extension exists).
* `IsRestrictedDerivation F p L pmap D` says that the linear map `D` is a derivation with
  `D(a^{[p]}) = (ad a)^{p-1}(D a)`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_283340

/-- `pmap` is a `p`-map making `L` a restricted Lie algebra (Jacobson's characterization: `L`
embeds into an associative algebra with the commutator bracket so that `pmap` becomes the `p`-th
power). -/
def IsRestricted (F : Type) [Field F] (p : ℕ) (L : Type) [LieRing L] [LieAlgebra F L]
    (pmap : L → L) : Prop :=
  ∃ (A : Type) (_ : Ring A) (_ : Algebra F A) (φ : L →ₗ[F] A), Function.Injective φ ∧
    (∀ x y : L, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧ ∀ x : L, φ (pmap x) = φ x ^ p

/-- `L` is perfect: the brackets `⁅x, y⁆` span `L`. -/
def IsPerfect (F : Type) [Field F] (L : Type) [LieRing L] [LieAlgebra F L] : Prop :=
  Submodule.span F {z : L | ∃ x y : L, ⁅x, y⁆ = z} = ⊤

/-- `π : E → L` is a central `p`-extension: a surjective restricted Lie algebra map whose kernel
is central in `E`. -/
def IsCentralPExt (F : Type) [Field F] (E L : Type) [LieRing E] [LieAlgebra F E] [LieRing L]
    [LieAlgebra F L] (pE : E → E) (pL : L → L) (π : E →ₗ⁅F⁆ L) : Prop :=
  Function.Surjective π ∧ (∀ x : E, π (pE x) = pL (π x)) ∧
    ∀ z : E, π z = 0 → ∀ y : E, ⁅z, y⁆ = 0

/-- `u : U → L` is a universal central `p`-extension: every central `p`-extension of `L` by a
restricted Lie algebra receives a unique restricted Lie algebra map from `U` over `L`. -/
def IsUniversalCentralPExt (F : Type) [Field F] (p : ℕ) (U L : Type) [LieRing U] [LieAlgebra F U]
    [LieRing L] [LieAlgebra F L] (pU : U → U) (pL : L → L) (u : U →ₗ⁅F⁆ L) : Prop :=
  IsCentralPExt F U L pU pL u ∧
    ∀ (E : Type) [LieRing E] [LieAlgebra F E] (pE : E → E), IsRestricted F p E pE →
      ∀ π : E →ₗ⁅F⁆ L, IsCentralPExt F E L pE pL π →
        ∃! g : U →ₗ⁅F⁆ E, (∀ x : U, g (pU x) = pE (g x)) ∧ π.comp g = u

/-- `D` is a restricted derivation: a derivation with `D(a^{[p]}) = (ad a)^{p-1}(D a)`. -/
def IsRestrictedDerivation (F : Type) [Field F] (p : ℕ) (L : Type) [LieRing L] [LieAlgebra F L]
    (pmap : L → L) (D : L →ₗ[F] L) : Prop :=
  (∀ x y : L, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) ∧
    ∀ a : L, D (pmap a) = (fun y : L => ⁅a, y⁆)^[p - 1] (D a)

/-- Every restricted derivation of a perfect restricted Lie algebra lifts to a restricted
derivation of its restricted universal central extension. -/
theorem main :
    ∀ (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
      (L : Type) [LieRing L] [LieAlgebra F L] (pL : L → L),
      IsRestricted F p L pL → IsPerfect F L →
      ∀ (U : Type) [LieRing U] [LieAlgebra F U] (pU : U → U), IsRestricted F p U pU →
      ∀ u : U →ₗ⁅F⁆ L, IsUniversalCentralPExt F p U L pU pL u →
      ∀ D : L →ₗ[F] L, IsRestrictedDerivation F p L pL D →
        ∃ Dh : U →ₗ[F] U, IsRestrictedDerivation F p U pU Dh ∧
          ∀ x : U, u (Dh x) = D (u x) := by
  sorry

end OMA.S_mo_283340
