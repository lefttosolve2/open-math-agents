import Mathlib

/-!
# Residue fields of smooth Q-algebras
Source: https://mathoverflow.net/questions/286680

A `ℚ`-algebra `A` is called *residually abelian* if there exists a maximal ideal `𝔪` of `A`
whose residue field `κ(𝔪) = A ⧸ 𝔪` is a Kummer extension of an abelian extension of `ℚ`
(including trivial Kummer extensions, i.e., abelian extensions themselves).

Question: If `A` is a smooth `ℚ`-algebra, does there exist a `ℚ`-algebra map `f : A → B` with `B`
residually abelian and satisfying one of:
(a) `f` is finite étale;
(b) `f` is a Zariski localization;
(c) `f` is finite;
(d) `f` is faithfully flat and finitely presented;
(e) one of (a)–(d) holds and `B` is also a smooth `ℚ`-algebra?

By a remark of Jason Starr on the source thread, taking `A` to be a non-solvable finite Galois
extension of `ℚ` (which is smooth over `ℚ`) already yields a counterexample, since any map `f : A → B`
to a nonzero ring `B` embeds `A` into every residue field of `B`, whereas any Galois group embedding
whose target is Kummer-over-abelian is metabelian.
-/

namespace OMA.S_mo_286680

/-- A field extension `E / F` is abelian if it is Galois with commutative Galois group. -/
def IsAbelianExtension (F E : Type*) [Field F] [Field E] [Algebra F E] : Prop :=
  IsGalois F E ∧ ∀ σ τ : E ≃ₐ[F] E, σ * τ = τ * σ

/-- A field extension `E / L` (in characteristic zero) is a Kummer extension if there exists
`n > 0` such that `L` contains a primitive `n`-th root of unity and `E / L` is an abelian
Galois extension of exponent dividing `n`. Taking `n = 1` recovers trivial Kummer extensions. -/
def IsKummerExtension (L E : Type*) [Field L] [Field E] [Algebra L E] : Prop :=
  ∃ n : ℕ, 0 < n ∧ (∃ ζ : L, IsPrimitiveRoot ζ n) ∧
    IsAbelianExtension L E ∧ ∀ σ : E ≃ₐ[L] E, σ ^ n = 1

/-- A `ℚ`-algebra `A` is *residually abelian* if there exists a maximal ideal `𝔪` of `A`
whose residue field `A ⧸ 𝔪` is a Kummer extension of an abelian extension of `ℚ`. -/
def IsResiduallyAbelian (A : Type*) [CommRing A] [Algebra ℚ A] : Prop :=
  ∃ (𝔪 : Ideal A) (_ : 𝔪.IsMaximal),
    letI : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    ∃ L : IntermediateField ℚ (A ⧸ 𝔪),
      IsAbelianExtension ℚ L ∧ IsKummerExtension L (A ⧸ 𝔪)

/-- One of the four base-change conditions (a)–(d) on `f : A →ₐ[ℚ] B`. -/
def BaseCondition {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) : Prop :=
  letI : Algebra A B := f.toRingHom.toAlgebra
  (Module.Finite A B ∧ Algebra.Etale A B) ∨
  (∃ s : A, IsLocalization.Away s B) ∨
  Module.Finite A B ∨
  (Module.FaithfullyFlat A B ∧ Algebra.FinitePresentation A B)

/-- Does every nontrivial smooth `ℚ`-algebra `A` admit a `ℚ`-algebra map `f : A → B` with `B`
residually abelian satisfying one of (a) finite étale, (b) Zariski localization, (c) finite,
(d) faithfully flat of finite presentation, or (e) one of (a)–(d) with `B` smooth over `ℚ`? -/
theorem main :
    ∀ (A : Type) [CommRing A] [Algebra ℚ A] [Nontrivial A] [Algebra.Smooth ℚ A],
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B) (f : A →ₐ[ℚ] B),
        IsResiduallyAbelian B ∧
        (BaseCondition f ∨ (Algebra.Smooth ℚ B ∧ BaseCondition f)) := by
  sorry

end OMA.S_mo_286680
