import Mathlib

/-!
# Locally free sheaves of algebras vs. algebra bundles

Source: https://mathoverflow.net/questions/206609

Given a scheme `(X, 𝒪_X)` over a field `k` and a sheaf `𝒜` of associative unital
`𝒪_X`-algebras that is locally free of constant finite rank `n` as a sheaf of
`𝒪_X`-modules, does there always exist a locally trivial bundle of `k`-algebras
over `X` (with algebra-isomorphism gluing morphisms) whose sheaf of sections is
isomorphic to `𝒜` as a sheaf of `𝒪_X`-algebras?
-/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace OMA.S_mo_206609

/-- A sheaf of associative unital `𝒪_X`-algebras on a scheme `X`: a sheaf of
rings `ringSheaf` together with a sheaf morphism `algebraMap : 𝒪_X ⟶ ringSheaf`
landing in the center of each ring of sections. -/
structure SheafOfAlgebras (X : Scheme.{0}) where
  ringSheaf : TopCat.Sheaf RingCat.{0} X
  algebraMap : X.ringCatSheaf ⟶ ringSheaf
  commutes : ∀ (U : X.Opens) (r : Γ(X, U)) (a : ringSheaf.obj.obj (op U)),
    algebraMap.hom.app (op U) r * a = a * algebraMap.hom.app (op U) r

/-- The ring of sections of a sheaf of `𝒪_X`-algebras over an open set `U`. -/
abbrev SheafOfAlgebras.sections {X : Scheme.{0}} (𝒜 : SheafOfAlgebras X)
    (U : X.Opens) : Type :=
  𝒜.ringSheaf.obj.obj (op U)

/-- The `Γ(X, U)`-algebra structure on `𝒜(U)`. -/
abbrev SheafOfAlgebras.sectionsAlgebra {X : Scheme.{0}} (𝒜 : SheafOfAlgebras X)
    (U : X.Opens) : Algebra Γ(X, U) (𝒜.sections U) :=
  (𝒜.algebraMap.hom.app (op U)).hom.toAlgebra' (𝒜.commutes U)

/-- A sheaf of `𝒪_X`-algebras `𝒜` is locally free of constant finite rank `n`
if `X` admits an open cover `{U i}` on which `𝒜|_{U i} ≅ 𝒪_{U i}^{⊕ n}` as
sheaves of `𝒪_{U i}`-modules. -/
def IsLocallyFreeOfRank {X : Scheme.{0}} (𝒜 : SheafOfAlgebras X) (n : ℕ) :
    Prop :=
  ∃ (ι : Type) (U : ι → X.Opens),
    (∀ x : X, ∃ i, x ∈ U i) ∧
    ∀ i : ι, ∃ (φ : ∀ (V : X.Opens), V ≤ U i →
        @LinearEquiv Γ(X, V) Γ(X, V) _ _ (RingHom.id _) (RingHom.id _) _ _
          (𝒜.sections V) (Fin n → Γ(X, V)) _ _
          (@Algebra.toModule _ _ _ _ (𝒜.sectionsAlgebra V)) _),
      ∀ (V W : X.Opens) (hVW : V ≤ W) (hW : W ≤ U i) (a : 𝒜.sections W)
        (j : Fin n),
        φ V (hVW.trans hW) ((𝒜.ringSheaf.obj.map (homOfLE hVW).op).hom a) j =
          (X.presheaf.map (homOfLE hVW).op).hom (φ W hW a j)

/-- For a `k`-scheme `X` (given by `k →+* Γ(X, ⊤)`), the induced `k`-algebra
structure on `Γ(X, U)` for an open set `U`. -/
noncomputable abbrev openKAlgebra {k : Type} [Field k] {X : Scheme.{0}}
    (str : k →+* Γ(X, ⊤)) (U : X.Opens) : Algebra k Γ(X, U) :=
  ((X.presheaf.map U.leTop.op).hom.comp str).toAlgebra

/-- A sheaf of `𝒪_X`-algebras `𝒜` on a `k`-scheme `X` arises from a locally
trivial `k`-algebra bundle (with algebra-isomorphism gluing morphisms) if `X`
is covered by open sets `U i` over which `𝒜(U i) ≃ₐ[Γ(X, U i)] Γ(X, U i) ⊗_k F`
for some associative unital `k`-algebra `F`. -/
def IsLocallyTrivialAlgebraBundle {k : Type} [Field k] {X : Scheme.{0}}
    (str : k →+* Γ(X, ⊤)) (𝒜 : SheafOfAlgebras X) : Prop :=
  ∃ (ι : Type) (U : ι → X.Opens),
    (∀ x : X, ∃ i, x ∈ U i) ∧
    ∀ i : ι, ∃ (F : Type) (_ : Ring F) (_ : Algebra k F),
      letI : Algebra Γ(X, U i) (𝒜.sections (U i)) := 𝒜.sectionsAlgebra (U i)
      letI : Algebra k Γ(X, U i) := openKAlgebra str (U i)
      Nonempty (𝒜.sections (U i) ≃ₐ[Γ(X, U i)] TensorProduct k Γ(X, U i) F)

/-- **MO 206609**: Does every sheaf of associative unital `𝒪_X`-algebras that
is locally free of constant finite rank on a `k`-scheme `X` arise from a
locally trivial algebra bundle (with algebra-isomorphism gluing morphisms)? -/
theorem main :
    ∀ (k : Type) [Field k] (X : Scheme.{0}) (str : k →+* Γ(X, ⊤))
      (𝒜 : SheafOfAlgebras X) (n : ℕ),
      IsLocallyFreeOfRank 𝒜 n →
      IsLocallyTrivialAlgebraBundle str 𝒜 := by
  sorry

end OMA.S_mo_206609
