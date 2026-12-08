import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# MathOverflow 172414: Infinite Dimensional Weil Restriction and Ind-scheme

Reference: https://mathoverflow.net/questions/172414

Let `p` be a prime, `𝔽_p = ZMod p` the finite field with `p` elements, and `k` a perfect field
over `𝔽_p`, not necessarily finite. Is the Weil restriction `Res_{k / 𝔽_p} (ℙ¹_k)` representable
by an ind-scheme over `𝔽_p`?

We formalize `ℙ¹_k` as `Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)` over `Spec k`, the
Weil restriction `Res_{k / 𝔽_p} (ℙ¹_k)` as the exact pullback-yoneda functor on `Over (Spec 𝔽_p)`,
and ind-scheme representability via arbitrary filtered diagrams of `𝔽_p`-schemes with closed
immersion transition morphisms (in arbitrary universes `v`, `w`, with no finiteness, affine,
separatedness, or quasi-compactness restrictions on the schemes `X i`). On affine `𝔽_p`-schemes,
filtered colimits in `Type u` commute with finite limits, so this `IsColimit` condition agrees with
colimit representability in presheaves as well as in Zariski, etale, fppf, and fpqc sheaves.
-/

namespace OMA.S_mo_172414

open CategoryTheory Opposite AlgebraicGeometry

universe u v w

/-- The base affine scheme `Spec 𝔽_p` in universe `u`. -/
noncomputable def specFp (p : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} (ZMod p)))

/-- The affine scheme `Spec k` for a field `k : Type u`. -/
noncomputable def specK (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

/-- The structure morphism `Spec k ⟶ Spec 𝔽_p`. -/
noncomputable def specKToSpecFp (p : ℕ) (k : Type u) [Field k] [Algebra (ZMod p) k] :
    specK k ⟶ specFp.{u} p :=
  Spec.map (CommRingCat.ofHom
    ((algebraMap (ZMod p) k).comp (ULift.ringEquiv (R := ZMod p)).toRingHom))

/-- The projective line `ℙ¹_k = Proj k[X₀, X₁]`. -/
noncomputable def projLine (k : Type u) [Field k] : Scheme.{u} :=
  let _ : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 2) k) := MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)

/-- The canonical structure morphism `ℙ¹_k ⟶ Spec k`. -/
noncomputable def projLineToSpec (k : Type u) [Field k] :
    projLine k ⟶ specK k :=
  let _ : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 2) k) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) k) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin 2) k 0)))

/-- The Weil restriction functor `Res_{k / 𝔽_p} (ℙ¹_k)` on `𝔽_p`-schemes:
`T ↦ Hom_{Sch / Spec k}(T ×_{Spec 𝔽_p} Spec k, ℙ¹_k)`. -/
noncomputable def weilRestrictionP1 (p : ℕ) (k : Type u) [Field k] [Algebra (ZMod p) k] :
    (Over (specFp.{u} p))ᵒᵖ ⥤ Type u :=
  (Over.pullback (specKToSpecFp.{u} p k)).op ⋙
    yoneda.obj (Over.mk (projLineToSpec k))

/-- A functor `F : (Over S)ᵒᵖ ⥤ Type u` is representable by a (strict) ind-scheme over `S`
if there exists a filtered (or empty) diagram `X : I ⥤ Over S` of `S`-schemes whose transition
morphisms are closed immersions, with a cocone `ι : X ⋙ yoneda ⟶ const F` that is a colimit
on every affine `S`-scheme. -/
def IsIndScheme {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) : Prop :=
  ∃ (I : Type v) (_ : Category.{w} I) (_ : IsFilteredOrEmpty I)
    (X : I ⥤ Over S) (ι : X ⋙ yoneda ⟶ (Functor.const I).obj F),
    (∀ {i j : I} (f : i ⟶ j), IsClosedImmersion (X.map f).left) ∧
    ∀ (T : Over S), IsAffine T.left →
      Nonempty (Limits.IsColimit
        (((evaluation (Over S)ᵒᵖ (Type u)).obj (op T)).mapCocone ⟨F, ι⟩))

/-- Main question of MathOverflow 172414: for every prime `p` and every perfect field `k` over
`𝔽_p`, is `Res_{k / 𝔽_p} (ℙ¹_k)` representable by an ind-scheme over `𝔽_p`? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [Algebra (ZMod p) k] [PerfectField k],
      IsIndScheme.{u, v, w} (weilRestrictionP1.{u} p k) := by
  sorry

end OMA.S_mo_172414
