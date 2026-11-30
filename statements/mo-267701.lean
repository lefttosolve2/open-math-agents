import Mathlib

/-!
# Propagation along the zero section outside the microsupport

https://mathoverflow.net/questions/267701

For an abelian sheaf on a smooth real manifold, form the microsupport by
closing the failure locus of the stated cohomological propagation condition
in the cotangent bundle. If the zero covector at a point is outside this
closure, propagation holds at the zero covectors of nearby points.
-/

open CategoryTheory TopologicalSpace
open scoped ContDiff Manifold Topology

namespace OMA.S_mo_267701

universe u

section Cohomology

variable {X : TopCat.{u}}

noncomputable abbrev intersectOpens (W : Opens X) : Opens X ⥤ Opens X where
  obj U := U ⊓ W
  map f := (inf_le_inf_right W f.le).hom

/-- Restriction from U to U ∩ W, followed by passage to the stalk at x. -/
noncomputable def restrictionOnStalk (P : X.Presheaf AddCommGrpCat.{u})
    (W : Opens X) (x : X) :
    P.stalk x ⟶ TopCat.Presheaf.stalk (X := X) ((intersectOpens W).op ⋙ P) x := by
  let restrict : P ⟶ (intersectOpens W).op ⋙ P :=
    { app := fun U => by
        change P.obj U ⟶ P.obj (Opposite.op (U.unop ⊓ W))
        exact P.map (Opens.infLELeft U.unop W).op
      naturality := by
        intro U V f
        change P.map f ≫ P.map (Opens.infLELeft V.unop W).op =
          P.map (Opens.infLELeft U.unop W).op ≫ P.map ((intersectOpens W).op.map f)
        calc
          _ = P.map (f ≫ (Opens.infLELeft V.unop W).op) :=
            (P.map_comp _ _).symm
          _ = P.map ((Opens.infLELeft U.unop W).op ≫ (intersectOpens W).op.map f) :=
            congrArg (fun g : U ⟶ Opposite.op (V.unop ⊓ W) => P.map g)
              (Subsingleton.elim _ _)
          _ = _ := P.map_comp _ _ }
  exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map restrict

end Cohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M]

abbrev CotangentBundle (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :=
  Bundle.TotalSpace (E →L[ℝ] ℝ)
    (fun x : M => TangentSpace (𝓘(ℝ, E)) x →L[ℝ] Bundle.Trivial M ℝ x)

noncomputable def Propagates (F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of M))
    (p : CotangentBundle E M) : Prop :=
  ∀ (V : Opens (TopCat.of M)) (_ : p.proj ∈ V) (φ : M → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) 1 φ V),
    φ p.proj = 0 →
    mfderivWithin (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) φ V p.proj = p.snd →
    ∀ j : ℕ,
      let W : Opens (TopCat.of M) :=
        ⟨(V : Set M) ∩ φ ⁻¹' Set.Iio 0,
          hφ.continuousOn.isOpen_inter_preimage V.isOpen isOpen_Iio⟩
      IsIso (restrictionOnStalk (CategoryTheory.Sheaf.cohomologyPresheaf F j) W p.proj)

noncomputable def microsupport (F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of M)) :
    Set (CotangentBundle E M) :=
  closure {p | ¬ Propagates F p}

theorem main : ∀ [FiniteDimensional ℝ E] (F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of M)) (x : M),
    (Bundle.zeroSection (E →L[ℝ] ℝ) _ x : CotangentBundle E M) ∉ microsupport F →
    ∀ᶠ y in 𝓝 x, Propagates F (Bundle.zeroSection (E →L[ℝ] ℝ) _ y : CotangentBundle E M) := by
  sorry

end OMA.S_mo_267701
