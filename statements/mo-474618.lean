import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.AddCommGrpCat
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Sheaf cohomology of non-paracompact manifolds

Source: https://mathoverflow.net/questions/474618

The MathOverflow post asks two questions about non-paracompact Hausdorff manifolds:
1. (Serre vanishing analogue) Does the higher sheaf cohomology of the sheaf
   `C(-, ℝ)` of real-valued continuous functions vanish on non-paracompact Hausdorff manifolds?
2. (Artin vanishing analogue) What is the cohomological dimension / vanishing range for constant
   sheaves and local systems? (As noted in the post's update and comments, Sella's theorem gives
   the comparison with singular cohomology for locally contractible spaces.)

This file formalizes Question 1: whether `H^k(M, C(-, ℝ))` is trivial (`Subsingleton`) for all
`k > 0` on every connected smooth (`C^∞`, i.e. `⊤ : ℕ∞`) non-paracompact Hausdorff `n`-manifold
`M` without boundary, using Mathlib's derived-functor sheaf cohomology `CategoryTheory.Sheaf.H`.
Assuming `ConnectedSpace M` and `IsManifold ... (⊤ : ℕ∞) M` in the antecedent matches the smooth
manifold context of the linked Serre-Swan discussion and strictly strengthens any refutation
(since every connected `C^∞` manifold is in particular a topological manifold).
-/

namespace OMA.S_mo_474618

open CategoryTheory Opposite TopologicalSpace

/-- The presheaf of additive groups of real-valued continuous functions on `M`. -/
noncomputable def continuousRealPresheaf (M : Type) [TopologicalSpace M] :
    TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of M) where
  obj U := AddCommGrpCat.of C(U.unop, ℝ)
  map f := AddCommGrpCat.ofHom
    { toFun := fun g =>
        g.comp ⟨Opens.inclusion f.unop.le, (Opens.isOpenEmbedding_of_le f.unop.le).continuous⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Identification of the underlying `Type`-valued presheaf with Mathlib's continuous
subpresheaf. -/
noncomputable def continuousRealPresheafForgetIso (M : Type) [TopologicalSpace M] :
    continuousRealPresheaf M ⋙ forget AddCommGrpCat.{0} ≅
      TopCat.subpresheafToTypes (TopCat.continuousPrelocal (TopCat.of M) ℝ) :=
  NatIso.ofComponents fun _ =>
    { hom := TypeCat.ofHom (fun f => ⟨f.toFun, f.continuous⟩)
      inv := TypeCat.ofHom (fun f => ⟨f.1, f.2⟩) }

/-- The sheaf of real-valued continuous functions `C(-, ℝ)` on `M` valued in `AddCommGrpCat`. -/
noncomputable def continuousRealSheaf (M : Type) [TopologicalSpace M] :
    Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0} :=
  ⟨continuousRealPresheaf M,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{0}) _).mpr
      (TopCat.Presheaf.isSheaf_of_iso (continuousRealPresheafForgetIso M).symm
        (TopCat.subpresheafToTypes.isSheaf (TopCat.continuousLocal (TopCat.of M) ℝ)))⟩

/-- Question 1 of MO 474618: vanishing of higher sheaf cohomology of `C(-, ℝ)` on connected
smooth (`C^∞`) non-paracompact Hausdorff manifolds. -/
theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞) M],
      ¬ ParacompactSpace M →
      ∀ k : ℕ, 0 < k →
        Subsingleton (@Sheaf.H _ _ _ (continuousRealSheaf M) _
          (HasExt.standard _) k) := by
  sorry

end OMA.S_mo_474618
