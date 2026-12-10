import OMAStatements.S_arxiv_2311_00200
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

-- Crux: For every type T and all subsets S U : Set T, the square of subtype
-- inclusions from S ∩ U into S and U and from S and U into S ∪ U is a pushout in Type.

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_00200.main := by
  intro C _ X A B
  refine { toCommSq := ⟨?_⟩, isColimit' := ?_ }
  · rfl
  · refine ⟨evaluationJointlyReflectsColimits _ fun c => ?_⟩
    refine (PushoutCocone.isColimitMapCoconeEquiv _ ((evaluation _ _).obj c)).symm ?_
    have square : Lattice.BicartSq ((A ⊓ B).obj c) (A.obj c) (B.obj c) ((A ⊔ B).obj c) :=
      ⟨rfl, rfl⟩
    exact (Types.isPushout_of_bicartSq square).isColimit
