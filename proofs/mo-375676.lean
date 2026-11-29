import OMAStatements.S_mo_375676
import Mathlib

open OMA.S_mo_375676 MeasureTheory Filter Topology ZeroAtInfty TopologicalSpace

namespace OMA.P_mo_375676

variable {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- Extend `f ∈ C₀(X, ℝ)` by `0` at the point at infinity. -/
noncomputable def ext (f : C₀(X, ℝ)) : C(OnePoint X, ℝ) where
  toFun p := p.elim 0 f
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p
    induction p using OnePoint.rec with
    | infty =>
      rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
      simpa [Function.comp_def] using f.zero_at_infty'
    | coe x =>
      rw [OnePoint.continuousAt_coe]
      simpa [Function.comp_def] using f.continuous.continuousAt

lemma ext_coe (f : C₀(X, ℝ)) (x : X) : ext f (x : OnePoint X) = f x := rfl
lemma ext_infty (f : C₀(X, ℝ)) : ext f (OnePoint.infty) = 0 := rfl

lemma isometry_ext : Isometry (ext : C₀(X, ℝ) → C(OnePoint X, ℝ)) := by
  refine Isometry.of_dist_eq fun f g => le_antisymm ?_ ?_
  · refine (ContinuousMap.dist_le dist_nonneg).2 fun p => ?_
    induction p using OnePoint.rec with
    | infty => simp [ext_infty]
    | coe x =>
      rw [ext_coe, ext_coe, ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := f.toBCF) (g := g.toBCF) x
  · rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun x => ?_
    have := ContinuousMap.dist_apply_le_dist (f := ext f) (g := ext g) (x : OnePoint X)
    simpa [ext_coe] using this

end OMA.P_mo_375676

open OMA.P_mo_375676

theorem OMA.solution : type_of% @OMA.S_mo_375676.main := by
  intro n Ω _
  haveI : SecondCountableTopology (OnePoint (EuclideanSpace ℝ (Fin n))) :=
    (onePointEquivSphereOfFinrankEq (ι := Fin (n + 1)) (V := EuclideanSpace ℝ (Fin n))
      (by simp)).secondCountableTopology
  haveI : SecondCountableTopology C(OnePoint (EuclideanSpace ℝ (Fin n)), ℝ) := inferInstance
  haveI : SecondCountableTopology C₀(EuclideanSpace ℝ (Fin n), ℝ) :=
    (isometry_ext (X := EuclideanSpace ℝ (Fin n))).isEmbedding.isInducing.secondCountableTopology
  haveI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  infer_instance
