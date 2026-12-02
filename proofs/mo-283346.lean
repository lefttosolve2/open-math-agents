import OMAStatements.S_mo_283346
import Mathlib

namespace W264M283

universe u

open TopologicalSpace

theorem closureImage_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (h : C(Y, Z)) (s : Closeds X) :
    OMA.S_mo_283346.closureImage h (OMA.S_mo_283346.closureImage f s) =
      OMA.S_mo_283346.closureImage (h.comp f) s := by
  apply Closeds.ext
  simp only [OMA.S_mo_283346.closureImage, Closeds.coe_closure, ContinuousMap.coe_comp]
  rw [Set.image_comp]
  apply subset_antisymm
  · exact closure_minimal (image_closure_subset_closure_image h.continuous) isClosed_closure
  · exact closure_mono (Set.image_mono subset_closure)

theorem closureImage_id {X : Type u} [TopologicalSpace X] (s : Closeds X) :
    OMA.S_mo_283346.closureImage (ContinuousMap.id X) s = s := by
  apply Closeds.ext
  simp only [OMA.S_mo_283346.closureImage, Closeds.coe_closure, ContinuousMap.coe_id,
    Set.image_id]
  exact s.isClosed.closure_eq

noncomputable def tau (X : Type u) (t : TopologicalSpace X) : TopologicalSpace (@Closeds X t) :=
  letI := t
  ⨅ (Z : Type u) (m : MetricSpace Z),
    letI := m
    ⨅ (h : C(X, Z)), TopologicalSpace.induced (OMA.S_mo_283346.closureImage h)
      (Closeds.uniformSpace (α := Z)).toTopologicalSpace

theorem tau_cont (X Y : Type u) [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
    (f : C(X, Y)) : @Continuous _ _ (tau X tX) (tau Y tY) (OMA.S_mo_283346.closureImage f) := by
  rw [continuous_iff_le_induced]
  unfold tau
  simp only [induced_iInf, induced_compose]
  refine le_iInf fun Z => le_iInf fun m => le_iInf fun h => ?_
  refine iInf_le_of_le Z (iInf_le_of_le m (iInf_le_of_le (h.comp f) (le_of_eq ?_)))
  congr 1
  funext s
  exact (closureImage_comp f h s).symm

theorem tau_eq (X : Type u) [MetricSpace X] [CompactSpace X] :
    tau X (inferInstance : TopologicalSpace X) =
      (@Closeds.uniformSpace X (inferInstance : UniformSpace X)).toTopologicalSpace := by
  apply le_antisymm
  · refine iInf_le_of_le X (iInf_le_of_le inferInstance (iInf_le_of_le (ContinuousMap.id X)
      (le_of_eq ?_)))
    have : OMA.S_mo_283346.closureImage (ContinuousMap.id X) = id := funext closureImage_id
    rw [this, induced_id]
  · refine le_iInf fun Z => le_iInf fun m => le_iInf fun h => ?_
    rw [← continuous_iff_le_induced]
    letI := UniformSpace.hausdorff X
    letI := UniformSpace.hausdorff Z
    have hu : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h.continuous
    have : UniformContinuous (OMA.S_mo_283346.closureImage h) :=
      Closeds.uniformContinuous_closure.comp
        ((@UniformContinuous.image_hausdorff X Z _ _ _ hu).comp Closeds.uniformContinuous_coe)
    exact this.continuous

end W264M283

theorem OMA.solution : type_of% @OMA.S_mo_283346.main :=
  ⟨W264M283.tau, fun X Y _ _ f => W264M283.tau_cont X Y f, fun X _ _ => W264M283.tau_eq X⟩
