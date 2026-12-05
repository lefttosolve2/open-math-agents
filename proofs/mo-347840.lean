import OMAStatements.S_mo_347840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347840.main := by
  have hnd : ¬ DiscreteTopology ℝ := fun h =>
    not_subsingleton ℝ PreconnectedSpace.trivial_of_discrete
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, ?_⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, hnd, hnd,
    ContinuousMap.id ℝ, ?_⟩
  intro X _ _ _ K hK
  have h : (fun g : C(ℝ, X) => g.comp (ContinuousMap.id ℝ)) = id := by
    funext g
    exact ContinuousMap.comp_id g
  rw [h, Set.preimage_id]
  exact hK
