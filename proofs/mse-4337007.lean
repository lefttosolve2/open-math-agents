import OMAStatements.S_mse_4337007
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4337007.main := by
  intro α _
  obtain ⟨a⟩ := Infinite.nonempty α
  refine ⟨{a}ᶜ, ⟨Set.subset_univ _, fun h => ?_⟩, (Set.finite_singleton a).infinite_compl⟩
  exact absurd (Set.mem_singleton a) (h (Set.mem_univ a))
