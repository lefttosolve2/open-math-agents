import OMAStatements.S_mse_1704353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1704353.main := by
  have hinj : Function.Injective (fun t : ℕ => 65 * t + 4) := fun a b h => by
    simp at h
    omega
  refine Set.infinite_of_injective_forall_mem hinj (fun t => ?_)
  simp only [Set.mem_setOf_eq]
  exact ⟨⟨1300 * t ^ 2 + 160 * t + 5, by ring⟩, ⟨3380 * t ^ 2 + 416 * t + 13, by ring⟩⟩
