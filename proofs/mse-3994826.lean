import OMAStatements.S_mse_3994826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3994826.main := by
  intro α S h
  haveI := h.to_subtype
  let e := Infinite.natEmbedding S
  refine ⟨Set.range (fun n : ℕ => ((e n : S) : α)), ?_, Set.countable_range _, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (e n).2
  · exact Set.infinite_range_of_injective (fun a b hab => e.injective (Subtype.ext hab))
