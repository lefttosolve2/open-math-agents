import OMAStatements.S_mo_416854
open OMA.S_mo_416854
theorem OMA.solution : type_of% @OMA.S_mo_416854.main := by
  refine ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, 0, LinearMap.id, ?_, ?_, ?_,
    fun h => by simpa using LinearMap.congr_fun h 1⟩ <;> intros <;> simp [slice]
