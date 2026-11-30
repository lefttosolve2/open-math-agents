import OMAStatements.S_mo_416854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416854.main := by
  refine ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, 0, LinearMap.id, ?_, ?_, ?_, ?_⟩
  · intro a; simp [OMA.S_mo_416854.slice]
  · intro a b; simp [OMA.S_mo_416854.slice]
  · intro a; simp [OMA.S_mo_416854.slice]
  · intro h
    have := LinearMap.congr_fun h 1
    simp at this
