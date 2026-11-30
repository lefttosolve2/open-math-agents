import OMAStatements.S_mo_416854
import Mathlib

namespace OMA.P_mo_416854

lemma slice_zero {k A : Type} [Field k] [Ring A] [Bialgebra k A] :
    OMA.S_mo_416854.slice (0 : A →ₗ[k] k) = 0 := by
  unfold OMA.S_mo_416854.slice
  rw [TensorProduct.map_zero_left]
  simp

end OMA.P_mo_416854

theorem OMA.solution : type_of% @OMA.S_mo_416854.main := by
  refine ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, 0, LinearMap.id, ?_, ?_, ?_, ?_⟩
  · intro a
    simp
  · intro a b
    rw [OMA.P_mo_416854.slice_zero]
    simp
  · intro a
    rw [LinearMap.zero_comp, OMA.P_mo_416854.slice_zero]
  · intro h
    have h1 := congrArg (fun f : ℚ →ₗ[ℚ] ℚ => f 1) h
    simp at h1
