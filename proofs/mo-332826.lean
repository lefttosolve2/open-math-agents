import OMAStatements.S_mo_332826
import Mathlib

/-!
Take the constant function g = f 0 + 1, which differs from f at 0. Its gradient is
identically zero, so the inner product vanishes, and the Lie bracket with the zero
vector field is zero.
-/

open scoped Gradient in
theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  refine ⟨fun _ => f 0 + 1, fun h => by have h0 := congrFun h 0; linarith, fun x => ?_⟩
  have hg : (∇ fun _ : EuclideanSpace ℝ (Fin 3) => f 0 + 1) = 0 := gradient_fun_const' (f 0 + 1)
  rw [hg]
  exact ⟨inner_zero_right _, by rw [VectorField.lieBracket_zero_right]; rfl⟩
