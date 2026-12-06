import OMAStatements.S_mse_2400865
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2400865.main := by
  intro f hf u v
  have h1 : HasDerivAt (fun u' => f (Real.sin u' + Real.cos v)) (deriv f (Real.sin u + Real.cos v) * Real.cos u) u :=
    (hf _).hasDerivAt.comp u ((Real.hasDerivAt_sin u).add_const _)
  have h2 : HasDerivAt (fun v' => f (Real.sin u + Real.cos v')) (deriv f (Real.sin u + Real.cos v) * -Real.sin v) v :=
    (hf _).hasDerivAt.comp v ((Real.hasDerivAt_cos v).const_add _)
  rw [h1.deriv, h2.deriv]
  ring
