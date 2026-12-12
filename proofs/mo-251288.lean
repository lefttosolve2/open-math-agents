import OMAStatements.S_mo_251288
import Mathlib

open OMA.S_mo_251288 in
theorem OMA.solution : type_of% @OMA.S_mo_251288.main := by
  refine ⟨fun Q => ⟨fun v => ?_, fun x hx => ?_⟩, ?_⟩
  · simp [cliffordNorm, cliffordNorm', CliffordAlgebra.ι_sq_scalar]
  · simp [cliffordNorm, cliffordNorm', hx]
  · intro h
    have hm := congrArg (fun S => CliffordAlgebra.ι (QuadraticMap.sq (R := ℝ)) 1 ∈ S) h
    simp [cliffordNorm, cliffordNorm', CliffordAlgebra.ι_sq_scalar] at hm
    let f := CliffordAlgebra.lift (QuadraticMap.sq (R := ℝ)) ⟨(LinearMap.id : ℝ →ₗ[ℝ] ℝ), fun m => by simp⟩
    have := congrArg f hm
    simp at this
    norm_num at this
