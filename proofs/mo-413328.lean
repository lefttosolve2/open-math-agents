import OMAStatements.S_mo_413328
import Mathlib

open OMA

 theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  unfold OMA.S_mo_413328.flow
  constructor
  · intro t x y
    dsimp
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    ring_nf at h ⊢
    nlinarith
  constructor
  · intro x y
    constructor <;> ext <;> simp
  constructor
  · have hi : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
    have hc := (Real.hasDerivAt_sin (2 * Real.pi * 0)).comp 0 hi
    simpa [Function.comp_def] using hc
  · positivity
