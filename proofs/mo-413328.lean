import OMAStatements.S_mo_413328

namespace OMA.P_mo_413328
open OMA.S_mo_413328

theorem solution :
  (∀ t x y, (flow t x y).1^2 + (flow t x y).2^2 = x^2+y^2) ∧
  (∀ x y, flow 0 x y = (x,y) ∧ flow 1 x y = (x,y)) ∧
  HasDerivAt (fun t => (flow t 1 0).2) (2*Real.pi) 0 ∧
  2*Real.pi ≠ 0 := by
  refine ⟨fun t x y => ?_, fun x y => ⟨?_, ?_⟩, ?_, by positivity⟩
  · dsimp only [flow]
    linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  · dsimp only [flow]; simp
  · dsimp only [flow]; simp
  · have hfun : (fun t : ℝ => (flow t 1 0).2) = fun t : ℝ => Real.sin (2 * Real.pi * t) := by
      ext t; dsimp only [flow]; ring
    rw [hfun]
    have hd := (Real.hasDerivAt_sin (2 * Real.pi * 0)).comp 0 ((hasDerivAt_id 0).const_mul (2 * Real.pi))
    have hval : Real.cos (2 * Real.pi * 0) * (2 * Real.pi * 1) = 2 * Real.pi := by simp
    rwa [hval] at hd

end OMA.P_mo_413328

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := OMA.P_mo_413328.solution
