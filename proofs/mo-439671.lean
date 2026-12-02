import OMAStatements.S_mo_439671
import Mathlib
open OMA.S_mo_439671
 theorem OMA.solution : type_of% @OMA.S_mo_439671.main := by
  intro d G V _ _ _ _ _ R L h1 hm hp
  have hz : (0 : X d) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  refine ⟨{ toFun := fun g => L g 0, map_one' := h1 0 hz, map_mul' := fun g h => by simpa using hm g h 0 hz }, ?_⟩
  intro g x hx
  ext v
  let f : X d → V := fun y => L g ((R g).symm y) v
  have hr : R g x ∈ Metric.ball (0 : X d) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hd : DifferentiableOn ℝ f (Metric.ball (0 : X d) 1) := by
    intro y hy
    exact (hp g v y hy).differentiableAt.differentiableWithinAt
  have hderiv : ∀ y ∈ Metric.ball (0 : X d) 1,
      fderivWithin ℝ f (Metric.ball (0 : X d) 1) y = 0 := by
    intro y hy
    exact (hp g v y hy).hasFDerivWithinAt.fderivWithin
      (Metric.isOpen_ball.uniqueDiffOn y hy)
  have he := (convex_ball (0 : X d) (1 : ℝ)).is_const_of_fderivWithin_eq_zero
    hd hderiv hr hz
  simpa [f] using he
