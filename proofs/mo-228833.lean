import OMAStatements.S_mo_228833
import Mathlib

-- Credit: @pankajarm

namespace OMA.X182w5

open OMA.S_mo_228833

theorem ftcCubic (c0 c1 c2 c3 a b : ℝ) :
    ∫ x in a..b, (c0 + c1*x + c2*x^2 + c3*x^3) =
      (c0*b + c1*b^2/2 + c2*b^3/3 + c3*b^4/4) - (c0*a + c1*a^2/2 + c2*a^3/3 + c3*a^4/4) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have h := ((((hasDerivAt_id x).const_mul c0).add ((hasDerivAt_pow 2 x).const_mul (c1/2))).add
      ((hasDerivAt_pow 3 x).const_mul (c2/3))).add ((hasDerivAt_pow 4 x).const_mul (c3/4))
    convert h using 1
    · funext y; simp; ring
    · simp; ring
  · exact (by fun_prop : Continuous fun x : ℝ => c0 + c1*x + c2*x^2 + c3*x^3).intervalIntegrable _ _

theorem massEq (u w : Face) : mass u w =
    2*((u.left+u.right)/2)*((w.left+w.right)/2)
    + (4/3)*(((u.left+u.right)/2)*dy w + dy u*((w.left+w.right)/2))
    + (4/3)*dy u*dy w + dx u*dx w/3 := by
  unfold mass areaInt
  set m := (u.left+u.right)/2
  set m' := (w.left+w.right)/2
  set p := dy u
  set p' := dy w
  set q := dx u
  set q' := dx w
  have inner : ∀ y : ℝ, (∫ x in (y/2 - 1)..(1 - y/2), val u x y * val w x y) =
      (2*m*m' + (2/3)*q*q') + (2*(m*p'+p*m') - m*m' - q*q')*y
        + (2*p*p' - (m*p'+p*m') + q*q'/2)*y^2 + (-p*p' - q*q'/12)*y^3 := by
    intro y
    rw [show (fun x => val u x y * val w x y) = fun x =>
        ((m + p*y)*(m'+p'*y)) + ((m+p*y)*q' + q*(m'+p'*y))*x + (q*q')*x^2 + 0*x^3 from by
      funext x; simp only [val, m, m', p, p', q, q']; ring]
    rw [ftcCubic]; ring
  rw [intervalIntegral.integral_congr (fun y _ => inner y), ftcCubic]
  ring

theorem energyEq (u w : Face) : energy u w = 2 * (dx u * dx w + dy u * dy w) := by
  unfold energy areaInt
  set c := dx u * dx w + dy u * dy w
  have inner : ∀ y : ℝ, (∫ _ in (y/2 - 1)..(1 - y/2), c) = 2*c + (-c)*y + 0*y^2 + 0*y^3 := by
    intro y; rw [intervalIntegral.integral_const]; simp; ring
  rw [intervalIntegral.integral_congr (fun y _ => inner y), ftcCubic]
  ring

theorem boundaryEq (u w : Face) : boundaryTerm u w = energy u w := by
  rw [energyEq]
  unfold boundaryTerm
  have e1 : (fun s => val w (2*s-1) 0 * baseFlux u) = fun s =>
      ((w.left+w.right)/2 - dx w) * baseFlux u + (2 * dx w * baseFlux u)*s + 0*s^2 + 0*s^3 := by
    funext s; simp only [val]; ring
  have e2 : (fun s => val w (s-1) (2*s) * leftFlux u) = fun s =>
      ((w.left+w.right)/2 - dx w) * leftFlux u + ((dx w + 2*dy w) * leftFlux u)*s + 0*s^2 + 0*s^3 := by
    funext s; simp only [val]; ring
  have e3 : (fun s => val w (1-s) (2*s) * rightFlux u) = fun s =>
      ((w.left+w.right)/2 + dx w) * rightFlux u + ((-dx w + 2*dy w) * rightFlux u)*s + 0*s^2 + 0*s^3 := by
    funext s; simp only [val]; ring
  rw [e1, e2, e3, ftcCubic, ftcCubic, ftcCubic]
  simp only [baseFlux, leftFlux, rightFlux]
  ring

theorem affineDeriv (a c x : ℝ) : HasDerivAt (fun z => a + c * z) c x := by
  simpa using ((hasDerivAt_id x).const_mul c).const_add a

noncomputable def wit (t : ℝ) : Field := ⟨Real.exp (-(3/2) * t), -Real.exp (-(3/2) * t), fun _ => 0⟩

theorem assembleMass (r : ℝ) (w : Field) :
    assemble mass (wit r) w = Real.exp (-(3/2) * r) * ((4/3) * (w.north - w.south)) := by
  simp only [assemble, Fin.sum_univ_four, massEq, cap, wit, dx, dy]
  ring_nf

theorem assembleEnergy (r : ℝ) (w : Field) :
    assemble energy (wit r) w = Real.exp (-(3/2) * r) * (2 * (w.north - w.south)) := by
  simp only [assemble, Fin.sum_univ_four, energyEq, cap, wit, dx, dy]
  ring_nf

theorem solutionAux : type_of% @OMA.S_mo_228833.main := by
  refine ⟨?_, ?_, boundaryEq, ?_⟩
  · intro f
    refine ⟨by simp only [val, dx, dy]; ring, by simp only [val, dx, dy]; ring,
      by simp only [val, dx, dy]; ring, fun x y => ⟨?_, ?_⟩⟩
    · have h := affineDeriv ((f.left + f.right)/2 + dy f * y) (dx f) x
      convert h using 1; funext z; simp only [val]; ring
    · have h := affineDeriv ((f.left + f.right)/2 + dx f * x) (dy f) y
      convert h using 1; funext z; simp only [val]
  · intro w p s i
    constructor
    · simp only [val, cap, dx, dy]; ring
    · simp only [val, cap, dx, dy]; ring
  · refine ⟨wit, ?_, ?_⟩
    · intro w t
      simp only [assembleMass, assembleEnergy]
      have h : HasDerivAt (fun r => Real.exp (-(3/2) * r) * ((4/3) * (w.north - w.south)))
          (Real.exp (-(3/2) * t) * (-(3/2) * 1) * ((4/3) * (w.north - w.south))) t :=
        (((hasDerivAt_id t).const_mul (-(3/2) : ℝ)).exp).mul_const ((4/3) * (w.north - w.south))
      exact h.congr_deriv (by ring)
    · intro t
      have hp := Real.exp_pos (-(3/2) * t)
      refine ⟨?_, ?_⟩
      · simp only [assemble, Fin.sum_univ_four, boundaryEq, energyEq, cap, wit, dx, dy]
        nlinarith [mul_pos hp hp]
      · intro i
        simp only [rightFlux, leftFlux, cap, wit, dx, dy]
        ring_nf
        positivity

end OMA.X182w5

theorem OMA.solution : type_of% @OMA.S_mo_228833.main := OMA.X182w5.solutionAux
