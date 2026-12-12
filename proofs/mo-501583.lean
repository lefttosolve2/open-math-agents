import OMAStatements.S_mo_501583
import Mathlib

/-!
# A good split place with opposite local and global answers

An isogeny dividing a scalar with unit differential has a two-sided
formal inverse. For the other side, the example has a quadratic
descent element whose norm is 53 times a rational square, although it
has a square root locally. We construct the local root by two simple
Hensel lifts directly in the 2-adic integers.
-/

namespace OMA.S_mo_501583
open Polynomial

lemma small (c : ℤ_[2]) : ‖2*c‖ < 1 := by
  apply (PadicInt.norm_lt_one_iff_dvd _).mpr
  norm_num

lemma unit (c : ℤ_[2]) : ‖1 + 2*c‖ = 1 := by
  have h := small c
  rw [PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact h.ne'),norm_one,max_eq_left h.le]

lemma root (a b c : ℤ_[2]) : ∃ z, 2*a*z^2 + (1+2*b)*z + c = 0 := by
  let F : Polynomial ℤ_[2] := C (2*a)*X^2 + C (1+2*b)*X + C c
  have h : ‖aeval (-c) F‖ < ‖aeval (-c) (derivative F)‖^2 := by
    have h1 : aeval (-c) F = 2*(a*c^2-b*c) := by
      simp [F]
      ring
    have h2 : aeval (-c) (derivative F) = 1+2*(b-2*a*c) := by
      simp [F,derivative_mul]
      ring
    rw [h1,h2,unit,one_pow]
    exact small _
  obtain ⟨z,hz,_⟩ := hensels_lemma h
  exact ⟨z,by simpa [F] using hz⟩

lemma localSq : ∃ r z s : ℤ_[2], r = 23 + 32*z ∧ r^2 + 7*r + 14 = 0 ∧ s^2 = 53*(11-r) := by
  obtain ⟨z,h⟩ := root 16 26 22
  obtain ⟨w,k⟩ := root 1 0 (20+53*z)
  refine ⟨23+32*z,z,2*(1+4*w),rfl,?_,?_⟩
  · linear_combination 32*h
  · linear_combination 32*k

lemma nonsquare : ¬globalSquare := by
  rintro ⟨u,v,a,b⟩
  have q : ((u^2-7*u*v+14*v^2)/106)^2 = (53 : ℚ) := by
    have e : (u^2-7*u*v+14*v^2)^2 =
        (u^2-14*v^2)^2-7*(u^2-14*v^2)*(2*u*v-7*v^2)+14*(2*u*v-7*v^2)^2 := by ring
    rw [div_pow,e,a,b]
    norm_num
  have h := Nat.Prime.irrational_sqrt (show Nat.Prime 53 by decide)
  apply h
  let m := (u^2-7*u*v+14*v^2)/106
  have hm : (m:ℝ)^2 = (↑(53:ℕ):ℝ) := by exact_mod_cast q
  exact ⟨|m|, by rw [Rat.cast_abs, ← hm, Real.sqrt_sq_eq_abs]⟩

end OMA.S_mo_501583

open OMA.S_mo_501583

theorem OMA.solution : type_of% @OMA.S_mo_501583.main := by
  refine ⟨?_,?_,⟨?_,?_,?_⟩,?_,nonsquare,localSq⟩
  · intro R _ f b hf h
    have u : IsUnit (f.coeff 1) := isUnit_of_mul_isUnit_right h
    exact ⟨f.substInvOfIsUnit u,PowerSeries.constantCoeff_substInvOfIsUnit _ _,
      PowerSeries.subst_substInvOfIsUnit_right _ hf u,PowerSeries.subst_substInvOfIsUnit_left _ hf u⟩
  · intro X Y Z _ _ _ φ red ker x y r e
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,r,sub_self]) (by rw [map_sub,e,sub_self]))
  · norm_num [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  · norm_num [curve,WeierstrassCurve.Δ,WeierstrassCurve.c₄,WeierstrassCurve.b₂,
      WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  · intro x y
    unfold rhs
    ring
  · norm_num [rhs,curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
