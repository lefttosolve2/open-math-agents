import Mathlib

/-!
# Diffeomorphic resolutions and unbounded third Betti number
Source: https://mathoverflow.net/questions/503669 (Flyingpanda)
Credit: @asternberg

Blow up (y,x(x−f(t))) in affine three-space, with f=t^n−1.
The chart yv=x(x−f) has n ordinary nodes. Blowing up the two
smooth components successively gives a small resolution. The
charts on its inverse image are x=f+sv, y=sx and x=ry,
v=r(x−f). The restriction to the exceptional lines has image
the constants. We compute the cokernel, of dimension n−1.
-/
namespace OMA.S_mo_503669
open Module
def diag (n : ℕ) : ℂ →ₗ[ℂ] (Fin (n+1) → ℂ) :=
  { toFun := fun c _ => c
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
theorem main :
    (∀ x y v t : ℂ, (y*v=x*(x-t) ∧ v=0 ∧ y=0 ∧ 2*x-t=0 ∧ x=0) ↔
      x=0 ∧ y=0 ∧ v=0 ∧ t=0) ∧
    (∀ s v r y a : ℂ,
      (s*(a+s*v))*v = (a+s*v)*((a+s*v)-a) ∧
      y*(r*(r*y-a)) = r*y*(r*y-a) ∧
      (r*s=1 → r*(s*(a+s*v))=a+s*v ∧ r*((a+s*v)-a)=v)) ∧
    (∀ x y v t : ℂ, x*(x-t)-y*v = x^2-x*t-y*v ∧
      (x=0 → y=0 → v=0 → x-t=0 → t=0)) ∧
    ∀ m : ℕ, finrank ℂ ((Fin (m+1) → ℂ) ⧸ (diag m).range) = m := by
  sorry
end OMA.S_mo_503669
