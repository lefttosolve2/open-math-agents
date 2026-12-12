import Mathlib

/-!
# An obstruction to being a covariant Hessian

Lozio
Source https://mathoverflow.net/questions/484385 by Sam Blitz.
See also Robert Bryant's comment on compatibility conditions for fixed
metrics. This counterexample allows the conformal factor itself to vary.

We answer the explicit question about obstructions to local solvability of
the displayed modified Hessian equation. Take the symmetric tensor with
diagonal entries a and −a and zero mixed entries. It is nondegenerate
near the origin. The question allows indefinite T. We use l = log Ω,
so every smooth positive conformal factor is allowed. Raising the index
as in the post cancels the factor Ω⁻². The unknown functions need only
be defined by their germs at zero.

We rule out even C³ local solutions. The directional derivatives X and Y
are the coordinate partials. A germ at zero is represented by an arbitrary
function on the plane, with differentiability and the PDE imposed locally.
-/

namespace OMA.S_mo_484385
open Filter Topology
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Fn := Plane → ℝ

def X (g : Fn) (z : Plane) := fderiv ℝ g z (1,0)
def Y (g : Fn) (z : Plane) := fderiv ℝ g z (0,1)
def a (z : Plane) := 1 + z.1^2 - z.2^2

def solves (f l : Fn) (z : Plane) : Prop :=
  X (X f) z + X l z * X f z - Y l z * Y f z = a z ∧
  Y (X f) z + X l z * Y f z + Y l z * X f z = 0 ∧
  X (Y f) z + X l z * Y f z + Y l z * X f z = 0 ∧
  Y (Y f) z - X l z * X f z + Y l z * Y f z = -a z

theorem main :
    (∀ᶠ z : Plane in 𝓝 0, a z * (-a z) ≠ 0) ∧
    ¬ ∃ f Ω : Fn, ContDiffAt ℝ 3 f 0 ∧ ContDiffAt ℝ 3 Ω 0 ∧ 0 < Ω 0 ∧
      ∀ᶠ z in 𝓝 (0 : Plane), solves f (fun p => Real.log (Ω p)) z := by
  sorry

end
end OMA.S_mo_484385

