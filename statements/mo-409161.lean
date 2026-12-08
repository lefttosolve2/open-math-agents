import Mathlib

/-!
# Is a linear vector field a geodesible vector field?

Source: https://mathoverflow.net/questions/409161
Credit: @bufoproover

Let A be a nonsingular real n × n matrix. Is there a Riemannian metric on
ℝⁿ ∖ {0} for which all trajectories of x′ = Ax are unparametrized geodesics?
The source gives an affirmative answer for n = 2. The theorem states the
affirmative proposition in arbitrary positive dimension.

Coordinates and matrix indices run from 0 to n − 1. A metric is represented
in standard coordinates by a smooth field of symmetric positive definite
matrices on the punctured space; its value at the origin is unused. One
metric must work for every trajectory. Since A is nonsingular, the velocity
is nowhere zero on the punctured space. The coordinate equation pairs the
Levi-Civita acceleration with every tangent vector and requires the
acceleration to be a scalar multiple of the velocity at each point. Neither
metric completeness nor preservation of the original time parameter is required.
-/

namespace OMA.S_mo_409161

open scoped ContDiff Matrix.Norms.Elementwise

def punctured (n : ℕ) : Set (Fin n → ℝ) := {x | x ≠ 0}

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 0 < n → A.det ≠ 0 →
      ∃ g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
        ContDiffOn ℝ ∞ g (punctured n) ∧
        (∀ x : ↥(punctured n), (g x.val).PosDef) ∧
        ∀ x : ↥(punctured n),
          let v := A.mulVec x.val
          let a := A.mulVec v
          let dg := fderivWithin ℝ g (punctured n) x.val
          ∃ c : ℝ, ∀ w : Fin n → ℝ,
            dotProduct w ((g x.val).mulVec a) +
                dotProduct w ((dg v).mulVec v) -
                dotProduct v ((dg w).mulVec v) / 2 =
              c * dotProduct w ((g x.val).mulVec v) := by
  sorry

end OMA.S_mo_409161
