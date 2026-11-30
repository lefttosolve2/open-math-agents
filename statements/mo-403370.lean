import Mathlib

/-!
# The octic polynomial of a 3-ellipse

MathOverflow 403370, answer 403383, cites Nie, Parrilo, and Sturmfels,
Semidefinite Representation of the k-Ellipse, Theorem 1.1 and formula (5).
https://mathoverflow.net/a/403383
https://arxiv.org/abs/math/0702005

The eight signed distance factors are paired into four differences of squares.
Their product is a polynomial of total degree eight in the plane coordinates,
and it vanishes wherever the three distances sum to the prescribed radius.
-/

namespace OMA.S_mo_403370

noncomputable def distanceTo (z f : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((z 0 - f 0)^2 + (z 1 - f 1)^2)

def signedProduct (d a b c : ℝ) : ℝ :=
  ((d - a)^2 - (b + c)^2) * ((d - a)^2 - (b - c)^2) *
    ((d + a)^2 - (b + c)^2) * ((d + a)^2 - (b - c)^2)

theorem main : ∀ (f g h : Fin 2 → ℝ) (d : ℝ),
    ∃ p : MvPolynomial (Fin 2) ℝ, p.totalDegree = 8 ∧
      ∀ z : Fin 2 → ℝ,
        MvPolynomial.eval z p =
          signedProduct d (distanceTo z f) (distanceTo z g) (distanceTo z h) := by
  sorry

end OMA.S_mo_403370
