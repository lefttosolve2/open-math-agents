import Mathlib

/-! # Is there an upper bound on the number of critical points of a spherical harmonic on a local scale?
https://mathoverflow.net/questions/306326 -/
namespace OMA.S_mo_306326

abbrev Point := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ

def dot (x y : Point) : ℝ := ∑ i, x i * y i

/-- Solid spherical harmonics, to be restricted to the unit sphere. -/
def Harmonic (P : Poly) (d : ℕ) : Prop :=
  P ≠ 0 ∧ P.IsHomogeneous d ∧ (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0

/-- At a critical point the Euclidean gradient is normal to the sphere. -/
def critDisk (P : Poly) (d : ℕ) (c : Point) : Set Point :=
  {x | dot x x = 1 ∧ Real.arccos (dot c x) < 1 / (d : ℝ)^2 ∧
    ∃ a : ℝ, ∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i P) = a * x i}

theorem main : ∃ N : ℕ, ∀ (d : ℕ), 0 < d → ∀ P : Poly, Harmonic P d →
    ∀ c : Point, dot c c = 1 → (critDisk P d c).Finite ∧ (critDisk P d c).ncard ≤ N := by sorry
end OMA.S_mo_306326
