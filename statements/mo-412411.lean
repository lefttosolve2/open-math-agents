import Mathlib

noncomputable section
/-! MO 412411. An explicit absolutely convergent separated series for the harmonic
potential in a 2 by 1 rectangle. The bottom potential is normalized to zero.
The prescribed increasing outward derivative on the left is equivalent to
the inward x-derivative -y. All four boundary conditions hold up to their
endpoints. The top left corner attains the largest value. Frequencies with
even indices vanish, so the formulas also give a series over odd indices.
See https://mathoverflow.net/questions/412411 for the problem. -/
namespace OMA.S_mo_412411
open Real Set Filter Topology

def freq (n : ℕ) : ℝ := π*(n:ℝ)/2
def amp (n : ℕ) : ℝ := 2*sin (freq n)/(freq n)^2
def coeff (n : ℕ) : ℝ := amp n/(freq n * sinh (2*freq n))
def mode (n : ℕ) (x y : ℝ) : ℝ := coeff n * cosh ((2-x)*freq n) * sin (freq n*y)
def value (x y : ℝ) : ℝ := ∑' n, mode n x y

theorem main :
    (∀ x ∈ Icc (0:ℝ) 2, ∀ y : ℝ, Summable (fun n => mode n x y)) ∧
    (∀ x ∈ Ioo (0:ℝ) 2, ∀ y ∈ Ioo (0:ℝ) 1,
      deriv (fun t => deriv (fun r => value r y) t) x + deriv (deriv (value x)) y = 0) ∧
    (∀ x ∈ Icc (0:ℝ) 2, value x 0 = 0 ∧ HasDerivAt (value x) 0 1) ∧
    (∀ y ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun x => value x y) (-y) (Ici 0) 0 ∧
      HasDerivWithinAt (fun x => value x y) 0 (Iic 2) 2) ∧
    (∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 1, value x y ≤ value 0 1) ∧
    value 0 1 = ∑' n : ℕ, 2*(sin (freq n))^2*cosh (2*freq n) /
      ((freq n)^3*sinh (2*freq n)) := by
  sorry
end OMA.S_mo_412411
