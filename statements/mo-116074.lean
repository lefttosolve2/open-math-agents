import Mathlib

/-!
# Normalization of the connection on the lens-space Hopf bundle

MathOverflow question 116074, answered by Michael Murray.
https://mathoverflow.net/questions/116074

For the circle action on the quotient of the Hopf sphere by the n-th
roots of unity, the orbit at z lifts to exp(it/n) z. The pullback of
the circle Maurer–Cartan form along t ↦ exp(it) is I dt. The connection
normalization therefore asks for value I on the velocity of the lifted
orbit. The coordinate form is invariant under simultaneous rotation of
the point and tangent vector, which includes the deck transformations.
-/

namespace OMA.S_mo_116074

noncomputable def phase (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (Complex.I / n))

def rotate (u : ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (u * z.1, u * z.2)

noncomputable def velocity (n : ℕ) (z : ℂ × ℂ) (t : ℝ) : ℂ × ℂ :=
  (deriv (fun s : ℝ => (rotate (phase n s) z).1) t,
    deriv (fun s : ℝ => (rotate (phase n s) z).2) t)

def hopfForm (c : ℝ) (z v : ℂ × ℂ) : ℂ :=
  (c : ℂ) * (star z.1 * v.1 + star z.2 * v.2)

theorem main : ∀ (n : ℕ), 1 < n →
    (∀ t : ℝ, phase n t ^ n = Complex.exp ((t : ℂ) * Complex.I)) ∧
    (∀ (c : ℝ) (u : ℂ), ‖u‖ = 1 → ∀ z v : ℂ × ℂ,
      hopfForm c (rotate u z) (rotate u v) = hopfForm c z v) ∧
    (∀ (c : ℝ) (z : ℂ × ℂ), ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 →
      ((∀ t : ℝ, hopfForm c (rotate (phase n t) z) (velocity n z t) = Complex.I)
        ↔ c = (n : ℝ))) := by
  sorry

end OMA.S_mo_116074
