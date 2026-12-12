import Mathlib

/-!
# Recovering Fourier coefficients from floating-point zero representatives

Source: https://mathoverflow.net/questions/426319 (Andreas Holmstrom)
Credit: @asternberg

Interpret the supplied complex floats as giving the points to stated
absolute accuracy. No preferred fundamental region or lower bound on the
distance from the unit circle is assumed in the question.

The first part is an obstruction at every tolerance. Move independently
chosen orbit representatives z by the matrix [1,m;c,cm+1] in Γ₀(N),
where c is a nonzero multiple of N. Two lists of equal length can give
the same approximate data. In the application we use the six orbits for
each of 37.a and 37.b, with different second Fourier coefficients.

The second part gives a positive reconstruction certificate. In a cusp
basis, Fᵢⱼ is the evaluation at reported point i, Aⱼ the first coefficient
and Lⱼ the desired coefficient. All are computable from N. The row
identity involves only the basis. A bound on the error in the evaluations
at the true normalized form yields certified integer rounding, even if
the basis itself has nonintegral coefficients.
-/

namespace OMA.S_mo_426319
open Complex
noncomputable section

def q (z : ℂ) := Complex.exp (2 * Real.pi * I * z)
def shifted (c m : ℕ) (z : ℂ) := (z + m) / (c * (z + m) + 1)

def reports {k : ℕ} (N : ℕ) (z : Fin k → ℂ) (r : Fin k → ℂ) (ε : ℝ) : Prop :=
  ∃ m : ℕ, ∀ i, ‖q (shifted (N * (i.val+1)) m (z i)) - r i‖ < ε

theorem main :
    (∀ (N k : ℕ), 0 < N → ∀ (x y : Fin k → ℂ) (ε : ℝ), 0 < ε →
      ∃ r : Fin k → ℂ, (∀ i, ‖r i‖ < 1) ∧
        reports N x r ε ∧ reports N y r ε ∧
        ¬ ∃ recover : (Fin k → ℂ) → ℤ,
          (∀ w, reports N x w ε → recover w = -2) ∧
          (∀ w, reports N y w ε → recover w = 0)) ∧
    (∀ (d k : ℕ) (A L : Fin d → ℂ) (F : Fin k → Fin d → ℂ)
       (b : ℂ) (w : Fin k → ℂ) (δ : Fin k → ℝ),
       (∀ j, L j = b*A j + ∑ i, w i * F i j) →
       (∑ i, ‖w i‖ * δ i) < 1/2 →
       ∀ (x : Fin d → ℂ) (a : ℤ),
       (∑ j, A j * x j) = 1 → (∑ j, L j * x j) = (a:ℂ) →
       (∀ i, ‖∑ j, F i j * x j‖ ≤ δ i) →
         ‖(a:ℂ)-b‖ < 1/2 ∧
         ∀ m : ℤ, ‖(m:ℂ)-b‖ < 1/2 → m=a) := by
  sorry

end
end OMA.S_mo_426319
