import Mathlib

/-!
# Exponential solutions of the heat equation with opposite diffusion signs

https://mathoverflow.net/a/115815

The exponential ansatz exp(a x + b y + c t) solves the equation
u_t = u_xx - u_yy precisely on the real characteristic surface c = a² - b².
The derivatives below are taken in one coordinate with the others fixed.
-/

namespace OMA.S_mo_115803

theorem main : ∀ a b c : ℝ,
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t => Real.exp (a * x + b * y + c * t)
    (∀ x y t : ℝ,
      deriv (fun s => u x y s) t =
        deriv (deriv (fun s => u s y t)) x - deriv (deriv (fun s => u x s t)) y)
    ↔ c = a ^ 2 - b ^ 2 := by
  sorry

end OMA.S_mo_115803
