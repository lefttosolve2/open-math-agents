import Mathlib
/-! # Has the Weierstrass transform been used to give Hermite series representations of the Riemann zeta function?
https://mathoverflow.net/questions/16456 -/
namespace OMA.S_mo_16456
noncomputable def H (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2*x
  | n+2 => 2*x*H x (n+1) - 2*(n+1)*H x n
noncomputable def a (m n : ℕ) : ℂ :=
  let t : ℝ := n+1
  ((1 / t ^ (1/2 + Real.log t/4) : ℝ) : ℂ) * (-Complex.I * Real.log t / 2)^m
theorem main : ∀ x : ℝ, ∃ c : ℕ → ℂ, (∀ m, HasSum (a m) (c m)) ∧
    HasSum (fun m => c m * H x m / m.factorial) (riemannZeta (1/2 + Complex.I*x)) := by sorry
end OMA.S_mo_16456
