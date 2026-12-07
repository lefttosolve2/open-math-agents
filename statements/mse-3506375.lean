import Mathlib

/-!
# A Collatz-like map with an unbounded integer trajectory

Source: https://math.stackexchange.com/questions/3506375
Credit: @HMunns9526

The question asks for an example for which the existence or absence of an
unbounded trajectory can be proved. We state an affirmative answer by exhibiting
a map with an unbounded trajectory. The domain and the coefficients are integers.
As in the three displayed conditions in the question, the product is signed;
the log-size heuristic would instead require a condition on absolute values.
-/

namespace OMA.S_mse_3506375

/-- The map has the specified affine branch on every integer residue class. -/
def Branches (m : ℕ) (a b : Fin m → ℤ) (g : ℤ → ℤ) : Prop :=
  ∀ (x : ℤ) (k : Fin m), g ((m : ℤ) * x + k.val) = a k * x + b k

/-- Unboundedness on the integer line is measured by absolute value. -/
def UnboundedOrbit (g : ℤ → ℤ) (z : ℤ) : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, B < ((g^[n]) z).natAbs

theorem main : ∃ (m : ℕ) (a b : Fin m → ℤ) (g : ℤ → ℤ) (z : ℤ),
    0 < m ∧ Branches m a b g ∧
    (∀ k, Int.gcd (m : ℤ) (a k) = 1) ∧
    (∏ k : Fin m, (a k : ℚ) / m) < 1 ∧
    (∃ k, 1 < (a k : ℚ) / m) ∧ UnboundedOrbit g z := by
  sorry

end OMA.S_mse_3506375
