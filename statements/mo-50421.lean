import Mathlib

/-!
# Countability obstruction to characterizing convergent power series

MathOverflow question 50421 and answer 50433.
https://mathoverflow.net/questions/50421

Each written differential equation, including any prescribed side conditions,
has a predicate of convergent power series that satisfy it. The answer's
counting argument applies to any countable family of such predicates, with
characterization meaning that the series is its unique solution.
-/

namespace OMA.S_mo_50421

def ConvergentSeries :=
  {a : ℕ → ℝ // ∃ r : ℝ, 0 < r ∧ Summable (fun n => |a n| * r ^ n)}

theorem main :
    ∀ (satisfies : ℕ → ConvergentSeries → Prop),
      ∃ a : ConvergentSeries, ∀ i,
        ¬ (satisfies i a ∧ ∀ b, satisfies i b → b = a) := by
  sorry

end OMA.S_mo_50421
