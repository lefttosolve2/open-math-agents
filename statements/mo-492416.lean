import Mathlib

namespace OMA.S_mo_492416

/-- The binomial-moment equations have an everywhere positive solution:
the geometric sequence with ratio 1/3 has the same weighted moment at
every order. The displayed sums converge in the ordinary sense. -/
theorem main :
    ∃ f : ℕ → ℝ, (∀ n, 0 < f n) ∧
      (∀ a : ℕ, HasSum (fun n => (2 : ℝ)^a * (n.choose a) * f n) (3 / 2)) ∧
      ∀ a b : ℕ, 0 < a → 0 < b →
        HasSum (fun n => ((2 : ℝ)^a * (n.choose a) - (2 : ℝ)^b * (n.choose b)) * f n) 0 := by
  sorry

end OMA.S_mo_492416
