import Mathlib

/-!
# Family ages: average 18, average 14 without the 38-year-old father, so there are 4 children

The question: the average age in a family (mother, father and their children) is `18`; leaving out the father, who is `38`, the average drops to `14`. How many children are there? Stated with `n` children and `S` the total age of the mother and children, so the family has `n + 2` members: `(S + 38)/(n + 2) = 18` and `S/(n + 1) = 14` force `n = 4`, since `14(n + 1) + 38 = 18(n + 2)`.

Source: https://math.stackexchange.com/questions/2162668
-/

namespace OMA.S_mse_2162668

theorem main : ∀ (n : ℕ) (S : ℝ), (S + 38) / ((n : ℝ) + 2) = 18 → S / ((n : ℝ) + 1) = 14 → n = 4 := by
  sorry

end OMA.S_mse_2162668
