import OMAReductions.R_mo_494950_R1
import Mathlib

/-!
# Step `mo-494950.R1.H2`: the attainment split

`H2` of that reduction is the thin-sheet approximation: for every `n > 0` and `ε > 0` there is a feasible
value strictly below `6/n + ε`:

    ∀ n > 0, ∀ ε > 0, ∃ a ∈ feasible n, a < 6/n + ε

The split is by whether **the bound `6/n` is itself attained**, which is the dichotomy any proof of an
infimum-approximation statement faces, and which the sibling step `H3` already treats for special `n`
(`2 ∣ n ∨ 3 ∣ n ∨ ¬ Squarefree n` gives `6/n ∈ feasible n`):

* `H1` — `6/n ∈ feasible n`: take `a = 6/n`, which is `< 6/n + ε` since `ε > 0`. No approximation needed.
* `H2` — `6/n ∉ feasible n`: the value must be approached strictly from above, which is the genuine
  thin-sheet construction, and is where the `ε` does real work.

The two cases are exhaustive and do not overlap, so the split loses nothing and separates the trivial
attainment case from the construction.
-/

-- Reduction mo-494950.R1.H2.R1 of step mo-494950.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_494950_R1_H2_R1

open OMA.S_mo_494950

/-- The attained case: `6/n` is already feasible. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 6 / (n : ℝ) ∈ feasible n →
    ∀ ε : ℝ, 0 < ε → ∃ a ∈ feasible n, a < 6 / (n : ℝ) + ε

/-- The unattained case: `6/n` is not feasible, so the bound must be approached strictly. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 6 / (n : ℝ) ∉ feasible n →
    ∀ ε : ℝ, 0 < ε → ∃ a ∈ feasible n, a < 6 / (n : ℝ) + ε

theorem main : H1 → H2 → OMA.R_mo_494950_R1.H2 := by
  intro h1 h2 n hn ε hε
  by_cases hat : 6 / (n : ℝ) ∈ feasible n
  · exact h1 n hn hat ε hε
  · exact h2 n hn hat ε hε

end OMA.R_mo_494950_R1_H2_R1
