import OMAReductions.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Step `opg-strange-series…H1.R1.H2.R1.H2.R1`: split the three progression claims

`H2` of that reduction is a **three-way conclusion-conjunction**, each conjunct asserting that the orbit of `f`
descends below a linear threshold along a specific arithmetic progression:

    (∀ q, ∃ k, f^[k] (6561 q + 2105) < 1024 q + 327)
  ∧ (∀ q, ∃ k, f^[k] (6561 q + 2308) < 1024 q + 359)
  ∧ (∀ q, ∃ k, f^[k] (2187 q + 1043) < 1024 q + 487)

The conjunction is at the **top level** of the conclusion, so it splits into the three claims:

* `H1` — the progression `6561 q + 2105` with threshold `1024 q + 327`;
* `H2` — the progression `6561 q + 2308` with threshold `1024 q + 359`;
* `H3` — the progression `2187 q + 1043` with threshold `1024 q + 487`.

They are independent obligations: each concerns a different arithmetic progression with a different multiplier
(`6561 = 3^8` for the first two, `2187 = 3^7` for the third) and a different additive threshold, and the descent
argument for one gives nothing for another. Each conjunct's `∃ k` is bound **inside** its own conjunct, so no witness
is shared and `main` has no choice to make — it is the triple pair constructor.
-/

-- Reduction opg-strange-series.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step
-- opg-strange-series.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_opg_strange_series

/-- The progression `6561 q + 2105` descends below `1024 q + 327`. -/
def H1 : Prop := ∀ q : ℕ, ∃ k : ℕ, f^[k] (6561 * q + 2105) < 1024 * q + 327

/-- The progression `6561 q + 2308` descends below `1024 q + 359`. -/
def H2 : Prop := ∀ q : ℕ, ∃ k : ℕ, f^[k] (6561 * q + 2308) < 1024 * q + 359

/-- The progression `2187 q + 1043` descends below `1024 q + 487`. -/
def H3 : Prop := ∀ q : ℕ, ∃ k : ℕ, f^[k] (2187 * q + 1043) < 1024 * q + 487

theorem main : H1 → H2 → H3 →
    OMA.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1_H2_R1
