import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R1
import Mathlib

/-!
# Step `Brocard…ferreira_large_n.R1.H1.R1.H2.R1.H2.R1`: split odd `x` by residue mod 4

`H2` of that reduction: eventually in `x`, every **odd** `x` has a prime in the interval `(x², x(x+1))`:

    ∀ᶠ x, Odd x → ∃ p ∈ Ioo (x²) (x(x+1)), p.Prime

An odd `x` is `1` or `3` mod 4, and the two classes place the interval endpoints in different residue ranges — in
particular `x² ≡ 1 (mod 8)` for every odd `x`, while `x(x+1)` differs between the classes (divisible by 4 but with
different 8-adic behaviour). For a claim asserting the *existence of a prime* in that window, the class of `x`
determines which residue obstructions a witness has to dodge.

* `H1` — `x ≡ 1 (mod 4)`;
* `H2` — `x ≡ 3 (mod 4)`.

Both classes are inhabited among odd `x` and they exhaust the odds, so nothing is lost. Since both statements are
eventual, `main` combines them with `filter_upwards` and then decides the case by `by_cases` on `x % 4 = 1`.
-/

-- Reduction Brocard.brocard_conjecture.ferreira_large_n.R1.H1.R1.H2.R1.H2.R1 of step
-- Brocard.brocard_conjecture.ferreira_large_n.R1.H1.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R1_H2_R1

/-- The class `x ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ᶠ x : ℕ in Filter.atTop, Odd x → x % 4 = 1 →
    ∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime

/-- The class `x ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ᶠ x : ℕ in Filter.atTop, Odd x → x % 4 ≠ 1 →
    ∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime

theorem main : H1 → H2 →
    OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with x hx1 hx2 hodd
  by_cases h : x % 4 = 1
  · exact hx1 hodd h
  · exact hx2 hodd h

end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R1_H2_R1_H2_R1
