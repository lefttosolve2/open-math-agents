import OMAReductions.R_oeis_a324309_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a324309.R1.H1.R1.H2.R1`: split on the parity of the exponent

`H2` of that reduction: for every `n > 200`, the power `2^n` has the doubling property:

    ∀ n, 200 < n → HasDouble (2 ^ n)

The split is by the **parity of `n`**, which is the natural first distinction for a statement about `2^n`: the
binary form of `2^n` is a single one-bit at position `n`, so any property read off from a representation that
respects the exponent's structure behaves differently in the two cases.

* `H1` — `n` even, so `n = 2m` and `2^n = (2^m)^2` is a perfect square;
* `H2` — `n` odd, so `2^n = 2 · (2^m)^2` is twice a square.

The two classes are inhabited above the threshold (`202`, `201`) and exhaustive, and the distinction is substantive
here: being a perfect square versus twice a square is exactly the kind of difference that changes a combinatorial
property of `2^n`. `main` supplies the case by `by_cases` on `Even n`.
-/

-- Reduction oeis-a324309.R1.H1.R1.H2.R1 of step oeis-a324309.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a324309_R1_H1_R1_H2_R1

open OMA.S_oeis_a324309

/-- The even-exponent case: `2^n` is a perfect square. -/
def H1 : Prop :=
  ∀ n : ℕ, 200 < n → Even n → HasDouble (2 ^ n)

/-- The odd-exponent case: `2^n` is twice a perfect square. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → Odd n → HasDouble (2 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a324309_R1_H1_R1.H2 := by
  intro h1 h2 n hgt
  by_cases he : Even n
  · exact h1 n hgt he
  · exact h2 n hgt (Nat.not_even_iff_odd.mp he)

end OMA.R_oeis_a324309_R1_H1_R1_H2_R1
