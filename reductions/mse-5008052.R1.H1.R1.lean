import OMAReductions.R_mse_5008052_R1
import Mathlib

/-!
# Step `mse-5008052.R1.H1.R1`: split off the even prime `p = 2`

`H1` of that reduction asserts that every prime up to `30000` is a square minus a prime:

    ∀ p, p.Prime → p ≤ 30000 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

The split is by `p = 2` versus `p ≠ 2`, and `2` is genuinely distinguished — it is the **only even prime**, which
matters for a representation of the shape `n² - q`:

* `H1` — `p = 2`: the representation must be located by hand (e.g. `n = 2`, `q = 2` gives `4 - 2 = 2`). A single
  concrete witness, and a case where the parity structure of the equation differs from all others, since every odd `p`
  imposes `n² - q` odd while `2` imposes it even.
* `H2` — `p ≠ 2`, so `p` is odd: the general case over the bounded range `p ≤ 30000`, where the witnesses must be found
  for each of the odd primes in the range.

The branches are exhaustive and decidable and **both are inhabited** (`2` and `3` are both admissible primes ≤ 30000), so
there is no round-506 empty branch.

**Rules checked before writing:** the parent declares `namespace OMA.R_mse_5008052_R1` (round 619) and has no `open`
line to repeat (round 621); the witnesses of the two branches are distinct, so `main` has no choice to make — the outer
`∃ n ∃ q` is bound inside each branch's conclusion and each branch supplies its own (round 509).
-/

-- Reduction mse-5008052.R1.H1.R1 of step mse-5008052.R1.H1
-- Credit: @thread3d

namespace OMA.R_mse_5008052_R1_H1_R1

/-- The even prime `p = 2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 30000 → p = 2 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

/-- The odd primes `p ≠ 2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ 30000 → p ≠ 2 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

theorem main : H1 → H2 → OMA.R_mse_5008052_R1.H1 := by
  intro h1 h2 p hp hle
  by_cases h : p = 2
  · exact h1 p hp hle h
  · exact h2 p hp hle h

end OMA.R_mse_5008052_R1_H1_R1
