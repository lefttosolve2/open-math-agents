import OMAReductions.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1
import Mathlib

/-!
# Step `MaximalPrimeGap…R1.H1.R1`: split on the size of the slack parameter `ε`

`H1` of that reduction is Shanks' maximal prime gap conjecture in eventual form:

    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, (sup_primeGap x : ℝ) ≤ (1 + ε) * (log x) ^ 2

The split is by `1 ≤ ε` versus `ε < 1`:

* `H1` — `1 ≤ ε`: the right-hand side is at least `2 (log x)²`, so the claim is a **loose** bound. Whatever the eventual
  growth of `sup_primeGap`, a factor of `2` or more gives room, and the statement is correspondingly easier.
* `H2` — `0 < ε < 1`: the right-hand side lies strictly between `(log x)²` and `2 (log x)²`, which is the **tight** form
  of the conjecture — the part that asserts the constant `1` in `(1 + ε)` is nearly optimal, rather than merely that the
  gap is `O((log x)²)` with some constant.

So the split separates "a constant exists" from "the constant is close to 1", which is exactly the distinction Shanks'
conjecture turns on. Both branches are nonempty (`ε = 1` and `ε = 1/2` both satisfy `0 < ε`), and since the conclusion is
an eventual statement about the same expression, the axis is decidable and `main` dispatches with `by_cases`.

**Rules checked before writing:** the parent declares `namespace OMA.R_MaximalPrimeGap_…_R1` (verified above); it has no
`open` line for the names in this statement; both branches inhabited (round 506/620); the axis is decidable, involves no
existential witness (round 509), and no existential constant to combine (round 582/594); no `let` bindings (round 486).

Depth-0 node (top-level `R1`), which round 649's depth lever predicts to be the cheapest to build. Addressability left to
`oma.sh check` per rounds 651–652.
-/

-- Reduction MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.R1.H1.R1 of step
-- MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.R1.H1
-- Credit: @thread3d

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H1_R1

/-- The loose regime `1 ≤ ε`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → 1 ≤ ε →
    ∀ᶠ x : ℝ in Filter.atTop, (sup_primeGap x : ℝ) ≤ (1 + ε) * (Real.log x) ^ 2

/-- The tight regime `0 < ε < 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ᶠ x : ℝ in Filter.atTop, (sup_primeGap x : ℝ) ≤ (1 + ε) * (Real.log x) ^ 2

theorem main : H1 → H2 →
    OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1.H1 := by
  intro h1 h2 ε hε
  by_cases h : 1 ≤ ε
  · exact h1 ε hε h
  · exact h2 ε hε (by linarith)

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H1_R1
