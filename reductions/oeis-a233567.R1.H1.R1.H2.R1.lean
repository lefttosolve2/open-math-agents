import OMAReductions.R_oeis_a233567_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a233567…H1.R1.H2.R1`: split the two prime-representation claims

`H2` of that reduction ends in a **conclusion-conjunction**: for `2 < n ≤ 400` with `n ≠ 5` and `43 < n`, both

* there are `p q` with `0 < q`, `p` prime, `p + q = n` and `p⁴ + φ(q)⁴` prime, and
* there is a prime `r < n` with `r² + φ(n - r)²` prime

hold. The conjunction is in the conclusion (after the hypotheses), so it splits into the two claims, which are
independent:

* `H1` — a **quartic** representation: a split of `n` as `p + q` such that `p⁴ + φ(q)⁴` is prime;
* `H2` — a **quadratic** representation: a prime `r < n` such that `r² + φ(n - r)²` is prime.

They use different shapes (fourth powers of a split, versus a square depending on a single prime), so a search
or proof for one says nothing about the other, and neither witness is interchangeable between them. `main` is
the pair constructor after the hypotheses.

Note the hypotheses pin `n` to a finite window (`n ≤ 400`, `43 < n`), so both branches are finite searches, and
splitting them lets the two searches be run and checked separately.
-/

-- Reduction oeis-a233567.R1.H1.R1.H2.R1 of step oeis-a233567.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a233567_R1_H1_R1_H2_R1

/-- The quartic representation via a split of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 400 → 2 < n → n ≠ 5 → 43 < n →
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ p + q = n ∧ (p ^ 4 + Nat.totient q ^ 4).Prime

/-- The quadratic representation via a single prime below `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 400 → 2 < n → n ≠ 5 → 43 < n →
    ∃ r : ℕ, r.Prime ∧ r < n ∧ (r ^ 2 + Nat.totient (n - r) ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a233567_R1_H1_R1.H2 := by
  intro h1 h2 n hn h2n h5 h43
  exact ⟨h1 n hn h2n h5 h43, h2 n hn h2n h5 h43⟩

end OMA.R_oeis_a233567_R1_H1_R1_H2_R1
