import Mathlib

/-!
# OEIS A091366: relative frequency of prime digit sums within A091366

Source: https://oeis.org/A091366
A091366 consists of primes whose decimal digit cubes sum to a prime. In the
comment of September 8, 2010, Charles R. Greathouse IV conjectures that the
fraction of **these terms** whose ordinary decimal digit sum is also prime tends
to zero. A091365 lists the exceptions to having prime ordinary digit sum.

-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a091366

open Filter Topology

/-- Sum of the cubes of the decimal digits. -/
def s3 (n : ℕ) : ℕ := ((Nat.digits 10 n).map fun d => d ^ 3).sum

/-- Terms of A091366 up to and including x. -/
def termsThrough (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter fun p => p.Prime ∧ (s3 p).Prime

theorem main :
    Tendsto (fun x : ℕ =>
        (((termsThrough x).filter fun p => (Nat.digits 10 p).sum.Prime).card : ℝ) /
          (termsThrough x).card) atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a091366
