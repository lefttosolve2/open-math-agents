import Mathlib

/-!
# On $\sum_{\substack{1\leq d\mid n\\d<f(n)}}d$ and odd perfect numbers, for $f(n)$ the greatest prime factor or $\operatorname{rad}(n)$, respectively

Source: https://mathoverflow.net/questions/338182
Credit: @0u-Y

The question asks for bounds and divisibility information for two
truncated divisor sums of any odd perfect number, conditional on its
existence. We give two-sided estimates for both, a strict power bound
for the first, and a criterion for every common prime divisor with n.
The criterion works for any cutoff, including both requested cutoffs.
The elementary lower bounds and the n minus cutoff estimates were
proposed by @marcusbuffett in statement-only PR #158591. Here they
are supplemented by the cubic, excluded-multiples and gcd results.
-/

namespace OMA.S_mo_338182

def greatestPrimeFactor (n : ℕ) : ℕ := n.primeFactors.sup id

def squarefreeRadical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def sumBelow (n b : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (· < b), d

theorem main :
    ∀ n : ℕ, Odd n → Nat.Perfect n →
      let p := greatestPrimeFactor n
      let R := squarefreeRadical n
      let g := sumBelow n p
      let r := sumBelow n R
      g ^ 3 < n ^ 2 ∧
      (1 + ∑ q ∈ n.primeFactors.filter (· < p), q) ≤ g ∧
      g + p ≤ n ∧
      (∑ d ∈ R.properDivisors, d) ≤ r ∧
      r + R ≤ n ∧
      r + R * (∑ d ∈ (n / R).properDivisors, d) ≤ n ∧
      (∀ b q : ℕ, Nat.Prime q → q ∣ n →
        (q ∣ Nat.gcd (sumBelow n b) n ↔ q ∣ sumBelow (n / q ^ n.factorization q) b)) := by
  sorry

end OMA.S_mo_338182
