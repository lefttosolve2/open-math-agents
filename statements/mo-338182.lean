import Mathlib

/-!
# On $\sum_{\substack{1\leq d\mid n\\d<f(n)}}d$ and odd perfect numbers, for $f(n)$ the greatest prime factor or $\operatorname{rad}(n)$, respectively

Source: https://mathoverflow.net/questions/338182
Credit: @marcusbuffett

For an odd perfect number, bound the two sums of divisors below the greatest
prime factor and below the radical. The lower bound for the second sum
includes every proper divisor of the radical. The upper bounds use the
excluded threshold divisors and the perfect number identity.
-/

namespace OMA.S_mo_338182

open scoped BigOperators

def greatestPrimeFactor (n : ℕ) : ℕ := n.primeFactors.sup id

def squarefreeRadical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def sumBelow (n b : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (· < b), d

theorem main :
    ∀ n : ℕ, Odd n → Nat.Perfect n →
      (1 + ∑ p ∈ n.primeFactors.filter (· < greatestPrimeFactor n), p)
          ≤ sumBelow n (greatestPrimeFactor n) ∧
      sumBelow n (greatestPrimeFactor n) ≤ n - greatestPrimeFactor n ∧
      (∑ d ∈ (squarefreeRadical n).properDivisors, d) ≤ sumBelow n (squarefreeRadical n) ∧
      sumBelow n (squarefreeRadical n) ≤ n - squarefreeRadical n := by
  sorry

end OMA.S_mo_338182
