import Mathlib

/-!
# A236022: Composite numbers sorted by increasing values of the gamma-deviation

Source: https://oeis.org/A236022
Credit: @trnorga

sigma(n) is the sum of the divisors of n (A000203) and tau(n) is the number of divisors of n
(A000005). The entry calls gamma(n) the gamma-deviation from primality of n and notes that
gamma(p) = 0 for every prime p. The sequence itself begins
4, 9, 6, 8, 10, 25, 14, 15, 12, 22, 16, 21, 49, 26, 27, 18, 34, 33, 20, 38, ...

Conjecture (A236022): every natural number n has a unique value of gamma(n).

Reading of the source:
* Since gamma(p) = 0 for every prime p (as the entry itself remarks), the values of gamma on all
  natural numbers are certainly not distinct. The conjecture is about the sequence at hand, whose
  terms are the composite numbers: it says that distinct composite numbers have distinct gamma
  values, so that sorting them by increasing gamma is unambiguous. That is `main`.
* Checked with `Nat.divisors` for all 274002 composite numbers below 3*10^5: their gamma values
  are pairwise distinct, and ordering them by gamma reproduces the first 63 terms listed in the
  entry, 4, 9, 6, 8, 10, 25, 14, 15, 12, 22, 16, 21, 49, ...
-/

namespace OMA.S_oeis_a236022

/-- sigma(n), the sum of the positive divisors of n (A000203). -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- tau(n), the number of positive divisors of n (A000005). -/
def tau (n : ℕ) : ℕ := n.divisors.card

/-- gamma(n) = log_2(n+1) - log_{tau(n)}(sigma(n)), the gamma-deviation from primality of
A236022 (which is 0 exactly when n is prime). -/
noncomputable def gamma (n : ℕ) : ℝ :=
  Real.log (n + 1) / Real.log 2 - Real.log (sigma n) / Real.log (tau n)

/-- A composite number: at least 2 and not prime. -/
def IsComposite (n : ℕ) : Prop := 2 ≤ n ∧ ¬ n.Prime

theorem main :
    ∀ m n : ℕ, IsComposite m → IsComposite n → gamma m = gamma n → m = n := by
  sorry

end OMA.S_oeis_a236022
