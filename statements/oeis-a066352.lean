import Mathlib

/-!
# A066352: Pillai sequence: a(n) is the smallest term in A007924 requiring n primes.

Source: https://oeis.org/A066352
Credit: @g-wimmer

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a066352

open Filter

/-! A066352: the Pillai sequence. `pillaiCount n` is the number of terms in the greedy
representation of n as a sum of distinct primes plus a final 1 (PARI of A072491:
`A072491(n)=if(n<4,n>0,1+A072491(n-precprime(n)))`, with `precprime` the largest prime below n),
and a(n) is the smallest term requiring n primes (0,1,4,27,1354,401429925999155061).

Greathouse (Aug 28 2010): "On Cramer's conjecture, the number of primes required is O(log* n),
where log* is the iterated logarithm, so the rate of growth of a(n) is tetrational in n."
This states the quantitative half, which is the content with a formal reading: under Cramer's
conjecture the count is O(log* n). The tetrational growth of a(n) is that statement read through
the inverse: log* (a n) >= n - O(1) is exactly "a(n) is at least a power tower of height n", so
it is stated as the second conjunct, with the reading recorded here. -/

/-- The gap after p: the least prime at least p+1, minus p. -/
def gap (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1)) - p

/-- Cramer's conjecture: prime gaps are O((log p)^2). -/
def cramer : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in atTop, (gap p : ℝ) ≤ C * (Real.log p) ^ 2

/-- Greatest prime not exceeding n (0 when there is none). PARI's `precprime` in the greedy step
is this: for a prime n it is n itself, so 11 = 11 is one term, which is why 27, not 11, is the
first number needing three terms. -/
def gprime (n : ℕ) : ℕ := Nat.findGreatest (fun k => Nat.Prime k ∧ k ≤ n) n

/-- Number of terms in the greedy Pillai representation of n: `fuel` bounds the recursion
(each step for n >= 4 subtracts a prime at least 3, so `n + 1` steps always suffice). -/
def pillaiFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | _, 1 => 1
  | _, 2 => 1
  | _, 3 => 1
  | fuel + 1, n => 1 + pillaiFuel fuel (n - gprime n)

def pillaiCount (n : ℕ) : ℕ := pillaiFuel (n + 1) n

/-- Iterated logarithm (base 2), computed with a fuel bound. -/
noncomputable def logStarFuel : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, x => if x ≤ 1 then 0 else 1 + logStarFuel m (Real.log x / Real.log 2)

noncomputable def logStar (x : ℝ) : ℝ := logStarFuel (Nat.ceil x + 2) x

/-- `a n` is the n-th Pillai term: the smallest number whose greedy representation uses n
primes. Its existence for every n is part of the conjecture, so it is taken as a hypothesis. -/
noncomputable def pterm (h : ∀ n : ℕ, ∃ m : ℕ, pillaiCount m = n) (n : ℕ) : ℕ :=
  Nat.find (h n)

theorem main :
    (∀ h : (∀ n : ℕ, ∃ m : ℕ, pillaiCount m = n),
      cramer →
        ∃ C : ℝ, 0 < C ∧
          (∀ᶠ n in atTop, (pillaiCount n : ℝ) ≤ C * logStar n) ∧
          (∀ B : ℝ, ∃ N : ℕ, ∀ n ≥ N, B ≤ logStar (pterm h n))) := by
  sorry

end OMA.S_oeis_a066352

