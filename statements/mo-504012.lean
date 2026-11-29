import Mathlib

/-!
# Universality of diagonal quadratic forms over sparse sets

Source: https://mathoverflow.net/questions/504012 (Zhi-Wei Sun)
Credit: @kelanok

The question asks for a sparse universal set for some coefficients. Theorem 1
of Erdős and Nathanson (https://www.renyi.hu/~p_erdos/1981-08.pdf) gives such
a set for coefficients (1,1,1). Take the nonnegative square roots of their
basis and adjoin zero to allow padding to four summands. With ε = 1/16,
their bound on the number of squares up to X² gives O(X^(7/8)) roots up to X.
The two subsequent conjectures specify the triples for sets formed from
shifted primes and practical numbers, respectively.
-/

namespace OMA.S_mo_504012

def Universal (S : Set ℕ) (b c d : ℕ) : Prop :=
  ∀ n : ℕ, ∃ w ∈ S, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
    n = w ^ 2 + b * x ^ 2 + c * y ^ 2 + d * z ^ 2

def Sparse (S : Set ℕ) : Prop :=
  Filter.Tendsto
    (fun X : ℕ => ((S ∩ Set.Iic X).ncard : ℝ) / (X : ℝ))
    Filter.atTop (nhds 0)

def Practical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 1 ≤ m → m ≤ n →
    ∃ D : Finset ℕ, D ⊆ n.divisors ∧ ∑ i ∈ D, i = m

/-- For m > 0 the corresponding odd prime is 2m + 1. The source also permits
p = 1, giving m = 0. -/
def shiftedPrimes : Set ℕ := {m | m = 0 ∨ (2 * m + 1).Prime}

def halfPractical : Set ℕ := {m | m = 0 ∨ Practical (2 * m)}

def primeTriples : List (ℕ × ℕ × ℕ) :=
  [(1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7),
   (1, 2, 12), (1, 3, 5), (1, 3, 6), (2, 2, 3), (2, 2, 5),
   (2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 3, 7), (2, 3, 9),
   (2, 3, 10), (2, 4, 4), (2, 4, 5), (2, 4, 9), (2, 4, 10),
   (2, 4, 11), (2, 4, 12), (2, 5, 7), (2, 5, 8), (2, 5, 9)]

def practicalTriples : List (ℕ × ℕ × ℕ) :=
  [(1, 2, 2), (1, 2, 3), (1, 2, 5), (1, 2, 6), (1, 2, 7),
   (1, 2, 8), (1, 2, 10), (1, 2, 11), (1, 2, 14), (2, 2, 3),
   (2, 2, 5), (2, 2, 7), (2, 3, 3), (2, 3, 5), (2, 3, 6),
   (2, 3, 7), (2, 3, 10), (2, 4, 5), (2, 5, 6), (2, 5, 8)]

theorem main :
    (∃ (b c d : ℕ) (S : Set ℕ), 1 ≤ b ∧ b ≤ c ∧ c ≤ d ∧ Sparse S ∧ Universal S b c d) ∧
    (∀ b c d : ℕ, 1 ≤ b → b ≤ c → c ≤ d →
      (Universal shiftedPrimes b c d ↔ (b, c, d) ∈ primeTriples) ∧
      (Universal halfPractical b c d ↔ (b, c, d) ∈ practicalTriples)) := by
  sorry

end OMA.S_mo_504012
