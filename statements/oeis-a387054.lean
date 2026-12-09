import Mathlib

/-!
# The exceptional integers in Erdős–Graham bad intervals (OEIS A387054)

OEIS A387054 is A388654 minus A070003. The two conjectures in its entry concern
relative asymptotic sparsity and the proper inclusion in A120944 union A332785.
Counts include positive integers through the argument. A singleton interval is allowed.
Source: https://oeis.org/A387054. See also https://oeis.org/A070003,
https://oeis.org/A120944 and https://oeis.org/A332785.
The asymptotic assertion follows from Tao, arXiv:2603.27990, Theorem 1.7.
-/

namespace OMA.S_oeis_a387054

open Finset Filter Asymptotics

/-- Largest prime factor, computed from the sorted prime factors with multiplicity.
The value at 1 is unused for the products and singletons in the statement. -/
def largestPrimeFactor (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

/-- A388654, the integers contained in at least one interval with repeated largest prime. -/
def covered : Set ℕ := {n | ∃ u v : ℕ, 1 ≤ u ∧ u ≤ n ∧ n ≤ v ∧ 2 ≤ v ∧
  let product := ∏ k ∈ Icc u v, k
  (largestPrimeFactor product) ^ 2 ∣ product}

/-- A070003, the integers divisible by the square of their own largest prime. -/
def singletons : Set ℕ := {n | 2 ≤ n ∧ (largestPrimeFactor n) ^ 2 ∣ n}

/-- A387054. -/
def exceptional : Set ℕ := covered \ singletons

/-- A120944. -/
def squarefreeComposite : Set ℕ := {n | 1 < n ∧ ¬ n.Prime ∧ Squarefree n}

/-- A332785. Powerful means that the square of each prime divisor divides the integer. -/
def nonsquarefreeNonpowerful : Set ℕ :=
  {n | 1 ≤ n ∧ ¬ Squarefree n ∧ ¬ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n}

/-- Number of members of a set in the interval from 1 to x inclusive. -/
noncomputable def countThrough (S : Set ℕ) (x : ℕ) : ℝ :=
  ((S ∩ Set.Icc 1 x).ncard : ℝ)

theorem main :
    (countThrough exceptional =o[atTop] countThrough singletons) ∧
    exceptional ⊂ squarefreeComposite ∪ nonsquarefreeNonpowerful := by
  sorry

end OMA.S_oeis_a387054
