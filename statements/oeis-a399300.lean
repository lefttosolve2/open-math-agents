import Mathlib

/-!
# A399300: a(n) is the least even number whose n-th smallest Goldbach prime equals A398545(n).

Source: https://oeis.org/A399300
Credit: @bufoproover

For an even natural number N, list in increasing order the primes p with
p ≤ N / 2 for which N - p is also prime. The list is indexed from 1:
p is its n-th entry if it belongs to the list and exactly n - 1 entries
are smaller. The bound includes p = N / 2. ([oeis.org](https://oeis.org/A399300/internal))

For n ≥ 1, A398545(n) is the least possible largest member of a set of
n distinct odd primes that omits at least one residue class modulo each
prime r ≤ n. An even N attains A398545(n) if its n-th smallest Goldbach
prime exists and equals A398545(n). ([oeis.org](https://oeis.org/A398545/internal))

For n = 10, 11, 12, no even N ≤ 10^8 attains A398545(n). Under the
Hardy–Littlewood prime k-tuple conjecture, the least attaining even N,
denoted a(n), exists for every n ≥ 1. ([oeis.org](https://oeis.org/A399300))

The hypothesis is used in its infinitude form: for every finite set of
natural-number offsets, if for each prime r some translate makes none
of the offsets divisible by r, then arbitrarily large translates make
all the offsets prime simultaneously. ([arxiv.org](https://arxiv.org/pdf/2301.10303))
-/

namespace OMA.S_oeis_a399300

def CongruencePermits (n q : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card = n ∧ q ∈ s ∧
    (∀ p ∈ s, Nat.Prime p ∧ Odd p ∧ p ≤ q) ∧
    (∀ r : ℕ, Nat.Prime r → r ≤ n →
      ∃ b : ℕ, b < r ∧ ∀ p ∈ s, p % r ≠ b)

noncomputable def a398545 (n : ℕ) : ℕ :=
  sInf {q : ℕ | CongruencePermits n q}

def Attains (n N : ℕ) : Prop :=
  let q := a398545 n
  Even N ∧ q ≤ N / 2 ∧ Nat.Prime q ∧ Nat.Prime (N - q) ∧
    ((Finset.range q).filter
      (fun p => p ≤ N / 2 ∧ Nat.Prime p ∧ Nat.Prime (N - p))).card + 1 = n

def HardyLittlewoodPrimeTuples : Prop :=
  ∀ s : Finset ℕ,
    (∀ r : ℕ, Nat.Prime r →
      ∃ b : ℕ, b < r ∧ ∀ c ∈ s, (b + c) % r ≠ 0) →
    ∀ B : ℕ, ∃ t : ℕ, B < t ∧ ∀ c ∈ s, Nat.Prime (t + c)

noncomputable def a (n : ℕ) (h : ∃ N : ℕ, Attains n N) : ℕ := by
  classical
  exact Nat.find h

theorem main :
    (∀ n : ℕ, (n = 10 ∨ n = 11 ∨ n = 12) →
      ∀ N : ℕ, N ≤ 10 ^ 8 → ¬ Attains n N) ∧
    (HardyLittlewoodPrimeTuples →
      ∀ n : ℕ, 1 ≤ n →
        ∃ h : (∃ N : ℕ, Attains n N),
          IsLeast {N : ℕ | Attains n N} (a n h)) := by
  sorry

end OMA.S_oeis_a399300
