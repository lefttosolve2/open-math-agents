import Mathlib

/-!
# OEIS A388062: prime translates of a greedy tuple with the next shift excluded

Sources: https://oeis.org/A388062 and https://oeis.org/A135311
Credit: @alecdibble

A135311 starts at 0 and repeatedly appends the least larger integer that keeps
the offsets admissible, meaning that at least one residue is missing modulo
each prime. A388062(n), with offset 1, is the least prime translate of all the
first n offsets for which the next offset gives a nonprime, or 0 if none exists.

The source invokes the first Hardy–Littlewood conjecture or the prime k-tuple
conjecture. We use the qualitative prime k-tuple hypothesis, which asks for
infinitely many prime translates of each admissible tuple, as in Conjecture 1.1
of https://terrytao.wordpress.com/wp-content/uploads/2025/09/erdos-884.pdf
and the premise of the pinned formal-conjectures theorem
`Erdos884.erdos_884_false_of_hardy_littlewood`. No asymptotic is required.
-/

namespace OMA.S_oeis_a388062

/-- Finite nonnegative shifts are admissible when they miss a residue modulo
every prime. -/
def Admissible (shifts : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ r : ℕ, r < q ∧ ∀ s ∈ shifts, s % q ≠ r

/-- The qualitative Hardy–Littlewood prime tuples hypothesis on integer shifts. -/
def QualitativePrimeTuples : Prop :=
  ∀ H : Finset ℤ, (∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ h ∈ H, ¬ (p : ℤ) ∣ a + h) →
    {n : ℕ | ∀ h ∈ H, Prime ((n : ℤ) + h)}.Infinite

/-- State after constructing k+1 terms of A135311: the prefix set and its
last offset. -/
noncomputable def offsetPrefix : ℕ → Finset ℕ × ℕ
  | 0 => ({0}, 0)
  | k + 1 =>
    let previous := offsetPrefix k
    let next := sInf {a : ℕ | previous.2 < a ∧ Admissible (insert a previous.1)}
    (insert next previous.1, next)

/-- A388062(n), for n≥1: the least positive translating prime with the next
shift nonprime. A nonexistent translating prime gives 0. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ p : ℕ, p.Prime ∧
    (∀ s ∈ (offsetPrefix (n-1)).1, (p+s).Prime) ∧ ¬ (p+(offsetPrefix n).2).Prime
  then Nat.find h else 0

theorem main : QualitativePrimeTuples → ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a388062
