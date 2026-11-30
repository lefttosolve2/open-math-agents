import Mathlib

/-!
# A214948: a(n) is the sum over all proper integer partitions of n of the previous terms.

Source: https://oeis.org/A214948 (OEIS Foundation, CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The entry (offset 1, data 1, 2, 6, 19, 51, 148, 395, ...) defines

  a(n) = sum( sum( a(i), i in p), p in P*(n) )

where `P*(n)` is the set of all integer partitions of `n` excluding the partition `{n}` with a
single part, `p` is such a partition and `i` runs over the parts of `p` (with multiplicity). It
records the conjecture (Bill McEachen, Dec 26 2023):

  a(n) ~ exp(k) * a(n-1), k = 0.992632731...

What is stated here is that conjecture: the ratio `a(n) / a(n-1)` converges to `exp k` for a real
`k` that agrees with the quoted decimal value.

Reading of the source.
* The recurrence determines the sequence from `a(1) = 1`. The statement is made for every
  `a : ℕ → ℕ` with `a 1 = 1` satisfying the recurrence for all `n >= 2`; the value `a 0` plays no
  role, since partitions of `n >= 1` have positive parts.
* Partitions are Mathlib's `Nat.Partition n`, whose `parts` is the multiset of parts; the excluded
  partition is the one whose multiset of parts is `{n}`.
* `a(n) ~ exp(k) * a(n-1)` is read as: `a(n+1) / a(n)` tends to `exp k`.
* The constant is quoted to 9 decimal places, so the statement asks for a real `k` within one
  unit in the last quoted place of `0.992632731`.
* Control: the recurrence reproduces 1, 2, 6, 19, 51, 148, 395, 1095 and `a(30)/a(29) = 2.69833...`,
  while `exp(0.992632731) = 2.69833...`.
-/

namespace OMA.S_oeis_a214948

/-- The recurrence of the entry: `a 1 = 1`, and for `n ≥ 2`, `a n` is the sum, over all partitions
of `n` other than `{n}`, of the sum of `a` over the parts. -/
def IsA214948 (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
    a n = ∑ p : Nat.Partition n, if p.parts = {n} then 0 else (p.parts.map a).sum

/-- The conjecture of the entry: `a(n+1) / a(n) → exp k` with `k = 0.992632731...`. -/
theorem main : ∀ a : ℕ → ℕ, IsA214948 a →
    ∃ k : ℝ, |k - 0.992632731| ≤ 1 / 10 ^ 9 ∧
      Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
        (nhds (Real.exp k)) := by
  sorry

end OMA.S_oeis_a214948
