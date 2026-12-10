import Mathlib

/-!
# Erdős Problem 1163

Source: https://www.erdosproblems.com/1163
Credit: @itsreiji

Describe (by statistical means) the arithmetic structure of the orders of subgroups of `S_n`
(`[Va99, 5.74]`, given there as a problem of Erdős and Turán).

Formalization notes:
* The source states no proposition: it is an imperative to describe, and the page itself says
  `The original source is ambiguous as to what the problem is`. Neither a sampling law nor a
  statistic nor a target assertion is fixed there.
* Reading used here (the one the source's forum thread converges on, reading 2 of the 3 listed
  there): take a subgroup `H` of `S_n` uniformly at random and describe the arithmetic structure
  of the random variable `|H|`, i.e. for a fixed `m`, how often does `m` divide `|H|`.
* `main` states that this description exists: the divisibility profile `m ↦ ℙ(m ∣ |H|)` of a
  uniformly random subgroup of `S_n` converges as `n → ∞`. The limit profile `p` is the
  statistical description asked for, and its value is deliberately not asserted (that is the open
  problem). This is a chosen reading of an ambiguous source, not a claim made by the source.
-/

namespace OMA.S_erdos_1163

open Filter

/-- The number of subgroups of the symmetric group `S_n = Equiv.Perm (Fin n)`. -/
noncomputable def subgroupCount (n : ℕ) : ℕ :=
  Nat.card (Subgroup (Equiv.Perm (Fin n)))

/-- For a uniformly random subgroup `H` of `S_n`, the probability that `m` divides its order: the
proportion of subgroups of `S_n` whose order is divisible by `m`. -/
noncomputable def orderDivisibleDensity (n m : ℕ) : ℝ :=
  (Nat.card { H : Subgroup (Equiv.Perm (Fin n)) | m ∣ Nat.card H } : ℝ) /
    (subgroupCount n : ℝ)

/-- Erdős Problem 1163: the divisibility profile of the order of a uniformly random subgroup of
`S_n` has a limit as `n → ∞`. -/
theorem main : ∃ p : ℕ → ℝ, ∀ m, 1 ≤ m →
    Tendsto (fun n : ℕ => orderDivisibleDensity n m) atTop (nhds (p m)) := by
  sorry

end OMA.S_erdos_1163
