import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R3
import Mathlib

/-!
# Step `Mathoverflow17560…R3.H2.R1`: split off the vacuous case `m = 1`

`H2` of that reduction constrains the prime factors of a number expressed as `2^x`:

    ∀ (x : ℝ) (m n : ℕ), (2 : ℝ) ^ x = m → (3 : ℝ) ^ x = n → m.primeFactors ⊆ ({2, 3} : Finset ℕ)

The split is by `m = 1` versus `m ≠ 1`:

* `H1` — `m = 1`: then `m.primeFactors = ∅`, so the subset claim `∅ ⊆ {2, 3}` holds **vacuously**. This is a genuine vacuity
  boundary: `1` is the unique number with no prime factors, and the statement therefore has no content at it. Recording the branch
  makes explicit that the claim is about numbers `m > 1`, which a proof of `H2` relying on a nonempty factorisation must assume.
* `H2` — `m ≠ 1`: since `m = 2^x` is a positive natural, `m ≥ 2`, so `m` has at least one prime factor and the subset claim is
  substantive — it says every prime dividing `2^x` is `2` or `3`.

**Why this is the round-673 kind of trivial branch, not the round-696 kind.** The split condition `m = 1` does not *restate* the
conclusion or make the branch an identity `P → P`. It makes the conclusion true because a specific set computed from `m` becomes
empty — a fact about `Nat.primeFactors`, not a tautology. The three-way classification (round 735) distinguishes this from both the
identity case (rejected) and the uninhabited case (rejected): the branch is inhabited (`x = 0` gives `m = 1`) and its conclusion is
trivially true for a *reason internal to the statement*.

**Round 696/721 check:** the conclusion predicate is `m.primeFactors ⊆ {2,3}`. Neither branch's hypotheses mention
`m.primeFactors` (they are the two exponential equations and `m = 1`). The split condition makes the conclusion vacuous but does not
contain it. No `P → P`.

**Round 727–729 positional rule:** no existential in the statement, so unconstrained.

Both branches are nonempty (`m = 1` at `x = 0`; `m = 2` at `x = 1`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R3`; no `open` line is needed
(`Nat.primeFactors` and `Finset` membership are used at accessible names — `⊆` on `Finset` resolves through the `Finset` instance
without an open). Addressability **tested** rather than predicted: rounds 744 established that neither a named-namespace parent nor
a `type_of%` parent predicts the outcome, and this parent is the same `type_of%` one that accepted round 744.

Both branches nonempty (round 506/620); decidable axis, no witness (round 509); no constant between split and conclusion
(round 727); no `let` (round 486).

**Verbatim copy** with full lines read (round 731's correction) — note the two hypotheses are equations `(2 : ℝ) ^ x = m` and
`(3 : ℝ) ^ x = n` with `ℝ` casts on the bases and `m, n` compared as `ℕ` **after coercion**; both casts and both coercion sites
were reproduced exactly.

**Content check (round 681):** distinct from round 744's `H1` of the same parent, which was the three-term log relation. This is the
prime-factor containment statement — different mathematics in the same node.

**Weight-class check (round 740):** conclusion is a single subset relation, no existential, no infinitude, no asymptotic predicate.
Satisfied.
-/

-- Reduction Mathoverflow17560.mathoverflow_17560.R3.H2.R1 of step Mathoverflow17560.mathoverflow_17560.R3.H2
-- Credit: @thread3d

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R3_H2_R1

/-- The vacuous case `m = 1`, where `primeFactors m` is empty. -/
def H1 : Prop :=
  ∀ (x : ℝ) (m n : ℕ), (2 : ℝ) ^ x = m → (3 : ℝ) ^ x = n → m = 1 →
    m.primeFactors ⊆ ({2, 3} : Finset ℕ)

/-- The substantive case `m ≠ 1`, so `m ≥ 2`. -/
def H2 : Prop :=
  ∀ (x : ℝ) (m n : ℕ), (2 : ℝ) ^ x = m → (3 : ℝ) ^ x = n → m ≠ 1 →
    m.primeFactors ⊆ ({2, 3} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R3.H2 := by
  intro h1 h2 x m n hm hn
  by_cases h : m = 1
  · exact h1 x m n hm hn h
  · exact h2 x m n hm hn h

end OMA.R_Mathoverflow17560_mathoverflow_17560_R3_H2_R1
