import OMAReductions.R_arxiv_2604_17847_R1_H2_R1_H1_R1
import Mathlib

/-!
# Step `arxiv-2604.17847…H1.R1.H2.R1`: split the biconditional into its two directions

`H2` of that reduction characterises when the Pisano period fails to grow at a prime square:

    ∀ {q : ℕ}, q.Prime → 5 < q →
      (pisano (q^2) = pisano q ↔
        q^2 ∣ Nat.fib (if q%5 = 1 ∨ q%5 = 4 then q-1 else q+1))

The conclusion is a **biconditional** under the hypotheses `q.Prime` and `5 < q`, and splits into its two directions:

* `H1` — `pisano (q^2) = pisano q → q^2 ∣ Nat.fib (…)`: the **forward** direction. Equality of the periods forces a divisibility of a
  Fibonacci number by `q^2` — from a statement about a period to a statement about a single value.
* `H2` — `q^2 ∣ Nat.fib (…) → pisano (q^2) = pisano q`: the **backward** direction — a divisibility of a Fibonacci number forces the
  period to stabilise at the square. This is the direction that must *establish* an equality of two period values.

Neither implies the other; `main` is `fun hq h5 => ⟨h1 hq h5, h2 hq h5⟩`.

**Round 778's precondition satisfied**, and this is the round-783 case rather than the round-778 one: the right side contains no
existential at all, only an `if`-expression, so nothing scopes across the `↔`.

**The `if`-expression is the term most likely to be mis-copied.** The Fibonacci index is

    if q % 5 = 1 ∨ q % 5 = 4 then q - 1 else q + 1

which distinguishes primes by their residue mod `5` — the classical Fibonacci-periodicity split, since `5` is a quadratic residue mod `q`
exactly for `q ≡ ±1 (mod 5)`. Reproducing this incorrectly (`q + 1` in the first branch, or `q % 5 = 2` in the second) would compile and
state a different theorem. The three components — the disjunction of residues `1` and `4`, the `q - 1`, and the `q + 1` — were each
checked against the parent's full line.

Note also that `q - 1` is `ℕ`-truncated, which is harmless under `5 < q`.

**The implicit binder must be reproduced.** The statement is `∀ {q : ℕ}, …` with `q` **implicit** (braces, not parentheses). Writing
`∀ q : ℕ` would make the parameter explicit and change how `main` is used, though not the propositional content. Reproduced as written.

**Round 727–729 / 761 rules:** not engaged — connective decomposition, no split variable, no disjunction split.

Both directions are genuine obligations, so neither branch is empty.

**Rules checked before writing:** the parent's `open OMA.S_arxiv_2604_17847` appears **before** the `namespace` line *and again* inside it —
the inside-the-namespace one is the effective scope and is reproduced below (round 621). **Addressability tested, not inferred**: a new
parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731).
-/

-- Reduction arxiv-2604.17847.R1.H2.R1.H1.R1.H2.R1 of step arxiv-2604.17847.R1.H2.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_arxiv_2604_17847_R1_H2_R1_H1_R1_H2_R1

open OMA.S_arxiv_2604_17847

/-- The forward direction: stabilisation of the period forces the divisibility. -/
def H1 : Prop :=
  ∀ {q : ℕ}, q.Prime → 5 < q →
    pisano (q^2) = pisano q →
    q^2 ∣ Nat.fib (if q % 5 = 1 ∨ q % 5 = 4 then q - 1 else q + 1)

/-- The backward direction: the divisibility forces stabilisation. -/
def H2 : Prop :=
  ∀ {q : ℕ}, q.Prime → 5 < q →
    q^2 ∣ Nat.fib (if q % 5 = 1 ∨ q % 5 = 4 then q - 1 else q + 1) →
    pisano (q^2) = pisano q

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 q hq h5
  exact ⟨h1 hq h5, h2 hq h5⟩

end OMA.R_arxiv_2604_17847_R1_H2_R1_H1_R1_H2_R1
