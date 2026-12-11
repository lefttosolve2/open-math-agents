import OMAReductions.R_oeis_a284760_R2_H2_R1
import Mathlib

/-!
# Step `oeis-a284760…H2.R1.H2.R1`: split the biconditional between the two divisibility claims

`H2` of that reduction equates two divisibility conditions at odd indices:

    ∀ n : ℕ, Odd n →
      (n^4 ∣ ∑ i ∈ Ico 1 n, i^(n-2) ↔ n^2 ∣ (bernoulli (n-3)).num.natAbs)

The conclusion is a **biconditional** under the hypothesis `Odd n`, and splits into its two directions:

* `H1` — `n^4 ∣ ∑ i ∈ Ico 1 n, i^(n-2) → n^2 ∣ (bernoulli (n-3)).num.natAbs`: the **forward** direction. Divisibility by `n^4` of the
  power sum forces divisibility by `n^2` of the Bernoulli numerator. A reduction in the exponent of `n`.
* `H2` — `n^2 ∣ (bernoulli (n-3)).num.natAbs → n^4 ∣ ∑ i ∈ Ico 1 n, i^(n-2)`: the **backward** direction — from a property of the
  Bernoulli number back to the power sum. This is the substantive direction, since it derives an estimate about a sum from a fact about a
  single rational's numerator.

Neither implies the other; `main` is `fun n hn => ⟨h1 n hn, h2 n hn⟩`.

**Round 778's precondition satisfied.** The `↔` sits at the top of the conclusion under `Odd n`, with **no existential scoping over it** —
neither side introduces a witness. So the two branches need no shared witness, and the decomposition is the pure constructor application of
rounds 775–777.

**The two sides are both divisibility statements but with different moduli and different objects.** Left: `n^4` divides a **sum** of powers.
Right: `n^2` divides the **numerator** of a Bernoulli number. So the biconditional does not merely swap two similar claims — it equates a
combinatorial divisibility to an arithmetic one. That is why the two directions are not symmetric in difficulty, and why splitting them is
informative rather than bookkeeping.

**Subtraction and `natAbs`.** Two subterms are easy to mistype: `i^(n-2)` uses `ℕ`-truncated subtraction in the exponent (harmless here
since `i ≥ 1` and `n` is odd, hence `n ≥ 1`), and `(bernoulli (n-3)).num.natAbs` takes the **absolute value of the numerator** — not the
numerator, not the denominator. Both were reproduced exactly from the parent's full line (round 731).

**Round 727–729 / 761 rules:** not engaged — connective decomposition, no split variable and no disjunction being split.

Both directions are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a284760_R2_H2_R1` with **`open Nat Finset`**; repeated below
(round 621 — `Ico` needs `Finset`, and `bernoulli`/`num` resolve through `Nat`). **Addressability tested, not inferred**: a new parent
(round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731).
-/

-- Reduction oeis-a284760.R2.H2.R1.H2.R1 of step oeis-a284760.R2.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a284760_R2_H2_R1_H2_R1

open Nat Finset

/-- The forward direction: divisibility of the power sum forces divisibility of the numerator. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n →
    n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) → n ^ 2 ∣ (bernoulli (n - 3)).num.natAbs

/-- The backward direction: divisibility of the numerator forces divisibility of the power sum. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n →
    n ^ 2 ∣ (bernoulli (n - 3)).num.natAbs → n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)

theorem main : H1 → H2 → OMA.R_oeis_a284760_R2_H2_R1.H2 := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a284760_R2_H2_R1_H2_R1
