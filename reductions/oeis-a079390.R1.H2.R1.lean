import OMAReductions.R_oeis_a079390_R1
import Mathlib

/-!
# Step `oeis-a079390.R1.H2.R1`: split the twin-prime conclusion into its two primes

`H2` of that reduction characterises the indices where a record occurs as exactly the twin-prime starting points:

    ∀ n : ℕ, 2 < n → n % 2 = 1 → (∀ m, 1 ≤ m → m < n → a m < a n) →
      n.Prime ∧ (n + 2).Prime

The conclusion is a **conjunction at parenthesis depth 0** and splits into its two halves:

* `H1` — `n.Prime`: the index itself is prime.
* `H2` — `(n + 2).Prime`: the index shifted by two is prime.

Neither implies the other — that is precisely what makes twin primes special — so both carry content. `main` is
`fun n h2n hod hrec => ⟨hA n h2n hod hrec, hB n h2n hod hrec⟩`.

**The two halves are structurally identical up to an index shift.** Both are primality claims; the only difference is the argument (`n` versus
`n + 2`). So this is the **shallowest** conjunction in the lane — unlike rounds 814–816, where the halves were of different kinds (primality versus
bound, exponent versus base, x-uniqueness versus y-uniqueness), here they are the same predicate at two arguments.

That makes it a *weaker* decomposition than the preceding depth-0 rounds — but it is still a genuine one, because the two primalities would be
established by separate arguments in any proof (knowing `n` is prime says nothing about `n + 2`). The quality ladder from round 816 therefore
extends:

| round | conjunction | relation between halves |
|---|---|---|
| 789 | `2 ≤ zar n ∧ zar n ≤ 5` | two bounds — symmetric |
| **818** | **`n.Prime ∧ (n + 2).Prime`** | **same predicate, shifted argument** |
| 814 | `(a n).Prime ∧ 5 ≤ a n` | different kinds of claim |
| 816 | `x = x' ∧ y = y'` | asymmetric proofs (minimality vs forced) |

**The shift `n + 2` must be reproduced, not `n + 1` or `2 * n`.** The twin-prime condition is distance exactly two; any other shift states a
different (and generally false) claim. Reproduced from the parent's full line.

**All three hypotheses repeated in both branches** — `2 < n`, `n % 2 = 1`, and the record condition `∀ m, 1 ≤ m → m < n → a m < a n`. The parity
hypothesis `n % 2 = 1` is what rules out `n = 2` (the only even prime), and dropping it would make the branch false rather than merely harder.

**Round 727–729 / 761 / 778 rules:** not engaged — no existential, no disjunction, no parameter whose value settles the conclusion.

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a079390_R1` with `open OMA.S_oeis_a079390`, repeated below
(round 621 — `a` unqualified). **Addressability tested, not inferred**: a new parent (round 748's per-parent rule).

No witness chosen by `main`; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy with full lines read (round 731) — note the record hypothesis
is written `∀ m, 1 ≤ m → m < n → a m < a n` with `1 ≤ m` **inside** as an implication rather than as a quantifier guard; reproduced.
-/

-- Reduction oeis-a079390.R1.H2.R1 of step oeis-a079390.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a079390_R1_H2_R1

open OMA.S_oeis_a079390

/-- The index itself is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n % 2 = 1 → (∀ m, 1 ≤ m → m < n → a m < a n) → n.Prime

/-- The index shifted by two is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 2 = 1 → (∀ m, 1 ≤ m → m < n → a m < a n) → (n + 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a079390_R1.H2 := by
  intro h1 h2 n h2n hod hrec
  exact ⟨h1 n h2n hod hrec, h2 n h2n hod hrec⟩

end OMA.R_oeis_a079390_R1_H2_R1
