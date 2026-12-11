import OMAReductions.R_oeis_a399907_R1
import Mathlib

/-!
# Step `oeis-a399907.R1.H1.R1`: split unique existence into existence and uniqueness

`H1` of that reduction asserts that each row omits exactly one positive integer:

    ∀ n : ℕ, 2 ≤ n → ∃! m : ℕ, 0 < m ∧ ∀ k : ℕ, row n k ≠ m

`∃!` unfolds to `∃ m, P m ∧ ∀ m', P m' → m' = m`, so it decomposes into two independent claims:

* `H1` — `∃ m, 0 < m ∧ ∀ k, row n k ≠ m`: **existence**. Some positive integer avoids being a value of the row. This is the half with
  content: it asserts that the row is not surjective onto `ℕ`.
* `H2` — `∀ m m', (0 < m ∧ ∀ k, row n k ≠ m) → (0 < m' ∧ ∀ k, row n k ≠ m') → m = m'`: **uniqueness**. At most one positive integer is
  omitted.

Neither implies the other — a row could omit several integers, or none — so both carry content. `main` takes the witness and property from
`H1` and derives the uniqueness clause from `H2`: trivial glue (`obtain` and `⟨·, ·, ·⟩`), not an argument.

**Why `∃!` decomposes cleanly (round 785's finding, applied again).** The uniqueness half is a **universally quantified** claim, which sits in
the round-727/729 harmless position — no witness to share. Contrast a single `∃ m, P m ∧ Q m`, whose two conjuncts would both need the *same*
`m` and so cannot be split (round 509).

**The predicate itself is a conjunction, and it is kept intact.** `0 < m ∧ ∀ k, row n k ≠ m` appears verbatim inside both branches' versions of
`P`. Splitting *that* conjunction would be the round-509 mistake — it is the content being quantified over, not a separable part of the
conclusion.

**The hypothesis `2 ≤ n` is repeated in both branches**, since the split is on the connective (rounds 754, 760, 782, 785).

Both halves are genuine obligations, so neither branch is empty.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct; the decomposition splits inside it.
Parent declares `namespace OMA.R_oeis_a399907_R1` with `open OMA.S_oeis_a399907`, repeated below (round 621 — `row` is used unqualified).
**Addressability tested, not inferred**: a new parent (round 748's per-parent rule), and the previous candidate this round
(`oeis-a356376.R1.H1`) was rejected as unaddressable in 0.45 s, which per that rule says nothing about this one.

No witness chosen by `main` beyond what `H1` supplies; no `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of `2 ≤ n → ∃! m : ℕ, 0 < m ∧
∀ k : ℕ, row n k ≠ m` with full lines read (round 731) — note the **type ascription** `∃! m : ℕ` (not a bare `∃! m`) and that `row` takes
`n` and `k` as two arguments; both reproduced.
-/

-- Reduction oeis-a399907.R1.H1.R1 of step oeis-a399907.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a399907_R1_H1_R1

open OMA.S_oeis_a399907

/-- Existence: some positive integer is omitted by the row. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, row n k ≠ m

/-- Uniqueness: at most one positive integer is omitted. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ m m' : ℕ, (0 < m ∧ ∀ k : ℕ, row n k ≠ m) → (0 < m' ∧ ∀ k : ℕ, row n k ≠ m') → m = m'

theorem main : H1 → H2 → OMA.R_oeis_a399907_R1.H1 := by
  intro h1 h2 n hn
  obtain ⟨m, hm⟩ := h1 n hn
  exact ⟨m, hm, fun m' hm' => h2 n hn m' m hm' hm⟩

end OMA.R_oeis_a399907_R1_H1_R1
