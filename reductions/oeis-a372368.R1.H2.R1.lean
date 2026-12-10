import OMAReductions.R_oeis_a372368_R1
import Mathlib

/-!
# Step `oeis-a372368.R1.H2.R1`: decompose the unique existence into existence and uniqueness

`H2` of that reduction asserts that `a` enumerates the positive integers exactly once:

    ∀ m : ℕ, 1 ≤ m → ∃! n : ℕ, 1 ≤ n ∧ a n = m

`∃!` is definitionally `∃ x, p x ∧ ∀ y, p y → y = x`, so it decomposes into two independent obligations:

* `H1` — **existence**: `∀ m ≥ 1, ∃ n, 1 ≤ n ∧ a n = m`. Every positive integer occurs as a value of `a` at a positive
  index — the surjectivity half.
* `H2` — **uniqueness**: `∀ m ≥ 1, ∀ n n', 1 ≤ n → 1 ≤ n' → a n = m → a n' = m → n = n'`. The occurring index is unique — the
  injectivity half, stated for a fixed value rather than in the usual `a n = a n' → n = n'` form.

The two halves are genuinely independent: existence can hold while uniqueness fails (`a` surjective but not injective), and
uniqueness can hold while existence fails (`a` injective but not surjective). `main` reconstructs the `∃!` from the pair,
which is exactly how `ExistsUnique` is built.

**Round 696's check:** the conclusion's *subject* is a unique index `n` with `a n = m`; neither branch's hypotheses mention `a`
at all (they are `1 ≤ m`, plus the index bounds inside `H2`). No `P → P`.

Both branches are nonempty as propositions (each is a genuine universal or existential claim), and neither is an identity
(round 638).

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a372368_R1` and carries **two** `open` lines
(`open OMA.S_oeis_a372368` and `open Classical`); **both are repeated below** (rounds 621, 704). The `Classical` open is
relevant here in a way it was not at round 704: `∃!` decomposition and `by_cases` on `a n = m` both rely on classical
reasoning in this context.

Both branches nonempty (round 506/620); decidable axis, no witness chosen by `main` (round 509) — the existence half supplies
its own witness and the uniqueness half quantifies over all candidates; no existential constant needing combination
(round 582/594); no `let` (round 486).

**Verbatim copy** of `∀ m, 1 ≤ m → ∃! n : ℕ, 1 ≤ n ∧ a n = m` (rounds 668–669), preserving the `∃!` binder syntax and the
order of the conjunction.
-/

-- Reduction oeis-a372368.R1.H2.R1 of step oeis-a372368.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a372368_R1_H2_R1

open OMA.S_oeis_a372368
open Classical

/-- The existence half: every positive integer occurs as a value at a positive index. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- The uniqueness half: the occurring index is unique. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ n n' : ℕ, 1 ≤ n → 1 ≤ n' → a n = m → a n' = m → n = n'

theorem main : H1 → H2 → OMA.R_oeis_a372368_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨n, hn⟩ := h1 m hm
  refine ⟨n, hn, ?_⟩
  intro n' hn'
  exact (h2 m hm n n' hn.1 hn'.1 hn.2 hn'.2).symm

end OMA.R_oeis_a372368_R1_H2_R1
