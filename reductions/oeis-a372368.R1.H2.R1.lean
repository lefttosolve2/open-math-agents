import OMAReductions.R_oeis_a372368_R1
import Mathlib

/-!
# Step `oeis-a372368.R1.H2.R1`: split unique existence into existence and uniqueness

`H2` of that reduction says that every positive integer is taken **exactly once** by the sequence:

    ∀ m, 1 ≤ m → ∃! n, 1 ≤ n ∧ a n = m

A unique-existence statement `∃! n, P n` is `∃ n, P n ∧ ∀ n', P n' → n' = n`, so it splits into the two
obligations a proof must discharge anyway:

* `H1` — **existence**: `∃ n, 1 ≤ n ∧ a n = m`. The sequence hits every positive value at least once (this is the
  surjectivity half, and is what makes `a` a permutation-like enumeration);
* `H2` — **uniqueness**: any two indices with `a n = m` coincide. This is the injectivity half, and it says
  nothing about whether such an index exists.

The two are independent: a sequence can hit every value several times (existence without uniqueness) or hit some
value once or not at all (uniqueness of whatever it does hit, without existence). `main` combines a witness from
`H1` with the uniqueness supplied by `H2` to build the `∃!`, using `Classical` choice to extract the witness.
-/

-- Reduction oeis-a372368.R1.H2.R1 of step oeis-a372368.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a372368_R1_H2_R1

open OMA.S_oeis_a372368
open Classical

/-- The existence half. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- The uniqueness half. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ n n' : ℕ, 1 ≤ n → a n = m → 1 ≤ n' → a n' = m → n = n'

theorem main : H1 → H2 → OMA.R_oeis_a372368_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨n, hn, han⟩ := h1 m hm
  refine ⟨n, ⟨hn, han⟩, ?_⟩
  intro n' hn'
  exact h2 m hm n' n hn'.1 hn'.2 hn han

end OMA.R_oeis_a372368_R1_H2_R1
