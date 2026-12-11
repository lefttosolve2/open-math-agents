import OMAReductions.R_mo_242067_R1
import Mathlib

/-!
# Step `mo-242067.R1.H2`: split the uniqueness equivalence by direction

`H2` of that reduction is the characterisation of **full** agreement with `rsk` as an equivalence:

    (∀ n, ((∀ f, SatisfiesConditions n rightYamanouchi f → ∀ w ∈ words n, f w = rsk w) ↔ n ≤ 2))

The `↔` splits by **direction**, and the two directions are independent obligations of different character:

* `H1` (⟹) — *uniqueness bounds the size*: if every right-Yamanouchi correspondence agrees with `rsk` on all
  words of length `n`, then `n ≤ 2`. This is the hard direction: it must exhibit, for each `n ≥ 3`, a
  correspondence that agrees partially but **not** fully — i.e. a concrete counterexample family.
* `H2` (⟸) — *small sizes are unique*: for `n ≤ 2` every such correspondence equals `rsk`. This is a finite
  determination on words of length at most 2.

An implication and its converse are independent, so a proof of one leaves the other entirely open; `main` is
the `⟨forward, backward⟩` constructor.
-/

-- Reduction mo-242067.R1.H2.R1 of step mo-242067.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_242067_R1_H2_R1

open OMA.S_mo_242067

/-- The forward direction: full agreement forces `n ≤ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ f : Correspondence, SatisfiesConditions n rightYamanouchi f →
    ∀ w ∈ words n, f w = rsk w) → n ≤ 2

/-- The backward direction: `n ≤ 2` forces full agreement. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 2 → (∀ f : Correspondence, SatisfiesConditions n rightYamanouchi f →
    ∀ w ∈ words n, f w = rsk w)

theorem main : H1 → H2 → OMA.R_mo_242067_R1.H2 := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_mo_242067_R1_H2_R1
