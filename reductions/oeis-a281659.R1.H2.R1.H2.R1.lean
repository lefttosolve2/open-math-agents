import OMAReductions.R_oeis_a281659_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a281659.R1.H2.R1.H2.R1`: split the positivity criterion by direction

`H2` of that reduction is an equivalence:

    ∀ n, (0 < a n ↔ ∃ x y z w : ℕ, P n x y z w)

The `↔` splits by **direction**, and the two directions are independent obligations of different character:

* `H1` (⟹) — *soundness of the criterion*: if `a n` is positive then a quadruple `(x,y,z,w)` with `P n x y z w`
  exists. This is the constructive half: a positive value must be *witnessed*.
* `H2` (⟸) — *completeness of the criterion*: if such a quadruple exists then `a n > 0`. This is the half that
  needs the definition of `a` and `P` to interact.

An implication and its converse are independent, so a proof of one leaves the other entirely open; `main` is the
`⟨forward, backward⟩` constructor. Note that the right-hand side is itself an existential — that does **not**
obstruct the split, because the split is on the `↔`, not on the existential.
-/

-- Reduction oeis-a281659.R1.H2.R1.H2.R1 of step oeis-a281659.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a281659_R1_H2_R1_H2_R1

open OMA.S_oeis_a281659

/-- The forward direction: positivity yields a witnessing quadruple. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n → ∃ x y z w : ℕ, P n x y z w

/-- The backward direction: a witnessing quadruple yields positivity. -/
def H2 : Prop :=
  ∀ n : ℕ, (∃ x y z w : ℕ, P n x y z w) → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H2_R1.H2 := by
  intro h1 h2 n
  exact ⟨fun hpos => h1 n hpos, fun hex => h2 n hex⟩

end OMA.R_oeis_a281659_R1_H2_R1_H2_R1
