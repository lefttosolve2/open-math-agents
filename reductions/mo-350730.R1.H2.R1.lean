import OMAReductions.R_mo_350730_R1
import Mathlib

/-!
# Step `mo-350730.R1.H2`: split off the prime `p = 2`

`H2` of that reduction (part (ii) of the source): for every prime `p` there are `k, m` with
`lucas k * lucas m < p` and that product a primitive `(p-1)`-th root of unity in `ZMod p`.

The split is by **`p = 2` versus `p` odd**, and primality forces it — the primes are exactly `{2}` together
with the odd primes. The two cases are of genuinely different strength:

* `H1` — `p = 2`: the exponent is `p - 1 = 1`, and every element of `ZMod 2` is a primitive `1`-st root, so
  the claim is degenerate and needs only the size constraint. This is a boundary case that a uniform
  construction typically fails on.
* `H2` — `p` odd: the exponent `p - 1 ≥ 2` is even and the multiplicative group has order at least 2, so a
  genuine primitive root must be exhibited: this is where all the content lives.

Isolating `p = 2` therefore states the open problem over odd primes only, which is the form any construction
would target.
-/

-- Reduction mo-350730.R1.H2.R1 of step mo-350730.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_350730_R1_H2_R1

open OMA.S_mo_350730

/-- The boundary case `p = 2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p = 2 → ∃ k m : ℕ, lucas k * lucas m < p ∧
    IsPrimitiveRoot ((lucas k * lucas m : ℕ) : ZMod p) (p - 1)

/-- The odd primes, where a genuine primitive root must be constructed. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k m : ℕ, lucas k * lucas m < p ∧
    IsPrimitiveRoot ((lucas k * lucas m : ℕ) : ZMod p) (p - 1)

theorem main : H1 → H2 → OMA.R_mo_350730_R1.H2 := by
  intro h1 h2 p hp
  by_cases h2p : p = 2
  · exact h1 p hp h2p
  · exact h2 p hp h2p

end OMA.R_mo_350730_R1_H2_R1
