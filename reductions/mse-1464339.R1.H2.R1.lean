import OMAReductions.R_mse_1464339_R1
import Mathlib

/-!
# Step `mse-1464339.R1.H2.R1`: split the tail by `p` modulo 3

`H2` of that reduction is the unbounded tail of the same claim as its `H1`:

    ∀ p, p.Prime → 15000 < p → ∃ q, q.Prime ∧ ((p-1) * q - 1).Prime

The split is by **`p % 3`**. Every prime above `15000` is at least `5`, hence is `1` or `2` mod `3`, and the residue
determines what `(p-1)·q - 1` looks like mod `3`:

* `H1` — `p ≡ 1 (mod 3)`. Then `p - 1 ≡ 0`, so `(p-1)·q - 1 ≡ -1 ≡ 2 (mod 3)` **for every `q`**. The candidate
  `(p-1)q - 1` automatically avoids divisibility by 3, so the only obstruction to it being prime comes from other
  primes. This is the easier class: `q` may be chosen freely as far as 3 is concerned.
* `H2` — `p ≡ 2 (mod 3)`. Then `p - 1 ≡ 1`, so `(p-1)·q - 1 ≡ q - 1 (mod 3)`. The expression is divisible by `3`
  exactly when `q ≡ 1 (mod 3)`, so a witness `q` must **avoid** that residue. This is a genuine additional constraint
  the first class does not have.

The classes are disjoint, exhaustive among primes `> 15000`, and **both inhabited** (`15013 ≡ 1` and `15017 ≡ 2` mod 3,
both prime). A witness for one class does not transfer to the other, because the constraint on `q` differs.

**Rules checked before writing:** parent declares `namespace OMA.R_mse_1464339_R1` (round 619) and has **no `open`**
line (round 621 — verified by `grep -c "^open"` returning 0, not assumed); both branches inhabited (round 506/620);
`q` is bound inside each branch so `main` has no witness to choose (round 509).
-/

-- Reduction mse-1464339.R1.H2.R1 of step mse-1464339.R1.H2
-- Credit: @thread3d

namespace OMA.R_mse_1464339_R1_H2_R1

/-- The class `p ≡ 1 (mod 3)`, where `(p-1)q - 1` is never divisible by 3. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 15000 < p → p % 3 = 1 →
    ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

/-- The class `p ≡ 2 (mod 3)`, where the witness `q` must avoid `q ≡ 1 (mod 3)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 15000 < p → p % 3 ≠ 1 →
    ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime

theorem main : H1 → H2 → OMA.R_mse_1464339_R1.H2 := by
  intro h1 h2 p hp hgt
  by_cases h : p % 3 = 1
  · exact h1 p hp hgt h
  · exact h2 p hp hgt h

end OMA.R_mse_1464339_R1_H2_R1
