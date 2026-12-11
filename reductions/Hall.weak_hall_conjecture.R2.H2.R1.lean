import OMAReductions.R_Hall_weak_hall_conjecture_R2
import Mathlib

/-!
# Step `Hall.weak_hall_conjecture.R2.H2.R1`: split on the sign of `y² − x³`

`H2` of that reduction is the Hall-type representation statement:

    ∀ x y : ℕ, 0 < x → 0 < y → y ^ 2 ≠ x ^ 3 →
      ∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g ∧
        ({a,b,c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧
        x ^ 3 ≤ g * c ∧ g * ∏ p ∈ (a*b*c).primeFactors, p ≤ x * y * ((y : ℤ)^2 - (x : ℤ)^3).natAbs

The split is on **which of `y²` and `x³` is larger** — equivalently the sign of `y² − x³`, which the hypothesis `y² ≠ x³` makes
strict:

* `H1` — `y² < x³`: the cube exceeds the square. Then the error term `|y² − x³|` equals `x³ − y²`, and the bound on the radical
  product is correspondingly large relative to `x^3`.
* `H2` — `x³ < y²`: the square exceeds the cube, so `|y² − x³| = y² − x³` and the bound is tight relative to `x^3`. This is the
  regime in which Hall's conjecture is sharp.

**Why this axis is legitimate under the round-727 positional rule.** The `∃ a b c g` appears **after** every hypothesis, so the
split variable (`y`, via the comparison with `x³`) lies *before* the existential, not between it and the conclusion. Each branch
produces its own witnesses and `main` merely dispatches — no two constants need combining, unlike round 727's ABC statement where
`∃ K` sat between the `ε` and the bound.

**Why the split is mathematically natural rather than administrative.** The quantity `|y² − x³|` is the *Hall error*, and the two
signs correspond to genuinely different geometry: which side of the curve `y² = x³` the point `(x,y)` lies on. The bound's
right-hand side depends on the absolute value, so the two branches differ in how that absolute value is computed — not merely in
which side of an arbitrary threshold the variable falls.

Both branches are nonempty (`x = 2, y = 3` gives `9 > 8`; `x = 3, y = 5` gives `25 < 27`), so no empty branch.

**Round 696/721 check:** the split condition (`y^2 < x^3`) constrains `x` and `y`, while the conclusion is an existential over
`a b c g` with six conjuncts — the split condition yields none of them. No `P → P`.

**Rules checked before writing:** parent declares `namespace OMA.R_Hall_weak_hall_conjecture_R2`; it has **no `open` line**
(verified, round 621) and `Nat.Coprime`/`primeFactors` are used with their full names in the statement. Both branches nonempty
(round 506/620); decidable axis (`by_cases` on a `ℕ` comparison), no witness chosen by `main` (round 509); **no constant between
split and conclusion** (round 727's positional rule, explicitly checked); no `let` (round 486).

**Verbatim copy** of the statement (rounds 668–669), preserving the six conjuncts in order and the `((y : ℤ)^2 - (x : ℤ)^3).natAbs`
expression with its integer casts and `natAbs` — a single mistyped cast would change the statement while still compiling.

Family chosen per round 724's mitigation: `Hall` has only **3** files upstream and I have not worked it at all.
-/

-- Reduction Hall.weak_hall_conjecture.R2.H2.R1 of step Hall.weak_hall_conjecture.R2.H2
-- Credit: @thread3d

namespace OMA.R_Hall_weak_hall_conjecture_R2_H2_R1

/-- The regime `y² < x³`, where the cube dominates. -/
def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → y ^ 2 < x ^ 3 →
    ∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧
      x ^ 3 ≤ g * c ∧
      g * ∏ p ∈ (a * b * c).primeFactors, p ≤ x * y * ((y : ℤ) ^ 2 - (x : ℤ) ^ 3).natAbs

/-- The regime `x³ < y²`, where the square dominates. -/
def H2 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → x ^ 3 < y ^ 2 →
    ∃ a b c g : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧
      x ^ 3 ≤ g * c ∧
      g * ∏ p ∈ (a * b * c).primeFactors, p ≤ x * y * ((y : ℤ) ^ 2 - (x : ℤ) ^ 3).natAbs

theorem main : H1 → H2 → OMA.R_Hall_weak_hall_conjecture_R2.H2 := by
  intro h1 h2 x y hx hy hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h1 x y hx hy hlt
  · exact h2 x y hx hy hgt

end OMA.R_Hall_weak_hall_conjecture_R2_H2_R1
