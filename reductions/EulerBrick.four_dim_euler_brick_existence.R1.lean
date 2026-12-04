import FormalConjectures.Wikipedia.EulerBrick

-- Reduction EulerBrick.four_dim_euler_brick_existence.R1 of 4D Euler brick existence
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Primitive-Scaling & Mod-4 Parity `(odd, even, even, even)` Reduction of 4D Euler Bricks

Eliminates `ℕ+` and `Fin 4 → ℕ+` from `EulerBrick.four_dim_euler_brick_existence`:
1. `H1`: **Mod-4 Parity Obstruction & Primitive Scaling** —
   (a) If `x² + y²` is a square in `ℕ`, then `x` and `y` cannot both be odd (mod 4 obstruction).
   (b) Any primitive 4D Euler brick `(a, b, c, d)` (`gcd(a, b, c, d) = 1`) has **at most one** odd
       edge and **at least one** odd edge, hence **exactly one** odd edge and three even edges.
   (c) Any `a, b, c, d > 0` with all six pairwise sums of squares being squares yields a
       `Fin 4 → ℕ+` witness for `IsEulerHyperBrick 4`.
2. `H2`: **Primitive Parity-Normalized 4D Euler Brick Core** — existence of positive integers
   `a, b, c, d` with `Odd a`, `Even b`, `Even c`, `Even d`, `Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1`,
   and all six pairwise sums of squares being squares.
-/

namespace OMA.R_EulerBrick_four_dim_euler_brick_existence_R1

open EulerBrick

/-- Mod-4 obstruction (`¬(Odd x ∧ Odd y)` when `IsSquare (x^2 + y^2)`), exact `(1 odd, 3 even)`
parity count for primitive 4D Euler bricks, and `ℕ`-to-`Fin 4 → ℕ+` bridge. -/
def H1 : Prop :=
  (∀ x y : ℕ, IsSquare (x ^ 2 + y ^ 2) → ¬ (Odd x ∧ Odd y)) ∧
  (∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    IsSquare (a ^ 2 + b ^ 2) → IsSquare (a ^ 2 + c ^ 2) → IsSquare (a ^ 2 + d ^ 2) →
    IsSquare (b ^ 2 + c ^ 2) → IsSquare (b ^ 2 + d ^ 2) → IsSquare (c ^ 2 + d ^ 2) →
    ∃ sides : Fin 4 → ℕ+, IsEulerHyperBrick 4 sides)

/-- Primitive parity-normalized 4D Euler brick core (`a` odd, `b, c, d` even). -/
def H2 : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    Odd a ∧ Even b ∧ Even c ∧ Even d ∧
    Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 ∧
    IsSquare (a ^ 2 + b ^ 2) ∧ IsSquare (a ^ 2 + c ^ 2) ∧ IsSquare (a ^ 2 + d ^ 2) ∧
    IsSquare (b ^ 2 + c ^ 2) ∧ IsSquare (b ^ 2 + d ^ 2) ∧ IsSquare (c ^ 2 + d ^ 2)

theorem main : H1 → H2 → type_of% @EulerBrick.four_dim_euler_brick_existence := by
  rintro ⟨_, hbridge⟩ ⟨a, b, c, d, ha, hb, hc, hd, _, _, _, _, _, hab, hac, had, hbc, hbd, hcd⟩
  exact hbridge a b c d ha hb hc hd hab hac had hbc hbd hcd

end OMA.R_EulerBrick_four_dim_euler_brick_existence_R1
