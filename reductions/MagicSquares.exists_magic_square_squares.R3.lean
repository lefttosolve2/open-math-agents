import FormalConjectures.Wikipedia.MagicSquares

-- Reduction MagicSquares.exists_magic_square_squares.R3 of the Magic Square of Squares
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Center Identity (`t = 3 c²`), Four 3-APs & Sharp Root Bound (`6 ≤ c`) Reduction

Reduces `MagicSquares.exists_magic_square_squares` (Martin Gardner's \$100 problem) to:
1. `H1`: **Center Identity, 3-AP Symmetry & Sharp Bound `6 ≤ c`** — for any 3×3 magic square
   of distinct positive squares `m i j = (a i j) ^ 2` with magic sum `t`:
   (a) `t = 3 * (a 1 1) ^ 2`;
   (b) all four opposing pairs through the center satisfy `(a i j)² + (a (2-i) (2-j))² = 2 * (a 1 1)²`;
   (c) `95 ≤ t` and `6 ≤ a 1 1` (from `∑_{k=1}^9 k² = 285 = 3 * 95`);
   (d) `a.Injective2 → (fun i j => (a i j) ^ 2).Injective2`.
2. `H2`: **Center-Normalized Base-Matrix Core** — existence of `a : Fin 3 → Fin 3 → ℕ` with
   `a.Injective2`, `∀ i j, 0 < a i j`, `6 ≤ a 1 1`, and all row, column, and diagonal sums of
   `(a i j) ^ 2` equal to `3 * (a 1 1) ^ 2`.
-/

namespace OMA.R_MagicSquares_exists_magic_square_squares_R3

/-- Center identity `t = 3 c²`, opposing-pair 3-AP equations, sharp bound `6 ≤ a 1 1`, and
square injectivity. -/
def H1 : Prop :=
  (∀ a : Fin 3 → Fin 3 → ℕ, a.Injective2 → (fun i j => (a i j) ^ 2).Injective2) ∧
  (∀ (a : Fin 3 → Fin 3 → ℕ) (t : ℕ),
    a.Injective2 → (∀ i j, 0 < a i j) →
    (∀ i, ∑ j, (a i j) ^ 2 = t) →
    (∀ j, ∑ i, (a i j) ^ 2 = t) →
    (a 0 0) ^ 2 + (a 1 1) ^ 2 + (a 2 2) ^ 2 = t →
    (a 0 2) ^ 2 + (a 1 1) ^ 2 + (a 2 0) ^ 2 = t →
    t = 3 * (a 1 1) ^ 2 ∧
    (a 0 0) ^ 2 + (a 2 2) ^ 2 = 2 * (a 1 1) ^ 2 ∧
    (a 0 2) ^ 2 + (a 2 0) ^ 2 = 2 * (a 1 1) ^ 2 ∧
    (a 1 0) ^ 2 + (a 1 2) ^ 2 = 2 * (a 1 1) ^ 2 ∧
    (a 0 1) ^ 2 + (a 2 1) ^ 2 = 2 * (a 1 1) ^ 2 ∧
    95 ≤ t ∧ 6 ≤ a 1 1)

/-- Center-normalized base-matrix core with `t = 3 * (a 1 1) ^ 2` and `6 ≤ a 1 1`. -/
def H2 : Prop :=
  ∃ a : Fin 3 → Fin 3 → ℕ,
    a.Injective2 ∧ (∀ i j, 0 < a i j) ∧ 6 ≤ a 1 1 ∧
    (∀ i, ∑ j, (a i j) ^ 2 = 3 * (a 1 1) ^ 2) ∧
    (∀ j, ∑ i, (a i j) ^ 2 = 3 * (a 1 1) ^ 2) ∧
    (a 0 0) ^ 2 + (a 1 1) ^ 2 + (a 2 2) ^ 2 = 3 * (a 1 1) ^ 2 ∧
    (a 0 2) ^ 2 + (a 1 1) ^ 2 + (a 2 0) ^ 2 = 3 * (a 1 1) ^ 2

theorem main : H1 → H2 → type_of% @MagicSquares.exists_magic_square_squares := by
  rintro ⟨hinj, _⟩ ⟨a, ha_inj, ha_pos, _, hrow, hcol, hd1, hd2⟩
  refine ⟨fun i j => (a i j) ^ 2, 3 * (a 1 1) ^ 2, hinj a ha_inj, ?_, hrow, hcol, hd1, hd2⟩
  intro i j
  exact ⟨Nat.pow_pos (ha_pos i j), ⟨a i j, sq (a i j)⟩⟩

end OMA.R_MagicSquares_exists_magic_square_squares_R3
