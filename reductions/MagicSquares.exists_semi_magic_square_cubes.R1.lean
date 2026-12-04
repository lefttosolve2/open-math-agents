import FormalConjectures.Wikipedia.MagicSquares

-- Reduction MagicSquares.exists_semi_magic_square_cubes.R1 of Semi-Magic Square of Cubes
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Base-Matrix & Sharp Sum Lower-Bound (`675 ≤ t`) Reduction of Semi-Magic Square of Cubes

Reduces `MagicSquares.exists_semi_magic_square_cubes` to:
1. `H1`: **Cube-Root Distinctness & `675 ≤ t` Lower Bound** —
   (a) Given any `a : Fin 3 → Fin 3 → ℕ` with `a.Injective2` and `∀ i j, 0 < a i j`, the cube
       matrix `m i j := (a i j) ^ 3` satisfies `m.Injective2` and `∀ i j, ∃ n, 0 < n ∧ m i j = n ^ 3`.
   (b) For ANY semi-magic square of 9 distinct positive cubes with common row/column sum `t`,
       `675 ≤ t` (since `3 * t = ∑ i, ∑ j, (a i j)^3 ≥ 1^3 + 2^3 + ... + 9^3 = 2025`).
2. `H2`: **Base-Matrix Core (`675 ≤ t`)** — existence of `a : Fin 3 → Fin 3 → ℕ` and `t ≥ 675`
   with `a.Injective2`, `∀ i j, 0 < a i j`, and all row/column sums of `(a i j) ^ 3` equal to `t`.
-/

namespace OMA.R_MagicSquares_exists_semi_magic_square_cubes_R1

/-- Strict injectivity of `n ↦ n ^ 3` on `ℕ` plus the sharp lower bound `675 ≤ t` for any
3×3 semi-magic square of distinct positive cubes. -/
def H1 : Prop :=
  (∀ a : Fin 3 → Fin 3 → ℕ, a.Injective2 → (fun i j => (a i j) ^ 3).Injective2) ∧
  (∀ (a : Fin 3 → Fin 3 → ℕ) (t : ℕ),
    a.Injective2 → (∀ i j, 0 < a i j) →
    (∀ i, ∑ j, (a i j) ^ 3 = t) → 675 ≤ t)

/-- Base-matrix core with `675 ≤ t`. -/
def H2 : Prop :=
  ∃ (a : Fin 3 → Fin 3 → ℕ) (t : ℕ), 675 ≤ t ∧ a.Injective2 ∧
    (∀ i j, 0 < a i j) ∧ (∀ i, ∑ j, (a i j) ^ 3 = t) ∧ (∀ j, ∑ i, (a i j) ^ 3 = t)

theorem main : H1 → H2 → type_of% @MagicSquares.exists_semi_magic_square_cubes := by
  rintro ⟨hinj, _⟩ ⟨a, t, _, ha_inj, ha_pos, hrow, hcol⟩
  exact ⟨fun i j => (a i j) ^ 3, t, hinj a ha_inj,
    fun i j => ⟨a i j, ha_pos i j, rfl⟩, hrow, hcol⟩

end OMA.R_MagicSquares_exists_semi_magic_square_cubes_R1
