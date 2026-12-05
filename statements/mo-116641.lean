import Mathlib

/-!
# Minimal square tilings of rectangles contain tiled sub-rectangles

Source: https://mathoverflow.net/questions/116641
Credit: @petepp2

Tile an `m × n` rectangle with the least possible number of axis-parallel squares with integer
sides. If the rectangle is not itself a square, does every such minimal tiling contain a proper
sub-rectangle exactly tiled by at least two of its squares? (The answer to the source's other
sub-question, uniqueness of minimal tilings, is negative; this sub-question is open.)

A square is a triple `(x, y, s)`, `s ≥ 1`, covering the unit cells `[x, x+s) × [y, y+s)`. A tiling
of `m × n` covers every cell of `[0, m) × [0, n)` exactly once and stays inside. We state the
positive answer.
-/

namespace OMA.S_mo_116641

/-- The cell `c` lies in the square `q = (x, y, s)`. -/
def InSq (q : ℕ × ℕ × ℕ) (c : ℕ × ℕ) : Prop :=
  q.1 ≤ c.1 ∧ c.1 < q.1 + q.2.2 ∧ q.2.1 ≤ c.2 ∧ c.2 < q.2.1 + q.2.2

/-- `T` tiles the rectangle `[a, a+p) × [b, b+q)` exactly. -/
def Tiles (T : Finset (ℕ × ℕ × ℕ)) (a b p q : ℕ) : Prop :=
  (∀ t ∈ T, 1 ≤ t.2.2) ∧
  (∀ t ∈ T, ∀ c, InSq t c → a ≤ c.1 ∧ c.1 < a + p ∧ b ≤ c.2 ∧ c.2 < b + q) ∧
  ∀ c : ℕ × ℕ, a ≤ c.1 → c.1 < a + p → b ≤ c.2 → c.2 < b + q → ∃! t, t ∈ T ∧ InSq t c

/-- MathOverflow 116641: minimal square tilings of non-square rectangles contain a proper tiled
sub-rectangle. -/
theorem main : ∀ (m n : ℕ) (T : Finset (ℕ × ℕ × ℕ)), 1 ≤ m → 1 ≤ n → m ≠ n → Tiles T 0 0 m n →
    (∀ T' : Finset (ℕ × ℕ × ℕ), Tiles T' 0 0 m n → T.card ≤ T'.card) →
    ∃ S ⊆ T, 2 ≤ S.card ∧ ∃ a b p q : ℕ, Tiles S a b p q ∧ (p, q) ≠ (m, n) := by
  sorry

end OMA.S_mo_116641
