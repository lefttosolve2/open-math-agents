import Mathlib

/-!
# A forced win from the centre in three-dimensional tic-tac-toe

Source: https://en.wikipedia.org/wiki/Tic-tac-toe_variants
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify a strategy on the 3 by 3 by 3 board. Opening at the centre
forces a win by the first player's fourth move. Cell numbers are
base-three coordinates. A row is three distinct cells with one at
the midpoint of the other two in each coordinate.
-/

namespace OMA.S_wp_tic_tac_toe_variants

abbrev Cell := Fin 27

def centre : Cell := 13

def midpoint (a b c : Cell) : Bool :=
  decide (a.val % 3 + c.val % 3 = 2*(b.val % 3)) &&
  decide (a.val / 3 % 3 + c.val / 3 % 3 = 2*(b.val / 3 % 3)) &&
  decide (a.val / 9 + c.val / 9 = 2*(b.val / 9))

def row (a b c : Cell) : Bool :=
  (a != b && b != c && a != c) &&
    (midpoint a b c || midpoint a c b || midpoint b a c)

def rowInFour (a b c d : Cell) : Bool :=
  row a b c || row a b d || row a c d || row b c d

theorem main :
    ∀ o₁ : Cell, o₁ ≠ centre →
      ∃ x₂ : Cell, x₂ ∉ [centre,o₁] ∧
        ∀ o₂ : Cell, o₂ ∉ [centre,o₁,x₂] →
          ∃ x₃ : Cell, x₃ ∉ [centre,o₁,x₂,o₂] ∧
            (row centre x₂ x₃ = true ∨
              ∀ o₃ : Cell, o₃ ∉ [centre,o₁,x₂,o₂,x₃] →
                row o₁ o₂ o₃ = false ∧
                ∃ x₄ : Cell, x₄ ∉ [centre,o₁,x₂,o₂,x₃,o₃] ∧
                  rowInFour centre x₂ x₃ x₄ = true) := by
  sorry

end OMA.S_wp_tic_tac_toe_variants