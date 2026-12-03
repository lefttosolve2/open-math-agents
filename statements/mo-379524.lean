import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Perm.Basic

/-!
# What is the combinatorial rule from the array of integers to the semistandard Young tableau?

Source: https://mathoverflow.net/questions/379524

The question asks for one rule that recovers each of the nine specified semistandard
Young tableaux from its corresponding array. The inputs are the nine cyclic shifts
of the first array, using labels 1 through 9. The rule takes the array as input.
The statement checks the exact target, the semistandard conditions for a four-row
and three-column tableau, and preservation of content.
-/

namespace OMA.S_mo_379524

abbrev Grid := List (List ℕ)

/-- Shift the labels cyclically in the alphabet from 1 to 9. -/
def shiftEntries (steps : ℕ) (grid : Grid) : Grid :=
  grid.map fun row => row.map fun entry => (entry + 8 + steps) % 9 + 1

/-- The input at index zero is the post's first array. -/
def listedArray (i : Fin 9) : Grid :=
  shiftEntries i.val [[9, 1, 2], [2, 3, 4], [4, 5, 7], [6, 8, 9]]

/-- The nine target tableaux in the order given in the post. -/
def listedTableau : Fin 9 → Grid :=
  ![
    [[1, 2, 4], [2, 3, 7], [4, 5, 8], [6, 9, 9]],
    [[1, 1, 3], [2, 4, 5], [3, 6, 8], [5, 7, 9]],
    [[1, 2, 4], [2, 3, 6], [4, 5, 7], [6, 8, 9]],
    [[1, 3, 5], [2, 4, 7], [3, 6, 8], [5, 7, 9]],
    [[1, 2, 4], [3, 5, 6], [4, 7, 8], [6, 8, 9]],
    [[1, 3, 5], [2, 4, 7], [5, 6, 8], [7, 9, 9]],
    [[1, 1, 4], [2, 5, 6], [3, 7, 8], [6, 8, 9]],
    [[1, 2, 5], [2, 3, 7], [4, 6, 8], [7, 9, 9]],
    [[1, 1, 3], [2, 4, 6], [3, 7, 8], [5, 8, 9]]]

/-- A rectangle of shape `(3, 3, 3, 3)` with weak rows and strict columns. -/
def IsSemistandard (grid : Grid) : Prop :=
  grid.map List.length = [3, 3, 3, 3] ∧
    (∀ i : Fin 4, (grid.getD i.val []).Pairwise (· ≤ ·)) ∧
    (∀ j : Fin 3, (grid.map fun row => row.getD j.val 0).Pairwise (· < ·)) ∧
    (∀ (i : Fin 4) (j : Fin 3),
      1 ≤ (grid.getD i.val []).getD j.val 0 ∧ (grid.getD i.val []).getD j.val 0 ≤ 9)

/-- A single array rule gives all nine specified tableaux and preserves their contents. -/
theorem main :
    ∃ rule : Grid → Grid, ∀ i : Fin 9,
      rule (listedArray i) = listedTableau i ∧
      IsSemistandard (rule (listedArray i)) ∧
      (rule (listedArray i)).flatten.Perm (listedArray i).flatten := by sorry

end OMA.S_mo_379524
