import Mathlib

/-!
# A winning first move in 3 × 3 × ω Ordinal Chomp

Source: https://mathoverflow.net/questions/226124 (CC BY-SA 4.0)

A column of height `⊤` contains a cell at every natural-number level. A bite removes the
chosen cell and all cells above it in the coordinatewise order. Taking the origin loses
immediately, so the win and loss predicates consider only bites at other cells. The player
facing just the origin therefore loses.
-/

namespace OMA.S_mo_226124

abbrev Board := Fin 3 → Fin 3 → WithTop ℕ

def fullBoard : Board := fun _ _ => ⊤

def safeMove (h : Board) (i j : Fin 3) (k : ℕ) : Prop :=
  (k : WithTop ℕ) < h i j ∧ (i, j, k) ≠ (0, 0, 0)

def bite (h : Board) (i j : Fin 3) (k : ℕ) : Board :=
  fun i' j' => if i ≤ i' ∧ j ≤ j' then min (h i' j') (k : WithTop ℕ) else h i' j'

mutual
  /-- The player to move can leave a losing position to the opponent. -/
  inductive Win : Board → Prop
    | intro {h : Board} (i j : Fin 3) (k : ℕ) :
        safeMove h i j k → Lose (bite h i j k) → Win h

  /-- Every safe move leaves a winning position to the opponent. -/
  inductive Lose : Board → Prop
    | intro {h : Board} :
        (∀ (i j : Fin 3) (k : ℕ), safeMove h i j k → Win (bite h i j k)) → Lose h
end

theorem main :
    ∃ (i j : Fin 3) (k : ℕ), safeMove fullBoard i j k ∧ Lose (bite fullBoard i j k) := by
  sorry

end OMA.S_mo_226124
