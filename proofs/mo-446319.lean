import OMAStatements.S_mo_446319
import Mathlib

-- Problem: mo-446319
-- Upstream: https://mathoverflow.net/questions/446319
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux446319

-- elements: 0 = x, 1 = a, 2 = b, 3 = y, 4 = d, 5 = t
def leB : Fin 6 → Fin 6 → Bool
  | 0, _ => true
  | 1, 1 => true | 1, 3 => true | 1, 4 => true | 1, 5 => true
  | 2, 2 => true | 2, 3 => true | 2, 4 => true | 2, 5 => true
  | 3, 3 => true | 3, 5 => true
  | 4, 4 => true | 4, 5 => true
  | 5, 5 => true
  | _, _ => false

lemma leB_refl : ∀ a, leB a a = true := by decide
lemma leB_trans : ∀ a b c, leB a b = true → leB b c = true → leB a c = true := by decide
lemma leB_antisymm : ∀ a b, leB a b = true → leB b a = true → a = b := by decide

@[reducible] def po : PartialOrder (Fin 6) where
  le a b := leB a b = true
  lt a b := leB a b = true ∧ ¬ leB b a = true
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl := leB_refl
  le_trans := leB_trans
  le_antisymm := leB_antisymm

def D6 : Set (Fin 6) := {p | p = 4 ∨ p = 5}

def L6 : Fin 6 → Fin 6
  | 3 => 5
  | 5 => 5
  | _ => 4

lemma part1 : ∀ x : Fin 6, (L6 x = 4 ∨ L6 x = 5) ∧ leB x (L6 x) = true ∧
    ∀ d : Fin 6, (d = 4 ∨ d = 5) → leB x d = true → leB (L6 x) d = true := by decide

lemma part2 : leB 0 3 = true ∧ ¬ ∃ z : Fin 6, leB 0 z = true ∧ leB z 3 = true ∧ L6 0 = L6 z ∧
    ∀ u v : Fin 6, leB u v = true → L6 u = L6 v → leB u z = true → leB v 3 = true →
      leB v z = true := by decide

end OMA.Aux446319

open OMA.Aux446319 in
theorem OMA.solution : type_of% @OMA.S_mo_446319.main := by
  refine ⟨Fin 6, po, D6, L6, part1, 0, 3, part2⟩
