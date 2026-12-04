import OMAStatements.S_mo_375795
import Mathlib

open OMA.S_mo_375795

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  have key1 : ∀ a b c : Bool, 2 ≤ a.toNat + b.toNat + c.toNat ↔
      ((a || b) = true ∧ (a || c) = true ∧ (b || c) = true) := by decide
  have key2 : ∀ a b c : Bool, a.toNat + b.toNat + c.toNat ≤ 1 ↔
      ((!a || !b) = true ∧ (!a || !c) = true ∧ (!b || !c) = true) := by decide
  constructor
  · rintro ⟨b, h1, h2⟩
    exact ⟨b, fun t ht => (key1 _ _ _).mp (h1 t ht), fun t ht => (key2 _ _ _).mp (h2 t ht)⟩
  · rintro ⟨b, h1, h2⟩
    exact ⟨b, fun t ht => (key1 _ _ _).mpr (h1 t ht), fun t ht => (key2 _ _ _).mpr (h2 t ht)⟩
