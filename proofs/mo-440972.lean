import OMAStatements.S_mo_440972
import Mathlib

namespace OMA.S_mo_440972
open OMA.S_mo_440972

theorem aux : ∀ n : Fin 300,
    ((¬ ∃ a ∈ Finset.range (n.val + 1), IsPal a ∧ IsPal (n.val - a)) ↔
      n.val ∈ ({21, 32, 43, 54, 65, 76, 87, 98, 201} : Finset ℕ)) := by decide +kernel

end OMA.S_mo_440972

open OMA.S_mo_440972 in
theorem OMA.solution : type_of% @OMA.S_mo_440972.main := by
  intro n hn
  have h := OMA.S_mo_440972.aux ⟨n, hn⟩
  have e : (∃ a b : ℕ, IsPal a ∧ IsPal b ∧ a + b = n) ↔
      ∃ a ∈ Finset.range (n + 1), IsPal a ∧ IsPal (n - a) := by
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      refine ⟨a, Finset.mem_range.2 (by omega), ha, ?_⟩
      have : n - a = b := by omega
      rw [this]; exact hb
    · rintro ⟨a, ha', ha, hb⟩
      have := Finset.mem_range.1 ha'
      exact ⟨a, n - a, ha, hb, by omega⟩
  rw [e]
  exact h
