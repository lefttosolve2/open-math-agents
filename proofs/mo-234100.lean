import OMAStatements.S_mo_234100
open OMA.S_mo_234100
namespace OMAAux_S_mo_234100

theorem main_aux : ∀ p : ℕ, 1 < p →
    (∀ B : ℕ, B < p → ¬ ∃ a : ℕ, 1 ≤ a ∧ a ≤ B ∧ (a : ZMod p) = 0) ∧
    (p : ZMod p) = 0 ∧ (1 : ZMod p) ≠ 0  := by
  intro p hp
  refine ⟨fun B hB ⟨a, h1, h2, h3⟩ => ?_, ZMod.natCast_self p, ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd h1 h3
    omega
  · have : Fact (1 < p) := ⟨hp⟩
    exact one_ne_zero
end OMAAux_S_mo_234100

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by exact @OMAAux_S_mo_234100.main_aux
