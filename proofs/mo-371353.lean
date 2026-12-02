import OMAStatements.S_mo_371353
import Mathlib

namespace OMA.Aux371353
open OMA.S_mo_371353

theorem m_xy : ∀ v : Fin 3 → ZMod 2, v ∈ Submodule.span (ZMod 2) {x, y} ↔ v 2 = 0 := by
  intro v; rw [Submodule.mem_span_pair]; revert v; decide

theorem m_xz : ∀ v : Fin 3 → ZMod 2, v ∈ Submodule.span (ZMod 2) {x, z} ↔ v 1 = 0 := by
  intro v; rw [Submodule.mem_span_pair]; revert v; decide

theorem m_yz : ∀ v : Fin 3 → ZMod 2, v ∈ Submodule.span (ZMod 2) {y, z} ↔ v 0 = 0 := by
  intro v; rw [Submodule.mem_span_pair]; revert v; decide

theorem m_xyz : ∀ v : Fin 3 → ZMod 2,
    v ∈ Submodule.span (ZMod 2) {x + y + z} ↔ (v 0 = v 1 ∧ v 1 = v 2) := by
  intro v; rw [Submodule.mem_span_singleton]; revert v; decide

theorem m_yz' : ∀ v : Fin 3 → ZMod 2,
    v ∈ Submodule.span (ZMod 2) {y + z} ↔ (v 0 = 0 ∧ v 1 = v 2) := by
  intro v; rw [Submodule.mem_span_singleton]; revert v; decide

theorem cover_of (W : Fin 4 → Submodule (ZMod 2) (Fin 3 → ZMod 2))
    (P : Fin 4 → (Fin 3 → ZMod 2) → Prop)
    (hW : ∀ i v, v ∈ W i ↔ P i v) (h1 : ∀ i, ∃ v, ¬ P i v) (h2 : ∀ v, ∃ i, P i v)
    (h3 : ∀ i, ∃ v, P i v ∧ ∀ j, j ≠ i → ¬ P j v) (h4 : ∀ v, (∀ i, P i v) → v = 0) :
    IsIrredundantCover W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i h
    obtain ⟨v, hv⟩ := h1 i
    apply hv
    rw [← hW, h]
    exact Submodule.mem_top
  · intro v
    obtain ⟨i, hi⟩ := h2 v
    exact ⟨i, (hW i v).mpr hi⟩
  · intro i
    obtain ⟨v, hv, hj⟩ := h3 i
    exact ⟨v, (hW i v).mpr hv, fun j hji h => hj j hji ((hW j v).mp h)⟩
  · rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Submodule.mem_iInf] at hv
    exact h4 v (fun i => (hW i v).mp (hv i))

end OMA.Aux371353

open OMA.S_mo_371353 OMA.Aux371353 in
theorem OMA.solution : type_of% @OMA.S_mo_371353.main := by
  constructor
  · apply cover_of _ (fun i v => (i = 0 ∧ v 2 = 0) ∨ (i = 1 ∧ v 1 = 0) ∨ (i = 2 ∧ v 0 = 0) ∨
      (i = 3 ∧ v 0 = v 1 ∧ v 1 = v 2))
    · intro i v
      fin_cases i <;> simp [m_xy, m_xz, m_yz, m_xyz]
    · decide
    · decide
    · decide
    · decide
  · apply cover_of _ (fun i v => (i = 0 ∧ v 2 = 0) ∨ (i = 1 ∧ v 1 = 0) ∨
      (i = 2 ∧ v 0 = 0 ∧ v 1 = v 2) ∨ (i = 3 ∧ v 0 = v 1 ∧ v 1 = v 2))
    · intro i v
      fin_cases i <;> simp [m_xy, m_xz, m_yz', m_xyz]
    · decide
    · decide
    · decide
    · decide
