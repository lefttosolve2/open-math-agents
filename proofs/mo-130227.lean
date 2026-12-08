import OMAStatements.S_mo_130227
import Mathlib

def X : Finset (Fin 3 → ZMod 3) :=
  {![1, 2, 1], ![2, 1, 1], ![1, 0, 1], ![1, 1, 0], ![0, 1, 0], ![1, 2, 0], ![1, 1, 2],
    ![1, 0, 0], ![0, 1, 2], ![1, 0, 2], ![0, 0, 1], ![1, 1, 1], ![0, 1, 1]}

theorem OMA.solution : type_of% @OMA.S_mo_130227.main := fun h => by
  obtain ⟨a, b, ha, k⟩ := h 3 (by norm_num) 0 X (by exact_mod_cast (by decide : (0 : Fin 3 → ZMod 3) ∉ X))
    fun v hv => by exact_mod_cast (by revert v; decide : ∀ v : Fin 3 → ZMod 3, v ≠ 0 → ((0 + v) ∈ X ↔ (0 - v) ∉ X)) v hv
  obtain ⟨x, hx, n⟩ : ∃ x : Fin 3 → ZMod 3, (∑ i, a i * x i) = b ∧ x ∉ X := by
    revert a; revert b; decide
  exact n (by exact_mod_cast k x hx)
