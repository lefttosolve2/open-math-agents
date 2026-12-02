import OMAStatements.S_mo_255902
import Mathlib

open Matrix
open scoped commutatorElement

namespace OMA.X_mo_255902

private abbrev G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

private def K : Subgroup G where
  carrier := {x | x^4 = 1}
  one_mem' := by decide +kernel
  mul_mem' := by
    have h : ∀ x y : G, x^4=1 → y^4=1 → (x*y)^4=1 := by decide +kernel
    intro x y hx hy
    exact h x y hx hy
  inv_mem' := by
    have h : ∀ x : G, x^4=1 → (x⁻¹)^4=1 := by decide +kernel
    intro x hx
    exact h x hx

end OMA.X_mo_255902

open OMA.X_mo_255902 in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255902.main) := by
  intro h
  have hc : commutator G ≤ K := by
    change ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ K
    apply Subgroup.commutator_le.mpr
    have hh : ∀ x y : G, ⁅x,y⁆ ^ 4 = 1 := by decide +kernel
    exact fun x _ y _ => hh x y
  have ht : commutator G = ⊤ := h 3 1 (by decide) (by decide) (by decide)
  rw [ht] at hc
  let a : G := ⟨!![1,1;0,1], by decide +kernel⟩
  have hn : a ^ 4 ≠ 1 := by decide +kernel
  exact hn (hc (Subgroup.mem_top a))
