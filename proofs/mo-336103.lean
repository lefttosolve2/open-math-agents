import OMAStatements.S_mo_336103
import Mathlib

namespace OMA.P_mo_336103
open Equiv
open scoped Pointwise

def X0 : Finset (Perm (Fin 3)) := {swap 0 1, swap 0 2, swap 1 2}

theorem big : ∀ X : Finset (Perm (Fin 3)), 3 < X.card → X * X * X = Finset.univ := by
  decide +kernel

theorem X0_card : X0.card = 3 := by decide +kernel

theorem X0_cube : X0 * X0 * X0 ≠ Finset.univ := by decide +kernel

theorem X0_mem : ∀ σ : Perm (Fin 3), σ ∈ X0 ↔ ∃ x y : Fin 3, x ≠ y ∧ σ = swap x y := by
  decide +kernel

theorem X0_closure : Subgroup.closure (X0 : Set (Perm (Fin 3))) = ⊤ := by
  have : (X0 : Set (Perm (Fin 3))) = {σ | σ.IsSwap} := by
    ext σ
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, Perm.IsSwap]
    exact X0_mem σ
  rw [this]
  exact Perm.closure_isSwap

end OMA.P_mo_336103

open scoped Pointwise in
open OMA.P_mo_336103 in
theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  refine ⟨fun X hX _ => big X hX, ?_⟩
  intro t ht
  by_contra h
  push Not at h
  have := ht X0 (by rw [X0_card]; omega) X0_closure
  exact X0_cube this
