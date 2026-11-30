import OMAStatements.S_mo_336103
import Mathlib

open Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  constructor
  · have key : ∀ X : Finset (Equiv.Perm (Fin 3)), 3 < X.card → X * X * X = Finset.univ := by
      decide +kernel
    intro X hX _
    exact key X hX
  · intro t ht
    by_contra hlt
    have hlt : t < 3 := not_le.mp hlt
    let X : Finset (Equiv.Perm (Fin 3)) :=
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}
    have hcard : X.card = 3 := by decide +kernel
    have hcl : Subgroup.closure (X : Set (Equiv.Perm (Fin 3))) = ⊤ := by
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
      apply Subgroup.closure_mono
      rintro σ ⟨x, y, hxy, rfl⟩
      simp only [X, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;> decide
    have h := ht X (by omega) hcl
    have hne : X * X * X ≠ Finset.univ := by decide +kernel
    exact hne h
