import OMAStatements.S_mo_336103
import Mathlib

open Pointwise

theorem OMA.upper : ∀ X : Finset (Equiv.Perm (Fin 3)), 3 < X.card → X * X * X = Finset.univ := by
  decide +kernel

theorem OMA.swaps_mem : ∀ x y : Fin 3, x ≠ y →
    Equiv.swap x y ∈ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))) := by
  decide

theorem OMA.card3 :
    ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))).card = 3 := by
  decide

theorem OMA.ne_univ :
    ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))) *
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} *
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} ≠ Finset.univ := by
  decide

theorem OMA.closure_top :
    Subgroup.closure
      ((({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))) :
        Set (Equiv.Perm (Fin 3)))) = ⊤ := by
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
  apply Subgroup.closure_mono
  rintro σ ⟨x, y, hxy, rfl⟩
  exact Finset.mem_coe.mpr (OMA.swaps_mem x y hxy)

theorem OMA.solution : type_of% @OMA.S_mo_336103.main := by
  constructor
  · intro X hX _
    exact OMA.upper X hX
  · intro t ht
    by_contra hlt
    have hlt' : t < 3 := not_le.mp hlt
    have h := ht {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2}
      (by rw [OMA.card3]; exact hlt') OMA.closure_top
    exact OMA.ne_univ h
