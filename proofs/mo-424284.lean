import OMAStatements.S_mo_424284
import Mathlib

open OMA.S_mo_424284


theorem OMA.solution : type_of% @OMA.S_mo_424284.main := by
  intro f
  have : ∀ m : ZMod 3, ∑ n : ZMod 3, f (m + n) = ∑ n : ZMod 3, f n :=
    fun m => Equiv.sum_comp (Equiv.addLeft m) f
  simp_rw [← Finset.mul_sum, this, ← Finset.sum_mul, sq]
