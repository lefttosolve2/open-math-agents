import OMAStatements.S_mo_157564
import Mathlib

/-!
An absolutely convergent series is summable, and sums are invariant under a bijection of the index set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_157564.main :=
  fun a σ h => ⟨(Equiv.summable_iff σ).2 h.of_norm, Equiv.tsum_eq σ a⟩
