import OMAStatements.S_mo_142316
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Perm

-- Transposing a tableau, T ↦ T ∘ swap, is an involution on the standard square tableaux with
-- no fixed point (it would give T (1, 0) = T (0, 1)), so their number is even.

namespace OMA.P142316

theorem even_count (k : ℕ) (hk : 2 ≤ k) :
    Even (Nat.card {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T}) := by
  classical
  set α := {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T}
  let f : Function.End α := fun T =>
    ⟨(Equiv.prodComm (Fin k) (Fin k)).trans T.1,
      fun a b h => T.2 (Prod.swap_le_swap.2 h)⟩
  have hf : f ^ 2 ^ 1 = 1 := by
    funext T
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  have hfix : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨T, hT⟩ => ?_⟩
    have h := congrArg (fun S : α => S.1 (⟨0, by omega⟩, ⟨1, by omega⟩)) hT
    simp only [f, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] at h
    have := T.1.injective h
    simp [Prod.ext_iff, Fin.ext_iff] at this
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf
  rw [hfix] at hmod
  rw [Nat.card_eq_fintype_card, Nat.even_iff]
  exact hmod

end OMA.P142316

theorem OMA.solution : type_of% @OMA.S_mo_142316.main := OMA.P142316.even_count
