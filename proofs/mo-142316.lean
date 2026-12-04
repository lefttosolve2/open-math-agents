import OMAStatements.S_mo_142316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_142316.main := by
  intro k hk
  classical
  let S := {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T}
  let τ : Function.End S := fun T =>
    ⟨(Equiv.prodComm _ _).trans T.1, fun x y h => T.2 ⟨h.2, h.1⟩⟩
  have hτ : τ ^ 2 ^ 1 = 1 := by
    funext T
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := τ) hτ
  have hfix : Fintype.card (Function.fixedPoints τ) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨T, hT⟩ => ?_⟩
    have hT' : τ T = T := hT
    let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    have h1 := congrArg (fun U : S => U.1 (a, b)) hT'
    simp only [τ, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk] at h1
    have h2 := T.1.injective h1
    have := congrArg Prod.fst h2
    simp [a, b, Fin.ext_iff] at this
  rw [hfix] at hmod
  rw [Nat.card_eq_fintype_card, Nat.even_iff]
  exact hmod
