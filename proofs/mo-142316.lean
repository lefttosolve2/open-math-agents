import OMAStatements.S_mo_142316
import Mathlib

namespace OMA.Aux142316

theorem aux (k : ℕ) (hk : 2 ≤ k) :
    Even (Nat.card {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T}) := by
  classical
  let σ : Fin k × Fin k ≃ Fin k × Fin k := Equiv.prodComm _ _
  have hmono : ∀ T : Fin k × Fin k ≃ Fin (k * k), Monotone T → Monotone (σ.trans T) := by
    intro T hT x y hxy
    exact hT ⟨hxy.2, hxy.1⟩
  let f : {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T} →
      {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T} := fun T => ⟨σ.trans T.1, hmono _ T.2⟩
  have hf : Function.Involutive f := by
    intro T; apply Subtype.ext; ext x; simp [f, σ]
  have hfix : ∀ T, f T ≠ T := by
    intro T h
    have h0 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have := congrArg (fun S => S.1 ((⟨0, by omega⟩ : Fin k), (⟨1, by omega⟩ : Fin k))) h
    simp only [f, σ, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap] at this
    have := T.1.injective this
    simp [Prod.ext_iff, Fin.ext_iff] at this
  have : Finite {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T} := inferInstance
  have := Fintype.ofFinite {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T}
  let e : Function.End {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T} := f
  have h2 : e ^ 2 ^ 1 = 1 := by
    funext x; simp [e, pow_succ, hf x]; exact hf x
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm := Nat.card_eq_fintype_card (α := {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T}) ▸
    Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) h2
  have hz : Fintype.card (Function.fixedPoints e) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨x, hx⟩ => hfix x hx⟩
  rw [hz] at hm
  exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp hm)
end OMA.Aux142316

theorem OMA.solution : type_of% @OMA.S_mo_142316.main := fun k hk => OMA.Aux142316.aux k hk
