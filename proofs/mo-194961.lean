import OMAStatements.S_mo_194961
import Mathlib

/-!
# Proof of MO 194961: Exact solution count of X₀ = 0 over F₂²

Evaluating at the second coordinate gives a bijection `{x : Fin 2 → ZMod 2 // x 0 = 0} ≃ ZMod 2`,
so the cardinality equals `Fintype.card (ZMod 2) = 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194961.main := by
  let e : {x : Fin 2 → ZMod 2 // x 0 = 0} ≃ ZMod 2 :=
    { toFun := fun x => x.1 1
      invFun := fun y => ⟨![0, y], rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        ext i
        fin_cases i
        · exact hx.symm
        · rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, ZMod.card]
