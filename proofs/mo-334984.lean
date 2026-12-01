import OMAStatements.S_mo_334984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334984.main := by
  intro F _ _ E _ A _ _ _ κ n hn hdim f g
  letI : Module.Finite F κ := Module.finite_of_finrank_pos (by rw [hdim]; omega)
  constructor
  · change A.valuation (↑(f - g) : E.FunctionField) < 1 ↔ _
    rw [← A.valuation_lt_one_iff, ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  · constructor
    · intro h σ
      rw [h]
    · intro h
      let σ : κ →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
      exact σ.injective (h σ)