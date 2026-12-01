import OMAStatements.S_mo_334729
import Mathlib

set_option maxRecDepth 20000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334729.main) := by
  intro h
  have h1 := h (ZMod 2) 1
  have hL : Nat.card {p : Matrix (Fin 1) (Fin 1) (ZMod 2) × Matrix (Fin 1) (Fin 1) (ZMod 2) //
      p.1 * p.2 = 0} = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have h2 := hL.symm.trans h1
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ, OMA.S_mo_334729.qbinom,
    OMA.S_mo_334729.glOrder, Nat.card_zmod] at h2
