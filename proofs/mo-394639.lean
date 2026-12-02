import OMAStatements.S_mo_394639
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_394639.main := by
  intro p hp f hf
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Irreducible f) := ⟨hf⟩
  letI : Module.Finite (ZMod p) (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  letI : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p)
  letI : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  classical
  unfold OMA.S_mo_394639.polyWilsonProduct
  exact FiniteField.prod_univ_units_id_eq_neg_one
