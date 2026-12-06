import OMAStatements.S_mo_394639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394639.main := by
  intro p hp f hf
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Irreducible f) := ⟨hf⟩
  haveI : Module.Finite (ZMod p) (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  haveI : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p)
  letI : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  classical
  unfold OMA.S_mo_394639.polyWilsonProduct
  convert FiniteField.prod_univ_units_id_eq_neg_one (K := AdjoinRoot f)
