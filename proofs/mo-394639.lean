import OMAStatements.S_mo_394639
import Mathlib

/-!
AdjoinRoot f is a finite field when f is irreducible, and the product of all units of a
finite integral domain is -1 (Wilson's theorem for finite fields,
FiniteField.prod_univ_units_id_eq_neg_one, which accepts any Fintype instance on the units).
-/

theorem OMA.solution : type_of% @OMA.S_mo_394639.main := by
  intro p hp f hf
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Irreducible f) := ⟨hf⟩
  have : Module.Finite (ZMod p) (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p)
  have : Fintype (AdjoinRoot f)ˣ := Fintype.ofFinite _
  unfold OMA.S_mo_394639.polyWilsonProduct
  convert FiniteField.prod_univ_units_id_eq_neg_one (K := AdjoinRoot f)
