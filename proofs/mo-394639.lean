import OMAStatements.S_mo_394639
import Mathlib

-- Wilson's theorem for finite fields: the product of all nonzero residue classes is minus one.

open Polynomial

namespace OMA.P_mo_394639

theorem main :
    ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f),
      OMA.S_mo_394639.polyWilsonProduct p hp f hf = -1 := by
  intro p hp f hf
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (Irreducible f) := ⟨hf⟩
  letI : Module.Finite (ZMod p) (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  letI : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p)
  letI : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  have h := FiniteField.prod_univ_units_id_eq_neg_one (K := AdjoinRoot f)
  simp only [OMA.S_mo_394639.polyWilsonProduct]
  exact h

end OMA.P_mo_394639

theorem OMA.solution : type_of% @OMA.S_mo_394639.main := OMA.P_mo_394639.main
