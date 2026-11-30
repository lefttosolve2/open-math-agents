import OMAStatements.S_oeis_a351819
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351819.main) := by
  intro h
  have hpos : 0 < OMA.S_oeis_a351819.subparts 2 1 := by decide
  have hmod := (h.2 1 2 le_rfl (by decide)).mp hpos
  revert hmod
  decide
