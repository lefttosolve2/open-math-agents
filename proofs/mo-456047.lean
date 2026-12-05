import OMAStatements.S_mo_456047
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe v

private theorem no_limits_zero
    (h : HasLimits (OMA.S_mo_456047.LindelofHausdorff (0 : Cardinal.{v}))ᵒᵖ) : False := by
  haveI := h
  have X : (OMA.S_mo_456047.LindelofHausdorff (0 : Cardinal.{v}))ᵒᵖ := ⊤_ _
  have hL : OMA.S_mo_456047.IsCardinalLindelof (0 : Cardinal.{v}) X.unop.obj :=
    X.unop.property.1
  unfold OMA.S_mo_456047.IsCardinalLindelof at hL
  obtain ⟨s, hs, -⟩ := hL (ι := PUnit.{v+1}) (fun _ => Set.univ) (fun _ => isOpen_univ)
    (fun _ _ => Set.mem_iUnion.2 ⟨PUnit.unit, trivial⟩)
  exact not_lt_of_ge bot_le hs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456047.main) := by
  intro h
  exact no_limits_zero (h 0).1
