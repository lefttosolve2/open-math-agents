import OMAStatements.S_mo_456047

open OMA.S_mo_456047

namespace OMA.P_mo_456047

open CategoryTheory CategoryTheory.Limits

universe u

theorem aux : ¬ (∀ (κ : Cardinal.{u}),
      HasLimits (LindelofHausdorff κ)ᵒᵖ ∧
        HasColimits (LindelofHausdorff κ)ᵒᵖ ∧
          IsLocallyPresentable (LindelofHausdorff κ)ᵒᵖ) := by
  intro h
  obtain ⟨hl, -, -⟩ := h 0
  have X : LindelofHausdorff (0 : Cardinal.{u}) :=
    (limit (Functor.empty.{u} (LindelofHausdorff (0 : Cardinal.{u}))ᵒᵖ)).unop
  obtain ⟨s, hs, -⟩ := X.property.1 (ι := PUnit.{u+1}) (fun _ => Set.univ)
    (fun _ => isOpen_univ) (fun x _ => Set.mem_iUnion.2 ⟨PUnit.unit, trivial⟩)
  exact (not_lt_of_ge zero_le) hs

end OMA.P_mo_456047

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456047.main) :=
  OMA.P_mo_456047.aux
