import OMAStatements.S_mo_180789

/-!
# Proof for MathOverflow 180789

Proves `OMA.S_mo_180789.main`: for a quasi-compact, locally of finite type morphism of schemes
`f : X ⟶ Y`, `f` is a closed immersion if and only if post-composition with `f` is injective on all
`T`-points (i.e. `Mono f`) and `f` satisfies `ValuativeCriterion.Existence f`.

Both directions combine `IsClosedImmersion.eq_proper_inf_monomorphisms` (`IsClosedImmersion` equals
`IsProper ⊓ monomorphisms Scheme`), `UniversallyClosed.eq_valuativeCriterion`, and
`IsSeparated.isSeparated_of_mono`.
-/

namespace OMA.P_mo_180789

open CategoryTheory AlgebraicGeometry OMA.S_mo_180789

theorem solution_main : type_of% @OMA.S_mo_180789.main := by
  intro X Y f _ _
  constructor
  · intro hci
    have hci' : @IsClosedImmersion X Y f := hci
    rw [IsClosedImmersion.eq_proper_inf_monomorphisms] at hci'
    have : IsProper f := hci'.1
    have : Mono f := hci'.2
    have huniv : @UniversallyClosed X Y f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at huniv
    exact ⟨fun T g₁ g₂ h => (cancel_mono f).mp h, huniv.1⟩
  · rintro ⟨hinj, hex⟩
    have : Mono f := ⟨fun {T} g₁ g₂ h => hinj T h⟩
    have : IsSeparated f := inferInstance
    have : UniversallyClosed f := by
      rw [UniversallyClosed.eq_valuativeCriterion]
      exact ⟨hex, inferInstance⟩
    have : IsProper f := ⟨⟩
    rw [IsClosedImmersion.eq_proper_inf_monomorphisms]
    exact ⟨inferInstance, inferInstance⟩

end OMA.P_mo_180789

theorem OMA.solution : type_of% @OMA.S_mo_180789.main :=
  OMA.P_mo_180789.solution_main
