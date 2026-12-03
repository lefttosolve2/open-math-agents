import OMAStatements.S_mo_328425

namespace OMA.P_mo_328425

theorem solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hsurj
  constructor
  · intro x y hxy
    refine QuotientGroup.induction_on x (fun a => QuotientGroup.induction_on y fun b hab => ?_) hxy
    simp only [QuotientGroup.map_mk] at hab
    rw [QuotientGroup.eq] at hab ⊢
    have hmem : f (a⁻¹ * b) ∈ L := by
      rwa [map_mul, map_inv]
    change a⁻¹ * b ∈ K
    rw [h]
    exact hmem
  · intro q
    obtain ⟨a, ha⟩ := hsurj q
    refine ⟨QuotientGroup.mk a, ?_⟩
    simpa [QuotientGroup.map_mk] using ha

end OMA.P_mo_328425

theorem OMA.solution : type_of% @OMA.S_mo_328425.main :=
  OMA.P_mo_328425.solution
