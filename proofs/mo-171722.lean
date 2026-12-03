import OMAStatements.S_mo_171722

open MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_171722.main := by
  refine ⟨fun G X _ _ _ _ _ _ _ x => ?_, fun M X _ _ _ _ _ _ _ x => ?_⟩
  · let e : G ⧸ stabilizer G x ≃ orbit G x := (orbitEquivQuotientStabilizer G x).symm
    have he : ∀ g : G, e (QuotientGroup.mk g) = ⟨g • x, mem_orbit x g⟩ := fun g =>
      Subtype.ext (orbitEquivQuotientStabilizer_symm_apply G x g)
    have hc : Continuous e := by
      refine (isQuotientMap_quot_mk).continuous_iff.mpr ?_
      exact ((continuous_id.smul continuous_const).subtype_mk _).congr (fun g => (he g).symm)
    refine ⟨hc.homeoOfEquivCompactToT2, fun g => ?_⟩
    show ((e (QuotientGroup.mk g) : orbit G x) : X) = g • x
    rw [he]
  · let f : M → X := fun m => m • x
    let e : Quotient (Setoid.ker f) ≃ Set.range f := Setoid.quotientKerEquivRange f
    have he : ∀ m : M, e (@Quotient.mk' M (Setoid.ker f) m) = ⟨f m, m, rfl⟩ := fun m => rfl
    have hc : Continuous e := by
      refine (isQuotientMap_quot_mk).continuous_iff.mpr ?_
      exact ((continuous_id.smul continuous_const).subtype_mk _).congr (fun m => (he m).symm)
    refine ⟨hc.homeoOfEquivCompactToT2, fun m => ?_⟩
    show ((e (@Quotient.mk' M (Setoid.ker f) m) : Set.range f) : X) = m • x
    rw [he]
