import OMAStatements.S_mo_472679

open OMA.S_mo_472679

theorem OMA.solution : type_of% @OMA.S_mo_472679.main := by
  intro G _ _ n ρ H
  classical
  constructor
  · intro h
    obtain ⟨r, b⟩ := H.basisOfPid (Pi.basisFun ℤ (Fin n))
    have hdim : r ≤ n := by
      have hr := H.finrank_le
      simpa [b.equivFun.finrank_eq, Module.finrank_pi] using hr
    let e : IntegralLattice r ≃ₗ[ℤ] H := b.equivFun.symm
    let A : IntegralLattice r →ₗ[ℤ] IntegralLattice n := H.subtype.comp e.toLinearMap
    have hA : Function.Injective A := Subtype.val_injective.comp e.injective
    have hAH : LinearMap.range A = H := by
      apply Submodule.ext
      intro x
      constructor
      · rintro ⟨y, rfl⟩
        exact (e y).property
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
    refine ⟨r, hdim, A, hA, hAH, fun g => ?_⟩
    let U : H →ₗ[ℤ] H :=
      ((ρ g).toLinearMap.comp H.subtype).codRestrict H (fun x => h g x x.property)
    let B : IntegralLattice r →ₗ[ℤ] IntegralLattice r :=
      e.symm.toLinearMap.comp (U.comp e.toLinearMap)
    have hB : (ρ g).toLinearMap.comp A = A.comp B := by
      apply LinearMap.ext
      intro x
      change (U (e x)).val = (e (e.symm (U (e x)))).val
      rw [e.apply_symm_apply]
    refine ⟨B, hB, fun C hC => ?_⟩
    apply LinearMap.ext
    intro x
    apply hA
    exact LinearMap.congr_fun (hC.symm.trans hB) x
  · rintro ⟨r, _, A, _, hA, hB⟩ g x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp (hA.symm ▸ hx)
    obtain ⟨B, hB, _⟩ := hB g
    rw [← hA]
    exact LinearMap.mem_range.mpr ⟨B y, (LinearMap.congr_fun hB y).symm⟩
