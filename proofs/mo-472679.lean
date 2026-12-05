import OMAStatements.S_mo_472679

open OMA.S_mo_472679

theorem OMA.solution : type_of% @OMA.S_mo_472679.main := by
  intro G _ _ n ρ H
  constructor
  · intro invariant
    let r := Module.finrank ℤ H
    let e : IntegralLattice r ≃ₗ[ℤ] H := (Module.finBasis ℤ H).equivFun.symm
    let A : IntegralLattice r →ₗ[ℤ] IntegralLattice n := H.subtype.comp e.toLinearMap
    have hinj : Function.Injective A := Subtype.val_injective.comp e.injective
    have hr : r ≤ n := by simpa [r, IntegralLattice] using H.finrank_le
    refine ⟨r, hr, A, hinj, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (e y).property
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, by change (e (e.symm ⟨x, hx⟩)).val = x; simp⟩
    · intro g
      let f : H →ₗ[ℤ] H := ((ρ g).toLinearMap.comp H.subtype).codRestrict H
        (fun x => invariant g x x.property)
      let B := e.symm.toLinearMap.comp (f.comp e.toLinearMap)
      refine ⟨B, ?_, ?_⟩
      · apply LinearMap.ext
        intro x
        change ρ g (e x).val = (e (e.symm (f (e x)))).val
        rw [e.apply_symm_apply]
        rfl
      · intro C hC
        apply LinearMap.ext
        intro x
        apply hinj
        have hx := LinearMap.congr_fun hC x
        change ρ g (A x) = A (C x) at hx
        change A (C x) = (e (e.symm (f (e x)))).val
        rw [e.apply_symm_apply]
        exact hx.symm
  · rintro ⟨r, hr, A, hA, rfl, B⟩ g x ⟨y, rfl⟩
    obtain ⟨b, hb, _⟩ := B g
    exact ⟨b y, (LinearMap.congr_fun hb y).symm⟩
