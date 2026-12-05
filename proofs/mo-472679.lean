import OMAStatements.S_mo_472679

theorem OMA.solution : type_of% @OMA.S_mo_472679.main := by
  intro G _ _ n ρ H
  constructor
  · intro hinv
    let r : ℕ := Module.finrank ℤ H
    have hr : r ≤ n := by
      calc r = Module.finrank ℤ H := rfl
        _ ≤ Module.finrank ℤ (OMA.S_mo_472679.IntegralLattice n) := Submodule.finrank_le H
        _ = n := Module.finrank_fin_fun ℤ
    let b : Module.Basis (Fin r) ℤ H := Module.finBasis ℤ H
    let e : OMA.S_mo_472679.IntegralLattice r ≃ₗ[ℤ] H := b.equivFun.symm
    let A : OMA.S_mo_472679.IntegralLattice r →ₗ[ℤ] OMA.S_mo_472679.IntegralLattice n :=
      H.subtype.comp e.toLinearMap
    have hAinj : Function.Injective A := H.injective_subtype.comp e.injective
    have hArange : LinearMap.range A = H := by
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.surjective, Submodule.map_top,
        Submodule.range_subtype]
    refine ⟨r, hr, A, hAinj, hArange, ?_⟩
    intro g
    let Tg : H →ₗ[ℤ] H :=
      { toFun := fun x => ⟨ρ g x.1, hinv g x.1 x.2⟩
        map_add' := fun x y => by ext1; exact map_add (ρ g) x.1 y.1
        map_smul' := fun c x => by ext1; exact map_smul (ρ g) c x.1 }
    let B : OMA.S_mo_472679.IntegralLattice r →ₗ[ℤ] OMA.S_mo_472679.IntegralLattice r :=
      e.symm.toLinearMap.comp (Tg.comp e.toLinearMap)
    have hAB : (ρ g).toLinearMap.comp A = A.comp B := by
      apply LinearMap.ext
      intro y
      simp [A, B, Tg]
    refine ⟨B, hAB, fun B' hB' => ?_⟩
    apply LinearMap.ext
    intro y
    apply hAinj
    have h1 := LinearMap.congr_fun hB' y
    have h2 := LinearMap.congr_fun hAB y
    exact h1.symm.trans h2
  · rintro ⟨r, _, A, _, hrange, hB⟩ g x hx
    have hx' : x ∈ LinearMap.range A := hrange.symm ▸ hx
    rcases hx' with ⟨y, rfl⟩
    rcases hB g with ⟨B, hAB, _⟩
    have heq : (ρ g) (A y) = A (B y) := LinearMap.congr_fun hAB y
    rw [heq, ← hrange]
    exact LinearMap.mem_range_self A (B y)
