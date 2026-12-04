import OMAStatements.S_mo_332514

namespace OMA.X_mo_332514

theorem key (R : Type) [CommRing R] (n : ℕ) (M : Type) [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin n) R M) (f : M →ₗ[R] M) (v : Fin n → M) :
    exteriorPower.ιMulti R n (f ∘ v) = LinearMap.det f • exteriorPower.ιMulti R n v := by
  let B := Module.Basis.exteriorPower n b
  refine B.ext_elem fun s => ?_
  let α := (B.coord s).compAlternatingMap (exteriorPower.ιMulti R n)
  have h1 : ∀ w, B.repr (exteriorPower.ιMulti R n w) s = α w := fun w => rfl
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, h1, h1]
  have e := AlternatingMap.eq_smul_basis_det b α
  have ev : ∀ w, α w = α b * b.det w := by
    intro w
    conv_lhs => rw [e]
    simp [smul_eq_mul]
  rw [ev (f ∘ v), ev v, Module.Basis.det_comp]
  ring

end OMA.X_mo_332514

theorem OMA.solution : type_of% @OMA.S_mo_332514.main := by
  intro R _ n M _ _ b
  refine ⟨fun f => ?_, fun S _ φ A => ?_⟩
  · apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [OMA.X_mo_332514.key R n M b f v]
  · ext
    simp [Matrix.GeneralLinearGroup.map, RingHom.map_det]
