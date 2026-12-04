import OMAStatements.S_mo_332514
import Mathlib

-- Any alternating map in top degree is b.det times its value on the basis.
theorem OMA.alt_eq_det_smul {R : Type} [CommRing R] {n : ℕ} {M N : Type} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (b : Module.Basis (Fin n) R M)
    (g : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) : g v = b.det v • g b := by
  have h : g = (b.det).smulRight (g b) := by
    apply Module.Basis.ext_alternating b
    intro w hw
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective w (Finite.injective_iff_bijective.mp hw)
    have hw' : (fun i => b (w i)) = (b ∘ σ) := rfl
    rw [hw', AlternatingMap.map_perm, AlternatingMap.smulRight_apply, AlternatingMap.map_perm,
      Module.Basis.det_self]
    simp [smul_smul]
  have := DFunLike.congr_fun h v
  rw [AlternatingMap.smulRight_apply] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_332514.main := by
  intro R _ n M _ _ b
  constructor
  · intro f
    apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    rw [OMA.alt_eq_det_smul b (exteriorPower.ιMulti R n) (f ∘ v),
      OMA.alt_eq_det_smul b (exteriorPower.ιMulti R n) v, Module.Basis.det_comp, mul_smul]
  · intro S _ φ A
    exact Matrix.GeneralLinearGroup.map_det φ A
