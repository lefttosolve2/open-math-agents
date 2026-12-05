import OMAStatements.S_mo_262524
import Mathlib

theorem OMA.incl_inj : Function.Injective (OMA.S_mo_262524.inclusion) := by
  intro x y h
  have hx : OMA.S_mo_262524.inclusion x = ⟨x, lp.monotone (by norm_num) x.property⟩ := rfl
  have hy : OMA.S_mo_262524.inclusion y = ⟨y, lp.monotone (by norm_num) y.property⟩ := rfl
  rw [hx, hy, Subtype.mk.injEq] at h
  exact Subtype.ext h

theorem OMA.solution : type_of% @OMA.S_mo_262524.main := by
  intro T₁ T₂ hcomm hrange z hz
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective]
  have hS : ∀ x, (algebraMap ℂ (OMA.S_mo_262524.Seq 2 →L[ℂ] OMA.S_mo_262524.Seq 2) z - T₂)
      (OMA.S_mo_262524.inclusion x) = OMA.S_mo_262524.inclusion
        ((algebraMap ℂ (OMA.S_mo_262524.Seq 1 →L[ℂ] OMA.S_mo_262524.Seq 1) z - T₁) x) := by
    intro x
    simp only [sub_apply, ContinuousLinearMap.algebraMap_apply, map_sub, map_smul, hcomm]
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 := hS x
      rw [hx, map_zero] at h1
      have h2 : OMA.S_mo_262524.inclusion x = 0 := hinj (h1.trans (map_zero _).symm)
      exact OMA.incl_inj (h2.trans (map_zero _).symm)
    · intro u
      obtain ⟨y, hy⟩ := hsurj (OMA.S_mo_262524.inclusion u)
      obtain ⟨v, hv⟩ := hrange y
      have hy' : z • y - T₂ y = OMA.S_mo_262524.inclusion u := hy
      have hyx : y = OMA.S_mo_262524.inclusion (z⁻¹ • (u + v)) := by
        rw [map_smul, map_add, hv, ← hy', sub_add_cancel, smul_smul, inv_mul_cancel₀ hz,
          one_smul]
      refine ⟨z⁻¹ • (u + v), OMA.incl_inj ?_⟩
      rw [← hS, ← hyx]
      exact hy
  · rintro ⟨hinj, hsurj⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro w hw
      obtain ⟨u, hu⟩ := hrange w
      have hw' : z • w - T₂ w = 0 := hw
      have hwx : w = OMA.S_mo_262524.inclusion (z⁻¹ • u) := by
        rw [map_smul, hu, ← sub_eq_zero.1 hw', smul_smul, inv_mul_cancel₀ hz, one_smul]
      have h1 := hS (z⁻¹ • u)
      rw [← hwx, hw] at h1
      have h2 : (algebraMap ℂ (OMA.S_mo_262524.Seq 1 →L[ℂ] OMA.S_mo_262524.Seq 1) z - T₁)
          (z⁻¹ • u) = 0 := OMA.incl_inj (h1.symm.trans (map_zero _).symm)
      have h3 : z⁻¹ • u = 0 := hinj (h2.trans (map_zero _).symm)
      rw [hwx, h3, map_zero]
    · intro y
      obtain ⟨u, hu⟩ := hrange y
      obtain ⟨v, hv⟩ := hsurj u
      have hv' : z • v - T₁ v = u := hv
      refine ⟨z⁻¹ • (y + OMA.S_mo_262524.inclusion v), ?_⟩
      simp only [sub_apply, ContinuousLinearMap.algebraMap_apply, map_smul, map_add]
      rw [hcomm, ← hu, ← hv', map_sub, map_smul, sub_add_cancel, smul_smul, inv_mul_cancel₀ hz,
        one_smul]
