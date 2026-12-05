import OMAStatements.S_mo_262524
open OMA.S_mo_262524
open scoped ENNReal
namespace OMAAux_S_mo_262524

theorem main_aux : ∀ (T₁ : Seq 1 →L[ℂ] Seq 1) (T₂ : Seq 2 →L[ℂ] Seq 2),
    (∀ x, T₂ (inclusion x) = inclusion (T₁ x)) →
    (∀ y, ∃ x, inclusion x = T₂ y) →
    ∀ z : ℂ, z ≠ 0 → (z ∈ spectrum ℂ T₂ ↔ z ∈ spectrum ℂ T₁)  := by
  intro T₁ T₂ hcomm hrange z hz
  choose S hS using hrange
  obtain ⟨J, hJ⟩ : ∃ J : OMA.S_mo_262524.Seq 1 →ₗ[ℂ] OMA.S_mo_262524.Seq 2,
      J = OMA.S_mo_262524.inclusion := ⟨_, rfl⟩
  rw [← hJ] at hcomm hS
  have hJc : ∀ (a : OMA.S_mo_262524.Seq 1) (n : ℕ), (J a : ℕ → ℂ) n = (a : ℕ → ℂ) n := by
    intro a n
    rw [hJ]
    rfl
  have hinj : Function.Injective J := by
    intro a b h
    refine lp.ext (funext fun n => ?_)
    rw [← hJc a n, ← hJc b n, h]
  have hS1 : ∀ x, S (J x) = T₁ x := fun x => hinj (by rw [hS, hcomm])
  rw [spectrum.mem_iff, spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective]
  have ev1 : ∀ v, (algebraMap ℂ (OMA.S_mo_262524.Seq 1 →L[ℂ] OMA.S_mo_262524.Seq 1) z - T₁) v
      = z • v - T₁ v := by
    intro v
    rw [ContinuousLinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]
  have ev2 : ∀ v, (algebraMap ℂ (OMA.S_mo_262524.Seq 2 →L[ℂ] OMA.S_mo_262524.Seq 2) z - T₂) v
      = z • v - T₂ v := by
    intro v
    rw [ContinuousLinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply]
  apply not_congr
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun w => ?_⟩
    · rw [ev1, sub_eq_zero] at hx
      have h2 : z • J x - T₂ (J x) = 0 := by
        rw [hcomm, ← map_smul, hx, sub_self]
      have h3 : J x = 0 := hi (by rw [ev2, ev2, h2, map_zero, smul_zero, sub_zero])
      exact hinj (by rw [h3, map_zero])
    · obtain ⟨y, hy⟩ := hs (J w)
      rw [ev2, sub_eq_iff_eq_add] at hy
      set x := z⁻¹ • (w + S y) with hx
      have hJx : J x = y := by
        rw [hx, map_smul, map_add, hS, ← hy, inv_smul_smul₀ hz]
      refine ⟨x, hinj ?_⟩
      rw [ev1, map_sub, map_smul, ← hcomm, hJx, hy, add_sub_cancel_right]
  · rintro ⟨hi, hs⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun w => ?_⟩
    · rw [ev2, sub_eq_zero] at hy
      set x := z⁻¹ • S y with hx
      have hJx : J x = y := by
        rw [hx, map_smul, hS, ← hy, inv_smul_smul₀ hz]
      have h1 : z • x - T₁ x = 0 := by
        apply hinj
        rw [map_sub, map_smul, ← hcomm, hJx, hy, sub_self, map_zero]
      have h2 : x = 0 := hi (by rw [ev1, ev1, h1, map_zero, smul_zero, sub_zero])
      rw [← hJx, h2, map_zero]
    · obtain ⟨x, hx⟩ := hs (S w)
      rw [ev1] at hx
      set y := z⁻¹ • (w + J x) with hy
      refine ⟨y, ?_⟩
      have hx' : z • J x = J (T₁ x) + T₂ w := by
        rw [← map_smul, sub_eq_iff_eq_add.1 hx, map_add, hS, add_comm]
      have h1 : z • y = w + J x := by rw [hy, smul_inv_smul₀ hz]
      have h2 : T₂ y = J x := by
        have h3 : z • T₂ y = z • J x := by
          rw [← map_smul, h1, map_add, hcomm, hx', add_comm]
        exact smul_right_injective _ hz h3
      rw [ev2, h1, h2, add_sub_cancel_right]
end OMAAux_S_mo_262524

theorem OMA.solution : type_of% @OMA.S_mo_262524.main := by exact @OMAAux_S_mo_262524.main_aux
