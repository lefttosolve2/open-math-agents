import OMAStatements.S_mo_282701
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282701.main := by
  intro n m U F _ _ _ hcrit
  rw [discreteTopology_subtype_iff]
  intro x hx
  obtain ⟨rows, D, hD⟩ := hcrit x hx
  have hzero : ∀ y ∈ OMA.S_mo_282701.critical n m U F,
      (fun y i => OMA.S_mo_282701.minor F (rows i) y) y = 0 := by
    intro y hy
    funext i
    simp only [OMA.S_mo_282701.minor, Pi.zero_apply]
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    have hni := hy.2
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    rw [Submodule.ne_bot_iff]
    refine ⟨a - b, ?_, sub_ne_zero.mpr hne⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, map_sub, hab,
      sub_self, map_zero]
  rw [Filter.inf_principal_eq_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨(hD.toOpenPartialHomeomorph _).source,
    (hD.toOpenPartialHomeomorph _).open_source.mem_nhds hD.mem_toOpenPartialHomeomorph_source, ?_⟩
  rintro y ⟨hys, hyx⟩ hyS
  apply hyx
  apply (hD.toOpenPartialHomeomorph _).injOn hys hD.mem_toOpenPartialHomeomorph_source
  rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  exact (hzero y hyS).trans (hzero x hx).symm
