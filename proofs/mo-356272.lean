import OMAStatements.S_mo_356272

open OMA.S_mo_356272

namespace OMA.P_mo_356272
end OMA.P_mo_356272

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R M _ _ _ _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hinj I _ g
    obtain ⟨h, hh⟩ := Module.Baer.of_injective hinj I g
    exact ⟨h, fun x => hh x.1 x.2⟩
  · intro hF r hr m
    have hinj : Function.Injective (LinearMap.toSpanSingleton R R r) := by
      intro a b hab
      simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hab
      exact mul_right_cancel₀ hr hab
    let e := LinearEquiv.ofInjective (LinearMap.toSpanSingleton R R r) hinj
    have hfg : (LinearMap.range (LinearMap.toSpanSingleton R R r) : Ideal R).FG :=
      ⟨{r}, by rw [Finset.coe_singleton]; exact (LinearMap.range_toSpanSingleton r).symm⟩
    obtain ⟨h, hh⟩ := hF _ hfg ((LinearMap.toSpanSingleton R M m).comp e.symm.toLinearMap)
    refine ⟨h 1, ?_⟩
    have h1 := hh (e 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.toSpanSingleton_apply, one_smul] at h1
    have h2 : ((e 1 : LinearMap.range (LinearMap.toSpanSingleton R R r)) : R) = r := by
      simp [e]
    rw [h2] at h1
    show r • h 1 = m
    rw [← h1, ← map_smul, smul_eq_mul, mul_one]
  · intro hpid hD
    apply Module.Baer.injective
    intro I g
    obtain ⟨r, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
    by_cases hr : r = 0
    · subst hr
      refine ⟨0, fun x hx => ?_⟩
      have hx0 : x = 0 := by simpa using hx
      subst hx0
      have e0 : (⟨0, hx⟩ : Submodule.span R {(0:R)}) = 0 := rfl
      rw [e0, map_zero, map_zero]
    · obtain ⟨m, hm⟩ := hD r hr (g ⟨r, Submodule.mem_span_singleton_self r⟩)
      refine ⟨LinearMap.toSpanSingleton R M m, fun x hx => ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have hm' : r • m = g ⟨r, Submodule.mem_span_singleton_self r⟩ := hm
      rw [LinearMap.toSpanSingleton_apply, smul_assoc, hm', ← map_smul]
      rfl
