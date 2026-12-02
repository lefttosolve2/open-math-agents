import OMAStatements.S_mo_356272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R M _ _ _ _
  intro F D
  refine ⟨?_, ?_, ?_⟩
  · intro hinj I _ g
    obtain ⟨h, hh⟩ := Module.Baer.of_injective hinj I g
    exact ⟨h, fun x => hh x.1 x.2⟩
  · intro hF r hr m
    obtain ⟨h, hh⟩ := hF (Ideal.span {r}) (Submodule.fg_span_singleton r)
      ((LinearMap.toSpanSingleton R M m).comp
        (LinearEquiv.toSpanNonzeroSingleton R R r hr).symm.toLinearMap)
    refine ⟨h 1, ?_⟩
    show r • h 1 = m
    have h1 := hh ⟨r, Ideal.mem_span_singleton_self r⟩
    have h2 : (LinearEquiv.toSpanNonzeroSingleton R R r hr).symm
        ⟨r, Ideal.mem_span_singleton_self r⟩ = 1 := by
      rw [LinearEquiv.symm_apply_eq]
      exact (LinearEquiv.toSpanNonzeroSingleton_one R R r hr).symm
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h2, LinearMap.toSpanSingleton_apply,
      one_smul] at h1
    rw [← h1]
    have h3 := h.map_smul r 1
    rw [smul_eq_mul, mul_one] at h3
    exact h3.symm
  · intro hpid hD
    apply Module.Baer.injective
    intro I g
    obtain ⟨r, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
    by_cases hr : r = 0
    · subst hr
      refine ⟨0, fun x hx => ?_⟩
      have hx0 : x = 0 := by simpa using hx
      subst hx0
      rw [LinearMap.zero_apply]
      exact (map_zero g).symm
    · obtain ⟨m, hm⟩ := hD r hr (g ⟨r, Submodule.mem_span_singleton_self r⟩)
      refine ⟨LinearMap.toSpanSingleton R M m, fun x hx => ?_⟩
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have hm' : r • m = g ⟨r, Submodule.mem_span_singleton_self r⟩ := hm
      rw [LinearMap.toSpanSingleton_apply, smul_assoc, hm', ← map_smul]
      rfl
