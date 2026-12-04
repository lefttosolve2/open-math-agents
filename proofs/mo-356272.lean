import OMAStatements.S_mo_356272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R M _ _ _ _ F D
  refine ⟨?_, ?_, ?_⟩
  · intro hinj I _ g
    obtain ⟨h, hh⟩ := Module.Baer.of_injective hinj I g
    exact ⟨h, fun x => hh x.1 x.2⟩
  · intro hF r hr m
    have hmem : r ∈ Ideal.span ({r} : Set R) := Ideal.mem_span_singleton_self r
    let e : R ≃ₗ[R] (Ideal.span ({r} : Set R)) := LinearEquiv.toSpanNonzeroSingleton R R r hr
    let g : (Ideal.span ({r} : Set R)) →ₗ[R] M :=
      (LinearMap.toSpanSingleton R M m).comp e.symm.toLinearMap
    obtain ⟨h, hh⟩ := hF (Ideal.span {r}) (Submodule.fg_span_singleton r) g
    refine ⟨h 1, ?_⟩
    have h1 : h r = g ⟨r, hmem⟩ := hh ⟨r, hmem⟩
    have h2 : g ⟨r, hmem⟩ = m := by
      have h3 : e.symm ⟨r, hmem⟩ = 1 := LinearEquiv.coord_self R R r hr
      simp [g, h3]
    show r • h 1 = m
    rw [← map_smul, smul_eq_mul, mul_one, h1, h2]
  · intro hpid hD
    apply Module.Baer.injective
    intro I g
    obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
    by_cases ha : a = 0
    · subst ha
      refine ⟨0, fun x mem => ?_⟩
      have hx : x = 0 := by simpa using mem
      subst hx
      have h0 : (⟨0, mem⟩ : Submodule.span R ({0} : Set R)) = 0 := rfl
      rw [h0, map_zero g]
      rfl
    · obtain ⟨m', hm'⟩ := hD a ha (g ⟨a, Submodule.mem_span_singleton_self a⟩)
      refine ⟨LinearMap.toSpanSingleton R M m', fun x mem => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp mem
      have hc : (⟨c • a, mem⟩ : Submodule.span R ({a} : Set R)) =
          c • ⟨a, Submodule.mem_span_singleton_self a⟩ := rfl
      rw [hc, map_smul g, ← hm']
      simp [LinearMap.toSpanSingleton_apply, mul_smul]
