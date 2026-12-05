import OMAStatements.S_mo_356272
universe u
open OMA.S_mo_356272
namespace OMAAux_S_mo_356272

theorem main_aux :
    ∀ (R M : Type u) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M],
      let F := ∀ (I : Ideal R), I.FG → ∀ g : I →ₗ[R] M,
        ∃ h : R →ₗ[R] M, ∀ x : I, h x = g x
      let D := ∀ r : R, r ≠ 0 → Function.Surjective (fun x : M => r • x)
      (Module.Injective R M → F) ∧ (F → D) ∧
        (IsPrincipalIdealRing R → D → Module.Injective R M)  := by
  intro R M _ _ _ _ F D
  refine ⟨?_, ?_, ?_⟩
  · intro inj I _ g
    obtain ⟨h, hh⟩ := Module.Baer.of_injective inj I g
    exact ⟨h, fun x => hh x x.2⟩
  · intro hF r hr m
    let e := LinearEquiv.toSpanNonzeroSingleton R R r hr
    obtain ⟨h, hh⟩ := hF (Submodule.span R {r}) (Submodule.fg_span_singleton r)
      ((LinearMap.toSpanSingleton R M m).comp e.symm.toLinearMap)
    refine ⟨h 1, ?_⟩
    have e1 : e 1 = ⟨r, Submodule.mem_span_singleton_self r⟩ :=
      Subtype.ext (by simp [e, LinearEquiv.toSpanNonzeroSingleton_apply])
    have := hh ⟨r, Submodule.mem_span_singleton_self r⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← e1, e.symm_apply_apply, LinearMap.toSpanSingleton_apply, one_smul] at this
    rw [e1] at this
    show r • h 1 = m
    rw [← map_smul, smul_eq_mul, mul_one]
    exact this
  · intro _ hD
    refine Module.Baer.injective fun I g => ?_
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
    have aI : a ∈ I := by
      rw [ha]
      exact Submodule.mem_span_singleton_self a
    have mem : ∀ x ∈ I, ∃ s : R, x = s * a := by
      intro x hx
      rw [ha, Submodule.mem_span_singleton] at hx
      obtain ⟨s, hs⟩ := hx
      exact ⟨s, hs.symm⟩
    have : ∃ y : M, a • y = g ⟨a, aI⟩ := by
      by_cases a0 : a = 0
      · refine ⟨0, ?_⟩
        have : (⟨a, aI⟩ : I) = 0 := Subtype.ext a0
        rw [this, map_zero, smul_zero]
      · exact hD a a0 (g ⟨a, aI⟩)
    obtain ⟨y, hy⟩ := this
    refine ⟨LinearMap.toSpanSingleton R M y, fun x hx => ?_⟩
    obtain ⟨s, hs⟩ := mem x hx
    have e : (⟨x, hx⟩ : I) = s • ⟨a, aI⟩ := Subtype.ext hs
    rw [e, map_smul, LinearMap.toSpanSingleton_apply, hs, mul_smul, hy]
end OMAAux_S_mo_356272

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by exact @OMAAux_S_mo_356272.main_aux
