import OMAStatements.S_mo_356272

open OMA.S_mo_356272

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R M _ _ _ _
  change (_ → _) ∧ (_ → _) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro h I _ g
    obtain ⟨k, hk⟩ := Module.Baer.of_injective h I g
    exact ⟨k, fun x => hk x x.property⟩
  · intro h r hr y
    let f : R →ₗ[R] R := LinearMap.toSpanSingleton R R r
    have hf : Function.Injective f := fun x z he =>
      mul_right_cancel₀ hr (show x * r = z * r from he)
    have hR : f.range = Ideal.span ({r} : Set R) := by
      ext x
      simp [f, Ideal.mem_span_singleton, dvd_def, mul_comm, eq_comm]
    let e : R ≃ₗ[R] f.range := LinearEquiv.ofInjective f hf
    have hfg : f.range.FG := by
      rw [hR]
      exact Submodule.fg_span_singleton r
    obtain ⟨k, hk⟩ := h f.range hfg ((LinearMap.toSpanSingleton R M y).comp e.symm.toLinearMap)
    refine ⟨k 1, ?_⟩
    have hk' := hk (e 1)
    simpa [e, f, LinearMap.toSpanSingleton_apply, ← map_smul] using hk'
  · intro hp h
    letI : IsPrincipalIdealRing R := hp
    apply Module.Baer.injective
    intro I g
    obtain ⟨r, rfl⟩ := IsPrincipalIdealRing.principal I
    obtain rfl | hr := eq_or_ne r 0
    · refine ⟨0, fun x hx => ?_⟩
      rw [Submodule.span_zero_singleton] at hx
      have hzero : x = 0 := hx
      subst x
      exact (map_zero g).symm
    · let u : Ideal.span ({r} : Set R) := ⟨r, Ideal.subset_span (by simp)⟩
      obtain ⟨z, hz⟩ := h r hr (g u)
      change r • z = g u at hz
      refine ⟨LinearMap.toSpanSingleton R M z, fun x hx => ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [LinearMap.toSpanSingleton_apply, smul_assoc, hz, ← map_smul]
      rfl
