import OMAStatements.S_mo_409040

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := by
  intro m r s A E hsur hz
  let F : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) × (Fin s → ℝ) :=
    E.symm.toLinearMap.comp (LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ))
  have hF : ∀ u, F u = E.symm (u, 0) := fun _ => rfl
  have hFi : Function.Injective F := fun _ _ h =>
    congrArg Prod.fst (E.symm.injective h)
  have hRange : F.range = A.range := by
    ext y
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨x, hx⟩ := hsur u
      refine ⟨x, E.injective ?_⟩
      rw [hF, E.apply_symm_apply]
      exact Prod.ext hx (hz x)
    · rintro ⟨x, rfl⟩
      refine ⟨(E (A x)).1, E.injective ?_⟩
      rw [hF, E.apply_symm_apply, ← hz x]
  refine ⟨?_, ?_⟩
  · rw [← hRange]
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.snd_apply]
    constructor
    · rintro ⟨u, rfl⟩
      rw [hF, E.apply_symm_apply]
    · intro hy
      refine ⟨(E y).1, E.injective ?_⟩
      rw [hF, E.apply_symm_apply, ← hy]
  · dsimp only
    change LinearIndependent ℝ (F ∘ fun i : Fin r => Pi.single i 1) ∧
      Submodule.span ℝ (Set.range (F ∘ fun i : Fin r => Pi.single i 1)) = A.range
    let b := Pi.basisFun ℝ (Fin r)
    have hb : (b : Fin r → Fin r → ℝ) = fun i => Pi.single i 1 := by
      funext i
      exact Pi.basisFun_apply ℝ (Fin r) i
    rw [← hb]
    refine ⟨b.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hFi), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, hRange]
