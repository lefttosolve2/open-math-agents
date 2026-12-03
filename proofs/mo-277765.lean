import OMAStatements.S_mo_277765

private lemma integerNotArtinian : ¬ IsArtinianRing ℤ := by
  intro h
  let _ : IsArtinianRing ℤ := h
  have hp : (⊥ : Ideal ℤ).IsPrime := Ideal.isPrime_bot
  have hm : (⊥ : Ideal ℤ).IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal (⊥ : Ideal ℤ)).mp hp
  have htwo : ¬ IsUnit (2 : ℤ) := by simp [Int.isUnit_iff]
  have heq := hm.eq_of_le (Ideal.span_singleton_ne_top htwo) bot_le
  exact (by decide : (2 : ℤ) ≠ 0) (Ideal.span_singleton_eq_bot.mp heq.symm)

private theorem finiteSeparation (R M N : Type) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (sep : ∀ m : M, m ≠ 0 → ∃ f : M →ₗ[R] N, f m ≠ 0) :
    ∃ (k : ℕ) (Φ : M →ₗ[R] (Fin k → N)), Function.Injective Φ := by
  classical
  have hfg : (⊤ : Submodule R (M →ₗ[R] N)).FG := IsNoetherian.noetherian _
  obtain ⟨T, hT⟩ := hfg
  let e := Fintype.equivFin ↥T
  let Φ : M →ₗ[R] (Fin (Fintype.card ↥T) → N) :=
    { toFun := fun x i => (e.symm i).val x
      map_add' := by intro x y; funext i; exact map_add (e.symm i).val x y
      map_smul' := by intro c x; funext i; exact map_smul (e.symm i).val c x }
  refine ⟨_, Φ, ?_⟩
  intro x y he
  by_contra hxy
  obtain ⟨f, hf⟩ := sep (x-y) (sub_ne_zero.mpr hxy)
  let ev : (M →ₗ[R] N) →ₗ[R] N :=
    { toFun := fun g => g (x-y)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hzero : (⊤ : Submodule R (M →ₗ[R] N)) ≤ ev.ker := by
    rw [← hT]
    apply Submodule.span_le.mpr
    intro g hg
    have h := congrFun he (e ⟨g, hg⟩)
    change (e.symm (e ⟨g, hg⟩)).val x = (e.symm (e ⟨g, hg⟩)).val y at h
    have h' : g x = g y := by simpa using h
    apply LinearMap.mem_ker.mpr
    change g (x-y) = 0
    simp [map_sub, h']
  exact hf (LinearMap.mem_ker.mp (hzero (show f ∈ (⊤ : Submodule R (M →ₗ[R] N)) by simp)))

theorem OMA.solution : type_of% @OMA.S_mo_277765.main := by
  refine ⟨ℤ, inferInstance, integerNotArtinian, ?_⟩
  intro M N hM hRM hFM hN hRN hFN sep
  exact @finiteSeparation ℤ M N inferInstance inferInstance hM hRM hFM hN hRN hFN sep
