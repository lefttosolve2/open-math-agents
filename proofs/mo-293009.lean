import OMAStatements.S_mo_293009
open OMA.S_mo_293009
namespace OMAAux_S_mo_293009

theorem main_aux : ∀ (A V : Type) [CommRing A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    [IsSimpleModule A V] [FiniteDimensional ℂ V], Module.finrank ℂ V = 1  := by
  intro A V _ _ _ _ _ _ _ _
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  have scal : ∀ a : A, ∃ μ : ℂ, ∀ v : V, a • v = μ • v := by
    intro a
    let T : Module.End ℂ V :=
      { toFun := fun v => a • v
        map_add' := fun v w => smul_add a v w
        map_smul' := fun c v => by
          simp only [RingHom.id_apply]
          rw [← algebraMap_smul A c v, ← algebraMap_smul A c (a • v), smul_smul, smul_smul, mul_comm] }
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine ⟨μ, ?_⟩
    let f : V →ₗ[A] V := LinearMap.lsmul A V (a - algebraMap ℂ A μ)
    have fa : ∀ w : V, f w = a • w - μ • w := by
      intro w
      show (a - algebraMap ℂ A μ) • w = _
      rw [sub_smul, algebraMap_smul]
    have hker : LinearMap.ker f ≠ ⊥ := by
      intro h
      have : v ∈ LinearMap.ker f := by
        have h1 : a • v = μ • v := hv.apply_eq_smul
        rw [LinearMap.mem_ker, fa, h1, sub_self]
      rw [h, Submodule.mem_bot] at this
      exact hv.2 this
    have top := (eq_bot_or_eq_top (LinearMap.ker f)).resolve_left hker
    intro w
    have : w ∈ LinearMap.ker f := top ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, fa, sub_eq_zero] at this
    exact this
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let W : Submodule A V :=
    { carrier := (Submodule.span ℂ {v} : Set V)
      add_mem' := fun h1 h2 => add_mem h1 h2
      zero_mem' := zero_mem _
      smul_mem' := fun a x hx => by
        obtain ⟨μ, hμ⟩ := scal a
        rw [hμ]
        exact Submodule.smul_mem _ μ hx }
  have hW : W ≠ ⊥ := by
    intro h
    have : v ∈ W := Submodule.mem_span_singleton_self v
    rw [h, Submodule.mem_bot] at this
    exact hv this
  have top := (eq_bot_or_eq_top W).resolve_left hW
  refine finrank_eq_one v hv fun w => ?_
  have : w ∈ W := top ▸ Submodule.mem_top
  exact Submodule.mem_span_singleton.mp this
end OMAAux_S_mo_293009

theorem OMA.solution : type_of% @OMA.S_mo_293009.main := by exact @OMAAux_S_mo_293009.main_aux
