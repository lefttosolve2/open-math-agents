import OMAStatements.S_mo_424660
open BoundedContinuousFunction
open OMA.S_mo_424660
namespace OMAAux_S_mo_424660
open BoundedContinuousFunction
theorem main_aux :
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (e : C(Y, X)),
      Function.Bijective e →
      ∀ l : StrongDual ℝ (X →ᵇ ℝ), ∃ L : StrongDual ℝ (Y →ᵇ ℝ),
        (∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f) ∧ ‖L‖ = ‖l‖) ∧
    (∃ l : StrongDual ℝ (CoarseReal →ᵇ ℝ),
      ∃ L₀ L₁ : StrongDual ℝ (ℝ →ᵇ ℝ), L₀ ≠ L₁ ∧
        (∀ f : CoarseReal →ᵇ ℝ, L₀ (f.compContinuous forgetTopology) = l f ∧
          L₁ (f.compContinuous forgetTopology) = l f) ∧ ‖L₀‖ = ‖l‖ ∧ ‖L₁‖ = ‖l‖)  := by
  constructor
  · intro X Y _ _ e he l
    let T : (X →ᵇ ℝ) →ₗ[ℝ] (Y →ᵇ ℝ) :=
      { toFun := fun f => f.compContinuous e
        map_add' := fun f g => by ext; rfl
        map_smul' := fun c f => by ext; rfl }
    have nT : ∀ f, ‖T f‖ = ‖f‖ := by
      intro f
      apply le_antisymm
      · exact (norm_le (norm_nonneg f)).mpr fun y => f.norm_coe_le_norm (e y)
      · refine (norm_le (norm_nonneg _)).mpr fun x => ?_
        obtain ⟨y, rfl⟩ := he.2 x
        exact (T f).norm_coe_le_norm y
    let Ti : (X →ᵇ ℝ) →ₗᵢ[ℝ] (Y →ᵇ ℝ) := ⟨T, nT⟩
    let E := Ti.equivRange
    let l' : StrongDual ℝ (LinearMap.range Ti.toLinearMap) :=
      l.comp (E.symm.toContinuousLinearEquiv : LinearMap.range Ti.toLinearMap →L[ℝ] (X →ᵇ ℝ))
    obtain ⟨L, hL, hn⟩ := exists_extension_norm_eq (LinearMap.range Ti.toLinearMap) l'
    have ev : ∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f := by
      intro f
      have := hL (E f)
      show L ((E f : Y →ᵇ ℝ)) = l f
      rw [this]
      show l (E.symm (E f)) = l f
      rw [E.symm_apply_apply]
    refine ⟨L, ev, le_antisymm ?_ ?_⟩
    · rw [hn]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg l) fun u => ?_
      refine (l.le_opNorm (E.symm u)).trans (le_of_eq ?_)
      rw [E.symm.norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun f => ?_
      rw [← ev f]
      refine (L.le_opNorm _).trans (le_of_eq ?_)
      exact congrArg (‖L‖ * ·) (nT f)
  · have const : ∀ f : CoarseReal →ᵇ ℝ, ∀ x y : CoarseReal, f x = f y := by
      intro f x y
      have : Inseparable x y := by
        rw [inseparable_iff_forall_isOpen]
        intro U hU
        have hU' : U = ∅ ∨ U = Set.univ := by
          have := (WithTopology.isOpen_iff (t := (⊤ : TopologicalSpace ℝ)) (s := U)).mp hU
          rcases (TopologicalSpace.isOpen_top_iff _).mp this with h | h
          · left
            ext z
            have := Set.ext_iff.mp h (WithTopology.ofTopology z)
            simpa using this
          · right
            ext z
            have := Set.ext_iff.mp h (WithTopology.ofTopology z)
            simpa using this
        rcases hU' with rfl | rfl <;> simp
      exact (this.map f.continuous).eq
    let ev : (ℝ →ᵇ ℝ) →L[ℝ] ℝ := evalCLM ℝ (0 : ℝ)
    let ev1 : (ℝ →ᵇ ℝ) →L[ℝ] ℝ := evalCLM ℝ (1 : ℝ)
    let l : StrongDual ℝ (CoarseReal →ᵇ ℝ) := evalCLM ℝ (forgetTopology 0)
    have n1 : ∀ (Z : Type) [TopologicalSpace Z] (z : Z), ‖(evalCLM ℝ z : (Z →ᵇ ℝ) →L[ℝ] ℝ)‖ = 1 := by
      intro Z _ z
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
        rw [one_mul]
        exact f.norm_coe_le_norm z
      · have h := (evalCLM ℝ z : (Z →ᵇ ℝ) →L[ℝ] ℝ).le_opNorm (BoundedContinuousFunction.const Z (1 : ℝ))
        have : ‖BoundedContinuousFunction.const Z (1 : ℝ)‖ = 1 := by
          apply le_antisymm
          · exact (norm_le zero_le_one).mpr fun _ => by simp
          · have := (BoundedContinuousFunction.const Z (1 : ℝ)).norm_coe_le_norm z
            simpa using this
        rw [this, mul_one] at h
        simpa using h
    refine ⟨l, ev, ev1, ?_, fun f => ⟨rfl, const f _ _⟩, ?_, ?_⟩
    · intro h
      let b : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨fun x => max 0 (min x 1), by fun_prop⟩ 1 (by
        intro x y
        have hb : ∀ t : ℝ, max 0 (min t 1) ∈ Set.Icc (0 : ℝ) 1 := fun t =>
          ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
        exact (Real.dist_le_of_mem_Icc (hb x) (hb y)).trans (by norm_num))
      have := congrArg (fun L : (ℝ →ᵇ ℝ) →L[ℝ] ℝ => L b) h
      change max (0 : ℝ) (min 0 1) = max 0 (min 1 1) at this
      norm_num at this
    · exact (n1 ℝ 0).trans (n1 CoarseReal _).symm
    · exact (n1 ℝ 1).trans (n1 CoarseReal _).symm
end OMAAux_S_mo_424660

theorem OMA.solution : type_of% @OMA.S_mo_424660.main := by exact @OMAAux_S_mo_424660.main_aux
