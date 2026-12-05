import OMAStatements.S_mo_424660
import Mathlib

open BoundedContinuousFunction OMA.S_mo_424660

private theorem eval_norm {X : Type*} [TopologicalSpace X] (x : X) :
    ‖(evalCLM (β := ℝ) ℝ x : StrongDual ℝ (X →ᵇ ℝ))‖ = 1 := by
  have : Nonempty X := ⟨x⟩
  refine le_antisymm ((evalCLM (β := ℝ) ℝ x).opNorm_le_bound (by norm_num) ?_) ?_
  · intro f
    simpa using f.norm_coe_le_norm x
  · simpa using (evalCLM (β := ℝ) ℝ x).le_opNorm (const X (1 : ℝ))

theorem OMA.solution : type_of% @OMA.S_mo_424660.main := by
  constructor
  · intro X Y _ _ e he l
    let i : (X →ᵇ ℝ) →ₗᵢ[ℝ] (Y →ᵇ ℝ) :=
      { (compContinuousCLM ℝ ℝ e).toLinearMap with
        norm_map' := fun f => le_antisymm (norm_compContinuous_le f e) <|
          (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => by
            obtain ⟨y, rfl⟩ := he.surjective x
            exact (f.compContinuous e).norm_coe_le_norm y }
    let p : Submodule ℝ (Y →ᵇ ℝ) := i.toLinearMap.range
    let J : (X →ᵇ ℝ) ≃ₗᵢ[ℝ] p := i.equivRange
    let l' : Module.Dual ℝ p := l.toLinearMap.comp J.symm.toLinearEquiv.toLinearMap
    obtain ⟨L, hL, hnorm⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm p l'
      (show Continuous (‖l‖₊ • normSeminorm ℝ (Y →ᵇ ℝ)) from continuous_norm.const_smul _) (by
        intro x
        change ‖l (J.symm x)‖ ≤ ‖l‖ * ‖x‖
        rw [← J.symm.norm_map x]
        exact l.le_opNorm _)
    have hr (f : X →ᵇ ℝ) : L (f.compContinuous e) = l f := by
      change L (i f) = l f
      have h := hL (J f)
      change L (i f) = l (J.symm (J f)) at h
      exact h.trans (congrArg l (J.symm_apply_apply f))
    refine ⟨L, hr, le_antisymm (L.opNorm_le_bound (norm_nonneg l) hnorm) ?_⟩
    apply l.opNorm_le_bound (norm_nonneg L)
    intro x
    rw [← hr x, ← i.norm_map x]
    exact L.le_opNorm _
  · let l := evalCLM (β := ℝ) ℝ (forgetTopology 0)
    let L₀ := evalCLM (β := ℝ) ℝ (0 : ℝ)
    let L₁ := evalCLM (β := ℝ) ℝ (1 : ℝ)
    refine ⟨l, L₀, L₁, ?_, ?_, (eval_norm _).trans (eval_norm _).symm,
      (eval_norm _).trans (eval_norm _).symm⟩
    · intro he
      let f : ℝ →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfBound ⟨fun x => max 0 (min x 1), by fun_prop⟩ 1 (by
          intro x y
          rw [Real.dist_eq]
          change |max 0 (min x 1) - max 0 (min y 1)| ≤ 1
          have hi (z : ℝ) : 0 ≤ max 0 (min z 1) ∧ max 0 (min z 1) ≤ 1 :=
            ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
          exact abs_le.mpr ⟨by linarith [(hi x).1, (hi y).2], by linarith [(hi x).2, (hi y).1]⟩)
      have hf := DFunLike.congr_fun he f
      change max 0 (min 0 1) = max 0 (min 1 1) at hf
      norm_num at hf
    · intro f
      refine ⟨rfl, ?_⟩
      change f (forgetTopology 1) = f (forgetTopology 0)
      have hi := (Inseparable.all (forgetTopology 1) (forgetTopology 0)).map f.continuous
      exact hi.eq
