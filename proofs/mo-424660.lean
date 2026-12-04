import OMAStatements.S_mo_424660
import Mathlib

open BoundedContinuousFunction OMA.S_mo_424660

private lemma pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : C(Y,X)) (he : Function.Surjective e) : ∀ f : X →ᵇ ℝ, ‖f.compContinuous e‖ = ‖f‖ := by
  intro f
  apply le_antisymm
  · exact (norm_le (norm_nonneg _)).2 fun y => f.norm_coe_le_norm (e y)
  · apply (norm_le (norm_nonneg _)).2
    intro x
    obtain ⟨y,rfl⟩ := he x
    exact (f.compContinuous e).norm_coe_le_norm y

private lemma evnorm {X : Type} [TopologicalSpace X] (x : X) : ‖(BoundedContinuousFunction.evalCLM ℝ x : StrongDual ℝ (X →ᵇ ℝ))‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    simpa using f.norm_coe_le_norm x
  · have h := (BoundedContinuousFunction.evalCLM ℝ x : StrongDual ℝ (X →ᵇ ℝ)).le_opNorm (BoundedContinuousFunction.const X (1 : ℝ))
    have hc : ‖BoundedContinuousFunction.const X (1 : ℝ)‖ ≤ 1 := (norm_le zero_le_one).2 (by simp)
    calc
      1 ≤ ‖(evalCLM ℝ x : StrongDual ℝ (X →ᵇ ℝ))‖ * ‖BoundedContinuousFunction.const X (1 : ℝ)‖ := by simpa using h
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hc (norm_nonneg (evalCLM ℝ x : StrongDual ℝ (X →ᵇ ℝ)))

private lemma extendIso {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F] (i : E →ₗᵢ[ℝ] F) (l : StrongDual ℝ E) : ∃ L : StrongDual ℝ F, (∀ x, L (i x) = l x) ∧ ‖L‖ = ‖l‖ := by
  let j := i.equivRange
  obtain ⟨L,hL,hn⟩ := exists_extension_norm_eq i.range (l.comp j.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨L, fun f => ?_, hn.trans (l.opNorm_comp_linearIsometryEquiv j.symm)⟩
  change L (j f).val = l f
  rw [hL]
  change l (j.symm (j f)) = l f
  rw [j.symm_apply_apply]

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_424660.main := by
  constructor
  · intro X Y _ _ e he l
    let i : (X →ᵇ ℝ) →ₗᵢ[ℝ] (Y →ᵇ ℝ) := { toFun := fun f => f.compContinuous e, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, norm_map' := pull e he.2 }
    exact extendIso i l
  · let a := WithTopology.toTopology (⊤ : TopologicalSpace ℝ) 0
    refine ⟨evalCLM ℝ a, evalCLM ℝ (0:ℝ), evalCLM ℝ (1:ℝ), ?_, ?_, (evnorm _).trans (evnorm _).symm, (evnorm _).trans (evnorm _).symm⟩
    · intro h
      let s := ofNormedAddCommGroup Real.sin Real.continuous_sin 1 (fun x => Real.abs_sin_le_one x)
      have hh := DFunLike.congr_fun h s
      change Real.sin 0 = Real.sin 1 at hh
      rw [Real.sin_zero] at hh
      exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])).ne' hh.symm
    · intro f
      refine ⟨rfl, ?_⟩
      exact (Inseparable.all _ _).map f.continuous |>.eq
