import OMAStatements.S_mo_424660
import Mathlib

open BoundedContinuousFunction in
theorem OMA.mo424660_eval {α : Type} [TopologicalSpace α] (x : α) :
    ‖(evalCLM ℝ x : (α →ᵇ ℝ) →L[ℝ] ℝ)‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    rw [one_mul, evalCLM_apply]
    exact f.norm_coe_le_norm x
  · have h := (evalCLM ℝ x : (α →ᵇ ℝ) →L[ℝ] ℝ).le_opNorm (const α (1 : ℝ))
    have hc : ‖const α (1 : ℝ)‖ ≤ 1 := by
      rw [norm_le zero_le_one]; intro y; simp
    rw [evalCLM_apply, const_apply, norm_one] at h
    nlinarith [norm_nonneg (evalCLM ℝ x : (α →ᵇ ℝ) →L[ℝ] ℝ)]

open BoundedContinuousFunction in
theorem OMA.mo424660_ext (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (e : C(Y, X))
    (he : Function.Bijective e) (l : StrongDual ℝ (X →ᵇ ℝ)) : ∃ L : StrongDual ℝ (Y →ᵇ ℝ),
      (∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f) ∧ ‖L‖ = ‖l‖ := by
  let T : (X →ᵇ ℝ) →ₗ[ℝ] (Y →ᵇ ℝ) := (compContinuousCLM ℝ ℝ e).toLinearMap
  have hTa : ∀ f, T f = f.compContinuous e := fun f => rfl
  have hT : ∀ f, ‖T f‖ = ‖f‖ := by
    intro f
    apply le_antisymm
    · rw [hTa]; exact norm_compContinuous_le f e
    · rw [norm_le (norm_nonneg _)]
      intro x
      obtain ⟨y, rfl⟩ := he.2 x
      exact (T f).norm_coe_le_norm y
  have hinj : Function.Injective T := by
    intro f g hfg
    have : ‖T (f - g)‖ = 0 := by
      rw [map_sub, hfg, sub_self, norm_zero]
    rw [hT, norm_eq_zero] at this
    exact sub_eq_zero.mp this
  let φ := LinearEquiv.ofInjective T hinj
  have hφ' : ∀ w, ((φ w : LinearMap.range T) : Y →ᵇ ℝ) = T w := fun w => rfl
  let F : (Y →ᵇ ℝ) →ₗ.[ℝ] ℝ := ⟨LinearMap.range T, l.toLinearMap.comp φ.symm.toLinearMap⟩
  have hF : ∀ w, F (φ w) = l w := by
    intro w
    show l (φ.symm (φ w)) = l w
    rw [LinearEquiv.symm_apply_apply]
  obtain ⟨g, hg, hgN⟩ := exists_extension_of_le_sublinear F (fun y => ‖l‖ * ‖y‖)
    (fun c hc y => by rw [norm_smul, Real.norm_of_nonneg hc.le]; ring)
    (fun x y => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (ContinuousLinearMap.opNorm_nonneg l))
    (by
      intro v
      obtain ⟨w, rfl⟩ := φ.surjective v
      rw [hF, hφ', hT]
      exact (le_abs_self _).trans (l.le_opNorm w))
  have hb : ∀ y, ‖g y‖ ≤ ‖l‖ * ‖y‖ := by
    intro y
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := hgN (-y)
      rw [map_neg, norm_neg] at this
      linarith
    · exact hgN y
  let L : StrongDual ℝ (Y →ᵇ ℝ) := g.mkContinuous ‖l‖ hb
  have hLf : ∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f := by
    intro f
    show g (T f) = l f
    have := hg (φ f)
    rw [hF] at this
    rw [← this]
    rfl
  refine ⟨L, hLf, le_antisymm (LinearMap.mkContinuous_norm_le _ (ContinuousLinearMap.opNorm_nonneg l) _) ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg L) fun f => ?_
  rw [← hLf, ← hT f]
  exact L.le_opNorm _

open BoundedContinuousFunction in
theorem OMA.solution : type_of% @OMA.S_mo_424660.main := by
  refine ⟨fun X Y _ _ e he l => OMA.mo424660_ext X Y e he l, ?_⟩
  let l : StrongDual ℝ (OMA.S_mo_424660.CoarseReal →ᵇ ℝ) :=
    evalCLM ℝ (OMA.S_mo_424660.forgetTopology 0)
  refine ⟨l, evalCLM ℝ 0, evalCLM ℝ 1, ?_, fun f => ⟨rfl, ?_⟩, ?_, ?_⟩
  · intro h
    let g : ℝ →ᵇ ℝ := ofNormedAddCommGroup (fun x => max 0 (min x 1)) (by fun_prop) 1
      (fun x => by
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · linarith [le_max_left 0 (min x 1)]
        · exact max_le zero_le_one (min_le_right _ _))
    have := congrArg (fun L => L g) h
    simp [g] at this
  · show f (OMA.S_mo_424660.forgetTopology 1) = f (OMA.S_mo_424660.forgetTopology 0)
    have hc : IsClosed {y | f y = f (OMA.S_mo_424660.forgetTopology 0)} :=
      isClosed_eq f.continuous continuous_const
    rw [IndiscreteTopology.isClosed_iff] at hc
    rcases hc with hc | hc
    · have : OMA.S_mo_424660.forgetTopology 0 ∈ {y | f y = f (OMA.S_mo_424660.forgetTopology 0)} := rfl
      rw [hc] at this
      exact absurd this (Set.notMem_empty _)
    · have : OMA.S_mo_424660.forgetTopology 1 ∈ {y | f y = f (OMA.S_mo_424660.forgetTopology 0)} := by
        rw [hc]; trivial
      exact this
  · rw [OMA.mo424660_eval, OMA.mo424660_eval]
  · rw [OMA.mo424660_eval, OMA.mo424660_eval]
