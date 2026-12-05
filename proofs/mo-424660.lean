import OMAStatements.S_mo_424660

namespace OMA.P_mo_424660

open OMA.S_mo_424660 BoundedContinuousFunction

private lemma norm_compContinuous_of_surjective {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : C(Y, X))
    (hsurj : Function.Surjective e) (f : X →ᵇ ℝ) :
    ‖f.compContinuous e‖ = ‖f‖ := by
  apply le_antisymm
  · exact norm_compContinuous_le f e
  · refine (norm_le (norm_nonneg _)).2 fun x => ?_
    obtain ⟨y, rfl⟩ := hsurj x
    simpa [compContinuous_apply] using norm_coe_le_norm (f.compContinuous e) y

private noncomputable def evalDual (X : Type) [TopologicalSpace X] (x : X) :
    StrongDual ℝ (X →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by simpa [one_mul] using norm_coe_le_norm f x)

private lemma norm_evalDual (X : Type) [TopologicalSpace X] (x : X) :
    ‖evalDual X x‖ = 1 := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · have h1 : ‖evalDual X x (const X (1 : ℝ))‖ ≤ ‖evalDual X x‖ * ‖const X (1 : ℝ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hc : ‖const X (1 : ℝ)‖ ≤ 1 := (norm_le zero_le_one).2 fun _ => by simp
    have hev : ‖evalDual X x (const X (1 : ℝ))‖ = 1 := by simp [evalDual]
    rw [hev] at h1
    nlinarith [norm_nonneg (evalDual X x)]

private lemma coarse_const (f : CoarseReal →ᵇ ℝ) (x y : CoarseReal) : f x = f y := by
  have hcont : Continuous f := f.continuous
  by_contra hne
  have hopen : IsOpen (f ⁻¹' {f x}ᶜ) := isOpen_compl_singleton.preimage hcont
  have h1 : y ∈ f ⁻¹' {f x}ᶜ := by simp [Ne.symm hne]
  have h2 : x ∉ f ⁻¹' {f x}ᶜ := by simp
  have htop : (f ⁻¹' {f x}ᶜ : Set CoarseReal) = ∅ ∨ f ⁻¹' {f x}ᶜ = Set.univ :=
    (IndiscreteTopology.isOpen_iff _).mp hopen
  rcases htop with hempty | huniv
  · rw [hempty] at h1; exact h1
  · rw [huniv] at h2; exact h2 trivial

private lemma exists_extension_isometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗᵢ[ℝ] F) (l : StrongDual ℝ E) :
    ∃ L : StrongDual ℝ F, (∀ x, L (T x) = l x) ∧ ‖L‖ = ‖l‖ := by
  let p : Submodule ℝ F := LinearMap.range T.toLinearMap
  let f₀ : p →ₗ[ℝ] ℝ := l.toLinearMap.comp T.equivRange.symm.toLinearMap
  let c : F → ℝ := fun x => ‖l‖ * ‖x‖
  have hc_pos : ∀ (a : ℝ), 0 < a → ∀ x : F, c (a • x) = a * c x := fun a ha x => by
    dsimp only [c]
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    ring
  have hc_add : ∀ x y : F, c (x + y) ≤ c x + c y := fun x y => by
    dsimp only [c]
    calc ‖l‖ * ‖x + y‖ ≤ ‖l‖ * (‖x‖ + ‖y‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le x y) (norm_nonneg l)
      _ = ‖l‖ * ‖x‖ + ‖l‖ * ‖y‖ := by ring
  have hf₀_le : ∀ y : p, f₀ y ≤ c y.val := fun y => by
    have h1 : f₀ y ≤ ‖l (T.equivRange.symm y)‖ := le_abs_self _
    calc f₀ y ≤ ‖l (T.equivRange.symm y)‖ := h1
      _ ≤ ‖l‖ * ‖T.equivRange.symm y‖ := l.le_opNorm _
      _ = ‖l‖ * ‖y.val‖ := by rw [T.equivRange.symm.norm_map y]; rfl
  obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear ⟨p, f₀⟩ c hc_pos hc_add hf₀_le
  have hg_abs : ∀ x : F, ‖g x‖ ≤ ‖l‖ * ‖x‖ := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hg_le x⟩
    have hneg := hg_le (-x)
    rw [map_neg] at hneg
    dsimp only [c] at hneg
    rw [norm_neg] at hneg
    linarith
  let L : StrongDual ℝ F := g.mkContinuous ‖l‖ hg_abs
  have hLext : ∀ x : E, L (T x) = l x := fun x => by
    change g (T x) = l x
    have h1 := hg_ext (T.equivRange x)
    change g (T x) = l (T.equivRange.symm (T.equivRange x)) at h1
    rwa [T.equivRange.symm_apply_apply] at h1
  refine ⟨L, hLext, le_antisymm (g.mkContinuous_norm_le (norm_nonneg l) hg_abs) ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound l (norm_nonneg L) fun x => ?_
  rw [← hLext x]
  calc ‖L (T x)‖ ≤ ‖L‖ * ‖T x‖ := L.le_opNorm (T x)
    _ = ‖L‖ * ‖x‖ := by rw [T.norm_map x]

theorem solution : type_of% @OMA.S_mo_424660.main := by
  constructor
  · intro X Y _ _ e hbij l
    let T : (X →ᵇ ℝ) →ₗᵢ[ℝ] (Y →ᵇ ℝ) :=
      { toFun := fun f => f.compContinuous e
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        norm_map' := fun f => norm_compContinuous_of_surjective e hbij.2 f }
    exact exists_extension_isometry T l
  · refine ⟨evalDual CoarseReal (WithTopology.toTopology _ (0 : ℝ)),
      evalDual ℝ 0, evalDual ℝ 1, ?_, ?_, ?_, ?_⟩
    · intro heq
      let g : ℝ →ᵇ ℝ :=
        ⟨⟨fun x => min 1 (max 0 x), continuous_const.min (continuous_const.max continuous_id)⟩,
          ⟨1, fun x y => by
            rw [Real.dist_eq]
            have hx0 : 0 ≤ min 1 (max 0 x) := le_min zero_le_one (le_max_left 0 x)
            have hx1 : min 1 (max 0 x) ≤ 1 := min_le_left 1 _
            have hy0 : 0 ≤ min 1 (max 0 y) := le_min zero_le_one (le_max_left 0 y)
            have hy1 : min 1 (max 0 y) ≤ 1 := min_le_left 1 _
            rw [abs_le]
            constructor <;> linarith⟩⟩
      have h01 := congrArg (fun φ : StrongDual ℝ (ℝ →ᵇ ℝ) => φ g) heq
      simp [evalDual, g] at h01
    · intro f
      constructor
      · exact coarse_const f _ _
      · exact coarse_const f _ _
    · rw [norm_evalDual, norm_evalDual]
    · rw [norm_evalDual, norm_evalDual]

end OMA.P_mo_424660

theorem OMA.solution : type_of% @OMA.S_mo_424660.main :=
  OMA.P_mo_424660.solution
