import OMAStatements.S_mo_507618

open Set Filter OMA.S_mo_507618
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_507618.main := by
  intro 𝕜 _
  constructor
  · intro ι _ _ _ H _ _ T hT _ _
    let C : Submodule 𝕜 (lp H ∞) :=
      { carrier := {x | ∀ i j h, T i j h (x j) = x i}
        zero_mem' := by simp
        add_mem' := by
          intro x y hx hy i j h
          change T i j h (x j + y j) = x i + y i
          rw [map_add, hx i j h, hy i j h]
        smul_mem' := by
          intro r x hx i j h
          change T i j h (r • x j) = r • x i
          rw [map_smul, hx i j h] }
    letI : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    let eval (i : ι) : lp H ∞ →L[𝕜] H i := lp.evalCLM 𝕜 H ∞ i
    have hc : IsClosed (C : Set (lp H ∞)) := by
      change IsClosed {x : lp H ∞ | ∀ i j h, T i j h (x j) = x i}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
        isClosed_eq ((T i j h).continuous.comp (eval j).continuous) (eval i).continuous
    let π (i : ι) : C →L[𝕜] H i := (eval i).comp C.subtypeL
    have tendNorm (x : C) :
        Tendsto (fun i : ι => ‖(x : lp H ∞) i‖) atTop (𝓝 ‖x‖) := by
      change Tendsto _ atTop (𝓝 ‖(x : lp H ∞)‖)
      rw [lp.norm_eq_ciSup]
      apply tendsto_atTop_ciSup
      · intro i j h
        calc
          ‖(x : lp H ∞) i‖ = ‖T i j h ((x : lp H ∞) j)‖ :=
            congrArg norm (x.property i j h).symm
          _ ≤ _ := hT i j h _
      · exact (memℓp_infty_iff.mp x.val.property)
    have hpar (x y : C) :
        ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ =
          2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
      have hp := ((tendNorm (x + y)).mul (tendNorm (x + y))).add
        ((tendNorm (x - y)).mul (tendNorm (x - y)))
      have hq := (tendsto_const_nhds (x := (2 : ℝ))).mul
        (((tendNorm x).mul (tendNorm x)).add ((tendNorm y).mul (tendNorm y)))
      have hfun : ∀ i : ι,
          ‖((x + y : C) : lp H ∞) i‖ * ‖((x + y : C) : lp H ∞) i‖ +
              ‖((x - y : C) : lp H ∞) i‖ * ‖((x - y : C) : lp H ∞) i‖ =
          2 * (‖(x : lp H ∞) i‖ * ‖(x : lp H ∞) i‖ +
            ‖(y : lp H ∞) i‖ * ‖(y : lp H ∞) i‖) := fun i =>
        parallelogram_law_with_norm_mul 𝕜 ((x : lp H ∞) i) ((y : lp H ∞) i)
      exact tendsto_nhds_unique hp (hq.congr (fun i => (hfun i).symm))
    letI : InnerProductSpace 𝕜 C := InnerProductSpace.ofNorm 𝕜 hpar
    refine ⟨C, inferInstance, inferInstance, π, ?_, ?_, ?_, ?_⟩
    · intro hComplete
      letI : ∀ i, CompleteSpace (H i) := hComplete
      exact hc.isComplete.completeSpace_coe
    · intro i x
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.val i
    · intro i j h x
      exact x.property i j h
    · intro X _ _ f hf hcoh
      let v (x : X) : C :=
        ⟨⟨fun i => f i x, memℓp_infty ⟨‖x‖, fun _ ⟨i, hi⟩ => hi ▸ hf i x⟩⟩, fun i j h => hcoh i j h x⟩
      have hv (x : X) : ‖v x‖ ≤ ‖x‖ :=
        lp.norm_le_of_forall_le (norm_nonneg _) (fun i => hf i x)
      let V : X →ₗ[𝕜] C :=
        { toFun := v
          map_add' x y := by
            apply Subtype.ext
            apply lp.ext
            funext i
            exact map_add (f i) _ _
          map_smul' r x := by
            apply Subtype.ext
            apply lp.ext
            funext i
            exact map_smul (f i) _ _ }
      let u := V.mkContinuous 1 (fun x => by
        change ‖v x‖ ≤ 1 * ‖x‖
        simpa only [one_mul] using hv x)
      refine ⟨u, ⟨hv, fun i x => rfl⟩, ?_⟩
      rintro w ⟨_, hw⟩
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      apply lp.ext
      funext i
      exact hw i x
  · rintro ⟨L, _, _, p, q, hp, hq, h⟩
    let id := ContinuousLinearMap.id 𝕜 𝕜
    have hid : IsContraction id := fun _ => le_rfl
    have hid' : IsContraction (-id) := fun x => by simp [id]
    obtain ⟨U, hU, hUP⟩ := h id id hid hid
    obtain ⟨V, hV, hVP⟩ := h id (-id) hid hid'
    let x := U 1
    let y := V 1
    have hx : ‖x‖ ≤ 1 := by simpa using hU 1
    have hy : ‖y‖ ≤ 1 := by simpa using hV 1
    have hplus : 2 ≤ ‖x + y‖ := by
      have hpx : p x = 1 := (hUP 1).1
      have hpy : p y = 1 := (hVP 1).1
      have hz := hp (x + y)
      rw [map_add, hpx, hpy, ← two_mul, mul_one, RCLike.norm_two] at hz
      exact hz
    have hminus : 2 ≤ ‖x - y‖ := by
      have hqx : q x = 1 := (hUP 1).2
      have hqy : q y = -1 := by simpa [id] using (hVP 1).2
      have hz := hq (x - y)
      rw [map_sub, hqx, hqy, sub_neg_eq_add, ← two_mul, mul_one, RCLike.norm_two] at hz
      exact hz
    have sqPlus : (2 : ℝ)^2 ≤ ‖x + y‖^2 := by gcongr
    have sqMinus : (2 : ℝ)^2 ≤ ‖x - y‖^2 := by gcongr
    have sqX : ‖x‖^2 ≤ (1 : ℝ)^2 := by gcongr
    have sqY : ‖y‖^2 ≤ (1 : ℝ)^2 := by gcongr
    linarith only [sqPlus, sqMinus, sqX, sqY, parallelogram_law_with_norm 𝕜 x y]
