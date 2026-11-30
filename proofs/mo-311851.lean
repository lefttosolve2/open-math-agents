import OMAStatements.S_mo_311851

namespace WeakMeasureAux

open scoped ZeroAtInfty
open MeasureTheory

lemma regular_of_le {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν μdom : Measure Y}
    [IsFiniteMeasure μdom] [μdom.InnerRegular] (h : ν ≤ μdom) : ν.Regular := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le _ h
  have : ν.InnerRegular := by
    constructor
    intro E hE r hr
    obtain ⟨K, hKE, hK, hε⟩ := hE.exists_isCompact_sdiff_lt (μ := μdom)
      (measure_ne_top _ _) (tsub_pos_iff_lt.mpr hr).ne'
    refine ⟨K, hKE, hK, lt_of_not_ge (fun hKr => ?_)⟩
    have hKmeas := hK.isClosed.measurableSet
    have hdiff : ν (E \ K) < ν E - r := (h _).trans_lt hε
    rw [measure_sdiff hKE hKmeas.nullMeasurableSet (measure_ne_top _ _)] at hdiff
    exact (tsub_le_tsub_left hKr _).not_gt hdiff
  infer_instance

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]
  (A : Submodule 𝕜 C₀(X, 𝕜))

lemma norm_eval_le (a : A) (x : X) : ‖a.val x‖ ≤ ‖a‖ := by
  change ‖a.val.toBCF x‖ ≤ ‖a.val.toBCF‖
  simpa using BoundedContinuousFunction.norm_coe_le_norm a.val.toBCF x

noncomputable def evalDual (x : X) : StrongDual 𝕜 A := by
  let f : A →ₗ[𝕜] 𝕜 :=
    { toFun := fun a => (a.val : C₀(X, 𝕜)) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨f, ?_⟩
  exact (BoundedContinuousFunction.evalCLM 𝕜 x).continuous.comp
    (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp continuous_subtype_val)

noncomputable def evalEmbed : A →ₗ[𝕜] C(WeakDual 𝕜 A, 𝕜) where
  toFun a := ⟨fun ℓ => ℓ a, WeakBilin.eval_continuous (topDualPairing 𝕜 A) a⟩
  map_add' a b := by
    ext ℓ
    exact map_add ℓ a b
  map_smul' c a := by
    ext ℓ
    exact map_smul ℓ c a

lemma evalEmbed_injective : Function.Injective (evalEmbed A) := by
  intro a b hab
  apply Subtype.ext
  ext x
  exact DFunLike.congr_fun hab (evalDual A x).toWeakDual

end WeakMeasureAux

open WeakMeasureAux MeasureTheory in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_311851.main := by
  intro X 𝕜 _ _ _ _ _ _ A _
  refine ⟨evalEmbed A, evalEmbed_injective A, fun _ _ => rfl, ?_⟩
  let S : Set (WeakDual 𝕜 A) := {ℓ | ∀ a : A, ‖ℓ a‖ ≤ ‖a‖}
  have hS : IsClosed S := by
    change IsClosed {ℓ : WeakDual 𝕜 A | ∀ a : A, ‖ℓ a‖ ≤ ‖a‖}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a =>
      isClosed_Iic.preimage (WeakBilin.eval_continuous (topDualPairing 𝕜 A) a).norm
  let δ : C(X, S) :=
    ⟨fun x => ⟨(evalDual A x).toWeakDual, fun a => norm_eval_le A a x⟩,
      by
        apply Continuous.subtype_mk
        apply WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 A)
        intro a
        exact a.val.continuous⟩
  refine ⟨S, hS, δ, fun _ _ => rfl, ?_⟩
  dsimp only
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  intro F μ hfin hreg _ hF
  let ν := μ.map δ
  have hδ := δ.continuous.measurable
  have : IsFiniteMeasure (μ.variation.map δ) := Measure.isFiniteMeasure_map _ _
  have : (μ.variation.map δ).InnerRegular := Measure.InnerRegular.map_of_continuous δ.continuous
  refine ⟨ν, regular_of_le (VectorMeasure.variation_map_le (μ := μ) (φ := δ)), ?_, ?_⟩
  · exact fun E hE => VectorMeasure.map_apply μ hδ hE
  · intro a
    rw [hF a]
    have hc : Continuous (fun s : S => evalEmbed A a s.val) :=
      (evalEmbed A a).continuous.comp continuous_subtype_val
    have hint : μ.Integrable (fun x => a.val x) :=
      Integrable.of_bound a.val.continuous.aestronglyMeasurable ‖a‖
        (Filter.Eventually.of_forall (norm_eval_le A a))
    exact (VectorMeasure.integral_map hδ hc.aestronglyMeasurable hint).symm
