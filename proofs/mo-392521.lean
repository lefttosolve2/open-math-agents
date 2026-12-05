import OMAStatements.S_mo_392521

open MeasureTheory

namespace OMA.Aux

theorem key {G : Type*} [Group G] (N H : Subgroup G) [N.Normal] (a b : G) :
    (((a : G ⧸ N) : (G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)) = ((b : G ⧸ N) : _)) ↔
      ((a : G ⧸ (H ⊔ N : Subgroup G)) = b) := by
  rw [QuotientGroup.eq, QuotientGroup.eq]
  have h1 : ((a : G ⧸ N))⁻¹ * (b : G ⧸ N) = QuotientGroup.mk' N (a⁻¹ * b) := by simp
  rw [h1, ← Subgroup.mem_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk']

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_392521.main := by
  intro G _ _ _ N H _ Q
  let f : G ⧸ N → G ⧸ (H ⊔ N : Subgroup G) := fun x =>
    Quotient.liftOn' x (fun g => (g : G ⧸ (H ⊔ N : Subgroup G))) (by
      intro a b hab
      have : ((a : G ⧸ N) : (G ⧸ N) ⧸ Q) = ((b : G ⧸ N) : _) := by
        exact congrArg (QuotientGroup.mk (s := Q)) (Quotient.sound' hab)
      exact (OMA.Aux.key N H a b).1 this)
  let F : (G ⧸ N) ⧸ Q → G ⧸ (H ⊔ N : Subgroup G) := fun x =>
    Quotient.liftOn' x f (by
      intro x y hxy
      induction x using QuotientGroup.induction_on with | H a => ?_
      induction y using QuotientGroup.induction_on with | H b => ?_
      exact (OMA.Aux.key N H a b).1 (Quotient.sound' hxy))
  let B : G ⧸ (H ⊔ N : Subgroup G) → (G ⧸ N) ⧸ Q := fun x =>
    Quotient.liftOn' x (fun g => ((g : G ⧸ N) : (G ⧸ N) ⧸ Q)) (by
      intro a b hab
      exact (OMA.Aux.key N H a b).2 (Quotient.sound' hab))
  have hF : ∀ g : G, F ((g : G ⧸ N) : (G ⧸ N) ⧸ Q) = (g : G ⧸ (H ⊔ N : Subgroup G)) :=
    fun g => rfl
  have hB : ∀ g : G, B (g : G ⧸ (H ⊔ N : Subgroup G)) = ((g : G ⧸ N) : (G ⧸ N) ⧸ Q) :=
    fun g => rfl
  have hFc : Continuous F := by
    rw [(QuotientGroup.isQuotientMap_mk Q).continuous_iff]
    rw [(QuotientGroup.isQuotientMap_mk N).continuous_iff]
    exact QuotientGroup.continuous_mk (N := (H ⊔ N : Subgroup G))
  have hBc : Continuous B := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    exact (QuotientGroup.continuous_mk (N := Q)).comp (QuotientGroup.continuous_mk (N := N))
  let e : ((G ⧸ N) ⧸ Q) ≃ₜ (G ⧸ (H ⊔ N : Subgroup G)) :=
    { toFun := F
      invFun := B
      left_inv := by
        intro x
        induction x using QuotientGroup.induction_on with | H y => ?_
        induction y using QuotientGroup.induction_on with | H g => ?_
        rfl
      right_inv := by
        intro x
        induction x using QuotientGroup.induction_on with | H g => ?_
        rfl
      continuous_toFun := hFc
      continuous_invFun := hBc }
  have hsmul : ∀ (g : G) (x : (G ⧸ N) ⧸ Q), e (QuotientGroup.mk' N g • x) = g • e x := by
    intro g x
    induction x using QuotientGroup.induction_on with | H y => ?_
    induction y using QuotientGroup.induction_on with | H a => ?_
    rfl
  refine ⟨e, fun g => rfl, hsmul, ?_⟩
  let mA : MeasurableSpace ((G ⧸ N) ⧸ Q) := borel _
  let mB : MeasurableSpace (G ⧸ (H ⊔ N : Subgroup G)) := borel _
  have : BorelSpace ((G ⧸ N) ⧸ Q) := ⟨rfl⟩
  have : BorelSpace (G ⧸ (H ⊔ N : Subgroup G)) := ⟨rfl⟩
  intro μ hμ
  have hem : Measurable e := e.continuous.measurable
  refine ⟨μ.map e, ?_, ⟨hem, rfl⟩, ?_⟩
  · refine ⟨fun g S hS => ?_⟩
    have hc : Measurable (fun x : G ⧸ (H ⊔ N : Subgroup G) => g • x) :=
      (continuous_const_smul g).measurable
    rw [Measure.map_apply hem (hc hS), Measure.map_apply hem hS]
    have : e ⁻¹' ((fun x => g • x) ⁻¹' S) =
        (fun x => QuotientGroup.mk' N g • x) ⁻¹' (e ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage]
      rw [hsmul]
    rw [this]
    exact SMulInvariantMeasure.measure_preimage_smul _ (hem hS)
  · rw [Measure.map_apply hem MeasurableSet.univ, Set.preimage_univ]
