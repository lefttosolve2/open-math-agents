import OMAStatements.S_mo_392521
open OMA.S_mo_392521
open MeasureTheory
namespace OMAAux_S_mo_392521
open MeasureTheory
theorem main_aux : ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N H : Subgroup G) [N.Normal],
    let Q := H.map (QuotientGroup.mk' N)
    ∃ e : ((G ⧸ N) ⧸ Q) ≃ₜ (G ⧸ (H ⊔ N : Subgroup G)),
      (∀ g : G, e (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)) = QuotientGroup.mk g) ∧
      (∀ (g : G) (x : (G ⧸ N) ⧸ Q), e (QuotientGroup.mk' N g • x) = g • e x) ∧
      letI := borel ((G ⧸ N) ⧸ Q)
      letI := borel (G ⧸ (H ⊔ N : Subgroup G))
      ∀ μ : Measure ((G ⧸ N) ⧸ Q), SMulInvariantMeasure (G ⧸ N) _ μ →
        ∃ ν : Measure (G ⧸ (H ⊔ N : Subgroup G)),
          SMulInvariantMeasure G _ ν ∧ MeasurePreserving e μ ν ∧
            ν Set.univ = μ Set.univ  := by
  intro G _ _ _ N H _ Q
  let f : G ⧸ N → G ⧸ (H ⊔ N : Subgroup G) :=
    Quotient.map' id (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact Subgroup.mem_sup_right hab)
  have hf : ∀ g : G, f (QuotientGroup.mk g) = QuotientGroup.mk g := fun g => rfl
  have hfc : Continuous f := continuous_id.quotient_map' _
  have hwd : ∀ a b : G ⧸ N, QuotientGroup.leftRel Q a b → f a = f b := by
    intro a b hab
    induction a using QuotientGroup.induction_on with
    | H g =>
      induction b using QuotientGroup.induction_on with
      | H g' =>
        rw [QuotientGroup.leftRel_apply] at hab
        obtain ⟨h, hh, he⟩ := hab
        rw [hf, hf, QuotientGroup.eq]
        have : QuotientGroup.mk (s := N) h = QuotientGroup.mk (g⁻¹ * g') := he
        rw [QuotientGroup.eq] at this
        have h1 : h * (h⁻¹ * (g⁻¹ * g')) ∈ H ⊔ N :=
          mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right this)
        rwa [mul_inv_cancel_left] at h1
  let F : (G ⧸ N) ⧸ Q → G ⧸ (H ⊔ N : Subgroup G) := fun x => Quotient.liftOn' x f hwd
  have hF : ∀ g : G, F (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)) = QuotientGroup.mk g :=
    fun g => rfl
  have hFc : Continuous F := hfc.quotient_liftOn' hwd
  let k : G → (G ⧸ N) ⧸ Q := fun g => QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)
  have hkc : Continuous k := continuous_quotient_mk'.comp continuous_quotient_mk'
  have hwd' : ∀ a b : G, QuotientGroup.leftRel (H ⊔ N) a b → k a = k b := by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    obtain ⟨h, hh, n, hn, he⟩ := Subgroup.mem_sup_of_normal_right.mp hab
    show QuotientGroup.mk (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk (QuotientGroup.mk b : G ⧸ N)
    rw [QuotientGroup.eq]
    refine ⟨h, hh, ?_⟩
    show QuotientGroup.mk (s := N) h = (QuotientGroup.mk a)⁻¹ * QuotientGroup.mk b
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq, ← he, inv_mul_cancel_left]
    exact hn
  let K : G ⧸ (H ⊔ N : Subgroup G) → (G ⧸ N) ⧸ Q := fun x => Quotient.liftOn' x k hwd'
  have hKc : Continuous K := hkc.quotient_liftOn' hwd'
  have hK : ∀ g : G, K (QuotientGroup.mk g) = k g := fun g => rfl
  let e : ((G ⧸ N) ⧸ Q) ≃ₜ (G ⧸ (H ⊔ N : Subgroup G)) :=
    { toFun := F
      invFun := K
      left_inv := by
        intro x
        induction x using QuotientGroup.induction_on with
        | H a =>
          induction a using QuotientGroup.induction_on with
          | H g => rfl
      right_inv := by
        intro x
        induction x using QuotientGroup.induction_on with
        | H g => rfl
      continuous_toFun := hFc
      continuous_invFun := hKc }
  have heq : ∀ (g : G) (x : (G ⧸ N) ⧸ Q), e (QuotientGroup.mk' N g • x) = g • e x := by
    intro g x
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction a using QuotientGroup.induction_on with
      | H g' => rfl
  refine ⟨e, hF, heq, ?_⟩
  letI := borel ((G ⧸ N) ⧸ Q)
  letI := borel (G ⧸ (H ⊔ N : Subgroup G))
  haveI : BorelSpace ((G ⧸ N) ⧸ Q) := ⟨rfl⟩
  haveI : BorelSpace (G ⧸ (H ⊔ N : Subgroup G)) := ⟨rfl⟩
  intro μ hμ
  have hm : Measurable e := e.continuous.measurable
  refine ⟨μ.map e, ?_, ⟨hm, rfl⟩, ?_⟩
  · constructor
    intro g s hs
    have hsm : Measurable (fun x : G ⧸ (H ⊔ N : Subgroup G) => g • x) :=
      (continuous_const_smul g).measurable
    rw [Measure.map_apply hm (hsm hs), Measure.map_apply hm hs]
    have : e ⁻¹' ((fun x => g • x) ⁻¹' s) =
        (fun x => (QuotientGroup.mk' N g) • x) ⁻¹' (e ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, heq]
    rw [this]
    exact hμ.measure_preimage_smul (QuotientGroup.mk' N g) (hm hs)
  · rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
end OMAAux_S_mo_392521

theorem OMA.solution : type_of% @OMA.S_mo_392521.main := by exact @OMAAux_S_mo_392521.main_aux
