import OMAStatements.S_mo_392521

namespace OMA.P_mo_392521
open OMA.S_mo_392521 MeasureTheory

theorem solution : ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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
            ν Set.univ = μ Set.univ := by
  intro G _ _ _ N H _
  dsimp only
  let Q : Subgroup (G ⧸ N) := H.map (QuotientGroup.mk' N)
  let π₁ : G → G ⧸ N := QuotientGroup.mk
  let π₂ : (G ⧸ N) → ((G ⧸ N) ⧸ Q) := QuotientGroup.mk
  let π : G → G ⧸ (H ⊔ N : Subgroup G) := QuotientGroup.mk
  have hrel : ∀ a b : G, (π₂ (π₁ a) = π₂ (π₁ b)) ↔ (π a = π b) := by
    intro a b
    rw [QuotientGroup.eq, QuotientGroup.eq]
    change (QuotientGroup.mk' N (a⁻¹ * b)) ∈ Q ↔ a⁻¹ * b ∈ H ⊔ N
    constructor
    · rintro ⟨h, hh, heq⟩
      have hmemN : h⁻¹ * (a⁻¹ * b) ∈ N := by
        rw [← QuotientGroup.eq]
        exact heq
      have heq' : a⁻¹ * b = h * (h⁻¹ * (a⁻¹ * b)) := by group
      rw [heq']
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hmemN)
    · intro hmem
      have hle : H ⊔ N ≤ Q.comap (QuotientGroup.mk' N) := sup_le
        (fun h hh => ⟨h, hh, rfl⟩)
        (fun n hn => by
          change (QuotientGroup.mk n : G ⧸ N) ∈ Q
          rw [(QuotientGroup.eq_one_iff n).mpr hn]
          exact Q.one_mem)
      exact hle hmem
  let toFun : ((G ⧸ N) ⧸ Q) → G ⧸ (H ⊔ N : Subgroup G) :=
    Quotient.lift (Quotient.lift π (fun a b hab => by
      have : π₁ a = π₁ b := Quotient.sound hab
      exact (hrel a b).mp (congrArg π₂ this))) (fun x y hxy => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      exact (hrel a b).mp (Quotient.sound hxy))
  let invFun : (G ⧸ (H ⊔ N : Subgroup G)) → ((G ⧸ N) ⧸ Q) :=
    Quotient.lift (fun g => π₂ (π₁ g)) (fun a b hab => (hrel a b).mpr (Quotient.sound hab))
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    rfl
  have hright : Function.RightInverse invFun toFun := by
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    rfl
  have hcont_to : Continuous toFun := by
    rw [isQuotientMap_quotient_mk'.continuous_iff, isQuotientMap_quotient_mk'.continuous_iff]
    exact continuous_quotient_mk'
  have hcont_inv : Continuous invFun := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact continuous_quotient_mk'.comp continuous_quotient_mk'
  let e : ((G ⧸ N) ⧸ Q) ≃ₜ (G ⧸ (H ⊔ N : Subgroup G)) := {
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv
  }
  have he_mk : ∀ g : G, e (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)) = QuotientGroup.mk g :=
    fun _ => rfl
  have he_smul : ∀ (g : G) (x : (G ⧸ N) ⧸ Q), e (QuotientGroup.mk' N g • x) = g • e x := by
    intro g x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    rfl
  refine ⟨e, he_mk, he_smul, fun μ hμ => ?_⟩
  let _ : MeasurableSpace ((G ⧸ N) ⧸ Q) := borel ((G ⧸ N) ⧸ Q)
  let _ : MeasurableSpace (G ⧸ (H ⊔ N : Subgroup G)) := borel (G ⧸ (H ⊔ N : Subgroup G))
  have : BorelSpace ((G ⧸ N) ⧸ Q) := ⟨rfl⟩
  have : BorelSpace (G ⧸ (H ⊔ N : Subgroup G)) := ⟨rfl⟩
  let ν : Measure (G ⧸ (H ⊔ N : Subgroup G)) := μ.map e
  have hmp : MeasurePreserving e μ ν := ⟨e.continuous.measurable, rfl⟩
  refine ⟨ν, ?_, hmp, ?_⟩
  · constructor
    intro g s hs
    have hpre : (g • ·) ⁻¹' s = e.symm ⁻¹' ((QuotientGroup.mk' N g • ·) ⁻¹' (e ⁻¹' s)) := by
      ext z
      simp only [Set.mem_preimage]
      have hz : e (QuotientGroup.mk' N g • e.symm z) = g • z := by
        rw [he_smul, e.apply_symm_apply]
      rw [hz]
    have hmap : ν ((g • ·) ⁻¹' s) = μ (e ⁻¹' ((g • ·) ⁻¹' s)) :=
      Measure.map_apply e.continuous.measurable (hs.preimage (continuous_const_smul g).measurable)
    rw [hmap]
    have hpre2 : e ⁻¹' ((g • ·) ⁻¹' s) = (QuotientGroup.mk' N g • ·) ⁻¹' (e ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, he_smul]
    rw [hpre2, hμ.measure_preimage_smul (QuotientGroup.mk' N g) (hs.preimage e.continuous.measurable)]
    exact (Measure.map_apply e.continuous.measurable hs).symm
  · rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ, Set.preimage_univ]

end OMA.P_mo_392521

theorem OMA.solution : type_of% @OMA.S_mo_392521.main := OMA.P_mo_392521.solution
