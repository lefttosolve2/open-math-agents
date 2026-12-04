import OMAStatements.S_mo_450876

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace OMA.X_mo_450876

open OMA.S_mo_450876

private abbrev C := cantorSet
private abbrev G := ℕ → ZMod 2
private abbrev B := ℕ → ℕ

private noncomputable def e : C ≃ₜ G :=
  cantorSetHomeomorphNatToBool.trans (Homeomorph.piCongrRight fun _ =>
    (finTwoEquiv : Fin 2 ≃ Bool).symm.toHomeomorphOfDiscrete)

private theorem not_countable_G : ¬ Countable G := by
  intro hc
  obtain ⟨f, hf⟩ := exists_surjective_nat G
  obtain ⟨n, hn⟩ := hf (fun k => f k k + 1)
  exact one_ne_zero (add_left_cancel ((congrFun hn n).symm.trans (add_zero (f n n)).symm))

private theorem not_countable_B : ¬ Countable B := by
  intro hc
  obtain ⟨f, hf⟩ := exists_surjective_nat B
  obtain ⟨n, hn⟩ := hf (fun k => f k k + 1)
  have h := congrFun hn n
  omega

private noncomputable def b : G ≃ᵐ B :=
  PolishSpace.measurableEquivOfNotCountable not_countable_G not_countable_B

private noncomputable def haar : ProbabilityMeasure G := by
  let K : PositiveCompacts G := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  exact ⟨Measure.addHaarMeasure K, ⟨Measure.addHaarMeasure_self (K₀ := K)⟩⟩

private noncomputable def μ : ProbabilityMeasure C :=
  haar.map e.symm.continuous.measurable.aemeasurable

private noncomputable def φ (z : C × C) : B := b (e z.2 - e z.1)

private theorem φ_meas : Measurable φ :=
  b.measurable.comp ((e.continuous.measurable.comp measurable_snd).sub
    (e.continuous.measurable.comp measurable_fst))

private theorem dirac_in_image (z : B) :
    ∃ ν ∈ couplings μ μ, ν.map φ_meas.aemeasurable = diracProba z := by
  let a := b.symm z
  let F : G → C × C := fun x => (e.symm x, e.symm (a + x))
  have hF : Measurable F := e.symm.continuous.measurable.prodMk
    (e.symm.continuous.measurable.comp (measurable_const.add measurable_id))
  let ν := haar.map hF.aemeasurable
  have h₁ : Prod.fst ∘ F = e.symm := rfl
  have hAdd : Measurable (fun x : G => a + x) := measurable_const.add measurable_id
  have h₂ : Prod.snd ∘ F = e.symm ∘ (fun x => a + x) := rfl
  have h₃ : φ ∘ F = fun _ => z := by
    funext x
    simp [φ, F, a]
  refine ⟨ν, ⟨?_, ?_⟩, ?_⟩
  · change Measure.map Prod.fst (Measure.map F (haar : Measure G)) = (μ : Measure C)
    rw [Measure.map_map measurable_fst hF, h₁]
    rfl
  · change Measure.map Prod.snd (Measure.map F (haar : Measure G)) = (μ : Measure C)
    rw [Measure.map_map measurable_snd hF, h₂,
      ← Measure.map_map e.symm.continuous.measurable hAdd]
    let : (haar : Measure G).IsAddLeftInvariant := by
      exact Measure.isAddLeftInvariant_addHaarMeasure _
    rw [(measurePreserving_add_left (haar : Measure G) a).map_eq]
    rfl
  · apply Subtype.ext
    change Measure.map φ (Measure.map F (haar : Measure G)) = Measure.dirac z
    rw [Measure.map_map φ_meas hF, h₃]
    simp

private theorem no_dirac_cover (K : ℕ → Set (ProbabilityMeasure B)) (hK : ∀ n, IsCompact (K n))
    (hc : ∀ z : B, diracProba z ∈ ⋃ n, K n) : False := by
  let : MetricSpace B := PiNat.metricSpaceNatNat
  have ht (n : ℕ) := isTightMeasureSet_of_isCompact_closure (hK n).closure
  choose S hS hSm using fun n =>
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (ht n)) (1 / 2)
      (ENNReal.div_pos (by simp) (by simp))
  have hfin (n : ℕ) : ((fun z : B => z n) '' S n).Finite :=
    ((hS n).image (continuous_apply n)).finite DiscreteTopology.isDiscrete
  choose y hy using fun n => (hfin n).exists_notMem
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hc y)
  have hnot : y ∉ S n := fun h => hy n ⟨y, h, rfl⟩
  have hd := hSm n (diracProba y : Measure B) ⟨diracProba y, hn, rfl⟩
  rw [diracProba_toMeasure_apply_of_mem (show y ∈ (S n)ᶜ from hnot)] at hd
  exact (not_le_of_gt (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) hd

end OMA.X_mo_450876

open OMA.S_mo_450876 OMA.X_mo_450876 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450876.main) := by
  intro h
  let : PolishSpace C := isClosed_cantorSet.polishSpace
  let t0 : TopologicalSpace (C × C) := inferInstance
  have hp0 : @PolishSpace (C × C) t0 := inferInstance
  obtain ⟨τ', hle, hcont, hp⟩ := @Measurable.exists_continuous (C × C) B t0 hp0
    inferInstance inferInstance inferInstance inferInstance inferInstance φ inferInstance φ_meas
  have hb : @BorelSpace (C × C) τ' inferInstance := by
    constructor
    rw [borel_eq_borel_of_le hp hp0 hle]
    exact BorelSpace.measurable_eq
  obtain ⟨K, hK, heq⟩ := h cantorSet cantorSet isClosed_cantorSet isClosed_cantorSet
    τ' (show τ' ≤ τ' from le_rfl) hp hb μ μ
  let : TopologicalSpace (C × C) := τ'
  let : BorelSpace (C × C) := hb
  let q : ProbabilityMeasure (C × C) → ProbabilityMeasure B :=
    fun ν => ν.map φ_meas.aemeasurable
  have hq : Continuous q := ProbabilityMeasure.continuous_map hcont
  refine no_dirac_cover (fun n => q '' K n) (fun n => (hK n).image hq) (fun z => ?_)
  obtain ⟨ν, hν, hφ⟩ := dirac_in_image z
  rcases mem_iUnion.mp (heq ▸ hν) with ⟨n, hn⟩
  exact mem_iUnion.mpr ⟨n, ν, hn, hφ⟩
