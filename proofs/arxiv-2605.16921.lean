import OMAStatements.S_arxiv_2605_16921

namespace OMA.S_arxiv_2605_16921

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private theorem measurable_count {d : ℕ} (B : Set (Point d)) (hB : MeasurableSet B) :
    Measurable (Configuration.count B) :=
  Measurable.of_comap_le (show MeasurableSpace.comap (Configuration.count B) inferInstance ≤
    ⨆ C : {C : Set (Point d) // MeasurableSet C},
      MeasurableSpace.comap (Configuration.count C.val) inferInstance from
      le_iSup (fun C : {C : Set (Point d) // MeasurableSet C} =>
        MeasurableSpace.comap (Configuration.count C.val) inferInstance) ⟨B, hB⟩)

private theorem measurable_configuration {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (f : Ω → Configuration d)
    (h : ∀ B, MeasurableSet B → Measurable (Configuration.count B ∘ f)) :
    Measurable f := by
  rw [measurable_iff_le_map]
  change (⨆ B : {B : Set (Point d) // MeasurableSet B},
    MeasurableSpace.comap (Configuration.count B.val) inferInstance) ≤ _
  apply iSup_le
  intro B
  exact measurable_iff_le_map.mp (measurable_comap_iff.mpr (h B.1 B.2))

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private abbrev Circle := AddCircle (1 : ℝ)

private def column (x : ℝ) : Point 1 := fun _ => x

private theorem column_eq (x : Point 1) : column (x 0) = x := by
  ext i
  fin_cases i
  rfl

private theorem column_injective : Function.Injective column :=
  fun _ _ h => congrFun h 0

private noncomputable def phase (u : Circle) : ℝ :=
  AddCircle.equivIco 1 0 u

private theorem phase_mem (u : Circle) : phase u ∈ Ico (0 : ℝ) 1 := by
  simpa [phase] using (AddCircle.equivIco (1 : ℝ) 0 u).property

private theorem coe_phase (u : Circle) : (phase u : Circle) = u :=
  AddCircle.coe_equivIco

private theorem measurable_phase : Measurable phase :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

private noncomputable def gridPoint (u : Circle) (k : ℤ) : Point 1 :=
  column (phase u + k)

private theorem grid_injective (u : Circle) : Function.Injective (gridPoint u) := by
  intro i j h
  have hh := column_injective h
  exact_mod_cast add_left_cancel hh

private theorem coe_grid (u : Circle) (k : ℤ) : ((gridPoint u k) 0 : Circle) = u := by
  have hk : ((k : ℝ) : Circle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp⟩
  change ((phase u + (k : ℝ) : ℝ) : Circle) = u
  rw [AddCircle.coe_add, coe_phase, hk, add_zero]

private def lattice (u : Circle) : Configuration 1 :=
  ⟨{x | (x 0 : Circle) = u}⟩

private theorem lattice_points (u : Circle) : (lattice u).points = range (gridPoint u) := by
  ext x
  constructor
  · intro hx
    change (x 0 : Circle) = u at hx
    have h : ((x 0 - phase u : ℝ) : Circle) = 0 := by
      rw [AddCircle.coe_sub, hx, coe_phase, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hk
    have heq : phase u + (k : ℝ) = x 0 := by linarith
    rw [gridPoint, heq, column_eq]
  · rintro ⟨k, rfl⟩
    exact coe_grid u k

private theorem measurable_grid (k : ℤ) : Measurable (fun u => gridPoint u k) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_phase.add_const _

private theorem measurable_lattice : Measurable lattice := by
  apply measurable_configuration
  intro B hB
  have hc (u : Circle) : (lattice u).count B =
      ∑' k : ℤ, (B.indicator (fun _ => (1 : ℝ≥0∞))) (gridPoint u k) := by
    rw [Configuration.count, lattice_points]
    have he := Set.encard_preimage_of_injective_subset_range (grid_injective u)
      (inter_subset_left : range (gridPoint u) ∩ B ⊆ range (gridPoint u))
    rw [← he, ← ENNReal.tsum_set_one]
    rw [tsum_subtype _ (fun _ : ℤ => (1 : ℝ≥0∞))]
    have hpre : gridPoint u ⁻¹' (range (gridPoint u) ∩ B) = gridPoint u ⁻¹' B := by
      ext k
      exact ⟨fun h => h.2, fun h => ⟨mem_range_self k, h⟩⟩
    rw [hpre]
    apply tsum_congr
    intro k
    by_cases hk : gridPoint u k ∈ B
    · rw [indicator_of_mem (show k ∈ gridPoint u ⁻¹' B from hk), indicator_of_mem hk]
    · rw [indicator_of_notMem (show k ∉ gridPoint u ⁻¹' B from hk), indicator_of_notMem hk]
  change Measurable (fun u => (lattice u).count B)
  simp_rw [hc]
  exact Measurable.tsum (fun k => (measurable_const.indicator hB).comp (measurable_grid k))

private theorem lattice_locallyFinite (u : Circle) : (lattice u).locallyFinite := by
  intro K hK
  have hcont : Continuous (fun x : Point 1 => x 0) := continuous_apply 0
  obtain ⟨l, hl⟩ := hK.bddBelow_image hcont.continuousOn
  obtain ⟨r, hr⟩ := hK.bddAbove_image hcont.continuousOn
  refine ((finite_Icc (a := ⌊l - phase u⌋) (b := ⌈r - phase u⌉)).image
    (gridPoint u)).subset ?_
  rw [lattice_points]
  rintro x ⟨⟨k, rfl⟩, hx⟩
  have h1 : l ≤ phase u + k := hl (mem_image_of_mem _ hx)
  have h2 : phase u + k ≤ r := hr (mem_image_of_mem _ hx)
  refine ⟨k, ⟨?_, ?_⟩, rfl⟩
  · exact_mod_cast (Int.floor_le (l - phase u)).trans (by linarith : l - phase u ≤ (k : ℝ))
  · exact_mod_cast (show (k : ℝ) ≤ r - phase u by linarith).trans (Int.le_ceil _)

private def empty : Configuration 1 := ⟨∅⟩

private noncomputable def law : Measure (Configuration 1) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac empty +
    (1 / 2 : ℝ≥0∞) • Measure.map lattice volume

private theorem law_apply {C : Set (Configuration 1)} (hC : MeasurableSet C) :
    law C = (1 / 2 : ℝ≥0∞) * (C.indicator (fun _ => 1)) empty +
      (1 / 2 : ℝ≥0∞) * volume (lattice ⁻¹' C) := by
  rw [law, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hC, Measure.map_apply measurable_lattice hC]
  rfl

private theorem law_probability : IsProbabilityMeasure law := by
  constructor
  rw [law_apply MeasurableSet.univ, preimage_univ, AddCircle.measure_univ]
  simpa only [indicator_of_mem (mem_univ _), ENNReal.ofReal_one, mul_one] using ENNReal.add_halves 1

private theorem measurable_locallyFinite :
    MeasurableSet {S : Configuration 1 | S.locallyFinite} := by
  have heq : {S : Configuration 1 | S.locallyFinite} =
      ⋂ n : ℕ, {S | S.count (Metric.closedBall 0 (n : ℝ)) < ∞} := by
    ext S
    simp only [mem_ofPred_eq, mem_iInter, Configuration.count, ENat.toENNReal_lt_top,
      encard_lt_top_iff]
    constructor
    · intro h n
      exact h _ (isCompact_closedBall _ _)
    · intro h K hK
      obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Point 1)
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact (h n).subset (inter_subset_inter_right _ (hr.trans (Metric.closedBall_subset_closedBall hn)))
  rw [heq]
  exact MeasurableSet.iInter fun n =>
    measurableSet_lt (measurable_count _ Metric.isClosed_closedBall.measurableSet) measurable_const

private theorem law_locallyFinite : ∀ᵐ S ∂law, S.locallyFinite := by
  rw [ae_iff]
  have hE : empty.locallyFinite := by simp [empty, Configuration.locallyFinite]
  have hP : lattice ⁻¹' {S : Configuration 1 | S.locallyFinite}ᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun u h => h (lattice_locallyFinite u))
  change law {S : Configuration 1 | S.locallyFinite}ᶜ = 0
  rw [law_apply measurable_locallyFinite.compl]
  change (1 / 2 : ℝ≥0∞) * ({S : Configuration 1 | ¬ S.locallyFinite}.indicator
    (fun _ => 1)) empty + (1 / 2 : ℝ≥0∞) * volume _ = 0
  rw [hP, indicator_of_notMem (show empty ∉ {S : Configuration 1 | ¬ S.locallyFinite}
    from not_not_intro hE)]
  simp

private def translate (b x : Point 1) : Point 1 := x + b

private theorem affine_one (b : Point 1) (S : Configuration 1) :
    (S.affine 1 b).points = translate b '' S.points := by
  simp only [Configuration.affine, Matrix.one_mulVec]
  rfl

private theorem measurable_translate (b : Point 1) :
    Measurable (Configuration.affine 1 b) := by
  apply measurable_configuration
  intro B hB
  have ht : Function.Injective (translate b) := fun _ _ h => add_right_cancel h
  have hb : Measurable (translate b) := measurable_id.add_const b
  have he : Configuration.count B ∘ Configuration.affine 1 b =
      Configuration.count (translate b ⁻¹' B) := by
    funext S
    simp only [Function.comp_apply, Configuration.count, affine_one,
      ← Set.image_inter_preimage, ht.encard_image]
  rw [he]
  exact measurable_count _ (hb hB)

private theorem translate_lattice (b : Point 1) (u : Circle) :
    Configuration.affine 1 b (lattice u) = lattice ((b 0 : Circle) + u) := by
  apply (show Function.Injective (fun S : Configuration 1 => S.points) from
    fun ⟨_⟩ ⟨_⟩ h => congrArg Configuration.mk h)
  dsimp only
  rw [affine_one]
  ext x
  change x ∈ translate b '' {y : Point 1 | (y 0 : Circle) = u} ↔
    (x 0 : Circle) = (b 0 : Circle) + u
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (y 0 : Circle) = u at hy
    change ((y 0 + b 0 : ℝ) : Circle) = _
    rw [AddCircle.coe_add, hy, add_comm]
  · intro hx
    refine ⟨x - b, ?_, sub_add_cancel x b⟩
    change ((x 0 - b 0 : ℝ) : Circle) = u
    rw [AddCircle.coe_sub, hx, add_comm, add_sub_cancel_right]

private theorem translate_empty (b : Point 1) : Configuration.affine 1 b empty = empty := by
  apply (show Function.Injective (fun S : Configuration 1 => S.points) from
    fun ⟨_⟩ ⟨_⟩ h => congrArg Configuration.mk h)
  dsimp only
  rw [affine_one]
  exact image_empty _

private theorem law_invariant : Invariant law := by
  intro A b hA
  have h : A = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.det_fin_one] using hA
  subst A
  have hpres := measurePreserving_add_left (volume : Measure Circle) (b 0 : Circle)
  have hcomp : Configuration.affine 1 b ∘ lattice = lattice ∘ ((b 0 : Circle) + ·) :=
    funext (translate_lattice b)
  rw [law, Measure.map_add _ _ (measurable_translate b), Measure.map_smul,
    Measure.map_smul, Measure.map_dirac' (measurable_translate b), translate_empty,
    Measure.map_map (measurable_translate b) measurable_lattice, hcomp,
    ← Measure.map_map measurable_lattice hpres.measurable, hpres.map_eq]

private def blocks (i : Fin 2) : Set (Point 1) :=
  (fun x => x 0) ⁻¹' Ico (i.val : ℝ) ((i.val : ℝ) + 1)

private theorem measurable_blocks (i : Fin 2) : MeasurableSet (blocks i) :=
  (measurable_pi_apply 0) measurableSet_Ico

private theorem blocks_disjoint : Pairwise (fun i j => Disjoint (blocks i) (blocks j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    rw [Set.disjoint_left]
    intro x hx hy
    simp [blocks] at hx hy
    linarith [hx.1, hx.2, hy.1, hy.2]

private theorem lattice_meets (u : Circle) (i : Fin 2) :
    ((lattice u).points ∩ blocks i).Nonempty := by
  refine ⟨gridPoint u (i.val : ℤ), coe_grid u _, ?_⟩
  change (i.val : ℝ) ≤ phase u + ((i.val : ℤ) : ℝ) ∧
    phase u + ((i.val : ℤ) : ℝ) < (i.val : ℝ) + 1
  push_cast
  exact ⟨by linarith [(phase_mem u).1], by linarith [(phase_mem u).2]⟩

private theorem count_eq_zero {d : ℕ} (B : Set (Point d)) (S : Configuration d) :
    S.count B = 0 ↔ S.points ∩ B = ∅ := by
  simp [Configuration.count]

private def zeroIn (i : Fin 2) : Set (Configuration 1) :=
  Configuration.count (blocks i) ⁻¹' {0}

private theorem measurable_zeroIn (i : Fin 2) : MeasurableSet (zeroIn i) :=
  measurable_count _ (measurable_blocks i) (measurableSet_singleton _)

private theorem empty_mem_zeroIn (i : Fin 2) : empty ∈ zeroIn i := by
  exact (count_eq_zero _ _).mpr (empty_inter _)

private theorem lattice_not_mem_zeroIn (i : Fin 2) (u : Circle) : lattice u ∉ zeroIn i :=
  fun h => (lattice_meets u i).ne_empty ((count_eq_zero _ _).mp h)

private theorem mass_half {C : Set (Configuration 1)} (hC : MeasurableSet C)
    (he : empty ∈ C) (hl : ∀ u, lattice u ∉ C) : law C = 1 / 2 := by
  have hpre : lattice ⁻¹' C = ∅ := Set.eq_empty_iff_forall_notMem.mpr hl
  rw [law_apply hC, hpre, indicator_of_mem he]
  simp

private theorem law_not_poisson : ¬ PoissonLaw law := by
  rintro ⟨η, _, _, h⟩
  have hind := h (blocks 0) (blocks 1) (measurable_blocks 0) (measurable_blocks 1)
    (blocks_disjoint (show (0 : Fin 2) ≠ 1 by decide))
  have he := hind.measure_inter_preimage_eq_mul {0} {0}
    (measurableSet_singleton _) (measurableSet_singleton _)
  change law (zeroIn 0 ∩ zeroIn 1) = law (zeroIn 0) * law (zeroIn 1) at he
  rw [mass_half ((measurable_zeroIn 0).inter (measurable_zeroIn 1))
    ⟨empty_mem_zeroIn 0, empty_mem_zeroIn 1⟩ (fun u h => lattice_not_mem_zeroIn 0 u h.1),
    mass_half (measurable_zeroIn 0) (empty_mem_zeroIn 0) (lattice_not_mem_zeroIn 0),
    mass_half (measurable_zeroIn 1) (empty_mem_zeroIn 1) (lattice_not_mem_zeroIn 1)] at he
  have hr := congrArg ENNReal.toReal he
  norm_num [ENNReal.toReal_mul] at hr

private theorem measurable_nonempty :
    MeasurableSet {S : Configuration 1 | S.points.Nonempty} := by
  have h : {S : Configuration 1 | S.points.Nonempty} =
      (Configuration.count univ ⁻¹' {0})ᶜ := by
    ext S
    simp [count_eq_zero, nonempty_iff_ne_empty]
  rw [h]
  exact (measurable_count _ MeasurableSet.univ (measurableSet_singleton _)).compl

private theorem law_no_coupling (ν : Measure (Configuration 1)) :
    ¬ MeetsInInvariantCoupling law ν := by
  rintro ⟨γ, _, hfst, _, _, hmeet⟩
  have hγ : ∀ᵐ z ∂γ, z.1.points.Nonempty :=
    hmeet.mono (fun _ h => h.mono inter_subset_left)
  have hpos : ∀ᵐ S ∂law, S.points.Nonempty := by
    rw [← hfst]
    exact (ae_map_iff measurable_fst.aemeasurable measurable_nonempty).mpr hγ
  rw [ae_iff] at hpos
  change law {S : Configuration 1 | S.points.Nonempty}ᶜ = 0 at hpos
  have he : empty ∈ {S : Configuration 1 | ¬ S.points.Nonempty} := by simp [empty]
  rw [mass_half measurable_nonempty.compl he (fun u h =>
    h ((lattice_meets u 0).mono inter_subset_left))] at hpos
  norm_num at hpos

end OMA.S_arxiv_2605_16921

open OMA.S_arxiv_2605_16921 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_16921.main) := by
  intro h
  rcases h 1 (by decide) law law_probability law_locallyFinite law_invariant with hp | ⟨ν, _, _, _, hn⟩
  · exact law_not_poisson hp
  · exact law_no_coupling ν hn
