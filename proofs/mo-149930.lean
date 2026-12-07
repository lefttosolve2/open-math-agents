import OMAStatements.S_mo_149930

/-!
# Noncompactness of continuous martingale laws with fixed marginals

A uniform random parameter selects the starting point of a short Brownian
time change or a constant clock. The resulting clock has the same cumulative
distribution at each fixed time for every ramp duration. Short ramps retain a
fixed positive probability of an appreciable increment. Compact subsets of the
path space have a common modulus of continuity, so the laws fail tightness.
-/


/-
Copyright (c) 2025, 2026 Rémy Degenne. All rights reserved.
Released under the Apache License, Version 2.0.
Authors: Rémy Degenne, Peter Pfaffelhuber
Adapted from Mathlib's ClosedCompactCylinders, AddContent.CompactSystem and
KolmogorovExtension for the pinned Mathlib version.
https://github.com/leanprover-community/mathlib4
-/

open Set
namespace MeasureTheory
variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

variable (X) in
/-- Cylinders with compact closed bases form a compact system. -/
theorem isCompactSystem_closedCompactCylinders : IsCompactSystem (closedCompactCylinders X) := by
  refine IsCompactSystem.of_nonempty_iInter fun C hC h_nonempty ↦ ?_
  classical
  let J n := closedCompactCylinders.finset (hC n)
  let K n := closedCompactCylinders.set (hC n)
  have hC_eq n : C n = cylinder (J n) (K n) := closedCompactCylinders.eq_cylinder (hC n)
  have hC_closed n : IsClosed (C n) := by
    rw [hC_eq]
    exact (closedCompactCylinders.isClosed (hC n)).preimage (Finset.continuous_restrict _)
  choose y hy using h_nonempty
  -- `T i` is the projection on coordinate `i` of the base of the first cylinder that depends on
  -- `i`. The points of the finite intersections can be modified to belong to the compact `pi T`.
  let T i : Set (X i) :=
    if h : ∃ n, i ∈ J n then (fun x ↦ x ⟨i, Nat.find_spec h⟩) '' K (Nat.find h) else {y 0 i}
  have hT_compact i : IsCompact (T i) := by
    simp only [T]
    split_ifs with h
    · exact (closedCompactCylinders.isCompact (hC _)).image (continuous_apply _)
    · exact isCompact_singleton
  have h_mem_T {i} (h : ∃ n, i ∈ J n) {x} (hx : x ∈ C (Nat.find h)) : x i ∈ T i := by
    simp only [T, h, ↓reduceDIte]
    rw [hC_eq, mem_cylinder] at hx
    exact ⟨_, hx, rfl⟩
  refine ((isCompact_univ_pi hT_compact).inter_iInter_nonempty C hC_closed fun u ↦ ?_).mono
    inter_subset_right
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ∈ u, n ≤ N := ⟨u.sup id, fun n hn ↦ Finset.le_sup (f := id) hn⟩
  let z : Π i, X i := fun i ↦ if ∃ n ≤ N, i ∈ J n then y N i
    else if h : ∃ n, i ∈ J n then y (Nat.find h) i else y 0 i
  refine ⟨z, fun i _ ↦ ?_, mem_iInter₂.mpr fun n hn ↦ ?_⟩
  · simp only [z]
    split_ifs with h₁ h₂
    · obtain ⟨n, hnN, hn⟩ := h₁
      exact h_mem_T ⟨n, hn⟩ (mem_dissipate.mp (hy N) _ ((Nat.find_min' _ hn).trans hnN))
    · exact h_mem_T h₂ (mem_dissipate.mp (hy _) _ le_rfl)
    · simp [T, h₂]
  · have : (J n).restrict z = (J n).restrict (y N) := by ext; simp [z]; grind
    rw [hC_eq, mem_cylinder, this, ← mem_cylinder, ← hC_eq]
    exact mem_dissipate.mp (hy N) _ (hN n hn)

end MeasureTheory

open Filter Set

open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} {C R : Set (Set α)} {s : ℕ → Set α}

/-- Let `m` be an additive content on a ring of sets `R`, inner regular with respect to a compact
system `C ⊆ R`: every set of `R` can be approximated from inside by sets of `C`. Then `m` is
continuous at `∅`: if `s` is a decreasing sequence of sets of `R` with empty intersection, then
`m (s n)` tends to `0`. -/
lemma tendsto_zero_of_innerRegular_addContent (hR : IsSetRing R) (m : AddContent ℝ≥0∞ R)
    (hs : ∀ n, s n ∈ R) (hs_anti : Antitone s) (hs_iInter : ⋂ n, s n = ∅)
    (hC : IsCompactSystem C) (hCR : C ⊆ R)
    (h_reg : ∀ A ∈ R, ∀ ε, 0 < ε → ∃ K ∈ C, K ⊆ A ∧ m (A \ K) ≤ ε) :
    Tendsto (fun n ↦ m (s n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_sum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  choose t ht_mem_C ht_subset ht using fun n ↦ h_reg (s n) (hs n) (δ n) (mod_cast hδ_pos n)
  have ht_mem n : t n ∈ R := hCR (ht_mem_C n)
  -- the sets `t n` have empty intersection, hence finitely many of them already do
  have ht_empty : ⋂ n, t n = ∅ := by
    apply subset_empty_iff.mp
    rw [← hs_iInter]
    exact iInter_mono ht_subset
  obtain ⟨N, hN⟩ := hC t ht_mem_C ht_empty
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hs_eq : dissipate s n = s n :=
    Subset.antisymm (dissipate_subset le_rfl) (subset_iInter₂ fun i hi ↦ hs_anti hi)
  calc m (s n) = m (dissipate s n \ dissipate t n) := by
        have htn : dissipate t n = ∅ := by
          apply subset_empty_iff.mp
          rw [← hN]
          exact antitone_dissipate hn
        rw [htn, sdiff_empty, hs_eq]
    _ ≤ m (⋃ i ≤ n, (s i \ t i)) := by
        refine addContent_mono hR.isSetSemiring
          (hR.sdiff_mem (hR.iInter_le_mem hs n) (hR.iInter_le_mem ht_mem n))
          (hR.iUnion_le_mem (fun i ↦ hR.sdiff_mem (hs i) (ht_mem i)) n) ?_
        rintro x ⟨hxs, hxt⟩
        simp only [mem_dissipate, not_forall, mem_iUnion, Set.mem_sdiff] at hxs hxt ⊢
        grind
    _ = m (⋃ i ∈ Finset.range (n + 1), (s i \ t i)) := by simp
    _ ≤ ∑ i ∈ Finset.range (n + 1), m (s i \ t i) :=
        addContent_biUnion_le hR fun i _ ↦ hR.sdiff_mem (hs i) (ht_mem i)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (δ i : ℝ≥0∞) := Finset.sum_le_sum fun i _ ↦ ht i
    _ ≤ ∑' i, (δ i : ℝ≥0∞) := ENNReal.sum_le_tsum _
    _ ≤ ε := hδ_sum.le

/-- An additive content with finite values on a ring of sets `R`, which is inner regular with
respect to a compact system `C ⊆ R`, is σ-additive. -/
lemma addContent_iUnion_eq_sum_of_innerRegular (hR : IsSetRing R) (m : AddContent ℝ≥0∞ R)
    (hm_ne_top : ∀ s ∈ R, m s ≠ ∞)
    (hC : IsCompactSystem C) (hCR : C ⊆ R)
    (h_reg : ∀ A ∈ R, ∀ ε, 0 < ε → ∃ K ∈ C, K ⊆ A ∧ m (A \ K) ≤ ε)
    ⦃f : ℕ → Set α⦄ (hf : ∀ i, f i ∈ R) (hUf : (⋃ i, f i) ∈ R)
    (h_disj : Pairwise (Function.onFun Disjoint f)) :
    m (⋃ i, f i) = ∑' i, m (f i) :=
  addContent_iUnion_eq_sum_of_tendsto_zero hR m hm_ne_top
    (fun _ hs hs_anti hs_iInter ↦
      tendsto_zero_of_innerRegular_addContent hR m hs hs_anti hs_iInter hC hCR h_reg)
    hf hUf h_disj

end MeasureTheory

open Set

open scoped ENNReal Function

namespace MeasureTheory

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ J : Finset ι, Measure (Π j : J, α j)}

section InnerRegular

variable [∀ i, TopologicalSpace (α i)] [∀ i, OpensMeasurableSpace (α i)]
  [∀ i, SecondCountableTopology (α i)] [∀ I, IsFiniteMeasure (P I)]

/-- If the measures `P J` are inner regular with respect to compact closed sets, then the content
`projectiveFamilyContent hP` is inner regular with respect to cylinders with compact closed
bases. -/
lemma innerRegular_projectiveFamilyContent (hP : IsProjectiveMeasureFamily P)
    (hP_inner : ∀ J, (P J).InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) MeasurableSet)
    {s : Set (Π i, α i)} (hs : s ∈ measurableCylinders α) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K ∈ closedCompactCylinders α, K ⊆ s ∧ projectiveFamilyContent hP (s \ K) ≤ ε := by
  obtain ⟨J, A, hA, rfl⟩ := (mem_measurableCylinders s).mp hs
  obtain ⟨K, hKA, ⟨hK_compact, hK_closed⟩, hK⟩ := (hP_inner J).exists_subset_lt_add
    ⟨isCompact_empty, isClosed_empty⟩ hA (measure_ne_top _ _) hε.ne'
  refine ⟨cylinder J K, cylinder_mem_closedCompactCylinders _ _ hK_closed hK_compact,
    preimage_mono hKA, ?_⟩
  rw [sdiff_cylinder_same, projectiveFamilyContent_cylinder _ (hA.diff hK_closed.measurableSet)]
  exact (measure_sdiff_lt_of_lt_add hK_closed.nullMeasurableSet hKA (measure_ne_top _ _) hK).le

/-- If the measures `P J` are inner regular with respect to compact closed sets, then the content
`projectiveFamilyContent hP` is σ-additive. -/
theorem projectiveFamilyContent_iUnion_eq_tsum_of_innerRegular (hP : IsProjectiveMeasureFamily P)
    (hP_inner : ∀ J, (P J).InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) MeasurableSet)
    ⦃f : ℕ → Set (Π i, α i)⦄ (hf : ∀ i, f i ∈ measurableCylinders α)
    (hf_Union : (⋃ i, f i) ∈ measurableCylinders α)
    (h_disj : Pairwise (Disjoint on f)) :
    projectiveFamilyContent hP (⋃ i, f i) = ∑' i, projectiveFamilyContent hP (f i) :=
  addContent_iUnion_eq_sum_of_innerRegular isSetRing_measurableCylinders
    (projectiveFamilyContent hP) (fun _ _ ↦ projectiveFamilyContent_ne_top hP)
    (isCompactSystem_closedCompactCylinders α)
    (fun _ ↦ mem_measurableCylinders_of_mem_closedCompactCylinders)
    (fun _ ↦ innerRegular_projectiveFamilyContent hP hP_inner) hf hf_Union h_disj

/-- If the measures `P J` are inner regular with respect to compact closed sets, then the content
`projectiveFamilyContent hP` is σ-subadditive. -/
theorem isSigmaSubadditive_projectiveFamilyContent_of_innerRegular
    (hP : IsProjectiveMeasureFamily P)
    (hP_inner : ∀ J, (P J).InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) MeasurableSet) :
    (projectiveFamilyContent hP).IsSigmaSubadditive :=
  isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
    (projectiveFamilyContent_iUnion_eq_tsum_of_innerRegular hP hP_inner)

end InnerRegular

section CompletelyPseudoMetrizable

variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)]
  [∀ I, IsFiniteMeasure (P I)]

/-- The content `projectiveFamilyContent hP` is σ-additive. -/
theorem projectiveFamilyContent_iUnion_eq_tsum (hP : IsProjectiveMeasureFamily P)
    ⦃f : ℕ → Set (Π i, α i)⦄
    (hf : ∀ i, f i ∈ measurableCylinders α) (hf_Union : (⋃ i, f i) ∈ measurableCylinders α)
    (h_disj : Pairwise (Disjoint on f)) :
    projectiveFamilyContent hP (⋃ i, f i) = ∑' i, projectiveFamilyContent hP (f i) :=
  projectiveFamilyContent_iUnion_eq_tsum_of_innerRegular hP
    (fun J ↦ innerRegular_isCompact_isClosed_measurableSet_of_finite (P J)) hf hf_Union h_disj

/-- The content `projectiveFamilyContent hP` is σ-subadditive. -/
theorem isSigmaSubadditive_projectiveFamilyContent (hP : IsProjectiveMeasureFamily P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive :=
  isSigmaSubadditive_projectiveFamilyContent_of_innerRegular hP
    fun J ↦ innerRegular_isCompact_isClosed_measurableSet_of_finite (P J)

/-- The projective limit of a projective family of finite measures on products of second-countable
completely pseudo-metrizable spaces (for example Polish spaces).
See `isProjectiveLimit_projectiveLimit`. -/
noncomputable def projectiveLimit (P : ∀ J : Finset ι, Measure (Π j : J, α j))
    [∀ i, IsFiniteMeasure (P i)] (hP : IsProjectiveMeasureFamily P) : Measure (Π i, α i) :=
  (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.symm.le (isSigmaSubadditive_projectiveFamilyContent hP)

/-- **Kolmogorov extension theorem**: for any projective measure family `P` of finite measures,
there exists a measure on `Π i, α i` which is the projective limit of `P`. That measure is given by
`projectiveLimit P hP`, where `hP : IsProjectiveMeasureFamily P`.
The projective limit is unique: see `IsProjectiveLimit.unique`.
The spaces `α i` are assumed to be second-countable and completely pseudo-metrizable
(for example Polish spaces) -/
theorem isProjectiveLimit_projectiveLimit (hP : IsProjectiveMeasureFamily P) :
    IsProjectiveLimit (projectiveLimit P hP) P := by
  intro J
  ext s hs
  rw [Measure.map_apply _ hs]
  swap; · exact J.measurable_restrict
  have h_mem : J.restrict ⁻¹' s ∈ measurableCylinders α :=
    (mem_measurableCylinders _).mpr ⟨J, s, hs, rfl⟩
  rw [projectiveLimit, AddContent.measure_eq _ _ _ _ h_mem,
    projectiveFamilyContent_congr hP (_ ⁻¹' _) rfl hs]
  exact generateFrom_measurableCylinders.symm

instance isFiniteMeasure_projectiveLimit (hP : IsProjectiveMeasureFamily P) :
    IsFiniteMeasure (projectiveLimit P hP) :=
  IsProjectiveLimit.isFiniteMeasure (isProjectiveLimit_projectiveLimit hP)

instance isProbabilityMeasure_projectiveLimit
    {P : ∀ J : Finset ι, Measure (Π j : J, α j)} [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) : IsProbabilityMeasure (projectiveLimit P hP) := by
  constructor
  rw [← cylinder_univ (∅ : Finset ι),
    (isProjectiveLimit_projectiveLimit hP).measure_cylinder _ MeasurableSet.univ]
  exact measure_univ

end CompletelyPseudoMetrizable

end MeasureTheory

namespace OMA.MartingaleClock

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal

noncomputable def gaussianPaths : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit _ isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure gaussianPaths := by
  unfold gaussianPaths
  infer_instance

theorem gaussianPaths_preBrownian :
    IsPreBrownianReal (fun t w ↦ w t) gaussianPaths where
  hasLaw I := ⟨I.measurable_restrict.aemeasurable,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

end OMA.MartingaleClock

namespace OMA.MartingaleClock

open Set MeasureTheory
open scoped ENNReal NNReal Topology

abbrev Time := unitInterval
abbrev Path := OMA.S_mo_149930.Path
open OMA.S_mo_149930 (coord laws)

/-- A ramp of duration `h` starts at `u - h` on the moving portion of the
clock. On the other portion the clock is constant in time. -/
noncomputable def clock (h : ℝ) (t : Time) (u : ℝ) : Time :=
  projIcc 0 1 zero_le_one (max ((t.1 + h - u) / h) ((u - (1 + h)) / (1 - h)))

theorem continuous_clock (h : ℝ) : Continuous (fun p : ℝ × Time ↦ clock h p.2 p.1) :=
  continuous_projIcc.comp (by fun_prop)

theorem clock_mono {h : ℝ} (hh : 0 < h) (u : ℝ) : Monotone (fun t ↦ clock h t u) := by
  intro s t hst
  change s.1 ≤ t.1 at hst
  apply monotone_projIcc zero_le_one
  apply max_le_max _ le_rfl
  exact div_le_div_of_nonneg_right (by linarith) hh.le

noncomputable def clockMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Icc 0 2)

instance : IsProbabilityMeasure clockMeasure := by
  constructor
  simp [clockMeasure, Measure.restrict_apply, Real.volume_Icc]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem clock_preimage_Iic {h : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (t x : Time) (hx : x.1 < 1) :
    (fun u ↦ clock h t u) ⁻¹' Iic x =
      Icc (t.1 + h - h * x.1) (1 + h + (1 - h) * x.1) := by
  ext u
  change max (0 : ℝ) (min 1 (max ((t.1 + h - u) / h) ((u - (1 + h)) / (1 - h)))) ≤ x.1 ↔ _
  simp only [max_le_iff, min_le_iff, not_le_of_gt hx, false_or, x.2.1, true_and, mem_Icc]
  rw [div_le_iff₀ hh, div_le_iff₀ (sub_pos.mpr hh₁)]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

theorem clock_cdf {h : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (t x : Time) (hx : x.1 < 1) :
    (clockMeasure.map (fun u ↦ clock h t u)) (Iic x) =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (1 - t.1 + x.1) := by
  have hm : Measurable (fun u ↦ clock h t u) :=
    ((continuous_clock h).comp (continuous_id.prodMk continuous_const)).measurable
  rw [Measure.map_apply hm measurableSet_Iic, clock_preimage_Iic hh hh₁ t x hx,
    clockMeasure, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc]
  have hl : 0 ≤ t.1 + h - h * x.1 := by
    have ht := t.2.1
    nlinarith [mul_nonneg hh.le (sub_nonneg.mpr x.2.2)]
  have hr : 1 + h + (1 - h) * x.1 ≤ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh₁.le) (sub_nonneg.mpr x.2.2)]
  rw [inter_eq_left.mpr (Icc_subset_Icc hl hr), Real.volume_Icc, smul_eq_mul]
  ring_nf

theorem clock_law_eq {h k : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hk : 0 < k) (hk₁ : k < 1) (t : Time) :
    clockMeasure.map (fun u ↦ clock h t u) = clockMeasure.map (fun u ↦ clock k t u) := by
  have meas (w : ℝ) : Measurable (fun u ↦ clock w t u) :=
    ((continuous_clock w).comp (continuous_id.prodMk continuous_const)).measurable
  have : IsProbabilityMeasure (clockMeasure.map (fun u ↦ clock h t u)) :=
    Measure.isProbabilityMeasure_map (meas h).aemeasurable
  have : IsProbabilityMeasure (clockMeasure.map (fun u ↦ clock k t u)) :=
    Measure.isProbabilityMeasure_map (meas k).aemeasurable
  apply Measure.ext_of_Iic
  intro x
  by_cases hx : x.1 < 1
  · rw [clock_cdf hh hh₁ t x hx, clock_cdf hk hk₁ t x hx]
  · have hx₁ : x = 1 := Subtype.ext (le_antisymm x.2.2 (le_of_not_gt hx))
    subst x
    have his : Iic (1 : Time) = univ := eq_univ_of_forall fun x ↦ x.2.2
    simp [his]

theorem clock_start {h u : ℝ} (hh : 0 < h) (hh₁ : h < 1) (hu : u ∈ Icc h 1) :
    clock h ⟨u - h, sub_nonneg.mpr hu.1, by linarith [hu.2]⟩ u = 0 := by
  apply projIcc_of_le_left
  apply max_le
  · apply div_nonpos_of_nonpos_of_nonneg _ hh.le
    dsimp
    linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) (by linarith)

theorem clock_finish {h u : ℝ} (hh : 0 < h) (hu : u ∈ Icc h 1) :
    clock h ⟨u, hh.le.trans hu.1, hu.2⟩ u = 1 := by
  apply projIcc_of_right_le
  apply le_max_of_le_left
  rw [le_div_iff₀ hh]
  dsimp
  linarith

noncomputable def natural : Filtration Time (inferInstance : MeasurableSpace Path) :=
  Filtration.natural coord (fun t ↦ (continuous_eval_const t : Continuous (coord t)).stronglyMeasurable)

theorem adapted_coord : StronglyAdapted natural coord := by
  intro t
  apply Measurable.stronglyMeasurable
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (coord t) _ ≤ ⨆ j : Time, ⨆ _ : j ≤ t, MeasurableSpace.comap (coord j) _
  exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)

noncomputable def changePath (h : ℝ) (p : ℝ × Path) : Path where
  toFun t := p.2 (clock h t p.1)
  continuous_toFun := p.2.continuous.comp ((continuous_clock h).comp (continuous_const.prodMk continuous_id))

theorem continuous_changePath (h : ℝ) : Continuous (changePath h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ℝ × Path) × Time ↦ p.1.2 (clock h p.2 p.1.1))
  exact continuous_eval.comp (continuous_fst.snd.prodMk
    ((continuous_clock h).comp (continuous_fst.fst.prodMk continuous_snd)))

noncomputable def changed (h : ℝ) (P : ProbabilityMeasure Path) : ProbabilityMeasure Path :=
  ⟨(clockMeasure.prod P.toMeasure).map (changePath h),
    Measure.isProbabilityMeasure_map (continuous_changePath h).measurable.aemeasurable⟩

theorem changed_marginal_eq {h k : ℝ} (hh : 0 < h) (hh₁ : h < 1)
    (hk : 0 < k) (hk₁ : k < 1) (P : ProbabilityMeasure Path) (t : Time) :
    (changed h P).toMeasure.map (coord t) = (changed k P).toMeasure.map (coord t) := by
  let ev : Time × Path → ℝ := fun p ↦ p.2 p.1
  have hev : Measurable ev := (continuous_eval.comp continuous_swap).measurable
  have hcoord : Measurable (coord t) := (continuous_eval_const t : Continuous (coord t)).measurable
  have eq_map (a : ℝ) : (changed a P).toMeasure.map (coord t) =
      ((clockMeasure.map (fun u ↦ clock a t u)).prod P.toMeasure).map ev := by
    have hm : Measurable (fun u ↦ clock a t u) :=
      ((continuous_clock a).comp (continuous_id.prodMk continuous_const)).measurable
    change Measure.map (coord t) (Measure.map (changePath a) _) = _
    rw [Measure.map_map hcoord (continuous_changePath a).measurable, ← Measure.map_id (μ := P.toMeasure),
      Measure.map_prod_map _ _ hm measurable_id, Measure.map_map hev (hm.prodMap measurable_id)]
    simp only [Measure.map_id]
    rfl
  rw [eq_map h, eq_map k, clock_law_eq hh hh₁ hk hk₁]

theorem measurable_changePath_section {h : ℝ} (hh : 0 < h) (u : ℝ) (s : Time) :
    Measurable[natural (clock h s u), natural s] (fun w : Path ↦ changePath h (u, w)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap _ (⨆ j : Time, ⨆ _ : j ≤ s, MeasurableSpace.comap (coord j) _) ≤ _
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun j hj ↦ ?_
  change MeasurableSpace.comap (coord (clock h j u)) _ ≤ natural (clock h s u)
  change MeasurableSpace.comap (coord (clock h j u)) _ ≤
    ⨆ r : Time, ⨆ _ : r ≤ clock h s u, MeasurableSpace.comap (coord r) _
  exact le_iSup_of_le _ (le_iSup_of_le (clock_mono hh u hj) le_rfl)

theorem integrable_changed_prod {P : ProbabilityMeasure Path}
    (hP : Martingale coord natural P.toMeasure) (h : ℝ) (t : Time) :
    Integrable (fun p : ℝ × Path ↦ coord t (changePath h p)) (clockMeasure.prod P.toMeasure) := by
  have hm : StronglyMeasurable (fun p : ℝ × Path ↦ coord t (changePath h p)) :=
    ((continuous_eval_const t : Continuous (coord t)).comp (continuous_changePath h)).stronglyMeasurable
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨ae_of_all _ (fun u ↦ hP.integrable (clock h t u)), ?_⟩
  apply (integrable_const (∫ w, ‖coord (1 : Time) w‖ ∂P.toMeasure)).mono'
    hm.norm.integral_prod_right.aestronglyMeasurable
  refine ae_of_all _ fun u ↦ ?_
  have hu : (clock h t u) ≤ (1 : Time) := (clock h t u).2.2
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
  calc
    ∫ w, ‖coord (clock h t u) w‖ ∂P.toMeasure =
        ∫ w, ‖P.toMeasure[coord (1 : Time) | natural (clock h t u)] w‖ ∂P.toMeasure :=
      integral_congr_ae ((hP.condExp_ae_eq hu).symm.fun_comp norm)
    _ ≤ _ := integral_norm_condExp_le _

theorem changed_martingale {P : ProbabilityMeasure Path}
    (hP : Martingale coord natural P.toMeasure) {h : ℝ} (hh : 0 < h) :
    Martingale coord natural (changed h P).toMeasure := by
  have hw : Measurable (changePath h) := (continuous_changePath h).measurable
  have hm (r : Time) : Measurable (coord r) := (continuous_eval_const r : Continuous (coord r)).measurable
  have hi (r : Time) : Integrable (coord r) (changed h P).toMeasure := by
    change Integrable (coord r) ((clockMeasure.prod P.toMeasure).map (changePath h))
    exact (integrable_map_measure (hm r).aestronglyMeasurable hw.aemeasurable).2
      (integrable_changed_prod hP h r)
  refine ⟨adapted_coord, fun s t hst ↦ ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (natural.le s) (hi t)
    (fun _ _ _ ↦ (hi s).integrableOn) (fun S hS _ ↦ ?_) (adapted_coord s).aestronglyMeasurable
  have hSm := natural.le s S hS
  let A : Set (ℝ × Path) := changePath h ⁻¹' S
  have hA : MeasurableSet A := hw hSm
  have h_int (r : Time) : Integrable (A.indicator (coord r ∘ changePath h)) (clockMeasure.prod P.toMeasure) :=
    (integrable_changed_prod hP h r).indicator hA
  have hs_map (r : Time) : ∫ w in S, coord r w ∂(changed h P).toMeasure =
      ∫ u, ∫ w, A.indicator (coord r ∘ changePath h) (u, w) ∂P.toMeasure ∂clockMeasure := by
    change ∫ w in S, coord r w ∂((clockMeasure.prod P.toMeasure).map (changePath h)) = _
    rw [setIntegral_map hSm (hm r).aestronglyMeasurable hw.aemeasurable, ← integral_indicator hA]
    exact integral_prod _ (h_int r)
  rw [hs_map s, hs_map t]
  apply integral_congr_ae
  refine ae_of_all _ fun u ↦ ?_
  let sectionSet := (fun w : Path ↦ changePath h (u, w)) ⁻¹' S
  have hSec : MeasurableSet[natural (clock h s u)] sectionSet :=
    measurable_changePath_section hh u s hS
  have hs_rw (r : Time) : (fun w ↦ A.indicator (coord r ∘ changePath h) (u, w)) =
      sectionSet.indicator (coord (clock h r u)) := by
    classical
    ext w
    by_cases hwS : w ∈ sectionSet
    · have hA' : (u, w) ∈ A := hwS
      simp [hwS, hA', changePath, coord]
    · have hA' : (u, w) ∉ A := hwS
      simp [hwS, hA']
  simp_rw [hs_rw, integral_indicator (natural.le _ _ hSec)]
  exact hP.setIntegral_eq (clock_mono hh u hst) hSec

theorem compact_uniform_modulus {K : Set Path} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w ∈ K, ∀ s t : Time, dist s t < δ → dist (w s) (w t) < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have heval : Continuous (fun p : K × Time ↦ p.1.1 p.2) :=
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous heval) ε hε
  refine ⟨δ, hδ, fun w hw s t hst ↦ ?_⟩
  exact hmod (a := (⟨w, hw⟩, s)) (b := (⟨w, hw⟩, t)) (by simpa [Prod.dist_eq] using hst)

theorem counterexample_of_martingale {P : ProbabilityMeasure Path}
    (hP : Martingale coord natural P.toMeasure) {ε : ℝ} (hε : 0 < ε)
    (hmove : 0 < P.toMeasure {w : Path | ε ≤ dist (w (0 : Time)) (w (1 : Time))}) :
    ∃ μ : Time → ProbabilityMeasure ℝ, (laws μ).Nonempty ∧ ¬ IsCompact (laws μ) := by
  let μ (t : Time) : ProbabilityMeasure ℝ :=
    ⟨(changed (1/2) P).toMeasure.map (coord t),
      Measure.isProbabilityMeasure_map ((continuous_eval_const t : Continuous (coord t)).measurable.aemeasurable)⟩
  have hm {h : ℝ} (hh : 0 < h) (hh₁ : h < 1) : changed h P ∈ laws μ :=
    ⟨changed_martingale hP hh, fun t ↦ changed_marginal_eq hh hh₁ (by norm_num) (by norm_num) P t⟩
  refine ⟨μ, ⟨changed (1/2) P, hm (by norm_num) (by norm_num)⟩, fun hcompact ↦ ?_⟩
  let J : Set ℝ := Icc (1/2) 1
  let A : Set Path := {w : Path | ε ≤ dist (w (0 : Time)) (w (1 : Time))}
  have hA : MeasurableSet A :=
    (isClosed_le continuous_const ((continuous_eval_const (0 : Time)).dist (continuous_eval_const (1 : Time)))).measurableSet
  have hJ : 0 < clockMeasure J := by
    have hsub : J ⊆ Icc (0 : ℝ) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
    rw [clockMeasure, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr hsub, Real.volume_Icc, smul_eq_mul]
    exact ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  obtain ⟨η, hη, hηsmall⟩ := exists_between (ENNReal.mul_pos hJ.ne' hmove.ne')
  have hT := isTightMeasureSet_of_isCompact_closure hcompact.closure
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT
  obtain ⟨K, hK, hbound⟩ := hT η hη
  obtain ⟨δ, hδ, hmod⟩ := compact_uniform_modulus hK hε
  let h : ℝ := min (1/4) (δ/2)
  have hh : 0 < h := lt_min (by norm_num) (by positivity)
  have hh₂ : h ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hh₁ : h < 1 := hh₂.trans_lt (by norm_num)
  have hhδ : h < δ := (min_le_right _ _).trans_lt (by linarith)
  have exposure : J ×ˢ A ⊆ changePath h ⁻¹' Kᶜ := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩ hkw
    change (1/2 : ℝ) ≤ u ∧ u ≤ 1 at hu
    have hu' : u ∈ Icc h 1 := ⟨hh₂.trans hu.1, hu.2⟩
    let s : Time := ⟨u - h, sub_nonneg.mpr hu'.1, by linarith [hu.2]⟩
    let t : Time := ⟨u, hh.le.trans hu'.1, hu'.2⟩
    have hst : dist s t = h := by
      change |u - h - u| = h
      rw [show u - h - u = -h by ring, abs_neg, abs_of_pos hh]
    have hincr := hmod _ hkw s t (by rwa [hst])
    change dist (w (clock h s u)) (w (clock h t u)) < ε at hincr
    rw [clock_start hh hh₁ hu', clock_finish hh hu'] at hincr
    exact (not_lt_of_ge hw) hincr
  have hlow : clockMeasure J * P.toMeasure A ≤ (changed h P).toMeasure Kᶜ := by
    change _ ≤ ((clockMeasure.prod P.toMeasure).map (changePath h)) Kᶜ
    rw [Measure.map_apply (continuous_changePath h).measurable hK.isClosed.measurableSet.compl,
      ← Measure.prod_prod]
    exact measure_mono exposure
  have hhi : (changed h P).toMeasure Kᶜ ≤ η := hbound _ ⟨changed h P, hm hh hh₁, rfl⟩
  exact (not_lt_of_ge (hlow.trans hhi)) hηsmall

end OMA.MartingaleClock

namespace OMA.MartingaleClock

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

abbrev Ω := ℝ≥0 → ℝ
abbrev BrownianTime := unitInterval

noncomputable def standardFourth : ℝ≥0∞ :=
  ∫⁻ x : ℝ, (ENNReal.ofReal |x|) ^ 4 ∂gaussianReal 0 1

theorem standardFourth_ne_top : standardFourth ≠ ∞ := by
  have hi : Integrable (fun x : ℝ ↦ ‖x‖ ^ (4 : ℕ)) (gaussianReal 0 1) := by
    apply MemLp.integrable_norm_pow'
    exact memLp_id_gaussianReal' 4 (by norm_num)
  unfold standardFourth
  simpa only [Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← ofReal_norm,
    Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)] using hi.hasFiniteIntegral.ne

theorem increment_fourth (s t : ℝ≥0) :
    ∫⁻ w : Ω, edist (w s) (w t) ^ (4 : ℕ) ∂gaussianPaths = (edist s t)^2 * standardFourth := by
  let c : ℝ := Real.sqrt (nndist (s : ℝ) (t : ℝ) : ℝ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = (nndist (s : ℝ) (t : ℝ) : ℝ) := Real.sq_sqrt (by positivity)
  have hmap : (gaussianReal 0 1).map (fun x ↦ c * x) = gaussianReal 0 (nndist (s : ℝ) (t : ℝ)) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact Subtype.ext hc2
  have he : ENNReal.ofReal c ^ 2 = edist s t := by
    rw [← ENNReal.ofReal_pow hc, hc2, ENNReal.ofReal_coe_nnreal]
    exact edist_nndist (s : ℝ) (t : ℝ) |>.symm
  have he4 : ENNReal.ofReal c ^ (4 : ℕ) = (edist s t)^2 := by rw [← he, ← pow_mul]
  conv_lhs => simp only [edist_dist, Real.dist_eq]
  change ∫⁻ w : Ω, (ENNReal.ofReal |((fun w : Ω ↦ w s) - fun w : Ω ↦ w t) w|)^4 ∂gaussianPaths = _
  rw [(gaussianPaths_preBrownian.hasLaw_sub s t).lintegral_comp (f := fun x ↦ (ENNReal.ofReal |x|)^4)
    (by fun_prop)]
  change ∫⁻ x : ℝ, (ENNReal.ofReal |x|)^4 ∂gaussianReal 0 (nndist (s : ℝ) (t : ℝ)) = _
  rw [← hmap, lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg hc, ENNReal.ofReal_mul hc, mul_pow]
  rw [lintegral_const_mul _ (by fun_prop), he4, standardFourth]

theorem increment_tail (s t : ℝ≥0) {a : ℝ≥0} (ha : 0 < a) :
    gaussianPaths {w : Ω | (a : ℝ) < dist (w s) (w t)} ≤
      edist s t ^ (2 : ℕ) * standardFourth / (a : ℝ≥0∞)^4 := by
  have h0 : (a : ℝ≥0∞) ^ (4 : ℕ) ≠ 0 := by positivity
  have htop : (a : ℝ≥0∞) ^ (4 : ℕ) ≠ ∞ := by simp
  calc
    _ ≤ gaussianPaths {w : Ω | (a : ℝ≥0∞)^4 ≤ edist (w s) (w t)^4} := by
      apply measure_mono
      intro w hw
      change (a : ℝ) < dist (w s) (w t) at hw
      change (a : ℝ≥0∞)^4 ≤ edist (w s) (w t)^4
      gcongr
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hw.le
    _ ≤ (∫⁻ w : Ω, edist (w s) (w t)^4 ∂gaussianPaths) / (a : ℝ≥0∞)^4 :=
      meas_ge_le_lintegral_div (by fun_prop) h0 htop
    _ = _ := by rw [increment_fourth]

noncomputable def gridScale (n : ℕ) : ℝ≥0 := (32⁻¹ : ℝ≥0)^n
noncomputable def tolerance (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0)^n
noncomputable def grid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) * gridScale n
noncomputable def gridIndex (n : ℕ) (t : BrownianTime) : ℕ := ⌊(32 : ℝ)^n * t.1⌋₊

theorem gridScale_pos (n : ℕ) : 0 < gridScale n := by unfold gridScale; positivity
theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem increment_tail_grid (s t : ℝ≥0) (n : ℕ) (h : edist s t ≤ gridScale n) :
    gaussianPaths {w : Ω | (tolerance n : ℝ) < dist (w s) (w t)} ≤
      standardFourth * ((64⁻¹ : ℝ≥0)^n : ℝ≥0∞) := by
  apply (increment_tail s t (tolerance_pos n)).trans
  calc
    _ ≤ (gridScale n : ℝ≥0∞)^2 * standardFourth / (tolerance n : ℝ≥0∞)^4 := by gcongr
    _ = standardFourth * ((64⁻¹ : ℝ≥0)^n : ℝ≥0∞) := by
      rw [div_eq_mul_inv, mul_right_comm, mul_comm _ standardFourth]
      have hne : tolerance n ^ 4 ≠ 0 := pow_ne_zero _ (tolerance_pos n).ne'
      rw [← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_inv hne, ← ENNReal.coe_mul]
      congr 1
      have hcomm (a : ℝ≥0) (k : ℕ) : (a^n)^k = (a^k)^n := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm n k]
      rw [gridScale, tolerance, hcomm _ 2, hcomm _ 4, ← inv_pow, ← mul_pow]
      congr 1
      norm_num

theorem edist_grid_succ (n k : ℕ) : edist (grid n k) (grid n (k+1)) = gridScale n := by
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  change dist ((k : ℝ) * (gridScale n : ℝ)) (((k + 1 : ℕ) : ℝ) * (gridScale n : ℝ)) = _
  rw [Real.dist_eq, show (k : ℝ) * (gridScale n : ℝ) - ((k + 1 : ℕ) : ℝ) * (gridScale n : ℝ) =
    -(gridScale n : ℝ) by push_cast; ring, abs_neg]
  exact abs_of_nonneg (by positivity)

def asNNTime (t : BrownianTime) : ℝ≥0 := ⟨t.1, t.2.1⟩

theorem edist_gridIndex (n : ℕ) (t : BrownianTime) :
    edist (grid n (gridIndex n t)) (asNNTime t) ≤ gridScale n := by
  let r : ℝ := (32 : ℝ)^n
  have hr : 0 < r := by dsimp [r]; positivity
  have hg : (gridScale n : ℝ) = r⁻¹ := by simp [gridScale, r, inv_pow]
  have hl := Nat.floor_le (show 0 ≤ r * t.1 from mul_nonneg hr.le t.2.1)
  have hu := Nat.lt_floor_add_one (r * t.1)
  change (gridIndex n t : ℝ) ≤ r * t.1 at hl
  change r * t.1 < (gridIndex n t : ℝ) + 1 at hu
  have hlo : (gridIndex n t : ℝ) * r⁻¹ ≤ t.1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr, mul_comm t.1]
    exact hl
  have hhi : t.1 ≤ ((gridIndex n t : ℝ) + 1) * r⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hr, mul_comm t.1]
    exact hu.le
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  change dist ((gridIndex n t : ℝ) * (gridScale n : ℝ)) t.1 ≤ _
  rw [hg, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlo)]
  linarith

theorem gridIndex_le (n : ℕ) (t : BrownianTime) : gridIndex n t ≤ 32^n := by
  unfold gridIndex
  calc
    _ ≤ ⌊(32 : ℝ)^n⌋₊ := Nat.floor_mono (mul_le_of_le_one_right (by positivity) t.2.2)
    _ = _ := by exact_mod_cast Nat.floor_natCast (32^n)

theorem grid_refines (n k : ℕ) : grid (n + 1) (32 * k) = grid n k := by
  unfold grid gridScale
  push_cast
  rw [pow_succ]
  field_simp

theorem gridIndex_refines (n : ℕ) (t : BrownianTime) :
    32 * gridIndex n t ≤ gridIndex (n + 1) t ∧
      gridIndex (n + 1) t ≤ 32 * gridIndex n t + 32 := by
  let r : ℝ := (32 : ℝ)^n * t.1
  have hr : 0 ≤ r := by dsimp [r]; positivity [t.2.1]
  have hnext : (32 : ℝ)^(n + 1) * t.1 = 32 * r := by rw [pow_succ]; dsimp [r]; ring
  have hln := Nat.floor_le hr
  have hun := Nat.lt_floor_add_one r
  have hl : (32 * ⌊r⌋₊ : ℕ) ≤ ⌊32 * r⌋₊ := (Nat.le_floor_iff (by positivity)).2 (by push_cast; linarith)
  have hcast : ((⌊32 * r⌋₊ : ℕ) : ℝ) < (32 * ⌊r⌋₊ + 32 : ℕ) := by
    have h := Nat.floor_le (show 0 ≤ 32 * r by positivity)
    push_cast
    linarith
  have hlt : ⌊32 * r⌋₊ < 32 * ⌊r⌋₊ + 32 := by exact_mod_cast hcast
  simp only [gridIndex, hnext]
  exact ⟨hl, hlt.le⟩

def badGrid (n : ℕ) : Set Ω :=
  ⋃ k : Fin (32^n), {w : Ω | (tolerance n : ℝ) < dist (w (grid n k)) (w (grid n (k+1)))}

theorem measurableSet_badGrid (n : ℕ) : MeasurableSet (badGrid n) := by
  apply MeasurableSet.iUnion
  intro k
  exact measurableSet_lt measurable_const (by fun_prop)

theorem badGrid_bound (n : ℕ) :
    gaussianPaths (badGrid n) ≤ standardFourth * ((2⁻¹ : ℝ≥0∞)^n) := by
  calc
    _ ≤ ∑' k : Fin (32^n), gaussianPaths {w : Ω |
        (tolerance n : ℝ) < dist (w (grid n k)) (w (grid n (k+1)))} := measure_iUnion_le _
    _ ≤ ∑' _ : Fin (32^n), standardFourth * ((64⁻¹ : ℝ≥0)^n : ℝ≥0∞) :=
      ENNReal.tsum_le_tsum (fun k ↦ increment_tail_grid _ _ _ (edist_grid_succ n k).le)
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_left_comm, Nat.cast_pow, ← ENNReal.coe_natCast, ← ENNReal.coe_pow,
        ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← mul_pow]
      norm_num [ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]

def regular : Set Ω := {w | ∃ N : ℕ, ∀ n ≥ N, w ∉ badGrid n}

theorem measurableSet_regular : MeasurableSet regular := by
  have hr : regular = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, (badGrid n)ᶜ := by
    ext w
    simp [regular]
  rw [hr]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ (measurableSet_badGrid _).compl

theorem ae_regular : ∀ᵐ w ∂gaussianPaths, w ∈ regular := by
  have hsum : (∑' n, gaussianPaths (badGrid n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum badGrid_bound)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top standardFourth_ne_top (by norm_num)
  simpa only [regular, mem_ofPred_eq, ← eventually_atTop] using ae_eventually_notMem hsum

theorem dist_grid_le {n : ℕ} {w : Ω} (hw : w ∉ badGrid n) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ 32^n) :
    dist (w (grid n i)) (w (grid n j)) ≤ ((j-i : ℕ) : ℝ) * (tolerance n : ℝ) := by
  have hstep (k : ℕ) (hk : k < 32^n) :
      dist (w (grid n k)) (w (grid n (k+1))) ≤ tolerance n := by
    apply le_of_not_gt
    intro h
    exact hw (mem_iUnion.mpr ⟨⟨k, hk⟩, h⟩)
  have run (k : ℕ) (hk : i + k ≤ 32^n) :
      dist (w (grid n i)) (w (grid n (i+k))) ≤ (k : ℝ) * (tolerance n : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ dist (w (grid n i)) (w (grid n (i+k))) +
            dist (w (grid n (i+k))) (w (grid n (i+k+1))) := dist_triangle _ _ _
        _ ≤ (k : ℝ) * (tolerance n : ℝ) + (tolerance n : ℝ) :=
          add_le_add (ih (by omega)) (hstep (i+k) (by omega))
        _ = _ := by push_cast; ring
  simpa only [Nat.add_sub_of_le hij] using run (j-i) (by omega)

noncomputable def approximation (n : ℕ) (t : BrownianTime) (w : Ω) : ℝ :=
  w (grid n (gridIndex n t))

theorem approximation_step {w : Ω} {n : ℕ} (hw : w ∉ badGrid (n+1)) (t : BrownianTime) :
    dist (approximation n t w) (approximation (n+1) t w) ≤ 32 * (tolerance (n+1) : ℝ) := by
  obtain ⟨hl, hu⟩ := gridIndex_refines n t
  unfold approximation
  rw [← grid_refines n (gridIndex n t)]
  exact (dist_grid_le hw hl (gridIndex_le (n+1) t)).trans (by
    gcongr
    exact_mod_cast (show gridIndex (n+1) t - 32 * gridIndex n t ≤ 32 by omega))

theorem approximation_shift {w : Ω} {N : ℕ} (hN : ∀ n ≥ N, w ∉ badGrid n) (t : BrownianTime) (k : ℕ) :
    dist (approximation (k+N) t w) (approximation (k+1+N) t w)
      ≤ (32 * (tolerance N : ℝ)) / 2 / 2^k := by
  have hs := approximation_step (hN (k+N+1) (by omega)) t
  rw [show k+1+N = k+N+1 by omega]
  refine hs.trans_eq ?_
  simp only [tolerance, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
  simp only [pow_add, pow_one, inv_pow, div_eq_mul_inv]
  ring

theorem approximation_cauchy {w : Ω} (hw : w ∈ regular) (t : BrownianTime) :
    CauchySeq (fun n ↦ approximation n t w) := by
  obtain ⟨N, hN⟩ := hw
  exact (cauchySeq_shift N).mp (cauchySeq_of_le_geometric_two (approximation_shift hN t))

noncomputable def brownianValue (t : BrownianTime) (w : Ω) : ℝ := by
  classical
  exact if w ∈ regular then limUnder atTop (fun n ↦ approximation n t w) else 0

theorem tendsto_approximation {w : Ω} (hw : w ∈ regular) (t : BrownianTime) :
    Tendsto (fun n ↦ approximation n t w) atTop (𝓝 (brownianValue t w)) := by
  simpa [brownianValue, hw] using tendsto_nhds_limUnder
    (cauchySeq_tendsto_of_complete (approximation_cauchy hw t))

theorem measurable_brownianValue (t : BrownianTime) : Measurable (brownianValue t) := by
  classical
  let approx (n : ℕ) : Ω → ℝ := regular.piecewise (approximation n t) 0
  refine measurable_of_tendsto_metrizable' atTop (f := approx) ?_ ?_
  · intro n
    exact Measurable.piecewise measurableSet_regular (measurable_pi_apply _) measurable_zero
  · rw [tendsto_pi_nhds]
    intro w
    by_cases hw : w ∈ regular
    · simpa [approx, hw] using tendsto_approximation hw t
    · simp [approx, brownianValue, hw]

theorem approximation_error {w : Ω} {n : ℕ} (hn : ∀ m ≥ n, w ∉ badGrid m) (t : BrownianTime) :
    dist (approximation n t w) (brownianValue t w) ≤ 32 * (tolerance n : ℝ) := by
  have hlim := (tendsto_approximation ⟨n, hn⟩ t).comp (tendsto_add_atTop_nat n)
  simpa using dist_le_of_le_geometric_two_of_tendsto₀ (approximation_shift hn t) hlim

theorem gridIndex_near (n : ℕ) {s t : BrownianTime} (hst : s ≤ t) (hd : dist s t < gridScale n) :
    gridIndex n s ≤ gridIndex n t ∧ gridIndex n t ≤ gridIndex n s + 1 := by
  have hs : s.1 ≤ t.1 := hst
  let r : ℝ := (32 : ℝ)^n
  have hr : 0 < r := by dsimp [r]; positivity
  have hg : (gridScale n : ℝ) = r⁻¹ := by simp [gridScale, r, inv_pow]
  have hsmall : t.1 - s.1 < r⁻¹ := by
    change dist s.1 t.1 < _ at hd
    rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs), neg_sub, hg] at hd
  have hsmall' : r * t.1 - r * s.1 < 1 := by
    rw [← one_div, lt_div_iff₀ hr] at hsmall
    rwa [← mul_sub, mul_comm]
  have hlo := Nat.floor_le (show 0 ≤ r * t.1 from mul_nonneg hr.le t.2.1)
  have hhi := Nat.lt_floor_add_one (r * s.1)
  change (⌊r * t.1⌋₊ : ℝ) ≤ r * t.1 at hlo
  have hcast : ((⌊r*t.1⌋₊ : ℕ) : ℝ) < ((⌊r*s.1⌋₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hlt : ⌊r*t.1⌋₊ < ⌊r*s.1⌋₊ + 2 := by exact_mod_cast hcast
  change ⌊r*s.1⌋₊ ≤ ⌊r*t.1⌋₊ ∧ ⌊r*t.1⌋₊ ≤ ⌊r*s.1⌋₊ + 1
  exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left hs hr.le), by omega⟩

theorem approximation_oscillation {w : Ω} {n : ℕ} (hw : w ∉ badGrid n)
    {s t : BrownianTime} (hd : dist s t < gridScale n) :
    dist (approximation n s w) (approximation n t w) ≤ tolerance n := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm]
    exact this (by rwa [dist_comm]) (le_of_not_ge hst)
  obtain ⟨hl, hu⟩ := gridIndex_near n hst hd
  refine (dist_grid_le hw hl (gridIndex_le n t)).trans ?_
  conv_rhs => rw [← one_mul (tolerance n : ℝ)]
  gcongr
  exact_mod_cast (show gridIndex n t - gridIndex n s ≤ 1 by omega)

theorem tendsto_tolerance : Tendsto (fun n ↦ (tolerance n : ℝ)) atTop (𝓝 0) := by
  simpa [tolerance] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2⁻¹ : ℝ)) (by norm_num : (2⁻¹ : ℝ) < 1)

theorem continuous_brownianValue (w : Ω) : Continuous (fun t ↦ brownianValue t w) := by
  classical
  by_cases hw : w ∈ regular
  · obtain ⟨N, hN⟩ := hw
    rw [Metric.continuous_iff]
    intro t ε hε
    have hlim := tendsto_tolerance.const_mul (65 : ℝ)
    simp only [mul_zero] at hlim
    have hb : ∀ᶠ n in atTop, 65 * (tolerance n : ℝ) < ε := hlim.eventually_lt_const hε
    obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop N).and hb).exists
    have hedge (s : BrownianTime) := approximation_error (w := w) (n := n) (fun m hm ↦ hN m (hn.trans hm)) s
    refine ⟨gridScale n, gridScale_pos n, fun s hs ↦ ?_⟩
    have hosc := approximation_oscillation (hN n hn) hs
    have h₁ := dist_triangle (brownianValue s w) (approximation n s w) (brownianValue t w)
    have h₂ := dist_triangle (approximation n s w) (approximation n t w) (brownianValue t w)
    rw [dist_comm (brownianValue s w) (approximation n s w)] at h₁
    linarith [hedge s, hedge t]
  · simpa [brownianValue, hw] using (continuous_const : Continuous (fun _ : BrownianTime ↦ (0 : ℝ)))

theorem ae_brownianValue_eq (t : BrownianTime) :
    ∀ᵐ w ∂gaussianPaths, brownianValue t w = w (asNNTime t) := by
  let bad (n : ℕ) : Set Ω := {w | (tolerance n : ℝ) < dist (approximation n t w) (w (asNNTime t))}
  have hb (n : ℕ) : gaussianPaths (bad n) ≤ standardFourth * ((2⁻¹ : ℝ≥0∞)^n) := by
    refine (increment_tail_grid _ _ _ (edist_gridIndex n t)).trans ?_
    gcongr
    norm_num
  have hsum : (∑' n, gaussianPaths (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top standardFourth_ne_top (by norm_num)
  filter_upwards [ae_regular, ae_eventually_notMem hsum] with w hw hwlim
  apply tendsto_nhds_unique (tendsto_approximation hw t)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) (hwlim.mono (fun n hn ↦ ?_)) tendsto_tolerance
  exact le_of_not_gt hn

end OMA.MartingaleClock

namespace OMA.MartingaleClock

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open OMA.S_mo_149930 (coord laws)
open scoped ENNReal NNReal Topology

noncomputable def modified (t : ℝ≥0) (w : Ω) : ℝ :=
  if h : t ≤ 1 then brownianValue ⟨t.1, t.2, h⟩ w else w t

theorem modified_asNNTime (t : Time) (w : Ω) : modified (asNNTime t) w = brownianValue t w := by
  have ht : asNNTime t ≤ 1 := t.2.2
  simp only [modified, dif_pos ht]
  rfl

theorem modified_preBrownian : IsPreBrownianReal modified gaussianPaths := by
  apply gaussianPaths_preBrownian.congr
  intro t
  by_cases ht : t ≤ 1
  · filter_upwards [ae_brownianValue_eq (⟨t.1, t.2, ht⟩ : Time)] with w hw
    rw [modified, dif_pos ht]
    exact hw.symm
  · exact ae_of_all _ fun w ↦ by simp [modified, ht]

noncomputable def tracePath (w : Ω) : Path :=
  ⟨fun t ↦ brownianValue t w, continuous_brownianValue w⟩

theorem measurable_tracePath : Measurable tracePath := by
  obtain ⟨D, hD⟩ := exists_dense_seq Time
  have hdist (z : Path) : Measurable (fun w : Ω ↦ dist (tracePath w) z) := by
    apply measurable_of_Iic
    intro r
    have hpre : (fun w : Ω ↦ dist (tracePath w) z) ⁻¹' Iic r =
        ⋂ n, (fun w : Ω ↦ dist (brownianValue (D n) w) (z (D n))) ⁻¹' Iic r := by
      ext w
      simp only [mem_preimage, mem_Iic, mem_iInter, ContinuousMap.dist_le_iff_of_nonempty]
      refine ⟨fun h n ↦ h (D n), fun h t ↦ ?_⟩
      exact hD.induction_on t
        (isClosed_le ((tracePath w).continuous.dist z.continuous) continuous_const) h
    rw [hpre]
    exact MeasurableSet.iInter fun n ↦ ((measurable_brownianValue (D n)).dist measurable_const) measurableSet_Iic
  refine measurable_of_isOpen fun U hU ↦ ?_
  choose r hr hrU using fun x : U ↦ Metric.isOpen_iff.mp hU x.1 x.2
  let B (x : U) := Metric.ball (x : Path) (r x)
  have hcover : ⋃ x : U, B x = U := by
    refine (iUnion_subset hrU).antisymm fun w hw ↦ ?_
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hr ⟨w, hw⟩)⟩
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable B (fun _ ↦ Metric.isOpen_ball)
  rw [← hcover, ← hTU]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hT (fun x _ ↦ (hdist x.1) measurableSet_Iio)

noncomputable def brownianLaw : ProbabilityMeasure Path :=
  ⟨gaussianPaths.map tracePath, Measure.isProbabilityMeasure_map measurable_tracePath.aemeasurable⟩

theorem brownianLaw_eval (t : Time) :
    HasLaw (coord t) (gaussianReal 0 (asNNTime t)) brownianLaw.toMeasure := by
  have hcoord : Measurable (coord t) := (continuous_eval_const t : Continuous (coord t)).measurable
  refine ⟨hcoord.aemeasurable, ?_⟩
  change (gaussianPaths.map tracePath).map (coord t) = _
  rw [Measure.map_map hcoord measurable_tracePath]
  have heq : coord t ∘ tracePath = modified (asNNTime t) :=
    funext fun w ↦ (modified_asNNTime t w).symm
  rw [heq]
  exact (modified_preBrownian.hasLaw_eval (asNNTime t)).map_eq

theorem brownianLaw_indep (s t : Time) (hst : s ≤ t) :
    IndepFun (fun w : Path ↦ coord t w - coord s w)
      (fun w (r : Iic s) ↦ coord r.1 w) brownianLaw.toMeasure := by
  have hmono : asNNTime s ≤ asNNTime t := hst
  let ev : (ℝ≥0 → ℝ) → ℝ := fun f ↦ f (asNNTime t - asNNTime s)
  let res : (Iic (asNNTime s) → ℝ) → (Iic s → ℝ) :=
    fun f r ↦ f ⟨asNNTime r.1, r.2⟩
  let diff : Path → ℝ := fun w ↦ coord t w - coord s w
  let past : Path → (Iic s → ℝ) := fun w r ↦ coord r.1 w
  have hdiff : Measurable diff := ((continuous_eval_const t).sub (continuous_eval_const s)).measurable
  have hpast : Measurable past := measurable_pi_lambda _ fun r ↦ (continuous_eval_const r.1).measurable
  have hev : Measurable ev := measurable_pi_apply (asNNTime t - asNNTime s)
  have hres : Measurable res := measurable_pi_lambda _ fun r ↦
    measurable_pi_apply (⟨asNNTime r.1, r.2⟩ : Iic (asNNTime s))
  have hraw := (modified_preBrownian.indepFun_shift (asNNTime s)).comp
    hev hres
  have hraw' : IndepFun (diff ∘ tracePath) (past ∘ tracePath) gaussianPaths := by
    convert hraw using 1
    · ext w
      simp [diff, coord, tracePath, ev, add_tsub_cancel_of_le hmono, modified_asNNTime]
    · ext w r
      exact (modified_asNNTime r.1 w).symm
  change IndepFun diff past brownianLaw.toMeasure
  apply (indepFun_iff_map_prod_eq_prod_map_map hdiff.aemeasurable hpast.aemeasurable).2
  change Measure.map (fun w ↦ (diff w, past w)) (gaussianPaths.map tracePath) =
    (Measure.map diff (gaussianPaths.map tracePath)).prod (Measure.map past (gaussianPaths.map tracePath))
  rw [Measure.map_map (hdiff.prodMk hpast) measurable_tracePath,
    Measure.map_map hdiff measurable_tracePath, Measure.map_map hpast measurable_tracePath]
  exact hraw'.map_prod_eq_prod_map_map (hdiff.comp measurable_tracePath).aemeasurable
    (hpast.comp measurable_tracePath).aemeasurable

theorem brownianLaw_martingale : Martingale coord natural brownianLaw.toMeasure := by
  have hi (r : Time) : Integrable (coord r) brownianLaw.toMeasure := (brownianLaw_eval r).hasGaussianLaw.integrable
  have hex (r : Time) : ∫ w, coord r w ∂brownianLaw.toMeasure = 0 := by
    rw [(brownianLaw_eval r).integral_eq, integral_id_gaussianReal]
  refine ⟨adapted_coord, fun s t hst ↦ ?_⟩
  let diff : Path → ℝ := fun w ↦ coord t w - coord s w
  have hm : Measurable diff := ((continuous_eval_const t).sub (continuous_eval_const s)).measurable
  have hmean : ∫ w, diff w ∂brownianLaw.toMeasure = 0 := by
    change (∫ w, coord t w - coord s w ∂brownianLaw.toMeasure) = 0
    rw [integral_sub (hi t) (hi s), hex t, hex s, sub_zero]
  have hIndep : Indep (MeasurableSpace.comap diff inferInstance) (natural s) brownianLaw.toMeasure := by
    have hn : natural s = MeasurableSpace.comap (fun w : Path ↦ fun r : Iic s ↦ coord r.1 w) inferInstance :=
      Filtration.natural_eq_comap coord
        (fun r ↦ (continuous_eval_const r : Continuous (coord r)).stronglyMeasurable) s
    rw [hn]
    exact (IndepFun_iff_Indep _ _ _).1 (brownianLaw_indep s t hst)
  have hsm : StronglyMeasurable[MeasurableSpace.comap diff inferInstance] diff :=
    (measurable_iff_comap_le.mpr le_rfl : Measurable[MeasurableSpace.comap diff inferInstance, _] diff).stronglyMeasurable
  have hExp := condExp_indep_eq hm.comap_le (natural.le s) hsm hIndep
  rw [hmean] at hExp
  have hsub := (condExp_sub (hi t) (hi s) (natural s)).symm.trans hExp
  rw [condExp_of_stronglyMeasurable (natural.le s) (adapted_coord s) (hi s)] at hsub
  exact hsub.mono (fun w hw ↦ sub_eq_zero.mp hw)

theorem brownianLaw_moves : 0 < brownianLaw.toMeasure
    {w : Path | (1/2 : ℝ) ≤ dist (w (0 : Time)) (w (1 : Time))} := by
  let S : Set Path := {w : Path | (1/2 : ℝ) ≤ dist (w (0 : Time)) (w (1 : Time))}
  let A : Set ℝ := {x : ℝ | (1/2 : ℝ) ≤ |x|}
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const ((continuous_eval_const (0 : Time)).dist (continuous_eval_const (1 : Time)))).measurableSet
  have hA : MeasurableSet A := (isClosed_le continuous_const continuous_abs).measurableSet
  have hd : HasLaw (modified 0 - modified 1) (gaussianReal 0 1) gaussianPaths := by
    simpa [nndist_comm] using modified_preBrownian.hasLaw_sub 0 1
  have hpre : tracePath ⁻¹' S = (modified 0 - modified 1) ⁻¹' A := by
    ext w
    have h0 := modified_asNNTime 0 w
    have h1 := modified_asNNTime 1 w
    change modified 0 w = brownianValue 0 w at h0
    change modified 1 w = brownianValue 1 w at h1
    simp [S, A, tracePath, Real.dist_eq, h0, h1]
  change 0 < (gaussianPaths.map tracePath) S
  rw [Measure.map_apply measurable_tracePath hS, hpre,
    ← Measure.map_apply_of_aemeasurable hd.aemeasurable hA, hd.map_eq]
  by_contra! hzero
  have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) (by norm_num) (nonpos_iff_eq_zero.mp hzero)
  have hsub : Icc (1 : ℝ) 2 ⊆ A := by
    intro x hx
    change (1/2 : ℝ) ≤ |x|
    rw [abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.1]
  have h := (measure_mono hsub : volume (Icc (1 : ℝ) 2) ≤ volume A)
  rw [hv, Real.volume_Icc] at h
  norm_num at h

end OMA.MartingaleClock

theorem OMA.solution : type_of% @OMA.S_mo_149930.main :=
  OMA.MartingaleClock.counterexample_of_martingale OMA.MartingaleClock.brownianLaw_martingale
    (by norm_num) OMA.MartingaleClock.brownianLaw_moves
