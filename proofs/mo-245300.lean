import OMAStatements.S_mo_245300

namespace OMA.S_mo_245300

/-- A sample of at most half the cardinality of a block misses at least half
of the block, even if observations outside the block are permitted. -/
theorem missed_block {A : Type*} [DecidableEq A] {n : ℕ}
    (x : Fin n → A) (block : Finset A) (h : 2 * n ≤ block.card) :
    ∃ missed : Finset A, missed ⊆ block ∧ n ≤ missed.card ∧
      ∀ i : Fin n, x i ∉ missed := by
  let hits := Finset.univ.image x
  refine ⟨block \ hits, Finset.sdiff_subset, ?_, ?_⟩
  · have hhit : hits.card ≤ n := by
      calc
        hits.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := by simp
    have hd := Finset.card_sdiff_add_card_inter block hits
    have hcap : (block ∩ hits).card ≤ hits.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  · intro i hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- Disjointly supported real test functions satisfy the same pointwise
lower bound, without requiring observations to lie in the supports. -/
theorem disjoint_tests_lower_bound {A X : Type*} {n : ℕ} (sample : Fin n → X)
    (test : A → X → ℝ) (block : Finset A)
    (disjoint : ∀ (x : X) {a b : A}, test a x ≠ 0 → test b x ≠ 0 → a = b)
    (hcard : 2 * n ≤ block.card) (means : A → ℝ) (mass : ℝ)
    (hmass : 0 ≤ mass) (hmean : ∀ a ∈ block, mass ≤ means a) :
    ∃ missed : Finset A, missed ⊆ block ∧
      (∀ i : Fin n, ∑ a ∈ missed, test a (sample i) = 0) ∧
      (n : ℝ) * mass ≤ ∑ a ∈ missed, means a := by
  classical
  let label (i : Fin n) : Option A :=
    if h : ∃ a, test a (sample i) ≠ 0 then some h.choose else none
  have label_of_hit (i : Fin n) (a : A) (ha : test a (sample i) ≠ 0) :
      label i = some a := by
    have h : ∃ b, test b (sample i) ≠ 0 := ⟨a, ha⟩
    have heq : h.choose = a := disjoint _ h.choose_spec ha
    simp only [label, dif_pos h, heq]
  let hit : Finset (Option A) := Finset.univ.image label
  let missed := block.filter (fun a => some a ∉ hit)
  have hsub : missed ⊆ block := Finset.filter_subset _ _
  have hsize : n ≤ missed.card := by
    let lifted := block.map ⟨some, Option.some_injective A⟩
    have hlift : lifted.card = block.card := Finset.card_map _
    obtain ⟨remaining, hrem, hn, hf⟩ := missed_block label lifted (by simpa [hlift] using hcard)
    have hkeep : remaining ⊆ missed.map ⟨some, Option.some_injective A⟩ := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (hrem ha)
      apply Finset.mem_map.mpr
      refine ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hf i (hi.symm ▸ ha)
    exact hn.trans (by simpa using Finset.card_le_card hkeep)
  refine ⟨missed, hsub, ?_, ?_⟩
  · intro i
    apply Finset.sum_eq_zero
    intro a ha
    by_contra hne
    exact (Finset.mem_filter.mp ha).2 (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, label_of_hit i a hne⟩)
  · have ht : (n : ℝ) ≤ missed.card := by exact_mod_cast hsize
    calc
      (n : ℝ) * mass ≤ (missed.card : ℝ) * mass := mul_le_mul_of_nonneg_right ht hmass
      _ = ∑ _a ∈ missed, mass := by simp
      _ ≤ ∑ a ∈ missed, means a := Finset.sum_le_sum (fun a ha => hmean a (hsub ha))

noncomputable section
open Real Set
open scoped ContDiff

def center (n : ℕ) : ℝ := 4 * n

def plateau (n : ℕ) : ContDiffBump (center n) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem plateau_disjoint (x : ℝ) {a b : ℕ}
    (ha : plateau a x ≠ 0) (hb : plateau b x ≠ 0) : a = b := by
  have hh (n : ℕ) (h : plateau n x ≠ 0) : |x - center n| < 1 := by
    have hs : x ∈ Function.support (plateau n) := h
    rw [(plateau n).support_eq] at hs
    exact hs
  have h₁ := abs_lt.mp (hh a ha)
  have h₂ := abs_lt.mp (hh b hb)
  by_contra hab
  rcases lt_or_gt_of_ne hab with h | h
  · have hz : (a : ℝ) + 1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt h)
    dsimp [center] at h₁ h₂
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · have hz : (b : ℝ) + 1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt h)
    dsimp [center] at h₁ h₂
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]

def finitePlateaux (s : Finset ℕ) (x : ℝ) : ℝ := ∑ i ∈ s, plateau i x

theorem finitePlateaux_smooth (s : Finset ℕ) : ContDiff ℝ ∞ (finitePlateaux s) := by
  unfold finitePlateaux
  exact ContDiff.sum (fun _ _ => ContDiffBump.contDiff _)

theorem finitePlateaux_bounded (s : Finset ℕ) (x : ℝ) :
    finitePlateaux s x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => (plateau i).nonneg), ?_⟩
  by_cases h : ∃ i ∈ s, plateau i x ≠ 0
  · obtain ⟨i, hi, hne⟩ := h
    unfold finitePlateaux
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact (plateau i).le_one
    · intro j hj hji
      exact not_not.mp (fun h => hji (plateau_disjoint x h hne))
  · unfold finitePlateaux
    rw [Finset.sum_eq_zero (fun i hi => not_not.mp (fun hne => h ⟨i, hi, hne⟩))]
    norm_num

def densityPeak (n : ℕ) : ContDiffBump (center n) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

def density (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n, w n * (densityPeak n).normed MeasureTheory.volume x

theorem density_smooth (w : ℕ → ℝ) : ContDiff ℝ ∞ (density w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (|x| + 2)
  let g (y : ℝ) := ∑ i ∈ Finset.range N, w i * (densityPeak i).normed MeasureTheory.volume y
  have hg : ContDiff ℝ ∞ g := by
    apply ContDiff.sum
    intro i _
    exact contDiff_const.mul ((densityPeak i).contDiff.div_const _)
  apply hg.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
  unfold density
  apply tsum_eq_sum
  intro i hi
  have hx : |y - x| < 1 := by simpa [Real.dist_eq] using hy
  have hiN : (N : ℝ) ≤ i := by exact_mod_cast (Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h)))
  have hfar : (densityPeak i).rOut ≤ dist y (center i) := by
    have hbound := le_abs_self x
    have hyb := (abs_lt.mp hx).2
    dsimp [densityPeak, center]
    rw [Real.dist_eq]
    linarith [neg_le_abs (y - 4 * (i : ℝ))]
  simp [ContDiffBump.normed_def, (densityPeak i).zero_of_le_dist hfar]

theorem separated {a b : ℕ} {x : ℝ}
    (ha : |x - center a| ≤ 1) (hb : |x - center b| ≤ 1) : a = b := by
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp hb
  by_contra hab
  rcases lt_or_gt_of_ne hab with h | h
  · have hz : (a : ℝ) + 1 ≤ b := by exact_mod_cast (Nat.succ_le_of_lt h)
    dsimp [center] at h₁ h₂
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · have hz : (b : ℝ) + 1 ≤ a := by exact_mod_cast (Nat.succ_le_of_lt h)
    dsimp [center] at h₁ h₂
    linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem derivative_disjoint (x : ℝ) {a b : ℕ}
    (ha : deriv (plateau a) x ≠ 0) (hb : deriv (plateau b) x ≠ 0) : a = b := by
  have hh (n : ℕ) (h : deriv (plateau n) x ≠ 0) : |x - center n| ≤ 1 := by
    have hs : x ∈ tsupport (plateau n) := support_deriv_subset h
    rw [(plateau n).tsupport_eq] at hs
    exact hs
  exact separated (hh a ha) (hh b hb)

theorem uniformDerivative :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (s : Finset ℕ) x, |deriv (finitePlateaux s) x| ≤ M := by
  let d := deriv (plateau 0)
  have hc : Continuous d := (plateau 0).contDiff.continuous_deriv (n := 1) (by simp)
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_isMaxOn
    ⟨0, by simp⟩ hc.abs.continuousOn
  have hb (x : ℝ) : |d x| ≤ |d z| := by
    by_cases hx : x ∈ Metric.closedBall (0 : ℝ) 1
    · exact hmax hx
    · have hzero : d x = 0 := by
        apply deriv_of_notMem_tsupport
        rw [(plateau 0).tsupport_eq]
        simpa [center, plateau] using hx
      simp [hzero]
  have htrans (n : ℕ) (x : ℝ) : deriv (plateau n) x = d (x - center n) := by
    have H : (plateau n : ℝ → ℝ) = fun y => plateau 0 (y - center n) := by
      funext y
      simp only [ContDiffBump.toFun, plateau, center, Nat.cast_zero, mul_zero, sub_zero, Function.comp_apply]
    rw [H, deriv_comp_sub_const]
  refine ⟨|d z|, abs_nonneg _, ?_⟩
  intro s x
  rw [show finitePlateaux s = ∑ i ∈ s, (plateau i : ℝ → ℝ) by
    funext y
    simp [finitePlateaux, Finset.sum_apply]]
  rw [deriv_sum (fun i _ => (plateau i).contDiff.differentiable (n := 1) (by simp) x)]
  by_cases h : ∃ i ∈ s, deriv (plateau i) x ≠ 0
  · obtain ⟨i, hi, hne⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [htrans]; exact hb _
    · intro j hj hji
      exact not_not.mp (fun h => hji (derivative_disjoint x h hne))
  · rw [Finset.sum_eq_zero (fun i hi => not_not.mp (fun hne => h ⟨i, hi, hne⟩)), abs_zero]
    exact abs_nonneg _

open MeasureTheory
open scoped ENNReal

def distLaw (w : ℕ → ℝ) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (density w x))

theorem peak_summable (w : ℕ → ℝ) (x : ℝ) :
    Summable (fun n => w n * (densityPeak n).normed volume x) := by
  apply summable_of_ne_finset_zero (s := Finset.range (Nat.ceil (|x| + 2)))
  intro n hn
  have hn' : (Nat.ceil (|x| + 2) : ℝ) ≤ n := by
    exact_mod_cast (Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h)))
  have hceil := Nat.le_ceil (|x| + 2)
  have hf : (densityPeak n).rOut ≤ dist x (center n) := by
    dsimp [densityPeak, center]
    rw [Real.dist_eq]
    linarith [neg_le_abs (x - 4 * (n : ℝ)), le_abs_self x]
  simp [ContDiffBump.normed_def, (densityPeak n).zero_of_le_dist hf]

theorem density_nonneg (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (x : ℝ) : 0 ≤ density w x :=
  tsum_nonneg (fun n => mul_nonneg (hw n) ((densityPeak n).nonneg_normed x))

theorem distLaw_eq_sum (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) :
    distLaw w = Measure.sum (fun n => ENNReal.ofReal (w n) •
      volume.withDensity (fun x => ENNReal.ofReal ((densityPeak n).normed volume x))) := by
  unfold distLaw
  simp_rw [density, ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (hw n) ((densityPeak n).nonneg_normed _)) (peak_summable w _),
    ENNReal.ofReal_mul (hw _)]
  rw [show (fun x : ℝ => ∑' n, ENNReal.ofReal (w n) *
      ENNReal.ofReal ((densityPeak n).normed volume x)) =
      (∑' n, ENNReal.ofReal (w n) • (fun x : ℝ =>
        ENNReal.ofReal ((densityPeak n).normed volume x))) by
    funext x
    rw [ENNReal.tsum_apply]
    rfl]
  rw [withDensity_tsum]
  · congr 1
    funext n
    exact withDensity_smul _ (((densityPeak n).contDiff (n := 0)).div_const _).continuous.measurable.ennreal_ofReal
  · intro n
    exact (measurable_const.mul (((densityPeak n).contDiff (n := 0)).div_const _).continuous.measurable.ennreal_ofReal)

def peakLaw (n : ℕ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal ((densityPeak n).normed volume x))

theorem peakLaw_prob (n : ℕ) : IsProbabilityMeasure (peakLaw n) := by
  constructor
  rw [peakLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (densityPeak n).integrable_normed
      (Filter.Eventually.of_forall ((densityPeak n).nonneg_normed)),
    (densityPeak n).integral_normed, ENNReal.ofReal_one]

theorem distLaw_prob (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hsum : HasSum w 1) : IsProbabilityMeasure (distLaw w) := by
  constructor
  rw [distLaw_eq_sum w hw, Measure.sum_apply _ MeasurableSet.univ]
  change (∑' n, (ENNReal.ofReal (w n) • peakLaw n) Set.univ) = 1
  have hp : ∀ n, peakLaw n Set.univ = 1 := fun n => (peakLaw_prob n).measure_univ
  simp_rw [Measure.smul_apply, smul_eq_mul, hp, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

theorem peakMean (i j : ℕ) : ∫ x, plateau i x ∂peakLaw j = if i = j then 1 else 0 := by
  classical
  rw [peakLaw, integral_withDensity_eq_integral_toReal_smul]
  · have hp (x : ℝ) :
        (ENNReal.ofReal ((densityPeak j).normed volume x)).toReal • plateau i x =
          (if i = j then (densityPeak j).normed volume x else 0) := by
      rw [ENNReal.toReal_ofReal ((densityPeak j).nonneg_normed x), smul_eq_mul]
      by_cases hzero : (densityPeak j).normed volume x = 0
      · simp [hzero]
      have hx : x ∈ Function.support ((densityPeak j).normed volume) := hzero
      rw [(densityPeak j).support_normed_eq] at hx
      have hclose : x ∈ Metric.closedBall (center j) (plateau j).rIn := by
        have hd : dist x (center j) < (1 / 4 : ℝ) := hx
        apply Metric.mem_closedBall.mpr
        change dist x (center j) ≤ (1 / 2 : ℝ)
        linarith
      have hplateau : plateau j x = 1 := (plateau j).one_of_mem_closedBall hclose
      by_cases hij : i = j
      · subst i
        simp [hplateau]
      · have : plateau i x = 0 := by
          by_contra hn
          exact hij (plateau_disjoint x hn (by rw [hplateau]; exact one_ne_zero))
        simp [hij, this]
    simp_rw [hp]
    split_ifs with hij
    · exact (densityPeak j).integral_normed
    · exact integral_zero _ _
  · exact (((densityPeak j).contDiff (n := 0)).div_const _).continuous.measurable.ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem plateauMean (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hsum : HasSum w 1) (i : ℕ) :
    ∫ x, plateau i x ∂distLaw w = w i := by
  classical
  let : IsProbabilityMeasure (distLaw w) := distLaw_prob w hw hsum
  have hi : Integrable (plateau i) (distLaw w) := Integrable.of_bound
    (plateau i).continuous.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((plateau i).nonneg)]
      exact (plateau i).le_one))
  rw [distLaw_eq_sum w hw] at hi ⊢
  change (∫ x, plateau i x ∂Measure.sum (fun n => ENNReal.ofReal (w n) • peakLaw n)) = w i
  change Integrable (plateau i) (Measure.sum (fun n => ENNReal.ofReal (w n) • peakLaw n)) at hi
  rw [integral_sum_measure hi]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (hw _), peakMean, smul_eq_mul]
  rw [tsum_eq_single i]
  · simp
  · intro b hb
    simp [Ne.symm hb]

def sampleSize (j : ℕ) : ℕ := 2 ^ (j * j)

abbrev PeakIndex := Σ j : ℕ, Fin (2 * sampleSize j)

instance : Countable PeakIndex := inferInstanceAs (Countable (Σ j : ℕ, Fin (2 * sampleSize j)))

theorem sampleSize_pos (j : ℕ) : 0 < sampleSize j := by unfold sampleSize; positivity

instance : Infinite PeakIndex :=
  Infinite.of_injective (fun j : ℕ => (⟨j, ⟨0, by have := sampleSize_pos j; omega⟩⟩ : PeakIndex))
    (fun _ _ h => congrArg (fun i : PeakIndex => i.1) h)

def numberPeaks : PeakIndex ≃ ℕ :=
  Classical.choice nonempty_equiv_of_countable

def blockMass (j : ℕ) : ℝ := 1 / 2 / 2 ^ j

def atomMass (j : ℕ) : ℝ := blockMass j / (2 * (sampleSize j : ℝ))

theorem atomMass_nonneg (j : ℕ) : 0 ≤ atomMass j := by unfold atomMass blockMass; positivity

def weights (n : ℕ) : ℝ := atomMass (numberPeaks.symm n).1

set_option maxHeartbeats 800000 in
theorem weights_hasSum : HasSum weights 1 := by
  have hf : ∀ j : ℕ, HasSum (fun _ : Fin (2 * sampleSize j) => atomMass j) (blockMass j) := by
    intro j
    convert hasSum_fintype (fun _ : Fin (2 * sampleSize j) => atomMass j) using 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat, atomMass]
    have hs : (sampleSize j : ℝ) ≠ 0 := by exact_mod_cast (sampleSize_pos j).ne'
    field_simp
  have hs : Summable (fun i : PeakIndex => atomMass i.1) := by
    apply (summable_sigma_of_nonneg (fun i : PeakIndex => atomMass_nonneg i.1)).mpr
    refine ⟨fun j => (hf j).summable, ?_⟩
    simpa only [fun j => (hf j).tsum_eq, blockMass] using (hasSum_geometric_two' (1 : ℝ)).summable
  exact numberPeaks.symm.hasSum_iff.mpr (HasSum.sigma_of_hasSum (hasSum_geometric_two' 1) hf hs)

def weightBlock (j : ℕ) : Finset ℕ :=
  Finset.univ.map ⟨fun i : Fin (2 * sampleSize j) => numberPeaks ⟨j, i⟩,
    fun _ _ h => eq_of_heq (Sigma.mk.inj (numberPeaks.injective h)).2⟩

theorem weightBlock_card (j : ℕ) : (weightBlock j).card = 2 * sampleSize j := by
  simp [weightBlock]

theorem weights_of_mem {j n : ℕ} (h : n ∈ weightBlock j) : weights n = atomMass j := by
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  change numberPeaks ⟨j, i⟩ = n at hi
  subst n
  rw [weights, Equiv.symm_apply_apply]

theorem finiteMean (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : HasSum w 1) (s : Finset ℕ) :
    ∫ x, finitePlateaux s x ∂distLaw w = ∑ n ∈ s, w n := by
  let : IsProbabilityMeasure (distLaw w) := distLaw_prob w hw hs
  unfold finitePlateaux
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i _ => plateauMean w hw hs i)
  · intro i _
    apply Integrable.of_bound (plateau i).continuous.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((plateau i).nonneg)]
      exact (plateau i).le_one)

theorem pointwise_lower (j : ℕ) (sample : Fin (sampleSize j) → ℝ) :
    ∃ s : Finset ℕ, (∀ i, finitePlateaux s (sample i) = 0) ∧
      1 / (4 * 2 ^ j) ≤ ∫ x, finitePlateaux s x ∂distLaw weights := by
  obtain ⟨s, _, hz, hs⟩ := disjoint_tests_lower_bound sample
    (fun n => (plateau n : ℝ → ℝ)) (weightBlock j)
    (fun x _ _ => plateau_disjoint x) (weightBlock_card j).ge weights (atomMass j)
    (atomMass_nonneg j) (fun _ ha => (weights_of_mem ha).ge)
  refine ⟨s, hz, ?_⟩
  rw [finiteMean weights (fun _ => atomMass_nonneg _) weights_hasSum]
  convert hs using 1
  unfold atomMass blockMass
  have h : (sampleSize j : ℝ) ≠ 0 := by exact_mod_cast (sampleSize_pos j).ne'
  have hj : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp
  norm_num

theorem uniformMSE_lower (j : ℕ) :
    ENNReal.ofReal ((1 / (4 * 2 ^ j) : ℝ) ^ 2) ≤
      uniformMSE (distLaw weights) finitePlateaux (sampleSize j) := by
  let : IsProbabilityMeasure (distLaw weights) :=
    distLaw_prob weights (fun _ => atomMass_nonneg _) weights_hasSum
  unfold uniformMSE
  calc
    _ = ∫⁻ _ : Fin (sampleSize j) → ℝ,
        ENNReal.ofReal ((1 / (4 * 2 ^ j) : ℝ) ^ 2)
        ∂Measure.pi (fun _ : Fin (sampleSize j) => distLaw weights) := by
      rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      obtain ⟨s, hz, hm⟩ := pointwise_lower j x
      refine le_trans ?_ (le_iSup _ s)
      apply ENNReal.ofReal_le_ofReal
      simp only [hz, Finset.sum_const_zero, zero_div, zero_sub, neg_sq]
      have : (0 : ℝ) ≤ 1 / (4 * 2 ^ j) := by positivity
      nlinarith

theorem nat_le_twoPow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    omega

theorem diagonal_rate (a C : ℝ) (ha : 0 < a) (_hC : 0 < C) (N : ℕ) :
    ∃ j, N ≤ sampleSize j ∧
      C * (sampleSize j : ℝ) ^ (-a) < (1 / (4 * 2 ^ j) : ℝ) ^ 2 := by
  obtain ⟨k, hk⟩ := exists_nat_gt C
  obtain ⟨l, hl⟩ := exists_nat_gt (((k : ℝ) + 6) / a)
  let j := max (max N l) 1
  have hjN : N ≤ j := le_trans (le_max_left N l) (le_max_left _ _)
  have hjl : l ≤ j := le_trans (le_max_right N l) (le_max_left _ _)
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (le_max_right (max N l) 1)
  have hjmul : (k : ℝ) + 6 < (j : ℝ) * a :=
    (div_lt_iff₀ ha).mp (hl.trans_le (by exact_mod_cast hjl))
  have hexp : ((k + 4 + 2 * j : ℕ) : ℝ) < ((j * j : ℕ) : ℝ) * a := by
    push_cast
    have hh := mul_lt_mul_of_pos_right hjmul (show (0 : ℝ) < j by linarith)
    have hnon := mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hj₁)
    nlinarith
  have hpow := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) hexp
  have hk' : C < (2 : ℝ) ^ k := hk.trans_le (by exact_mod_cast nat_le_twoPow k)
  rw [Real.rpow_natCast, Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow
  have hsample : (sampleSize j : ℝ) = (2 : ℝ) ^ (j * j) := by simp [sampleSize]
  have hspos : 0 < (sampleSize j : ℝ) := by exact_mod_cast sampleSize_pos j
  have hpositive : (0 : ℝ) < (sampleSize j : ℝ) ^ a := Real.rpow_pos_of_pos hspos _
  refine ⟨j, hjN.trans ?_, ?_⟩
  · exact (show j ≤ j * j by
      have hj : 1 ≤ j := le_max_right (max N l) 1
      simpa using Nat.mul_le_mul_left j hj).trans (nat_le_twoPow _)
  · rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      div_lt_iff₀ hpositive]
    have hden : (0 : ℝ) < (4 * 2 ^ j) ^ 2 := by positivity
    have hkpow : C * (4 * (2 : ℝ) ^ j) ^ 2 < (2 : ℝ) ^ (k + 4 + 2 * j) := by
      calc
        _ < (2 : ℝ) ^ k * (4 * (2 : ℝ) ^ j) ^ 2 :=
          mul_lt_mul_of_pos_right hk' hden
        _ = _ := by rw [pow_add, pow_add, Nat.mul_comm 2 j, pow_mul]; ring
    have hcross : C * (4 * (2 : ℝ) ^ j) ^ 2 < (sampleSize j : ℝ) ^ a :=
      hkpow.trans (by simpa only [hsample] using hpow)
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]
    exact (lt_div_iff₀ hden).mpr hcross

/-- Smoothness of a density alone does not give a polynomial rate for the expected
squared uniform empirical integration error over a uniformly bounded class with
uniformly bounded derivatives. The same density and class defeat every rate. -/
theorem smooth_density_no_uniform_polynomial_rate :
    ∃ (p : ℝ → ℝ) (f : Finset ℕ → ℝ → ℝ),
      ContDiff ℝ ∞ p ∧ (∀ x, 0 ≤ p x) ∧
      IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (p x))) ∧
      (∀ s, ContDiff ℝ ∞ (f s)) ∧ (∀ s x, f s x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ s x, |deriv (f s) x| ≤ M) ∧
      ∀ (a C : ℝ), 0 < a → 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
        ENNReal.ofReal (C * (n : ℝ) ^ (-a)) <
          uniformMSE (volume.withDensity (fun x => ENNReal.ofReal (p x))) f n := by
  have hw : ∀ n, 0 ≤ weights n := fun _ => atomMass_nonneg _
  refine ⟨density weights, finitePlateaux, density_smooth _, density_nonneg _ hw,
    distLaw_prob _ hw weights_hasSum, finitePlateaux_smooth, finitePlateaux_bounded,
    uniformDerivative, ?_⟩
  intro a C ha hC N
  obtain ⟨j, hj, hrate⟩ := diagonal_rate a C ha hC N
  exact ⟨sampleSize j, hj, sampleSize_pos j,
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hrate).trans_le
      (uniformMSE_lower j)⟩

end

end OMA.S_mo_245300

theorem OMA.solution : type_of% @OMA.S_mo_245300.main :=
  OMA.S_mo_245300.smooth_density_no_uniform_polynomial_rate
