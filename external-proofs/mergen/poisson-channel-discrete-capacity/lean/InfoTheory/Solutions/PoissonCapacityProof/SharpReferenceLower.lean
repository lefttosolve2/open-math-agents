import InfoTheory.Solutions.PoissonCapacityProof.ReferenceTransfer
import InfoTheory.Solutions.PoissonCapacityProof.PoissonJitterEntropy
import Mathlib.Analysis.PSeries

open MeasureTheory Set Filter
open scoped BigOperators Topology
open InfoTheory
open InfoTheory.Problems.PoissonChannelDiscreteCapacity

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

private theorem abs_log_rootCellLength_le (n : ℕ) :
    |Real.log (rootCellLength n)| ≤ (n : ℝ) + 1 := by
  have hb : 0 < rootCellLength n := rootCellLength_pos n
  have hlog := Real.log_le_sub_one_of_pos hb
  have hinvlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [Real.log_inv] at hinvlog
  have hinv : (rootCellLength n)⁻¹ ≤ (n : ℝ) + 1 := by
    rw [rootCellLength_eq_div, inv_div]
    have h₁ : Real.sqrt ((n : ℝ) + 1) ≤ n + 1 := by
      apply Real.sqrt_le_iff.mpr
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact ⟨by positivity, by nlinarith⟩
    have h₂ : Real.sqrt (n : ℝ) ≤ n + 1 :=
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)).trans h₁
    linarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [rootCellLength_le_two n, Nat.cast_nonneg (α := ℝ) n]

theorem log_rootCellLength_geometric_summable :
    Summable (fun y => (1 / 2 : ℝ) ^ y * |Real.log (rootCellLength y)|) := by
  refine geometric_statistic_summable (C := 1) ?_
  simpa only [one_mul] using abs_log_rootCellLength_le

private theorem rootReference_le_defect {m : ℝ} (hm : 0 < m) (y : ℕ) :
    rootReference m y ≤ (1 + (y : ℝ)⁻¹) * rootCellLength y / (2 * m) := by
  cases y with
  | zero =>
      have h := rootReference_zero_le hm
      have heq : (1 + ((0 : ℕ) : ℝ)⁻¹) * rootCellLength 0 / (2 * m) = 1 / m := by
        norm_num [rootCellLength]
        field_simp
      exact h.trans_eq heq.symm
  | succ y =>
      simpa only [one_div] using rootReference_le_cell hm (Nat.succ_pos y)

private theorem geometric_inv_nat_summable :
    Summable (fun y : ℕ => (1 / 2 : ℝ) ^ y * |(y : ℝ)⁻¹|) := by
  apply geometric_statistic_summable (C := 1)
  intro y
  cases y with
  | zero => norm_num
  | succ y =>
      have hy : (1 : ℝ) ≤ (y.succ : ℝ) := by exact_mod_cast Nat.succ_pos y
      rw [abs_of_nonneg (by positivity)]
      have h : ((y.succ : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
      linarith

/-- A finite absolute constant controlling the reference output entropy defect. -/
noncomputable def rootReferenceDefectConstant : ℝ :=
  (∑' y : ℕ, (y : ℝ) ^ (-3 / 2 : ℝ)) / 2

private theorem rootReference_inv_expect_le {m : ℝ} (hm : 0 < m) :
    (∑' y : ℕ, rootReference m y * (y : ℝ)⁻¹) ≤ rootReferenceDefectConstant / m := by
  have hsum : Summable (fun y : ℕ => (y : ℝ) ^ (-3 / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  rw [rootReferenceDefectConstant, div_div, ← tsum_div_const]
  apply (rootReference_statistic_summable hm _ geometric_inv_nat_summable).tsum_le_tsum _
    (hsum.div_const _)
  intro y
  cases y with
  | zero => norm_num
  | succ y =>
      have hy : (0 : ℝ) < (y.succ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos y)
      calc
        rootReference m y.succ * ((y.succ : ℕ) : ℝ)⁻¹
            ≤ ((1 / Real.sqrt (y.succ : ℝ)) / (2 * m)) * ((y.succ : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (rootReference_pos_index_le hm (Nat.succ_pos y))
            (by positivity)
        _ = _ := by
          let r : ℝ := (y.succ : ℝ)
          change (1 / Real.sqrt r / (2 * m)) * r⁻¹ = r ^ (-3 / 2 : ℝ) / (2 * m)
          have hr : 0 < r := hy
          rw [div_mul_eq_mul_div, Real.sqrt_eq_rpow, one_div,
            ← Real.rpow_neg hr.le, ← Real.rpow_neg_one, ← Real.rpow_add hr]
          norm_num

theorem rootReference_entropy_height {m : ℝ} (hm : 0 < m) :
    Real.log (2 * m) - rootReferenceDefectConstant / m ≤
      (∑' y, entropyTerm (rootReference m y)) +
        (∑' y, rootReference m y * Real.log (rootCellLength y)) := by
  let p := rootReferenceLaw m hm
  have he : Summable (fun y => entropyTerm (rootReference m y)) :=
    p.entropySummable
  have hlogwidth := rootReference_statistic_summable hm _ log_rootCellLength_geometric_summable
  have hinv := rootReference_statistic_summable hm _ geometric_inv_nat_summable
  have hm2 : 0 < 2 * m := by positivity
  have hpoint (y : ℕ) :
      Real.log (2 * m) * rootReference m y ≤ entropyTerm (rootReference m y) +
        rootReference m y * Real.log (rootCellLength y) + rootReference m y * (y : ℝ)⁻¹ := by
    let r := rootReference m y
    have hr : 0 ≤ r := rootReference_nonneg hm.le y
    rcases hr.eq_or_lt with h | h
    · simp [show rootReference m y = 0 from h.symm, entropyTerm]
    · have hy : 0 < 1 + (y : ℝ)⁻¹ := by positivity
      have hw := rootCellLength_pos y
      have hlog := Real.log_le_log h (rootReference_le_defect hm y)
      rw [Real.log_div (mul_pos hy hw).ne' hm2.ne', Real.log_mul hy.ne' hw.ne'] at hlog
      have hlog' := Real.log_le_sub_one_of_pos hy
      have hh : Real.log r ≤ Real.log (rootCellLength y) + (y : ℝ)⁻¹ - Real.log (2 * m) := by
        linarith
      have hk := mul_le_mul_of_nonneg_left hh h.le
      change Real.log (2 * m) * r ≤ entropyTerm r + r * Real.log (rootCellLength y) + r * (y : ℝ)⁻¹
      unfold entropyTerm
      nlinarith
  have hsum := (p.hasSum.summable.mul_left (Real.log (2 * m))).tsum_le_tsum hpoint
    ((he.add hlogwidth).add hinv)
  change (∑' y, Real.log (2 * m) * rootReference m y) ≤ _ at hsum
  rw [tsum_mul_left, (rootReference_hasSum_one hm (fun _ hx => poisson_hasSum_one hx)).tsum_eq,
    mul_one, (he.add hlogwidth).tsum_add hinv,
    he.tsum_add hlogwidth] at hsum
  have hdef := rootReference_inv_expect_le hm
  change _ ≤ (∑' y, entropyTerm (rootReference m y)) +
    (∑' y, rootReference m y * Real.log (rootCellLength y)) +
    (∑' y, rootReference m y * (y : ℝ)⁻¹) at hsum
  linarith

private theorem eventually_interval_average_le_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hcont : ∀ m : ℝ, ContinuousOn f (Icc 0 m)) (hlim : Tendsto f atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, (∫ t in (0 : ℝ)..m, f t) / m ≤ L + ε := by
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show L < L + ε / 2 by linarith)))
  let B := max B₀ 1
  have hB : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hBf : ∀ t ≥ B, f t ≤ L + ε / 2 := fun t ht =>
    (hB₀ t ((le_max_left _ _).trans ht)).le
  let C := (∫ t in (0 : ℝ)..B, f t) - (L + ε / 2) * B
  have hC : Tendsto (fun m : ℝ => C / m) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.const_mul C)
  filter_upwards [eventually_ge_atTop B,
    hC.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with m hm hCm
  have hm' : 0 < m := hB.trans_le hm
  have hi₁ : IntervalIntegrable f volume 0 B :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hB.le).2 (hcont B).integrableOn_Icc
  have hi₂ : IntervalIntegrable f volume B m :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hm).2
      (((hcont m).mono (Icc_subset_Icc_left hB.le)).integrableOn_Icc)
  have hi : (∫ t in B..m, f t) ≤ (L + ε / 2) * (m - B) := by
    calc
      _ ≤ ∫ _ in B..m, L + ε / 2 :=
        intervalIntegral.integral_mono_on hm hi₂ intervalIntegrable_const
          (fun t ht => hBf t ht.1)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  calc
    _ ≤ ((∫ t in (0 : ℝ)..B, f t) + (L + ε / 2) * (m - B)) / m :=
      div_le_div_of_nonneg_right (add_le_add_right hi _) hm'.le
    _ = L + ε / 2 + C / m := by unfold C; field_simp; ring
    _ ≤ L + ε := by linarith

noncomputable def rootCenteredConditionalEntropy (t : ℝ) : ℝ :=
  rootConditionalEntropy t + ∑' y, poissonTrans 0 (t ^ 2) y * Real.log (rootCellLength y)

theorem continuousOn_rootCenteredConditionalEntropy (m : ℝ) :
    ContinuousOn rootCenteredConditionalEntropy (Icc 0 m) :=
  (continuousOn_rootConditionalEntropy m).add
    (continuousOn_root_expectation m _ log_rootCellLength_geometric_summable)

theorem rootCenteredConditionalEntropy_average_eq {m : ℝ} (hm : 0 < m) :
    (∫ t in (0 : ℝ)..m, rootCenteredConditionalEntropy t) / m =
      (∫ t in (0 : ℝ)..m, rootConditionalEntropy t) / m +
        (∑' y, rootReference m y * Real.log (rootCellLength y)) := by
  have h₁ : IntervalIntegrable rootConditionalEntropy volume 0 m :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hm.le).2
      (continuousOn_rootConditionalEntropy m).integrableOn_Icc
  have h₂ : IntervalIntegrable
      (fun t => ∑' y, poissonTrans 0 (t ^ 2) y * Real.log (rootCellLength y)) volume 0 m :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hm.le).2
      (continuousOn_root_expectation m _ log_rootCellLength_geometric_summable).integrableOn_Icc
  unfold rootCenteredConditionalEntropy
  rw [intervalIntegral.integral_add h₁ h₂, add_div,
    rootReference_expectation_exchange hm _ log_rootCellLength_geometric_summable]

/-- Conditional width-entropy convergence gives a sharp lower bound for the reference input. -/
theorem rootReferenceMI_sharp_lower_of_limit {L : ℝ}
    (hlim : Tendsto rootCenteredConditionalEntropy atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop,
      Real.log (2 * m) - L - ε ≤ rootReferenceMI m := by
  have hdef : Tendsto (fun m : ℝ => rootReferenceDefectConstant / m) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.const_mul rootReferenceDefectConstant)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_interval_average_le_of_tendsto continuousOn_rootCenteredConditionalEntropy hlim
      (show 0 < ε / 2 by positivity),
    hdef.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with m hm havg herror
  rw [rootCenteredConditionalEntropy_average_eq hm] at havg
  have hheight := rootReference_entropy_height hm
  unfold rootReferenceMI
  linarith

/-- The sharp reference bound transfers to the frozen finite-input supremum. -/
theorem rootReference_sharp_lower_of_limit {L : ℝ}
    (hlim : Tendsto rootCenteredConditionalEntropy atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop,
      Real.log (2 * m) - L - ε ≤ Real.log 2 * dtpcCapacity 0 (m ^ 2) (m ^ 2) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), rootReferenceMI_sharp_lower_of_limit hlim hε]
    with m hm h
  exact h.trans (rootReferenceMI_le_capacity hm)

theorem rootCenteredConditionalEntropy_eq_jitter (t : ℝ) :
    rootCenteredConditionalEntropy t = poissonJitterEntropy (t ^ 2) := by
  have hwidth (y : ℕ) : rootCellLength y = jitterWidth y := by
    rw [jitterWidth_eq_sqrtCountWidth]
    rfl
  unfold rootCenteredConditionalEntropy rootConditionalEntropy poissonJitterEntropy
  simp only [hwidth]
  rw [show (∑' y, entropyTerm (poissonTrans 0 (t ^ 2) y)) =
      Real.log 2 * ∑' y, negPLogP (poissonTrans 0 (t ^ 2) y) from
    (poisson_entropy_nats_hasSum_of_nonneg (sq_nonneg t)).tsum_eq]

theorem rootCenteredConditionalEntropy_tendsto :
    Tendsto rootCenteredConditionalEntropy atTop (𝓝 ((Real.log (2 * Real.pi) + 1) / 2)) := by
  simpa only [Function.comp_def, ← rootCenteredConditionalEntropy_eq_jitter] using
    poisson_jitter_entropy_tendsto.comp (tendsto_pow_atTop (n := 2) (by decide))

/-- The finite-input peak-only Poisson capacity has the sharp uniform-root lower bound. -/
theorem frozen_capacity_sharp_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop,
      Real.log (2 * m) - (Real.log (2 * Real.pi) + 1) / 2 - ε ≤
        Real.log 2 * dtpcCapacity 0 (m ^ 2) (m ^ 2) :=
  rootReference_sharp_lower_of_limit rootCenteredConditionalEntropy_tendsto hε

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
