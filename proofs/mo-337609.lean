import OMAStatements.S_mo_337609
import Mathlib

namespace OMA.S_mo_337609

open MeasureTheory Set

private structure UncLines : Type where
  r : ℕ → Bool
  y : ℝ

private noncomputable def uncDist (p q : UncLines) : ℝ := by
  classical
  exact if p.r = q.r then min 1 |p.y - q.y| else 1

private lemma uncDist_eq_same {p q : UncLines} (h : p.r = q.r) :
    uncDist p q = min 1 |p.y - q.y| := by
  unfold uncDist; simp [h]

private lemma uncDist_eq_diff {p q : UncLines} (h : p.r ≠ q.r) :
    uncDist p q = 1 := by
  unfold uncDist; simp [h]

private lemma uncDist_nonneg (p q : UncLines) : 0 ≤ uncDist p q := by
  by_cases h : p.r = q.r
  · rw [uncDist_eq_same h]; exact le_min zero_le_one (abs_nonneg _)
  · rw [uncDist_eq_diff h]; exact zero_le_one

private lemma uncDist_le_one (p q : UncLines) : uncDist p q ≤ 1 := by
  by_cases h : p.r = q.r
  · rw [uncDist_eq_same h]; exact min_le_left _ _
  · rw [uncDist_eq_diff h]

private noncomputable def uncMetric : MetricSpace UncLines where
  dist := uncDist
  dist_self p := by rw [uncDist_eq_same rfl]; simp
  dist_comm p q := by
    by_cases h : p.r = q.r
    · rw [uncDist_eq_same h, uncDist_eq_same h.symm, abs_sub_comm]
    · rw [uncDist_eq_diff h, uncDist_eq_diff (Ne.symm h)]
  dist_triangle p q s := by
    by_cases hpq : p.r = q.r
    · by_cases hqs : q.r = s.r
      · have hps : p.r = s.r := hpq.trans hqs
        rw [uncDist_eq_same hpq, uncDist_eq_same hqs, uncDist_eq_same hps]
        have htri : |p.y - s.y| ≤ |p.y - q.y| + |q.y - s.y| := abs_sub_le p.y q.y s.y
        rcases le_total 1 |p.y - q.y| with h1 | h1
        · calc min 1 |p.y - s.y| ≤ 1 := min_le_left _ _
            _ ≤ 1 + min 1 |q.y - s.y| := le_add_of_nonneg_right (le_min zero_le_one (abs_nonneg _))
            _ = min 1 |p.y - q.y| + min 1 |q.y - s.y| := by rw [min_eq_left h1]
        · rcases le_total 1 |q.y - s.y| with h2 | h2
          · calc min 1 |p.y - s.y| ≤ 1 := min_le_left _ _
              _ ≤ min 1 |p.y - q.y| + 1 := le_add_of_nonneg_left (le_min zero_le_one (abs_nonneg _))
              _ = min 1 |p.y - q.y| + min 1 |q.y - s.y| := by rw [min_eq_left h2]
          · rw [min_eq_right h1, min_eq_right h2]
            exact (min_le_right _ _).trans htri
      · calc uncDist p s ≤ 1 := uncDist_le_one p s
          _ ≤ uncDist p q + 1 := le_add_of_nonneg_left (uncDist_nonneg p q)
          _ = uncDist p q + uncDist q s := by rw [uncDist_eq_diff hqs]
    · calc uncDist p s ≤ 1 := uncDist_le_one p s
        _ ≤ 1 + uncDist q s := le_add_of_nonneg_right (uncDist_nonneg q s)
        _ = uncDist p q + uncDist q s := by rw [uncDist_eq_diff hpq]
  eq_of_dist_eq_zero {p q} h := by
    by_cases hr : p.r = q.r
    · rw [uncDist_eq_same hr] at h
      have habs : |p.y - q.y| = 0 := by
        rcases min_cases (1 : ℝ) |p.y - q.y| with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at h; norm_num at h
        · rw [hm] at h; exact h
      have hy : p.y = q.y := sub_eq_zero.mp (abs_eq_zero.mp habs)
      cases p; cases q; simp only at hr hy; subst hr; subst hy; rfl
    · rw [uncDist_eq_diff hr] at h
      norm_num at h

private def embed (r : ℕ → Bool) : ℝ → UncLines := fun y => ⟨r, y⟩

private lemma not_countable_cantor : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n => !(f n n)
  obtain ⟨k, hk⟩ := hf g
  have hkk : f k k = !(f k k) := congr_fun hk k
  cases hval : f k k <;> simp [hval] at hkk

private theorem w_disproof : ¬ type_of% @OMA.S_mo_337609.main := by
  intro hmain
  let _ : MetricSpace UncLines := uncMetric
  let _ : MeasurableSpace UncLines := borel UncLines
  have _ : BorelSpace UncLines := ⟨rfl⟩
  have hembed_cont : ∀ r : ℕ → Bool, Continuous (embed r) := by
    intro r
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε, hε, fun y' hy' => ?_⟩
    change uncDist ⟨r, y'⟩ ⟨r, y⟩ < ε
    rw [uncDist_eq_same (show (⟨r, y'⟩ : UncLines).r = (⟨r, y⟩ : UncLines).r from rfl)]
    exact lt_of_le_of_lt (min_le_right _ _) (by simpa [Real.dist_eq] using hy')
  have hembed_meas : ∀ r : ℕ → Bool, Measurable (embed r) := fun r =>
    (hembed_cont r).measurable
  let μ : Measure UncLines := Measure.sum (fun r : ℕ → Bool => Measure.map (embed r) volume)
  have hloc : IsLocallyFiniteMeasure μ := by
    refine ⟨fun p => ?_⟩
    refine ⟨Metric.ball p (1 / 2), Metric.ball_mem_nhds p (by norm_num), ?_⟩
    rw [Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
    have hterm : ∀ r : ℕ → Bool, r ≠ p.r →
        (Measure.map (embed r) volume) (Metric.ball p (1 / 2)) = 0 := by
      intro r hr
      rw [Measure.map_apply (hembed_meas r) Metric.isOpen_ball.measurableSet]
      have hemp : embed r ⁻¹' Metric.ball p (1 / 2) = ∅ := by
        ext y
        simp only [mem_preimage, Metric.mem_ball, mem_empty_iff_false, iff_false, not_lt]
        change (1 / 2 : ℝ) ≤ uncDist ⟨r, y⟩ p
        rw [uncDist_eq_diff hr]
        norm_num
      rw [hemp, measure_empty]
    rw [tsum_eq_single p.r hterm]
    rw [Measure.map_apply (hembed_meas p.r) Metric.isOpen_ball.measurableSet]
    have hsub : embed p.r ⁻¹' Metric.ball p (1 / 2) ⊆ Set.Ioo (p.y - 1 / 2) (p.y + 1 / 2) := by
      intro y hy
      simp only [mem_preimage, Metric.mem_ball] at hy
      change uncDist ⟨p.r, y⟩ p < 1 / 2 at hy
      rw [uncDist_eq_same (show (⟨p.r, y⟩ : UncLines).r = p.r from rfl)] at hy
      have habs : |y - p.y| < 1 / 2 := by
        rcases min_cases (1 : ℝ) |y - p.y| with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hy; linarith
        · rw [hm] at hy; exact hy
      rw [abs_lt] at habs
      exact ⟨by linarith, by linarith⟩
    calc volume (embed p.r ⁻¹' Metric.ball p (1 / 2))
        ≤ volume (Set.Ioo (p.y - 1 / 2) (p.y + 1 / 2)) := measure_mono hsub
      _ = ENNReal.ofReal ((p.y + 1 / 2) - (p.y - 1 / 2)) := Real.volume_Ioo
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hreg := (hmain UncLines μ).1
  let A : Set UncLines := {p | p.y = 0}
  have hAclosed : IsClosed A := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro p hp
    have hpy : p.y ≠ 0 := hp
    refine ⟨min (1 / 2) |p.y|, lt_min (by norm_num) (abs_pos.mpr hpy), ?_⟩
    intro q hq
    simp only [Metric.mem_ball] at hq
    change uncDist q p < min (1 / 2) |p.y| at hq
    have hq1 : uncDist q p < 1 / 2 := lt_of_lt_of_le hq (min_le_left _ _)
    have hqr : q.r = p.r := by
      by_contra hne
      rw [uncDist_eq_diff hne] at hq1
      norm_num at hq1
    rw [uncDist_eq_same hqr] at hq hq1
    have habs : |q.y - p.y| < |p.y| := by
      have hm : min 1 |q.y - p.y| = |q.y - p.y| := by
        apply min_eq_right
        rcases min_cases (1 : ℝ) |q.y - p.y| with ⟨h, _⟩ | ⟨_, h⟩
        · rw [h] at hq1; linarith
        · linarith
      rw [hm] at hq
      exact lt_of_lt_of_le hq (min_le_right _ _)
    intro hqy
    change q.y = 0 at hqy
    rw [hqy, zero_sub, abs_neg] at habs
    exact lt_irrefl _ habs
  have hAmeas : MeasurableSet A := hAclosed.measurableSet
  have hμA : μ A = 0 := by
    rw [Measure.sum_apply _ hAmeas]
    have hzero : ∀ r : ℕ → Bool, (Measure.map (embed r) volume) A = 0 := by
      intro r
      rw [Measure.map_apply (hembed_meas r) hAmeas]
      have hpre : embed r ⁻¹' A = {0} := by
        ext y; simp [embed, A]
      rw [hpre, Real.volume_singleton]
    simp [hzero]
  have hlt : μ A < 1 := by rw [hμA]; exact zero_lt_one
  obtain ⟨U, hAU, hUopen, hUlt⟩ := hreg.outerRegular hAmeas 1 hlt
  have hpick : ∀ r : ℕ → Bool, ∃ n : ℕ,
      ENNReal.ofReal (1 / ((n : ℝ) + 2)) ≤ volume (embed r ⁻¹' U) := by
    intro r
    have hmem : (⟨r, 0⟩ : UncLines) ∈ U := hAU rfl
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hUopen ⟨r, 0⟩ hmem
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hεpos zero_lt_one)
    refine ⟨n, ?_⟩
    have h1 : 1 / ((n : ℝ) + 2) < min ε 1 := by
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by
        gcongr; linarith
      exact lt_of_le_of_lt hle hn
    have hsub : Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 2)) ⊆ embed r ⁻¹' U := by
      intro y hy
      apply hball
      simp only [Metric.mem_ball]
      change uncDist ⟨r, y⟩ ⟨r, 0⟩ < ε
      rw [uncDist_eq_same (show (⟨r, y⟩ : UncLines).r = (⟨r, 0⟩ : UncLines).r from rfl)]
      simp only [sub_zero]
      have hyabs : |y| = y := abs_of_pos hy.1
      rw [hyabs]
      exact lt_of_le_of_lt (min_le_right _ _) (lt_trans hy.2 (lt_of_lt_of_le h1 (min_le_left _ _)))
    calc ENNReal.ofReal (1 / ((n : ℝ) + 2))
        = ENNReal.ofReal (1 / ((n : ℝ) + 2) - 0) := by simp
      _ = volume (Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 2))) := Real.volume_Ioo.symm
      _ ≤ volume (embed r ⁻¹' U) := measure_mono hsub
  classical
  let f : (ℕ → Bool) → ℕ := fun r => Classical.choose (hpick r)
  have hf : ∀ r : ℕ → Bool, ENNReal.ofReal (1 / ((f r : ℝ) + 2)) ≤ volume (embed r ⁻¹' U) :=
    fun r => Classical.choose_spec (hpick r)
  have hinf : ∃ n₀ : ℕ, (f ⁻¹' {n₀}).Infinite := by
    by_contra hall
    push Not at hall
    have hcnt : (Set.univ : Set (ℕ → Bool)).Countable := by
      have hunion : (Set.univ : Set (ℕ → Bool)) = ⋃ n : ℕ, f ⁻¹' {n} := by
        ext r; simp
      rw [hunion]
      exact Set.countable_iUnion (fun n => (hall n).countable)
    exact not_countable_cantor (Set.countable_univ_iff.mp hcnt)
  obtain ⟨n₀, hn₀⟩ := hinf
  obtain ⟨F, hFsub, hFcard⟩ := hn₀.exists_subset_card_eq (n₀ + 2)
  have hge : (1 : ENNReal) ≤ μ U := by
    rw [Measure.sum_apply _ hUopen.measurableSet]
    have hsum1 : ∑ r ∈ F, (Measure.map (embed r) volume) U ≤
        ∑' r : ℕ → Bool, (Measure.map (embed r) volume) U :=
      ENNReal.sum_le_tsum F
    have hsum2 : ∑ r ∈ F, ENNReal.ofReal (1 / ((n₀ : ℝ) + 2)) ≤
        ∑ r ∈ F, (Measure.map (embed r) volume) U := by
      apply Finset.sum_le_sum
      intro r hr
      rw [Measure.map_apply (hembed_meas r) hUopen.measurableSet]
      have hfr : f r = n₀ := hFsub hr
      rw [← hfr]
      exact hf r
    have hsum3 : ∑ r ∈ F, ENNReal.ofReal (1 / ((n₀ : ℝ) + 2)) = 1 := by
      rw [Finset.sum_const, hFcard, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hne : ((n₀ : ℝ) + 2) ≠ 0 := by positivity
      have hprod : ((n₀ + 2 : ℕ) : ℝ) * (1 / ((n₀ : ℝ) + 2)) = 1 := by
        push_cast
        field_simp
      rw [hprod, ENNReal.ofReal_one]
    exact hsum3 ▸ hsum2.trans hsum1
  exact not_lt_of_ge hge hUlt

end OMA.S_mo_337609

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337609.main) := OMA.S_mo_337609.w_disproof
