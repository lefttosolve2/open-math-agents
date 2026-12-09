import OMAStatements.S_mo_327223
import Mathlib

-- Problem: Smoothness of expectation
-- Statement: statements/mo-327223.lean (declaration OMA.S_mo_327223.main)
-- Credit: @mjkang-estrella

/-!
Proof of the counterexample for https://mathoverflow.net/questions/327223.
Parts: A hitting times of continuous paths; B their measurability; C the solution as the pathwise
Riemann sum limit of the stochastic integral, adaptedness; D pathwise exit-time estimates;
E law of Brownian paths, symmetry, a Fatou-type lemma; F the two failures and the assembly.
-/

namespace OMA.S_mo_327223

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-! ## Part A: hitting times of continuous paths -/

section PartA

variable {Ω : Type*}

lemma nn0 (a : ℝ≥0) : (0 : ℝ≥0) ≤ a := by positivity

lemma mem_S_iff (y : ℝ) : y ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ ↔ 1 ≤ |y| := by
  rw [Set.mem_compl_iff, Set.mem_Ioo, ← abs_lt, not_lt]

lemma isClosed_S : IsClosed (Set.Ioo (-1 : ℝ) 1)ᶜ := isOpen_Ioo.isClosed_compl

lemma hit_mem {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (hc : Continuous fun s => Y s ω) {S : Set ℝ}
    (hS : IsClosed S) {n m : ℝ≥0} (h : ∃ j ∈ Set.Icc n m, Y j ω ∈ S) :
    Y (hittingBtwn Y S n m ω) ω ∈ S := by
  classical
  have hne : (Set.Icc n m ∩ {i | Y i ω ∈ S}).Nonempty := by
    obtain ⟨j, hj, hjS⟩ := h
    exact ⟨j, hj, hjS⟩
  have hcl : IsClosed (Set.Icc n m ∩ {i | Y i ω ∈ S}) := isClosed_Icc.inter (hS.preimage hc)
  have hmem := hcl.csInf_mem hne bddBelow_Icc.inter_of_left
  simp only [hittingBtwn, if_pos h]
  exact hmem.2

lemma hit_le_iff {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} (hc : Continuous fun s => Y s ω) {S : Set ℝ}
    (hS : IsClosed S) {t T r : ℝ≥0} (hr : r < T) :
    hittingBtwn Y S t T ω ≤ r ↔ ∃ j ∈ Set.Icc t r, Y j ω ∈ S := by
  classical
  constructor
  · intro h
    have hex : ∃ j ∈ Set.Icc t T, Y j ω ∈ S := by
      by_contra hne
      have : hittingBtwn Y S t T ω = T := by simp only [hittingBtwn, if_neg hne]
      rw [this] at h
      exact absurd h (not_le.2 hr)
    exact ⟨hittingBtwn Y S t T ω, ⟨le_hittingBtwn_of_exists hex, h⟩, hit_mem hc hS hex⟩
  · rintro ⟨j, hj, hjS⟩
    exact (hittingBtwn_le_of_mem hj.1 (hj.2.trans hr.le) hjS).trans hj.2

lemma hit_eq_end {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} {S : Set ℝ} {t T : ℝ≥0}
    (h : ∀ j ∈ Set.Icc t T, Y j ω ∉ S) : hittingBtwn Y S t T ω = T := by
  classical
  have : ¬ ∃ j ∈ Set.Icc t T, Y j ω ∈ S := fun ⟨j, hj, hjS⟩ => h j hj hjS
  simp only [hittingBtwn, if_neg this]

lemma le_hit {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} {S : Set ℝ} {t T r : ℝ≥0} (hr : r ≤ T)
    (h : ∀ j ∈ Set.Ico t r, Y j ω ∉ S) : r ≤ hittingBtwn Y S t T ω := by
  by_contra hlt
  obtain ⟨j, hj, hjS⟩ := (hittingBtwn_lt_iff r hr).1 (not_le.1 hlt)
  exact h j hj hjS

lemma abs_le_one_of_lt {f : ℝ≥0 → ℝ} (hc : Continuous f) {a : ℝ≥0} (ha : 0 < a)
    (h : ∀ s < a, |f s| < 1) : |f a| ≤ 1 := by
  have hmem : a ∈ closure (Set.Iio a) := by
    rw [closure_Iio' (show (Set.Iio a).Nonempty from ⟨0, ha⟩)]
    exact Set.mem_Iic.2 le_rfl
  have hcl : IsClosed {s | |f s| ≤ 1} := isClosed_le (continuous_abs.comp hc) continuous_const
  exact (hcl.closure_subset_iff.2 (fun s hs => (h s hs).le)) hmem

end PartA

/-! ## Part B: measurability of hitting times -/

section PartB

variable {Ω : Type*}

lemma mset_exists [m : MeasurableSpace Ω] (Y : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0)
    (hY : ∀ r ∈ Set.Icc a b, Measurable (Y r)) (hc : ∀ ω, Continuous fun s => Y s ω) :
    MeasurableSet {ω | ∃ j ∈ Set.Icc a b, 1 ≤ |Y j ω|} := by
  obtain ⟨D, hDs, hDc, hDd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (Set.Icc a b)).exists_countable_dense_subset
  have key : {ω | ∃ j ∈ Set.Icc a b, 1 ≤ |Y j ω|} =
      ⋂ k : ℕ, ⋃ q ∈ D, {ω | 1 - 1 / ((k : ℝ) + 1) < |Y q ω|} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, hjY⟩ k
      have hU : IsOpen {s | 1 - 1 / ((k : ℝ) + 1) < |Y s ω|} :=
        isOpen_lt continuous_const (continuous_abs.comp (hc ω))
      have hjU : j ∈ {s | 1 - 1 / ((k : ℝ) + 1) < |Y s ω|} := by
        change 1 - 1 / ((k : ℝ) + 1) < |Y j ω|
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      obtain ⟨q, hqU, hqD⟩ := mem_closure_iff.1 (hDd hj) _ hU hjU
      exact ⟨q, hqD, hqU⟩
    · intro h
      obtain ⟨q0, hq0D, -⟩ := h 0
      have hab : a ≤ b := (hDs hq0D).1.trans (hDs hq0D).2
      obtain ⟨j, hj, hjmax⟩ := (isCompact_Icc : IsCompact (Set.Icc a b)).exists_isMaxOn
        (Set.nonempty_Icc.2 hab) (continuous_abs.comp (hc ω)).continuousOn
      refine ⟨j, hj, ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      obtain ⟨q, hqD, hq⟩ := h k
      have h1 := hjmax (hDs hqD)
      simp only [Set.mem_setOf_eq, Function.comp_apply] at h1
      linarith
  rw [key]
  refine MeasurableSet.iInter fun k => MeasurableSet.biUnion hDc fun q hq => ?_
  exact measurableSet_lt measurable_const (hY q (hDs hq)).abs

lemma mset_hit_le [m : MeasurableSpace Ω] (Y : ℝ≥0 → Ω → ℝ) (t T r : ℝ≥0)
    (hY : ∀ r' ≤ r, Measurable (Y r')) (hc : ∀ ω, Continuous fun s => Y s ω) :
    MeasurableSet {ω | hittingBtwn Y (Set.Ioo (-1 : ℝ) 1)ᶜ t T ω ≤ r} := by
  by_cases hr : r < T
  · have : {ω | hittingBtwn Y (Set.Ioo (-1 : ℝ) 1)ᶜ t T ω ≤ r} =
        {ω | ∃ j ∈ Set.Icc t r, 1 ≤ |Y j ω|} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      rw [hit_le_iff (hc ω) isClosed_S hr]
      simp_rw [mem_S_iff]
    rw [this]
    exact mset_exists Y t r (fun r' hr' => hY r' hr'.2) hc
  · have : {ω | hittingBtwn Y (Set.Ioo (-1 : ℝ) 1)ᶜ t T ω ≤ r} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact (hittingBtwn_le ω).trans (not_lt.1 hr)
    rw [this]
    exact MeasurableSet.univ

lemma measurable_hit [MeasurableSpace Ω] (Y : ℝ≥0 → Ω → ℝ) (hY : ∀ r, Measurable (Y r))
    (hc : ∀ ω, Continuous fun s => Y s ω) (t T : ℝ≥0) :
    Measurable (hittingBtwn Y (Set.Ioo (-1 : ℝ) 1)ᶜ t T) :=
  measurable_of_Iic fun r => mset_hit_le Y t T r (fun r' _ => hY r') hc

end PartB

/-! ## Part C: the solution is the pathwise Riemann–Itô integral; adaptedness -/

section PartC

variable {Ω : Type*}

lemma grid_zero (t s : ℝ≥0) (n : ℕ) : grid t s n 0 = t := by simp [grid]

lemma grid_n (t s : ℝ≥0) {n : ℕ} (hn : n ≠ 0) (hts : t ≤ s) : grid t s n n = s := by
  have : ((n : ℝ≥0) / n) = 1 := div_self (Nat.cast_ne_zero.2 hn)
  simp only [grid, this, one_mul]
  exact add_tsub_cancel_of_le hts

lemma coe_grid (t s : ℝ≥0) (n k : ℕ) (hts : t ≤ s) :
    (grid t s n k : ℝ) = t + (k / n) * (s - t) := by
  simp [grid, NNReal.coe_sub hts]

lemma grid_mono (t s : ℝ≥0) (n : ℕ) : Monotone (grid t s n) := by
  intro k k' hkk'
  simp only [grid]
  gcongr

lemma grid_le (t s : ℝ≥0) {n k : ℕ} (hk : k ≤ n) (hts : t ≤ s) : grid t s n k ≤ s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [grid, hts]
  · calc grid t s n k ≤ grid t s n n := grid_mono t s n hk
      _ = s := grid_n t s hn.ne' hts

lemma grid_succ_sub (t s : ℝ≥0) {n : ℕ} (hn : n ≠ 0) (hts : t ≤ s) (k : ℕ) :
    (grid t s n (k + 1) : ℝ) - grid t s n k = (s - t) / n := by
  rw [coe_grid _ _ _ _ hts, coe_grid _ _ _ _ hts]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  push_cast
  field_simp
  ring

lemma riemann_tendsto (b : ℝ≥0 → ℝ) (σ : ℝ≥0) (hb : ContinuousAt b σ) {t s : ℝ≥0}
    (hts : t ≤ s) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      (if grid t s n k ≤ σ then (1 : ℝ) else 0) * (b (grid t s n (k + 1)) - b (grid t s n k)))
      atTop (𝓝 (b (min s σ) - b (min t σ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hbδ⟩ := Metric.continuousAt_iff.1 hb ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (((s : ℝ) - t) / δ)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hterm : ∀ k, (if grid t s n k ≤ σ then (1 : ℝ) else 0) *
      (b (grid t s n (k + 1)) - b (grid t s n k)) =
      (b (min (grid t s n (k + 1)) σ) - b (min (grid t s n k) σ)) +
      (if grid t s n k ≤ σ ∧ σ < grid t s n (k + 1) then b (grid t s n (k + 1)) - b σ else 0) := by
    intro k
    have hmono : grid t s n k ≤ grid t s n (k + 1) := grid_mono t s n (Nat.le_succ k)
    by_cases h1 : grid t s n k ≤ σ
    · by_cases h2 : σ < grid t s n (k + 1)
      · rw [if_pos h1, if_pos ⟨h1, h2⟩, min_eq_left h1, min_eq_right h2.le]
        ring
      · push Not at h2
        rw [if_pos h1, if_neg (fun h => absurd h.2 (not_lt.2 h2)), min_eq_left h1, min_eq_left h2]
        ring
    · push Not at h1
      rw [if_neg (not_le.2 h1), if_neg (fun h => absurd h.1 (not_le.2 h1)), min_eq_right h1.le,
        min_eq_right (h1.le.trans hmono)]
      ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib,
    Finset.sum_range_sub (fun k => b (min (grid t s n k) σ)), grid_n t s hn0 hts, grid_zero,
    ← Finset.sum_filter, Real.dist_eq, add_sub_cancel_left]
  set F := (Finset.range n).filter (fun k => grid t s n k ≤ σ ∧ σ < grid t s n (k + 1)) with hF
  have hcard : F.card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha a' ha' => ?_
    rw [hF, Finset.mem_filter] at ha ha'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := grid_mono t s n (Nat.succ_le_of_lt h)
      exact absurd (this.trans ha'.2.1) (not_le.2 ha.2.2)
    · have := grid_mono t s n (Nat.succ_le_of_lt h)
      exact absurd (this.trans ha.2.1) (not_le.2 ha'.2.2)
  obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.1 hcard
  rcases Finset.subset_singleton_iff.1 ha with h0 | h1
  · rw [h0, Finset.sum_empty, abs_zero]
    exact hε
  · rw [h1, Finset.sum_singleton]
    have haF : a ∈ F := by rw [h1]; exact Finset.mem_singleton_self a
    rw [hF, Finset.mem_filter] at haF
    have hd : dist (grid t s n (a + 1)) σ < δ := by
      rw [NNReal.dist_eq]
      have h1' : (grid t s n a : ℝ) ≤ σ := by exact_mod_cast haF.2.1
      have h2' : (σ : ℝ) < grid t s n (a + 1) := by exact_mod_cast haF.2.2
      have hstep := grid_succ_sub t s hn0 hts a
      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hst : (0 : ℝ) ≤ (s : ℝ) - t := sub_nonneg.2 (by exact_mod_cast hts)
      have hsmall : ((s : ℝ) - t) / n < δ := by
        rw [div_lt_iff₀ hnpos]
        have hN' : ((s : ℝ) - t) / δ < n := by
          have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
          linarith
        rw [div_lt_iff₀ hδ] at hN'
        linarith
      rw [abs_of_pos (by linarith)]
      linarith
    have := hbδ hd
    rwa [Real.dist_eq] at this

lemma sol_sub (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) (s : ℝ≥0) (ω : Ω) :
    sol B t x s ω - x = B (min s (exitTime B ω)) ω - B (min t (exitTime B ω)) ω := by
  simp [sol]

lemma sol_riemann (B : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous fun s => B s ω) (t : ℝ≥0) (x : ℝ)
    (s : ℝ≥0) (ω : Ω) (hts : t ≤ s) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        coeff B (grid t s n k) ω * (B (grid t s n (k + 1)) ω - B (grid t s n k) ω))
        atTop (𝓝 (sol B t x s ω - x)) := by
  rw [sol_sub]
  exact riemann_tendsto (fun r => B r ω) (exitTime B ω) (hcont ω).continuousAt hts

lemma sol_self (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) (ω : Ω) : sol B t x t ω = x := by
  simp [sol]

lemma continuous_sol (B : ℝ≥0 → Ω → ℝ) (hcont : ∀ ω, Continuous fun s => B s ω) (t : ℝ≥0)
    (x : ℝ) (ω : Ω) : Continuous fun s => sol B t x s ω := by
  unfold sol
  exact continuous_const.add (((hcont ω).comp (continuous_id.min continuous_const)).sub
    continuous_const)

lemma measurable_exitTime [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) : Measurable (exitTime B) :=
  measurable_hit B hmeas hcont 0 2

lemma measurable_stopped [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun ω => B (τ ω) ω := by
  have hj : Measurable (Function.uncurry B) :=
    measurable_uncurry_of_continuous_of_measurable hcont hmeas
  exact hj.comp (hτ.prodMk measurable_id)

lemma measurable_sol [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) (t : ℝ≥0) (x : ℝ) (s : ℝ≥0) :
    Measurable (sol B t x s) := by
  have hσ := measurable_exitTime B hmeas hcont
  unfold sol
  exact measurable_const.add ((measurable_stopped B hmeas hcont (measurable_const.min hσ)).sub
    (measurable_stopped B hmeas hcont (measurable_const.min hσ)))

lemma measurable_tau [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) (t : ℝ≥0) (x : ℝ) (T : ℝ≥0) :
    Measurable (hittingBtwn (sol B t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t T) :=
  measurable_hit (sol B t x) (measurable_sol B hmeas hcont t x) (continuous_sol B hcont t x) t T

lemma exitTime_lt_iff (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    exitTime B ω < s ↔ ∃ q : ℚ, exitTime B ω ≤ Real.toNNReal q ∧ Real.toNNReal q < s := by
  constructor
  · intro h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (exitTime B ω : ℝ) < s by exact_mod_cast h)
    have hq0 : (0 : ℝ) ≤ q := (NNReal.coe_nonneg _).trans hq1.le
    refine ⟨q, ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
      exact hq1.le
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]
      exact hq2
  · rintro ⟨q, h1, h2⟩
    exact h1.trans_lt h2

lemma coeff_adapted [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) :
    Adapted (Filtration.natural B fun s => (hmeas s).stronglyMeasurable) (coeff B) := by
  intro s
  set F := Filtration.natural B fun s => (hmeas s).stronglyMeasurable with hFdef
  have hBF : ∀ r ≤ s, Measurable[F s] (B r) := fun r hr =>
    ((Filtration.stronglyAdapted_natural (fun s => (hmeas s).stronglyMeasurable) r).measurable).mono
      (F.mono hr) le_rfl
  have hset : MeasurableSet[F s] {ω | exitTime B ω < s} := by
    have : {ω | exitTime B ω < s} =
        ⋃ q : ℚ, {ω | exitTime B ω ≤ Real.toNNReal q ∧ Real.toNNReal q < s} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      exact exitTime_lt_iff B s ω
    rw [this]
    refine MeasurableSet.iUnion fun q => ?_
    by_cases hq : Real.toNNReal q < s
    · simp only [hq, and_true]
      exact @mset_hit_le Ω (F s) B 0 2 _ (fun r' hr' => hBF r' (hr'.trans hq.le)) hcont
    · simp only [hq, and_false, Set.setOf_false]
      exact @MeasurableSet.empty Ω (F s)
  have hset' : MeasurableSet[F s] {ω | s ≤ exitTime B ω} := by
    have := hset.compl
    simpa [Set.compl_setOf, not_lt] using this
  unfold coeff
  exact Measurable.ite hset' measurable_const measurable_const

lemma sol_adapted [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ) (hmeas : ∀ s, Measurable (B s))
    (hcont : ∀ ω, Continuous fun s => B s ω) (t : ℝ≥0) (x : ℝ) (s : ℝ≥0) (hts : t ≤ s) :
    Measurable[Filtration.natural B (fun s => (hmeas s).stronglyMeasurable) s] (sol B t x s) := by
  set F := Filtration.natural B fun s => (hmeas s).stronglyMeasurable with hFdef
  have hBF : ∀ r ≤ s, Measurable[F s] (B r) := fun r hr =>
    ((Filtration.stronglyAdapted_natural (fun s => (hmeas s).stronglyMeasurable) r).measurable).mono
      (F.mono hr) le_rfl
  have hCF : ∀ r ≤ s, Measurable[F s] (coeff B r) := fun r hr =>
    (coeff_adapted B hmeas hcont r).mono (F.mono hr) le_rfl
  have hY : ∀ n : ℕ, Measurable[F s] (fun ω => x + ∑ k ∈ Finset.range n,
      coeff B (grid t s n k) ω * (B (grid t s n (k + 1)) ω - B (grid t s n k) ω)) := by
    intro n
    refine measurable_const.add (Finset.measurable_sum _ fun k hk => ?_)
    have hk' : k < n := Finset.mem_range.1 hk
    exact (hCF _ (grid_le t s hk'.le hts)).mul ((hBF _ (grid_le t s hk' hts)).sub
      (hBF _ (grid_le t s hk'.le hts)))
  have hlim : Tendsto (fun n : ℕ => fun ω => x + ∑ k ∈ Finset.range n,
      coeff B (grid t s n k) ω * (B (grid t s n (k + 1)) ω - B (grid t s n k) ω)) atTop
      (𝓝 (sol B t x s)) := by
    refine tendsto_pi_nhds.2 fun ω => ?_
    have := (sol_riemann B hcont t x s ω hts).const_add x
    simpa using this
  exact @measurable_of_tendsto_metrizable Ω ℝ (F s) _ _ _ _ _ _ hY hlim

end PartC

/-! ## Part D: pathwise estimates for the exit times -/

section PartD

variable {Ω : Type*}

lemma exitTime_le_two (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : exitTime B ω ≤ 2 := hittingBtwn_le ω

lemma abs_lt_one_of_lt_exitTime (B : ℝ≥0 → Ω → ℝ) (ω : Ω) {s : ℝ≥0} (hs : s < exitTime B ω) :
    |B s ω| < 1 := by
  have := notMem_of_lt_hittingBtwn hs (nn0 s)
  rw [mem_S_iff] at this
  exact not_le.1 this

lemma exitTime_mem_of_lt (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω)
    (h : exitTime B ω < 2) : 1 ≤ |B (exitTime B ω) ω| := by
  have hex : ∃ j ∈ Set.Icc (0 : ℝ≥0) 2, B j ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ := by
    by_contra hne
    have : exitTime B ω = 2 := hit_eq_end (fun j hj hjS => hne ⟨j, hj, hjS⟩)
    exact absurd this h.ne
  exact (mem_S_iff _).1 (hit_mem hc isClosed_S hex)

lemma exitTime_pos (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω)
    (h0 : B 0 ω = 0) : 0 < exitTime B ω := by
  by_contra hle
  push Not at hle
  have h' : exitTime B ω = 0 := le_antisymm hle (nn0 _)
  have := exitTime_mem_of_lt B ω hc (by rw [h']; norm_num)
  rw [h', h0, abs_zero] at this
  norm_num at this

lemma abs_exitTime_le (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω)
    (h0 : B 0 ω = 0) : |B (exitTime B ω) ω| ≤ 1 :=
  abs_le_one_of_lt hc (exitTime_pos B ω hc h0) (fun _ hs => abs_lt_one_of_lt_exitTime B ω hs)

lemma exitTime_side (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω)
    (h0 : B 0 ω = 0) (h : exitTime B ω < 2) :
    B (exitTime B ω) ω = 1 ∨ B (exitTime B ω) ω = -1 := by
  have h1 := exitTime_mem_of_lt B ω hc h
  have h2 := abs_exitTime_le B ω hc h0
  exact (abs_eq zero_le_one).1 (le_antisymm h2 h1)

lemma B_le_one_of_le_exitTime (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω)
    (h0 : B 0 ω = 0) {s : ℝ≥0} (hs : s ≤ exitTime B ω) : |B s ω| ≤ 1 := by
  rcases hs.lt_or_eq with hlt | heq
  · exact (abs_lt_one_of_lt_exitTime B ω hlt).le
  · rw [heq]
    exact abs_exitTime_le B ω hc h0

lemma tau00 (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω) (h0 : B 0 ω = 0) :
    hittingBtwn (sol B 0 0) (Set.Ioo (-1 : ℝ) 1)ᶜ 0 2 ω = exitTime B ω := by
  have hsol : ∀ j, sol B 0 0 j ω = B (min j (exitTime B ω)) ω := by
    intro j
    simp only [sol, min_eq_left (nn0 (exitTime B ω)), h0, zero_add, sub_zero]
  apply le_antisymm
  · rcases (exitTime_le_two B ω).lt_or_eq with hlt | heq
    · apply hittingBtwn_le_of_mem (nn0 _) (exitTime_le_two B ω)
      rw [hsol, min_self]
      exact (mem_S_iff _).2 (exitTime_mem_of_lt B ω hc hlt)
    · rw [heq]
      exact hittingBtwn_le ω
  · apply le_hit (exitTime_le_two B ω)
    intro j hj
    rw [hsol, min_eq_left hj.2.le, mem_S_iff, not_le]
    exact abs_lt_one_of_lt_exitTime B ω hj.2

lemma tau_lower (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω) (h0 : B 0 ω = 0)
    (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ (t : ℝ≥0) (x : ℝ), (t : ℝ) < δ → |x| < δ →
      (exitTime B ω : ℝ) - ε ≤ hittingBtwn (sol B t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω := by
  by_cases hsmall : (exitTime B ω : ℝ) ≤ ε
  · refine ⟨1, one_pos, fun t x _ _ => ?_⟩
    have : (0 : ℝ) ≤ hittingBtwn (sol B t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω := NNReal.coe_nonneg _
    linarith
  push Not at hsmall
  have hρr : ((Real.toNNReal ((exitTime B ω : ℝ) - ε)) : ℝ) = (exitTime B ω : ℝ) - ε :=
    Real.coe_toNNReal _ (by linarith)
  set ρ : ℝ≥0 := Real.toNNReal ((exitTime B ω : ℝ) - ε) with hρ
  have hρσ : ρ < exitTime B ω := by
    rw [← NNReal.coe_lt_coe, hρr]
    linarith
  have hρpos : (0 : ℝ) < ρ := by
    rw [hρr]
    linarith
  obtain ⟨s0, hs0, hmax⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) ρ)).exists_isMaxOn
    (Set.nonempty_Icc.2 (nn0 ρ)) (continuous_abs.comp hc).continuousOn
  have hM : |B s0 ω| < 1 := abs_lt_one_of_lt_exitTime B ω (hs0.2.trans_lt hρσ)
  have hη : 0 < 1 - |B s0 ω| := by linarith
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0))
    ((1 - |B s0 ω|) / 3) (by linarith)
  refine ⟨min (min δ1 ((1 - |B s0 ω|) / 3)) ρ, lt_min (lt_min hδ1 (by linarith)) hρpos,
    fun t x ht hx => ?_⟩
  have ht1 : (t : ℝ) < δ1 := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have htρ : (t : ℝ) < ρ := ht.trans_le (min_le_right _ _)
  have hx3 : |x| < (1 - |B s0 ω|) / 3 := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htρ' : t < ρ := by exact_mod_cast htρ
  have htB : |B t ω| < (1 - |B s0 ω|) / 3 := by
    have hd : dist t 0 < δ1 := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)]
      exact ht1
    have := hδ1' hd
    rwa [Real.dist_eq, h0, sub_zero] at this
  have hle : ρ ≤ hittingBtwn (sol B t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω := by
    apply le_hit (hρσ.le.trans (exitTime_le_two B ω))
    intro j hj
    have hjσ : j < exitTime B ω := hj.2.trans hρσ
    have htσ : t < exitTime B ω := htρ'.trans hρσ
    rw [mem_S_iff, not_le]
    simp only [sol, min_eq_left hjσ.le, min_eq_left htσ.le]
    have hj' := hmax (show j ∈ Set.Icc (0 : ℝ≥0) ρ from ⟨nn0 _, hj.2.le⟩)
    simp only [Set.mem_setOf_eq, Function.comp_apply] at hj'
    calc |x + (B j ω - B t ω)| ≤ |x| + (|B j ω| + |B t ω|) :=
          (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
      _ < 1 := by linarith
  calc (exitTime B ω : ℝ) - ε = ρ := hρr.symm
    _ ≤ _ := by exact_mod_cast hle

lemma tau_space (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω) (h0 : B 0 ω = 0)
    (hE : exitTime B ω ≤ 1 ∧ B (exitTime B ω) ω = 1) :
    ∃ δ > 0, ∀ x : ℝ, -δ < x → x < 0 →
      hittingBtwn (sol B 0 x) (Set.Ioo (-1 : ℝ) 1)ᶜ 0 2 ω = 2 := by
  obtain ⟨s1, hs1, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) (exitTime B ω))).exists_isMinOn
    (Set.nonempty_Icc.2 (nn0 _)) hc.continuousOn
  have hs1' : -1 < B s1 ω := by
    rcases hs1.2.lt_or_eq with hlt | heq
    · exact (abs_lt.1 (abs_lt_one_of_lt_exitTime B ω hlt)).1
    · rw [heq, hE.2]
      norm_num
  refine ⟨B s1 ω + 1, by linarith, fun x hx1 hx2 => hit_eq_end fun j _ => ?_⟩
  rw [mem_S_iff, not_le]
  have hj' : min j (exitTime B ω) ∈ Set.Icc 0 (exitTime B ω) := ⟨nn0 _, min_le_right _ _⟩
  simp only [sol, min_eq_left (nn0 (exitTime B ω)), h0, sub_zero]
  have hlow := hmin hj'
  simp only [Set.mem_setOf_eq] at hlow
  have hup : B (min j (exitTime B ω)) ω ≤ 1 :=
    (abs_le.1 (B_le_one_of_le_exitTime B ω hc h0 (min_le_right _ _))).2
  rw [abs_lt]
  constructor <;> linarith

/-- Paths that climb above `1 - 1/(k+1)` for every `k` by time `1`, while staying above `-1 + 1/(m+1)`:
a countable-coordinate version of leaving `(-1,1)` through `+1` by time `1`. -/
def upSet : Set (ℝ≥0 → ℝ) :=
  {w | ∃ m : ℕ, ∀ k : ℕ, ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ 1 - 1 / ((k : ℝ) + 1) ≤ w (Real.toNNReal q) ∧
    ∀ v : ℚ, 0 ≤ v → v ≤ q → -1 + 1 / ((m : ℝ) + 1) ≤ w (Real.toNNReal v)}

lemma measurableSet_upSet : MeasurableSet upSet := by
  have h1 : ∀ (τ : ℝ≥0) (c : ℝ), Measurable fun w : ℝ≥0 → ℝ => c ≤ w τ := fun τ c =>
    measurableSet_setOfPred.1 (measurableSet_le measurable_const (measurable_pi_apply τ))
  unfold upSet
  refine measurableSet_setOfPred.2 (Measurable.exists fun m => Measurable.forall fun k =>
    Measurable.exists fun q => measurable_const.and (measurable_const.and ((h1 _ _).and
      (Measurable.forall fun v => measurable_const.imp (measurable_const.imp (h1 _ _))))))

lemma extend_rat {w : ℝ≥0 → ℝ} (hw : Continuous w) {q : ℚ} {c : ℝ}
    (h : ∀ v : ℚ, 0 ≤ v → v ≤ q → c ≤ w (Real.toNNReal v)) :
    ∀ v : ℝ≥0, (v : ℝ) ≤ q → c ≤ w v := by
  intro v hv
  by_contra hlt
  push Not at hlt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 (hw.continuousAt (x := v)) (c - w v)
    (by linarith)
  obtain ⟨v', hv'1, hv'2, hv'3⟩ : ∃ v' : ℚ, (v : ℝ) ≤ v' ∧ (v' : ℝ) ≤ q ∧ (v' : ℝ) - v < δ := by
    rcases hv.lt_or_eq with hlt' | heq
    · obtain ⟨v', h1, h2⟩ := exists_rat_btwn
        (show (v : ℝ) < min ((v : ℝ) + δ) q from lt_min (by linarith) hlt')
      exact ⟨v', h1.le, h2.le.trans (min_le_right _ _),
        by linarith [min_le_left ((v : ℝ) + δ) q]⟩
    · exact ⟨q, heq.le, le_rfl, by rw [heq]; linarith⟩
  have hv'0 : (0 : ℝ) ≤ v' := (NNReal.coe_nonneg v).trans hv'1
  have h1 := h v' (by exact_mod_cast hv'0) (by exact_mod_cast hv'2)
  have hd : dist (Real.toNNReal v') v < δ := by
    rw [NNReal.dist_eq, Real.coe_toNNReal _ hv'0, abs_of_nonneg (by linarith)]
    exact hv'3
  have h2 := hδ' hd
  rw [Real.dist_eq] at h2
  have := (abs_lt.1 h2).2
  linarith

lemma tau_time (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω) (h0 : B 0 ω = 0)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ 1 / 2) (hBt : 0 < B t ω)
    (hW : (fun u => B (t + u) ω - B t ω) ∈ upSet) :
    (exitTime B ω : ℝ) + 1 / 2 ≤ hittingBtwn (sol B t 0) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω := by
  by_cases hσt : exitTime B ω ≤ t
  · have hτ : hittingBtwn (sol B t 0) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω = 2 := hit_eq_end fun j hj => by
      rw [mem_S_iff, not_le]
      simp only [sol, min_eq_right (hσt.trans hj.1), min_eq_right hσt, sub_self, add_zero,
        abs_zero]
      norm_num
    rw [hτ]
    have : (exitTime B ω : ℝ) ≤ t := by exact_mod_cast hσt
    push_cast
    linarith
  push Not at hσt
  obtain ⟨m, hm⟩ := hW
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hBt
  obtain ⟨q, hq0, hq1, hqW, hqv⟩ := hm k
  have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hqq : ((Real.toNNReal q) : ℝ) = q := Real.coe_toNNReal _ hq0'
  have hσq : exitTime B ω ≤ t + Real.toNNReal q := by
    apply hittingBtwn_le_of_mem (nn0 _)
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [hqq]
      linarith
    · rw [mem_S_iff]
      have : 1 < B (t + Real.toNNReal q) ω := by
        have := hqW
        simp only at this
        linarith
      exact this.le.trans (le_abs_self _)
  have hWv : ∀ v : ℝ≥0, (v : ℝ) ≤ q → -1 + 1 / ((m : ℝ) + 1) ≤ B (t + v) ω - B t ω :=
    extend_rat (w := fun u => B (t + u) ω - B t ω)
      (((hc.comp (continuous_const.add continuous_id))).sub continuous_const) hqv
  have hτ : hittingBtwn (sol B t 0) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω = 2 := hit_eq_end fun j hj => by
    rw [mem_S_iff, not_le]
    have htj' : t ≤ min j (exitTime B ω) := le_min hj.1 hσt.le
    simp only [sol, min_eq_left hσt.le, zero_add]
    have hup : B (min j (exitTime B ω)) ω ≤ 1 :=
      (abs_le.1 (B_le_one_of_le_exitTime B ω hc h0 (min_le_right _ _))).2
    have hlow : -1 + 1 / ((m : ℝ) + 1) ≤ B (min j (exitTime B ω)) ω - B t ω := by
      have hle : ((min j (exitTime B ω) - t : ℝ≥0) : ℝ) ≤ q := by
        rw [NNReal.coe_sub htj']
        have h1 : ((min j (exitTime B ω) : ℝ≥0) : ℝ) ≤ exitTime B ω := by
          exact_mod_cast min_le_right _ _
        have h2 : (exitTime B ω : ℝ) ≤ t + Real.toNNReal q := by exact_mod_cast hσq
        rw [hqq] at h2
        linarith
      have := hWv _ hle
      rwa [add_tsub_cancel_of_le htj'] at this
    rw [abs_lt]
    constructor
    · have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · linarith
  rw [hτ]
  have h2 : (exitTime B ω : ℝ) ≤ t + Real.toNNReal q := by exact_mod_cast hσq
  rw [hqq] at h2
  push_cast
  linarith

lemma mem_upSet (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hc : Continuous fun s => B s ω) (h0 : B 0 ω = 0)
    (hE : exitTime B ω ≤ 1 ∧ B (exitTime B ω) ω = 1) : (fun u => B u ω) ∈ upSet := by
  have hσpos := exitTime_pos B ω hc h0
  obtain ⟨s1, hs1, hmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) (exitTime B ω))).exists_isMinOn
    (Set.nonempty_Icc.2 (nn0 _)) hc.continuousOn
  have hs1' : -1 < B s1 ω := by
    rcases hs1.2.lt_or_eq with hlt | heq
    · exact (abs_lt.1 (abs_lt_one_of_lt_exitTime B ω hlt)).1
    · rw [heq, hE.2]
      norm_num
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < B s1 ω + 1 by linarith)
  refine ⟨m, fun k => ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := exitTime B ω))
    (1 / ((k : ℝ) + 1)) (by positivity)
  have hσpos' : (0 : ℝ) < exitTime B ω := by exact_mod_cast hσpos
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show max ((exitTime B ω : ℝ) - δ) 0 < exitTime B ω from max_lt (by linarith) hσpos')
  have hq0 : (0 : ℝ) ≤ q := (le_max_right _ _).trans hq1.le
  have hσ1 : (exitTime B ω : ℝ) ≤ 1 := by exact_mod_cast hE.1
  refine ⟨q, by exact_mod_cast hq0, by exact_mod_cast (hq2.le.trans hσ1), ?_, ?_⟩
  · have hd : dist (Real.toNNReal q) (exitTime B ω) < δ := by
      rw [NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_sub_lt_iff]
      constructor <;> linarith [le_max_left ((exitTime B ω : ℝ) - δ) 0]
    have := hδ' hd
    rw [Real.dist_eq, hE.2, abs_sub_lt_iff] at this
    linarith [this.2]
  · intro v hv0 hvq
    have hv0' : (0 : ℝ) ≤ v := by exact_mod_cast hv0
    have hvq' : (v : ℝ) ≤ q := by exact_mod_cast hvq
    have hvσ : Real.toNNReal v ∈ Set.Icc 0 (exitTime B ω) := by
      refine ⟨nn0 _, ?_⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hv0']
      linarith
    have := hmin hvσ
    simp only [Set.mem_setOf_eq] at this
    linarith

end PartD

/-! ## Part E: probability -/

section PartE

variable {Ω : Type*}

lemma hit_neg (Y : ℝ≥0 → Ω → ℝ) (t T : ℝ≥0) :
    hittingBtwn (fun s ω => -Y s ω) (Set.Ioo (-1 : ℝ) 1)ᶜ t T =
      hittingBtwn Y (Set.Ioo (-1 : ℝ) 1)ᶜ t T := by
  funext ω
  have h : ∀ j, (-Y j ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ ↔ Y j ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ) := by
    intro j
    rw [mem_S_iff, mem_S_iff, abs_neg]
  simp only [hittingBtwn, h]
  by_cases hex : ∃ j ∈ Set.Icc t T, Y j ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ
  · have hex' : ∃ j ∈ Set.Icc t T, -Y j ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ := by
      obtain ⟨j, hj, hjS⟩ := hex
      exact ⟨j, hj, (h j).2 hjS⟩
    rw [if_pos hex', if_pos hex]
  · have hex' : ¬ ∃ j ∈ Set.Icc t T, -Y j ω ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ := by
      rintro ⟨j, hj, hjS⟩
      exact hex ⟨j, hj, (h j).1 hjS⟩
    rw [if_neg hex', if_neg hex]

lemma exitTime_neg (B : ℝ≥0 → Ω → ℝ) : exitTime (-B) = exitTime B := by
  unfold exitTime
  exact hit_neg B 0 2

lemma sol_neg (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) :
    sol (-B) t x = fun s ω => -sol B t (-x) s ω := by
  funext s ω
  simp only [sol, exitTime_neg, Pi.neg_apply]
  ring

lemma tau_neg (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) :
    hittingBtwn (sol (-B) t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 =
      hittingBtwn (sol B t (-x)) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 := by
  rw [sol_neg]
  exact hit_neg _ t 2

/-- The value function of the counterexample. -/
noncomputable def Jc [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  J P (sol B) (coeff B) (fun _ _ => 0) (fun s _ => (s : ℝ)) 2 t x

lemma Jc_eq [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) :
    Jc P B t x = ∫ ω, ((hittingBtwn (sol B t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω : ℝ≥0) : ℝ) ∂P := by
  simp [Jc, J]

lemma Jc_neg [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) :
    Jc P (-B) t x = Jc P B t (-x) := by
  rw [Jc_eq, Jc_eq, tau_neg]

lemma map_path_eq [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsPreBrownianReal X P) (hY : IsPreBrownianReal Y P) (mX : ∀ t, Measurable (X t))
    (mY : ∀ t, Measurable (Y t)) :
    P.map (fun ω t => X t ω) = P.map (fun ω t => Y t ω) := by
  have key : ∀ Z : ℝ≥0 → Ω → ℝ, IsPreBrownianReal Z P → (∀ t, Measurable (Z t)) →
      IsProjectiveLimit (P.map (fun ω t => Z t ω)) BrownianReal.projectiveFamily := by
    intro Z hZ mZ I
    rw [Measure.map_map (g := I.restrict)
      (show Measurable (I.restrict (π := fun _ : ℝ≥0 => ℝ)) from
        measurable_pi_lambda _ fun i => measurable_pi_apply _)
      (measurable_pi_lambda _ mZ)]
    exact (hZ.hasLaw I).map_eq
  exact (key X hX mX).unique (key Y hY mY)

lemma prob_pos_half [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ s, Measurable (B s)) {t : ℝ≥0} (ht : t ≠ 0) :
    P {ω | 0 < B t ω} = 1 / 2 := by
  have hlaw := hB.hasLaw_eval t
  have h1 : P {ω | 0 < B t ω} = gaussianReal 0 t (Set.Ioi 0) := by
    rw [← hlaw.map_eq, Measure.map_apply (hm t) measurableSet_Ioi]
    rfl
  rw [h1]
  have := nullSingletonClass_gaussianReal (μ := 0) ht
  have hsym : gaussianReal 0 t (Set.Iio 0) = gaussianReal 0 t (Set.Ioi 0) := by
    have hmap : (gaussianReal 0 t).map (fun x => -x) = gaussianReal 0 t := by
      rw [gaussianReal_map_neg, neg_zero]
    calc gaussianReal 0 t (Set.Iio 0) = ((gaussianReal 0 t).map (fun x => -x)) (Set.Iio 0) := by
          rw [hmap]
      _ = gaussianReal 0 t (Set.Ioi 0) := by
          rw [Measure.map_apply measurable_neg measurableSet_Iio]
          congr 1
          ext x
          simp
  have hIic : gaussianReal 0 t (Set.Iic 0) = gaussianReal 0 t (Set.Iio 0) :=
    (measure_congr (Iio_ae_eq_Iic' (measure_singleton 0))).symm
  have hsum := measure_add_measure_compl (μ := gaussianReal 0 t) (measurableSet_Iic (a := (0 : ℝ)))
  rw [Set.compl_Iic, hIic, hsym, measure_univ] at hsum
  rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, two_mul]
  exact hsum

lemma prob_ge_one_ne_zero [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ s, Measurable (B s)) : P {ω | 1 ≤ B 1 ω} ≠ 0 := by
  have hlaw := hB.hasLaw_eval 1
  have h1 : P {ω | 1 ≤ B 1 ω} = gaussianReal 0 1 (Set.Ici 1) := by
    rw [← hlaw.map_eq, Measure.map_apply (hm 1) measurableSet_Ici]
    rfl
  rw [h1]
  intro h
  have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h
  simp at this

/-- The event that `B` leaves `(-1,1)` through `+1` by time `1`. -/
def upEvent (B : ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | exitTime B ω ≤ 1 ∧ B (exitTime B ω) ω = 1}

lemma upEvent_ne_zero [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hm : ∀ s, Measurable (B s))
    (hc : ∀ ω, Continuous fun s => B s ω) (h0 : ∀ ω, B 0 ω = 0) :
    P (upEvent B) ≠ 0 ∨ P (upEvent (-B)) ≠ 0 := by
  have hsub : {ω | 1 ≤ B 1 ω} ⊆ upEvent B ∪ upEvent (-B) := by
    intro ω hω
    have hσ : exitTime B ω ≤ 1 := hittingBtwn_le_of_mem (nn0 _) (by norm_num)
      ((mem_S_iff _).2 ((show (1 : ℝ) ≤ B 1 ω from hω).trans (le_abs_self _)))
    rcases exitTime_side B ω (hc ω) (h0 ω) (hσ.trans_lt (by norm_num)) with h | h
    · left
      exact ⟨hσ, h⟩
    · right
      refine ⟨by rw [exitTime_neg]; exact hσ, ?_⟩
      simp [exitTime_neg, h]
  by_contra hcon
  push Not at hcon
  apply prob_ge_one_ne_zero hB hm
  refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) (by simp)
  rw [hcon.1, hcon.2, add_zero]

lemma integrable_of_bdd [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : Measurable f) (K : ℝ) (hb : ∀ ω, |f ω| ≤ K) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]; exact hb ω)

lemma fatou_bdd [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {φ : ι → Ω → ℝ} {ψ : Ω → ℝ} (K : ℝ)
    (hφm : ∀ i, Measurable (φ i)) (hψm : Measurable ψ)
    (hφb : ∀ i ω, |φ i ω| ≤ K) (hψb : ∀ ω, |ψ ω| ≤ K)
    (h : ∀ ω, ∀ ε > 0, ∀ᶠ i in l, ψ ω - ε ≤ φ i ω) :
    ∀ δ > 0, ∀ᶠ i in l, ∫ ω, ψ ω ∂P - δ < ∫ ω, φ i ω ∂P := by
  intro δ hδ
  have hmin_m : ∀ i, Measurable (fun ω => min (φ i ω) (ψ ω)) := fun i => (hφm i).min hψm
  have hmin_b : ∀ i ω, |min (φ i ω) (ψ ω)| ≤ K := by
    intro i ω
    have h1 := abs_le.1 (hφb i ω)
    have h2 := abs_le.1 (hψb ω)
    rw [abs_le]
    exact ⟨le_min h1.1 h2.1, (min_le_left _ _).trans h1.2⟩
  have hlim : Tendsto (fun i => ∫ ω, min (φ i ω) (ψ ω) ∂P) l (𝓝 (∫ ω, ψ ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (Eventually.of_forall fun i => (hmin_m i).aestronglyMeasurable)
      (Eventually.of_forall fun i => ae_of_all _ fun ω => ?_) (integrable_const K)
      (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs]
      exact hmin_b i ω
    · rw [tendsto_order]
      constructor
      · intro a ha
        filter_upwards [h ω ((ψ ω - a) / 2) (by linarith)] with i hi
        exact lt_min (by linarith) ha
      · intro a ha
        exact Eventually.of_forall fun i => (min_le_right _ _).trans_lt ha
  have hev := hlim.eventually (lt_mem_nhds (show ∫ ω, ψ ω ∂P - δ < ∫ ω, ψ ω ∂P by linarith))
  filter_upwards [hev] with i hi
  calc ∫ ω, ψ ω ∂P - δ < ∫ ω, min (φ i ω) (ψ ω) ∂P := hi
    _ ≤ ∫ ω, φ i ω ∂P := integral_mono (integrable_of_bdd (hmin_m i) K (hmin_b i))
        (integrable_of_bdd (hφm i) K (hφb i)) (fun ω => min_le_left _ _)

end PartE

/-! ## Part F: the two failures -/

section PartF

variable {Ω : Type*}

lemma abs_diff_le_two {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hb0 : 0 ≤ b) (hb2 : b ≤ 2) :
    |a - b| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith

lemma tau_le_two (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) (ω : Ω) :
    ((hittingBtwn (sol B t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω : ℝ≥0) : ℝ) ≤ 2 := by
  have := hittingBtwn_le (u := sol B t x) (s := (Set.Ioo (-1 : ℝ) 1)ᶜ) (n := t) (m := (2 : ℝ≥0)) ω
  exact_mod_cast this

lemma exitTime_le_two' (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : (exitTime B ω : ℝ) ≤ 2 := by
  exact_mod_cast exitTime_le_two B ω

lemma Jc_sub [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous fun s => B s ω) (h0 : ∀ ω, B 0 ω = 0)
    (t : ℝ≥0) (x : ℝ) :
    Jc P B t x - Jc P B 0 0 = ∫ ω, (((hittingBtwn (sol B t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω : ℝ≥0) : ℝ)
      - (exitTime B ω : ℝ)) ∂P := by
  rw [Jc_eq, Jc_eq, ← integral_sub]
  · congr 1
    funext ω
    rw [tau00 B ω (hc ω) (h0 ω)]
  · exact integrable_of_bdd (measurable_tau B hm hc t x 2).coe_nnreal_real 2
      (fun ω => by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact tau_le_two B t x ω)
  · exact integrable_of_bdd (measurable_tau B hm hc 0 0 2).coe_nnreal_real 2
      (fun ω => by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact tau_le_two B 0 0 ω)

lemma space_fail [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous fun s => B s ω) (h0 : ∀ ω, B 0 ω = 0)
    (hE : P (upEvent B) ≠ 0) : ¬ UpperSemicontinuousAt (fun x => Jc P B 0 x) 0 := by
  have hc0 : 0 < P.real (upEvent B) := ENNReal.toReal_pos hE (measure_ne_top _ _)
  have hσm := measurable_exitTime B hm hc
  have hEm : MeasurableSet (upEvent B) :=
    (measurableSet_le hσm measurable_const).inter
      (measurableSet_eq_fun (measurable_stopped B hm hc hσm) measurable_const)
  have hpt : ∀ ω, ∀ ε > 0, ∀ᶠ x in 𝓝[<] (0 : ℝ), (upEvent B).indicator (fun _ => (1 : ℝ)) ω - ε ≤
      ((hittingBtwn (sol B 0 x) (Set.Ioo (-1 : ℝ) 1)ᶜ 0 2 ω : ℝ≥0) : ℝ) - (exitTime B ω : ℝ) := by
    intro ω ε hε
    by_cases hω : ω ∈ upEvent B
    · obtain ⟨δ, hδ, hδ'⟩ := tau_space B ω (hc ω) (h0 ω) hω
      have hev1 : ∀ᶠ x in 𝓝[<] (0 : ℝ), -δ < x :=
        nhdsWithin_le_nhds (Ioi_mem_nhds (show -δ < (0 : ℝ) by linarith))
      have hev2 : ∀ᶠ x in 𝓝[<] (0 : ℝ), x < 0 := self_mem_nhdsWithin
      filter_upwards [hev1, hev2] with x hx1 hx2
      rw [hδ' x hx1 hx2, Set.indicator_of_mem hω]
      have : (exitTime B ω : ℝ) ≤ 1 := by exact_mod_cast hω.1
      push_cast
      linarith
    · obtain ⟨δ, hδ, hδ'⟩ := tau_lower B ω (hc ω) (h0 ω) ε hε
      have hev : ∀ᶠ x in 𝓝[<] (0 : ℝ), |x| < δ := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      filter_upwards [hev] with x hx
      rw [Set.indicator_of_notMem hω]
      have := hδ' 0 x (by simpa using hδ) hx
      linarith
  have hF := fatou_bdd (P := P) (l := 𝓝[<] (0 : ℝ))
    (φ := fun x ω => ((hittingBtwn (sol B 0 x) (Set.Ioo (-1 : ℝ) 1)ᶜ 0 2 ω : ℝ≥0) : ℝ)
      - (exitTime B ω : ℝ))
    (ψ := (upEvent B).indicator (fun _ => (1 : ℝ))) 2
    (fun x => (measurable_tau B hm hc 0 x 2).coe_nnreal_real.sub hσm.coe_nnreal_real)
    (measurable_const.indicator hEm)
    (fun x ω => abs_diff_le_two (NNReal.coe_nonneg _) (tau_le_two B 0 x ω) (NNReal.coe_nonneg _)
      (exitTime_le_two' B ω))
    (fun ω => by by_cases h : ω ∈ upEvent B <;> simp [h]) hpt
    (P.real (upEvent B) / 2) (by linarith)
  intro husc
  have h1 := husc (Jc P B 0 0 + P.real (upEvent B) / 2) (by linarith)
  have h2 : ∀ᶠ x in 𝓝[<] (0 : ℝ), Jc P B 0 x < Jc P B 0 0 + P.real (upEvent B) / 2 :=
    nhdsWithin_le_nhds h1
  have h3 : ∀ᶠ x in 𝓝[<] (0 : ℝ), False := by
    filter_upwards [h2, hF] with x hx1 hx2
    rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one] at hx2
    have := Jc_sub P B hm hc h0 0 x
    linarith
  obtain ⟨x, hx⟩ := h3.exists
  exact hx

lemma eventually_coe_lt (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ t : ℝ≥0 in 𝓝 0, (t : ℝ) < δ :=
  (NNReal.continuous_coe.tendsto 0).eventually (gt_mem_nhds (by simpa using hδ))

lemma time_fail [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ s, Measurable (B s)) (hc : ∀ ω, Continuous fun s => B s ω)
    (h0 : ∀ ω, B 0 ω = 0) (hE : P (upEvent B) ≠ 0) :
    ¬ ContinuousAt (fun t => Jc P B t 0) 0 := by
  have hσm := measurable_exitTime B hm hc
  have hpath : Measurable fun ω (u : ℝ≥0) => B u ω := measurable_pi_lambda _ hm
  have hUm : MeasurableSet {ω | (fun u => B u ω) ∈ upSet} := hpath measurableSet_upSet
  have hEU : upEvent B ⊆ {ω | (fun u => B u ω) ∈ upSet} :=
    fun ω hω => mem_upSet B ω (hc ω) (h0 ω) hω
  have hp : 0 < P.real {ω | (fun u => B u ω) ∈ upSet} :=
    ENNReal.toReal_pos (fun h => hE (measure_mono_null hEU h)) (measure_ne_top _ _)
  set p := P.real {ω | (fun u => B u ω) ∈ upSet} with hpdef
  have hWm : ∀ t : ℝ≥0, Measurable fun ω (u : ℝ≥0) => B (t + u) ω - B t ω :=
    fun t => measurable_pi_lambda _ fun u => (hm _).sub (hm _)
  have hGm : ∀ t : ℝ≥0, MeasurableSet
      ({ω | 0 < B t ω} ∩ {ω | (fun u => B (t + u) ω - B t ω) ∈ upSet}) :=
    fun t => (measurableSet_lt measurable_const (hm t)).inter ((hWm t) measurableSet_upSet)
  have hG : ∀ t : ℝ≥0, t ≠ 0 →
      P.real ({ω | 0 < B t ω} ∩ {ω | (fun u => B (t + u) ω - B t ω) ∈ upSet}) = p / 2 := by
    intro t ht
    have hind := hB.toIsPreBrownianReal.indepFun_shift t
    have hA : MeasurableSet {y : Set.Iic t → ℝ | 0 < y ⟨t, Set.mem_Iic.2 le_rfl⟩} :=
      measurableSet_lt measurable_const (measurable_pi_apply (⟨t, Set.mem_Iic.2 le_rfl⟩ : Set.Iic t))
    have hmul := hind.measure_inter_preimage_eq_mul _ _ measurableSet_upSet hA
    have hlaw : P ((fun ω u => B (t + u) ω - B t ω) ⁻¹' upSet) =
        P {ω | (fun u => B u ω) ∈ upSet} := by
      have heq := map_path_eq (hB.toIsPreBrownianReal.shift t) hB.toIsPreBrownianReal
        (fun u => (hm _).sub (hm _)) hm
      rw [← Measure.map_apply (hWm t) measurableSet_upSet, heq,
        Measure.map_apply hpath measurableSet_upSet]
      rfl
    have hhalf : P ((fun ω (r : Set.Iic t) => B r ω) ⁻¹' {y | 0 < y ⟨t, Set.mem_Iic.2 le_rfl⟩}) = 1 / 2 :=
      prob_pos_half hB.toIsPreBrownianReal hm ht
    have hset : {ω | 0 < B t ω} ∩ {ω | (fun u => B (t + u) ω - B t ω) ∈ upSet} =
        (fun ω u => B (t + u) ω - B t ω) ⁻¹' upSet ∩
          (fun ω (r : Set.Iic t) => B r ω) ⁻¹' {y | 0 < y ⟨t, Set.mem_Iic.2 le_rfl⟩} :=
      Set.inter_comm _ _
    rw [measureReal_def, hset, hmul, hlaw, hhalf, ENNReal.toReal_mul, hpdef, measureReal_def]
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  have hpt : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ 1 / 2 → ∀ ω,
      ({ω | 0 < B t ω} ∩ {ω | (fun u => B (t + u) ω - B t ω) ∈ upSet}).indicator
        (fun _ => (1 / 2 : ℝ)) ω +
      min (((hittingBtwn (sol B t 0) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω : ℝ≥0) : ℝ)
        - (exitTime B ω : ℝ)) 0 ≤
      ((hittingBtwn (sol B t 0) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω : ℝ≥0) : ℝ) - (exitTime B ω : ℝ) := by
    intro t _ ht ω
    by_cases hω : ω ∈ {ω | 0 < B t ω} ∩ {ω | (fun u => B (t + u) ω - B t ω) ∈ upSet}
    · rw [Set.indicator_of_mem hω]
      have h1 := tau_time B ω (hc ω) (h0 ω) ht hω.1 hω.2
      have h2 : min (((hittingBtwn (sol B t 0) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω : ℝ≥0) : ℝ)
          - (exitTime B ω : ℝ)) 0 = 0 := min_eq_right (by linarith)
      rw [h2]
      linarith
    · rw [Set.indicator_of_notMem hω, zero_add]
      exact min_le_left _ _
  have hmin : ∀ ω, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), (fun _ => (0 : ℝ)) ω - ε ≤
      min (((hittingBtwn (sol B t 0) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω : ℝ≥0) : ℝ)
        - (exitTime B ω : ℝ)) 0 := by
    intro ω ε hε
    obtain ⟨δ, hδ, hδ'⟩ := tau_lower B ω (hc ω) (h0 ω) ε hε
    filter_upwards [nhdsWithin_le_nhds (eventually_coe_lt δ hδ)] with t ht
    have := hδ' t 0 ht (by simpa using hδ)
    exact le_min (by linarith) (by linarith)
  have hF := fatou_bdd (P := P) (l := 𝓝[>] (0 : ℝ≥0))
    (φ := fun t ω => min (((hittingBtwn (sol B t 0) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω : ℝ≥0) : ℝ)
        - (exitTime B ω : ℝ)) 0)
    (ψ := fun _ => (0 : ℝ)) 2
    (fun t => ((measurable_tau B hm hc t 0 2).coe_nnreal_real.sub hσm.coe_nnreal_real).min
      measurable_const)
    measurable_const
    (fun t ω => by
      have := abs_diff_le_two (NNReal.coe_nonneg _) (tau_le_two B t 0 ω) (NNReal.coe_nonneg _)
        (exitTime_le_two' B ω)
      rw [abs_le] at this ⊢
      exact ⟨le_min this.1 (by norm_num), (min_le_right _ _).trans (by norm_num)⟩)
    (fun ω => by simp) hmin (p / 8) (by linarith)
  intro hcont
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ≥0), Jc P B t 0 ∈ Metric.ball (Jc P B 0 0) (p / 8) :=
    hcont.tendsto.eventually (Metric.ball_mem_nhds _ (by linarith))
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), False := by
    filter_upwards [nhdsWithin_le_nhds h1, hF, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_coe_lt (1 / 2) (by norm_num))] with t ht1 ht2 ht3 ht4
    have ht0 : t ≠ 0 := (ne_of_gt ht3)
    rw [Metric.mem_ball, Real.dist_eq] at ht1
    rw [integral_zero, zero_sub] at ht2
    have hsub := Jc_sub P B hm hc h0 t 0
    have hint_ind : Integrable (({ω | 0 < B t ω} ∩ {ω | (fun u => B (t + u) ω - B t ω) ∈ upSet}).indicator
        (fun _ => (1 / 2 : ℝ))) P :=
      integrable_of_bdd (measurable_const.indicator (hGm t)) (1 / 2) (fun ω => by
        by_cases h : ω ∈ {ω | 0 < B t ω} ∩ {ω | (fun u => B (t + u) ω - B t ω) ∈ upSet} <;>
          simp only [h, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true] <;>
          norm_num)
    have hmeas_min : Measurable fun ω => min (((hittingBtwn (sol B t 0) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω
        : ℝ≥0) : ℝ) - (exitTime B ω : ℝ)) 0 :=
      ((measurable_tau B hm hc t 0 2).coe_nnreal_real.sub hσm.coe_nnreal_real).min measurable_const
    have hint_min : Integrable (fun ω => min (((hittingBtwn (sol B t 0) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω
        : ℝ≥0) : ℝ) - (exitTime B ω : ℝ)) 0) P :=
      integrable_of_bdd hmeas_min 2 (fun ω => by
        have := abs_diff_le_two (NNReal.coe_nonneg _) (tau_le_two B t 0 ω) (NNReal.coe_nonneg _)
          (exitTime_le_two' B ω)
        rw [abs_le] at this ⊢
        exact ⟨le_min this.1 (by norm_num), (min_le_right _ _).trans (by norm_num)⟩)
    have hint_diff : Integrable (fun ω => ((hittingBtwn (sol B t 0) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2 ω
        : ℝ≥0) : ℝ) - (exitTime B ω : ℝ)) P :=
      integrable_of_bdd ((measurable_tau B hm hc t 0 2).coe_nnreal_real.sub hσm.coe_nnreal_real) 2
        (fun ω => abs_diff_le_two (NNReal.coe_nonneg _) (tau_le_two B t 0 ω) (NNReal.coe_nonneg _)
          (exitTime_le_two' B ω))
    have hmono := integral_mono (hint_ind.add hint_min) hint_diff (hpt t ht3 ht4.le)
    simp only [Pi.add_apply] at hmono
    rw [integral_add hint_ind hint_min, integral_indicator_const _ (hGm t), hG t ht0,
      smul_eq_mul] at hmono
    rw [← hsub] at hmono
    linarith [abs_lt.1 ht1]
  obtain ⟨t, ht⟩ := h3.exists
  exact ht

lemma usc_comp_neg {f : ℝ → ℝ} (h : UpperSemicontinuousAt f 0) :
    UpperSemicontinuousAt (fun x => f (-x)) 0 := by
  intro y hy
  have := h y (by simpa using hy)
  exact (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually this

end PartF

theorem main_proof :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ (hmeas : ∀ s, Measurable (B s)),
      (∀ ω, Continuous (fun s => B s ω)) → (∀ ω, B 0 ω = 0) →
    Adapted (Filtration.natural B fun s => (hmeas s).stronglyMeasurable) (coeff B) ∧
    (∀ s ω, 0 ≤ coeff B s ω ∧ coeff B s ω ≤ 1) ∧
    (∀ t x ω, sol B t x t ω = x) ∧
    (∀ t x s, t ≤ s →
      Measurable[Filtration.natural B (fun s => (hmeas s).stronglyMeasurable) s] (sol B t x s)) ∧
    (∀ t x s ω, t ≤ s → Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
        coeff B (grid t s n k) ω * (B (grid t s n (k + 1)) ω - B (grid t s n k) ω))
        atTop (𝓝 (sol B t x s ω - x))) ∧
    (∀ t x, Measurable (hittingBtwn (sol B t x) (Set.Ioo (-1 : ℝ) 1)ᶜ t 2)) ∧
    ¬ ContinuousAt
        (fun t => J P (sol B) (coeff B) (fun _ _ => 0) (fun s _ => (s : ℝ)) 2 t 0) 0 ∧
    ¬ UpperSemicontinuousAt
        (fun x => J P (sol B) (coeff B) (fun _ _ => 0) (fun s _ => (s : ℝ)) 2 0 x) 0 ∧
    ¬ ContinuousAt
        (fun x => J P (sol B) (coeff B) (fun _ _ => 0) (fun s _ => (s : ℝ)) 2 0 x) 0 := by
  intro Ω _ P _ B hB hmeas hcont hzero
  have key : ∀ B' : ℝ≥0 → Ω → ℝ, IsBrownianReal B' P → (∀ s, Measurable (B' s)) →
      (∀ ω, Continuous fun s => B' s ω) → (∀ ω, B' 0 ω = 0) → P (upEvent B') ≠ 0 →
      ¬ ContinuousAt (fun t => Jc P B' t 0) 0 ∧ ¬ UpperSemicontinuousAt (fun x => Jc P B' 0 x) 0 :=
    fun B' hB' hm' hc' h0' hE' =>
      ⟨time_fail P B' hB' hm' hc' h0' hE', space_fail P B' hm' hc' h0' hE'⟩
  have hfail : ¬ ContinuousAt (fun t => Jc P B t 0) 0 ∧
      ¬ UpperSemicontinuousAt (fun x => Jc P B 0 x) 0 := by
    rcases upEvent_ne_zero hB.toIsPreBrownianReal hmeas hcont hzero with h | h
    · exact key B hB hmeas hcont hzero h
    · obtain ⟨h1, h2⟩ := key (-B) hB.neg (fun s => (hmeas s).neg) (fun ω => (hcont ω).neg)
        (fun ω => by simp [hzero ω]) h
      refine ⟨fun hc => h1 ?_, fun hu => h2 ?_⟩
      · simp_rw [Jc_neg, neg_zero]
        exact hc
      · simp_rw [Jc_neg]
        exact usc_comp_neg hu
  refine ⟨coeff_adapted B hmeas hcont, fun s ω => ?_, fun t x ω => sol_self B t x ω,
    fun t x s hts => sol_adapted B hmeas hcont t x s hts,
    fun t x s ω hts => sol_riemann B hcont t x s ω hts,
    fun t x => measurable_tau B hmeas hcont t x 2, hfail.1, hfail.2,
    fun hc => hfail.2 hc.upperSemicontinuousAt⟩
  unfold coeff
  split_ifs <;> norm_num

end OMA.S_mo_327223

theorem OMA.solution : type_of% @OMA.S_mo_327223.main := OMA.S_mo_327223.main_proof
