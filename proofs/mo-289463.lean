import OMAStatements.S_mo_289463
import Mathlib

namespace OMA.MO289463

open MeasureTheory Filter Topology

/-- Lebesgue measure on the unit interval, as a probability measure on `ℝ`. -/
noncomputable def P : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

theorem isProb : IsProbabilityMeasure P := ⟨by simp [P]⟩

/-- The shrinking events. -/
def A (n : ℕ) : Set ℝ := Set.Icc 0 (1 / ((n:ℝ) + 1))

theorem P_A (n : ℕ) : P (A n) = ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by
  have hsub : A n ⊆ Set.Icc (0:ℝ) 1 := by
    intro x hx
    refine ⟨hx.1, hx.2.trans ?_⟩
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm : MeasurableSet (A n) := measurableSet_Icc
  rw [P, Measure.restrict_apply hm, Set.inter_eq_left.mpr hsub, A, Real.volume_Icc]
  simp

/-- Indicator of `A n`. -/
noncomputable def ind (n : ℕ) : ℝ → ℝ := (A n).indicator (fun _ => (1:ℝ))

theorem ind_meas (n : ℕ) : Measurable (ind n) := measurable_const.indicator measurableSet_Icc

/-- The random variables `1_{A n}` as classes. -/
noncomputable def Y (n : ℕ) : ℝ →ₘ[P] ℝ := AEEqFun.mk (ind n) (ind_meas n).aestronglyMeasurable

theorem Y_ae (n : ℕ) : (Y n : ℝ → ℝ) =ᵐ[P] ind n := AEEqFun.coeFn_mk _ _

theorem zero_ae : ((0 : ℝ →ₘ[P] ℝ) : ℝ → ℝ) =ᵐ[P] 0 := AEEqFun.coeFn_zero

theorem tim : TendstoInMeasure P (fun n => (Y n : ℝ → ℝ)) atTop ((0 : ℝ →ₘ[P] ℝ) : ℝ → ℝ) := by
  have h : TendstoInMeasure P (fun n => ind n) atTop (0 : ℝ → ℝ) := by
    intro ε hε
    have hA : Tendsto (fun n => P (A n)) atTop (𝓝 0) := by
      simp_rw [P_A]
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
      (fun _ => bot_le) (fun n => measure_mono ?_)
    intro ω hω
    by_contra hna
    simp only [Set.mem_setOf_eq, ind, Set.indicator_of_notMem hna, Pi.zero_apply,
      edist_self] at hω
    exact absurd hω (not_le.mpr hε)
  exact h.congr (fun n => (Y_ae n).symm) zero_ae.symm

theorem def2 (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    OMA.S_mo_289463.RateDef2 P (fun n => (Y n : ℝ → ℝ)) ((0 : ℝ →ₘ[P] ℝ) : ℝ → ℝ) r := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hKpos : 0 < 1 + ∑ i ∈ Finset.range N, (r i)⁻¹ := by
    have : 0 ≤ ∑ i ∈ Finset.range N, (r i)⁻¹ :=
      Finset.sum_nonneg (fun i _ => (inv_pos.mpr (hr i)).le)
    linarith
  refine ⟨1 + ∑ i ∈ Finset.range N, (r i)⁻¹, hKpos, ?_⟩
  intro n
  set K := 1 + ∑ i ∈ Finset.range N, (r i)⁻¹ with hK
  have hae : ∀ᵐ ω ∂P, ω ∈ {ω | K < (r n)⁻¹ * |Y n ω - (0 : ℝ →ₘ[P] ℝ) ω|} →
      ω ∈ {ω | K < (r n)⁻¹ * |ind n ω|} := by
    filter_upwards [Y_ae n, zero_ae] with ω h1 h2 hω
    have hω' : K < (r n)⁻¹ * |Y n ω - (0 : ℝ →ₘ[P] ℝ) ω| := hω
    rw [h1, h2] at hω'
    show K < (r n)⁻¹ * |ind n ω|
    simpa using hω'
  have hle : P {ω | K < (r n)⁻¹ * |Y n ω - (0 : ℝ →ₘ[P] ℝ) ω|} ≤
      P {ω | K < (r n)⁻¹ * |ind n ω|} := measure_mono_ae hae
  refine lt_of_le_of_lt hle ?_
  by_cases hn : n < N
  · have hempty : {ω | K < (r n)⁻¹ * |ind n ω|} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h1 : |ind n ω| ≤ 1 := by
        unfold ind
        by_cases h : ω ∈ A n <;> simp [h]
      have h2 : (r n)⁻¹ ≤ ∑ i ∈ Finset.range N, (r i)⁻¹ :=
        Finset.single_le_sum (f := fun i => (r i)⁻¹)
          (fun i _ => (inv_pos.mpr (hr i)).le) (Finset.mem_range.mpr hn)
      have h3 : (r n)⁻¹ * |ind n ω| ≤ (r n)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.mpr (hr n)).le
      linarith
    rw [hempty, measure_empty]
    exact ENNReal.ofReal_pos.mpr hε
  · rw [not_lt] at hn
    have hsub : {ω | K < (r n)⁻¹ * |ind n ω|} ⊆ A n := by
      intro ω hω
      by_contra hna
      simp only [Set.mem_setOf_eq, ind, Set.indicator_of_notMem hna, abs_zero, mul_zero] at hω
      linarith
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [P_A]
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
    have h1 : (1:ℝ) / ((n:ℝ) + 1) ≤ 1 / ((N:ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith

end OMA.MO289463

open MeasureTheory Filter Topology OMA.MO289463 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289463.main) := by
  intro hmain
  obtain ⟨d, -, h2⟩ := hmain ℝ inferInstance P isProb
  have ha0 : ∀ n, 0 ≤ d.dist (Y n) 0 := fun n => @dist_nonneg _ d.toPseudoMetricSpace _ _
  set a : ℕ → ℝ := fun n => d.dist (Y n) 0 with ha
  let r : ℕ → ℝ := fun n =>
    if a n = 0 then 1 / ((n:ℝ) + 1) else min (1 / ((n:ℝ) + 1)) (a n / ((n:ℝ) + 1))
  have hrpos : ∀ n, 0 < r n := by
    intro n
    simp only [r]
    split_ifs with h
    · positivity
    · have : 0 < a n := lt_of_le_of_ne (ha0 n) (Ne.symm h)
      exact lt_min (by positivity) (by positivity)
  have hrle : ∀ n, r n ≤ 1 / ((n:ℝ) + 1) := by
    intro n
    simp only [r]
    split_ifs with h
    · exact le_rfl
    · exact min_le_left _ _
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun n => (hrpos n).le) hrle
  have hd1 := (h2 Y 0 r tim hrpos hr0).mpr (def2 r hrpos)
  obtain ⟨C, hC⟩ := hd1
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  obtain ⟨M, hM⟩ := exists_nat_gt C
  have hn : (r (max N M))⁻¹ * a (max N M) ≤ C := hN (max N M) (le_max_left _ _)
  have hnC : C < ((max N M : ℕ) : ℝ) + 1 := by
    have : (M:ℝ) ≤ ((max N M : ℕ) : ℝ) := by exact_mod_cast le_max_right N M
    linarith
  generalize max N M = n at hn hnC
  have han : a n = 0 := by
    by_contra h
    have hpos : 0 < a n := lt_of_le_of_ne (ha0 n) (Ne.symm h)
    have h1 : r n ≤ a n / ((n:ℝ) + 1) := by
      simp only [r, if_neg h]
      exact min_le_right _ _
    have h2' : (n:ℝ) + 1 ≤ (r n)⁻¹ * a n := by
      rw [inv_mul_eq_div, le_div_iff₀ (hrpos n)]
      calc ((n:ℝ) + 1) * r n ≤ ((n:ℝ) + 1) * (a n / ((n:ℝ) + 1)) := by gcongr
        _ = a n := by field_simp
    linarith
  have hY : Y n = 0 := d.eq_of_dist_eq_zero han
  have hae : ind n =ᵐ[P] 0 := by
    have h := Y_ae n
    rw [hY] at h
    exact h.symm.trans zero_ae
  have hPA : P (A n) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hae)
    intro ω hω
    simp [ind, hω]
  rw [P_A] at hPA
  have hpos : 0 < ENNReal.ofReal (1 / ((n:ℝ) + 1)) := ENNReal.ofReal_pos.mpr (by positivity)
  exact absurd hPA hpos.ne'
