import OMAStatements.S_mo_289463

open MeasureTheory Filter Topology
open scoped ENNReal

namespace OMA.Mo289463Disproof

private noncomputable def w (k : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (k + 1)

private noncomputable def P : Measure ℕ :=
  Measure.sum (fun k : ℕ => w k • Measure.dirac k)

private lemma w_pos (k : ℕ) : 0 < w k := by
  unfold w
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) (k + 1)

private lemma tsum_w : ∑' k : ℕ, w k = 1 := by
  have hgeom : ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k = 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have h1 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
      exact ENNReal.sub_eq_of_eq_add (by simp) h1.symm
    rw [hsub, inv_inv]
  calc
    ∑' k : ℕ, w k = ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k := by
      congr 1; ext k; simp [w, pow_succ']
    _ = (2 : ℝ≥0∞)⁻¹ * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.tsum_mul_left
    _ = (2 : ℝ≥0∞)⁻¹ * 2 := by rw [hgeom]
    _ = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)

private lemma P_isProb : IsProbabilityMeasure P := by
  refine ⟨?_⟩
  rw [P, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  exact tsum_w

private lemma P_singleton (k : ℕ) : P {k} = w k := by
  rw [P, Measure.sum_apply _ (measurableSet_singleton k)]
  rw [tsum_eq_single k]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton k)]
  · intro j hj
    simp [Measure.dirac_apply' _ (measurableSet_singleton k), Set.indicator_of_notMem, hj.symm]

private lemma eq_of_ae_eq_P {f g : ℕ → ℝ} (h : f =ᵐ[P] g) (k : ℕ) : f k = g k := by
  by_contra hne
  have hsub : ({k} : Set ℕ) ⊆ {n | f n ≠ g n} := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hne
  have hle : P {k} ≤ P {n | f n ≠ g n} := measure_mono hsub
  rw [P_singleton, ae_iff.mp h] at hle
  exact not_lt_of_ge hle (w_pos k)

private lemma tendsto_w : Tendsto w atTop (𝓝 0) := by
  have hreal : Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ (k + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ'] using (tendsto_const_nhds.mul h1)
  have hof : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))) atTop (𝓝 (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  rw [ENNReal.ofReal_zero] at hof
  refine hof.congr fun k => ?_
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp [w]

private def indFn (n : ℕ) : ℕ → ℝ := fun k => if k = n then 1 else 0

private noncomputable def Xseq (n : ℕ) : ℕ →ₘ[P] ℝ :=
  AEEqFun.mk (indFn n) (measurable_of_countable (indFn n)).aestronglyMeasurable

private noncomputable def Y0 : ℕ →ₘ[P] ℝ :=
  AEEqFun.mk (fun _ : ℕ => (0 : ℝ)) aestronglyMeasurable_const

private lemma Xseq_apply (n k : ℕ) : (Xseq n : ℕ → ℝ) k = indFn n k :=
  eq_of_ae_eq_P (AEEqFun.coeFn_mk (indFn n) _) k

private lemma Y0_apply (k : ℕ) : (Y0 : ℕ → ℝ) k = 0 :=
  eq_of_ae_eq_P (AEEqFun.coeFn_mk (fun _ : ℕ => (0 : ℝ)) _) k

private lemma Xseq_ne_Y0 (n : ℕ) : Xseq n ≠ Y0 := by
  intro heq
  have h := congr_arg (fun g : ℕ →ₘ[P] ℝ => (g : ℕ → ℝ) n) heq
  rw [Xseq_apply, Y0_apply, indFn, if_pos rfl] at h
  norm_num at h

private lemma Xseq_tendstoInMeasure :
    TendstoInMeasure P (fun n => (Xseq n : ℕ → ℝ)) atTop (Y0 : ℕ → ℝ) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_w
    (fun _ => zero_le) (fun n => ?_)
  have hsub : {k : ℕ | ε ≤ ‖(Xseq n : ℕ → ℝ) k - (Y0 : ℕ → ℝ) k‖} ⊆ {n} := by
    intro k hk
    simp only [Set.mem_setOf_eq, Xseq_apply, Y0_apply, sub_zero, Real.norm_eq_abs, indFn] at hk
    by_contra hkn
    have hne : k ≠ n := hkn
    rw [if_neg hne, abs_zero] at hk
    exact not_lt_of_ge hk hε
  calc
    P {k : ℕ | ε ≤ ‖(Xseq n : ℕ → ℝ) k - (Y0 : ℕ → ℝ) k‖} ≤ P {n} := measure_mono hsub
    _ = w n := P_singleton n

end OMA.Mo289463Disproof

open OMA.S_mo_289463 OMA.Mo289463Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289463.main) := by
  intro hmain
  obtain ⟨d, hd_conv, hd_rate⟩ := hmain ℕ inferInstance P P_isProb
  letI : MetricSpace (ℕ →ₘ[P] ℝ) := d
  have hdist_pos : ∀ n : ℕ, 0 < d.dist (Xseq n) Y0 := fun n =>
    dist_pos.mpr (Xseq_ne_Y0 n)
  have hdist_tendsto : Tendsto (fun n => d.dist (Xseq n) Y0) atTop (𝓝 0) :=
    (hd_conv Xseq Y0).mpr Xseq_tendstoInMeasure
  let r : ℕ → ℝ := fun n => d.dist (Xseq n) Y0 / ((n : ℝ) + 1)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n =>
    div_pos (hdist_pos n) (by positivity)
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_tendsto
      (fun n => le_of_lt (hr_pos n)) (fun n => ?_)
    exact div_le_self (le_of_lt (hdist_pos n)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrate2 : RateDef2 P (fun n => (Xseq n : ℕ → ℝ)) (Y0 : ℕ → ℝ) r := by
    intro ε hε
    have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    have hev : ∀ᶠ n in atTop, w n < ENNReal.ofReal ε :=
      tendsto_w.eventually (gt_mem_nhds hε')
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let K : ℝ := 1 + ∑ j ∈ Finset.range N, (r j)⁻¹
    have hK_pos : 0 < K := by
      have hsum : 0 ≤ ∑ j ∈ Finset.range N, (r j)⁻¹ :=
        Finset.sum_nonneg fun j _ => inv_nonneg.mpr (le_of_lt (hr_pos j))
      linarith
    refine ⟨K, hK_pos, fun n => ?_⟩
    by_cases hn : n < N
    · have hempty : {k : ℕ | K < (r n)⁻¹ * |(Xseq n : ℕ → ℝ) k - (Y0 : ℕ → ℝ) k|} = ∅ := by
        ext k
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt,
          Xseq_apply, Y0_apply, sub_zero, indFn]
        have hle_sum : (r n)⁻¹ ≤ ∑ j ∈ Finset.range N, (r j)⁻¹ :=
          Finset.single_le_sum (fun j _ => inv_nonneg.mpr (le_of_lt (hr_pos j)))
            (Finset.mem_range.mpr hn)
        split_ifs
        · simp only [abs_one, mul_one]; linarith
        · simp only [abs_zero, mul_zero]; exact le_of_lt hK_pos
      rw [hempty, measure_empty]
      exact hε'
    · have hsub : {k : ℕ | K < (r n)⁻¹ * |(Xseq n : ℕ → ℝ) k - (Y0 : ℕ → ℝ) k|} ⊆ {n} := by
        intro k hk
        simp only [Set.mem_setOf_eq, Xseq_apply, Y0_apply, sub_zero, indFn] at hk
        by_contra hkn
        have hne : k ≠ n := hkn
        rw [if_neg hne, abs_zero, mul_zero] at hk
        exact not_lt_of_ge (le_of_lt hK_pos) hk
      calc
        P {k : ℕ | K < (r n)⁻¹ * |(Xseq n : ℕ → ℝ) k - (Y0 : ℕ → ℝ) k|} ≤ P {n} := measure_mono hsub
        _ = w n := P_singleton n
        _ < ENNReal.ofReal ε := hN n (Nat.le_of_not_lt hn)
  have hrate1 : RateDef1 d.dist Xseq Y0 r :=
    (hd_rate Xseq Y0 r Xseq_tendstoInMeasure hr_pos hr_tendsto).mpr hrate2
  obtain ⟨C, hC⟩ := hrate1
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  let n : ℕ := max N (Nat.ceil C + 1)
  have hle := hN n (le_max_left _ _)
  have hval : (r n)⁻¹ * d.dist (Xseq n) Y0 = (n : ℝ) + 1 := by
    have hdn : d.dist (Xseq n) Y0 ≠ 0 := ne_of_gt (hdist_pos n)
    simp only [r]
    field_simp [hdn]
  rw [hval] at hle
  have hC_le : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
  have hn_ge : (Nat.ceil C + 1 : ℕ) ≤ n := le_max_right _ _
  have hn_ge' : (Nat.ceil C : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_ge
  linarith
