import OMAStatements.S_mo_484262
open OMA.S_mo_484262
open MeasureTheory Filter Set
open scoped Topology

noncomputable def mo484262_drift (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

noncomputable def mo484262_flow (x t : ℝ) : ℝ :=
  if 0 ≤ x then x + max 0 t else x

def mo484262_solves (x : ℝ) (u : ℝ → ℝ) : Prop :=
  Continuous u ∧ (∀ t < 0, u t = x) ∧
    ∀ t ≥ 0, u t = x + ∫ s in (0 : ℝ)..t, mo484262_drift (u s)

lemma mo484262_measurable : Measurable mo484262_drift := by
  change Measurable ((Ici (0 : ℝ)).piecewise (fun _ => (1 : ℝ)) (fun _ => 0))
  exact measurable_const.piecewise measurableSet_Ici measurable_const

lemma mo484262_bounds (x : ℝ) : 0 ≤ mo484262_drift x ∧ mo484262_drift x ≤ 1 := by
  by_cases hx : 0 ≤ x <;> simp [mo484262_drift, hx]

lemma mo484262_integral {u : ℝ → ℝ} {t c : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, mo484262_drift (u s) = c) :
    (∫ s in (0 : ℝ)..t, mo484262_drift (u s)) = t * c := by
  calc
    _ = ∫ _ in (0 : ℝ)..t, c := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      intro s hs
      exact h s hs
    _ = t * c := by simp [intervalIntegral.integral_const, smul_eq_mul]

lemma mo484262_flow_solves (x : ℝ) : mo484262_solves x (mo484262_flow x) := by
  by_cases hx : 0 ≤ x
  · have he (t : ℝ) : mo484262_flow x t = x + max 0 t := by
      simp [mo484262_flow, hx]
    refine ⟨?_, ?_, ?_⟩
    · rw [show mo484262_flow x = (fun t : ℝ => x + max 0 t) from funext he]
      exact continuous_const.add (continuous_const.max continuous_id)
    · intro t ht
      simp [he, max_eq_left ht.le]
    · intro t ht
      have hi : (∫ s in (0 : ℝ)..t, mo484262_drift (mo484262_flow x s)) = t * 1 := by
        apply mo484262_integral ht
        intro s hs
        have hxs : 0 ≤ x + max 0 s := add_nonneg hx (le_max_left _ _)
        simp [he, mo484262_drift, hxs]
      rw [hi, he, max_eq_right ht, mul_one]
  · have he (t : ℝ) : mo484262_flow x t = x := by simp [mo484262_flow, hx]
    refine ⟨?_, fun t _ => he t, ?_⟩
    · rw [show mo484262_flow x = (fun _ : ℝ => x) from funext he]
      exact continuous_const
    · intro t ht
      have hi : (∫ s in (0 : ℝ)..t, mo484262_drift (mo484262_flow x s)) = t * 0 := by
        apply mo484262_integral ht
        intro s hs
        simp [he, mo484262_drift, hx]
      rw [hi, he, mul_zero, add_zero]

lemma mo484262_unique {x : ℝ} {u : ℝ → ℝ} (hu : mo484262_solves x u) :
    u = mo484262_flow x := by
  have h0 : u 0 = x := by simpa using hu.2.2 0 le_rfl
  have hint (p q : ℝ) :
      IntervalIntegrable (fun s => mo484262_drift (u s)) volume p q := by
    apply IntegrableOn.intervalIntegrable
    refine IntegrableOn.of_bound isCompact_uIcc.measure_lt_top
      (mo484262_measurable.comp hu.1.measurable).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mo484262_bounds (u s)).1]
      exact (mo484262_bounds (u s)).2
  have hmono : MonotoneOn u (Ici 0) := by
    intro s hs t ht hst
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s t)
    have hnn : 0 ≤ ∫ r in s..t, mo484262_drift (u r) :=
      intervalIntegral.integral_nonneg hst fun r _ => (mo484262_bounds (u r)).1
    rw [hu.2.2 s hs, hu.2.2 t ht, ← hadd]
    linarith
  have hnegative (t : ℝ) (ht : 0 ≤ t) (hut : u t < 0) : u t = x := by
    have hi : (∫ s in (0 : ℝ)..t, mo484262_drift (u s)) = t * 0 := by
      apply mo484262_integral ht
      intro s hs
      have hns : u s < 0 := (hmono hs.1 ht hs.2).trans_lt hut
      simp [mo484262_drift, not_le.mpr hns]
    rw [hu.2.2 t ht, hi, mul_zero, add_zero]
  funext t
  by_cases ht : 0 ≤ t
  · by_cases hx : 0 ≤ x
    · have hi : (∫ s in (0 : ℝ)..t, mo484262_drift (u s)) = t * 1 := by
        apply mo484262_integral ht
        intro s hs
        have hxs : x ≤ u s := by
          rw [← h0]
          exact hmono (mem_Ici.mpr le_rfl) hs.1 hs.1
        simp [mo484262_drift, hx.trans hxs]
      simp [hu.2.2 t ht, hi, mo484262_flow, hx, max_eq_right ht]
    · have hxt : u t < 0 := by
        by_contra hn
        have htn : 0 ≤ u t := le_of_not_gt hn
        have hxm : x / 2 ∈ Icc (u 0) (u t) := by
          rw [h0]
          have hnx : x < 0 := lt_of_not_ge hx
          exact ⟨by linarith, by linarith⟩
        obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc ht hu.1.continuousOn hxm
        have hnx : x < 0 := lt_of_not_ge hx
        have hns : u s < 0 := by linarith
        have he := hnegative s hs.1 hns
        linarith
      simp [hnegative t ht hxt, mo484262_flow, hx]
  · have hnt : t < 0 := lt_of_not_ge ht
    simp [hu.2.1 t hnt, mo484262_flow, max_eq_left hnt.le]

noncomputable def mo484262_points (n : ℕ) : ℝ := -(1 / ((n : ℝ) + 1))

lemma mo484262_points_neg (n : ℕ) : mo484262_points n < 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact neg_lt_zero.mpr (one_div_pos.mpr (by linarith))

def mo484262_test : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (min 1 x),
      continuous_const.max (continuous_const.min continuous_id)⟩ 1 <| by
    intro x y
    change dist (max 0 (min 1 x)) (max 0 (min 1 y)) ≤ 1
    have hx : max 0 (min 1 x) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    have hy : max 0 (min 1 y) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    have hx0 : 0 ≤ max 0 (min 1 x) := le_max_left _ _
    have hy0 : 0 ≤ max 0 (min 1 y) := le_max_left _ _
    rw [Real.dist_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484262.main) := by
  intro h
  have hunique (x : ℝ) : ∃! u : ℝ → ℝ, mo484262_solves x u :=
    ⟨mo484262_flow x, mo484262_flow_solves x, fun _ hu => mo484262_unique hu⟩
  have hmeas (t : ℝ) : Measurable (fun x => mo484262_flow x t) := by
    change Measurable ((Ici (0 : ℝ)).piecewise (fun x => x + max 0 t) id)
    exact (measurable_id.add measurable_const).piecewise measurableSet_Ici measurable_id
  have hpoints : Tendsto mo484262_points atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ))
    simpa only [neg_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hweak (f : BoundedContinuousFunction ℝ ℝ) :
      Tendsto (fun n => ∫ x, f x ∂Measure.dirac (mo484262_points n)) atTop
        (𝓝 (∫ x, f x ∂Measure.dirac (0 : ℝ))) := by
    have hf : Tendsto f (𝓝 0) (𝓝 (f 0)) := f.continuous.continuousAt
    simpa only [integral_dirac, Function.comp_def] using hf.comp hpoints
  have hbad := h mo484262_drift mo484262_measurable mo484262_bounds
    mo484262_flow hunique mo484262_flow_solves hmeas
    (fun n => Measure.dirac (mo484262_points n)) (Measure.dirac (0 : ℝ))
    (fun _ => inferInstance) inferInstance hweak 1 (by norm_num) mo484262_test
  have hval (n : ℕ) : mo484262_test (mo484262_flow (mo484262_points n) 1) = 0 := by
    change max 0 (min 1 (mo484262_flow (mo484262_points n) 1)) = 0
    have hn := mo484262_points_neg n
    simp [mo484262_flow, not_le.mpr hn, min_eq_right (show mo484262_points n ≤ 1 by linarith),
      max_eq_left hn.le]
  have hval0 : mo484262_test (mo484262_flow 0 1) = 1 := by
    change max 0 (min 1 (mo484262_flow 0 1)) = 1
    norm_num [mo484262_flow]
  simp only [Measure.map_dirac, integral_dirac, hval, hval0] at hbad
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hzero hbad)
