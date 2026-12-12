import OMAStatements.S_mo_481060

-- Reduction mo-481060.R1
-- Credit: @KJWho

namespace OMA.R_mo_481060_R1

open OMA.S_mo_481060 MeasureTheory Set Filter
open scoped ENNReal Topology

private abbrev Config (n : ℕ) := Fin n → Angle × Angle

private lemma region_measurable {n : ℕ} (c : Config n) : MeasurableSet (region c) := by
  refine Metric.isClosed_closedBall.measurableSet.diff (MeasurableSet.iUnion fun i => ?_)
  rw [chord, ← convexHull_pair]
  exact ((Set.finite_singleton _).insert _ |>.isCompact_convexHull ℝ).isClosed.measurableSet

private lemma face_measurable {n : ℕ} {c : Config n} (F : Face c) : MeasurableSet F.val := by
  obtain ⟨x, hx, heq⟩ := F.property
  rw [heq, connectedComponentIn_eq_image hx]
  exact (MeasurableEmbedding.subtype_coe (region_measurable c)).measurableSet_image.mpr
    isClosed_connectedComponent.measurableSet

private lemma face_subset_disk {n : ℕ} {c : Config n} (F : Face c) : F.val ⊆ disk := by
  obtain ⟨x, _, heq⟩ := F.property
  rw [heq]
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

private lemma faces_disjoint {n : ℕ} {c : Config n} :
    Pairwise fun F G : Face c => Disjoint F.val G.val := by
  intro F G hFG
  obtain ⟨x, _, hx⟩ := F.property
  obtain ⟨y, _, hy⟩ := G.property
  rw [hx, hy]
  refine Set.disjoint_left.mpr fun z hzF hzG => ?_
  exact hFG (Subtype.ext (hx.trans ((connectedComponentIn_eq hzF).trans
    (connectedComponentIn_eq hzG).symm) |>.trans hy.symm))

private lemma sum_face_areas {n : ℕ} (c : Config n) :
    (∑' F : Face c, volume F.val) ≤ volume disk := by
  apply ENNReal.summable.tsum_le_of_sum_le
  intro I
  rw [← measure_biUnion_finset (fun _ _ _ _ hij => faces_disjoint hij)
    (fun F _ => face_measurable F)]
  exact measure_mono (iUnion₂_subset fun F _ => face_subset_disk F)

/-- Counting a face by its number of sides uses its area at most once. -/
theorem sum_totalArea_le_disk {n : ℕ} (c : Config n) (I : Finset ℕ) :
    ∑ j ∈ I, totalArea c j ≤ volume disk := by
  classical
  calc
    ∑ j ∈ I, totalArea c j = ∑' j : I, ∑' F : Face c,
        (if IsKGon c j.val F then volume F.val else 0) := by
      rw [tsum_fintype]
      exact (Finset.sum_coe_sort I (totalArea c)).symm
    _ = ∑' F : Face c, ∑ j ∈ I, (if IsKGon c j F then volume F.val else 0) := by
      rw [ENNReal.tsum_comm]
      congr 1 with F
      rw [tsum_fintype]
      exact Finset.sum_coe_sort I (fun j => if IsKGon c j F then volume F.val else 0)
    _ ≤ _ := (ENNReal.tsum_le_tsum (fun F => by
      by_cases h : IsInner F
      · simp only [IsKGon, h, true_and]
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp
      · simp [IsKGon, h])).trans (sum_face_areas c)

private lemma disk_finite : volume disk ≠ ∞ :=
  (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne

private lemma totalArea_finite {n : ℕ} (c : Config n) (j : ℕ) : totalArea c j ≠ ∞ := by
  have h := sum_totalArea_le_disk c {j}
  rw [Finset.sum_singleton] at h
  exact ne_top_of_le_ne_top disk_finite h

private noncomputable def area {n : ℕ} (c : Config n) (j : ℕ) : ℝ := (totalArea c j).toReal

private lemma sum_area_le_disk {n : ℕ} (c : Config n) (I : Finset ℕ) :
    ∑ j ∈ I, area c j ≤ (volume disk).toReal := by
  simp only [area]
  rw [← ENNReal.toReal_sum (fun j _ => totalArea_finite c j)]
  exact ENNReal.toReal_mono disk_finite (sum_totalArea_le_disk c I)

/-- The other polygon classes can be bounded together by the disk area left
once the triangle, quadrilateral and pentagon areas are counted. -/
theorem pentagon_dominates_of_three_areas {n : ℕ} (c : Config n)
    (h3 : area c 3 < area c 5) (h4 : area c 4 < area c 5)
    (h : (volume disk).toReal < area c 3 + area c 4 + 2 * area c 5) :
    ∀ j : ℕ, j ≠ 5 → totalArea c j < totalArea c 5 := by
  intro j hj
  apply (ENNReal.toReal_lt_toReal (totalArea_finite c j) (totalArea_finite c 5)).mp
  change area c j < area c 5
  by_cases hj3 : j = 3
  · simpa [hj3] using h3
  by_cases hj4 : j = 4
  · simpa [hj4] using h4
  have hs := sum_area_le_disk c {j, 3, 4, 5}
  have hnot : j ∉ ({3, 4, 5} : Finset ℕ) := by simp [hj3, hj4, hj]
  rw [Finset.sum_insert hnot] at hs
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hs
  linarith

private noncomputable def mean (n j : ℕ) : ℝ := ∫ c, area c j ∂configLaw n

private noncomputable def variance (n j : ℕ) : ℝ≥0∞ :=
  ∫⁻ c, ENNReal.ofReal ((area c j - mean n j) ^ 2) ∂configLaw n

private def bad (n j : ℕ) (a ε : ℝ) : Set (Config n) := {c | ε ≤ |area c j - a|}

private lemma bad_measurable {n j : ℕ} {a ε : ℝ} (hm : Measurable (fun c : Config n => area c j)) :
    MeasurableSet (bad n j a ε) :=
  measurableSet_le measurable_const (hm.sub measurable_const).abs

private lemma bad_measure_tendsto_zero {j : ℕ} {a ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ n, Measurable (fun c : Config n => area c j))
    (hmean : Tendsto (fun n => mean n j) atTop (𝓝 a))
    (hvar : Tendsto (fun n => variance n j) atTop (𝓝 0)) :
    Tendsto (fun n => configLaw n (bad n j a ε)) atTop (𝓝 0) := by
  let d : ℝ≥0∞ := ENNReal.ofReal ((ε / 2) ^ 2)
  have hd : d ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have htop : d ≠ ∞ := ENNReal.ofReal_ne_top
  have hvanish : Tendsto (fun n => variance n j / d) atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.div_const hvar (b := d) (Or.inr hd))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvanish
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [Metric.tendsto_nhds.mp hmean (ε / 2) (by positivity)] with n hn
  rw [Real.dist_eq] at hn
  have hs : bad n j a ε ⊆ {c | d ≤ ENNReal.ofReal ((area c j - mean n j) ^ 2)} := by
    intro c hc
    have htriangle : |area c j - a| ≤ |area c j - mean n j| + |mean n j - a| := abs_sub_le _ _ _
    have hc' : ε / 2 ≤ |area c j - mean n j| := by
      change ε ≤ |area c j - a| at hc
      linarith
    have hsquare : (ε / 2) ^ 2 ≤ (area c j - mean n j) ^ 2 := by
      rw [← sq_abs (area c j - mean n j)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hc') (show 0 ≤ |area c j - mean n j| + ε / 2 by positivity)]
    exact ENNReal.ofReal_le_ofReal hsquare
  exact (measure_mono hs).trans (meas_ge_le_lintegral_div
    (by exact (ENNReal.measurable_ofReal.comp (((hmeas n).sub measurable_const).pow_const 2)).aemeasurable)
    hd htop)

private theorem dominance_of_concentration {a3 a4 a5 : ℝ}
    (h3 : a3 < a5) (h4 : a4 < a5) (hd : (volume disk).toReal < a3 + a4 + 2 * a5)
    (hm : ∀ n j, j ∈ ({3, 4, 5} : Finset ℕ) → Measurable (fun c : Config n => area c j))
    (hb3 : ∀ ε > 0, Tendsto (fun n => configLaw n (bad n 3 a3 ε)) atTop (𝓝 0))
    (hb4 : ∀ ε > 0, Tendsto (fun n => configLaw n (bad n 4 a4 ε)) atTop (𝓝 0))
    (hb5 : ∀ ε > 0, Tendsto (fun n => configLaw n (bad n 5 a5 ε)) atTop (𝓝 0)) :
    Tendsto (fun n => (configLaw n {c | ∀ j : ℕ, j ≠ 5 → totalArea c j < totalArea c 5}).toReal)
      atTop (𝓝 1) := by
  let (n : ℕ) : IsProbabilityMeasure (configLaw n) := by
    unfold configLaw chordLaw
    infer_instance
  let ε := min ((a5 - a3) / 3) (min ((a5 - a4) / 3) ((a3 + a4 + 2 * a5 - (volume disk).toReal) / 5))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε3 : ε ≤ (a5 - a3) / 3 := min_le_left _ _
  have hε4 : ε ≤ (a5 - a4) / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hεd : ε ≤ (a3 + a4 + 2 * a5 - (volume disk).toReal) / 5 :=
    (min_le_right _ _).trans (min_le_right _ _)
  let B (n : ℕ) := bad n 3 a3 ε ∪ (bad n 4 a4 ε ∪ bad n 5 a5 ε)
  have hBm (n : ℕ) : MeasurableSet (B n) := (bad_measurable (hm n 3 (by simp))).union
    ((bad_measurable (hm n 4 (by simp))).union (bad_measurable (hm n 5 (by simp))))
  have hB : Tendsto (fun n => configLaw n (B n)) atTop (𝓝 0) := by
    have ht := (hb3 ε hε).add ((hb4 ε hε).add (hb5 ε hε))
    rw [add_zero, add_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun n => (measure_union_le _ _).trans
        (add_le_add_right (measure_union_le _ _) _))
  have hreal : Tendsto (fun n => (configLaw n (B n)).toReal) atTop (𝓝 0) := by
    exact (ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top (configLaw n) (B n))).2 hB
  have hgood : Tendsto (fun n => (configLaw n (B n)ᶜ).toReal) atTop (𝓝 1) := by
    have hcomp : Tendsto (fun n => 1 - (configLaw n (B n)).toReal) atTop (𝓝 (1 - 0 : ℝ)) :=
      tendsto_const_nhds.sub hreal
    have heq : (fun n => (configLaw n (B n)ᶜ).toReal) =
        (fun n => 1 - (configLaw n (B n)).toReal) := by
      funext n
      exact probReal_compl_eq_one_sub (μ := configLaw n) (hBm n)
    rw [heq]
    simpa only [sub_zero] using hcomp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hgood tendsto_const_nhds
  · intro n
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro c hc
    have hc' : ¬ (ε ≤ |area c 3 - a3| ∨ ε ≤ |area c 4 - a4| ∨ ε ≤ |area c 5 - a5|) := hc
    push Not at hc'
    obtain ⟨hc3, hc4, hc5⟩ := hc'
    rw [abs_lt] at hc3 hc4 hc5
    exact pentagon_dominates_of_three_areas c (by linarith) (by linarith) (by linarith)
  · exact fun n => measureReal_le_one (μ := configLaw n)

/-- The limiting means for three polygon classes suffice to certify pentagon dominance. -/
def H1 : Prop := ∃ a3 a4 a5 : ℝ,
  a3 < a5 ∧ a4 < a5 ∧ (volume disk).toReal < a3 + a4 + 2 * a5 ∧
    Tendsto (fun n => mean n 3) atTop (𝓝 a3) ∧
    Tendsto (fun n => mean n 4) atTop (𝓝 a4) ∧
    Tendsto (fun n => mean n 5) atTop (𝓝 a5)

/-- Only the triangle, quadrilateral and pentagon areas need variance estimates. -/
def H2 : Prop := ∀ j ∈ ({3, 4, 5} : Finset ℕ),
  (∀ n, Measurable (fun c : Config n => area c j)) ∧
    Tendsto (fun n => variance n j) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_481060.main := by
  rintro ⟨a3, a4, a5, h3, h4, hd, hm3, hm4, hm5⟩ h₂
  have h₂3 := h₂ 3 (by simp)
  have h₂4 := h₂ 4 (by simp)
  have h₂5 := h₂ 5 (by simp)
  refine ⟨5, by decide, dominance_of_concentration h3 h4 hd (fun n j hj => (h₂ j hj).1 n) ?_ ?_ ?_⟩
  · exact fun ε hε => bad_measure_tendsto_zero hε h₂3.1 hm3 h₂3.2
  · exact fun ε hε => bad_measure_tendsto_zero hε h₂4.1 hm4 h₂4.2
  · exact fun ε hε => bad_measure_tendsto_zero hε h₂5.1 hm5 h₂5.2

end OMA.R_mo_481060_R1
