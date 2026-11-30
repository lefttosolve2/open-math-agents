import OMAStatements.S_mo_355355
import Mathlib

open EMetric Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-!
A Hausdorff cover of the source gives a cover of each level set. The Lebesgue
measure of the image interval of each covering set is at most its diameter times
twice the Lipschitz constant. Integrating the covering costs proves the upper
bound almost everywhere. For the lower bound, quotient by the span of the
segment between points on opposite sides of the level. The intermediate value
theorem makes the projected level set contain an open set in that quotient.
-/

namespace LipschitzSlices

noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem small_hausdorff_cover {s : Set X} {d : ℝ} (hd : 0 < d)
    (hs : μH[d] s = 0) {r ε : ℝ≥0∞} (hr : 0 < r) (hε : 0 < ε) :
    ∃ U : ℕ → Set X, s ⊆ ⋃ j, U j ∧ (∀ j, ediam (U j) ≤ r) ∧
      (∑' j, ediam (U j) ^ d) < ε := by
  have hle : (⨅ (U : ℕ → Set X) (_ : s ⊆ ⋃ j, U j) (_ : ∀ j, ediam (U j) ≤ r),
      ∑' j, ⨆ _ : (U j).Nonempty, ediam (U j) ^ d) ≤ μH[d] s := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup₂_of_le r hr le_rfl
  have hlt := hle.trans_lt (hs ▸ hε)
  simp only [iInf_lt_iff] at hlt
  obtain ⟨U, hU, hdiam, hsum⟩ := hlt
  have he (j : ℕ) : (⨆ _ : (U j).Nonempty, ediam (U j) ^ d) = ediam (U j) ^ d := by
    by_cases h : (U j).Nonempty
    · simp [h]
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      simp [ENNReal.zero_rpow_of_pos hd]
  exact ⟨U, hU, hdiam, by simpa only [he] using hsum⟩

private def coverInterval (f : X → ℝ) (K : ℝ≥0) (s U : Set X) : Set ℝ :=
  by
    classical
    exact Metric.closedBall (if h : (U ∩ s).Nonempty then f h.some else 0) ((K : ℝ) * (ediam U).toReal)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem coverInterval_contains {f : X → ℝ} {K : ℝ≥0} {s U : Set X}
    (hf : LipschitzOnWith K f s) (hU : ediam U ≠ ⊤) {x : X} (hxU : x ∈ U) (hxs : x ∈ s) :
    f x ∈ coverInterval f K s U := by
  classical
  have hne : (U ∩ s).Nonempty := ⟨x, hxU, hxs⟩
  have hc := hne.some_mem
  rw [coverInterval, dif_pos hne, Metric.mem_closedBall]
  refine (hf.dist_le_mul x hxs _ hc.2).trans ?_
  exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem' hU hxU hc.1) K.coe_nonneg

omit [MeasurableSpace X] [BorelSpace X] in
private theorem coverInterval_volume {f : X → ℝ} {K : ℝ≥0} {s U : Set X} (hU : ediam U ≠ ⊤) :
    volume (coverInterval f K s U) = (2 : ℝ≥0∞) * (K : ℝ≥0∞) * ediam U := by
  rw [coverInterval, Real.volume_closedBall, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_toReal hU]
  simp [mul_assoc]

theorem ae_hausdorff_slice_zero {s : Set X} {f : X → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) {d : ℝ} (hd : 0 < d) (hs : μH[d + 1] s = 0) :
    ∀ᵐ t : ℝ ∂volume, μH[d] (s ∩ f ⁻¹' {t}) = 0 := by
  let ρ (n : ℕ) : ℝ≥0∞ := (2⁻¹) ^ n
  have hρ_pos (n : ℕ) : 0 < ρ n :=
    pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_pos.mpr (by norm_num)).ne')
  have hρ_lt (n : ℕ) : ρ n < ⊤ := by dsimp [ρ]; finiteness
  have hρ_sum : (∑' n, ρ n) < ⊤ := by
    simp only [ρ, ENNReal.tsum_geometric_two]
    norm_num
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hρ_sum.ne
  choose U hU hsize hsum using
    (fun n => small_hausdorff_cover (by linarith : 0 < d + 1) hs (hρ_pos n) (hρ_pos n))
  let D (n j : ℕ) := ediam (U n j)
  let C : ℝ≥0∞ := 2 * (K : ℝ≥0∞)
  have hD (n j : ℕ) : D n j ≠ ⊤ := ((hsize n j).trans_lt (hρ_lt n)).ne
  let I (n j : ℕ) := coverInterval f K s (U n j)
  have hI (n j : ℕ) : MeasurableSet (I n j) := measurableSet_closedBall
  let W (n j : ℕ) : ℝ → ℝ≥0∞ := (I n j).indicator (fun _ => D n j ^ d)
  let G (n : ℕ) (t : ℝ) := ∑' j, W n j t
  have hW (n j : ℕ) : Measurable (W n j) := measurable_const.indicator (hI n j)
  have hG (n : ℕ) : Measurable (G n) := Measurable.tsum (hW n)
  have hintegral (n : ℕ) : (∫⁻ t : ℝ, G n t) ≤ C * ρ n := by
    change (∫⁻ t : ℝ, ∑' j, W n j t) ≤ _
    rw [lintegral_tsum (fun j => (hW n j).aemeasurable)]
    calc
      _ = ∑' j, C * D n j ^ (d + 1) := by
        congr with j
        change (∫⁻ t : ℝ, (I n j).indicator (fun _ => D n j ^ d) t) = _
        rw [lintegral_indicator_const (hI n j), coverInterval_volume (hD n j),
          ENNReal.rpow_add_of_nonneg _ _ hd.le zero_le_one, ENNReal.rpow_one]
        dsimp only [C, D]
        ac_rfl
      _ = C * ∑' j, D n j ^ (d + 1) := ENNReal.tsum_mul_left
      _ ≤ _ := by
        gcongr
        exact (hsum n).le
  have hfinite : (∫⁻ t : ℝ, ∑' n, G n t) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (by unfold C; finiteness [hρ_sum.ne] : C * (∑' n, ρ n) ≠ ⊤)
    rw [lintegral_tsum (fun n => (hG n).aemeasurable), ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hintegral
  filter_upwards [ae_lt_top (Measurable.tsum hG) hfinite] with t ht
  let V (n j : ℕ) : Set X := U n j ∩ (s ∩ f ⁻¹' {t})
  have hVsub (n j : ℕ) : V n j ⊆ U n j := inter_subset_left
  have hVsize (n j : ℕ) : ediam (V n j) ≤ ρ n := (ediam_mono (hVsub n j)).trans (hsize n j)
  have hVcover (n : ℕ) : s ∩ f ⁻¹' {t} ⊆ ⋃ j, V n j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hU n hx.1)
    exact mem_iUnion.mpr ⟨j, hj, hx⟩
  have hWle (n : ℕ) : (∑' j, ediam (V n j) ^ d) ≤ G n t := by
    apply ENNReal.tsum_le_tsum
    intro j
    by_cases hv : (V n j).Nonempty
    · obtain ⟨x, hxU, hxs, hxt⟩ := hv
      have hti : t ∈ I n j := by
        have he : f x = t := hxt
        rw [← he]
        exact coverInterval_contains hf (hD n j) hxU hxs
      change ediam (V n j) ^ d ≤ (I n j).indicator (fun _ => D n j ^ d) t
      rw [indicator_of_mem hti]
      exact ENNReal.rpow_le_rpow (ediam_mono (hVsub n j)) hd.le
    · rw [Set.not_nonempty_iff_eq_empty.mp hv, ediam_empty, ENNReal.zero_rpow_of_pos hd]
      exact bot_le
  have htlim : Tendsto (G · t) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne
  have hvlim : Tendsto (fun n => ∑' j, ediam (V n j) ^ d) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htlim (fun _ => bot_le) hWle
  have hmeasure := Measure.hausdorffMeasure_le_liminf_tsum d (s ∩ f ⁻¹' {t}) ρ hρ_lim V
    (Eventually.of_forall hVsize) (Eventually.of_forall hVcover)
  rw [hvlim.liminf_eq] at hmeasure
  exact le_antisymm hmeasure bot_le

section FiniteDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem dimH_level_lower_of_straddle {f : E → ℝ} (hf : Continuous f) {t : ℝ} {x y : E}
    (hx : f x < t) (hy : t < f y) :
    ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) ≤ dimH (f ⁻¹' {t}) := by
  let w := y - x
  have hw : w ≠ 0 := by
    intro h
    have hxy : y = x := sub_eq_zero.mp h
    rw [hxy] at hy
    exact hx.not_ge hy.le
  let N := ℝ ∙ w
  let : IsClosed (N : Set E) := N.closed_of_finiteDimensional
  let P : E →L[ℝ] E ⧸ N := N.mkQL
  have hP : IsOpenMap P := N.isOpenQuotientMap_mkQL.isOpenMap
  have hPw : P w = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span (mem_singleton w))
  let U : Set E := {z | f z < t} ∩ {z | t < f (z + w)}
  have hU : IsOpen U := (isOpen_lt hf continuous_const).inter
    (isOpen_lt continuous_const (hf.comp (continuous_id.add continuous_const)))
  have hxU : x ∈ U := by
    refine ⟨hx, ?_⟩
    change t < f (x + w)
    simpa [w, add_comm x] using hy
  have hsubset : P '' U ⊆ P '' (f ⁻¹' {t}) := by
    rintro _ ⟨z, hz, rfl⟩
    let path (a : ℝ) := f (z + a • w)
    have hpath : Continuous path := hf.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hb : t ∈ Icc (path 0) (path 1) := by
      simpa only [path, zero_smul, add_zero, one_smul] using ⟨hz.1.le, hz.2.le⟩
    obtain ⟨a, _, ha⟩ := intermediate_value_Icc zero_le_one hpath.continuousOn hb
    refine ⟨z + a • w, ha, ?_⟩
    rw [map_add, map_smul, hPw, smul_zero, add_zero]
  have hdim : Module.finrank ℝ (E ⧸ N) = Module.finrank ℝ E - 1 := by
    have h := N.finrank_quotient_add_finrank
    have hn : Module.finrank ℝ N = 1 := finrank_span_singleton hw
    omega
  have hPdim : dimH (P '' U) = (Module.finrank ℝ (E ⧸ N) : ℝ≥0∞) :=
    Real.dimH_of_nonempty_interior (by rw [(hP U hU).interior_eq]; exact ⟨P x, mem_image_of_mem P hxU⟩)
  calc
    _ = dimH (P '' U) := by rw [hPdim, hdim]
    _ ≤ dimH (P '' (f ⁻¹' {t})) := dimH_mono hsubset
    _ ≤ _ := P.lipschitz.dimH_image_le _

variable [MeasurableSpace E] [BorelSpace E]

theorem ae_zero_of_finrank_lt {f : E → ℝ} (hf : LocallyLipschitz f) {d : ℝ} (hd : 0 < d)
    (hdim : (Module.finrank ℝ E : ℝ) < d + 1) :
    ∀ᵐ t : ℝ ∂volume, μH[d] (f ⁻¹' {t}) = 0 := by
  classical
  choose K V hV hLip using hf
  have hcover : (univ : Set E) ⊆ ⋃ x, interior (V x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hV x)⟩
  obtain ⟨J, hJ, hJcover⟩ := isLindelof_univ.elim_countable_subcover (fun x => interior (V x))
    (fun _ => isOpen_interior) hcover
  let : Countable J := hJ.to_subtype
  have hnull (j : J) : μH[d + 1] (interior (V j.val)) = 0 := by
    let e : ℝ≥0 := ⟨d + 1, by linarith⟩
    change μH[(e : ℝ)] (interior (V j.val)) = 0
    apply hausdorffMeasure_of_dimH_lt
    calc
      _ ≤ dimH (univ : Set E) := dimH_mono (subset_univ _)
      _ < (e : ℝ≥0∞) := by
        rw [Real.dimH_univ_eq_finrank]
        exact_mod_cast hdim
  have hae (j : J) := ae_hausdorff_slice_zero ((hLip j.val).mono interior_subset) hd (hnull j)
  filter_upwards [ae_all_iff.mpr hae] with t ht
  have he : (f ⁻¹' {t}) = ⋃ j : J, interior (V j.val) ∩ f ⁻¹' {t} := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hJcover (mem_univ x))
      obtain ⟨hjJ, hjV⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨⟨j, hjJ⟩, hjV, hx⟩
    · intro hx
      obtain ⟨_, _, hxt⟩ := mem_iUnion.mp hx
      exact hxt
  rw [he, measure_iUnion_null ht]

theorem ae_dimH_upper {n : ℕ} {f : E → ℝ} (hf : LocallyLipschitz f)
    (hE : Module.finrank ℝ E = n + 1) : ∀ᵐ t : ℝ ∂volume, dimH (f ⁻¹' {t}) ≤ n := by
  let e (k : ℕ) : ℝ≥0 := ⟨(n : ℝ) + (1 / 2 : ℝ) ^ k, by positivity⟩
  have hpos (k : ℕ) : 0 < (e k : ℝ) := by
    change 0 < (n : ℝ) + (1 / 2 : ℝ) ^ k
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (pow_pos (by norm_num) _)
  have hlt (k : ℕ) : (Module.finrank ℝ E : ℝ) < (e k : ℝ) + 1 := by
    rw [hE, Nat.cast_add, Nat.cast_one]
    change (n : ℝ) + 1 < (n : ℝ) + (1 / 2 : ℝ) ^ k + 1
    linarith [pow_pos (by norm_num : 0 < (1 / 2 : ℝ)) k]
  have hbound (k : ℕ) : ∀ᵐ t : ℝ ∂volume, dimH (f ⁻¹' {t}) ≤ (e k : ℝ≥0∞) := by
    filter_upwards [ae_zero_of_finrank_lt hf (hpos k) (hlt k)] with t ht
    exact dimH_le_of_hausdorffMeasure_ne_top (by rw [ht]; simp)
  have hlimR : Tendsto (fun k : ℕ => (n : ℝ) + (1 / 2 : ℝ) ^ k) atTop (𝓝 (n : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) :
        Tendsto (fun k : ℕ => (n : ℝ) + (1 / 2 : ℝ) ^ k) atTop (𝓝 ((n : ℝ) + 0)))
  have hlim : Tendsto (fun k => (e k : ℝ≥0∞)) atTop (𝓝 (n : ℝ≥0∞)) := by
    rw [← ENNReal.ofReal_natCast]
    have h := (ENNReal.continuous_ofReal.tendsto (n : ℝ)).comp hlimR
    change Tendsto (fun k => ENNReal.ofReal (e k : ℝ)) atTop _ at h
    simpa only [ENNReal.ofReal_coe_nnreal] using h
  filter_upwards [ae_all_iff.mpr hbound] with t ht
  exact ge_of_tendsto hlim (Eventually.of_forall ht)

theorem ae_level_dimension {n : ℕ} {f : E → ℝ} (hf : LocallyLipschitz f)
    (hE : Module.finrank ℝ E = n + 1) :
    ∀ᵐ t : ℝ ∂volume, f ⁻¹' {t} = ∅ ∨ dimH (f ⁻¹' {t}) = (n : ℝ≥0∞) := by
  let low : Set ℝ := {t | (∃ x, f x = t) ∧ ∀ y, t ≤ f y}
  let high : Set ℝ := {t | (∃ x, f x = t) ∧ ∀ y, f y ≤ t}
  have hlo : low.Subsingleton := by
    intro a ha b hb
    obtain ⟨⟨x, hx⟩, hxa⟩ := ha
    obtain ⟨⟨y, hy⟩, hyb⟩ := hb
    exact le_antisymm (by simpa only [hy] using hxa y) (by simpa only [hx] using hyb x)
  have hhi : high.Subsingleton := by
    intro a ha b hb
    obtain ⟨⟨x, hx⟩, hxa⟩ := ha
    obtain ⟨⟨y, hy⟩, hyb⟩ := hb
    exact le_antisymm (by simpa only [hx] using hyb x) (by simpa only [hy] using hxa y)
  have hlow : ∀ᵐ t : ℝ ∂volume, t ∉ low := ae_iff.mpr (by simpa using hlo.countable.measure_zero volume)
  have hhigh : ∀ᵐ t : ℝ ∂volume, t ∉ high := ae_iff.mpr (by simpa using hhi.countable.measure_zero volume)
  filter_upwards [ae_dimH_upper hf hE, hlow, hhigh] with t hup hnotlo hnothi
  by_cases h : f ⁻¹' {t} = ∅
  · exact Or.inl h
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr h
  have hft : f z = t := hz
  have hbelow : ∃ x, f x < t := by
    by_contra! h'
    exact hnotlo ⟨⟨z, hft⟩, h'⟩
  have habove : ∃ y, t < f y := by
    by_contra! h'
    exact hnothi ⟨⟨z, hft⟩, h'⟩
  obtain ⟨x, hx⟩ := hbelow
  obtain ⟨y, hy⟩ := habove
  have hdown := dimH_level_lower_of_straddle hf.continuous hx hy
  rw [hE, Nat.add_sub_cancel] at hdown
  exact Or.inr (le_antisymm hup hdown)

end FiniteDimension

end

end LipschitzSlices

theorem OMA.solution : type_of% @OMA.S_mo_355355.main := by
  intro n f hf
  exact LipschitzSlices.ae_level_dimension hf finrank_euclideanSpace_fin
