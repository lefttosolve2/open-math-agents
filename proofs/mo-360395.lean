import OMAStatements.S_mo_360395
open OMA.S_mo_360395
open Set MeasureTheory Filter

namespace OMA.Mo360395

noncomputable def jump (p : ℝ × ℝ) : ℝ := if 0 < p.2 then 1 else 0

lemma slitFinite : IsFiniteMeasure (volume.restrict slit) := by
  constructor
  rw [Measure.restrict_apply_univ]
  have hsub : slit ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro p hp
    have hh : p.1 ^ 2 + p.2 ^ 2 < 1 := hp.1
    change (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1)
    exact ⟨⟨by nlinarith [sq_nonneg (p.1 + 1), sq_nonneg p.2],
      by nlinarith [sq_nonneg (p.1 - 1), sq_nonneg p.2]⟩,
      ⟨by nlinarith [sq_nonneg (p.2 + 1), sq_nonneg p.1],
      by nlinarith [sq_nonneg (p.2 - 1), sq_nonneg p.1]⟩⟩
  exact (measure_mono hsub).trans_lt ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)

lemma jump_mem : MemLp jump 2 (volume.restrict slit) := by
  let := slitFinite
  have hm : Measurable jump := by
    exact measurable_const.piecewise (measurableSet_lt measurable_const measurable_snd) measurable_const
  apply MemLp.of_bound hm.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun p => by simp [jump]; split <;> norm_num)

lemma jump_cont (s : Set ℝ) (hs : ∀ t ∈ s, t ≠ 0) :
    ContinuousOn (fun t : ℝ => jump (0,t)) s := by
  intro t ht
  rcases lt_or_gt_of_ne (hs t ht) with hn | hp
  · have hm : ∀ᶠ r : ℝ in nhds t, r < 0 := Iio_mem_nhds hn
    have he : (fun r : ℝ => jump (0,r)) =ᶠ[nhds t] fun _ => (0 : ℝ) :=
      hm.mono (fun r hr => if_neg (not_lt.mpr hr.le))
    exact (continuousAt_const.congr he.symm).continuousWithinAt
  · have hm : ∀ᶠ r : ℝ in nhds t, 0 < r := Ioi_mem_nhds hp
    have he : (fun r : ℝ => jump (0,r)) =ᶠ[nhds t] fun _ => (1 : ℝ) :=
      hm.mono (fun r hr => if_pos hr)
    exact (continuousAt_const.congr he.symm).continuousWithinAt

lemma jump_h1 : H1 slit jump := by
  refine ⟨jump_mem, 0, 0, MemLp.zero, MemLp.zero, ?_, ?_⟩
  · apply Filter.Eventually.of_forall
    intro y
    refine ⟨fun _ => jump (0,y), Filter.Eventually.of_forall (fun _ => rfl),
      continuousOn_const, ?_⟩
    intro a b hab hsub
    simp
  · apply Filter.Eventually.of_forall
    intro x
    refine ⟨fun t => jump (0,t), Filter.Eventually.of_forall (fun _ => rfl),
      jump_cont _ (fun t ht => ht.2), ?_⟩
    intro a b hab hsub
    have hsign : 0 < a ↔ 0 < b := by
      constructor
      · exact fun h => h.trans_le hab
      · intro h
        by_contra hn
        exact (hsub (show (0 : ℝ) ∈ Icc a b from ⟨le_of_not_gt hn, h.le⟩)).2 rfl
    simp [jump, hsign]

lemma exists_Ioo_ae {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume, P t) : ∃ t ∈ Ioo a b, P t := by
  by_contra hn
  have hsub : Ioo a b ⊆ {t | ¬ P t} := by
    intro t ht hp
    exact hn ⟨t, ht, hp⟩
  have hz : volume (Ioo a b) = 0 := measure_mono_null hsub (ae_iff.mp h)
  exact hab.not_ge (by simpa [Real.volume_Ioo] using hz)

lemma near_ne {w : ℝ → ℝ} (hw : ContinuousAt w 0) {c : ℝ} (hne : w 0 ≠ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → w t ≠ c := by
  have hc : ({c}ᶜ : Set ℝ) ∈ nhds (w 0) :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hne)
  have he : ∀ᶠ t : ℝ in nhds 0, w t ≠ c := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
      (Filter.Tendsto.eventually hw hc)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (show {t : ℝ | w t ≠ c} ∈ nhds 0 from he)
  refine ⟨ε, hε, fun t ht => hb ?_⟩
  simpa [Metric.mem_ball, Real.dist_eq] using ht

end OMA.Mo360395

open OMA.Mo360395

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360395.main) := by
  intro h
  obtain ⟨v, hv, heq⟩ := h jump jump_h1
  obtain ⟨_, gx, gy, _, _, _, hsec⟩ := hv
  obtain ⟨x, hx, hsecx⟩ := exists_Ioo_ae (show -(1/2 : ℝ) < 1/2 by norm_num) hsec
  let s : Set ℝ := {t | (x,t) ∈ disk}
  have hs : IsOpen s := by
    change IsOpen {t : ℝ | x ^ 2 + t ^ 2 < 1}
    exact isOpen_lt ((continuous_const : Continuous (fun _ : ℝ => x ^ 2)).add
      (continuous_id.pow 2)) continuous_const
  have hrect : Ioo (-(1/2 : ℝ)) (1/2) ⊆ s := by
    intro t ht
    change x ^ 2 + t ^ 2 < 1
    have hx' : x ^ 2 < 1/4 := by
      nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
    have ht' : t ^ 2 < 1/4 := by
      nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    linarith
  obtain ⟨w, hwe, hwc, _⟩ := hsecx
  have hw : ContinuousAt w 0 :=
    (hwc 0 (hrect (by norm_num : (0 : ℝ) ∈ Ioo (-(1/2 : ℝ)) (1/2)))).continuousAt
      (hs.mem_nhds (hrect (by norm_num : (0 : ℝ) ∈ Ioo (-(1/2 : ℝ)) (1/2))))
  have hae : ∀ᵐ t : ℝ ∂volume, t ∈ s → v (x,t) = w t :=
    (ae_restrict_iff' hs.measurableSet).mp hwe
  have hw0 : w 0 = 0 := by
    by_contra hn
    obtain ⟨ε, hε, hnear⟩ := near_ne hw hn
    have hd : 0 < min ε (1/2 : ℝ) := lt_min hε (by norm_num)
    obtain ⟨t, ht, hgood⟩ := exists_Ioo_ae (neg_lt_zero.mpr hd) hae
    have hts : t ∈ s := hrect ⟨(neg_le_neg (min_le_right ε (1/2))).trans_lt ht.1,
      ht.2.trans (by norm_num)⟩
    have hvw : v (x,t) = w t := hgood hts
    have hvj : v (x,t) = jump (x,t) := heq ⟨hts, ht.2.ne⟩
    have hne := hnear t (abs_lt.mpr ⟨(neg_le_neg (min_le_left ε (1/2))).trans_lt ht.1,
      ht.2.trans hε⟩)
    exact hne (by simpa [jump, not_lt.mpr ht.2.le] using hvw.symm.trans hvj)
  have hw1 : w 0 = 1 := by
    by_contra hn
    obtain ⟨ε, hε, hnear⟩ := near_ne hw hn
    have hd : 0 < min ε (1/2 : ℝ) := lt_min hε (by norm_num)
    obtain ⟨t, ht, hgood⟩ := exists_Ioo_ae hd hae
    have hts : t ∈ s := hrect ⟨(by norm_num : -(1/2 : ℝ) < 0).trans ht.1,
      ht.2.trans_le (min_le_right ε (1/2))⟩
    have hvw : v (x,t) = w t := hgood hts
    have hvj : v (x,t) = jump (x,t) := heq ⟨hts, ht.1.ne'⟩
    have hne := hnear t (abs_lt.mpr ⟨(neg_lt_zero.mpr hε).trans ht.1,
      ht.2.trans_le (min_le_left ε (1/2))⟩)
    exact hne (by simpa [jump, ht.1] using hvw.symm.trans hvj)
  linarith
