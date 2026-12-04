import OMAStatements.S_arxiv_2506_20239

namespace OMA.S_arxiv_2506_20239

open MeasureTheory Set
open scoped ENNReal

private lemma scores_nonempty {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (h : ℝ) :
    (scores μ tests f h).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

private lemma scores_bddAbove {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) {f : α → ℝ} (hf : Integrable f μ) {h : ℝ} (hh : 0 < h) :
    BddAbove (scores μ tests f h) := by
  refine ⟨(∫ x, ‖f x‖ ∂μ) / h, ?_⟩
  rintro r (rfl | ⟨C, _, _, rfl⟩)
  · exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) hh.le
  · have hnum : ‖∫ x in C, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
      (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral hf.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _))
    have hden : h ≤ μ.real C + h := le_add_of_nonneg_left ENNReal.toReal_nonneg
    exact div_le_div₀ (integral_nonneg fun _ => norm_nonneg _) hnum hh hden

private lemma sSup_scores_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) {f : α → ℝ} (hf : Integrable f μ) {h : ℝ} (hh : 0 < h) :
    0 ≤ sSup (scores μ tests f h) :=
  le_csSup (scores_bddAbove μ tests hf hh) (Set.mem_insert 0 _)

private lemma ratios_nonempty {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) (h : ℝ) :
    (ratios μ tests m h).Nonempty :=
  ⟨1, Set.mem_insert 1 _⟩

private lemma ratios_bddBelow {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) {h : ℝ} (hh : 0 < h) :
    BddBelow (ratios μ tests m h) := by
  refine ⟨0, ?_⟩
  rintro r (rfl | ⟨p, _, q, _, hpos, rfl⟩)
  · norm_num
  · exact div_nonneg (sSup_scores_nonneg μ tests (p.prop.1.sub q.prop.1) hh) hpos.le

private lemma kappa_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) {h : ℝ} (hh : 0 < h) :
    0 ≤ kappa μ tests m h := by
  refine le_csInf (ratios_nonempty μ tests m h) ?_
  rintro r (rfl | ⟨p, _, q, _, hpos, rfl⟩)
  · norm_num
  · exact div_nonneg (sSup_scores_nonneg μ tests (p.prop.1.sub q.prop.1) hh) hpos.le

private lemma kappa_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) {h : ℝ} (hh : 0 < h) :
    kappa μ tests m h ≤ 1 :=
  csInf_le (ratios_bddBelow μ tests m hh) (Set.mem_insert 1 _)

private lemma sSup_scores_anti {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) {f : α → ℝ} (hf : Integrable f μ) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    sSup (scores μ tests f h₂) ≤ sSup (scores μ tests f h₁) := by
  have hh₂ : 0 < h₂ := lt_of_lt_of_le hh₁ hle
  refine csSup_le (scores_nonempty μ tests f h₂) ?_
  rintro r (rfl | ⟨C, hC, hfin, rfl⟩)
  · exact sSup_scores_nonneg μ tests hf hh₁
  · have hle_term : ‖∫ x in C, f x ∂μ‖ / (μ.real C + h₂) ≤
        ‖∫ x in C, f x ∂μ‖ / (μ.real C + h₁) := by
      have hden₁ : 0 < μ.real C + h₁ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hh₁
      exact div_le_div_of_nonneg_left (norm_nonneg _) hden₁ (by linarith)
    exact hle_term.trans (le_csSup (scores_bddAbove μ tests hf hh₁)
      (Set.mem_insert_of_mem 0 ⟨C, hC, hfin, rfl⟩))

private lemma sSup_scores_ratio {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) {f : α → ℝ} (hf : Integrable f μ) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    (h₁ / h₂) * sSup (scores μ tests f h₁) ≤ sSup (scores μ tests f h₂) := by
  have hh₂ : 0 < h₂ := lt_of_lt_of_le hh₁ hle
  suffices h : sSup (scores μ tests f h₁) ≤ (h₂ / h₁) * sSup (scores μ tests f h₂) by
    have hmul := mul_le_mul_of_nonneg_left h (div_nonneg hh₁.le hh₂.le)
    have hcancel : (h₁ / h₂) * ((h₂ / h₁) * sSup (scores μ tests f h₂)) =
        sSup (scores μ tests f h₂) := by
      field_simp [hh₁.ne', hh₂.ne']
    linarith
  refine csSup_le (scores_nonempty μ tests f h₁) ?_
  rintro r (rfl | ⟨C, hC, hfin, rfl⟩)
  · exact mul_nonneg (div_nonneg hh₂.le hh₁.le) (sSup_scores_nonneg μ tests hf hh₂)
  · have hmem : ‖∫ x in C, f x ∂μ‖ / (μ.real C + h₂) ≤ sSup (scores μ tests f h₂) :=
      le_csSup (scores_bddAbove μ tests hf hh₂) (Set.mem_insert_of_mem 0 ⟨C, hC, hfin, rfl⟩)
    have hden₁ : 0 < μ.real C + h₁ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hh₁
    have hden₂ : 0 < μ.real C + h₂ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hh₂
    have hterm : ‖∫ x in C, f x ∂μ‖ / (μ.real C + h₁) ≤
        (h₂ / h₁) * (‖∫ x in C, f x ∂μ‖ / (μ.real C + h₂)) := by
      have hmC : 0 ≤ μ.real C := ENNReal.toReal_nonneg
      rw [div_mul_div_comm, div_le_div_iff₀ hden₁ (mul_pos hh₁ hden₂)]
      nlinarith [mul_nonneg (norm_nonneg (∫ x in C, f x ∂μ)) (mul_nonneg hmC (sub_nonneg.mpr hle))]
    exact hterm.trans (mul_le_mul_of_nonneg_left hmem (div_nonneg hh₂.le hh₁.le))

private lemma kappa_anti {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    kappa μ tests m h₂ ≤ kappa μ tests m h₁ := by
  have hh₂ : 0 < h₂ := lt_of_lt_of_le hh₁ hle
  refine le_csInf (ratios_nonempty μ tests m h₁) ?_
  rintro r (rfl | ⟨p, hp, q, hq, hpos, rfl⟩)
  · exact kappa_le_one μ tests m hh₂
  · have hmem : sSup (scores μ tests (p.val - q.val) h₂) / lpNorm (p.val - q.val) ∞ μ ∈
        ratios μ tests m h₂ :=
      Set.mem_insert_of_mem 1 ⟨p, hp, q, hq, hpos, rfl⟩
    have hle' : sSup (scores μ tests (p.val - q.val) h₂) / lpNorm (p.val - q.val) ∞ μ ≤
        sSup (scores μ tests (p.val - q.val) h₁) / lpNorm (p.val - q.val) ∞ μ :=
      div_le_div_of_nonneg_right
        (sSup_scores_anti μ tests (p.prop.1.sub q.prop.1) hh₁ hle) hpos.le
    exact (csInf_le (ratios_bddBelow μ tests m hh₂) hmem).trans hle'

private lemma kappa_ratio {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    (h₁ / h₂) * kappa μ tests m h₁ ≤ kappa μ tests m h₂ := by
  have hh₂ : 0 < h₂ := lt_of_lt_of_le hh₁ hle
  refine le_csInf (ratios_nonempty μ tests m h₂) ?_
  rintro r (rfl | ⟨p, hp, q, hq, hpos, rfl⟩)
  · have hr : h₁ / h₂ ≤ 1 := (div_le_one hh₂).mpr hle
    have hk1 : kappa μ tests m h₁ ≤ 1 := kappa_le_one μ tests m hh₁
    have hk0 : 0 ≤ kappa μ tests m h₁ := kappa_nonneg μ tests m hh₁
    nlinarith
  · have hmem : sSup (scores μ tests (p.val - q.val) h₁) / lpNorm (p.val - q.val) ∞ μ ∈
        ratios μ tests m h₁ :=
      Set.mem_insert_of_mem 1 ⟨p, hp, q, hq, hpos, rfl⟩
    have hle1 : kappa μ tests m h₁ ≤
        sSup (scores μ tests (p.val - q.val) h₁) / lpNorm (p.val - q.val) ∞ μ :=
      csInf_le (ratios_bddBelow μ tests m hh₁) hmem
    have hle2 := mul_le_mul_of_nonneg_left hle1 (div_nonneg hh₁.le hh₂.le)
    have hle3 : (h₁ / h₂) * (sSup (scores μ tests (p.val - q.val) h₁) / lpNorm (p.val - q.val) ∞ μ) ≤
        sSup (scores μ tests (p.val - q.val) h₂) / lpNorm (p.val - q.val) ∞ μ := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (sSup_scores_ratio μ tests (p.prop.1.sub q.prop.1) hh₁ hle) hpos.le
    exact hle2.trans hle3

end OMA.S_arxiv_2506_20239

open MeasureTheory Set OMA.S_arxiv_2506_20239 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m _
  dsimp only
  have hbound : ∀ h₁ > 0, ∀ h₂ > 0,
      |kappa μ tests m h₁ - kappa μ tests m h₂| ≤
        |1 - min h₁ h₂ / max h₁ h₂| * kappa μ tests m (min h₁ h₂) := by
    intro h₁ hh₁ h₂ hh₂
    have hmin_pos : 0 < min h₁ h₂ := lt_min hh₁ hh₂
    have hmax_pos : 0 < max h₁ h₂ := lt_max_of_lt_left hh₁
    have hmin_le : min h₁ h₂ ≤ max h₁ h₂ := min_le_max
    have h1sub : 0 ≤ 1 - min h₁ h₂ / max h₁ h₂ := by
      rw [sub_nonneg, div_le_one hmax_pos]
      exact hmin_le
    rw [abs_of_nonneg h1sub]
    have hrat := kappa_ratio μ tests m hmin_pos hmin_le
    have hanti := kappa_anti μ tests m hmin_pos hmin_le
    rcases le_total h₁ h₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hrat hanti ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hanti)]
      linarith
    · rw [min_eq_right hle, max_eq_left hle] at hrat hanti ⊢
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hanti)]
      linarith
  refine ⟨?_, ?_, ?_, hbound⟩
  · intro h₁ hh₁ h₂ hh₂ hle
    exact kappa_anti μ tests m hh₁ hle
  · intro h₀ hh₀ hk₀ h hh
    rcases le_total h h₀ with hle | hle
    · exact lt_of_lt_of_le hk₀ (kappa_anti μ tests m hh hle)
    · exact lt_of_lt_of_le (mul_pos (div_pos hh₀ hh) hk₀) (kappa_ratio μ tests m hh₀ hle)
  · rw [Metric.continuousOn_iff]
    intro h₀ hh₀ ε hε
    refine ⟨ε * h₀, mul_pos hε hh₀, fun h hh hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hmin_pos : 0 < min h h₀ := lt_min hh hh₀
    have hmax_pos : 0 < max h h₀ := lt_max_of_lt_right hh₀
    have h1 := hbound h hh h₀ hh₀
    have hk1 : kappa μ tests m (min h h₀) ≤ 1 := kappa_le_one μ tests m hmin_pos
    have h1sub : 0 ≤ 1 - min h h₀ / max h h₀ := by
      rw [sub_nonneg, div_le_one hmax_pos]
      exact min_le_max
    rw [abs_of_nonneg h1sub] at h1
    have h2 : (1 - min h h₀ / max h h₀) * kappa μ tests m (min h h₀) ≤
        |h - h₀| / h₀ := by
      have h3 : 1 - min h h₀ / max h h₀ = |h - h₀| / max h h₀ := by
        rw [one_sub_div hmax_pos.ne']
        congr 1
        rcases le_total h h₀ with hle | hle
        · rw [max_eq_right hle, min_eq_left hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      have h4 : |h - h₀| / max h h₀ ≤ |h - h₀| / h₀ :=
        div_le_div_of_nonneg_left (abs_nonneg _) hh₀ (le_max_right h h₀)
      calc
        (1 - min h h₀ / max h h₀) * kappa μ tests m (min h h₀)
          ≤ (1 - min h h₀ / max h h₀) * 1 := mul_le_mul_of_nonneg_left hk1 h1sub
        _ = |h - h₀| / max h h₀ := by rw [mul_one, h3]
        _ ≤ |h - h₀| / h₀ := h4
    have h5 : |h - h₀| / h₀ < ε := (div_lt_iff₀ hh₀).mpr hdist
    exact lt_of_le_of_lt (h1.trans h2) h5
