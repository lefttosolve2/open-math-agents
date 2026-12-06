import OMAStatements.S_arxiv_2506_20239

/-!
# Proof of arxiv-2506.20239

Proves Lemma 1 and equation (14) of Maillard: for any `σ`-finite measure `μ`,
measurable test family `tests`, and model set `m`, the bandwidth approximation constant
`κ(h)` on `(0, ∞)` is antitone, globally positive whenever positive at some `h₀ > 0`,
continuous on `(0, ∞)`, and satisfies `|κ h₁ - κ h₂| ≤ |1 - min h₁ h₂ / max h₁ h₂| * κ (min h₁ h₂)`.

For each finite-measure test set `C` and integrable difference `f = p - q`, the score
`‖∫ x in C, f x ∂μ‖ / (μ.real C + h)` is nonnegative, uniformly bounded by `(∫ x, ‖f x‖ ∂μ) / h`,
antitone in `h`, and satisfies `c / (m + h₁) ≤ (h₂ / h₁) * (c / (m + h₂))` for `0 < h₁ ≤ h₂`.
Passing through `sSup` and `sInf` (together with `0 ≤ κ ≤ 1` from `0 ∈ scores` and
`1 ∈ ratios`) yields all four conclusions.
-/

namespace OMA.P_arxiv_2506_20239

open MeasureTheory Set Filter Topology
open scoped ENNReal

private lemma scores_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (h : ℝ) (hh : 0 < h) :
    ∀ r ∈ OMA.S_arxiv_2506_20239.scores μ tests f h, 0 ≤ r := by
  rintro r (rfl | ⟨C, _, _, rfl⟩)
  · exact le_rfl
  · exact div_nonneg (norm_nonneg _) (add_nonneg ENNReal.toReal_nonneg hh.le)

private lemma scores_bddAbove {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (hf : Integrable f μ) (h : ℝ) (hh : 0 < h) :
    BddAbove (OMA.S_arxiv_2506_20239.scores μ tests f h) := by
  refine ⟨max 0 ((∫ x, ‖f x‖ ∂μ) / h), ?_⟩
  rintro r (rfl | ⟨C, _, _, rfl⟩)
  · exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    have hnorm : ‖∫ x in C, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := by
      calc
        ‖∫ x in C, f x ∂μ‖ ≤ ∫ x in C, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖f x‖ ∂μ :=
            setIntegral_le_integral hf.norm (ae_of_all _ fun _ => norm_nonneg _)
    have hden : h ≤ μ.real C + h := le_add_of_nonneg_left ENNReal.toReal_nonneg
    calc
      ‖∫ x in C, f x ∂μ‖ / (μ.real C + h)
          ≤ (∫ x, ‖f x‖ ∂μ) / (μ.real C + h) :=
            div_le_div_of_nonneg_right hnorm (add_nonneg ENNReal.toReal_nonneg hh.le)
      _ ≤ (∫ x, ‖f x‖ ∂μ) / h :=
            div_le_div_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _) hh hden

private lemma scores_nonempty {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (h : ℝ) :
    (OMA.S_arxiv_2506_20239.scores μ tests f h).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

private lemma sSup_scores_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (hf : Integrable f μ) (h : ℝ) (hh : 0 < h) :
    0 ≤ sSup (OMA.S_arxiv_2506_20239.scores μ tests f h) :=
  le_csSup (scores_bddAbove μ tests f hf h hh) (Set.mem_insert 0 _)

private lemma ratios_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (OMA.S_arxiv_2506_20239.ModelFunction μ))
    (h : ℝ) (hh : 0 < h) :
    ∀ r ∈ OMA.S_arxiv_2506_20239.ratios μ tests m h, 0 ≤ r := by
  rintro r (rfl | ⟨p, _, q, _, hlp, rfl⟩)
  · exact zero_le_one
  · exact div_nonneg (sSup_scores_nonneg μ tests _ (p.2.1.sub q.2.1) h hh) hlp.le

private lemma ratios_bddBelow {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (OMA.S_arxiv_2506_20239.ModelFunction μ))
    (h : ℝ) (hh : 0 < h) :
    BddBelow (OMA.S_arxiv_2506_20239.ratios μ tests m h) :=
  ⟨0, ratios_nonneg μ tests m h hh⟩

private lemma kappa_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (OMA.S_arxiv_2506_20239.ModelFunction μ))
    (h : ℝ) (hh : 0 < h) :
    0 ≤ OMA.S_arxiv_2506_20239.kappa μ tests m h :=
  le_csInf ⟨1, Set.mem_insert 1 _⟩ (ratios_nonneg μ tests m h hh)

private lemma kappa_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (OMA.S_arxiv_2506_20239.ModelFunction μ))
    (h : ℝ) (hh : 0 < h) :
    OMA.S_arxiv_2506_20239.kappa μ tests m h ≤ 1 :=
  csInf_le (ratios_bddBelow μ tests m h hh) (Set.mem_insert 1 _)

private lemma kappa_antitone_pair {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (OMA.S_arxiv_2506_20239.ModelFunction μ))
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hle : h₁ ≤ h₂) :
    OMA.S_arxiv_2506_20239.kappa μ tests m h₂ ≤ OMA.S_arxiv_2506_20239.kappa μ tests m h₁ := by
  refine le_csInf ⟨1, Set.mem_insert 1 _⟩ ?_
  rintro r (rfl | ⟨p, hp, q, hq, hlp, rfl⟩)
  · exact kappa_le_one μ tests m h₂ hh₂
  · have hmem₂ : sSup (OMA.S_arxiv_2506_20239.scores μ tests (p.val - q.val) h₂) /
        lpNorm (p.val - q.val) ∞ μ ∈ OMA.S_arxiv_2506_20239.ratios μ tests m h₂ :=
      Set.mem_insert_of_mem 1 ⟨p, hp, q, hq, hlp, rfl⟩
    refine le_trans (csInf_le (ratios_bddBelow μ tests m h₂ hh₂) hmem₂) ?_
    refine div_le_div_of_nonneg_right ?_ hlp.le
    refine csSup_le (scores_nonempty μ tests _ h₂) ?_
    rintro s (rfl | ⟨C, hC, hCfin, rfl⟩)
    · exact sSup_scores_nonneg μ tests _ (p.2.1.sub q.2.1) h₁ hh₁
    · have hmem₁ : ‖∫ x in C, (p.val - q.val) x ∂μ‖ / (μ.real C + h₁) ∈
          OMA.S_arxiv_2506_20239.scores μ tests (p.val - q.val) h₁ :=
        Set.mem_insert_of_mem 0 ⟨C, hC, hCfin, rfl⟩
      refine le_trans ?_ (le_csSup (scores_bddAbove μ tests _ (p.2.1.sub q.2.1) h₁ hh₁) hmem₁)
      exact div_le_div_of_nonneg_left (norm_nonneg _)
        (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hh₁) (by linarith)

private lemma kappa_scale_pair {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (OMA.S_arxiv_2506_20239.ModelFunction μ))
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    (h₁ / h₂) * OMA.S_arxiv_2506_20239.kappa μ tests m h₁ ≤
      OMA.S_arxiv_2506_20239.kappa μ tests m h₂ := by
  have hh₂ : 0 < h₂ := lt_of_lt_of_le hh₁ hle
  have hscale : 0 < h₁ / h₂ := div_pos hh₁ hh₂
  have hscale_le : h₁ / h₂ ≤ 1 := (div_le_one hh₂).mpr hle
  refine le_csInf ⟨1, Set.mem_insert 1 _⟩ ?_
  rintro r (rfl | ⟨p, hp, q, hq, hlp, rfl⟩)
  · exact le_trans (mul_le_of_le_one_left (kappa_nonneg μ tests m h₁ hh₁) hscale_le)
      (kappa_le_one μ tests m h₁ hh₁)
  · have hmem₁ : sSup (OMA.S_arxiv_2506_20239.scores μ tests (p.val - q.val) h₁) /
        lpNorm (p.val - q.val) ∞ μ ∈ OMA.S_arxiv_2506_20239.ratios μ tests m h₁ :=
      Set.mem_insert_of_mem 1 ⟨p, hp, q, hq, hlp, rfl⟩
    refine le_trans (mul_le_mul_of_nonneg_left
      (csInf_le (ratios_bddBelow μ tests m h₁ hh₁) hmem₁) hscale.le) ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hlp.le
    rw [← le_div_iff₀' hscale]
    refine csSup_le (scores_nonempty μ tests _ h₁) ?_
    rintro s (rfl | ⟨C, hC, hCfin, rfl⟩)
    · exact div_nonneg (sSup_scores_nonneg μ tests _ (p.2.1.sub q.2.1) h₂ hh₂) hscale.le
    · rw [le_div_iff₀' hscale]
      have hmem₂ : ‖∫ x in C, (p.val - q.val) x ∂μ‖ / (μ.real C + h₂) ∈
          OMA.S_arxiv_2506_20239.scores μ tests (p.val - q.val) h₂ :=
        Set.mem_insert_of_mem 0 ⟨C, hC, hCfin, rfl⟩
      refine le_trans ?_ (le_csSup (scores_bddAbove μ tests _ (p.2.1.sub q.2.1) h₂ hh₂) hmem₂)
      have hc : 0 ≤ ‖∫ x in C, (p.val - q.val) x ∂μ‖ := norm_nonneg _
      have hm : 0 ≤ μ.real C := ENNReal.toReal_nonneg
      have hd₁ : 0 < μ.real C + h₁ := by linarith
      have hd₂ : 0 < μ.real C + h₂ := by linarith
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hh₂ hd₁) hd₂]
      have hcm : 0 ≤ ‖∫ x in C, (p.val - q.val) x ∂μ‖ * μ.real C := mul_nonneg hc hm
      nlinarith

private lemma kappa_diff_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (OMA.S_arxiv_2506_20239.ModelFunction μ))
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    |OMA.S_arxiv_2506_20239.kappa μ tests m h₁ - OMA.S_arxiv_2506_20239.kappa μ tests m h₂| ≤
      |1 - min h₁ h₂ / max h₁ h₂| *
        OMA.S_arxiv_2506_20239.kappa μ tests m (min h₁ h₂) := by
  have hordered : ∀ a b : ℝ, 0 < a → a ≤ b →
      |OMA.S_arxiv_2506_20239.kappa μ tests m a - OMA.S_arxiv_2506_20239.kappa μ tests m b| ≤
        |1 - a / b| * OMA.S_arxiv_2506_20239.kappa μ tests m a := by
    intro a b ha hab
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have hant := kappa_antitone_pair μ tests m ha hb hab
    have hsc := kappa_scale_pair μ tests m ha hab
    have hratio_le : a / b ≤ 1 := (div_le_one hb).mpr hab
    rw [abs_of_nonneg (sub_nonneg.mpr hant), abs_of_nonneg (sub_nonneg.mpr hratio_le)]
    linarith
  rcases le_total h₁ h₂ with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    exact hordered h₁ h₂ hh₁ hle
  · rw [min_eq_right hle, max_eq_left hle, abs_sub_comm]
    exact hordered h₂ h₁ hh₂ hle

end OMA.P_arxiv_2506_20239

open OMA.S_arxiv_2506_20239 OMA.P_arxiv_2506_20239 MeasureTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m _
  dsimp only
  have hant : AntitoneOn (kappa μ tests m) (Ioi 0) := fun h₁ hh₁ h₂ hh₂ hle =>
    kappa_antitone_pair μ tests m hh₁ hh₂ hle
  have hdiff : ∀ h₁ > 0, ∀ h₂ > 0,
      |kappa μ tests m h₁ - kappa μ tests m h₂| ≤
        |1 - min h₁ h₂ / max h₁ h₂| * kappa μ tests m (min h₁ h₂) :=
    fun h₁ hh₁ h₂ hh₂ => kappa_diff_le μ tests m hh₁ hh₂
  have hpos : ∀ h₀ > 0, 0 < kappa μ tests m h₀ → ∀ h > 0, 0 < kappa μ tests m h := by
    intro h₀ hh₀ hk₀ h hh
    rcases le_or_gt h h₀ with hle | hgt
    · exact lt_of_lt_of_le hk₀ (hant hh hh₀ hle)
    · have hsc := kappa_scale_pair μ tests m hh₀ hgt.le
      exact lt_of_lt_of_le (mul_pos (div_pos hh₀ hh) hk₀) hsc
  have hcont : ContinuousOn (kappa μ tests m) (Ioi 0) := by
    rw [Metric.continuousOn_iff]
    intro h₀ hh₀ ε hε
    have hh₀_pos : 0 < h₀ := hh₀
    refine ⟨min (h₀ / 2) (ε * h₀), lt_min (by positivity) (mul_pos hε hh₀_pos), ?_⟩
    intro h hh hdist
    rw [Real.dist_eq] at hdist ⊢
    have hbd := hdiff h hh h₀ hh₀_pos
    have hk_le : kappa μ tests m (min h h₀) ≤ 1 :=
      kappa_le_one μ tests m (min h h₀) (lt_min hh hh₀_pos)
    have hmin_le_max : min h h₀ ≤ max h h₀ := min_le_max
    have hmax_pos : 0 < max h h₀ := lt_max_of_lt_right hh₀_pos
    have hmax_ge : h₀ ≤ max h h₀ := le_max_right h h₀
    have habs_ratio : |1 - min h h₀ / max h h₀| = |h - h₀| / max h h₀ := by
      have h1 : 0 ≤ 1 - min h h₀ / max h h₀ := sub_nonneg.mpr ((div_le_one hmax_pos).mpr hmin_le_max)
      rw [abs_of_nonneg h1]
      rcases le_total h h₀ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        field_simp [hh₀_pos.ne']
        ring
      · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        field_simp [(Set.mem_Ioi.mp hh).ne']
    have hquot_lt : |h - h₀| / max h h₀ < ε := by
      calc
        |h - h₀| / max h h₀ ≤ |h - h₀| / h₀ :=
            div_le_div_of_nonneg_left (abs_nonneg _) hh₀_pos hmax_ge
        _ < (ε * h₀) / h₀ :=
            div_lt_div_of_pos_right (lt_of_lt_of_le hdist (min_le_right _ _)) hh₀_pos
        _ = ε := mul_div_cancel_right₀ ε hh₀_pos.ne'
    calc
      |kappa μ tests m h - kappa μ tests m h₀|
          ≤ |1 - min h h₀ / max h h₀| * kappa μ tests m (min h h₀) := hbd
      _ ≤ |1 - min h h₀ / max h h₀| * 1 :=
            mul_le_mul_of_nonneg_left hk_le (abs_nonneg _)
      _ = |h - h₀| / max h h₀ := by rw [mul_one, habs_ratio]
      _ < ε := hquot_lt
  exact ⟨hant, hpos, hcont, hdiff⟩
