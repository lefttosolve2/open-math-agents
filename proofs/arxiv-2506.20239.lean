import OMAStatements.S_arxiv_2506_20239

open MeasureTheory Set OMA.S_arxiv_2506_20239

private lemma scores_bddAbove {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (p q : ModelFunction μ) {h : ℝ} (hh : 0 < h) :
    BddAbove (scores μ tests (p.val - q.val) h) := by
  refine ⟨lpNorm (p.val - q.val) ⊤ μ, ?_⟩
  rintro r (rfl | ⟨C, _, hC_lt, rfl⟩)
  · exact lpNorm_nonneg
  · have hf_mem : MemLp (p.val - q.val) ⊤ μ := p.2.2.sub q.2.2
    have hf_int : Integrable (p.val - q.val) μ := p.2.1.sub q.2.1
    have hae : ∀ᵐ x ∂(μ.restrict C), ‖(p.val - q.val) x‖ ≤ lpNorm (p.val - q.val) ⊤ μ :=
      ae_restrict_of_ae (ae_le_lpNorm_exponent_top hf_mem)
    have hint_norm : IntegrableOn (fun x => ‖(p.val - q.val) x‖) C μ := hf_int.norm.integrableOn
    have hint_const : IntegrableOn (fun _ => lpNorm (p.val - q.val) ⊤ μ) C μ :=
      integrableOn_const (hs := hC_lt.ne)
    have hle_int : ‖∫ x in C, (p.val - q.val) x ∂μ‖ ≤ μ.real C * lpNorm (p.val - q.val) ⊤ μ := by
      calc ‖∫ x in C, (p.val - q.val) x ∂μ‖
          ≤ ∫ x in C, ‖(p.val - q.val) x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in C, lpNorm (p.val - q.val) ⊤ μ ∂μ :=
            setIntegral_mono_ae_restrict hint_norm hint_const hae
        _ = μ.real C * lpNorm (p.val - q.val) ⊤ μ := by
            rw [setIntegral_const, smul_eq_mul]
    have hden_pos : 0 < μ.real C + h := by linarith [measureReal_nonneg (μ := μ) (s := C)]
    rw [div_le_iff₀ hden_pos]
    have hnn : 0 ≤ lpNorm (p.val - q.val) ⊤ μ := lpNorm_nonneg
    nlinarith

private lemma scores_nonempty {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (f : α → ℝ) (h : ℝ) :
    (scores μ tests f h).Nonempty := ⟨0, Set.mem_insert 0 _⟩

private lemma scores_sSup_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (p q : ModelFunction μ) {h : ℝ} (hh : 0 < h) :
    0 ≤ sSup (scores μ tests (p.val - q.val) h) :=
  le_csSup (scores_bddAbove μ tests p q hh) (Set.mem_insert 0 _)

private lemma scores_sSup_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (p q : ModelFunction μ) {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    (h₁ / h₂) * sSup (scores μ tests (p.val - q.val) h₁) ≤
        sSup (scores μ tests (p.val - q.val) h₂) ∧
      sSup (scores μ tests (p.val - q.val) h₂) ≤
        sSup (scores μ tests (p.val - q.val) h₁) := by
  have hh₂ : 0 < h₂ := lt_of_lt_of_le hh₁ hle
  have hbdd₁ := scores_bddAbove μ tests p q hh₁
  have hbdd₂ := scores_bddAbove μ tests p q hh₂
  have hnn₂ := scores_sSup_nonneg μ tests p q hh₂
  constructor
  · have hdiv : sSup (scores μ tests (p.val - q.val) h₁) ≤
        (h₂ / h₁) * sSup (scores μ tests (p.val - q.val) h₂) := by
      refine csSup_le (scores_nonempty μ tests _ h₁) ?_
      rintro r (rfl | ⟨C, hC, hC_lt, rfl⟩)
      · exact mul_nonneg (div_nonneg hh₂.le hh₁.le) hnn₂
      · have hmem₂ : ‖∫ x in C, (p.val - q.val) x ∂μ‖ / (μ.real C + h₂) ∈
            scores μ tests (p.val - q.val) h₂ :=
          Set.mem_insert_of_mem 0 ⟨C, hC, hC_lt, rfl⟩
        have hle_sup := le_csSup hbdd₂ hmem₂
        have hc_nn : 0 ≤ μ.real C := measureReal_nonneg
        have hd₁ : 0 < μ.real C + h₁ := by linarith
        have hd₂ : 0 < μ.real C + h₂ := by linarith
        have hratio : 1 / (μ.real C + h₁) ≤ (h₂ / h₁) * (1 / (μ.real C + h₂)) := by
          rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hd₁ (mul_pos hh₁ hd₂)]
          nlinarith
        calc ‖∫ x in C, (p.val - q.val) x ∂μ‖ / (μ.real C + h₁)
            = ‖∫ x in C, (p.val - q.val) x ∂μ‖ * (1 / (μ.real C + h₁)) := by ring
          _ ≤ ‖∫ x in C, (p.val - q.val) x ∂μ‖ * ((h₂ / h₁) * (1 / (μ.real C + h₂))) :=
              mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
          _ = (h₂ / h₁) * (‖∫ x in C, (p.val - q.val) x ∂μ‖ / (μ.real C + h₂)) := by ring
          _ ≤ (h₂ / h₁) * sSup (scores μ tests (p.val - q.val) h₂) :=
              mul_le_mul_of_nonneg_left hle_sup (div_nonneg hh₂.le hh₁.le)
    have hmul := mul_le_mul_of_nonneg_left hdiv (div_nonneg hh₁.le hh₂.le)
    have hcancel : (h₁ / h₂) * ((h₂ / h₁) * sSup (scores μ tests (p.val - q.val) h₂)) =
        sSup (scores μ tests (p.val - q.val) h₂) := by
      field_simp [hh₁.ne', hh₂.ne']
    rwa [hcancel] at hmul
  · refine csSup_le (scores_nonempty μ tests _ h₂) ?_
    rintro r (rfl | ⟨C, hC, hC_lt, rfl⟩)
    · exact scores_sSup_nonneg μ tests p q hh₁
    · have hmem₁ : ‖∫ x in C, (p.val - q.val) x ∂μ‖ / (μ.real C + h₁) ∈
          scores μ tests (p.val - q.val) h₁ :=
        Set.mem_insert_of_mem 0 ⟨C, hC, hC_lt, rfl⟩
      have hd₁ : 0 < μ.real C + h₁ := by linarith [measureReal_nonneg (μ := μ) (s := C)]
      have hle_div : ‖∫ x in C, (p.val - q.val) x ∂μ‖ / (μ.real C + h₂) ≤
          ‖∫ x in C, (p.val - q.val) x ∂μ‖ / (μ.real C + h₁) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hd₁ (by linarith)
      exact hle_div.trans (le_csSup hbdd₁ hmem₁)

private lemma ratios_bddBelow {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) {h : ℝ} (hh : 0 < h) :
    BddBelow (ratios μ tests m h) := by
  refine ⟨0, ?_⟩
  rintro r (rfl | ⟨p, _, q, _, hpos, rfl⟩)
  · exact zero_le_one
  · exact div_nonneg (scores_sSup_nonneg μ tests p q hh) hpos.le

private lemma kappa_mem_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ)) {h : ℝ} (hh : 0 < h) :
    0 ≤ kappa μ tests m h ∧ kappa μ tests m h ≤ 1 := by
  refine ⟨le_csInf ⟨1, Set.mem_insert 1 _⟩ ?_,
    csInf_le (ratios_bddBelow μ tests m hh) (Set.mem_insert 1 _)⟩
  rintro r (rfl | ⟨p, _, q, _, hpos, rfl⟩)
  · exact zero_le_one
  · exact div_nonneg (scores_sSup_nonneg μ tests p q hh) hpos.le

private lemma kappa_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (tests : Set (Set α)) (m : Set (ModelFunction μ))
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    (h₁ / h₂) * kappa μ tests m h₁ ≤ kappa μ tests m h₂ ∧
      kappa μ tests m h₂ ≤ kappa μ tests m h₁ := by
  have hh₂ : 0 < h₂ := lt_of_lt_of_le hh₁ hle
  have hbdd₁ := ratios_bddBelow μ tests m hh₁
  have hbdd₂ := ratios_bddBelow μ tests m hh₂
  have hmem₁ := kappa_mem_Icc μ tests m hh₁
  constructor
  · refine le_csInf ⟨1, Set.mem_insert 1 _⟩ ?_
    rintro r (rfl | ⟨p, hp, q, hq, hpos, rfl⟩)
    · have hratio_le : h₁ / h₂ ≤ 1 := (div_le_one hh₂).mpr hle
      nlinarith
    · have hmem_r₁ : sSup (scores μ tests (p.val - q.val) h₁) / lpNorm (p.val - q.val) ⊤ μ ∈
          ratios μ tests m h₁ :=
        Set.mem_insert_of_mem 1 ⟨p, hp, q, hq, hpos, rfl⟩
      have hκ_le : kappa μ tests m h₁ ≤
          sSup (scores μ tests (p.val - q.val) h₁) / lpNorm (p.val - q.val) ⊤ μ :=
        csInf_le hbdd₁ hmem_r₁
      have hsc := (scores_sSup_bounds μ tests p q hh₁ hle).1
      calc (h₁ / h₂) * kappa μ tests m h₁
          ≤ (h₁ / h₂) * (sSup (scores μ tests (p.val - q.val) h₁) / lpNorm (p.val - q.val) ⊤ μ) :=
            mul_le_mul_of_nonneg_left hκ_le (div_nonneg hh₁.le hh₂.le)
        _ = ((h₁ / h₂) * sSup (scores μ tests (p.val - q.val) h₁)) / lpNorm (p.val - q.val) ⊤ μ := by ring
        _ ≤ sSup (scores μ tests (p.val - q.val) h₂) / lpNorm (p.val - q.val) ⊤ μ :=
            div_le_div_of_nonneg_right hsc hpos.le
  · refine le_csInf ⟨1, Set.mem_insert 1 _⟩ ?_
    rintro r (rfl | ⟨p, hp, q, hq, hpos, rfl⟩)
    · exact (kappa_mem_Icc μ tests m hh₂).2
    · have hmem_r₂ : sSup (scores μ tests (p.val - q.val) h₂) / lpNorm (p.val - q.val) ⊤ μ ∈
          ratios μ tests m h₂ :=
        Set.mem_insert_of_mem 1 ⟨p, hp, q, hq, hpos, rfl⟩
      have hκ_le : kappa μ tests m h₂ ≤
          sSup (scores μ tests (p.val - q.val) h₂) / lpNorm (p.val - q.val) ⊤ μ :=
        csInf_le hbdd₂ hmem_r₂
      have hsc := (scores_sSup_bounds μ tests p q hh₁ hle).2
      exact hκ_le.trans (div_le_div_of_nonneg_right hsc hpos.le)

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m _
  dsimp only
  have hlip : ∀ h₁ > 0, ∀ h₂ > 0,
      |kappa μ tests m h₁ - kappa μ tests m h₂| ≤
        |1 - min h₁ h₂ / max h₁ h₂| * kappa μ tests m (min h₁ h₂) := by
    intro h₁ hh₁ h₂ hh₂
    have hcase : ∀ a b : ℝ, 0 < a → a ≤ b →
        |kappa μ tests m a - kappa μ tests m b| ≤ |1 - a / b| * kappa μ tests m a := by
      intro a b ha hab
      have hb : 0 < b := lt_of_lt_of_le ha hab
      have hbnd := kappa_bounds μ tests m ha hab
      have hratio_le : a / b ≤ 1 := (div_le_one hb).mpr hab
      rw [abs_of_nonneg (sub_nonneg.mpr hbnd.2), abs_of_nonneg (sub_nonneg.mpr hratio_le)]
      nlinarith
    rcases le_total h₁ h₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact hcase h₁ h₂ hh₁ hle
    · rw [min_eq_right hle, max_eq_left hle, abs_sub_comm]
      exact hcase h₂ h₁ hh₂ hle
  refine ⟨?_, ?_, ?_, hlip⟩
  · intro h₁ hh₁ h₂ hh₂ hle
    exact (kappa_bounds μ tests m hh₁ hle).2
  · intro h₀ hh₀ hκ₀ h hh
    rcases le_total h h₀ with hle | hle
    · exact lt_of_lt_of_le hκ₀ (kappa_bounds μ tests m hh hle).2
    · have hbnd := (kappa_bounds μ tests m hh₀ hle).1
      have hpos : 0 < (h₀ / h) * kappa μ tests m h₀ := mul_pos (div_pos hh₀ hh) hκ₀
      exact lt_of_lt_of_le hpos hbnd
  · rw [Metric.continuousOn_iff]
    intro h₀ hh₀ ε hε
    have hh₀_pos : 0 < h₀ := hh₀
    refine ⟨ε * h₀, mul_pos hε hh₀_pos, fun h hh hdist => ?_⟩
    have hh_pos : 0 < h := hh
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hlip h hh_pos h₀ hh₀_pos
    have hκ_le1 : kappa μ tests m (min h h₀) ≤ 1 :=
      (kappa_mem_Icc μ tests m (lt_min hh_pos hh₀_pos)).2
    have hmax_pos : 0 < max h h₀ := lt_of_lt_of_le hh₀_pos (le_max_right h h₀)
    have hmax_ge : h₀ ≤ max h h₀ := le_max_right h h₀
    have hmin_le : min h h₀ ≤ max h h₀ := le_trans (min_le_left h h₀) (le_max_left h h₀)
    have hdiff_eq : |1 - min h h₀ / max h h₀| = |h - h₀| / max h h₀ := by
      have hsub : 1 - min h h₀ / max h h₀ = (max h h₀ - min h h₀) / max h h₀ := by
        field_simp [hmax_pos.ne']
      rw [hsub, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hmin_le) hmax_pos.le)]
      rcases le_total h h₀ with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hle_div : |h - h₀| / max h h₀ ≤ |h - h₀| / h₀ :=
      div_le_div_of_nonneg_left (abs_nonneg _) hh₀_pos hmax_ge
    have hlt_eps : |h - h₀| / h₀ < ε := (div_lt_iff₀ hh₀_pos).mpr hdist
    calc |kappa μ tests m h - kappa μ tests m h₀|
        ≤ |1 - min h h₀ / max h h₀| * kappa μ tests m (min h h₀) := h1
      _ ≤ |1 - min h h₀ / max h h₀| * 1 :=
          mul_le_mul_of_nonneg_left hκ_le1 (abs_nonneg _)
      _ = |h - h₀| / max h h₀ := by rw [mul_one, hdiff_eq]
      _ ≤ |h - h₀| / h₀ := hle_div
      _ < ε := hlt_eps
