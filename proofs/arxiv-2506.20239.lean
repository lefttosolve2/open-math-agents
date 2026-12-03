import OMAStatements.S_arxiv_2506_20239

namespace OMA.X_arxiv_2506_20239

open MeasureTheory Set OMA.S_arxiv_2506_20239
open scoped ENNReal

lemma fraction_compare {a b h₁ h₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁pos : 0 < h₁) (hle : h₁ ≤ h₂) :
    h₁ / h₂ * (a / (b + h₁)) ≤ a / (b + h₂) ∧ a / (b + h₂) ≤ a / (b + h₁) := by
  have h₂pos := h₁pos.trans_le hle
  have hden : h₁ / h₂ * (b + h₂) ≤ b + h₁ := by
    rw [mul_add, div_mul_cancel₀ h₁ h₂pos.ne']
    have hh : h₁ / h₂ ≤ 1 := (div_le_one h₂pos).mpr hle
    exact add_le_add_left (mul_le_of_le_one_left hb hh) _
  constructor
  · apply (le_div_iff₀ (add_pos_of_nonneg_of_pos hb h₂pos)).mpr
    calc
      h₁ / h₂ * (a / (b + h₁)) * (b + h₂) = (a / (b + h₁)) * (h₁ / h₂ * (b + h₂)) := by ring
      _ ≤ a / (b + h₁) * (b + h₁) := mul_le_mul_of_nonneg_left hden (by positivity)
      _ = a := div_mul_cancel₀ _ (by positivity)
  · exact div_le_div_of_nonneg_left ha (by positivity) (add_le_add_right hle b)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {tests : Set (Set α)}

lemma scores_nonempty (f : α → ℝ) (h : ℝ) : (scores μ tests f h).Nonempty :=
  ⟨0, mem_insert _ _⟩

lemma score_bound {f : α → ℝ} (hf : MemLp f ∞ μ) {h : ℝ} (hh : 0 < h)
    {r : ℝ} (hr : r ∈ scores μ tests f h) : r ≤ lpNorm f ∞ μ := by
  rcases mem_insert_iff.mp hr with rfl | ⟨C, _, hC, rfl⟩
  · exact lpNorm_nonneg
  · have hm : 0 ≤ μ.real C := measureReal_nonneg
    have hi := norm_setIntegral_le_of_norm_le_const_ae' hC
      ((ae_le_lpNorm_exponent_top hf).mono (fun _ hx _ => hx))
    apply (div_le_iff₀ (add_pos_of_nonneg_of_pos hm hh)).mpr
    exact hi.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh.le) lpNorm_nonneg)

lemma score_bdd {f : α → ℝ} (hf : MemLp f ∞ μ) {h : ℝ} (hh : 0 < h) :
    BddAbove (scores μ tests f h) :=
  ⟨lpNorm f ∞ μ, fun _ hr => score_bound hf hh hr⟩

lemma sup_nonneg {f : α → ℝ} (hf : MemLp f ∞ μ) {h : ℝ} (hh : 0 < h) :
    0 ≤ sSup (scores μ tests f h) :=
  le_csSup (score_bdd hf hh) (mem_insert _ _)

lemma sup_compare {f : α → ℝ} (hf : MemLp f ∞ μ) {h₁ h₂ : ℝ}
    (hh : 0 < h₁) (hle : h₁ ≤ h₂) :
    h₁ / h₂ * sSup (scores μ tests f h₁) ≤ sSup (scores μ tests f h₂) ∧
      sSup (scores μ tests f h₂) ≤ sSup (scores μ tests f h₁) := by
  have hh₂ := hh.trans_le hle
  constructor
  · have ht : 0 < h₁ / h₂ := by positivity
    apply (le_div_iff₀' ht).mp
    apply csSup_le (scores_nonempty f h₁)
    intro r hr
    apply (le_div_iff₀' ht).mpr
    rcases mem_insert_iff.mp hr with rfl | ⟨C, hC, hfin, rfl⟩
    · rw [mul_zero]
      exact sup_nonneg hf hh₂
    · apply le_csSup_of_le (score_bdd hf hh₂) (mem_insert_of_mem _ ⟨C, hC, hfin, rfl⟩)
      exact (fraction_compare (norm_nonneg _) measureReal_nonneg hh hle).1
  · apply csSup_le (scores_nonempty f h₂)
    intro r hr
    rcases mem_insert_iff.mp hr with rfl | ⟨C, hC, hfin, rfl⟩
    · exact sup_nonneg hf hh
    · apply le_csSup_of_le (score_bdd hf hh) (mem_insert_of_mem _ ⟨C, hC, hfin, rfl⟩)
      exact (fraction_compare (norm_nonneg _) measureReal_nonneg hh hle).2

lemma ratio_bounds {m : Set (ModelFunction μ)} {h : ℝ} (hh : 0 < h)
    {r : ℝ} (hr : r ∈ ratios μ tests m h) : 0 ≤ r ∧ r ≤ 1 := by
  rcases mem_insert_iff.mp hr with rfl | ⟨p, _, q, _, hd, rfl⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have hf := p.property.2.sub q.property.2
    exact ⟨div_nonneg (sup_nonneg hf hh) hd.le,
      (div_le_one hd).mpr (csSup_le (scores_nonempty _ _) fun _ hr => score_bound hf hh hr)⟩

lemma ratio_nonempty (m : Set (ModelFunction μ)) (h : ℝ) : (ratios μ tests m h).Nonempty :=
  ⟨1, mem_insert _ _⟩

lemma ratio_bdd {m : Set (ModelFunction μ)} {h : ℝ} (hh : 0 < h) :
    BddBelow (ratios μ tests m h) :=
  ⟨0, fun _ hr => (ratio_bounds hh hr).1⟩

lemma kappa_bounds {m : Set (ModelFunction μ)} {h : ℝ} (hh : 0 < h) :
    0 ≤ kappa μ tests m h ∧ kappa μ tests m h ≤ 1 := by
  exact ⟨le_csInf (ratio_nonempty m h) fun _ hr => (ratio_bounds hh hr).1,
    csInf_le (ratio_bdd hh) (mem_insert _ _)⟩

lemma ratio_compare {p q : ModelFunction μ} {h₁ h₂ : ℝ}
    (hh : 0 < h₁) (hle : h₁ ≤ h₂) :
    let f := p.val - q.val
    h₁ / h₂ * (sSup (scores μ tests f h₁) / lpNorm f ∞ μ) ≤
      sSup (scores μ tests f h₂) / lpNorm f ∞ μ ∧
    sSup (scores μ tests f h₂) / lpNorm f ∞ μ ≤
      sSup (scores μ tests f h₁) / lpNorm f ∞ μ := by
  dsimp
  have hs := sup_compare (μ := μ) (tests := tests) (p.property.2.sub q.property.2) hh hle
  exact ⟨by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hs.1 lpNorm_nonneg,
    div_le_div_of_nonneg_right hs.2 lpNorm_nonneg⟩

lemma kappa_compare {m : Set (ModelFunction μ)} {h₁ h₂ : ℝ}
    (hh : 0 < h₁) (hle : h₁ ≤ h₂) :
    h₁ / h₂ * kappa μ tests m h₁ ≤ kappa μ tests m h₂ ∧
      kappa μ tests m h₂ ≤ kappa μ tests m h₁ := by
  have hh₂ := hh.trans_le hle
  have ht : 0 ≤ h₁ / h₂ := by positivity
  constructor
  · apply le_csInf (ratio_nonempty m h₂)
    intro r hr
    rcases mem_insert_iff.mp hr with rfl | ⟨p, hp, q, hq, hd, rfl⟩
    · have hle₁ := (kappa_bounds (tests := tests) (m := m) hh).2
      exact (mul_le_mul_of_nonneg_left hle₁ ht).trans (by simpa using (div_le_one hh₂).mpr hle)
    · refine (mul_le_mul_of_nonneg_left (csInf_le (ratio_bdd hh) ?_) ht).trans
        (ratio_compare (p := p) (q := q) (tests := tests) hh hle).1
      exact mem_insert_of_mem _ ⟨p, hp, q, hq, hd, rfl⟩
  · apply le_csInf (ratio_nonempty m h₁)
    intro r hr
    rcases mem_insert_iff.mp hr with rfl | ⟨p, hp, q, hq, hd, rfl⟩
    · exact (kappa_bounds hh₂).2
    · refine (csInf_le (ratio_bdd hh₂) ?_).trans
        (ratio_compare (p := p) (q := q) (tests := tests) hh hle).2
      exact mem_insert_of_mem _ ⟨p, hp, q, hq, hd, rfl⟩

lemma kappa_modulus {m : Set (ModelFunction μ)} {h₁ h₂ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) :
    |kappa μ tests m h₁ - kappa μ tests m h₂| ≤
      |1 - min h₁ h₂ / max h₁ h₂| * kappa μ tests m (min h₁ h₂) := by
  have ordered {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      |kappa μ tests m a - kappa μ tests m b| ≤
        (1 - a / b) * kappa μ tests m a := by
    obtain ⟨hl, hu⟩ := kappa_compare (tests := tests) (m := m) ha hab
    rw [abs_of_nonneg (sub_nonneg.mpr hu), sub_mul, one_mul]
    exact sub_le_sub_left hl _
  rcases le_total h₁ h₂ with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hh₂).mpr h))]
    exact ordered hh₁ h
  · rw [min_eq_right h, max_eq_left h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hh₁).mpr h))]
    exact ordered hh₂ h

lemma kappa_continuous (m : Set (ModelFunction μ)) :
    ContinuousOn (kappa μ tests m) (Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  change 0 < b at hb
  refine ⟨ε * b, by positivity, fun a ha hdist => ?_⟩
  change 0 < a at ha
  rw [Real.dist_eq] at hdist ⊢
  have hmax : 0 < max a b := hb.trans_le (le_max_right _ _)
  have hmin : 0 < min a b := lt_min ha hb
  have hratio : |1 - min a b / max a b| = |a - b| / max a b := by
    rw [← div_self hmax.ne', ← sub_div, abs_div, abs_of_pos hmax, max_sub_min_eq_abs, abs_abs, abs_sub_comm b a]
  calc
    |kappa μ tests m a - kappa μ tests m b| ≤
        |1 - min a b / max a b| * kappa μ tests m (min a b) := kappa_modulus ha hb
    _ ≤ |1 - min a b / max a b| := mul_le_of_le_one_right (abs_nonneg _) (kappa_bounds hmin).2
    _ = |a - b| / max a b := hratio
    _ ≤ |a - b| / b := div_le_div_of_nonneg_left (abs_nonneg _) hb (le_max_right _ _)
    _ < ε := (div_lt_iff₀ hb).mpr hdist

end OMA.X_arxiv_2506_20239

open MeasureTheory Set OMA.S_arxiv_2506_20239 OMA.X_arxiv_2506_20239

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m _
  refine ⟨fun _ ha _ _ hab => (kappa_compare (mem_Ioi.mp ha) hab).2, ?_,
    kappa_continuous m, fun _ h₁ _ h₂ => kappa_modulus h₁ h₂⟩
  intro h₀ h₀pos hk h hpos
  rcases le_total h₀ h with hle | hle
  · exact (mul_pos (div_pos h₀pos hpos) hk).trans_le (kappa_compare h₀pos hle).1
  · exact hk.trans_le (kappa_compare hpos hle).2
