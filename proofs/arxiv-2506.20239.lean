import OMAStatements.S_arxiv_2506_20239
import Mathlib

open MeasureTheory Set OMA.S_arxiv_2506_20239
open scoped ENNReal

/- Formalization of Guillaume Maillard, arXiv:2506.20239, Lemma 1 and (14). -/
namespace BandwidthProof

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {tests : Set (Set α)}
  {m : Set (ModelFunction μ)} {f : α → ℝ}

private theorem score_bdd (hf : MemLp f ∞ μ) {h : ℝ} (hh : 0 < h) :
    BddAbove (scores μ tests f h) := by
  refine ⟨lpNorm f ∞ μ, ?_⟩
  rintro r (rfl | ⟨C, _, hC, rfl⟩)
  · exact lpNorm_nonneg
  · have hu : 0 ≤ μ.real C := ENNReal.toReal_nonneg
    apply (div_le_iff₀ (by positivity : 0 < μ.real C + h)).2
    have bound := norm_setIntegral_le_of_norm_le_const_ae hC
      (ae_restrict_of_ae (ae_le_lpNorm_exponent_top hf))
    exact bound.trans (mul_le_mul_of_nonneg_left (by linarith) lpNorm_nonneg)

private theorem score_nonneg (hf : MemLp f ∞ μ) {h : ℝ} (hh : 0 < h) :
    0 ≤ sSup (scores μ tests f h) :=
  le_csSup (score_bdd hf hh) (Or.inl rfl)

private theorem compare_scores (hf : MemLp f ∞ μ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    sSup (scores μ tests f b) ≤ sSup (scores μ tests f a) ∧
    sSup (scores μ tests f a) * a ≤ sSup (scores μ tests f b) * b := by
  have hb := ha.trans_le hab
  constructor
  · refine csSup_le (s := scores μ tests f b) ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨C, hCt, hC, rfl⟩)
    · exact score_nonneg hf ha
    · have hu : 0 ≤ μ.real C := ENNReal.toReal_nonneg
      exact (div_le_div_of_nonneg_left (norm_nonneg (∫ x in C, f x ∂μ))
        (show 0 < μ.real C + a by positivity) (show μ.real C + a ≤ μ.real C + b by linarith)).trans
        (le_csSup (score_bdd hf ha) (Or.inr ⟨C, hCt, hC, rfl⟩))
  · apply (le_div_iff₀ ha).mp
    refine csSup_le (s := scores μ tests f a) ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨C, hCt, hC, rfl⟩)
    · exact div_nonneg (mul_nonneg (score_nonneg hf hb) hb.le) ha.le
    · apply (le_div_iff₀ ha).2
      let v := ‖∫ x in C, f x ∂μ‖
      have hu : 0 ≤ μ.real C := ENNReal.toReal_nonneg
      have hr : a / (μ.real C + a) ≤ b / (μ.real C + b) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_nonneg hu (sub_nonneg.mpr hab)]
      calc
        _ = v * (a / (μ.real C + a)) := by dsimp [v]; ring
        _ ≤ v * (b / (μ.real C + b)) := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
        _ = v / (μ.real C + b) * b := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_csSup (score_bdd hf hb) (Or.inr ⟨C, hCt, hC, rfl⟩)) hb.le

private theorem ratio_nonneg {h : ℝ} (hh : 0 < h) {r : ℝ} (hr : r ∈ ratios μ tests m h) :
    0 ≤ r := by
  rcases hr with rfl | ⟨p, _, q, _, hdist, rfl⟩
  · norm_num
  · exact div_nonneg (score_nonneg (p.property.2.sub q.property.2) hh) hdist.le

private theorem kappa_bounds {h : ℝ} (hh : 0 < h) :
    0 ≤ kappa μ tests m h ∧ kappa μ tests m h ≤ 1 := by
  have h1 : (1 : ℝ) ∈ ratios μ tests m h := Or.inl rfl
  exact ⟨le_csInf ⟨1, h1⟩ (fun _ => ratio_nonneg hh),
    csInf_le ⟨0, fun _ => ratio_nonneg hh⟩ h1⟩

private theorem compare_kappa {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    kappa μ tests m b ≤ kappa μ tests m a ∧
    kappa μ tests m a * a ≤ kappa μ tests m b * b := by
  have hb := ha.trans_le hab
  have byPair {h : ℝ} (hh : 0 < h) (p : ModelFunction μ) (hp : p ∈ m)
      (q : ModelFunction μ) (hq : q ∈ m) (hd : 0 < lpNorm (p.val - q.val) ∞ μ) :
      kappa μ tests m h ≤ sSup (scores μ tests (p.val - q.val) h) / lpNorm (p.val - q.val) ∞ μ :=
    csInf_le ⟨0, fun _ => ratio_nonneg hh⟩ (Or.inr ⟨p, hp, q, hq, hd, rfl⟩)
  constructor
  · refine le_csInf (s := ratios μ tests m a) ⟨1, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨p, hp, q, hq, hd, rfl⟩)
    · exact (kappa_bounds hb).2
    · exact (byPair hb p hp q hq hd).trans (div_le_div_of_nonneg_right
        (compare_scores (p.property.2.sub q.property.2) ha hab).1 hd.le)
  · apply (div_le_iff₀ hb).mp
    refine le_csInf (s := ratios μ tests m b) ⟨1, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨p, hp, q, hq, hd, rfl⟩)
    · apply (div_le_iff₀ hb).2
      simpa using (mul_le_mul_of_nonneg_right (kappa_bounds (μ := μ) (tests := tests) (m := m) ha).2 ha.le).trans
        (show 1 * a ≤ 1 * b by simpa using hab)
    · apply (div_le_iff₀ hb).2
      refine (mul_le_mul_of_nonneg_right (byPair ha p hp q hq hd) ha.le).trans ?_
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (compare_scores (p.property.2.sub q.property.2) ha hab).2 hd.le

end BandwidthProof

open BandwidthProof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m _
  let κ := kappa μ tests m
  have cmp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      κ b ≤ κ a ∧ κ a * a ≤ κ b * b := compare_kappa ha hab
  have ordered {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      |κ a - κ b| ≤ |1 - a / b| * κ a := by
    have hb := ha.trans_le hab
    obtain ⟨hmono, hscale⟩ := cmp ha hab
    have hratio : a / b * κ a ≤ κ b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb]
      simpa [mul_comm] using hscale
    rw [abs_of_nonneg (sub_nonneg.mpr hmono),
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hb).2 hab))]
    linarith
  have modulus (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 < b) :
      |κ a - κ b| ≤ |1 - min a b / max a b| * κ (min a b) := by
    rcases le_total a b with h | h
    · simpa [min_eq_left h, max_eq_right h] using ordered ha h
    · rw [abs_sub_comm]
      simpa [min_eq_right h, max_eq_left h] using ordered hb h
  refine ⟨fun a ha b _ hab => (cmp ha hab).1, ?_, ?_, modulus⟩
  · intro a ha hpos b hb
    rcases le_total b a with h | h
    · exact hpos.trans_le (cmp hb h).1
    · have hprod := (mul_pos hpos ha).trans_le (cmp ha h).2
      exact pos_of_mul_pos_left hprod hb.le
  · intro x hx
    change 0 < x at hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    refine ⟨ε * x, mul_pos hε hx, ?_⟩
    intro y hy hxy
    change 0 < y at hy
    simp only [Real.dist_eq] at hxy ⊢
    have hmax : 0 < max y x := hx.trans_le (le_max_right _ _)
    have diff : 1 - min y x / max y x = |y - x| / max y x := by
      rw [← max_sub_min_eq_abs', sub_div, div_self hmax.ne']
    calc
      _ ≤ _ := modulus y hy x hx
      _ ≤ |1 - min y x / max y x| * 1 :=
        mul_le_mul_of_nonneg_left (kappa_bounds (lt_min hy hx)).2 (abs_nonneg _)
      _ = |y-x| / max y x := by rw [mul_one, diff, abs_of_nonneg (div_nonneg (abs_nonneg _) hmax.le)]
      _ < ε := (div_lt_iff₀ hmax).2 (hxy.trans_le (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le))
