import OMAStatements.S_arxiv_1901_04855
import Mathlib

namespace OMA.S_arxiv_1901_04855

private lemma iteratedDeriv_bdd_of_smooth_compact {f : ℝ → ℝ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (j : ℕ) :
    ∃ B : ℝ, ∀ x : ℝ, |iteratedDeriv j f x| ≤ B := by
  have hcomp : HasCompactSupport (iteratedDeriv j f) := by
    induction j with
    | zero => simpa [iteratedDeriv_zero] using hc
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  have hcont : Continuous (iteratedDeriv j f) :=
    (hs.of_le (by exact_mod_cast le_top)).continuous_iteratedDeriv j le_rfl
  obtain ⟨B, hB⟩ := hcomp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport (iteratedDeriv j f)
  · exact le_trans (by simpa [Real.norm_eq_abs] using hB x hx) (le_max_left B 0)
  · have hz : iteratedDeriv j f x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hz, abs_zero]
    exact le_max_right B 0

private lemma bump_props (rIn rOut : ℝ) (hIn : 0 < rIn) (hOut : rIn < rOut) :
    let f : ContDiffBump ((1 : ℝ) / 2) := ⟨rIn, rOut, hIn, hOut⟩
    (∀ n : ℕ, ContDiff ℝ n f) ∧ HasCompactSupport f ∧
    (∀ j : ℕ, ∃ B : ℝ, ∀ x, |iteratedDeriv j f x| ≤ B) ∧
    (∀ x, (Set.Icc (1 / 2 - rIn) (1 / 2 + rIn)).indicator (fun _ => (1 : ℝ)) x ≤ f x) ∧
    (∀ x, f x ≤ (Set.Icc (1 / 2 - rOut) (1 / 2 + rOut)).indicator (fun _ => (1 : ℝ)) x) := by
  intro f
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) f := f.contDiff
  refine ⟨fun n => hsmooth.of_le (by exact_mod_cast le_top), f.hasCompactSupport,
    fun j => iteratedDeriv_bdd_of_smooth_compact hsmooth f.hasCompactSupport j, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Set.Icc (1 / 2 - rIn) (1 / 2 + rIn)
    · rw [Set.indicator_of_mem hx]
      have hball : x ∈ Metric.closedBall ((1 : ℝ) / 2) f.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [f.one_of_mem_closedBall hball]
    · rw [Set.indicator_of_notMem hx]
      exact f.nonneg
  · intro x
    by_cases hx : x ∈ Set.Icc (1 / 2 - rOut) (1 / 2 + rOut)
    · rw [Set.indicator_of_mem hx]
      exact f.le_one
    · rw [Set.indicator_of_notMem hx]
      have hnot : x ∉ Function.support f := by
        rw [f.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt]
        intro h
        apply hx
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Function.notMem_support.mp hnot]

private theorem w_main : ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ fp fm : ℝ → ℝ,
      (∀ n : ℕ, ContDiff ℝ n fp) ∧ (∀ n : ℕ, ContDiff ℝ n fm) ∧
      HasCompactSupport fp ∧ HasCompactSupport fm ∧
      (∀ j : ℕ, ∃ B : ℝ, ∀ x, |iteratedDeriv j fp x| ≤ B) ∧
      (∀ j : ℕ, ∃ B : ℝ, ∀ x, |iteratedDeriv j fm x| ≤ B) ∧
      ∀ x : ℝ,
        (Set.Icc δ (1 - δ)).indicator (fun _ => (1 : ℝ)) x ≤ fm x ∧
        fm x ≤ (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ∧
        (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ≤ fp x ∧
        fp x ≤ (Set.Icc (-δ) (1 + δ)).indicator (fun _ => (1 : ℝ)) x := by
  intro δ hδ0 hδ1
  let fp_bump : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 2, 1 / 2 + δ, by norm_num, by linarith⟩
  have hfp := bump_props (1 / 2) (1 / 2 + δ) (by norm_num) (by linarith)
  have hI0 : Set.Icc ((1 : ℝ) / 2 - 1 / 2) (1 / 2 + 1 / 2) = Set.Icc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hI1 : Set.Icc ((1 : ℝ) / 2 - (1 / 2 + δ)) (1 / 2 + (1 / 2 + δ)) = Set.Icc (-δ) (1 + δ) := by
    ext x; simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rcases lt_trichotomy δ (1 / 2 : ℝ) with hlt | heq | hgt
  · let fm_bump : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 2 - δ, 1 / 2, by linarith, by linarith⟩
    have hfm := bump_props (1 / 2 - δ) (1 / 2) (by linarith) (by linarith)
    have hIm : Set.Icc ((1 : ℝ) / 2 - (1 / 2 - δ)) (1 / 2 + (1 / 2 - δ)) = Set.Icc δ (1 - δ) := by
      ext x; simp only [Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    refine ⟨fp_bump, fm_bump, hfp.1, hfm.1, hfp.2.1, hfm.2.1, hfp.2.2.1, hfm.2.2.1, fun x => ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hIm]; exact hfm.2.2.2.1 x
    · rw [← hI0]; exact hfm.2.2.2.2 x
    · rw [← hI0]; exact hfp.2.2.2.1 x
    · rw [← hI1]; exact hfp.2.2.2.2 x
  · subst heq
    let fm_bump : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    have hfm := bump_props (1 / 4) (1 / 2) (by norm_num) (by norm_num)
    refine ⟨fp_bump, fm_bump, hfp.1, hfm.1, hfp.2.1, hfm.2.1, hfp.2.2.1, hfm.2.2.1, fun x => ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine le_trans ?_ (hfm.2.2.2.1 x)
      apply Set.indicator_le_indicator_of_subset _ (fun _ => zero_le_one)
      intro y hy
      simp only [Set.mem_Icc] at hy ⊢
      constructor <;> linarith
    · rw [← hI0]; exact hfm.2.2.2.2 x
    · rw [← hI0]; exact hfp.2.2.2.1 x
    · rw [← hI1]; exact hfp.2.2.2.2 x
  · refine ⟨fp_bump, fun _ => 0, hfp.1, fun _ => contDiff_const, hfp.2.1, HasCompactSupport.zero,
      hfp.2.2.1, fun j => ⟨0, fun x => by simp⟩, fun x => ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hempty : Set.Icc δ (1 - δ) = ∅ := Set.Icc_eq_empty (by linarith)
      simp [hempty]
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · rw [← hI0]; exact hfp.2.2.2.1 x
    · rw [← hI1]; exact hfp.2.2.2.2 x

end OMA.S_arxiv_1901_04855

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855.main := OMA.S_arxiv_1901_04855.w_main
