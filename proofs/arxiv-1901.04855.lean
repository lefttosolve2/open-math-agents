import OMAStatements.S_arxiv_1901_04855
import Mathlib

open OMA.S_arxiv_1901_04855

namespace OMA.P_arxiv_1901_04855

open Set Metric

lemma bdd_iter (f : ℝ → ℝ) (hf : ∀ n : ℕ, ContDiff ℝ n f) (hc : HasCompactSupport f) (j : ℕ) :
    ∃ B : ℝ, ∀ x, |iteratedDeriv j f x| ≤ B := by
  have hs : HasCompactSupport (iteratedDeriv j f) := by
    induction j with
    | zero => simpa using hc
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hcont : Continuous (iteratedDeriv j f) :=
    (hf j).continuous_iteratedDeriv j le_rfl
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hs
  exact ⟨B, fun x => by simpa using hB x⟩

end OMA.P_arxiv_1901_04855

open Set Metric OMA.P_arxiv_1901_04855 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855.main := by
  intro δ hδ hδ1
  let bp : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1 / 2 + δ, by norm_num, by linarith⟩
  let bm : ContDiffBump (1 / 2 : ℝ) :=
    ⟨max (1 / 2 - δ) (1 / 4), 1 / 2, lt_max_of_lt_right (by norm_num),
      max_lt (by linarith) (by norm_num)⟩
  refine ⟨bp, bm, fun n => bp.contDiff, fun n => bm.contDiff, bp.hasCompactSupport,
    bm.hasCompactSupport, bdd_iter _ (fun n => bp.contDiff) bp.hasCompactSupport,
    bdd_iter _ (fun n => bm.contDiff) bm.hasCompactSupport, fun x => ⟨?_, ?_, ?_, ?_⟩⟩
  · by_cases hx : x ∈ Set.Icc δ (1 - δ)
    · rw [Set.indicator_of_mem hx]
      refine (bm.one_of_mem_closedBall ?_).ge
      rw [mem_closedBall, Real.dist_eq]
      refine le_trans ?_ (le_max_left _ _)
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    · rw [Set.indicator_of_notMem hx]; exact bm.nonneg
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; exact bm.le_one
    · rw [Set.indicator_of_notMem hx]
      refine (bm.zero_of_le_dist ?_).le
      rw [Real.dist_eq]
      show (1 / 2 : ℝ) ≤ |x - 1 / 2|
      rw [le_abs]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · right; linarith
      · left; linarith
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      refine (bp.one_of_mem_closedBall ?_).ge
      rw [mem_closedBall, Real.dist_eq]
      show |x - 1 / 2| ≤ 1 / 2
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    · rw [Set.indicator_of_notMem hx]; exact bp.nonneg
  · by_cases hx : x ∈ Set.Icc (-δ) (1 + δ)
    · rw [Set.indicator_of_mem hx]; exact bp.le_one
    · rw [Set.indicator_of_notMem hx]
      refine (bp.zero_of_le_dist ?_).le
      rw [Real.dist_eq]
      show (1 / 2 + δ : ℝ) ≤ |x - 1 / 2|
      rw [le_abs]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · right; linarith
      · left; linarith
