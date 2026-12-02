import OMAStatements.S_arxiv_1901_04855

namespace OMA.X_arxiv_1901_04855

open Set

private theorem derivative_bound {c : ℝ} (f : ContDiffBump c) (j : ℕ) :
    ∃ B : ℝ, ∀ x, |iteratedDeriv j f x| ≤ B := by
  have hc : HasCompactSupport (iteratedDeriv j f) := by
    induction j with
    | zero => simpa using f.hasCompactSupport
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hd : Continuous (iteratedDeriv j f) := ContDiff.continuous_iteratedDeriv' j f.contDiff
  obtain ⟨B, hB⟩ := hd.norm.bddAbove_range_of_hasCompactSupport hc.norm
  exact ⟨B, fun x => by simpa [Real.norm_eq_abs] using hB (mem_range_self x)⟩

theorem result : type_of% @OMA.S_arxiv_1901_04855.main := by
  intro δ hδ _
  let d := min δ (1 / 4)
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hdd : d ≤ δ := min_le_left _ _
  have hd4 : d ≤ 1 / 4 := min_le_right _ _
  let p : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1 / 2 + δ, by norm_num, by linarith⟩
  let m : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - d, 1 / 2, by linarith, by linarith⟩
  refine ⟨p, m, fun _ => p.contDiff, fun _ => m.contDiff,
    p.hasCompactSupport, m.hasCompactSupport, derivative_bound p, derivative_bound m, ?_⟩
  intro x
  have h1 : (Icc δ (1 - δ)).indicator (fun _ => (1 : ℝ)) x ≤ m x := by
    by_cases hx : x ∈ Icc δ (1 - δ)
    · rw [indicator_of_mem hx, m.one_of_mem_closedBall]
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(1 / 2 - d) ≤ x - 1 / 2 ∧ x - 1 / 2 ≤ 1 / 2 - d
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · simpa only [indicator_of_notMem hx] using m.nonneg (x := x)
  have h2 : m x ≤ (Icc 0 1).indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simpa only [indicator_of_mem hx] using m.le_one (x := x)
    · rw [indicator_of_notMem hx, m.zero_of_le_dist]
      rw [Real.dist_eq, le_abs]
      change (1 : ℝ) / 2 ≤ x - 1 / 2 ∨ (1 : ℝ) / 2 ≤ -(x - 1 / 2)
      change ¬ ((0 : ℝ) ≤ x ∧ x ≤ 1) at hx
      push Not at hx
      by_cases h : 0 ≤ x
      · left
        linarith [hx h]
      · right
        linarith
  have h3 : (Icc 0 1).indicator (fun _ => (1 : ℝ)) x ≤ p x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, p.one_of_mem_closedBall]
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(1 / 2 : ℝ) ≤ x - 1 / 2 ∧ x - 1 / 2 ≤ 1 / 2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · simpa only [indicator_of_notMem hx] using p.nonneg (x := x)
  have h4 : p x ≤ (Icc (-δ) (1 + δ)).indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ Icc (-δ) (1 + δ)
    · simpa only [indicator_of_mem hx] using p.le_one (x := x)
    · rw [indicator_of_notMem hx, p.zero_of_le_dist]
      rw [Real.dist_eq, le_abs]
      change 1 / 2 + δ ≤ x - 1 / 2 ∨ 1 / 2 + δ ≤ -(x - 1 / 2)
      change ¬ (-δ ≤ x ∧ x ≤ 1 + δ) at hx
      push Not at hx
      by_cases h : -δ ≤ x
      · left
        linarith [hx h]
      · right
        linarith
  exact ⟨h1, h2, h3, h4⟩

end OMA.X_arxiv_1901_04855

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855.main := OMA.X_arxiv_1901_04855.result
