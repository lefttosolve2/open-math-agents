import OMAStatements.S_arxiv_1901_04855
import Mathlib

/-!
Both functions are standard smooth bump functions centred at 1/2. The majorant is 1 on the closed
ball of radius 1/2 and vanishes outside the open ball of radius 1/2 + delta; the minorant is 1 on
a closed ball of radius at least 1/2 - delta and vanishes outside the open ball of radius 1/2.
Each derivative is continuous with compact support, hence bounded.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855.main := by
  intro δ hδ0 _
  have hbd : ∀ f : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n f) → HasCompactSupport f →
      ∀ j : ℕ, ∃ B : ℝ, ∀ x, |iteratedDeriv j f x| ≤ B := by
    intro f hf hcs j
    obtain ⟨C, hC⟩ := ((hf j).continuous_iteratedFDeriv').bounded_above_of_compact_support
      (hcs.iteratedFDeriv (𝕜 := ℝ) j)
    refine ⟨C, fun x => ?_⟩
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC x
  have hout : ∀ (r x : ℝ), ¬ (x ∈ Set.Icc (1 / 2 - r) (1 / 2 + r)) → r ≤ dist x (1 / 2 : ℝ) := by
    intro r x hx
    rw [Real.dist_eq, le_abs]
    by_contra hcon
    rw [not_or] at hcon
    exact hx ⟨by linarith [hcon.1, hcon.2], by linarith [hcon.1, hcon.2]⟩
  have hin : ∀ (r x : ℝ), x ∈ Set.Icc (1 / 2 - r) (1 / 2 + r) →
      x ∈ Metric.closedBall (1 / 2 : ℝ) r := by
    intro r x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨F, hF1, hF2⟩ : ∃ F : ContDiffBump (1 / 2 : ℝ), F.rIn = 1 / 2 ∧ F.rOut = 1 / 2 + δ :=
    ⟨⟨1 / 2, 1 / 2 + δ, by norm_num, by linarith⟩, rfl, rfl⟩
  obtain ⟨Gm, hG1, hG2⟩ : ∃ Gm : ContDiffBump (1 / 2 : ℝ), 1 / 2 - δ ≤ Gm.rIn ∧ Gm.rOut = 1 / 2 :=
    ⟨⟨max (1 / 2 - δ) (1 / 4), 1 / 2, lt_max_of_lt_right (by norm_num),
      max_lt (by linarith) (by norm_num)⟩, le_max_left _ _, rfl⟩
  have hFs : ∀ n : ℕ, ContDiff ℝ n (F : ℝ → ℝ) := fun n => by
    exact_mod_cast F.contDiff (n := (n : ℕ∞))
  have hGs : ∀ n : ℕ, ContDiff ℝ n (Gm : ℝ → ℝ) := fun n => by
    exact_mod_cast Gm.contDiff (n := (n : ℕ∞))
  refine ⟨F, Gm, hFs, hGs, F.hasCompactSupport, Gm.hasCompactSupport,
    hbd F hFs F.hasCompactSupport, hbd Gm hGs Gm.hasCompactSupport, fun x => ⟨?_, ?_, ?_, ?_⟩⟩
  · by_cases hx : x ∈ Set.Icc δ (1 - δ)
    · have hmem : x ∈ Metric.closedBall (1 / 2 : ℝ) Gm.rIn := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have e : Gm x = 1 := Gm.one_of_mem_closedBall hmem
      rw [Set.indicator_of_mem hx]
      exact e.ge
    · rw [Set.indicator_of_notMem hx]
      exact Gm.nonneg
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      exact Gm.le_one
    · have e : Gm x = 0 := Gm.zero_of_le_dist (by
        rw [hG2]
        exact hout (1 / 2) x (fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩))
      rw [Set.indicator_of_notMem hx]
      exact e.le
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have e : F x = 1 := F.one_of_mem_closedBall (by
        rw [hF1]
        exact hin (1 / 2) x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      rw [Set.indicator_of_mem hx]
      exact e.ge
    · rw [Set.indicator_of_notMem hx]
      exact F.nonneg
  · by_cases hx : x ∈ Set.Icc (-δ) (1 + δ)
    · rw [Set.indicator_of_mem hx]
      exact F.le_one
    · have e : F x = 0 := F.zero_of_le_dist (by
        rw [hF2]
        exact hout (1 / 2 + δ) x (fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩))
      rw [Set.indicator_of_notMem hx]
      exact e.le
