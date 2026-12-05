import OMAStatements.S_arxiv_2610_33897
import Mathlib

open Filter MeasureTheory OMA.S_arxiv_2610_33897 in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33897.main := by
  intro Ray _ _ _ _ position _ ν h
  obtain ⟨δ, hδpos, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  have hK : ∀ j : ℕ, ∃ K : ℕ, (ν 0 : Measure Ray)
      {ξ | ∃ k ≥ K, occupation position k ξ < optimum position - (j : ℝ≥0∞)⁻¹} < δ j := by
    intro j
    have hpos : (0 : ℝ≥0∞) < (j : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j)
    have hd : (0 : ℝ≥0∞) < δ j := by exact_mod_cast hδpos j
    obtain ⟨K, hK⟩ := ((h _ hpos).eventually (gt_mem_nhds hd)).exists
    exact ⟨K, lt_of_le_of_lt (le_iSup (fun m => (ν m : Measure Ray)
      {ξ | ∃ k ≥ K, occupation position k ξ < optimum position - (j : ℝ≥0∞)⁻¹}) 0) hK⟩
  choose Kf hKf using hK
  have hlt : (ν 0 : Measure Ray) (⋃ j : ℕ,
      {ξ | ∃ k ≥ Kf j, occupation position k ξ < optimum position - (j : ℝ≥0∞)⁻¹}) < 1 := by
    refine lt_of_le_of_lt (measure_iUnion_le _) ?_
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun j => (hKf j).le)) hδsum
  have hne : ∃ ξ, ξ ∉ ⋃ j : ℕ,
      {ξ | ∃ k ≥ Kf j, occupation position k ξ < optimum position - (j : ℝ≥0∞)⁻¹} := by
    by_contra hcon
    push_neg at hcon
    rw [Set.eq_univ_of_forall hcon, measure_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨ξ, hξ⟩ := hne
  refine ⟨ξ, le_antisymm
    (le_iSup (fun ξ => liminf (fun k => occupation position k ξ) atTop) ξ) ?_⟩
  have key : ∀ j : ℕ, optimum position - (j : ℝ≥0∞)⁻¹ ≤
      liminf (fun k => occupation position k ξ) atTop := by
    intro j
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (Kf j)] with k hk
    by_contra hlt'
    push_neg at hlt'
    exact hξ (Set.mem_iUnion.2 ⟨j, k, hk, hlt'⟩)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt
    (show (ε : ℝ≥0∞) ≠ 0 from by exact_mod_cast hε.ne')
  have h1 := tsub_le_iff_right.1 (key j)
  exact h1.trans (by gcongr)
