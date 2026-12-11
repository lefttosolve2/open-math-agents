import OMAStatements.S_mse_2316374
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2316374.main := by
  intro a b hAex hmon hbu hbl
  obtain ⟨A, hA⟩ := hAex
  obtain ⟨B, hB⟩ : ∃ B, Filter.Tendsto b Filter.atTop (nhds B) := by
    rcases hmon with h | h
    · exact ⟨_, tendsto_atTop_ciSup h hbu⟩
    · exact ⟨_, tendsto_atTop_ciInf h hbl⟩
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hA.cauchySeq
  have hC : ∀ n, ‖∑ i ∈ Finset.range n, a i‖ ≤ R := by
    intro n
    have := hR n 0
    simp only [Finset.range_zero, Finset.sum_empty, dist_zero_right] at this
    exact this.le
  have hB0 : Filter.Tendsto (fun i => b i - B) Filter.atTop (nhds 0) := by
    simpa using hB.sub_const B
  have hc : CauchySeq (fun n => ∑ i ∈ Finset.range n, (b i - B) • a i) := by
    rcases hmon with h | h
    · exact Monotone.cauchySeq_series_mul_of_tendsto_zero_of_bounded (fun m n hmn => sub_le_sub_right (h hmn) B) hB0 hC
    · exact Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded (fun m n hmn => sub_le_sub_right (h hmn) B) hB0 hC
  obtain ⟨M, hM⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨M + B * A, ?_⟩
  refine (hM.add (hA.const_mul B)).congr (fun n => ?_)
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring
