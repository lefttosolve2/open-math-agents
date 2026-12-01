import OMAReductions.R_Erdos15_erdos_15_R2
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_Erdos15_erdos_15_R2.H1 := by
  intro h2
  have hc : CauchySeq (fun N => ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h2 (j + 1) (Nat.succ_pos j)
    refine ⟨N, fun n hn => ?_⟩
    have hR := (Rat.cast_le (K := ℝ)).mpr (hN n hn N le_rfl)
    push_cast at hR
    rw [Real.dist_eq]
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hle : |(∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) -
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)| ≤ 1 / ((j : ℝ) + 1) := by
      rw [le_div_iff₀ hj1]
      linarith
    linarith
  exact cauchySeq_tendsto_of_complete hc
