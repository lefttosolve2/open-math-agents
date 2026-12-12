import OMAReductions.R_Erdos425_erdos_425_parts_i_R2
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_i_R2.H1 := by
  rintro ⟨h2c, h2p⟩
  have hc : CauchySeq (fun n : ℕ => (((Erdos425.pairProductExtremal n : ℝ) - (Nat.primeCounting n : ℝ)) / ((n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2)))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h2c k
    exact ⟨N, fun a ha b hb => by rw [Real.dist_eq]; exact lt_of_le_of_lt (hN a ha b hb) hk⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨K, N, hK, hb⟩ := h2p
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hge : 1 / (K : ℝ) ≤ L := by
    refine ge_of_tendsto hL ?_
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    beta_reduce
    rw [div_le_iff₀ hKR]
    linarith [hb n hn]
  exact ⟨L, lt_of_lt_of_le (by positivity) hge, hL⟩
