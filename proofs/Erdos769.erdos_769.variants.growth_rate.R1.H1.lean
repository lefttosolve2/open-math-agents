import OMAReductions.R_Erdos769_erdos_769_variants_growth_rate_R1
import Mathlib

/-!
The same cutoff function works: the hypothesis says the normalised sequence is Cauchy
(take M > 1 / ε), and a real Cauchy sequence converges.
-/

theorem OMA.solution : OMA.R_Erdos769_erdos_769_variants_growth_rate_R1.H1 := by
  rintro ⟨c, hc, hM⟩
  refine ⟨c, hc, ?_⟩
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M, hMε⟩ := exists_nat_gt (1 / ε)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hMε
  have hM1 : 1 ≤ M := by exact_mod_cast hM0
  obtain ⟨N₀, hN⟩ := hM M hM1
  refine ⟨N₀, fun m hm n hn => ?_⟩
  have h := hN m hm n hn
  rw [Real.dist_eq]
  have h2 : 1 < ε * M := by
    have := (div_lt_iff₀ hε).mp hMε
    linarith
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h h2) hM0.le
