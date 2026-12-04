import OMAReductions.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1

open Filter Asymptotics SimpleGraph

theorem OMA.solution : OMA.R_Erdos560_erdos_560_variants_conlon_fox_wigderson_R1_H2_R1.H1 := by
  rintro ⟨C, N, _, hN⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h := hN n hn
  have h' : ((n ^ 3 * 2 ^ n : ℕ) : ℝ) ≤
      ((C * sizeRamsey (completeBipartiteGraph (Fin n) (Fin n))
        (completeBipartiteGraph (Fin n) (Fin n)) : ℕ) : ℝ) := by
    exact_mod_cast h
  simpa using h'
