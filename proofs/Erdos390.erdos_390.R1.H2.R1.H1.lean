import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1

open Filter Topology

theorem OMA.solution : OMA.R_Erdos390_erdos_390_R1_H2_R1.H1 := by
  intro h
  set u : ℕ → ℝ := fun n => ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n)
  suffices hcauchy : CauchySeq u from cauchySeq_tendsto_of_complete hcauchy
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    push_neg at hlt
    have hm0 : m = 0 := by omega
    subst hm0
    have : (0 : ℝ) < 1 / ε := by positivity
    linarith
  obtain ⟨N, hN2, hN⟩ := h m hm_pos
  refine ⟨N, fun j hj k hk => ?_⟩
  have hsimp : ∀ n : ℕ, N ≤ n →
      u n = (((Erdos390.f n : ℝ) - 2 * (n : ℝ)) * Real.log (n : ℝ)) / (n : ℝ) := by
    intro n hn
    dsimp [u]
    rw [div_div_eq_mul_div]
  have hle : ∀ a b : ℕ, N ≤ a → a ≤ b → dist (u a) (u b) < ε := by
    intro a b ha hab
    have hb : N ≤ b := le_trans ha hab
    rw [Real.dist_eq, hsimp a ha, hsimp b hb]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff :
        (((Erdos390.f a : ℝ) - 2 * (a : ℝ)) * Real.log (a : ℝ)) / (a : ℝ) -
        (((Erdos390.f b : ℝ) - 2 * (b : ℝ)) * Real.log (b : ℝ)) / (b : ℝ) =
        ((((Erdos390.f a : ℝ) - 2 * (a : ℝ)) * Real.log (a : ℝ)) * (b : ℝ) -
         (((Erdos390.f b : ℝ) - 2 * (b : ℝ)) * Real.log (b : ℝ)) * (a : ℝ)) /
        ((a : ℝ) * (b : ℝ)) := by
      field_simp
    rw [hdiff, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
    have hbound := hN a b ha hab
    have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 :
        |(((Erdos390.f a : ℝ) - 2 * (a : ℝ)) * Real.log (a : ℝ)) * (b : ℝ) -
          (((Erdos390.f b : ℝ) - 2 * (b : ℝ)) * Real.log (b : ℝ)) * (a : ℝ)| /
        ((a : ℝ) * (b : ℝ)) ≤ 1 / (m : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos ha_pos hb_pos) hm_real]
      linarith
    have h2 : 1 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hm_real]
      have h3 : 1 < (m : ℝ) * ε := by
        have := (div_lt_iff₀ hε).mp hm
        linarith
      linarith
    linarith
  rcases le_total j k with hjk | hkj
  · exact hle j k hj hjk
  · rw [dist_comm]
    exact hle k j hk hkj
