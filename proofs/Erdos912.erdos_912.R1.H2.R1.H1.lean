import OMAReductions.R_Erdos912_erdos_912_R1_H2_R1

open Filter Topology

theorem OMA.solution : OMA.R_Erdos912_erdos_912_R1_H2_R1.H1 := by
  intro h
  set g : ℕ → ℝ := fun n => ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)
  set u : ℕ → ℝ := fun n => (Erdos912.h n : ℝ) / g n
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
  have hg_pos : ∀ n : ℕ, 2 ≤ n → 0 < g n := by
    intro n hn
    dsimp [g]
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hdiv : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos (by linarith) hlog
    exact Real.rpow_pos_of_pos hdiv _
  have hle : ∀ a b : ℕ, N ≤ a → a ≤ b → dist (u a) (u b) < ε := by
    intro a b ha hab
    rw [Real.dist_eq]
    dsimp [u]
    have hga : 0 < g a := hg_pos a (by omega)
    have hgb : 0 < g b := hg_pos b (by omega)
    have hdiff :
        (Erdos912.h a : ℝ) / g a - (Erdos912.h b : ℝ) / g b =
        ((Erdos912.h a : ℝ) * g b - (Erdos912.h b : ℝ) * g a) / (g a * g b) := by
      field_simp
    rw [hdiff, abs_div, abs_of_pos (mul_pos hga hgb)]
    have hbound : (m : ℝ) * |(Erdos912.h a : ℝ) * g b - (Erdos912.h b : ℝ) * g a| ≤ g a * g b :=
      hN a b ha hab
    have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : |(Erdos912.h a : ℝ) * g b - (Erdos912.h b : ℝ) * g a| / (g a * g b) ≤ 1 / (m : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hga hgb) hm_real]
      linarith
    have h2 : 1 / (m : ℝ) < ε := by
      rw [div_lt_iff₀ hm_real]
      have h3 := (div_lt_iff₀ hε).mp hm
      linarith
    linarith
  rcases le_total j k with hjk | hkj
  · exact hle j k hj hjk
  · rw [dist_comm]
    exact hle k j hk hkj
