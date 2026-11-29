import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @defvs

lemma OMA_H3_collinear_cross (a b c : EuclideanSpace ℝ (Fin 2))
    (h : Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (c 1 - a 1) * (b 0 - a 0) = (b 1 - a 1) * (c 0 - a 0) := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  subst hb hc
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_right]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro S T' hT t ht
  exact OMA_H3_collinear_cross _ _ _ (hT t ht).2
