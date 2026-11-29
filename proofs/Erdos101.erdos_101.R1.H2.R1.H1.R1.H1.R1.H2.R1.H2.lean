import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @defvs

lemma OMA_H2_collinear_param (a b c : EuclideanSpace ℝ (Fin 2))
    (hab : a 0 ≠ b 0) (hac : a 0 ≠ c 0) (hbc : b 0 ≠ c 0)
    (h : Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧ c = (1 - r) • a + r • b ∧ r = (c 0 - a 0) / (b 0 - a 0) := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨rb, hb⟩ := hv b (by simp)
  obtain ⟨rc, hc⟩ := hv c (by simp)
  subst hb hc
  have hb0 : (rb • v +ᵥ a) 0 = rb * v 0 + a 0 := by simp
  have hc0 : (rc • v +ᵥ a) 0 = rc * v 0 + a 0 := by simp
  rw [hb0] at hab hbc
  rw [hc0] at hac hbc
  have hrb : rb ≠ 0 := by
    rintro rfl
    apply hab
    ring
  have hrc : rc ≠ 0 := by
    rintro rfl
    apply hac
    ring
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hab
    rw [h0]
    ring
  have hne : rc ≠ rb := by
    rintro rfl
    exact hbc rfl
  refine ⟨rc / rb, div_ne_zero hrc hrb, ?_, ?_, ?_⟩
  · intro h1
    exact hne ((div_eq_one_iff_eq hrb).mp h1)
  · rw [vadd_eq_add, vadd_eq_add, smul_add, smul_smul, div_mul_cancel₀ rc hrb, sub_smul, one_smul]
    abel
  · rw [hb0, hc0]
    field_simp
    ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro S T' hT t ht
  obtain ⟨h1, h2, h3, hcol⟩ := hT t ht
  exact OMA_H2_collinear_param _ _ _ h1 h2 h3 hcol
