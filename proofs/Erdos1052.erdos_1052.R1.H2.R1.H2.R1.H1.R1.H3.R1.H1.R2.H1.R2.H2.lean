import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H1.R2.H2
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R2.H2 := by
  intro n hn S hS hz hprod z hzS
  have hs1 : (1 : ℚ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 ⟨z, hzS⟩
  have hd : ∀ w ∈ S, (0 : ℚ) < (w : ℚ) - 2 - S.card := fun w hw => by
    have : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hz w hw).2
    linarith
  have hge : ∀ w ∈ S, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - S.card) := fun w hw => by
    rw [le_div_iff₀ (hd w hw)]; linarith
  rw [← Finset.mul_prod_erase _ _ hzS] at hprod
  have hrest : (1 : ℚ) ≤ ∏ w ∈ S.erase z, ((w : ℚ) + 1) / ((w : ℚ) - 2 - S.card) :=
    Finset.one_le_prod fun w hw => hge w (Finset.mem_of_mem_erase hw)
  have hz1 : ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card) ≤ 2101 / 2097 := by
    have h0 : (0 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card) := by
      have := hge z hzS; linarith
    nlinarith
  rw [div_le_div_iff₀ (hd z hzS) (by norm_num)] at hz1
  have : (2100 : ℚ) ≤ z := by linarith
  exact_mod_cast this
