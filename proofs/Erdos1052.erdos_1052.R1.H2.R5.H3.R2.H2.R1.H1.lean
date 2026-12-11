import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1.H1 := by
  intro S e h
  let N := max 4 (S.sup id)
  have h1 : ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p) ≤ ∏ p ∈ S, ((p : ℚ) ^ 2 / ((p - 1) * (p + 1))) :=
    Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => by
      have ⟨hp5, he2⟩ := h p hp
      have hpq : (5 : ℚ) ≤ p := by exact_mod_cast hp5
      have hpow : 1 / (p : ℚ) ^ e p ≤ 1 / p ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) he2)
      have h2 : 1 + 1 / (p : ℚ) ^ 2 ≤ p ^ 2 / ((p - 1) * (p + 1)) := by
        rw [add_div', div_le_div_iff₀] <;> nlinarith
      linarith
  have hsub : S ⊆ Finset.Icc 5 N := fun p hp =>
    Finset.mem_Icc.mpr ⟨(h p hp).1, (Finset.le_sup (f := id) hp).trans (le_max_right _ _)⟩
  have h2 : ∏ p ∈ S, ((p : ℚ) ^ 2 / ((p - 1) * (p + 1))) ≤
      ∏ p ∈ Finset.Icc 5 N, ((p : ℚ) ^ 2 / ((p - 1) * (p + 1))) := by
    rw [← Finset.prod_sdiff hsub]
    have : 1 ≤ ∏ p ∈ Finset.Icc 5 N \ S, ((p : ℚ) ^ 2 / ((p - 1) * (p + 1))) :=
      Finset.one_le_prod fun p hp => by
        have : (5 : ℚ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hp).1).1
        rw [one_le_div] <;> nlinarith
    have : 0 ≤ ∏ p ∈ S, ((p : ℚ) ^ 2 / ((p - 1) * (p + 1))) :=
      Finset.prod_nonneg fun p hp => by
        have : (5 : ℚ) ≤ p := by exact_mod_cast (h p hp).1
        exact div_nonneg (by positivity) (by nlinarith)
    nlinarith
  have htel : ∀ n : ℕ, ∏ p ∈ Finset.Icc 5 (n + 4), ((p : ℚ) ^ 2 / ((p - 1) * (p + 1))) =
      (5 : ℚ) * (n + 4) / (4 * (n + 5)) := fun n => by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 4 = n + 4 + 1 by omega, Finset.prod_Icc_succ_top (by omega), ih]
      push_cast; rw [show (n : ℚ) + 4 + 1 - 1 = n + 4 by ring]; field_simp; ring
  have h3 : ∏ p ∈ Finset.Icc 5 N, ((p : ℚ) ^ 2 / ((p - 1) * (p + 1))) =
      (5 : ℚ) * ((N - 4 : ℕ) + 4) / (4 * ((N - 4 : ℕ) + 5)) := by
    simpa [show N - 4 + 4 = N by omega] using htel (N - 4)
  have h4 : (5 : ℚ) * ((N - 4 : ℕ) + 4) / (4 * ((N - 4 : ℕ) + 5)) ≤ 5 / 4 := by
    rw [div_le_div_iff₀] <;> nlinarith
  linarith [h1.trans h2]
