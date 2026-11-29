import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1

/-!
Low Fermat level: when v₂(a) ≤ 27, every counted q divides the Fermat number
F_{v₂(a)} ≤ F_27, so the count is at most F_27 + 1, a constant.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro c _ _
  refine ⟨0, Nat.fermatNumber 27 + 1, ?_⟩
  intro a S b u _ _ ht _ _ _ _
  have hF : Nat.fermatNumber (a.factorization 2) ≤ Nat.fermatNumber 27 := Nat.fermatNumber_mono ht
  calc _ ≤ (Finset.range (Nat.fermatNumber 27 + 1)).card := by
        apply Finset.card_le_card
        intro q hq
        simp only [Finset.mem_filter] at hq
        have hdvd : q ∣ Nat.fermatNumber (a.factorization 2) := hq.2.1
        have hle := Nat.le_of_dvd (by have := Nat.three_le_fermatNumber (a.factorization 2); omega) hdvd
        rw [Finset.mem_range]
        omega
    _ = Nat.fermatNumber 27 + 1 := Finset.card_range _
