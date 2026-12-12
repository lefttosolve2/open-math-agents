import OMAReductions.R_Erdos23_erdos_23.variants.n5.R2_H2_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos23_erdos_23.variants.n5.R2.H2.R2.H2.R3.H1 := by
  intro a t hsum hle hmin
  have ha : ∀ i, a i ≤ 22 := by
    intro i
    have h := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    rw [hsum] at h
    exact h
  have ht : ∀ i, t i ≤ 22 := fun i => le_trans (hle i) (ha i)
  have h0 : a 0 ≤ a 1 ∧ a 0 ≤ a 2 ∧ a 0 ≤ a 3 ∧ a 0 ≤ a 4 := ⟨hmin 1, hmin 2, hmin 3, hmin 4⟩
  -- tentative : cas finis sur le choix de i
  fin_cases (Finset.mem_univ 0 : (0 : Fin 5) ∈ Finset.univ) <;> omega