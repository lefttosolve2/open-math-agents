import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R3
-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3.H2 := by
  intro a P e heq p hp
  have hdvd_lhs : 1 + p ^ e p ∣ (1 + 2 ^ a) * ∏ q ∈ P, (1 + q ^ e q) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => 1 + q ^ e q) hp) _
  rw [heq] at hdvd_lhs
  have hsplit : 2 ^ (a + 1) * ∏ q ∈ P, q ^ e q =
      (2 ^ (a + 1) * ∏ q ∈ P.erase p, q ^ e q) * p ^ e p := by
    rw [← Finset.mul_prod_erase P (fun q => q ^ e q) hp]
    ring
  rw [hsplit] at hdvd_lhs
  have hcop : Nat.Coprime (1 + p ^ e p) (p ^ e p) := by
    refine Nat.coprime_of_dvd' fun k _ h1 h2 => ?_
    have hsub : k ∣ 1 + p ^ e p - p ^ e p := Nat.dvd_sub h1 h2
    simpa using hsub
  exact hcop.dvd_of_dvd_mul_right hdvd_lhs
