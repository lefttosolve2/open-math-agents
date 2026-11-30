import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1
-- Credit: @Oceanswave
/-! Any divisor `r` of `σ = ∏_{q ∣ c} (1 + q^{v_q(c)}) < 2c` satisfies `r < 2c`, so `4p - 1 ≤ r` bounds `v_2(1 + p) < 1 + p ≤ 2c`. -/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H2_R1_H1_R1.H3 := by
  intro c _ σ hσ
  refine ⟨2 * c, fun p r hpr hrd => ?_⟩
  have hpos : 0 < σ := Finset.prod_pos fun q _ => by omega
  have hrle : r ≤ σ := Nat.le_of_dvd hpos hrd
  have hlt : (1 + p).factorization 2 < 1 + p := Nat.factorization_lt 2 (by omega)
  omega
