import OMAReductions.R_oeis_a248008_R1

theorem OMA.solution : OMA.R_oeis_a248008_R1.H1 := by
  intro n D hnD hc hd
  refine ⟨D - n, by omega, ?_⟩
  have hc' : Nat.Coprime (D - n) n := (Nat.coprime_sub_self_left hnD.le).2 hc
  rw [show D - n + n = D by omega,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc']
  exact Dvd.dvd.mul_left hd _
