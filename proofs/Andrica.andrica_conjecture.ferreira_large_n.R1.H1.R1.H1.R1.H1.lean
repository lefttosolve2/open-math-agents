import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun x hx => ?_⟩
  obtain ⟨p, hp1, hp2, hp⟩ := hN (x - 1) (by omega)
  have hx1 : x - 1 + 1 = x := by omega
  rw [hx1] at hp1 hp2
  refine ⟨p, Finset.mem_Ioo.2 ⟨?_, hp2⟩, hp⟩
  rwa [mul_comm]
