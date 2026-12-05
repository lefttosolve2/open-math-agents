import OMAReductions.R_Oppermann_oppermann_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1.H1 := by
  intro h x hx
  set m := x - 1
  have hm : 1000 ≤ m := by omega
  have hxm : x = m + 1 := by omega
  obtain ⟨⟨d1, hd1_1, hd1_m, _, hp1⟩, ⟨d2, hd2_1, hd2_m, _, hp2⟩⟩ := h m hm
  constructor
  · refine ⟨m * (m + 1) + d1, ?_, hp1⟩
    rw [Finset.mem_Ioo, hxm]
    exact ⟨by nlinarith, by nlinarith⟩
  · refine ⟨(m + 1) ^ 2 + d2, ?_, hp2⟩
    rw [Finset.mem_Ioo, hxm]
    exact ⟨by nlinarith, by nlinarith⟩
