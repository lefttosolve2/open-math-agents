import OMAReductions.R_Oppermann_oppermann_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1.H1 := by
  intro h x hx
  obtain ⟨⟨d, hd1, hd2, _, hp⟩, ⟨e, he1, he2, _, hq⟩⟩ := h (x - 1) (by omega)
  have hx1 : x - 1 + 1 = x := by omega
  rw [hx1] at hp hq
  have hsq : x ^ 2 = x * x := by ring
  have h1 : (x - 1) * x + x = x * x := by
    rcases x with _ | x
    · omega
    · simp only [Nat.add_sub_cancel]; ring
  have h2 : x * (x - 1) = (x - 1) * x := Nat.mul_comm _ _
  have h3 : x * (x + 1) = x * x + x := by ring
  refine ⟨⟨(x - 1) * x + d, ?_, hp⟩, ⟨x ^ 2 + e, ?_, hq⟩⟩
  · rw [Finset.mem_Ioo]; constructor <;> nlinarith
  · rw [Finset.mem_Ioo]; constructor <;> nlinarith
