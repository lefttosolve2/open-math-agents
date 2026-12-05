import OMAReductions.R_oeis_a099501_R1

theorem OMA.solution : OMA.R_oeis_a099501_R1.H1 := by
  intro n hn h0
  interval_cases n
  · refine ⟨{2}, by decide, ?_, by decide, 1, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{8}, by decide, ?_, by decide, 2, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{10, 12, 15}, by decide, ?_, by decide, 30, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{18}, by decide, ?_, by decide, 3, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{32}, by decide, ?_, by decide, 4, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{40, 45}, by decide, ?_, by decide, 30, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{50}, by decide, ?_, by decide, 5, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{72}, by decide, ?_, by decide, 6, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{98}, by decide, ?_, by decide, 7, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{104, 117}, by decide, ?_, by decide, 78, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{128}, by decide, ?_, by decide, 8, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{162}, by decide, ?_, by decide, 9, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{171, 180, 190}, by decide, ?_, by decide, 1710, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{200}, by decide, ?_, by decide, 10, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{242}, by decide, ?_, by decide, 11, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{288}, by decide, ?_, by decide, 12, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{294, 300}, by decide, ?_, by decide, 210, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{338}, by decide, ?_, by decide, 13, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{392}, by decide, ?_, by decide, 14, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{406, 420, 435}, by decide, ?_, by decide, 6090, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{450}, by decide, ?_, by decide, 15, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{512}, by decide, ?_, by decide, 16, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{539, 550}, by decide, ?_, by decide, 385, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{578}, by decide, ?_, by decide, 17, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{648}, by decide, ?_, by decide, 18, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{722}, by decide, ?_, by decide, 19, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{735, 750}, by decide, ?_, by decide, 525, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{800}, by decide, ?_, by decide, 20, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{882}, by decide, ?_, by decide, 21, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  · refine ⟨{931, 950}, by decide, ?_, by decide, 665, by decide⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
