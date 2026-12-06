import OMAStatements.S_mo_270184

open OMA.S_mo_270184 in
theorem OMA.solution : type_of% @OMA.S_mo_270184.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨-, hw⟩ := hp
    have h01 := hw 1 0 (by decide)
    have h20 := hw 2 0 (by decide)
    have h21 := hw 2 1 (by decide)
    set α := wedge (p 2) (p 0)
    set β := wedge (p 2) (p 1)
    refine ⟨α * (p 1).2, -(α * (p 1).1), β * (p 0).2, -(β * (p 0).1), ?_, ?_⟩
    · have : α * (p 1).2 * -(β * (p 0).1) - -(α * (p 1).1) * (β * (p 0).2)
          = α * β * wedge (p 1) (p 0) := by unfold wedge; ring
      rw [this]; exact mul_ne_zero (mul_ne_zero h20 h21) h01
    · intro i
      fin_cases i <;> simp [wedge, standard, α, β] <;> ring
  · refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> simp [standard]
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [wedge, standard]
  · refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> simp [standard]
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [wedge, standard]
  · refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> simp [reversed]
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [wedge, reversed]
  · rintro ⟨a, b, c, d, hdet, hm⟩
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    simp [wedge, standard, reversed] at h0 h1 h2
    nlinarith [sq_nonneg a, sq_nonneg d]
