import OMAStatements.S_mo_400809

open OMA.S_mo_400809

theorem OMA.solution : type_of% @OMA.S_mo_400809.main := by
  intro t h₀ h₁
  have hC : A \ B t = Set.Ioc t 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨x, y⟩
    simp only [A, B, Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hx0, hx1⟩, hy⟩, hn⟩
      have htx : t < x := by
        by_contra h
        apply hn
        exact ⟨⟨hx0, le_of_not_gt h⟩, hy⟩
      exact ⟨⟨htx, hx1⟩, hy⟩
    · rintro ⟨⟨htx, hx1⟩, hy⟩
      refine ⟨⟨⟨?_, hx1⟩, hy⟩, ?_⟩
      · linarith
      · rintro ⟨⟨_, hxt⟩, _⟩
        linarith
  have hfront : frontier (A \ B t) =
      (Set.Icc t 1 ×ˢ Set.Icc (0 : ℝ) 1) \
        (Set.Ioo t 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rw [hC, frontier, closure_prod_eq, interior_prod_eq, closure_Ioc h₁.ne,
      closure_Icc, interior_Ioc, interior_Icc]
  have ht10 : 0 ≤ 1 - t := by linarith
  have ht11 : 1 - t ≤ 1 := by linarith
  have hta : t + (1 - t) = 1 := by ring
  refine ⟨t, 0, 1 - t, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfront]
    refine ⟨⟨⟨le_rfl, h₁.le⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    intro h
    exact (lt_irrefl t) h.1.1
  · rw [hta, hfront]
    refine ⟨⟨⟨h₁.le, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    intro h
    exact (lt_irrefl (0 : ℝ)) h.2.1
  · simp only [zero_add]
    rw [hfront]
    refine ⟨⟨⟨le_rfl, h₁.le⟩, ⟨ht10, ht11⟩⟩, ?_⟩
    intro h
    exact (lt_irrefl t) h.1.1
  · rw [hta]
    simp only [zero_add]
    rw [hfront]
    refine ⟨⟨⟨h₁.le, le_rfl⟩, ⟨ht10, ht11⟩⟩, ?_⟩
    intro h
    exact (lt_irrefl (1 : ℝ)) h.1.2
  · rw [hta]
    intro hb
    change (1 ∈ Set.Icc (0 : ℝ) t) ∧ (0 ∈ Set.Icc (0 : ℝ) 1) at hb
    exact (not_le_of_gt h₁) hb.1.2
