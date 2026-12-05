import OMAStatements.S_mo_403044

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := by
  intro V
  refine ⟨fun v hv => ⟨(v.1, v.2.1), ?_, ?_⟩, fun v hv hv0 l h => ?_⟩
  · simp only [V, Set.mem_setOf_eq] at hv
    ext <;> simp <;> linarith
  · rintro ⟨a, b⟩ hab
    simp only [Prod.ext_iff] at hab
    ext <;> simp [hab.1, hab.2.1]
  · simp only [V, Set.mem_setOf_eq] at hv
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
    obtain ⟨h1, h2, h3⟩ := h
    apply hv0
    have hcube : v.1 = l ^ 3 * v.1 := by
      calc v.1 = l * v.2.1 := h2
      _ = l * (l * v.2.2) := by rw [h3]
      _ = l * (l * (l * v.1)) := by rw [h1]
      _ = l ^ 3 * v.1 := by ring
    have hl : v.1 = 0 ∨ l = 1 := by
      have h0 : (l - 1) * (l ^ 2 + l + 1) * v.1 = 0 := by linear_combination -hcube
      rcases mul_eq_zero.mp h0 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · right
          linarith
        · exfalso
          nlinarith [sq_nonneg (l + 1/2)]
      · left
        exact h
    rcases hl with h0 | rfl
    · have e3 : v.2.2 = 0 := by rw [h1, h0, mul_zero]
      have e2 : v.2.1 = 0 := by rw [h3, e3, mul_zero]
      ext <;> simp [h0, e2, e3]
    · have e1 : v.1 = 0 := by linarith
      ext <;> simp <;> linarith
