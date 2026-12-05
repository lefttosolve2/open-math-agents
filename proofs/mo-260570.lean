import OMAStatements.S_mo_260570

lemma OMA.S_mo_260570.quarter_ne :
    ((1/4 : ℝ) : AddCircle (1:ℝ)) ≠ -((1/4 : ℝ) : AddCircle (1:ℝ)) := by
  intro h
  have h2 : (((1/4 : ℝ) + (1/4 : ℝ) : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_add]
    nth_rw 2 [h]
    exact add_neg_cancel _
  rw [AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨n, hn⟩ := h2
  simp at hn
  have : (2 * n : ℝ) = 1 := by linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_260570.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    exact Quotient.eq
  · refine ⟨(((1/4 : ℝ) : AddCircle (1:ℝ)), 0), ?_⟩
    intro h
    exact OMA.S_mo_260570.quarter_ne (congrArg Prod.fst h)
  · rintro ⟨a, b⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective b
    refine ⟨(((r/2 : ℝ) : AddCircle (1:ℝ)), ((s/2 : ℝ) : AddCircle (1:ℝ))), ?_⟩
    simp only [Prod.mk_sub_mk, Prod.neg_mk, sub_neg_eq_add, ← AddCircle.coe_add, add_halves]
  · rintro ⟨B, hB⟩
    have := hB (1, 0) (0, 1)
    simp [OMA.S_mo_260570.theta] at this
    omega
