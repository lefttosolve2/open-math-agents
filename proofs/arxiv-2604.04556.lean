import OMAStatements.S_arxiv_2604_04556

-- Problem: arxiv-2604.04556
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04556.main := by
  intro k _
  rw [Matrix.mem_unitaryGroup_iff]
  ext a c
  have hk : ((Real.sqrt k : ℝ) : ℂ) * ((Real.sqrt k : ℝ) : ℂ) = (k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg k)]
    simp
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  have hterm : ∀ b : ZMod k, OMA.S_arxiv_2604_04556.modularS k a b * star (OMA.S_arxiv_2604_04556.modularS k c b) =
      ZMod.stdAddChar (b * (a - c)) / (k : ℂ) := by
    intro b
    simp only [OMA.S_arxiv_2604_04556.modularS]
    rw [star_div₀, ← starRingEnd_apply, ← starRingEnd_apply, Complex.conj_ofReal,
      ← AddChar.map_neg_eq_conj, div_mul_div_comm, hk, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply, hterm]
  rw [← Finset.sum_div, AddChar.sum_mulShift (a - c) (ZMod.isPrimitive_stdAddChar k),
    Matrix.one_apply]
  by_cases h : a = c
  · rw [if_pos (sub_eq_zero.2 h), if_pos h, ZMod.card]
    exact div_self hk0
  · rw [if_neg (fun h' => h (sub_eq_zero.1 h')), if_neg h]
    simp
