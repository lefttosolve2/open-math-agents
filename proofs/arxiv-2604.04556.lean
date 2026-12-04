import OMAStatements.S_arxiv_2604_04556

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04556.main := by
  intro k _
  rw [Matrix.mem_unitaryGroup_iff']
  ext c d
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have hk_nn : (0 : ℝ) ≤ k := le_of_lt hk_pos
  have hsq_nz : (Real.sqrt k : ℂ) ≠ 0 := by
    simp [Complex.ofReal_eq_zero, hk_pos.ne']
  have hsq : (Real.sqrt k : ℂ) * (Real.sqrt k : ℂ) = (k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hk_nn, Complex.ofReal_natCast]
  have hk_nz : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
    OMA.S_arxiv_2604_04556.modularS]
  have hterm : ∀ a : ZMod k,
      star (ZMod.stdAddChar (a * c) / (Real.sqrt k : ℂ)) *
        (ZMod.stdAddChar (a * d) / (Real.sqrt k : ℂ))
      = ZMod.stdAddChar (a * (d - c)) / (k : ℂ) := by
    intro a
    have hstar_sqk : (star (Real.sqrt k : ℂ) : ℂ) = (Real.sqrt k : ℂ) := by
      rw [Complex.star_def]; exact Complex.conj_ofReal _
    rw [star_div₀, hstar_sqk, div_mul_div_comm, hsq]
    congr 1
    have hneg := AddChar.map_neg_eq_conj (ZMod.stdAddChar (N := k)) (a * c)
    rw [show star (ZMod.stdAddChar (a * c) : ℂ) = starRingEnd ℂ (ZMod.stdAddChar (a * c)) from rfl,
        ← hneg, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm, ← Finset.sum_div]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar k)]
  rw [ZMod.card]
  by_cases hcd : c = d
  · rw [hcd]; simp [hk_nz]
  · have hdc : d - c ≠ 0 := fun h => hcd (sub_eq_zero.mp h).symm
    simp [hdc, hcd]
