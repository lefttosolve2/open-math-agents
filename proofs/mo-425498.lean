import OMAStatements.S_mo_425498

open Set

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  constructor
  · intro a b x y hx₀ hx₁ hy₀ hy₁
    have onSegment (f : ℝ → ℝ) (hf : Continuous f)
        (h : a * x + b * y ∈ uIcc (f 0) (f 1)) :
        ∃ t ∈ Icc (0 : ℝ) 1, f t = a * x + b * y := by
      simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
        (intermediate_value_uIcc hf.continuousOn h)
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · obtain ⟨t, ht, he⟩ := onSegment (fun t => a * t + b * t) (by fun_prop) (by
        simp only [mul_zero, add_zero, mul_one]
        rw [uIcc_of_le (add_nonneg ha hb)]
        exact ⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀),
          add_le_add (by simpa using mul_le_mul_of_nonneg_left hx₁ ha)
            (by simpa using mul_le_mul_of_nonneg_left hy₁ hb)⟩)
      exact ⟨t, t, ht.1, ht.2, ht.1, ht.2, Or.inl rfl, he⟩
    · obtain ⟨t, ht, he⟩ := onSegment (fun t => a * t + b * (1 - t)) (by fun_prop) (by
        simp only [mul_zero, zero_add, sub_zero, mul_one, sub_self, add_zero]
        rw [uIcc_of_le (hb.trans ha)]
        constructor
        · linarith [mul_nonneg ha hx₀, mul_le_mul_of_nonpos_left hy₁ hb]
        · linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_nonpos_of_nonpos_of_nonneg hb hy₀])
      exact ⟨t, 1 - t, ht.1, ht.2, by linarith [ht.2], by linarith [ht.1],
        Or.inr (by ring), he⟩
    · obtain ⟨t, ht, he⟩ := onSegment (fun t => a * t + b * (1 - t)) (by fun_prop) (by
        simp only [mul_zero, zero_add, sub_zero, mul_one, sub_self, add_zero]
        rw [uIcc_comm, uIcc_of_le (ha.trans hb)]
        constructor
        · linarith [mul_le_mul_of_nonpos_left hx₁ ha, mul_nonneg hb hy₀]
        · linarith [mul_nonpos_of_nonpos_of_nonneg ha hx₀, mul_le_mul_of_nonneg_left hy₁ hb])
      exact ⟨t, 1 - t, ht.1, ht.2, by linarith [ht.2], by linarith [ht.1],
        Or.inr (by ring), he⟩
    · obtain ⟨t, ht, he⟩ := onSegment (fun t => a * t + b * t) (by fun_prop) (by
        simp only [mul_zero, add_zero, mul_one]
        rw [uIcc_comm, uIcc_of_le (add_nonpos ha hb)]
        constructor
        · linarith [mul_le_mul_of_nonpos_left hx₁ ha, mul_le_mul_of_nonpos_left hy₁ hb]
        · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hx₀)
            (mul_nonpos_of_nonpos_of_nonneg hb hy₀))
      exact ⟨t, t, ht.1, ht.2, ht.1, ht.2, Or.inl rfl, he⟩
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
