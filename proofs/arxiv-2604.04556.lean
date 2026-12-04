import OMAStatements.S_arxiv_2604_04556

namespace OMA.P_arxiv_2604_04556

open OMA.S_arxiv_2604_04556

theorem solution : type_of% @OMA.S_arxiv_2604_04556.main := by
  intro k hk
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [modularS, Matrix.conjTranspose_apply, star_div₀, Complex.star_def,
    Complex.conj_ofReal]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hsqrt_sq : (Real.sqrt k : ℂ) * (Real.sqrt k : ℂ) = (k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hk_pos.le, Complex.ofReal_natCast]
  have hterm : ∀ x : ZMod k,
      ZMod.stdAddChar (a * x) / (Real.sqrt k : ℂ) *
        ((starRingEnd ℂ) (ZMod.stdAddChar (b * x)) / (Real.sqrt k : ℂ)) =
      (k : ℂ)⁻¹ * ZMod.stdAddChar ((a - b) * x) := by
    intro x
    rw [div_mul_div_comm, hsqrt_sq, div_eq_inv_mul]
    congr 1
    have hconj : (starRingEnd ℂ) (ZMod.stdAddChar (b * x)) = ZMod.stdAddChar (-(b * x)) := by
      have hunit : ZMod.stdAddChar (b * x) * (starRingEnd ℂ) (ZMod.stdAddChar (b * x)) = 1 := by
        have hnorm : ‖ZMod.stdAddChar (b * x)‖ = 1 := by
          have hpow : (ZMod.stdAddChar (b * x)) ^ k = 1 := by
            rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
              AddChar.map_zero_eq_one]
          have hnpow : ‖ZMod.stdAddChar (b * x)‖ ^ k = 1 ^ k := by
            rw [← norm_pow, hpow, norm_one, one_pow]
          exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne k)).mp hnpow
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
          Complex.ofReal_one]
      have hinv : ZMod.stdAddChar (b * x) * ZMod.stdAddChar (-(b * x)) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      exact mul_left_cancel₀ (by intro h; rw [h, zero_mul] at hinv; exact zero_ne_one hinv)
        (hunit.trans hinv.symm)
    rw [hconj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : (∑ x : ZMod k, ZMod.stdAddChar ((a - b) * x)) = if a - b = 0 then (k : ℂ) else 0 := by
    split_ifs with h
    · simp only [h, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar k h)
  rw [hsum]
  have hsub : a - b = 0 ↔ a = b := sub_eq_zero
  simp only [hsub]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k))
  · rw [mul_zero]

end OMA.P_arxiv_2604_04556

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04556.main :=
  OMA.P_arxiv_2604_04556.solution
