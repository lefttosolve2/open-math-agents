import OMAStatements.S_mse_1767411
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1767411.main := by
  intro n A B hA hB hAB
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.add_mulVec, add_eq_zero_iff_eq_neg, ← Matrix.neg_mulVec] at hv
  have hc0 : Commute A B := hAB
  have hc : Commute A (-B) := hc0.neg_right
  have hpow : ∀ k : ℕ, Matrix.mulVec (A ^ k) v = Matrix.mulVec ((-B) ^ k) v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_mulVec, (hc.pow_left k).eq,
        ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_mulVec, ← pow_succ']
  have h3 := hpow 3
  rw [hA, Matrix.one_mulVec, Odd.neg_pow (show Odd 3 from ⟨1, by norm_num⟩) B, Matrix.neg_mulVec] at h3
  have h3' : Matrix.mulVec (B ^ 3) v = -v := by
    have := congrArg Neg.neg h3
    rw [neg_neg] at this
    exact this.symm
  have hB6 : B ^ (3 + 3) = B := by
    rw [show 3 + 3 = 5 + 1 from rfl, pow_succ', hB, mul_one]
  have hBv : Matrix.mulVec B v = v := by
    have e : Matrix.mulVec (B ^ (3 + 3)) v = Matrix.mulVec (B ^ 3) (Matrix.mulVec (B ^ 3) v) := by
      rw [Matrix.mulVec_mulVec, pow_add]
    rw [hB6] at e
    rw [e, h3', Matrix.mulVec_neg, h3', neg_neg]
  have hBk : ∀ k : ℕ, Matrix.mulVec (B ^ k) v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hBv, ih]
  rw [hBk 3] at h3
  exact hv0 (by
    funext i
    have := congrFun h3 i
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]
    linarith)
