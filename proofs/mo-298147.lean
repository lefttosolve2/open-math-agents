import OMAStatements.S_mo_298147

/-!
# Proof of mo-298147

We decompose `A = C + R` where `C = fixedPart A k` and `R = rowPart A k`.
Since `R` is supported only on entries `(k, j)` with `j ≠ k`, we have `R * R = 0`
and `(R * C * R) i i = 0` for every `i`. Expanding `(C + R) ^ 3` shows that the
diagonal of `A ^ 3` coincides with the diagonal of `C ^ 3 + C ^ 2 * R + C * R * C + R * C ^ 2`.
-/

open OMA.S_mo_298147

theorem OMA.solution : type_of% @OMA.S_mo_298147.main := by
  intro n A k b _
  dsimp only
  set C := fixedPart A k
  set R := rowPart A k
  have hCR : A = C + R := by
    ext i j
    simp only [C, R, fixedPart, rowPart, Matrix.add_apply]
    split_ifs <;> omega
  have hRR : R * R = 0 := by
    ext i j
    simp only [R, rowPart, Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : m = k <;> simp [hm]
  have hRCR : ∀ i, (R * C * R) i i = 0 := by
    intro i
    simp only [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hi : i = k
    · simp [R, rowPart, hi]
    · have h0 : (∑ l, R i l * C l m) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        simp [R, rowPart, hi]
      rw [h0, zero_mul]
  have h2 : (C + R) ^ 2 = C ^ 2 + C * R + R * C := by
    rw [sq, add_mul, mul_add, mul_add, hRR, add_zero, ← sq]
  have h3 : A ^ 3 = C ^ 3 + C * R * C + R * C ^ 2 + C ^ 2 * R + R * C * R := by
    rw [hCR, pow_succ, h2, mul_add, add_mul, add_mul, add_mul, add_mul]
    rw [← pow_succ, mul_assoc C R R, hRR, mul_zero, add_zero, mul_assoc R C C, ← sq]
    simp only [add_assoc]
  rw [funext_iff]
  constructor <;> intro h i
  · have hi := h i
    simp only [Matrix.diag_apply, h3, Matrix.add_apply, hRCR] at hi ⊢
    omega
  · have hi := h i
    simp only [Matrix.diag_apply, h3, Matrix.add_apply, hRCR] at hi ⊢
    omega
