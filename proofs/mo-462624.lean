import OMAStatements.S_mo_462624
import Mathlib

open Matrix OMA.S_mo_462624

theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  let A : Matrix (Fin n) Unit ℝ := Matrix.of fun i _ => a i
  have hM : M n a B = fromBlocks 1 0 (fromRows A 0) (fromBlocks 1 B 0 1) := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> rfl
  have hcalc : (M n a B).transpose * Ω n * M n a B =
      fromBlocks 0 (fromCols 0 (-A.transpose)) (fromRows 0 A)
        (fromBlocks 0 (-1) 1 (B - B.transpose)) := by
    simp [hM, Ω, fromBlocks_transpose, fromBlocks_multiply, transpose_fromRows,
      fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, fromCols_mul_fromRows, sub_eq_add_neg]
  rw [hcalc]
  constructor
  · intro h
    have ha : a = 0 := by
      funext i
      have he := congrFun (congrFun h (Sum.inr (Sum.inr i))) (Sum.inl ())
      simpa [Ω, A] using he
    have hB : B - B.transpose = 0 := by
      ext i j
      have he := congrFun (congrFun h (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
      simpa [Ω] using he
    exact ⟨ha, (sub_eq_zero.mp hB).symm⟩
  · rintro ⟨rfl, hB⟩
    have hA : A = 0 := by ext i j; simp [A]
    simp [Ω, hA, hB]
