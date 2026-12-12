import OMAStatements.S_mo_256434

open Matrix OMA.S_mo_256434
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

/-- Eliminating the leading identity block transfers the input column
through exactly one transition. -/
private theorem eliminate (T : Matrix ι ι K) (B : Border ι K) (b : Matrix ι Unit K) :
    (extend T B).value b = B.value (T * b) := by
  let _ := B.ft
  let _ := B.de
  have h : (extend T B).A + (extend T B).L * b * (extend T B).R =
      fromBlocks 1 (b * B.R) (-(B.L * T)) B.A := by
    ext (i | i) (j | j) <;> simp [extend, Matrix.mul_apply, Matrix.one_apply]
  unfold Border.value
  rw [h, det_fromBlocks_one₁₁, Matrix.neg_mul, sub_neg_eq_add]
  simp only [Matrix.mul_assoc]

/-- An arbitrary input column takes the linear combination of tableau
sums over all possible inner shapes. -/
private theorem evaluate (d : YoungDiagram) (q t : K) (xs : List K)
    (b : Matrix (Shape d) Unit K) :
    (blocks d q t xs).value b = ∑ u : Shape d, skewP q t xs u * b u () := by
  induction xs generalizing b with
  | nil =>
    change (0 + (of fun (_ : Unit) (u : Shape d) =>
      if u = (⟨d, le_rfl⟩ : Shape d) then (1 : K) else 0) * b * (1 : Matrix Unit Unit K)).det = _
    simp [Matrix.det_unique, Matrix.mul_apply, skewP]
  | cons x xs ih =>
    rw [blocks, eliminate, ih]
    simp only [skewP, Matrix.mul_apply, of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring

private theorem tableau_det {d : YoungDiagram} (q t : K) (u : Shape d) (xs : List K) :
    skewP q t xs u = formula q t xs u := by
  unfold formula
  rw [evaluate]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_256434.main := by
  intro F inst q t outer inner
  exact ⟨tableau_det q t inner, fun n => tableau_det q t inner (principal t n)⟩
