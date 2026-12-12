import OMAStatements.S_mo_256434

/- Crux: For every type K with a Field instance, every type ι with Fintype
and DecidableEq instances, every T : Matrix ι ι K, every B : Border ι K,
and every b : Matrix ι Unit K, (extend T B).value b = B.value (T * b). -/

open Matrix OMA.S_mo_256434
open scoped Classical

private theorem border_extend_value {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι K) (B : Border ι K) (b : Matrix ι Unit K) :
    (extend T B).value b = B.value (T * b) := by
  letI := B.ft
  letI := B.de
  let L : Matrix (ι ⊕ B.idx) ι K := of fun i j =>
    Sum.elim (fun a => (1 : Matrix ι ι K) a j) (fun _ => 0) i
  let R : Matrix Unit (ι ⊕ B.idx) K := of fun _ j =>
    Sum.elim (fun _ => 0) (B.R ()) j
  change (fromBlocks 1 0 (-(B.L * T)) B.A + L * b * R).det =
    (B.A + B.L * (T * b) * B.R).det
  have hborder : L * b * R = fromBlocks 0 (b * B.R) 0 0 := by
    ext i j
    cases i <;> cases j <;> simp [L, R, Matrix.mul_apply, Matrix.one_apply]
  rw [hborder, fromBlocks_add]
  simp only [add_zero, zero_add]
  have helim :
      fromBlocks (1 : Matrix ι ι K) 0 (B.L * T) (1 : Matrix B.idx B.idx K) *
          fromBlocks 1 (b * B.R) (-(B.L * T)) B.A =
        fromBlocks 1 (b * B.R) 0 (B.A + B.L * (T * b) * B.R) := by
    rw [fromBlocks_multiply]
    simp [add_comm, Matrix.mul_assoc]
  simpa only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one,
    one_mul, mul_one] using congrArg Matrix.det helim

private theorem blocks_value {K : Type} [Field K] (d : YoungDiagram) (q t : K)
    (xs : List K) (b : Matrix (Shape d) Unit K) :
    (blocks d q t xs).value b = ∑ u : Shape d, skewP q t xs u * b u () := by
  induction xs generalizing b with
  | nil =>
      change (0 + (of fun (_ : Unit) (u : Shape d) =>
        if u = (⟨d, le_rfl⟩ : Shape d) then (1 : K) else 0) *
        b * (1 : Matrix Unit Unit K)).det = _
      simp [Matrix.det_unique, Matrix.mul_apply, skewP, ite_mul]
  | cons x xs ih =>
      rw [blocks, border_extend_value, ih]
      simp only [Matrix.mul_apply, Matrix.of_apply, skewP, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_256434.main := by
  intro K _ q t d inner
  have h (xs : List K) : skewP q t xs inner = formula q t xs inner := by
    simp [formula, blocks_value, Matrix.of_apply, mul_ite]
  exact ⟨h, fun n => h (principal t n)⟩
