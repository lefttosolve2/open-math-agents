import OMAStatements.S_mo_448993

open OMA.S_mo_448993 MulOpposite

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  refine ⟨0, ?_, ⟨?_⟩⟩
  · intro x y
    simp
  intro moduleAction
  let _ : Module Aᵐᵒᵖ K := moduleAction
  have twoValues : ∀ x : K, x = 0 ∨ x = 1 := by decide +kernel
  have squareZero (a : Aᵐᵒᵖ) (ha : a * a = 0) : a • (1 : K) = 0 := by
    rcases twoValues (a • (1 : K)) with h | h
    · exact h
    · have hzero : a • (a • (1 : K)) = 0 := by
        rw [← mul_smul, ha, zero_smul]
      exact (one_ne_zero (by simpa only [h] using hzero)).elim
  have offDiagonal (i j : Fin 2) (hij : j ≠ i) :
      op (Matrix.single i j (1 : K)) • (1 : K) = 0 := by
    apply squareZero
    change op (Matrix.single i j (1 : K) * Matrix.single i j 1) = op (0 : A)
    rw [Matrix.single_mul_single_of_ne (1 : K) i j i hij]
  let upper : A := Matrix.single 0 1 1
  let lower : A := Matrix.single 1 0 1
  have hUpper : op upper • (1 : K) = 0 := offDiagonal 0 1 (by decide)
  have hLower : op lower • (1 : K) = 0 := offDiagonal 1 0 (by decide)
  have hsum : op upper * op lower + op lower * op upper = (1 : Aᵐᵒᵖ) := by
    change op (lower * upper + upper * lower) = op (1 : A)
    apply congrArg op
    simp only [upper, lower, Matrix.single_mul_single_same, one_mul]
    rw [add_comm]
    simpa only [Fin.sum_univ_two] using (Matrix.sum_single_one (m := Fin 2) (α := K))
  have hzero : (1 : K) = 0 := calc
    1 = (1 : Aᵐᵒᵖ) • (1 : K) := (one_smul _ _).symm
    _ = (op upper * op lower + op lower * op upper) • (1 : K) := by rw [hsum]
    _ = 0 := by simp only [add_smul, mul_smul, hUpper, hLower, smul_zero, add_zero]
  exact one_ne_zero hzero
