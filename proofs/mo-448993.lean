import OMAStatements.S_mo_448993

-- Proof against a statement another account has sent (pull request 140522); not merged yet.
-- f = 0 is symmetric. A unital module over M2(F2)^op on F2 gives s(r) = r . 1, a ring map to F2;
-- E11 = E12 E21 and E22 = E21 E12 get the same value, so s(1) = s(E11) + s(E22) = 0, not 1.

open OMA.S_mo_448993

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  refine ⟨0, fun x y => by simp, ⟨fun inst => ?_⟩⟩
  letI := inst
  let s : Aᵐᵒᵖ → K := fun r => r • (1 : K)
  have hmul : ∀ r t : Aᵐᵒᵖ, s (r * t) = s r * s t := by
    intro r t
    show (r * t) • (1 : K) = (r • (1 : K)) * (t • (1 : K))
    rw [mul_smul]
    generalize t • (1 : K) = z
    fin_cases z
    · exact (smul_zero r).trans (mul_zero _).symm
    · exact (mul_one _).symm
  have hadd : ∀ r t : Aᵐᵒᵖ, s (r + t) = s r + s t := fun r t => add_smul r t (1 : K)
  have hone : s 1 = 1 := one_smul _ _
  let E11 : A := !![1, 0; 0, 0]
  let E12 : A := !![0, 1; 0, 0]
  let E21 : A := !![0, 0; 1, 0]
  let E22 : A := !![0, 0; 0, 1]
  have h11 : E12 * E21 = E11 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E12, E21, Matrix.mul_apply, Fin.sum_univ_two]
  have h22 : E21 * E12 = E22 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E22, E12, E21, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : E11 + E22 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E22]
  have hs11 : s (MulOpposite.op E11) = s (MulOpposite.op E21) * s (MulOpposite.op E12) := by
    rw [← h11, MulOpposite.op_mul, hmul]
  have hs22 : s (MulOpposite.op E22) = s (MulOpposite.op E12) * s (MulOpposite.op E21) := by
    rw [← h22, MulOpposite.op_mul, hmul]
  have hsum : s (MulOpposite.op (1 : A)) = s (MulOpposite.op E11) + s (MulOpposite.op E22) := by
    rw [← h1, MulOpposite.op_add, hadd]
  rw [MulOpposite.op_one, hone, hs11, hs22, mul_comm (s (MulOpposite.op E12))] at hsum
  generalize s (MulOpposite.op E21) * s (MulOpposite.op E12) = z at hsum
  revert hsum
  fin_cases z <;> decide
