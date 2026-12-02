import OMAStatements.S_mo_159779
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  let I : Matrix (Fin n) (Fin n) ℂ := 1
  let P := fromBlocks I I I (-I)
  let Q := (1/2 : ℂ) • P
  let M := fromBlocks A B B A
  let D := fromBlocks (A+B) 0 0 (A-B)
  have hPQ : P * Q = 1 := by
    dsimp [Q,P,I]
    rw [Matrix.mul_smul, fromBlocks_multiply, fromBlocks_smul, ← fromBlocks_one]
    congr 1 <;> simp [smul_add, sub_eq_add_neg] <;> module
  have hQP : Q * P = 1 := by
    dsimp [Q]
    rw [Matrix.smul_mul]
    simpa only [Q, Matrix.mul_smul] using hPQ
  have hMD : M * P = P * D := by
    dsimp [M,P,D,I]
    simp [fromBlocks_multiply, sub_eq_add_neg, add_comm]
  have hm : M = (P * D) * Q := by rw [← hMD, Matrix.mul_assoc, hPQ, mul_one]
  have hc : M.charpoly = (A+B).charpoly * (A-B).charpoly := by
    rw [hm, charpoly_mul_comm, ← Matrix.mul_assoc, hQP, one_mul]
    exact charpoly_fromBlocks_zero₁₂ _ 0 _
  refine ⟨hc, fun μ ↦ ?_⟩
  rw [hc]
  simp [Polynomial.IsRoot, mul_eq_zero]
