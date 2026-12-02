import OMAStatements.S_arxiv_2407_08048

open Matrix OMA.S_arxiv_2407_08048

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_08048.main := by
  intro d I _ _ P U hU
  have hu : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have conjugate (A B C : Matrix d d ℂ) :
      trace ((star U * A * U) * (star U * B * U) * (star U * C * U)) =
        trace (A * B * C) := by
    have hcancel (D : Matrix d d ℂ) : U * (star U * D) = D := by
      rw [← mul_assoc, hu, one_mul]
    simp only [mul_assoc, hcancel]
    rw [trace_mul_comm (star U)]
    simp only [mul_assoc, hu, mul_one]
  have htrans (A B C : Matrix d d ℂ) : trace (Aᵀ * Bᵀ * Cᵀ) = trace (C * B * A) := by
    rw [← transpose_mul, ← transpose_mul, trace_transpose]
    simp only [mul_assoc]
  constructor
  · unfold tripleProductField
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq, conjugate]
  · unfold tripleProductField
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq, conjugate, htrans]
    constructor <;> rintro ⟨i, j, k, h⟩ <;> exact ⟨k, j, i, h⟩
