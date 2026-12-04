import OMAStatements.S_arxiv_1809_04186
import Mathlib

open OMA.S_arxiv_1809_04186 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_04186.main := by
  intro n m k h V A
  have hinv : A⁻¹ = -!![2 * k, 1 - 2 * m; 1 - 2 * m, 2 * n] := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, V, seifertMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination (-4:ℚ) * h
  refine ⟨hinv, fun x y => ?_⟩
  intro v linking
  have hl : linking = 2 * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2) := by
    simp only [linking, v, hinv]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  refine ⟨hl, fun hn hk => ?_⟩
  rw [hl]
  have fac : k * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2) = (k*x - m*y)*(k*x-(m-1)*y) := by
    linear_combination y^2 * h
  constructor
  · intro h0
    have : (k*x - m*y)*(k*x-(m-1)*y) = 0 := by rw [← fac]; linear_combination k/2 * h0
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · intro hc
    have : (k*x - m*y)*(k*x-(m-1)*y) = 0 := by rcases hc with hc | hc <;> rw [hc] <;> ring
    rw [← fac] at this
    have := (mul_eq_zero.1 this).resolve_left hk
    linear_combination 2 * this
