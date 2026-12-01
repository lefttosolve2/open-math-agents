import OMAStatements.S_arxiv_1809_04186
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_04186.main := by
  intro n m k hnk V A
  have hA : A = !![2 * n, 2 * m - 1; 2 * m - 1, 2 * k] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, V, OMA.S_arxiv_1809_04186.seifertMatrix] <;> ring
  have hinv : A⁻¹ = -!![2 * k, 1 - 2 * m; 1 - 2 * m, 2 * n] := by
    rw [hA]
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination (-4 : ℚ) * hnk | ring
  refine ⟨hinv, fun x y => ?_⟩
  intro v linking
  have hlink : linking = 2 * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2) := by
    simp only [linking, v, hinv]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  refine ⟨hlink, fun hn hk => ?_⟩
  rw [hlink]
  have key : k * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2)
      = (k * x - m * y) * (k * x - (m - 1) * y) := by
    linear_combination y ^ 2 * hnk
  constructor
  · intro h
    have h2 : k * (k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2) = 0 := by
      have : k * x ^ 2 + (1 - 2 * m) * x * y + n * y ^ 2 = 0 := by linarith
      rw [this, mul_zero]
    rw [key] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · left
      linarith
    · right
      linarith
  · intro h
    have h2 : (k * x - m * y) * (k * x - (m - 1) * y) = 0 := by
      rcases h with h | h
      · rw [h, sub_self, zero_mul]
      · rw [h, sub_self, mul_zero]
    rw [← key] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_left hk
    rw [h3, mul_zero]
