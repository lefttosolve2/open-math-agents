import OMAStatements.S_arxiv_2202_11288
import Mathlib

-- Row i of the restriction has the entries 1/4, 1/2, 1/4 in the columns 2i, 2i+1, 2i+2, so the
-- Galerkin entry is 16 times a sum of nine weighted values of M; on the Toeplitz block these are
-- the values a(2(j - i) + k), k = -2, ..., 2, with the weights (1, 2, 1) * (1, 2, 1) = 1, 4, 6, 4, 1.

namespace OMA.P2202_11288

open OMA.S_arxiv_2202_11288

theorem R_eq (n : ℕ) (i : Fin n) (p : Fin (2 * n + 1)) :
    restriction n i p =
      (if p = ⟨2 * i.val, by omega⟩ then 1 / 4 else 0) +
      (if p = ⟨2 * i.val + 1, by omega⟩ then 1 / 2 else 0) +
      (if p = ⟨2 * i.val + 2, by omega⟩ then 1 / 4 else 0) := by
  unfold restriction
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

theorem sumR (n : ℕ) (i : Fin n) (f : Fin (2 * n + 1) → ℝ) :
    ∑ p, restriction n i p * f p =
      1 / 4 * f ⟨2 * i.val, by omega⟩ + 1 / 2 * f ⟨2 * i.val + 1, by omega⟩ +
        1 / 4 * f ⟨2 * i.val + 2, by omega⟩ := by
  simp only [R_eq, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

end OMA.P2202_11288

open OMA.S_arxiv_2202_11288 OMA.P2202_11288 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_11288.main := by
  intro n N a M hM i j hi hj
  unfold galerkin prolongation
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  have key : ∀ q : Fin (2 * n + 1), (∑ p, restriction n i p * M p q) * (2 * restriction n j q) =
      2 * (restriction n j q * ∑ p, restriction n i p * M p q) := fun q => by ring
  rw [Finset.sum_congr rfl (fun q _ => key q), ← Finset.mul_sum,
    sumR n j (fun q => ∑ p, restriction n i p * M p q)]
  simp only [sumR n i]
  rw [hM ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
  rw [hM ⟨2 * i.val, by omega⟩ ⟨2 * j.val+1, by omega⟩ (by simp only; omega) (by simp only; omega)]
  rw [hM ⟨2 * i.val, by omega⟩ ⟨2 * j.val+2, by omega⟩ (by simp only; omega) (by simp only; omega)]
  rw [hM ⟨2 * i.val+1, by omega⟩ ⟨2 * j.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
  rw [hM ⟨2 * i.val+1, by omega⟩ ⟨2 * j.val+1, by omega⟩ (by simp only; omega) (by simp only; omega)]
  rw [hM ⟨2 * i.val+1, by omega⟩ ⟨2 * j.val+2, by omega⟩ (by simp only; omega) (by simp only; omega)]
  rw [hM ⟨2 * i.val+2, by omega⟩ ⟨2 * j.val, by omega⟩ (by simp only; omega) (by simp only; omega)]
  rw [hM ⟨2 * i.val+2, by omega⟩ ⟨2 * j.val+1, by omega⟩ (by simp only; omega) (by simp only; omega)]
  rw [hM ⟨2 * i.val+2, by omega⟩ ⟨2 * j.val+2, by omega⟩ (by simp only; omega) (by simp only; omega)]
  push_cast
  ring_nf
