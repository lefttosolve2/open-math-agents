import OMAStatements.S_mo_376942
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Expanding along the last row gives the continuant recurrence
-- D(m, k+2) = D(m, k+1) - y (m+k) D(m, k). With F = D(m, ·) all positive, the minors
-- G = D(m+1, ·) satisfy G(k) > 0 and G(k+1) F(k+1) ≥ G(k) F(k+2) by induction on k
-- (the ratio G(k+1)/G(k) dominates F(k+2)/F(k+1)); then induct on m.

namespace OMA.P376942

open OMA.S_mo_376942 Matrix

theorem minor_zero (y : ℕ → ℝ) (m : ℕ) : minor y m 0 = 1 := by
  simp [minor]

theorem minor_one (y : ℕ → ℝ) (m : ℕ) : minor y m 1 = 1 := by
  simp [minor, T]

theorem minor_rec (y : ℕ → ℝ) (m k : ℕ) :
    minor y m (k + 2) = minor y m (k + 1) - y (m + k) * minor y m k := by
  unfold minor
  rw [Matrix.det_succ_row _ (Fin.last (k + 1))]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hz : ∀ j : Fin k, (T y) (m + ((Fin.last (k + 1) : Fin (k + 2)) : ℕ))
      (m + ((j.castSucc.castSucc : Fin (k + 2)) : ℕ)) = 0 := by
    intro j
    have := j.isLt
    simp only [T, Fin.val_last, Fin.coe_castSucc]
    split_ifs <;> first | rfl | (exfalso; omega)
  simp only [submatrix_apply, hz, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  have e1 : (T y) (m + ((Fin.last (k + 1) : Fin (k + 2)) : ℕ))
      (m + (((Fin.last k).castSucc : Fin (k + 2)) : ℕ)) = 1 := by
    simp only [T, Fin.val_last, Fin.coe_castSucc]
    split_ifs <;> first | rfl | (exfalso; omega)
  have e2 : (T y) (m + ((Fin.last (k + 1) : Fin (k + 2)) : ℕ))
      (m + ((Fin.last (k + 1) : Fin (k + 2)) : ℕ)) = 1 := by
    simp [T]
  rw [e1, e2]
  -- the j = last term
  have hlast : ((T y).submatrix (fun i : Fin (k + 2) => m + (i : ℕ))
      (fun i : Fin (k + 2) => m + (i : ℕ))).submatrix (Fin.last (k + 1)).succAbove
        (Fin.last (k + 1)).succAbove =
      (T y).submatrix (fun i : Fin (k + 1) => m + (i : ℕ)) (fun i : Fin (k + 1) => m + (i : ℕ)) := by
    ext i j
    simp [Fin.succAbove_last]
  -- the j = last - 1 term: expand along its last column
  set B := ((T y).submatrix (fun i : Fin (k + 2) => m + (i : ℕ))
      (fun i : Fin (k + 2) => m + (i : ℕ))).submatrix (Fin.last (k + 1)).succAbove
        ((Fin.last k).castSucc).succAbove with hB
  have hBdet : B.det = y (m + k) * ((T y).submatrix (fun i : Fin k => m + (i : ℕ))
      (fun i : Fin k => m + (i : ℕ))).det := by
    rw [Matrix.det_succ_column B (Fin.last k), Fin.sum_univ_castSucc]
    have hz2 : ∀ i : Fin k, B i.castSucc (Fin.last k) = 0 := by
      intro i
      have := i.isLt
      simp only [hB, submatrix_apply, Fin.succAbove_last, Fin.coe_castSucc]
      rw [Fin.succAbove_of_le_castSucc _ _ (le_refl _)]
      simp only [T, Fin.val_succ, Fin.val_last, Fin.coe_castSucc]
      split_ifs <;> first | rfl | (exfalso; omega)
    simp only [hz2, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have hB1 : B (Fin.last k) (Fin.last k) = y (m + k) := by
      simp only [hB, submatrix_apply, Fin.succAbove_last, Fin.coe_castSucc]
      rw [Fin.succAbove_of_le_castSucc _ _ (le_refl _)]
      simp only [T, Fin.val_succ, Fin.val_last]
      split_ifs <;> first | omega | rfl
    have hB2 : B.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
        (T y).submatrix (fun i : Fin k => m + (i : ℕ)) (fun i : Fin k => m + (i : ℕ)) := by
      ext i j
      simp only [hB, submatrix_apply, Fin.succAbove_last, Fin.coe_castSucc]
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using j.isLt)]
      simp
    rw [hB1, hB2, Fin.val_last, ← two_mul, pow_mul]
    simp
  rw [hlast, hBdet]
  simp only [Fin.val_last, Fin.coe_castSucc]
  rw [show (-1 : ℝ) ^ (k + 1 + k) = -1 by
    rw [show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_mul]; simp,
    show (-1 : ℝ) ^ (k + 1 + (k + 1)) = 1 by
    rw [show k + 1 + (k + 1) = 2 * (k + 1) by ring, pow_mul]; simp]
  ring

theorem step (y : ℕ → ℝ) (hy : ∀ i, 1 ≤ i → 0 < y i) (m : ℕ) (hm : 1 ≤ m)
    (hF : ∀ k, 0 < minor y m k) :
    ∀ k, 0 < minor y (m + 1) k ∧
      minor y (m + 1) k * minor y m (k + 2) ≤ minor y (m + 1) (k + 1) * minor y m (k + 1) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by rw [minor_zero]; norm_num, ?_⟩
    rw [minor_zero, minor_one, minor_rec, minor_one, minor_zero]
    have := hy m hm
    simp only [add_zero]
    linarith
  | succ k ih =>
    obtain ⟨hG, hc⟩ := ih
    have hF2 := hF (k + 2)
    have hF1 := hF (k + 1)
    have hG1 : 0 < minor y (m + 1) (k + 1) := by
      by_contra hneg
      have hneg := not_lt.1 hneg
      nlinarith [mul_pos hG hF2, mul_nonpos_of_nonpos_of_nonneg hneg hF1.le]
    refine ⟨hG1, ?_⟩
    rw [minor_rec y m (k + 1), minor_rec y (m + 1) k]
    have hy' := hy (m + (k + 1)) (by omega)
    rw [show m + 1 + k = m + (k + 1) by ring]
    nlinarith [mul_nonneg hy'.le (sub_nonneg.2 hc)]

theorem allpos (y : ℕ → ℝ) (hy : ∀ i, 1 ≤ i → 0 < y i)
    (h : ∀ n, 1 ≤ n → 0 < minor y 1 n) : ∀ m, 1 ≤ m → ∀ k, 0 < minor y m k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, minor_zero]; norm_num
    · exact h k hk
  | succ m hm ih =>
    intro k
    exact (step y hy m hm ih k).1

end OMA.P376942

open OMA.S_mo_376942 OMA.P376942 in
theorem OMA.solution : type_of% @OMA.S_mo_376942.main := by
  intro y hy
  constructor
  · intro h m n hm _
    exact allpos y hy h m hm _
  · intro h n hn
    have := h 1 n le_rfl hn
    rwa [show n - 1 + 1 = n by omega] at this
