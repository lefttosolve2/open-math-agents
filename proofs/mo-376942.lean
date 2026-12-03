import OMAStatements.S_mo_376942
import Mathlib

namespace OMA.X_mo_376942
open OMA.S_mo_376942 Matrix

theorem minor_zero (y : ℕ → ℝ) (m : ℕ) : minor y m 0 = 1 := by
  simp [minor]

theorem minor_one (y : ℕ → ℝ) (m : ℕ) : minor y m 1 = 1 := by
  simp [minor, T]

abbrev blk (y : ℕ → ℝ) (m k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (T y).submatrix (fun i : Fin k => m + (i : ℕ)) (fun i : Fin k => m + (i : ℕ))

theorem T_far (y : ℕ → ℝ) (i j : ℕ) (h1 : i ≠ j) (h2 : i ≠ j + 1) (h3 : j ≠ i + 1) :
    T y i j = 0 := by
  simp only [T]
  rw [if_neg h1, if_neg h2, if_neg h3]

theorem lemA (y : ℕ → ℝ) (m k : ℕ) :
    (blk y m (k + 2)).submatrix Fin.succ Fin.succ = blk y (m + 1) (k + 1) := by
  ext i j
  simp only [blk, submatrix_apply, Fin.val_succ]
  congr 1 <;> ring

theorem lemB (y : ℕ → ℝ) (m k : ℕ) :
    ((blk y m (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).det = minor y (m + 2) k := by
  rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · have e1 : (blk y m (k + 2)).submatrix Fin.succ (Fin.succAbove 1) 0 0 = 1 := by
      simp [blk, T]
    have e2 : ((blk y m (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
        (Fin.succAbove 0) Fin.succ = blk y (m + 2) k := by
      ext i j
      simp only [blk, submatrix_apply, Fin.succAbove_zero, Fin.val_succ]
      have : ((Fin.succAbove (1 : Fin (k + 2)) j.succ : Fin (k + 2)) : ℕ) = (j : ℕ) + 2 := by
        rw [Fin.succAbove_of_le_castSucc]
        · simp
        · rw [Fin.le_def]; simp
      rw [this]
      congr 1 <;> ring
    rw [e1, e2]
    simp [minor]
  · intro i _
    have : (blk y m (k + 2)).submatrix Fin.succ (Fin.succAbove 1) i.succ 0 = 0 := by
      simp only [blk, submatrix_apply, Fin.val_succ, Fin.succAbove_zero]
      apply T_far <;> simp <;> omega
    rw [this]; simp

theorem top (y : ℕ → ℝ) (m k : ℕ) :
    minor y m (k + 2) = minor y (m + 1) (k + 1) - y m * minor y (m + 2) k := by
  change (blk y m (k + 2)).det = (blk y (m + 1) (k + 1)).det - y m * minor y (m + 2) k
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · rw [Fin.succAbove_zero, lemA, Fin.succ_zero_eq_one, lemB]
    have e0 : blk y m (k + 2) 0 0 = 1 := by simp [blk, T]
    have e1 : blk y m (k + 2) 0 1 = y m := by
      have h1 : ((1 : Fin (k + 2)) : ℕ) = 1 := Fin.val_one k
      simp only [blk, submatrix_apply, Fin.val_zero, h1]
      simp only [T]
      rw [if_neg (by omega), if_neg (by omega), if_pos trivial, add_zero]
    rw [e0, e1]
    simp
    ring
  · intro j _
    have : blk y m (k + 2) 0 j.succ.succ = 0 := by
      simp only [blk, submatrix_apply, Fin.val_succ, Fin.val_zero]
      apply T_far <;> omega
    rw [this]; simp

theorem bottom2 (y : ℕ → ℝ) (k : ℕ) : ∀ m,
    (minor y m (k + 2) = minor y m (k + 1) - y (m + k) * minor y m k) ∧
    (minor y m (k + 3) = minor y m (k + 2) - y (m + (k + 1)) * minor y m (k + 1)) := by
  induction k with
  | zero =>
    intro m
    constructor
    · rw [top, minor_one, minor_one, minor_zero, minor_zero, add_zero]
    · have h1 := top y m 1
      have h2 := top y (m + 1) 0
      have h3 := top y m 0
      simp only [minor_one, minor_zero, zero_add, Nat.reduceAdd, add_zero] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      ring
  | succ k ih =>
    intro m
    refine ⟨(ih m).2, ?_⟩
    have A := top y m (k + 2)
    have B := (ih (m + 1)).2
    have C := (ih (m + 2)).1
    have D := top y m (k + 1)
    have E := top y m k
    rw [show m + 1 + (k + 1) = m + (k + 1 + 1) by ring] at B
    rw [show m + 2 + k = m + (k + 1 + 1) by ring] at C
    rw [show k + 1 + 3 = k + 2 + 2 by ring, show k + 1 + 2 = k + 1 + 2 by ring]
    rw [show k + 2 + 1 = k + 3 by ring] at A
    rw [show k + 1 + 1 = k + 2 by ring] at D B C ⊢
    linear_combination A + B - y m * C - D + y (m + (k + 2)) * E

theorem bottom (y : ℕ → ℝ) (m k : ℕ) :
    minor y m (k + 2) = minor y m (k + 1) - y (m + k) * minor y m k := (bottom2 y k m).1

theorem step (y : ℕ → ℝ) (hy : ∀ i, 1 ≤ i → 0 < y i) (m : ℕ) (hm : 1 ≤ m)
    (hP : ∀ k, 0 < minor y m k) : ∀ k, 0 < minor y (m + 1) k := by
  have E : ∀ j, 0 < minor y (m + 1) j ∧ 0 < minor y (m + 1) (j + 1) ∧
      minor y m (j + 2) * minor y (m + 1) j ≤ minor y (m + 1) (j + 1) * minor y m (j + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by rw [minor_zero]; norm_num, by rw [minor_one]; norm_num, ?_⟩
      rw [bottom, minor_zero, minor_one, minor_one, minor_zero, add_zero]
      have := hy m hm
      linarith
    | succ j ih =>
      obtain ⟨ha, hb, hineq⟩ := ih
      have h1 := bottom y (m + 1) j
      have h2 := bottom y m (j + 1)
      rw [show m + 1 + j = m + (j + 1) by ring] at h1
      have hyv := hy (m + (j + 1)) (by omega)
      have hc := hP (j + 1)
      have hd := hP (j + 2)
      have he := hP (j + 3)
      rw [show j + 1 + 2 = j + 3 by ring, show j + 1 + 1 = j + 2 by ring]
      rw [show j + 1 + 2 = j + 3 by ring, show j + 1 + 1 = j + 2 by ring] at h2
      have key : minor y m (j + 3) * minor y (m + 1) (j + 1) ≤
          minor y (m + 1) (j + 2) * minor y m (j + 2) := by
        rw [h1, h2]
        nlinarith [mul_le_mul_of_nonneg_left hineq hyv.le]
      refine ⟨hb, ?_, key⟩
      by_contra hneg
      have hneg := not_lt.mp hneg
      nlinarith [mul_pos he hb, mul_le_mul_of_nonneg_right hneg hd.le]
  exact fun k => (E k).1

end OMA.X_mo_376942

open OMA.S_mo_376942 OMA.X_mo_376942 in
theorem OMA.solution : type_of% @OMA.S_mo_376942.main := by
  intro y hy
  constructor
  · intro hpos
    have P1 : ∀ k, 0 < minor y 1 k := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [minor_zero]; norm_num
      · exact hpos k hk
    have Pall : ∀ m, 1 ≤ m → ∀ k, 0 < minor y m k := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact P1
      | succ m hm ih => exact step y hy m hm ih
    intro m n hm _
    exact Pall m hm _
  · intro h n hn
    have := h 1 n le_rfl hn
    rwa [Nat.sub_add_cancel hn] at this
