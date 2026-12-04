import OMAStatements.S_mo_376942
import Mathlib

-- Credit: @Oceanswave
/-! Positivity of all leading principal minors of the tridiagonal matrix `T(y)` with positive
superdiagonal entries `y` is equivalent to positivity of all contiguous principal minors.
We prove the three-term determinant recurrence by Laplace expansion along the last row and column,
and show by induction that the consecutive minor ratios starting at any `m ≥ 1` dominate the
corresponding leading minor ratios starting at `1`. -/

namespace OMA.S_mo_376942_Proof

open OMA.S_mo_376942

private lemma minor_zero (y : ℕ → ℝ) (m : ℕ) : minor y m 0 = 1 := by
  simp [minor]

private lemma minor_one (y : ℕ → ℝ) (m : ℕ) : minor y m 1 = 1 := by
  rw [minor, Matrix.det_fin_one]
  simp [T]

private lemma minor_succ_succ (y : ℕ → ℝ) (m k : ℕ) :
    minor y m (k + 2) = minor y m (k + 1) - y (m + k) * minor y m k := by
  let A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
    (T y).submatrix (fun i : Fin (k + 2) => m + (i : ℕ)) (fun i : Fin (k + 2) => m + (i : ℕ))
  change A.det = minor y m (k + 1) - y (m + k) * minor y m k
  rw [Matrix.det_succ_row A (Fin.last (k + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hzero :
      ∑ j : Fin k,
        (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (j.castSucc.castSucc : ℕ)) *
          A (Fin.last (k + 1)) j.castSucc.castSucc *
          (A.submatrix (Fin.last (k + 1)).succAbove j.castSucc.castSucc.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : (j : ℕ) < k := j.isLt
    have hA0 : A (Fin.last (k + 1)) j.castSucc.castSucc = 0 := by
      simp only [A, Matrix.submatrix_apply, T, Fin.val_last, Fin.val_castSucc]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hA0, mul_zero, zero_mul]
  have hsign1 : (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + (Fin.last (k + 1) : ℕ)) = 1 := by
    rw [Fin.val_last, ← two_mul, pow_mul]
    norm_num
  have hA1 : A (Fin.last (k + 1)) (Fin.last (k + 1)) = 1 := by
    simp [A, T]
  have hsub1 :
      A.submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove =
        (T y).submatrix (fun i : Fin (k + 1) => m + (i : ℕ))
          (fun i : Fin (k + 1) => m + (i : ℕ)) := by
    ext r c
    simp [A, Fin.succAbove_last]
  have hsign2 : (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + ((Fin.last k).castSucc : ℕ)) = -1 := by
    rw [Fin.val_last, Fin.val_castSucc, Fin.val_last,
      show k + 1 + k = 2 * k + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hA2 : A (Fin.last (k + 1)) (Fin.last k).castSucc = 1 := by
    simp only [A, Matrix.submatrix_apply, T, Fin.val_last, Fin.val_castSucc]
    rw [if_neg (by omega), if_pos (by omega)]
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    A.submatrix (Fin.last (k + 1)).succAbove (Fin.last k).castSucc.succAbove
  have hdetB : B.det = y (m + k) * minor y m k := by
    rw [Matrix.det_succ_column B (Fin.last k), Fin.sum_univ_castSucc]
    have hB0 :
        ∑ i : Fin k,
          (-1 : ℝ) ^ ((i.castSucc : ℕ) + (Fin.last k : ℕ)) * B i.castSucc (Fin.last k) *
            (B.submatrix i.castSucc.succAbove (Fin.last k).succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (i : ℕ) < k := i.isLt
      have hBi : B i.castSucc (Fin.last k) = 0 := by
        simp only [B, A, Matrix.submatrix_apply, T, Fin.succAbove_last,
          Fin.succAbove_castSucc_self, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hBi, mul_zero, zero_mul]
    have hBsign : (-1 : ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]
      norm_num
    have hBlast : B (Fin.last k) (Fin.last k) = y (m + k) := by
      simp only [B, A, Matrix.submatrix_apply, T, Fin.succAbove_last,
        Fin.succAbove_castSucc_self, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hBsub :
        B.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
          (T y).submatrix (fun i : Fin k => m + (i : ℕ))
            (fun i : Fin k => m + (i : ℕ)) := by
      ext r c
      simp only [B, A, Matrix.submatrix_apply, Fin.succAbove_last]
      rw [Fin.succAbove_castSucc_of_lt (Fin.last k) c.castSucc (Fin.castSucc_lt_last c)]
      simp
    rw [hB0, zero_add, hBsign, one_mul, hBlast, hBsub]
    rfl
  rw [hzero, zero_add, hsign1, hA1, hsub1, hsign2, hA2]
  change -1 * 1 * B.det + 1 * 1 * minor y m (k + 1) =
    minor y m (k + 1) - y (m + k) * minor y m k
  rw [hdetB]
  ring

private lemma pos_minor_of_leading (y : ℕ → ℝ) (hy : ∀ i, 1 ≤ i → 0 < y i)
    (hlead : ∀ n, 1 ≤ n → 0 < minor y 1 n) (m₀ k : ℕ) :
    0 < minor y (m₀ + 1) (k + 1) ∧
      minor y 1 (m₀ + k + 1) / minor y 1 (m₀ + k) * minor y (m₀ + 1) k ≤
        minor y (m₀ + 1) (k + 1) := by
  have hlead0 : ∀ j : ℕ, 0 < minor y 1 j := by
    intro j
    cases j with
    | zero => rw [minor_zero]; norm_num
    | succ j => exact hlead (j + 1) (by omega)
  let r : ℕ → ℝ := fun j => minor y 1 (j + 1) / minor y 1 j
  have hr_pos : ∀ j : ℕ, 0 < r j := fun j => div_pos (hlead0 (j + 1)) (hlead0 j)
  have hr_rec : ∀ j : ℕ, r (j + 1) = 1 - y (1 + j) / r j := by
    intro j
    have h1 : minor y 1 (j + 1) ≠ 0 := ne_of_gt (hlead0 (j + 1))
    dsimp only [r]
    rw [minor_succ_succ, sub_div, div_self h1, div_div_eq_mul_div]
  have hr_le : ∀ j : ℕ, r j ≤ 1 := by
    intro j
    cases j with
    | zero =>
      dsimp only [r]
      rw [minor_one, minor_zero, div_one]
    | succ j =>
      rw [hr_rec j]
      have hdiv : 0 < y (1 + j) / r j := div_pos (hy (1 + j) (by omega)) (hr_pos j)
      linarith
  change 0 < minor y (m₀ + 1) (k + 1) ∧
    r (m₀ + k) * minor y (m₀ + 1) k ≤ minor y (m₀ + 1) (k + 1)
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [minor_one]; norm_num
    · rw [minor_zero, minor_one, mul_one, add_zero]
      exact hr_le m₀
  | succ k ih =>
    rcases ih with ⟨hpos, hbound⟩
    have hle_div : minor y (m₀ + 1) k ≤ minor y (m₀ + 1) (k + 1) / r (m₀ + k) := by
      rw [le_div_iff₀ (hr_pos (m₀ + k)), mul_comm]
      exact hbound
    have hy_pos : 0 < y (1 + (m₀ + k)) := hy (1 + (m₀ + k)) (by omega)
    have hstep : r (m₀ + (k + 1)) * minor y (m₀ + 1) (k + 1) ≤ minor y (m₀ + 1) (k + 2) := by
      rw [minor_succ_succ, show m₀ + 1 + k = 1 + (m₀ + k) by omega,
        show m₀ + (k + 1) = (m₀ + k) + 1 by omega, hr_rec (m₀ + k)]
      have hmul : y (1 + (m₀ + k)) * minor y (m₀ + 1) k ≤
          y (1 + (m₀ + k)) * (minor y (m₀ + 1) (k + 1) / r (m₀ + k)) :=
        mul_le_mul_of_nonneg_left hle_div (le_of_lt hy_pos)
      have hring : (1 - y (1 + (m₀ + k)) / r (m₀ + k)) * minor y (m₀ + 1) (k + 1) =
          minor y (m₀ + 1) (k + 1) -
            y (1 + (m₀ + k)) * (minor y (m₀ + 1) (k + 1) / r (m₀ + k)) := by ring
      linarith
    exact ⟨lt_of_lt_of_le (mul_pos (hr_pos (m₀ + (k + 1))) hpos) hstep, hstep⟩

end OMA.S_mo_376942_Proof

theorem OMA.solution : type_of% @OMA.S_mo_376942.main := by
  intro y hy
  constructor
  · intro hlead m n hm hmn
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have h := (OMA.S_mo_376942_Proof.pos_minor_of_leading y hy hlead (m - 1) (n - m)).1
    rwa [hm_eq] at h
  · intro hall n hn
    have h := hall 1 n le_rfl hn
    rwa [Nat.sub_add_cancel hn] at h
