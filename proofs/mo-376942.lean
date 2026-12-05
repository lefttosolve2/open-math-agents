import OMAStatements.S_mo_376942
import Mathlib
open OMA.S_mo_376942
namespace OMAAux_S_mo_376942

theorem main_aux :
    ∀ y : ℕ → ℝ, (∀ i, 1 ≤ i → 0 < y i) →
      ((∀ n, 1 ≤ n → 0 < minor y 1 n) ↔
        ∀ m n, 1 ≤ m → m ≤ n → 0 < minor y m (n - m + 1))  := by
  intro y hy
  have hT : ∀ i j, T y i j = if i = j then 1 else if i = j + 1 then 1 else if j = i + 1 then y i else 0 :=
    fun _ _ => rfl
  have h0 : ∀ m, minor y m 0 = 1 := fun m => Matrix.det_fin_zero
  have h1 : ∀ m, minor y m 1 = 1 := fun m => by
    show Matrix.det (Matrix.of fun i j : Fin 1 => T y (m+i) (m+j)) = 1
    rw [Matrix.det_fin_one, Matrix.of_apply, hT, if_pos rfl]
  have hrec : ∀ m k, minor y m (k+2) = minor y m (k+1) - y (m+k) * minor y m k := by
    intro m k
    have hm : ∀ n, minor y m n = (Matrix.of fun i j : Fin n => T y (m+i) (m+j)).det := fun n => rfl
    obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (k+2)) (Fin (k+2)) ℝ, M = Matrix.of fun i j : Fin (k+2) => T y (m+i) (m+j) :=
      ⟨_, rfl⟩
    have hMa : ∀ i j, M i j = T y (m+i) (m+j) := fun i j => by rw [hM]; rfl
    have e1 : M (Fin.last (k+1)) (Fin.last k).castSucc = 1 := by
      rw [hMa, hT]; simp only [Fin.val_last, Fin.val_castSucc]
      rw [if_neg (by omega), if_pos (by omega)]
    have e2 : M (Fin.last (k+1)) (Fin.last (k+1)) = 1 := by rw [hMa, hT, if_pos rfl]
    have e3 : M.submatrix (Fin.last (k+1)).succAbove (Fin.last (k+1)).succAbove
        = Matrix.of fun i j : Fin (k+1) => T y (m+i) (m+j) := by
      ext i j
      simp [hMa, Fin.succAbove_last]
    have e4 : (M.submatrix (Fin.last (k+1)).succAbove (Fin.last k).castSucc.succAbove).det
        = y (m+k) * (Matrix.of fun i j : Fin k => T y (m+i) (m+j)).det := by
      have hc : (Fin.last k).castSucc.succAbove (Fin.last k) = Fin.last (k+1) := by
        rw [Fin.succAbove_castSucc_self, Fin.succ_last]
      have hs : ∀ j : Fin k, (Fin.last k).castSucc.succAbove j.castSucc = j.castSucc.castSucc := fun j =>
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])
      rw [Matrix.det_succ_column _ (Fin.last k), Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
      · have hv : (M.submatrix (Fin.last (k+1)).succAbove (Fin.last k).castSucc.succAbove) (Fin.last k) (Fin.last k)
            = y (m+k) := by
          rw [Matrix.submatrix_apply, hc, hMa, hT, Fin.succAbove_last]
          simp only [Fin.val_last, Fin.val_castSucc]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hsub : (M.submatrix (Fin.last (k+1)).succAbove (Fin.last k).castSucc.succAbove).submatrix
            (Fin.last k).succAbove (Fin.last k).succAbove = Matrix.of fun i j : Fin k => T y (m+i) (m+j) := by
          ext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_last, hs, hMa, Matrix.of_apply, Fin.val_castSucc]
        rw [hv, hsub]
        have : (-1:ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := Even.neg_one_pow ⟨_, rfl⟩
        rw [this, one_mul]
      · intro i _
        have : (M.submatrix (Fin.last (k+1)).succAbove (Fin.last k).castSucc.succAbove) i.castSucc (Fin.last k) = 0 := by
          rw [Matrix.submatrix_apply, hc, hMa, hT, Fin.succAbove_last]
          simp only [Fin.val_last, Fin.val_castSucc]
          have := i.isLt
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [this, mul_zero, zero_mul]
    rw [hm, hm, hm, ← hM, Matrix.det_succ_row _ (Fin.last (k+1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Finset.sum_eq_zero, zero_add]
    · rw [e1, e2, e3, e4]
      have s1 : (-1:ℝ) ^ ((Fin.last (k+1) : ℕ) + ((Fin.last k).castSucc : ℕ)) = -1 :=
        Odd.neg_one_pow ⟨k, by simp only [Fin.val_last, Fin.val_castSucc]; omega⟩
      have s2 : (-1:ℝ) ^ ((Fin.last (k+1) : ℕ) + (Fin.last (k+1) : ℕ)) = 1 := Even.neg_one_pow ⟨_, rfl⟩
      rw [s1, s2]; ring
    · intro j _
      have : M (Fin.last (k+1)) j.castSucc.castSucc = 0 := by
        rw [hMa, hT]; simp only [Fin.val_last, Fin.val_castSucc]
        have := j.isLt
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [this, mul_zero, zero_mul]
  constructor
  swap
  · intro h n hn
    have := h 1 n le_rfl hn
    rwa [show n - 1 + 1 = n by omega] at this
  intro h
  have hall : ∀ m, 1 ≤ m → ∀ k, 0 < minor y m k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [h0]; exact one_pos
      · exact h k hk
    | succ m hm ih =>
      have hW : ∀ k, 0 < minor y m (k+1) * minor y (m+1) (k+1) - minor y m (k+2) * minor y (m+1) k := by
        intro k
        induction k with
        | zero =>
          rw [hrec m 0, h1, h1, h0, h0]
          have := hy m hm
          simpa using this
        | succ k ihk =>
          have e : minor y m (k+1+1) * minor y (m+1) (k+1+1) - minor y m (k+1+2) * minor y (m+1) (k+1)
              = y (m+k+1) * (minor y m (k+1) * minor y (m+1) (k+1) - minor y m (k+2) * minor y (m+1) k) := by
            rw [show k+1+2 = (k+1)+2 from rfl, hrec m (k+1), show k+1+1 = k+2 from rfl, hrec (m+1) k,
              show m+1+k = m+k+1 by omega, show m+(k+1) = m+k+1 by omega]
            ring
          rw [e]
          exact mul_pos (hy _ (by omega)) ihk
      intro k
      induction k with
      | zero => rw [h0]; exact one_pos
      | succ k ihk =>
        have h2 := hW k
        have h3 : 0 < minor y m (k+2) * minor y (m+1) k := mul_pos (ih _) ihk
        have h4 : 0 < minor y m (k+1) * minor y (m+1) (k+1) := by linarith
        exact pos_of_mul_pos_right h4 (ih _).le
  intro m n hm _
  exact hall m hm _
end OMAAux_S_mo_376942

theorem OMA.solution : type_of% @OMA.S_mo_376942.main := by exact @OMAAux_S_mo_376942.main_aux
