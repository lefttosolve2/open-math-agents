import OMAStatements.S_mo_376942
import Mathlib

open OMA.S_mo_376942

theorem OMA.detB376942 {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (h2 : ∀ i : Fin k, A (Fin.castSucc (Fin.castSucc i)) (Fin.last (k + 1)) = 0) :
    (A.submatrix Fin.castSucc (Fin.castSucc (Fin.last k)).succAbove).det
      = A (Fin.castSucc (Fin.last k)) (Fin.last (k + 1))
        * (A.submatrix (fun i : Fin k => Fin.castSucc (Fin.castSucc i))
            (fun i : Fin k => Fin.castSucc (Fin.castSucc i))).det := by
  have hlast : (Fin.castSucc (Fin.last k)).succAbove (Fin.last k) = Fin.last (k + 1) := by
    rw [Fin.succAbove_castSucc_self, Fin.succ_last]
  have hcs : ∀ i : Fin k, (Fin.castSucc (Fin.last k)).succAbove (Fin.castSucc i)
      = Fin.castSucc (Fin.castSucc i) := by
    intro i
    apply Fin.succAbove_of_castSucc_lt
    rw [Fin.castSucc_lt_castSucc_iff]
    exact Fin.castSucc_lt_last i
  rw [Matrix.det_succ_column _ (Fin.last k), Fin.sum_univ_castSucc]
  simp only [Matrix.submatrix_apply, hlast, h2, mul_zero, zero_mul, Finset.sum_const_zero,
    zero_add, Fin.succAbove_last, Matrix.submatrix_submatrix]
  rw [Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  have hfun : (Fin.castSucc (Fin.last k)).succAbove ∘ Fin.castSucc
      = fun i : Fin k => Fin.castSucc (Fin.castSucc i) := funext hcs
  rw [hfun]
  rfl

theorem OMA.det376942 {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (h1 : ∀ j : Fin k, A (Fin.last (k + 1)) (Fin.castSucc (Fin.castSucc j)) = 0)
    (h2 : ∀ i : Fin k, A (Fin.castSucc (Fin.castSucc i)) (Fin.last (k + 1)) = 0) :
    A.det = A (Fin.last (k + 1)) (Fin.last (k + 1)) * (A.submatrix Fin.castSucc Fin.castSucc).det
      - A (Fin.last (k + 1)) (Fin.castSucc (Fin.last k))
        * A (Fin.castSucc (Fin.last k)) (Fin.last (k + 1))
        * (A.submatrix (fun i : Fin k => Fin.castSucc (Fin.castSucc i))
            (fun i : Fin k => Fin.castSucc (Fin.castSucc i))).det := by
  rw [Matrix.det_succ_row A (Fin.last (k + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.succAbove_last,
    OMA.detB376942 A h2]
  rw [Even.neg_one_pow ⟨_, rfl⟩, Odd.neg_one_pow]
  · ring
  · simp only [Fin.val_last, Fin.val_castSucc]
    exact ⟨k, by ring⟩

theorem OMA.rec376942 (y : ℕ → ℝ) (m k : ℕ) :
    minor y m (k + 2) = minor y m (k + 1) - y (m + k) * minor y m k := by
  have e1 : T y (m + (k + 1)) (m + (k + 1)) = 1 := by
    unfold T
    rw [if_pos rfl]
  have e2 : T y (m + (k + 1)) (m + k) = 1 := by
    unfold T
    rw [if_neg (by omega), if_pos (by omega)]
  have e3 : T y (m + k) (m + (k + 1)) = y (m + k) := by
    unfold T
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  unfold minor
  rw [OMA.det376942]
  · show T y (m + (k + 1)) (m + (k + 1))
        * ((T y).submatrix (fun i : Fin (k + 1) => m + (i : ℕ))
            (fun i : Fin (k + 1) => m + (i : ℕ))).det
      - T y (m + (k + 1)) (m + k) * T y (m + k) (m + (k + 1))
        * ((T y).submatrix (fun i : Fin k => m + (i : ℕ)) (fun i : Fin k => m + (i : ℕ))).det
      = _
    rw [e1, e2, e3]
    ring
  · intro j
    show T y (m + (k + 1)) (m + (j : ℕ)) = 0
    have := j.isLt
    unfold T
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro j
    show T y (m + (j : ℕ)) (m + (k + 1)) = 0
    have := j.isLt
    unfold T
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem OMA.zero376942 (y : ℕ → ℝ) (m : ℕ) : minor y m 0 = 1 := by
  unfold minor
  simp

theorem OMA.one376942 (y : ℕ → ℝ) (m : ℕ) : minor y m 1 = 1 := by
  unfold minor
  simp [T]

theorem OMA.step376942 (y : ℕ → ℝ) (m : ℕ) (hy : ∀ i, m ≤ i → 0 < y i)
    (hm : ∀ k, 0 < minor y m k) :
    ∀ k, 0 < minor y (m + 1) k ∧
      minor y m (k + 2) * minor y (m + 1) k ≤ minor y (m + 1) (k + 1) * minor y m (k + 1) := by
  intro k
  induction k with
  | zero =>
    rw [OMA.zero376942, OMA.one376942, OMA.one376942, OMA.rec376942 y m 0, OMA.one376942,
      OMA.zero376942]
    have := hy m le_rfl
    constructor
    · norm_num
    · simp only [add_zero]
      linarith
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h3 := hm (k + 2)
    have h4 := hm (k + 1)
    have hprod : 0 < minor y (m + 1) (k + 1) * minor y m (k + 1) :=
      lt_of_lt_of_le (mul_pos h3 ih1) ih2
    have hpos : 0 < minor y (m + 1) (k + 1) := by
      by_contra hn
      rw [not_lt] at hn
      nlinarith [mul_nonneg (neg_nonneg.2 hn) h4.le]
    refine ⟨hpos, ?_⟩
    have hidx : m + 1 + k = m + (k + 1) := by omega
    rw [show k + 1 + 2 = (k + 1) + 2 from rfl, OMA.rec376942 y m (k + 1),
      show k + 1 + 1 = k + 2 from rfl, OMA.rec376942 y (m + 1) k, hidx]
    have hyy := hy (m + (k + 1)) (by omega)
    nlinarith [mul_nonneg hyy.le (sub_nonneg.2 ih2)]

theorem OMA.solution : type_of% @OMA.S_mo_376942.main := by
  intro y hy
  constructor
  · intro h
    have key : ∀ j m, m = j + 1 → ∀ k, 0 < minor y m k := by
      intro j
      induction j with
      | zero =>
        intro m hm k
        subst hm
        rcases Nat.eq_zero_or_pos k with hk | hk
        · rw [hk, OMA.zero376942]
          norm_num
        · exact h k hk
      | succ j ih =>
        intro m hm k
        subst hm
        exact (OMA.step376942 y (j + 1) (fun i hi => hy i (by omega)) (ih (j + 1) rfl) k).1
    intro m n hm hmn
    exact key (m - 1) m (by omega) _
  · intro h n hn
    have h1 := h 1 n le_rfl hn
    rwa [show n - 1 + 1 = n by omega] at h1
