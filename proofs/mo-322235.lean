import OMAStatements.S_mo_322235
import Mathlib

/-! Proof: induction on k with (k+1) C(y,k+1) = C(y,k) (y - k) and the product rule; the derivative
recursion closes by (x - k) C(x-j-1, k-j-1) = (k-j) C(x-j-1, k-j) and the hockey-stick identity
C(x,k) = sum_{j<=k} C(x-j-1, k-j) (Pascal's rule `Ring.choose_succ_succ`). -/

open Finset

private lemma rec1 (y : ℝ) (m : ℕ) : ((m : ℝ) + 1) * Ring.choose y (m + 1) = Ring.choose y m * (y - m) := by
  have h := Ring.choose_smul_choose y (Nat.le_succ m)
  have e : m.succ - m = 1 := by omega
  rw [Nat.choose_succ_self_right, e, Ring.choose_one_right] at h
  rw [← h, nsmul_eq_mul]; push_cast; ring

private lemma hockey (k : ℕ) : ∀ x : ℝ,
    Ring.choose x k = ∑ j ∈ range (k + 1), Ring.choose (x - ((j : ℝ) + 1)) (k - j) := by
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [sum_range_succ']
    have e : ∑ j ∈ range (k + 1), Ring.choose (x - (((j + 1 : ℕ) : ℝ) + 1)) (k + 1 - (j + 1))
        = Ring.choose (x - 1) k := by
      rw [ih (x - 1)]
      refine sum_congr rfl fun j _ => ?_
      congr 1
      · push_cast; ring
      · omega
    rw [e]
    have := Ring.choose_succ_succ (x - 1) k
    rw [sub_add_cancel] at this
    rw [this]
    simp

private lemma icc_range (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 k, f i = ∑ j ∈ range k, f (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

private noncomputable def E (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range k, (1 / ((j : ℝ) + 1)) * Ring.choose (x - ((j : ℝ) + 1)) (k - (j + 1))

private lemma deriv_step (k : ℕ) : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Ring.choose y k) (E k x) x := by
  induction k with
  | zero => intro x; simp only [Ring.choose_zero_right, E, range_zero, sum_empty]; exact hasDerivAt_const _ _
  | succ k ih =>
    intro x
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hf : (fun y : ℝ => Ring.choose y (k + 1)) =
        fun y => Ring.choose y k * (y - k) / ((k : ℝ) + 1) := by
      funext y
      rw [← rec1 y k]; field_simp
    rw [hf]
    have hd := ((ih x).mul ((hasDerivAt_id x).sub_const (k : ℝ))).div_const ((k : ℝ) + 1)
    suffices key : (E k x * (id x - k) + Ring.choose x k * 1) / ((k : ℝ) + 1) = E (k + 1) x by
      rw [← key]; exact hd
    set A := ∑ j ∈ range k, (1 / ((j : ℝ) + 1)) * Ring.choose (x - ((j : ℝ) + 1)) (k - j) with hA
    set B := ∑ j ∈ range k, Ring.choose (x - ((j : ℝ) + 1)) (k - j) with hB
    have hE1 : E (k + 1) x = A + 1 / ((k : ℝ) + 1) := by
      rw [E, sum_range_succ, hA]
      simp
    have hT : ∀ j ∈ range k, Ring.choose (x - ((j : ℝ) + 1)) (k - (j + 1)) * (x - k) =
        ((k : ℝ) - j) * Ring.choose (x - ((j : ℝ) + 1)) (k - j) := by
      intro j hj
      have hj' := mem_range.1 hj
      have r := rec1 (x - ((j : ℝ) + 1)) (k - (j + 1))
      have e1 : k - (j + 1) + 1 = k - j := by omega
      have e2 : ((k - (j + 1) : ℕ) : ℝ) = (k : ℝ) - j - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e1, e2] at r
      rw [← (by ring : ((k : ℝ) - j - 1) + 1 = (k : ℝ) - j), r]
      ring
    have hEk : E k x * (x - k) = ((k : ℝ) + 1) * A - B := by
      rw [E, sum_mul, hA, hB, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mul_assoc, hT j hj]
      field_simp
      ring
    have hH : Ring.choose x k = B + 1 := by
      rw [hockey k x, sum_range_succ, hB]
      simp
    simp only [id]
    rw [hE1, mul_one, hEk, hH]
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_322235.main := by
  intro k x
  rw [(deriv_step k x).deriv, E, icc_range]
  push_cast
  rfl
