import OMAStatements.S_mo_34896
import Mathlib

open Finset

private theorem sumAbsDiff {n : ℕ} (z : Fin n → ℝ) (hz : Monotone z) :
    (∑ i, ∑ j, |z i - z j|) =
      2 * ∑ i : Fin n, (2 * (i : ℝ) + 1 - n) * z i := by
  have habs (i j : Fin n) : |z i - z j| =
      (if j < i then z i else 0) - (if i < j then z i else 0) +
      ((if i < j then z j else 0) - (if j < i then z j else 0)) := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (hz h.le))]
      simp [h, h.not_gt, sub_eq_add_neg, add_comm]
    · simp
    · rw [abs_of_nonneg (sub_nonneg.mpr (hz h.le))]
      simp [h, h.not_gt, sub_eq_add_neg, add_comm]
  simp_rw [habs, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun i j : Fin n => if i < j then z j else 0),
    sum_comm (f := fun i j : Fin n => if j < i then z j else 0), ← two_mul]
  congr 1
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hlo : (∑ j : Fin n, if j < i then z i else 0) = (i : ℝ) * z i := by
    rw [← sum_filter, show univ.filter (· < i) = Iio i by ext j; simp, sum_const,
      nsmul_eq_mul, Fin.card_Iio]
  have hhi : (∑ j : Fin n, if i < j then z i else 0) = ((n : ℝ) - 1 - i) * z i := by
    rw [← sum_filter, show univ.filter (i < ·) = Ioi i by ext j; simp, sum_const,
      nsmul_eq_mul, Fin.card_Ioi]
    have hi := i.isLt
    rw [Nat.cast_sub (by omega : (i : ℕ) ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  rw [hlo, hhi]
  ring

private theorem twiceSumIndices (n : ℕ) :
    2 * (∑ i : Fin n, (i : ℝ)) = n * ((n : ℝ) - 1) := by
  rw [two_mul]
  have h := Equiv.sum_comp Fin.revPerm (fun i : Fin n => (i : ℝ))
  nth_rw 2 [← h]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, ((n : ℝ) - 1) := by
      apply sum_congr rfl
      intro i _
      change (i : ℝ) + ((Fin.rev i : Fin n) : ℝ) = _
      have hi : (i : ℕ) + 1 ≤ n := i.isLt
      rw [Fin.val_rev, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by simp [nsmul_eq_mul, mul_sub]

private theorem crossSum {n : ℕ} (z : Fin n → ℝ) (hz : Monotone z) :
    2 * (∑ i : Fin n, ∑ j : Fin n, (z i - z j) * ((i : ℝ) - j)) =
      (n : ℝ) * (∑ i, ∑ j, |z i - z j|) := by
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, z j * ((i : ℝ) - j)) =
        - (∑ i : Fin n, ∑ j : Fin n, z i * ((i : ℝ) - j)) := by
    rw [sum_comm, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [sub_mul, sum_sub_distrib]
  rw [hswap, sub_neg_eq_add, ← sum_add_distrib, mul_sum, sumAbsDiff z hz, mul_left_comm, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← two_mul, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination -2 * z i * twiceSumIndices n

private theorem sumPermute {n : ℕ} (p : Equiv.Perm (Fin n)) (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, f (p i) (p j)) = ∑ i, ∑ j, f i j := by
  calc
    _ = ∑ i, ∑ j, f (p i) j := by
      apply sum_congr rfl
      intro i _
      exact Equiv.sum_comp p (fun j => f (p i) j)
    _ = _ := Equiv.sum_comp p (fun i => ∑ j, f i j)

theorem OMA.solution : type_of% @OMA.S_mo_34896.main := by
  intro n _ x t h
  let p := Tuple.sort x
  let z : Fin n → ℝ := x ∘ p
  let y : Fin n → ℝ := fun i => |t| * (i : ℝ)
  have hz : Monotone z := Tuple.monotone_sort x
  have hy : Monotone y := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (abs_nonneg t)
  have habs (i j : Fin n) : |y i - y j| = |t * (i : ℝ) - t * (j : ℝ)| := by
    dsimp [y]
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_abs]
  have hsq (i j : Fin n) : (y i - y j) ^ 2 = (t * (i : ℝ) - t * (j : ℝ)) ^ 2 := by
    rw [← sq_abs, habs, sq_abs]
  have hzSum := sumPermute p (fun i j => |x i - x j|)
  have hzy : (∑ i, ∑ j, |z i - z j|) = ∑ i, ∑ j, |y i - y j| := by
    change (∑ i, ∑ j, |x (p i) - x (p j)|) = _
    rw [hzSum, h]
    simp only [habs]
  have hcross : (∑ i, ∑ j, (z i - z j) * (y i - y j)) = ∑ i, ∑ j, (y i - y j) ^ 2 := by
    have heq : (∑ i : Fin n, ∑ j : Fin n, (z i - z j) * ((i : ℝ) - j)) =
        ∑ i : Fin n, ∑ j : Fin n, (y i - y j) * ((i : ℝ) - j) := by
      linarith [crossSum z hz, crossSum y hy, congrArg ((n : ℝ) * ·) hzy]
    have hmul (a : Fin n → ℝ) (i j : Fin n) :
        (a i - a j) * (y i - y j) = |t| * ((a i - a j) * ((i : ℝ) - j)) := by
      dsimp [y]
      ring
    simp_rw [pow_two, hmul, ← mul_sum, heq]
  have hnonneg : 0 ≤ ∑ i, ∑ j, ((z i - z j) - (y i - y j)) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hexpand (i j : Fin n) :
      ((z i - z j) - (y i - y j)) ^ 2 =
        (z i - z j) ^ 2 + (y i - y j) ^ 2 - 2 * ((z i - z j) * (y i - y j)) := by ring
  simp_rw [hexpand, sum_sub_distrib, sum_add_distrib, ← mul_sum, hcross] at hnonneg
  simp_rw [← hsq]
  rw [← sumPermute p (fun i j => (x i - x j) ^ 2)]
  change (∑ i, ∑ j, (y i - y j) ^ 2) ≤ ∑ i, ∑ j, (z i - z j) ^ 2
  linarith
