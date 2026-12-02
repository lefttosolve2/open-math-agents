import OMAStatements.S_mo_223775
import Mathlib

namespace Mo223775

open OMA.S_mo_223775

theorem det_eq (u v w : Fin 3 → ℝ) : Matrix.det (Matrix.of ![u, v, w]) =
    u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0
      + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
  rw [Matrix.det_fin_three]
  rfl

theorem hadamard (u v w : Fin 3 → ℝ) :
    |Matrix.det (Matrix.of ![u, v, w])| ≤ len u * len v * len w := by
  have hu : 0 ≤ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by positivity
  have hv : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
  have hw : 0 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by positivity
  have hsq : (Matrix.det (Matrix.of ![u, v, w])) ^ 2 ≤ (len u * len v * len w) ^ 2 := by
    rw [mul_pow, mul_pow]
    unfold len
    rw [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sq_sqrt hw, det_eq]
    nlinarith [sq_nonneg (u 0 * (v 2 * w 0 - v 0 * w 2) - u 1 * (v 1 * w 2 - v 2 * w 1)),
      sq_nonneg (u 0 * (v 0 * w 1 - v 1 * w 0) - u 2 * (v 1 * w 2 - v 2 * w 1)),
      sq_nonneg (u 1 * (v 0 * w 1 - v 1 * w 0) - u 2 * (v 2 * w 0 - v 0 * w 2)),
      mul_nonneg hu (sq_nonneg (v 0 * w 0 + v 1 * w 1 + v 2 * w 2))]
  have hnn : 0 ≤ len u * len v * len w := by
    unfold len
    positivity
  exact abs_le_of_sq_le_sq hsq hnn

theorem amgm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x + y + z = 1) :
    x * y * z ≤ 1 / 27 := by
  have h1 : 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
    nlinarith [mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hy (sq_nonneg (z - x)),
      mul_nonneg hz (sq_nonneg (x - y)),
      mul_nonneg (add_nonneg (add_nonneg hx hy) hz) (sq_nonneg (x - y)),
      mul_nonneg (add_nonneg (add_nonneg hx hy) hz) (sq_nonneg (y - z)),
      mul_nonneg (add_nonneg (add_nonneg hx hy) hz) (sq_nonneg (z - x))]
  rw [h] at h1
  linarith

theorem len_nonneg (x : Fin 3 → ℝ) : 0 ≤ len x := Real.sqrt_nonneg _

theorem bound (u v w : Fin 3 → ℝ) (h : len u + len v + len w = 1) :
    |Matrix.det (Matrix.of ![u, v, w])| / 6 ≤ 1 / 162 := by
  have h1 := hadamard u v w
  have h2 := amgm (len u) (len v) (len w) (len_nonneg u) (len_nonneg v) (len_nonneg w) h
  linarith

theorem len_eq (x : Fin 3 → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = c ^ 2) :
    len x = c := by
  unfold len
  rw [h]
  exact Real.sqrt_sq hc

theorem part1 (A B C D : Fin 3 → ℝ) (h : len (B - A) + len (C - B) + len (D - C) = 1) :
    |Matrix.det (Matrix.of ![B - A, C - A, D - A])| / 6 ≤ 1 / 162 := by
  have e : Matrix.det (Matrix.of ![B - A, C - A, D - A])
      = Matrix.det (Matrix.of ![B - A, C - B, D - C]) := by
    rw [det_eq, det_eq]
    simp only [Pi.sub_apply]
    ring
  rw [e]
  exact bound _ _ _ h

theorem part2 : ∃ A B C D : Fin 3 → ℝ, len (B - A) + len (C - B) + len (D - C) = 1 ∧
    |Matrix.det (Matrix.of ![B - A, C - A, D - A])| / 6 = 1 / 162 := by
  refine ⟨![0, 0, 0], ![1 / 3, 0, 0], ![1 / 3, 1 / 3, 0], ![1 / 3, 1 / 3, 1 / 3], ?_, ?_⟩
  · have h1 : len (![1 / 3, 0, 0] - ![0, 0, 0]) = 1 / 3 :=
      len_eq _ _ (by norm_num) (by simp)
    have h2 : len (![1 / 3, 1 / 3, 0] - ![1 / 3, 0, 0]) = 1 / 3 :=
      len_eq _ _ (by norm_num) (by simp)
    have h3 : len (![1 / 3, 1 / 3, 1 / 3] - ![1 / 3, 1 / 3, 0]) = 1 / 3 :=
      len_eq _ _ (by norm_num) (by simp)
    rw [h1, h2, h3]
    norm_num
  · have hd : Matrix.det (Matrix.of ![![1 / 3, 0, 0] - ![0, 0, 0],
        ![1 / 3, 1 / 3, 0] - ![0, 0, 0], ![1 / 3, 1 / 3, 1 / 3] - ![(0 : ℝ), 0, 0]]) = 1 / 27 := by
      rw [det_eq]
      simp
      norm_num
    rw [hd]
    norm_num [abs_of_pos]

theorem part4 : ∃ O A B C : Fin 3 → ℝ, len (A - O) + len (B - O) + len (C - O) = 1 ∧
    |Matrix.det (Matrix.of ![A - O, B - O, C - O])| / 6 = 1 / 162 := by
  refine ⟨![0, 0, 0], ![1 / 3, 0, 0], ![0, 1 / 3, 0], ![0, 0, 1 / 3], ?_, ?_⟩
  · have h1 : len (![1 / 3, 0, 0] - ![0, 0, 0]) = 1 / 3 :=
      len_eq _ _ (by norm_num) (by simp)
    have h2 : len (![0, 1 / 3, 0] - ![0, 0, 0]) = 1 / 3 :=
      len_eq _ _ (by norm_num) (by simp)
    have h3 : len (![0, 0, 1 / 3] - ![0, 0, 0]) = 1 / 3 :=
      len_eq _ _ (by norm_num) (by simp)
    rw [h1, h2, h3]
    norm_num
  · have hd : Matrix.det (Matrix.of ![![1 / 3, 0, 0] - ![0, 0, 0],
        ![0, 1 / 3, 0] - ![0, 0, 0], ![0, 0, 1 / 3] - ![(0 : ℝ), 0, 0]]) = 1 / 27 := by
      rw [det_eq]
      simp
      norm_num
    rw [hd]
    norm_num [abs_of_pos]

end Mo223775

theorem OMA.solution : type_of% @OMA.S_mo_223775.main := ⟨Mo223775.part1, Mo223775.part2, fun O A B C h => Mo223775.bound _ _ _ h, Mo223775.part4⟩
