import OMAStatements.S_mo_89054
import Mathlib

open OMA.S_mo_89054

theorem OMA.P89054.bound (x : ℤ) (h : x ^ 2 ≤ 8) : x ∈ Finset.Icc (-2 : ℤ) 2 := by
  rw [Finset.mem_Icc]
  constructor <;> nlinarith

theorem OMA.P89054.not37 : ¬ Rep37 21 := by
  rintro ⟨x, y, z, w, h⟩
  have key : ∀ x ∈ Finset.Icc (-2 : ℤ) 2, ∀ y ∈ Finset.Icc (-2 : ℤ) 2,
      ∀ z ∈ Finset.Icc (-2 : ℤ) 2, ∀ w ∈ Finset.Icc (-2 : ℤ) 2,
      3 * x ^ 2 + 7 * y ^ 2 + 3 * z ^ 2 + 7 * w ^ 2 ≠ 21 := by decide +kernel
  exact key x (OMA.P89054.bound x (by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w]))
    y (OMA.P89054.bound y (by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg w]))
    z (OMA.P89054.bound z (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w]))
    w (OMA.P89054.bound w (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])) h

theorem OMA.P89054.not313 : ¬ Rep313 21 := by
  rintro ⟨x, y, z, w, h⟩
  have key : ∀ x ∈ Finset.Icc (-2 : ℤ) 2, ∀ y ∈ Finset.Icc (-2 : ℤ) 2,
      ∀ z ∈ Finset.Icc (-2 : ℤ) 2, ∀ w ∈ Finset.Icc (-2 : ℤ) 2,
      3 * x ^ 2 + x * y + 3 * y ^ 2 + 3 * z ^ 2 + z * w + 3 * w ^ 2 ≠ 21 := by decide +kernel
  have h1 : 5 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) ≤ 42 := by
    nlinarith [sq_nonneg (x + y), sq_nonneg (z + w)]
  exact key x (OMA.P89054.bound x (by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w]))
    y (OMA.P89054.bound y (by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg w]))
    z (OMA.P89054.bound z (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w]))
    w (OMA.P89054.bound w (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])) h

theorem OMA.solution : type_of% @OMA.S_mo_89054.main := by
  refine ⟨?_, ⟨⟨1, 0, 0, 0, by norm_num⟩, ⟨0, 1, 0, 0, by norm_num⟩, OMA.P89054.not37⟩,
    ⟨⟨1, 0, 0, 0, by norm_num⟩, ⟨1, 1, 0, 0, by norm_num⟩, OMA.P89054.not313⟩⟩
  rintro A B m n ⟨x1, y1, z1, w1, rfl⟩ ⟨x2, y2, z2, w2, rfl⟩
  refine ⟨x1 * x2 - A * y1 * y2 - B * z1 * z2 - A * B * w1 * w2,
    x1 * y2 + y1 * x2 + B * (z1 * w2 - w1 * z2),
    x1 * z2 + z1 * x2 + A * (w1 * y2 - y1 * w2),
    x1 * w2 + w1 * x2 + y1 * z2 - z1 * y2, ?_⟩
  ring
