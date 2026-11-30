import OMAStatements.S_mo_134762
import Mathlib

namespace OMA.X_mo_134762
open OMA.S_mo_134762

lemma key {n : ℕ} (u v : Fin n → ℝ) (s : ℝ) :
    ∏ i, ((1 - u i) * s ^ 2 - 2 * v i * s + (1 + u i)) =
      (s ^ 2 + 1) ^ n * productAt u v ((s ^ 2 - 1) / (s ^ 2 + 1)) (2 * s / (s ^ 2 + 1)) := by
  have hpos : s ^ 2 + 1 ≠ 0 := by positivity
  unfold productAt
  rw [show (s ^ 2 + 1) ^ n = ∏ _i : Fin n, (s ^ 2 + 1) from (Fin.prod_const n _).symm,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp
  ring

end OMA.X_mo_134762

open OMA.X_mo_134762 OMA.S_mo_134762 in
theorem OMA.solution : type_of% @OMA.S_mo_134762.main := by
  intro n hn u v hc hu1
  constructor
  · intro H s
    unfold polynomialTest
    rw [key]
    have hpos : (0 : ℝ) < s ^ 2 + 1 := by positivity
    have hcirc : ((s ^ 2 - 1) / (s ^ 2 + 1)) ^ 2 + (2 * s / (s ^ 2 + 1)) ^ 2 = 1 := by
      field_simp; ring
    have hne : (s ^ 2 - 1) / (s ^ 2 + 1) ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq hpos.ne'] at h; linarith
    exact mul_lt_mul_of_pos_left (H _ _ hcirc (Or.inl hne)) (pow_pos hpos n)
  · intro H x y hxy hne
    have hx : x ≠ 1 := by
      rintro rfl
      rcases hne with h | h
      · exact h rfl
      · apply h; nlinarith
    have h1x : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    set s := y / (1 - x) with hs
    have hpos : (0 : ℝ) < s ^ 2 + 1 := by positivity
    have hxs : (s ^ 2 - 1) / (s ^ 2 + 1) = x := by
      rw [div_eq_iff hpos.ne', hs]
      field_simp
      linear_combination (1 - x) * hxy
    have hys : 2 * s / (s ^ 2 + 1) = y := by
      rw [div_eq_iff hpos.ne', hs]
      field_simp
      linear_combination (-y) * hxy
    have := H s
    unfold polynomialTest at this
    rw [key, hxs, hys] at this
    exact lt_of_mul_lt_mul_left this (pow_pos hpos n).le
