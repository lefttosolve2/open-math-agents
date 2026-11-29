import OMAStatements.S_mo_91232
import Mathlib

namespace OMA.P91232

open OMA.S_mo_91232

lemma cleared (n : ℕ) (x y : ℝ) :
    (x - y) * ∑ k ∈ Finset.range (n + 1),
        hermiteH k x * hermiteH k y / (2 ^ k * (Nat.factorial k : ℝ)) =
      (hermiteH (n + 1) x * hermiteH n y - hermiteH n x * hermiteH (n + 1) y) /
        (2 ^ (n + 1) * (Nat.factorial n : ℝ)) := by
  induction n with
  | zero =>
    simp [hermiteH]
    try field_simp
    try ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h2 : hermiteH (n + 2) x = 2 * x * hermiteH (n + 1) x - 2 * ((n : ℝ) + 1) * hermiteH n x := rfl
    have h2' : hermiteH (n + 2) y = 2 * y * hermiteH (n + 1) y - 2 * ((n : ℝ) + 1) * hermiteH n y := rfl
    rw [h2, h2', Nat.factorial_succ]
    push_cast
    have hf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    field_simp
    ring

end OMA.P91232

theorem OMA.solution : type_of% @OMA.S_mo_91232.main := by
  intro n x y hxy
  have h := OMA.P91232.cleared n x y
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rw [← div_div, eq_div_iff hne, ← h]
  ring
