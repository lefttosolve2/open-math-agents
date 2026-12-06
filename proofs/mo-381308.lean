import OMAStatements.S_mo_381308
import Mathlib

/-!
# Proof of MO 381308: Strict monotonicity of ⌊n + √n⌋

For `m < n`, `m + 1 ≤ n` and `√m ≤ √n` imply `⌊m + √m⌋₊ + 1 ≤ n + √n`,
whence `⌊m + √m⌋₊ < ⌊n + √n⌋₊` by `Nat.lt_floor_iff`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  intro m n hmn
  change ⌊(m : ℝ) + Real.sqrt m⌋₊ + 1 ≤ ⌊(n : ℝ) + Real.sqrt n⌋₊
  rw [Nat.le_floor_iff (by positivity)]
  have hfl : (⌊(m : ℝ) + Real.sqrt m⌋₊ : ℝ) ≤ (m : ℝ) + Real.sqrt m :=
    Nat.floor_le (by positivity)
  have hmn1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hsqrt : Real.sqrt m ≤ Real.sqrt n := Real.sqrt_le_sqrt (Nat.cast_le.mpr hmn.le)
  push_cast
  linarith
