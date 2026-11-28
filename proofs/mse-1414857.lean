import OMAStatements.S_mse_1414857
import Mathlib

/-!
# Math.SE 1414857: no `t` has all three circular distances equal to `1/3`

Write `d(x, y) = min(frac(x - y), 1 - frac(x - y))` for the distance on the circle `ℝ/ℤ`.

1. `d(t, 2t) = 1/3` means `u = frac(-t)` satisfies `min(u, 1 - u) = 1/3`, so `u = 1/3` or `u = 2/3`.
2. In both cases `3u` is an integer, hence so is `-3t = 3⌊-t⌋ + 3u`.
3. Then `d(t, 4t)` is computed from `frac(t - 4t) = frac(-3t) = 0`, so `d(t, 4t) = min(0, 1) = 0 ≠ 1/3`.
-/

open OMA.S_mse_1414857 in
theorem OMA.solution : type_of% @OMA.S_mse_1414857.main := by
  rintro ⟨t, h12, -, h14⟩
  unfold circDist at h12 h14
  have e12 : 1 * t - 2 * t = -t := by ring
  have e14 : 1 * t - 4 * t = 3 * (-t) := by ring
  rw [e12] at h12
  rw [e14] at h14
  -- step 1: frac(-t) is 1/3 or 2/3
  have hu : Int.fract (-t) = 1 / 3 ∨ Int.fract (-t) = 2 / 3 := by
    rcases min_choice (Int.fract (-t)) (1 - Int.fract (-t)) with h | h <;> rw [h] at h12
    · exact Or.inl h12
    · right; linarith
  -- step 2: -3t is an integer
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 3 * (-t) = m := by
    have hsplit := Int.floor_add_fract (-t)
    rcases hu with h | h
    · exact ⟨3 * ⌊-t⌋ + 1, by push_cast; linarith⟩
    · exact ⟨3 * ⌊-t⌋ + 2, by push_cast; linarith⟩
  -- step 3: the third distance is 0
  rw [hm, Int.fract_intCast] at h14
  norm_num at h14
