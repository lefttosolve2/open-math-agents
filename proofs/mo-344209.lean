import OMAStatements.S_mo_344209
import Mathlib

/-!
# Proof for `mo-344209`

Proves `OMA.S_mo_344209.main`:
* Factoring `(u^2 - 1)^3 + (u^2 - 1)^2 = ((u^2 - 1) * u)^2` yields the solution branches
  `y = ±(u^2 - 1) * u`.
* Equality of the two branches is equivalent to `2 * (u - 1) * (u + 1) * u = 0`, giving
  `u ∈ {0, 1, -1}`.
* Evaluating `3 * u^2 - 1` at `0, 1, -1` gives `-1, 2, 2 ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u y
    have hid : (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 = ((u ^ 2 - 1) * u) ^ 2 := by ring
    rw [hid, sq_eq_sq_iff_eq_or_eq_neg]
  · intro u
    constructor
    · intro h
      have h0 : 2 * (u - 1) * (u + 1) * u = 0 := by
        calc
          2 * (u - 1) * (u + 1) * u = (u ^ 2 - 1) * u - -((u ^ 2 - 1) * u) := by ring
          _ = 0 := sub_eq_zero.mpr h
      rcases mul_eq_zero.mp h0 with h1 | hu0
      · rcases mul_eq_zero.mp h1 with h2 | hu1
        · rcases mul_eq_zero.mp h2 with h20 | hu1'
          · norm_num at h20
          · exact Or.inr (Or.inl (sub_eq_zero.mp hu1'))
        · exact Or.inr (Or.inr (add_eq_zero_iff_eq_neg.mp hu1))
      · exact Or.inl hu0
    · intro hu
      rcases hu with rfl | rfl | rfl <;> ring
  · intro u hu
    rcases hu with rfl | rfl | rfl <;> norm_num
