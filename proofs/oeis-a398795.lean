import OMAStatements.S_oeis_a398795

/-!
# oeis-a398795

Proof of the OEIS problem a398795.

Credit: @gaudinfrederic

Part A is a rational identity: unfolding `meanChange` and `branch` gives
`((y - x)/2 + (q*(y - x))/2)/2 = ((1 + q)/4)*(y - x)`.
For the iff, `y - x ≠ 0` (since `x ≠ y`) lets us cancel, leaving
`(1 + q)/4 = 1`, i.e. `q = 3`.

Part B: the witness is `n = 4`, where `mergingCount 5 4 = 0`,
`mergingCount 7 4 = 1` and `mergingCount 3 4 = 3`, so `0 < 1 < 3`.
-/

open OMA.S_oeis_a398795

theorem OMA.solution : type_of% @OMA.S_oeis_a398795.main := by
  refine ⟨?_, ⟨4, by norm_num, by decide, by decide⟩⟩
  intro q x y hxy
  have h1 : meanChange q x y = ((1 + (q : ℚ)) / 4) * (y - x) := by
    show ((y / 2 - x / 2) + (((q : ℚ) * y + 1) / 2 - ((q : ℚ) * x + 1) / 2)) / 2 = _
    ring
  refine ⟨h1, ?_⟩
  constructor
  · intro hmc
    rw [h1] at hmc
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have h3 : ((1 + (q : ℚ)) / 4) * (y - x) = 1 * (y - x) := by rw [hmc]; ring
    have h2 : (1 + (q : ℚ)) / 4 = 1 := mul_right_cancel₀ hyx h3
    have h4 : (q : ℚ) = 3 := by linarith
    exact_mod_cast h4
  · intro hq
    rw [h1, hq]
    ring
