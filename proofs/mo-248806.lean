import OMAStatements.S_mo_248806
import Mathlib

/-!
# Proof for `mo-248806`

Proves `OMA.S_mo_248806.main`:
* For `k ≥ 1`, `k` does not win `[k, 1]`: if `k = 1`, `[1, 1].count 1 = 2 ≠ 1`, while if `1 < k`,
  `1` appears once below `k`.
* In `[1, 1, 1]`, `1` appears `3 ≠ 1` times, so `1` does not win.
* In `[2, 1, 1]`, `2` appears once while `0` appears `0` times and `1` appears `2` times, so `2`
  wins.
-/

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hwin
    by_cases hk1 : k = 1
    · subst hk1
      have hc : ([1, 1] : List ℕ).count 1 = 1 := hwin.1
      norm_num at hc
    · have hkgt : 1 < k := lt_of_le_of_ne hk (Ne.symm hk1)
      have hne : ([k, 1] : List ℕ).count 1 ≠ 1 := hwin.2 1 hkgt
      have hcnt : ([k, 1] : List ℕ).count 1 = 1 := by
        simp [hk1]
      exact hne hcnt
  · intro hwin
    have hc : ([1, 1, 1] : List ℕ).count 1 = 1 := hwin.1
    norm_num at hc
  · refine ⟨by decide, fun b hb => ?_⟩
    interval_cases b <;> decide
