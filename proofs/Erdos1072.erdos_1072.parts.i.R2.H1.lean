import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2

-- Step Erdos1072.erdos_1072.parts.i.R2.H1
/-! `p = 3`: `0! + 1 = 1! + 1 = 2` are not divisible by `3` and `2! + 1 = 3` is, so `f 3 = 2 = 3 - 1`. -/

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R2.H1 := by
  refine ⟨3, Nat.prime_three, ?_⟩
  show Erdos1072.f 3 = 3 - 1
  unfold Erdos1072.f
  apply le_antisymm
  · exact Nat.sInf_le (show Nat.factorial 2 + 1 ≡ 0 [MOD 3] by decide)
  · apply le_csInf ⟨2, show Nat.factorial 2 + 1 ≡ 0 [MOD 3] by decide⟩
    intro n hn
    by_contra h
    have h2 : n < 2 := not_le.mp h
    have hn' : Nat.factorial n + 1 ≡ 0 [MOD 3] := hn
    interval_cases n <;> revert hn' <;> decide
