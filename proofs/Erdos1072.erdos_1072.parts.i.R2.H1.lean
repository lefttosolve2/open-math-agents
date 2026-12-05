import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R2.H1 := by
  refine ⟨5, Nat.prime_five, ?_⟩
  show Erdos1072.f 5 = 5 - 1
  unfold Erdos1072.f
  have h4 : Nat.factorial 4 + 1 ≡ 0 [MOD 5] := by decide
  apply le_antisymm
  · exact Nat.sInf_le h4
  · apply le_csInf ⟨4, h4⟩
    intro n hn
    have hn' : Nat.factorial n + 1 ≡ 0 [MOD 5] := hn
    by_contra h
    have h' : n < 4 := by omega
    interval_cases n <;> revert hn' <;> decide
