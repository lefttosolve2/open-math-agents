import OMAStatements.S_mse_2328068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2328068.main := by
  intro n d hd hdn
  haveI : NeZero n := ⟨by omega⟩
  rcases Nat.lt_or_ge 1 d with h | h
  · refine ⟨Fin.cycleRange (⟨d - 1, by omega⟩ : Fin n), ?_⟩
    have hne : (⟨d - 1, by omega⟩ : Fin n) ≠ 0 := by
      intro h0
      have := congrArg Fin.val h0
      simp at this
      omega
    rw [← Equiv.Perm.lcm_cycleType, Fin.cycleType_cycleRange hne]
    simp <;> omega
  · exact ⟨1, by rw [orderOf_one]; omega⟩
