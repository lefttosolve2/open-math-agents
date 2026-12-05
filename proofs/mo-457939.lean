import OMAStatements.S_mo_457939
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_457939.main := by
  intro f step neg pos N
  obtain ⟨i, hi, hfi⟩ := neg N
  obtain ⟨j, hj, hfj⟩ := pos i
  have hex : ∃ k, i ≤ k ∧ 0 ≤ f k := ⟨j, hj, hfj.le⟩
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, (i ≤ k ∧ 0 ≤ f k) ∧ ∀ m < k, ¬ (i ≤ m ∧ 0 ≤ f m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hki : i < k := by
    rcases Nat.lt_or_eq_of_le hk.1 with h | h
    · exact h
    · exfalso
      rw [← h] at hk
      omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 := hmin m (by omega)
  have hfm : f m < 0 := by
    by_contra hc
    exact hm1 ⟨by omega, by omega⟩
  refine ⟨m + 1, by omega, ?_⟩
  have := step m
  omega
