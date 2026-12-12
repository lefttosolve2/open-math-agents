import OMAStatements.S_mo_391547
import Mathlib

open OMA.S_mo_391547 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_391547.main := by
  intro n hn k
  have hb' : ((List.range' 1 n).permutations'.all fun p =>
      decide ((peaks p).length < 4) && decide ((peaks (runsort p)).length < 4)) = true := by
    interval_cases n <;> decide +kernel
  have hb : ∀ p ∈ (List.range' 1 n).permutations',
      (peaks p).length < 4 ∧ (peaks (runsort p)).length < 4 := by
    intro p hp; have := List.all_eq_true.1 hb' p hp; simpa using this
  by_cases hk : k < 4
  · interval_cases n <;> interval_cases k <;> decide +kernel
  · rw [List.filter_eq_nil_iff.2, List.filter_eq_nil_iff.2]
    · intro p hp; have := hb p hp; simp; omega
    · intro p hp; have := hb p hp; simp; omega
