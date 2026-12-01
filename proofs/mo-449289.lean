import OMAStatements.S_mo_449289

open OMA.S_mo_449289

theorem OMA.solution : type_of% @OMA.S_mo_449289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hlo hhi
    interval_cases n <;> decide
  · intro n hlo hhi
    interval_cases n <;> decide
  · intro n hlo hfn
    have hhi : n ≤ 3 := by
      by_contra! h
      have hsq : (4 : ℕ) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h 2
      unfold f at hfn
      omega
    interval_cases n <;> decide
