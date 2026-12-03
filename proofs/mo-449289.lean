import OMAStatements.S_mo_449289

open OMA.S_mo_449289

theorem OMA.solution : type_of% @OMA.S_mo_449289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hlo hhi
    interval_cases n <;> decide
  · intro n hlo hhi
    interval_cases n <;> decide
  · intro n hlo hf
    have hhi : n ≤ 8 := by
      have ht := Nat.div_add_mod (n ^ 2 + n + 4) 2
      have hr := Nat.mod_lt (n ^ 2 + n + 4) (by decide : 0 < 2)
      change (n ^ 2 + n + 4) / 2 ≤ 8 at hf
      have hs : n ≤ n ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul_left n hlo
      omega
    interval_cases n <;> first | decide | (exfalso; revert hf; decide)
