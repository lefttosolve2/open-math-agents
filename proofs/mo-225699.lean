import OMAStatements.S_mo_225699

open OMA.S_mo_225699


theorem OMA.solution : type_of% @OMA.S_mo_225699.main := by
  intro p hp hp7
  constructor
  · norm_num
  · constructor
    · omega
    · rcases hp.odd_of_ne_two (by omega) with ⟨n, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hdiv : (2 * (m + 1) + 1 - 3) / 2 = m := by omega
      have hp3 : 2 * (m + 1) + 1 - 3 = 2 * m := by omega
      rw [hdiv, hp3]
      rw [pow_add, pow_mul]
      norm_num
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
      ring
