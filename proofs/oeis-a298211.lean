import OMAStatements.S_oeis_a298211

-- Counterexample n = 3, k = 19: safe 3 = 11, sophie 3 = 5 via nth_count; a 209 <= 5 since 209 divides U 5,
-- while a 19 lies in its own set and is not 1, so a 19 * 5 > 5.
open OMA.S_oeis_a298211 Nat in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298211.main) := fun h => by
  have := h 3 (by simp) 19 (by simp)
  have e := @nth_count (fun p => p.Prime ∧ ((p - 1) / 2).Prime) _ 11 (by decide)
  have f := @nth_count (fun p => p.Prime ∧ (2 * p + 1).Prime) _ 5 (by decide)
  norm_num [count_succ] at e f
  simp only [safe, sophie, e, f] at this
  obtain ⟨_, h⟩ : a 19 ∈ _ := sInf_mem ⟨5, by simp, 11, rfl⟩
  have : a (19 * 11) ≤ 5 := Nat.sInf_le ⟨by simp, 1, rfl⟩
  norm_num [show a 19 = 1 by omega, U] at h
