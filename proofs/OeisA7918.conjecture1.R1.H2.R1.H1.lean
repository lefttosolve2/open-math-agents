import OMAReductions.R_OeisA7918_conjecture1_R1_H2_R1

-- Step OeisA7918.conjecture1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA7918.conjecture1.R1.H2.R1

/-! RESEARCH ATTEMPT (local). For n = 1..5 the least prime >= n is 2, 2, 3, 5, 5 (shown via IsLeast.csInf_eq) and explicit progressions [2], [2,3], [3,5,7], [5,11,17,23], [5,11,17,23,29] work; for n >= 6 the assumed progression with difference 30m (m >= 1) is the required one. -/

theorem OMA.A7918.a_eq (n p : ℕ) (hp : p.Prime) (hn : n ≤ p)
    (hmin : ∀ q : ℕ, q.Prime → n ≤ q → p ≤ q) : OeisA7918.a n = p := by
  unfold OeisA7918.a
  exact IsLeast.csInf_eq ⟨⟨hp, hn⟩, fun q hq => hmin q hq.1 hq.2⟩

theorem OMA.solution : OMA.R_OeisA7918_conjecture1_R1_H2_R1.H1 := by
  intro h n hn
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | rfl | rfl | rfl | h6
  · rw [OMA.A7918.a_eq 1 2 Nat.prime_two (by norm_num) (fun q hq _ => hq.two_le)]
    refine ⟨1, by norm_num, fun k hk => ?_⟩
    interval_cases k <;> norm_num
  · rw [OMA.A7918.a_eq 2 2 Nat.prime_two (by norm_num) (fun q hq _ => hq.two_le)]
    refine ⟨1, by norm_num, fun k hk => ?_⟩
    interval_cases k <;> norm_num
  · rw [OMA.A7918.a_eq 3 3 Nat.prime_three (by norm_num) (fun q _ h => h)]
    refine ⟨2, by norm_num, fun k hk => ?_⟩
    interval_cases k <;> norm_num
  · have h5 : OeisA7918.a 4 = 5 := by
      refine OMA.A7918.a_eq 4 5 Nat.prime_five (by norm_num) (fun q hq h4 => ?_)
      rcases (show q = 4 ∨ 5 ≤ q by omega) with rfl | h
      · norm_num at hq
      · exact h
    rw [h5]
    refine ⟨6, by norm_num, fun k hk => ?_⟩
    interval_cases k <;> norm_num
  · rw [OMA.A7918.a_eq 5 5 Nat.prime_five (by norm_num) (fun q _ h => h)]
    refine ⟨6, by norm_num, fun k hk => ?_⟩
    interval_cases k <;> norm_num
  · obtain ⟨m, hm, hp⟩ := h n h6
    exact ⟨30 * m, by omega, hp⟩
