import OMAStatements.S_mo_416024

theorem OMA.solution : type_of% @OMA.S_mo_416024.main := by
  let f : ℕ → ℕ × ℕ × ℕ × ℕ := fun s =>
    (1, 9 * (s + 1) ^ 3 - 1, 9 * (s + 1) ^ 4 - 3 * (s + 1), 9 * (s + 1) ^ 4)
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro s t h
    have h4 : 9 * (s + 1) ^ 4 = 9 * (t + 1) ^ 4 := congrArg (fun p => p.2.2.2) h
    have : (s + 1) ^ 4 = (t + 1) ^ 4 := by omega
    have := Nat.pow_left_injective (by norm_num : (4 : ℕ) ≠ 0) this
    omega
  · intro s
    have h1 : 1 ≤ 9 * (s + 1) ^ 3 := by have : 1 ≤ (s + 1) ^ 3 := Nat.one_le_pow _ _ (by omega); omega
    have h2 : 3 * (s + 1) ≤ 9 * (s + 1) ^ 4 := by
      have : (s + 1) ≤ (s + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have h3 : 3 * (s + 1) < 9 * (s + 1) ^ 4 := by
      have : (s + 1) ≤ (s + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have h5 : 1 < 9 * (s + 1) ^ 3 := by
      have : 1 ≤ (s + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    refine ⟨by norm_num, by simp only [f]; omega, by simp only [f]; omega, by simp only [f]; positivity,
      by simp [f], ?_⟩
    simp only [f]
    zify [h1, h2]
    ring
