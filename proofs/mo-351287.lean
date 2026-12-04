import OMAStatements.S_mo_351287

theorem OMA.solution : type_of% @OMA.S_mo_351287.main := by
  refine ⟨fun n h1 h2 => ?_, fun j hj => ?_⟩
  · obtain ⟨k, h, h'⟩ := (by decide +kernel : ∀ n < 151, 0 < n → ∃ k < 2 * n + 1, 0 < k ∧ n ∣ Nat.fib k)
      n (by omega) h1
    exact ⟨k, h'.1, by omega, h'.2⟩
  · have := (by decide +kernel : ∀ j < 4, 6 * 5 ^ j ∣ Nat.fib (2 * (6 * 5 ^ j)) ∧
      ∀ k < 2 * (6 * 5 ^ j), 0 < k → ¬ 6 * 5 ^ j ∣ Nat.fib k) j (by omega)
    exact ⟨this.1, fun k h h' => this.2 k h' h⟩
