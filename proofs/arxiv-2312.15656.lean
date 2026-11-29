import OMAStatements.S_arxiv_2312_15656

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_15656.main) := by
  intro h
  let y (n : ℕ) : ℝ := 2 * (n : ℝ)
  let α : ℕ → ℝ := fun _ => 0
  let β : ℕ → ℝ := fun _ => 1
  have nonneg (n : ℕ) (_ : 1 ≤ n) : 0 ≤ y n ∧ 0 ≤ α n ∧ 0 ≤ β n := by
    dsimp [y, α, β]
    exact ⟨by positivity, by norm_num, by norm_num⟩
  have step (n : ℕ) : (y (n + 1) - y n) / 2 ≤ α n * y n + β n := by
    simp [y, α, β, Nat.cast_add]
    <;> ring_nf
    <;> norm_num
  have bad := h 2 y α β (by norm_num) nonneg step 1 (by decide)
  norm_num [y, α, β] at bad
