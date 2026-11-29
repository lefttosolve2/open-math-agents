import OMAStatements.S_mo_199402

open Finset

/-- An exact polynomial antidifference determines the corresponding finite power sum. -/
private theorem power_sum (e : ℕ) (F : ℚ → ℚ) (zero : F 0 = 0)
    (step : ∀ x : ℚ, F (x + 1) = F x + (x + 1) ^ e) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : ℚ) ^ e = F n := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    have insert_end : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [insert_end, sum_insert (show n + 1 ∉ Icc 1 n by simp), ih, Nat.cast_succ, step, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_199402.main := by
  intro n
  exact ⟨power_sum 2 (fun x => x * (x + 1) * (2 * x + 1) * (1 / 6))
      (by norm_num) (by intro x; ring) n,
    power_sum 4 (fun x => x * (x + 1) * (2 * x + 1) * ((3 * x ^ 2 + 3 * x - 1) / 30))
      (by norm_num) (by intro x; ring) n,
    power_sum 6 (fun x => x * (x + 1) * (2 * x + 1) *
      ((3 * x ^ 4 + 6 * x ^ 3 - 3 * x + 1) / 42))
      (by norm_num) (by intro x; ring) n⟩
