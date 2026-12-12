import OMAReductions.R_mo_478556_R2

/- Credit: @bigdegenenergy -/

theorem OMA.solution : OMA.R_mo_478556_R2.H1 := by
  intro n m hn hm B
  -- Each Pell step increases the first coordinate by at least one.
  have reach (t : ℕ) : ∃ a b : ℤ, n + (t : ℤ) ≤ a ∧ 0 ≤ b ∧
      3 * a * (a - 1) - 6 * b ^ 2 - 1 = 3 * n * (n - 1) - 6 * m ^ 2 - 1 := by
    induction t with
    | zero => exact ⟨n, m, by simp, hm, rfl⟩
    | succ t ih =>
      obtain ⟨a, b, ha, hb, hval⟩ := ih
      refine ⟨3 * a + 4 * b - 1, 2 * a + 3 * b - 1, by omega, by omega, ?_⟩
      calc
        _ = 3 * a * (a - 1) - 6 * b ^ 2 - 1 := by ring
        _ = _ := hval
  obtain ⟨a, b, ha, hb, hval⟩ := reach B.toNat
  exact ⟨a, b, by omega, by omega, hb, hval⟩
