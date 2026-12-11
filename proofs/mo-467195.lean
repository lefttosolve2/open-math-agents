import OMAStatements.S_mo_467195

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc hc' hx hx' hzero hlow hhigh n
  have representative (n : ℕ) :
      0 < u n ∧ u n ≤ 1 ∧ ∃ z : ℤ, u n = x - (n : ℝ) * c - (z : ℝ) := by
    induction n with
    | zero => exact ⟨by simpa [hzero] using hx, by simpa [hzero] using hx',
        0, by simpa using hzero⟩
    | succ n ih =>
      obtain ⟨hu, hu', z, hz⟩ := ih
      by_cases h : u n ≤ c
      · rw [hlow n h]
        refine ⟨by linarith, by linarith, z - 1, ?_⟩
        push_cast
        rw [hz]
        ring
      · have h' := lt_of_not_ge h
        rw [hhigh n h']
        refine ⟨by linarith, by linarith, z, ?_⟩
        push_cast
        rw [hz]
        ring
  obtain ⟨hu, hu', z, hz⟩ := representative n
  have hceil : ⌈x - (n : ℝ) * c⌉ = z + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hceil]
  push_cast
  linarith
