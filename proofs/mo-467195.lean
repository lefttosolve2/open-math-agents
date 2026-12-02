import OMAStatements.S_mo_467195

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc hc' hx hx' hu hle hgt
  have bounds (n : ℕ) : 0 < u n ∧ u n ≤ 1 := by
    induction n with
    | zero => simpa only [hu] using And.intro hx hx'
    | succ n ih =>
      by_cases h : u n ≤ c
      · rw [hle n h]
        constructor <;> linarith [ih.1, ih.2]
      · have h' : c < u n := lt_of_not_ge h
        rw [hgt n h']
        constructor <;> linarith [ih.1, ih.2]
  have offset (n : ℕ) : ∃ m : ℤ, u n = x - (n : ℝ) * c - (m : ℝ) := by
    induction n with
    | zero => exact ⟨0, by simpa using hu⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      by_cases h : u n ≤ c
      · refine ⟨m - 1, ?_⟩
        rw [hle n h, hm]
        push_cast
        ring
      · refine ⟨m, ?_⟩
        rw [hgt n (lt_of_not_ge h), hm]
        push_cast
        ring
  intro n
  obtain ⟨m, hm⟩ := offset n
  have hb := bounds n
  have hceil : ⌈x - (n : ℝ) * c⌉ = m + 1 := by
    apply Int.ceil_eq_iff.mpr
    push_cast
    constructor <;> linarith [hb.1, hb.2]
  rw [hceil, hm]
  push_cast
  ring
