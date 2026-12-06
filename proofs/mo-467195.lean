import OMAStatements.S_mo_467195

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc0 hc1 hx0 hx1 hu0 hle hgt
  have hmain : ∀ n : ℕ, (0 < u n ∧ u n ≤ 1) ∧
      u n = (x - (n : ℝ) * c) - (⌈x - (n : ℝ) * c⌉ : ℝ) + 1 := by
    intro n
    induction n with
    | zero =>
      have hceil : ⌈x - ((0 : ℕ) : ℝ) * c⌉ = 1 := by
        rw [Int.ceil_eq_iff]
        push_cast
        constructor <;> linarith
      refine ⟨⟨by linarith [hu0], by linarith [hu0]⟩, ?_⟩
      rw [hu0, hceil]
      push_cast
      ring
    | succ n ih =>
      obtain ⟨⟨hu_pos, hu_le⟩, hu_eq⟩ := ih
      let k : ℤ := ⌈x - (n : ℝ) * c⌉
      have hk : x - (n : ℝ) * c - (k : ℝ) + 1 = u n := hu_eq.symm
      by_cases hc : u n ≤ c
      · rw [hle n hc]
        have hceil : ⌈x - ((n + 1 : ℕ) : ℝ) * c⌉ = k - 1 := by
          rw [Int.ceil_eq_iff]
          push_cast
          constructor <;> linarith
        rw [hceil]
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        push_cast
        linarith
      · have hc' : c < u n := lt_of_not_ge hc
        rw [hgt n hc']
        have hceil : ⌈x - ((n + 1 : ℕ) : ℝ) * c⌉ = k := by
          rw [Int.ceil_eq_iff]
          push_cast
          constructor <;> linarith
        rw [hceil]
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        push_cast
        linarith
  exact fun n => (hmain n).2
