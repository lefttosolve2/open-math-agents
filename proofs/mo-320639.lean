import OMAStatements.S_mo_320639

open OMA.S_mo_320639

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  constructor
  · intro x₁ x₂ x₃ y h₁ h₂ h₃
    have eq_or_neg : ∀ {a b : ℝ}, a ^ 2 = b ^ 2 → a = b ∨ a = -b := by
      intro a b h
      have hfactor : (a - b) * (a + b) = 0 := by
        calc
          (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
          _ = 0 := sub_eq_zero.mpr h
      rcases mul_eq_zero.mp hfactor with hab | hab
      · left
        linarith
      · right
        linarith
    have h12 : x₁ ^ 2 = x₂ ^ 2 := by
      nlinarith
    have h13 : x₁ ^ 2 = x₃ ^ 2 := by
      nlinarith
    rcases eq_or_neg h12 with h12 | h12
    · exact Or.inl h12
    · rcases eq_or_neg h13 with h13 | h13
      · exact Or.inr (Or.inl h13)
      · exact Or.inr (Or.inr (by linarith))
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with (rfl | rfl) <;> rcases hy with (rfl | rfl) <;> norm_num
