import OMAStatements.S_oeis_a081204

open OMA.S_oeis_a081204 in
theorem OMA.solution : type_of% @OMA.S_oeis_a081204.main := by
  have e (s c : ℕ) : a (2*s+c) = (3*s+((c+1)/2+c)).choose (2*s+c) := by grind [a]
  have p (s : ℕ) : ((3*s+1) * (3*s).choose (2*s) : ℤ) = (3*s+1).choose (2*s+1) * (2*s+1) :=
    mod_cast Nat.add_one_mul_choose_eq (3*s) (2*s)
  have g (s : ℕ) : ((3*s+1).choose (2*s+1) * (3*s+2) : ℤ) = (3*s+2).choose (2*s+1) * (s+1) := by
    have := Nat.choose_mul_succ_eq (3*s+1) (2*s+1)
    rw [show 3*s+1+1-(2*s+1) = s+1 by omega] at this
    linarith
  have h (s : ℕ) : ((3*s+3) * (3*s+2).choose (2*s+1) : ℤ) = (3*s+3).choose (2*s+2) * (2*s+2) :=
    mod_cast Nat.add_one_mul_choose_eq (3*s+2) (2*s+1)
  constructor <;> intro n hn <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn <;>
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;>
    have p0 := p i <;> have g0 := g i <;> have h0 := h i <;>
    have p1 := p (i+1) <;> have g1 := g (i+1) <;> have h1 := h (i+1) <;>
    simp [e, mul_add, add_assoc, show a (2*i) = (3*i).choose (2*i) by simpa using e i 0] at * <;>
    refine mul_left_cancel₀ i.cast_add_one_ne_zero ?_
  · grind
  · grind
  · grind
  · grind
