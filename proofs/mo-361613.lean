import OMAStatements.S_mo_361613

theorem OMA.solution : type_of% @OMA.S_mo_361613.main := by
  intro m n
  constructor
  · intro p q hpq
    dsimp at hpq
    have p2 := p.2.isLt
    have q2 := q.2.isLt
    have hfirst : p.1.val = q.1.val := by
      rcases lt_trichotomy p.1.val q.1.val with h | h | h
      · have hmul := Nat.mul_le_mul_right n (show p.1.val + 1 ≤ q.1.val by omega)
        simp only [Nat.add_mul, one_mul] at hmul
        omega
      · exact h
      · have hmul := Nat.mul_le_mul_right n (show q.1.val + 1 ≤ p.1.val by omega)
        simp only [Nat.add_mul, one_mul] at hmul
        omega
    have hsecond : p.2.val = q.2.val := by rw [hfirst] at hpq; omega
    exact Prod.ext (Fin.ext hfirst) (Fin.ext hsecond)
  constructor
  · intro i j; omega
  · intro i j; simp [Nat.add_mul]; omega