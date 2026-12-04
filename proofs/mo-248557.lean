import OMAStatements.S_mo_248557

theorem OMA.solution : type_of% @OMA.S_mo_248557.main := by
  intro X _ p q a b ha hb
  refine ⟨fun x y => ?_, ?_⟩
  · have htri : dist p q ≤ dist x p + dist x y + dist y q := by
      have := dist_triangle p x q
      have := dist_triangle x y q
      rw [dist_comm p x] at *
      linarith
    have hm1 : min a b ≤ a := min_le_left a b
    have hm2 : min a b ≤ b := min_le_right a b
    have hm0 : 0 ≤ min a b := le_min ha hb
    have := mul_le_mul_of_nonneg_left htri hm0
    nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x) (y := p), dist_nonneg (x := y) (y := q)]
  · rcases le_total a b with h | h
    · refine ⟨p, q, ?_⟩
      rw [min_eq_left h]; simp
    · refine ⟨p, p, ?_⟩
      rw [min_eq_right h]; simp
