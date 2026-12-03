import OMAStatements.S_mo_427816

theorem OMA.solution : type_of% @OMA.S_mo_427816.main := by
  intro K _ _ p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [Polynomial.derivative_add, ha, hb]⟩
  | monomial n c =>
    refine ⟨Polynomial.monomial (n + 1) (c / (n + 1)), ?_⟩
    rw [Polynomial.derivative_monomial, Nat.add_sub_cancel]
    congr 1
    have : ((n : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    push_cast
    field_simp
