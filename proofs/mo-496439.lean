import OMAStatements.S_mo_496439

open NumberField

theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hK p hp q hq hqp he hd
  letI : Fact p.Prime := ⟨hp⟩
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hb := Ideal.ramificationIdx_le_finrank (p := Ideal.span {(p : ℤ)}) (𝓞 K) ℚ K q
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ hne, hK] at hb
  have hle := Nat.le_of_dvd (by omega : 0 < q.ramificationIdx ℤ) hd
  have := hp.two_le
  rcases hp.eq_two_or_odd with h | h <;> omega
