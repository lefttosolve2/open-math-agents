import OMAStatements.S_oeis_a246535
open OMA.S_oeis_a246535

theorem OMA.solution : type_of% @OMA.S_oeis_a246535.main := by
  have finite_test : ∀ n m : ℕ, 0 < n →
      (Good n m ↔ ∀ b : ℕ, 2 ≤ b → b ^ n ≤ m → distinct b m ≤ n) := by
    intro n m _
    constructor
    · intro h b hb _
      exact h b hb
    · intro h b hb
      by_cases hpow : b ^ n ≤ m
      · exact h b hb hpow
      · unfold distinct
        calc
          _ ≤ (Nat.digits b m).length := List.toFinset_card_le _
          _ ≤ n := (Nat.digits_length_le_iff hb m).mpr (Nat.lt_of_not_ge hpow)
  refine ⟨finite_test, (finite_test 6 2610787117 (by decide)).2 ?_, ?_, ?_, ?_⟩
  · intro b hb hpow
    have h38 : b < 38 := by
      by_contra! h
      have hmono : (38 : ℕ) ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left h 6
      have hbad : ¬ (38 : ℕ) ^ 6 ≤ 2610787117 := by decide
      exact hbad (hmono.trans hpow)
    interval_cases b <;> decide
  · intro h
    have hc : ¬ distinct 8 2610787118 ≤ 6 := by decide
    exact hc (h 8 (by decide))
  · decide
  · decide
