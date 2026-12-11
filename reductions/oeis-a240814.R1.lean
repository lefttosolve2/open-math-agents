import OMAStatements.S_oeis_a240814

/-!
The finite tables extend by one entry and agree on every earlier entry. The
resulting total sequence satisfies the recurrence with truncated subtraction.
The remaining bound ensures that both lookbacks in the OEIS recurrence refer
to positive indices, so truncation never occurs.
-/

namespace OMA.R_oeis_a240814_R1

/-- The next entry given the earlier entries, including the auxiliary value at zero. -/
private def nextValue (values : Array ℕ) (k : ℕ) : ℕ :=
  if k ≤ 4 then 1 else
    values.getD (k - values.getD (k - 2) 1) 1 +
      values.getD (k - values.getD (k - 4) 1) 1

/-- The table containing the entries at indices strictly below `k`. -/
private def table : ℕ → Array ℕ
  | 0 => #[]
  | k + 1 => (table k).push (nextValue (table k) k)

/-- The entry at index `k` in the first table containing it. -/
private def term (k : ℕ) : ℕ := (table (k + 1)).getD k 1

private theorem table_size (k : ℕ) : (table k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [table, Array.size_push, ih]

private theorem table_lookup {j k : ℕ} (hj : j < k) : (table k).getD j 1 = term j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j < k
    · rw [table, Array.getD_eq_getD_getElem?, Array.getElem?_push, table_size,
        if_neg (Nat.ne_of_lt h)]
      exact Array.getD_eq_getD_getElem?.symm.trans (ih h)
    · obtain rfl : j = k := by omega
      rfl

private theorem table_positive (k j : ℕ) : 0 < (table k).getD j 1 := by
  induction k generalizing j with
  | zero => simp [table, Array.getD_eq_getD_getElem?]
  | succ k ih =>
    rw [table, Array.getD_eq_getD_getElem?, Array.getElem?_push, table_size]
    by_cases h : j = k
    · rw [if_pos h, Option.getD_some, nextValue]
      split
      · decide
      · exact Nat.add_pos_left (ih _) _
    · rw [if_neg h, ← Array.getD_eq_getD_getElem?]
      exact ih j

private theorem term_next (k : ℕ) : term k = nextValue (table k) k := by
  rw [term, table, Array.getD_eq_getD_getElem?, Array.getElem?_push, table_size,
    if_pos rfl, Option.getD_some]

private theorem term_recurrence {k : ℕ} (hk : 5 ≤ k) :
    term k = term (k - term (k - 2)) + term (k - term (k - 4)) := by
  rw [term_next, nextValue, if_neg (by omega), table_lookup (by omega : k - 2 < k),
    table_lookup (by omega : k - 4 < k)]
  have h₂ : 0 < term (k - 2) := table_positive _ _
  have h₄ : 0 < term (k - 4) := table_positive _ _
  rw [table_lookup (by omega : k - term (k - 2) < k),
    table_lookup (by omega : k - term (k - 4) < k)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prefix_bound : ∀ k : Fin 129, term k < (k : ℕ) + 2 := by decide

/-- At large even indices the generated value is small enough for the lag-two lookup. -/
def H1 : Prop := ∀ k : ℕ, 128 < k → Even k → term k < k + 2

/-- At large odd indices the generated value is small enough for the lag-two lookup. -/
def H2 : Prop := ∀ k : ℕ, 128 < k → Odd k → term k < k + 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240814.main := by
  intro evenBound oddBound
  have bound (k : ℕ) : term k < k + 2 := by
    by_cases hk : k ≤ 128
    · exact prefix_bound ⟨k, by omega⟩
    · rcases Nat.even_or_odd k with h | h
      · exact evenBound k (by omega) h
      · exact oddBound k (by omega) h
  change OMA.S_oeis_a240814.InfiniteForFour
  refine ⟨term, ?_, ?_⟩
  · intro i _ hi
    rw [term_next, nextValue, if_pos hi]
  · intro k hk
    have h₂ := bound (k - 2)
    have h₄ := bound (k - 4)
    exact ⟨by omega, by omega, term_recurrence hk⟩

end OMA.R_oeis_a240814_R1
