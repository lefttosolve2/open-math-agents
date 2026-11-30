import OMAStatements.S_oeis_a387760

namespace OMA.R_oeis_a387760_R1

/-- For k at least 8, 64 * 3^k - 1 and 64 * 3^k + 1 are not both prime (the open core). -/
def H1 : Prop := ∀ k : ℕ, 8 ≤ k → ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime)

/-- For k at most 7, both are prime exactly when k is 1 or 7 (a finite check). -/
def H2 : Prop := ∀ k : ℕ, k ≤ 7 →
  (((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) ↔ (k = 1 ∨ k = 7))

lemma h2_true : H2 := by
  intro k hk
  interval_cases k <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387760.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hk : k ≤ 7
    · exact (h2 k hk).1 h
    · exact absurd h (h1 k (by omega))
  · intro h
    exact (h2 k (by omega)).2 h

end OMA.R_oeis_a387760_R1
