import OMAReductions.R_oeis_a402181_R1

-- Step oeis-a402181.R1.H1: hypothesis H1 of reduction oeis-a402181.R1
-- Credit: @Neoriaquin

lemma pow_two_exists_iff (X : ℕ) : (∃ m : ℕ, X = 2 ^ m) ↔ 2 ^ (Nat.log2 X) = X := by
  constructor
  · rintro ⟨m, rfl⟩
    rw [Nat.log2_two_pow]
  · intro h
    exact ⟨Nat.log2 X, h.symm⟩

lemma or_pow_two_exists_iff (A B : ℕ) :
    (∃ m : ℕ, A = 2 ^ m ∨ B = 2 ^ m) ↔ (2 ^ (Nat.log2 A) = A ∨ 2 ^ (Nat.log2 B) = B) := by
  constructor
  · rintro ⟨m, h | h⟩
    · left; rw [h, Nat.log2_two_pow]
    · right; rw [h, Nat.log2_two_pow]
  · rintro (h | h)
    · exact ⟨Nat.log2 A, Or.inl h.symm⟩
    · exact ⟨Nat.log2 B, Or.inr h.symm⟩

theorem OMA.solution : OMA.R_oeis_a402181_R1.H1 := by
  constructor
  · intro k hk
    rw [or_pow_two_exists_iff]
    interval_cases k <;> decide
  · intro k hk
    rw [pow_two_exists_iff]
    interval_cases k <;> decide
