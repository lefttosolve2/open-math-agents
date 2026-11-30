import OMAStatements.S_oeis_a176934

namespace OMA.R_oeis_a176934_R1

/-- For m at least 5, 7^m + 10^m is not prime (the open core). -/
def H1 : Prop := ∀ m : ℕ, 5 ≤ m → ¬ (7 ^ m + 10 ^ m).Prime

/-- For m below 5, 7^m + 10^m is prime exactly when m is not 3 (a finite check). -/
def H2 : Prop := ∀ m : ℕ, m < 5 → ((7 ^ m + 10 ^ m).Prime ↔ m ≠ 3)

lemma h2_true : H2 := by
  intro m hm
  interval_cases m <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176934.main := by
  intro h1 h2
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq, m, rfl⟩
    by_cases hm : m < 5
    · have := (h2 m hm).1 hq
      interval_cases m <;> simp_all
    · exact absurd hq (h1 m (by omega))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, 0, by norm_num⟩
    · exact ⟨by norm_num, 1, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num⟩

end OMA.R_oeis_a176934_R1
