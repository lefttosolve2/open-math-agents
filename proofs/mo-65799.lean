import OMAStatements.S_mo_65799

theorem OMA.solution : type_of% @OMA.S_mo_65799.main := by
  constructor
  · intro m n p
    ring
  constructor
  · intro m n p q
    ring
  constructor
  · norm_num
  · rintro ⟨m, n, p, hsum, hmult⟩
    have hmlo : (-7 : ℤ) ≤ m := by nlinarith [sq_nonneg p, sq_nonneg n]
    have hmhi : m ≤ (7 : ℤ) := by nlinarith [sq_nonneg p, sq_nonneg n]
    have hnlo : (-7 : ℤ) ≤ n := by nlinarith [sq_nonneg p, sq_nonneg m]
    have hnhi : n ≤ (7 : ℤ) := by nlinarith [sq_nonneg p, sq_nonneg m]
    have hplo : (-7 : ℤ) ≤ p := by nlinarith [sq_nonneg m, sq_nonneg n]
    have hphi : p ≤ (7 : ℤ) := by nlinarith [sq_nonneg m, sq_nonneg n]
    have hmem : (36 : ℤ) ∈ ({|2 * m * p|, |2 * n * p|, |p ^ 2 - (m ^ 2 + n ^ 2)|} : Multiset ℤ) := by
      rw [hmult]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton.mpr rfl))
    rcases (Multiset.mem_cons.mp hmem) with h1 | hmem
    · interval_cases m <;> interval_cases p <;> norm_num at h1 <;> nlinarith [hsum, sq_nonneg n]
    · rcases (Multiset.mem_cons.mp hmem) with h2 | h3
      · interval_cases n <;> interval_cases p <;> norm_num at h2 <;> nlinarith [hsum, sq_nonneg m]
      · have hdiff : p ^ 2 - (m ^ 2 + n ^ 2) = 2 * p ^ 2 - 37 := by nlinarith [hsum]
        rw [hdiff] at h3
        interval_cases p <;> norm_num at h3

