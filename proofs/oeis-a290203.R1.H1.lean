import OMAReductions.R_oeis_a290203_R1

-- Step oeis-a290203.R1.H1: hypothesis H1 of reduction oeis-a290203.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 2 ≤ m → (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ q ≤ m ∧ p ^ a ∣ m ∧ m < q + p ^ a) →     ∃ p r : ℕ, p.Prime ∧ r.Prime ∧     ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → p ∣ m.choose k ∨ r ∣ m.choose k

theorem X_pdvd (m j p a : ℕ) (hp : p.Prime) (hpa : p ^ a ∣ m) (hj0 : 0 < j) (hj : j < p ^ a) :
    p ∣ m.choose j := by
  by_contra h
  have hcop : Nat.Coprime (p ^ a) (m.choose j) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 h)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp [Nat.choose_eq_zero_of_lt hj0] at h
    · exact h0
  have key : j * m.choose j = m * (m - 1).choose (j - 1) := by
    have := Nat.add_one_mul_choose_eq (m - 1) (j - 1)
    have e1 : m - 1 + 1 = m := by omega
    have e2 : j - 1 + 1 = j := by omega
    rw [e1, e2] at this
    linarith
  have h1 : p ^ a ∣ m.choose j * j := by
    rw [mul_comm, key]; exact Dvd.dvd.mul_right hpa _
  have h2 : p ^ a ∣ j := hcop.dvd_of_dvd_mul_left h1
  exact absurd (Nat.le_of_dvd hj0 h2) (by omega)

theorem X_qdvd (m k q : ℕ) (hq : q.Prime) (hqm : q ≤ m) (hk : k ≤ m) (h1 : k < q) (h2 : m - k < q) :
    q ∣ m.choose k := by
  have e := Nat.choose_mul_factorial_mul_factorial hk
  have hm : q ∣ m.factorial := (Nat.Prime.dvd_factorial hq).2 hqm
  rw [← e] at hm
  rcases (Nat.Prime.dvd_mul hq).1 hm with h | h
  · rcases (Nat.Prime.dvd_mul hq).1 h with h' | h'
    · exact h'
    · exact absurd ((Nat.Prime.dvd_factorial hq).1 h') (by omega)
  · exact absurd ((Nat.Prime.dvd_factorial hq).1 h) (by omega)

theorem X_main : ∀ m : ℕ, 2 ≤ m → (∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ q ≤ m ∧ p ^ a ∣ m ∧ m < q + p ^ a) →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → p ∣ m.choose k ∨ r ∣ m.choose k := by
  rintro m hm ⟨p, q, a, hp, hq, hqm, hpa, hlt⟩
  refine ⟨p, q, hp, hq, fun k hk1 hk2 => ?_⟩
  by_cases h1 : k < q
  · by_cases h2 : m - k < q
    · exact Or.inr (X_qdvd m k q hq hqm (by omega) h1 h2)
    · left
      exact X_pdvd m k p a hp hpa (by omega) (by omega)
  · left
    rw [← Nat.choose_symm (by omega : k ≤ m)]
    exact X_pdvd m (m - k) p a hp hpa (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a290203_R1.H1 := X_main
