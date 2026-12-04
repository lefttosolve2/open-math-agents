import OMAStatements.S_mse_698138

/-!
# mse-698138: a factor criterion for twin primes `6k ± 1`

Every factor of `6k ± 1` is `≡ ±1 (mod 6)`. Writing the two factors as `6a ± 1` and `6b ± 1`
(with `a, b ≥ 1` because the factors exceed `1`) gives exactly the four displayed forms:
`(6a+1)(6b+1) = 6(6ab+a+b) + 1`, `(6a-1)(6b-1) = 6(6ab-a-b) + 1`,
`(6a-1)(6b+1) = 6(6ab+a-b) - 1` and `(6a+1)(6b-1) = 6(6ab-a+b) - 1`. Conversely, each form
exhibits `6k + 1` or `6k - 1` as a product of two integers greater than `1`.
-/

-- Problem: Math.SE 698138 (factor criterion for twin primes)
-- Credit: @SulkBash

open OMA.S_mse_698138

namespace MSE698138

lemma not_prime_mul {d e : ℤ} (hd : 1 < d) (he : 1 < e) : ¬ Prime (d * e) := by
  intro h
  rcases h.irreducible.isUnit_or_isUnit rfl with h1 | h1 <;> rw [Int.isUnit_iff] at h1 <;> omega

lemma factor (n : ℤ) (hn : 2 ≤ n) (h : ¬ Prime n) : ∃ d e : ℤ, 1 < d ∧ 1 < e ∧ n = d * e := by
  lift n to ℕ using (by omega)
  have h' : ¬ n.Prime := fun hp => h (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨m, ⟨c, hc⟩, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) h'
  have hc1 : 1 < c := by
    by_contra hcc
    have : c ≤ 1 := by omega
    interval_cases c <;> simp at hc <;> omega
  exact ⟨m, c, by exact_mod_cast hm2, by exact_mod_cast hc1, by rw [hc]; push_cast; ring⟩

lemma split6 (d : ℤ) : ∃ q r : ℤ, d = 6 * q + r ∧ 0 ≤ r ∧ r < 6 :=
  ⟨d / 6, d % 6, by omega, by omega, by omega⟩

end MSE698138

open MSE698138 in
theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · rintro ⟨h1, h2⟩ ⟨a, b, ha, hb, hk' | hk' | hk' | hk'⟩
    · have e : 6 * k + 1 = (6 * a + 1) * (6 * b + 1) := by rw [hk']; ring
      exact not_prime_mul (by omega) (by omega) (e ▸ h2)
    · have e : 6 * k + 1 = (6 * a - 1) * (6 * b - 1) := by rw [hk']; ring
      exact not_prime_mul (by omega) (by omega) (e ▸ h2)
    · have e : 6 * k - 1 = (6 * a - 1) * (6 * b + 1) := by rw [hk']; ring
      exact not_prime_mul (by omega) (by omega) (e ▸ h1)
    · have e : 6 * k - 1 = (6 * a + 1) * (6 * b - 1) := by rw [hk']; ring
      exact not_prime_mul (by omega) (by omega) (e ▸ h1)
  · intro hne
    by_contra hcon
    apply hne
    rcases not_and_or.mp hcon with h | h
    · obtain ⟨d, e, hd, he, hde⟩ := factor (6 * k - 1) (by omega) h
      obtain ⟨q, r, hq, hr0, hr6⟩ := split6 d
      obtain ⟨s, u, hs, hu0, hu6⟩ := split6 e
      have key : d * e = 6 * (6 * q * s + q * u + s * r) + r * u := by rw [hq, hs]; ring
      have hc : (r = 1 ∧ u = 5) ∨ (r = 5 ∧ u = 1) := by
        interval_cases r <;> interval_cases u <;> omega
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨q, s + 1, by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [hq, hs] at hde
        linarith
      · refine ⟨q + 1, s, by omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        rw [hq, hs] at hde
        linarith
    · obtain ⟨d, e, hd, he, hde⟩ := factor (6 * k + 1) (by omega) h
      obtain ⟨q, r, hq, hr0, hr6⟩ := split6 d
      obtain ⟨s, u, hs, hu0, hu6⟩ := split6 e
      have key : d * e = 6 * (6 * q * s + q * u + s * r) + r * u := by rw [hq, hs]; ring
      have hc : (r = 1 ∧ u = 1) ∨ (r = 5 ∧ u = 5) := by
        interval_cases r <;> interval_cases u <;> omega
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨q, s, by omega, by omega, Or.inl ?_⟩
        rw [hq, hs] at hde
        linarith
      · refine ⟨q + 1, s + 1, by omega, by omega, Or.inr (Or.inl ?_)⟩
        rw [hq, hs] at hde
        linarith
