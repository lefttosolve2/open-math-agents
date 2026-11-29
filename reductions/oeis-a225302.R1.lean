import OMAStatements.S_oeis_a225302

-- Reduction oeis-a225302.R1 of A225302: Smallest prime p such that n*(p-1)-1 and n*(p+1)+1 are both prime, or 0 if no such p exists.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves the elementary half (Greathouse's criterion forces a(n) = 0, by working mod 3)
-- and the small cases p = 2, 3, 5 of the converse. H1 and H2 are the Dickson-type existence claims.

namespace OMA.R_oeis_a225302_R1

open OMA.S_oeis_a225302

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 3 = 0 → ∃ p, Witness n p

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 3 = 2 → ∃ p, Witness n p

lemma crit_no_witness {n : ℕ} (hc : Crit n) : ¬ ∃ p, Witness n p := by
  rintro ⟨p, hp, h1, h2⟩
  obtain ⟨hn3, c1, c2, c3⟩ := hc
  by_cases hp2 : p = 2
  · subst hp2
    apply c1
    refine ⟨by simpa using h1, by simpa [mul_comm] using h2⟩
  by_cases hp3 : p = 3
  · subst hp3
    apply c2
    refine ⟨by simpa [mul_comm] using h1, by simpa [mul_comm] using h2⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra h
    interval_cases p <;> simp_all <;> exact absurd hp (by decide)
  have hp3' : p % 3 ≠ 0 := by
    intro h
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 this
    omega
  have hn1 : 1 ≤ n := by omega
  rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h
  · -- 3 divides n(p+1)+1
    have hm : (n * (p + 1)) % 3 = 2 := by
      rw [Nat.mul_mod, hn3, Nat.add_mod, h]
    have hd : 3 ∣ n * (p + 1) + 1 := by omega
    rcases (Nat.Prime.eq_one_or_self_of_dvd h2 3 hd) with h' | h'
    · omega
    · have : n * (p + 1) ≥ 1 * 6 := Nat.mul_le_mul hn1 (by omega)
      omega
  · -- 3 divides n(p-1)-1
    have hm : (n * (p - 1)) % 3 = 1 := by
      rw [Nat.mul_mod, hn3]
      have : (p - 1) % 3 = 1 := by omega
      rw [this]
    have hd : 3 ∣ n * (p - 1) - 1 := by omega
    rcases (Nat.Prime.eq_one_or_self_of_dvd h1 3 hd) with h' | h'
    · omega
    · have h4 : n * (p - 1) = 4 := by omega
      have hn : n = 1 := by
        by_contra hn
        have : n * (p - 1) ≥ 2 * 4 := Nat.mul_le_mul (by omega) (by omega)
        omega
      subst hn
      exact c3 ⟨by norm_num, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225302.main := by
  intro hH1 hH2 n hn
  constructor
  · intro hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
      · exact absurd (hH1 n hn h) hw
      · exact h
      · exact absurd (hH2 n hn h) hw
    · rintro ⟨a, b⟩
      exact hw ⟨2, Nat.prime_two, by simpa using a, by simpa [mul_comm] using b⟩
    · rintro ⟨a, b⟩
      exact hw ⟨3, Nat.prime_three, by simpa [mul_comm] using a, by simpa [mul_comm] using b⟩
    · rintro ⟨a, b⟩
      have hn1 : n = 1 := by
        rcases Nat.even_or_odd n with he | ho
        · have : 2 ∣ n + 2 := by rcases he with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two b).1 this
          omega
        · have : 2 ∣ n + 1 := by rcases ho with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two a).1 this
          omega
      subst hn1
      exact hw ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact crit_no_witness

end OMA.R_oeis_a225302_R1
