import OMAStatements.S_oeis_a099019

-- Reduction oeis-a099019.R1 of A099019: composites that are neither a sum nor a difference of
-- two primes.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves the odd case: an odd composite k that is not a sum or difference of two primes
-- has k >= 9, and k - 2, k + 2 are not prime (else k = (k-2) + 2 or k = (k+2) - 2).
-- H1, H2: every even k > 2 is a sum or a difference of two primes (Goldbach-type), split mod 4.

namespace OMA.R_oeis_a099019_R1

def H1 : Prop := ∀ k : ℕ, 2 < k → k % 4 = 0 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k)

def H2 : Prop := ∀ k : ℕ, 2 < k → k % 4 = 2 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099019.main := by
  intro h1 h2 k hk hnp hs hd
  have hodd : Odd k := by
    rcases Nat.even_or_odd k with he | ho
    · exfalso
      have hk2 : k ≠ 2 := fun h => hnp (h ▸ Nat.prime_two)
      have hk3 : 2 < k := by omega
      obtain ⟨p, q, hp, hq, h | h⟩ :=
        (if h4 : k % 4 = 0 then h1 k hk3 h4 else h2 k hk3 (by rcases he with ⟨t, ht⟩; omega))
      · exact hs p q hp hq h
      · exact hd p q hp hq h
    · exact ho
  have hk9 : 9 ≤ k := by
    by_contra h
    rcases hodd with ⟨t, ht⟩
    have : t ≤ 3 := by omega
    interval_cases t <;> simp_all <;> norm_num at hnp
  refine ⟨hodd, by omega, ?_, ?_⟩
  · intro hp
    exact hs (k - 2) 2 hp Nat.prime_two (by omega)
  · intro hp
    exact hd (k + 2) 2 hp Nat.prime_two (by omega)

end OMA.R_oeis_a099019_R1
