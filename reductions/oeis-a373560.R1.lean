import OMAStatements.S_oeis_a373560

-- Prime-quintuple construction for the five consecutive six-divisor numbers.
-- Credit: @para1lel

namespace OMA.R_oeis_a373560_R1

private theorem card_divisors_sq_mul {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hab : a ≠ b) : (a ^ 2 * b).divisors.card = 6 := by
  have hcop : (a ^ 2).Coprime b := ((Nat.coprime_primes ha hb).2 hab).pow_left 2
  rw [hcop.card_divisors_mul, Nat.divisors_prime_pow ha, hb.divisors]
  simp [hb.ne_one.symm]

private theorem run_of_tuple {p q a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqa : q ≠ 2)
    (ha : a.Prime) (haa : a ≠ p) (hb : b.Prime) (hbb : b ≠ 3)
    (hc : c.Prime) (hcc : c ≠ 2) (hd : d.Prime) (hdd : d ≠ 5)
    (h₀ : p ^ 2 * a + 1 = 2 * q ^ 2) (h₂ : 2 * q ^ 2 + 1 = 9 * b)
    (h₃ : q ^ 2 + 1 = 2 * c) (h₄ : 2 * q ^ 2 + 3 = 25 * d) :
    ∃ m : ℕ, p ^ 2 ∣ m ∧ ∀ i : ℕ, i < 5 → (m + i).divisors.card = 6 := by
  refine ⟨p ^ 2 * a, ⟨a, rfl⟩, ?_⟩
  intro i hi
  interval_cases i
  · simpa using card_divisors_sq_mul hp ha haa.symm
  · rw [h₀, mul_comm 2]
    exact card_divisors_sq_mul hq Nat.prime_two hqa
  · rw [show p ^ 2 * a + 2 = 3 ^ 2 * b by norm_num; omega]
    exact card_divisors_sq_mul Nat.prime_three hb hbb.symm
  · rw [show p ^ 2 * a + 3 = 2 ^ 2 * c by norm_num; omega]
    exact card_divisors_sq_mul Nat.prime_two hc hcc.symm
  · rw [show p ^ 2 * a + 4 = 5 ^ 2 * d by norm_num; omega]
    exact card_divisors_sq_mul (by decide) hd hdd.symm

/-- The polynomial construction for primes in the class 1 modulo 8. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 8 = 1 →
  ∃ q a b c d : ℕ, q.Prime ∧ q ≠ 2 ∧
    a.Prime ∧ a ≠ p ∧ b.Prime ∧ b ≠ 3 ∧ c.Prime ∧ c ≠ 2 ∧ d.Prime ∧ d ≠ 5 ∧
    p ^ 2 * a + 1 = 2 * q ^ 2 ∧ 2 * q ^ 2 + 1 = 9 * b ∧
    q ^ 2 + 1 = 2 * c ∧ 2 * q ^ 2 + 3 = 25 * d

/-- The polynomial construction for primes in the class 7 modulo 8. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 8 = 7 →
  ∃ q a b c d : ℕ, q.Prime ∧ q ≠ 2 ∧
    a.Prime ∧ a ≠ p ∧ b.Prime ∧ b ≠ 3 ∧ c.Prime ∧ c ≠ 2 ∧ d.Prime ∧ d ≠ 5 ∧
    p ^ 2 * a + 1 = 2 * q ^ 2 ∧ 2 * q ^ 2 + 1 = 9 * b ∧
    q ^ 2 + 1 = 2 * c ∧ 2 * q ^ 2 + 3 = 25 * d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373560.main := by
  intro h₁ h₂ p hp hmod
  have htuple := hmod.elim (h₁ p hp) (h₂ p hp)
  obtain ⟨q, a, b, c, d, hq, hqa, ha, haa, hb, hbb, hc, hcc, hd, hdd, h₀, h₂', h₃, h₄⟩ := htuple
  exact run_of_tuple hp hq hqa ha haa hb hbb hc hcc hd hdd h₀ h₂' h₃ h₄

end OMA.R_oeis_a373560_R1
