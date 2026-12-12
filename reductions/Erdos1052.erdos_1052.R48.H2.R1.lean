import OMAReductions.R_Erdos1052_erdos_1052_R48

namespace OMA.R_Erdos1052_erdos_1052_R48_H2_R1

open Finset

/-- The unitary divisor product formula, separating the power of two.
The positive exponent also uses evenness of unitary perfect numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ a m : ℕ, 0 < a ∧ Odd m ∧ n = 2 ^ a * m ∧ (2 ^ a + 1) * (∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)) = 2 * n

/-- For odd unitary deficient numbers, bound the exponent when the ratio
of twice the number to its deficiency is one more than a power of two. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ m a : ℕ, Odd m → (∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)) < 2 * m →
    (2 ^ a + 1) * (2 * m - (∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1))) = 2 * m → a ≤ B

theorem support_dvd (m : ℕ) (hm : Odd m) : 2 ^ m.primeFactors.card ∣ (∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)) := by
  rw [← prod_const]
  apply prod_dvd_prod_of_dvd
  intro p hp
  have hd := (Nat.mem_primeFactors.mp hp).2.1
  have ho : Odd p := Nat.coprime_two_left.mp (hm.coprime_two_left.of_dvd_right hd)
  obtain ⟨k, hk⟩ := (ho.pow : Odd (p ^ m.factorization p))
  exact ⟨k + 1, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R48.H2 := by
  intro hprod ⟨B, hB⟩
  refine ⟨B + 2, ?_⟩
  intro n hn
  obtain ⟨a, m, ha, hm, he, hu⟩ := hprod n hn
  have hpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hid : (2 ^ a + 1) * (2 * m) = (2 ^ a + 1) * (∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)) + 2 * m := by
    rw [hu, he]
    ring
  have hlt : (∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)) < 2 * m := by
    by_contra! h
    have := Nat.mul_le_mul_left (2 ^ a + 1) h
    omega
  have hab := hB m a hm hlt (by rw [Nat.mul_sub, hid]; omega)
  have hd : 2 ^ m.primeFactors.card ∣ 2 ^ (a + 1) * m := by
    rw [show 2 ^ (a + 1) * m = 2 * n by rw [he, pow_succ]; ring, ← hu]
    exact dvd_mul_of_dvd_right (support_dvd m hm) _
  have hc := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((hm.coprime_two_left.pow_left m.primeFactors.card).dvd_of_dvd_mul_right hd)
  have hs : n.primeFactors ⊆ insert 2 m.primeFactors := by
    intro p hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    rw [he] at hpn
    rcases hpp.dvd_mul.mp hpn with h | h
    · exact mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp
        (hpp.dvd_of_dvd_pow h)))
    · exact mem_insert.mpr (.inr (Nat.mem_primeFactors.mpr ⟨hpp, h, hpos.ne'⟩))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by omega))

end OMA.R_Erdos1052_erdos_1052_R48_H2_R1
