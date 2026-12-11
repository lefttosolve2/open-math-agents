import OMAStatements.S_oeis_a066852

-- Reduction oeis-a066852.R1 of A066852.
-- Credit: @para1lel
-- Earlier desk work identified the valuation match and the prime-decrement product.

namespace OMA.R_oeis_a066852_R1

private theorem odd_square_succ {n : ℕ} (hn : Even n) : Odd (n ^ 2 + 1) := by
  exact (hn.pow_of_ne_zero (by decide)).add_one

private theorem odd_of_dvd {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact fun h => hb.not_two_dvd_nat (h.trans hab)

private theorem coprime_square_succ (n : ℕ) : n.Coprime (n ^ 2 + 1) := by
  rw [pow_two, Nat.coprime_mul_left_add_right]
  exact Nat.coprime_one_right n

/-- Divisibility of the totient by the index depends only on the prime decrements. -/
theorem dvd_totient_iff (n : ℕ) : n ∣ (n ^ 2 + 1).totient ↔
    n ∣ ∏ p ∈ (n ^ 2 + 1).primeFactors, (p - 1) := by
  let m := n ^ 2 + 1
  let P := ∏ p ∈ m.primeFactors, p
  have hd : P ∣ m := Nat.prod_primeFactors_dvd m
  have hdiv : m / P ∣ m := Nat.div_dvd_of_dvd hd
  have hcop : n.Coprime (m / P) := (coprime_square_succ n).coprime_dvd_right hdiv
  change n ∣ m.totient ↔ _
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

/-- On even inputs the two-adic valuation of the totient is a sum over the prime decrements. -/
theorem totient_valuation {n : ℕ} (hn : Even n) : ((n ^ 2 + 1).totient).factorization 2 =
    ∑ p ∈ (n ^ 2 + 1).primeFactors, (p - 1).factorization 2 := by
  let m := n ^ 2 + 1
  let P := ∏ p ∈ m.primeFactors, p
  let D := ∏ p ∈ m.primeFactors, (p - 1)
  have hm : Odd m := odd_square_succ hn
  have hP : P ∣ m := Nat.prod_primeFactors_dvd m
  have hodd := odd_of_dvd hm (Nat.div_dvd_of_dvd hP)
  have h0 : m / P ≠ 0 := by
    intro h
    exact hodd.not_two_dvd_nat (h ▸ dvd_zero 2)
  have ht : m.totient = m / P * D := Nat.totient_eq_div_primeFactors_mul m
  have hD : D ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have := hprime.two_le
    omega
  change m.totient.factorization 2 = _
  rw [ht, Nat.factorization_mul h0 hD, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hodd.not_two_dvd_nat, zero_add]
  exact Nat.factorization_prod_apply (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega)

private theorem prime_factor_ge_five {n p : ℕ} (hn : Even n)
    (hp : p ∈ (n ^ 2 + 1).primeFactors) : 5 ≤ p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hne : p ≠ 2 := fun h => (odd_square_succ hn).not_two_dvd_nat (h ▸ hd)
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt (n := 1) hprime hne hd
  have := hprime.two_le
  omega

/-- An even input gives a totient large enough to bound the index by the cube of its quotient. -/
theorem totient_growth {n : ℕ} (hn : Even n) : (n ^ 2 + 1) ^ 2 ≤ (n ^ 2 + 1).totient ^ 3 := by
  let m := n ^ 2 + 1
  have hm : m ≠ 0 := by dsimp [m]; omega
  change m ^ 2 ≤ m.totient ^ 3
  rw [Nat.totient_eq_prod_factorization hm, Nat.prod_factorization_eq_prod_primeFactors]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm]
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro p hp
  have hp5 := prime_factor_ge_five hn hp
  have he : 0 < m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  let k := m.factorization p - 1
  have heq : m.factorization p = k + 1 := by dsimp [k]; omega
  rw [heq, Nat.add_sub_cancel, pow_succ p k]
  have h4 : 4 ≤ p - 1 := by omega
  have hp2 : p ^ 2 ≤ (p - 1) ^ 3 := by
    calc
      p ^ 2 ≤ (2 * (p - 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (p - 1) ^ 2 := by ring
      _ ≤ (p - 1) * (p - 1) ^ 2 := Nat.mul_le_mul_right _ h4
      _ = (p - 1) ^ 3 := by ring
  have hk : (p ^ k) ^ 2 ≤ (p ^ k) ^ 3 := Nat.pow_le_pow_right (by positivity) (by decide)
  rw [mul_pow, mul_pow]
  exact Nat.mul_le_mul hk hp2

private theorem quotient_cube_bound {n v : ℕ} (hn : 0 < n) (heven : Even n)
    (hv : n * v = (n ^ 2 + 1).totient) : n ≤ v ^ 3 := by
  have h := totient_growth heven
  rw [← hv, mul_pow] at h
  have hl : n ^ 3 * n ≤ (n ^ 2 + 1) ^ 2 := by
    calc
      n ^ 3 * n = (n ^ 2) ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ _) 2
  exact (Nat.le_of_mul_le_mul_left (hl.trans h) (by positivity))

private theorem quotient_le_index {n v : ℕ} (hn : 0 < n)
    (hv : n * v = (n ^ 2 + 1).totient) : v ≤ n := by
  have hpow : 0 < n ^ 2 := by positivity
  have hlt := Nat.totient_lt (n ^ 2 + 1) (by omega)
  rw [← hv] at hlt
  exact Nat.le_of_mul_le_mul_left (show n * v ≤ n * n by rw [← pow_two]; omega) hn

private theorem even_of_odd_quotient {n v : ℕ} (hn : 1 < n) (hv : Odd v)
    (heq : n * v = (n ^ 2 + 1).totient) : Even n := by
  rw [← Nat.not_odd_iff_even]
  intro ho
  have h2 : 2 < n ^ 2 + 1 := by nlinarith
  have h := Nat.totient_even h2
  rw [← heq] at h
  exact (ho.mul hv).not_two_dvd_nat (even_iff_two_dvd.mp h)

private theorem valuation_of_odd_quotient {n v : ℕ} (hn : 0 < n) (hv : Odd v)
    (heq : n * v = (n ^ 2 + 1).totient) : ((n ^ 2 + 1).totient).factorization 2 = n.factorization 2 := by
  rw [← heq, Nat.factorization_mul hn.ne' hv.pos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hv.not_two_dvd_nat, add_zero]

/-- Two-adic matches occur at arbitrarily large even indices. -/
def H1 : Prop := ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Even n ∧ n.factorization 2 =
  ∑ p ∈ (n ^ 2 + 1).primeFactors, (p - 1).factorization 2

/-- Every two-adic match can be followed by one meeting the prime-decrement divisibility condition. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Even n →
  n.factorization 2 = (∑ p ∈ (n ^ 2 + 1).primeFactors, (p - 1).factorization 2) →
  ∃ m : ℕ, n ≤ m ∧ Even m ∧ m.factorization 2 =
    (∑ p ∈ (m ^ 2 + 1).primeFactors, (p - 1).factorization 2) ∧
      m ∣ ∏ p ∈ (m ^ 2 + 1).primeFactors, (p - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066852.main := by
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hN, hne, hnv⟩ := h₁ (N ^ 3)
  obtain ⟨m, hnm, hme, hmv, hmd⟩ := h₂ n (by omega) hne hnv
  have hmp : 0 < m := by omega
  obtain ⟨v, hv⟩ := (dvd_totient_iff m).mpr hmd
  have hpos : 0 < v := by
    have ht := Nat.totient_pos.mpr (show 0 < m ^ 2 + 1 by positivity)
    rw [hv] at ht
    exact (mul_pos_iff_of_pos_left hmp).mp ht
  have hfactor := (totient_valuation hme).trans hmv.symm
  rw [hv, Nat.factorization_mul hmp.ne' hpos.ne', Finsupp.add_apply] at hfactor
  have hf0 : v.factorization 2 = 0 := by omega
  have ho : Odd v := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hd
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne' (k := 1)).mp (by simpa using hd)
    omega
  have hlarge := quotient_cube_bound hmp hme hv.symm
  have hgt : N < v := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 3
    omega
  exact ⟨v, ⟨ho, m, hmp, hv.symm⟩, hgt⟩

/-- Infinitely many odd quotients also imply both input conditions. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a066852.main) : H1 ∧ H2 := by
  have hex (N : ℕ) : ∃ n : ℕ, N < n ∧ Even n ∧ n.factorization 2 =
      (∑ p ∈ (n ^ 2 + 1).primeFactors, (p - 1).factorization 2) ∧
        n ∣ ∏ p ∈ (n ^ 2 + 1).primeFactors, (p - 1) := by
    obtain ⟨v, ⟨hvo, n, hn, hnv⟩, hlarge⟩ := h.exists_gt (max N 1)
    have hle := quotient_le_index hn hnv
    have he := even_of_odd_quotient (by omega) hvo hnv
    have hf := valuation_of_odd_quotient hn hvo hnv
    have hd : n ∣ (n ^ 2 + 1).totient := ⟨v, hnv.symm⟩
    exact ⟨n, by omega, he, hf.symm.trans (totient_valuation he), (dvd_totient_iff n).mp hd⟩
  constructor
  · intro N
    obtain ⟨n, hN, he, hf, _⟩ := hex N
    exact ⟨n, hN, he, hf⟩
  · intro n _ _ _
    obtain ⟨m, hm, he, hf, hd⟩ := hex n
    exact ⟨m, hm.le, he, hf, hd⟩

end OMA.R_oeis_a066852_R1
