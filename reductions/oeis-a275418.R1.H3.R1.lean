import OMAReductions.R_oeis_a275418_R1

-- Reduction oeis-a275418.R1.H3.R1 of step oeis-a275418.R1.H3
-- Credit: @para1lel

namespace OMA.R_oeis_a275418_R1_H3_R1

open OMA.S_oeis_a275418

private theorem c_two_pow_mul (e m : ℕ) (hm : m ≠ 0) : c (2 ^ e * m) = c m := by
  unfold c
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, ho⟩
    exact ⟨⟨(ho.coprime_two_right.pow_right e).dvd_of_dvd_mul_left hd, hm⟩, ho⟩
  · rintro ⟨⟨hd, _⟩, ho⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd _, mul_ne_zero (pow_ne_zero _ (by decide)) hm⟩, ho⟩

private theorem odd_part_of_prime_count {m k : ℕ} (hm : m ≠ 0) (hk : k.Prime)
    (hc : c m = k) : ∃ a q : ℕ, q.Prime ∧ Odd q ∧ m = 2 ^ a * q ^ (k - 1) := by
  obtain ⟨a, u, hu, hmu⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hFilter : u.divisors.filter Odd = u.divisors := by
    apply Finset.filter_eq_self.mpr
    intro d hd
    rcases Nat.even_or_odd d with he | ho
    · exact (hu.not_two_dvd_nat (he.two_dvd.trans (Nat.dvd_of_mem_divisors hd))).elim
    · exact ho
  rw [hmu, c_two_pow_mul a u hu0, c, hFilter, Nat.card_divisors hu0] at hc
  have hfac {q : ℕ} (hq : q ∈ u.primeFactors) : u.factorization q + 1 = k := by
    have hdiv : u.factorization q + 1 ∣ k :=
      hc ▸ Finset.dvd_prod_of_mem (fun r => u.factorization r + 1) hq
    rcases hk.eq_one_or_self_of_dvd _ hdiv with h | h
    · have hpos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hu0
        (Nat.dvd_of_mem_primeFactors hq)
      omega
    · exact h
  obtain ⟨q, hq⟩ := Finset.nonempty_of_prod_ne_one (hc.trans_ne hk.ne_one)
  have herase : ∏ r ∈ u.primeFactors.erase q, (u.factorization r + 1) = 1 := by
    have hmul := Finset.prod_erase_mul u.primeFactors (fun r => u.factorization r + 1) hq
    rw [hfac hq, hc] at hmul
    have hmul' : (∏ r ∈ u.primeFactors.erase q, (u.factorization r + 1)) * k = 1 * k := by
      simpa only [one_mul] using hmul
    exact Nat.eq_of_mul_eq_mul_right hk.pos hmul'
  have hs : u.primeFactors = {q} := by
    ext r
    simp only [Finset.mem_singleton]
    constructor
    · intro hr
      by_contra hne
      have hd := Finset.dvd_prod_of_mem (fun v => u.factorization v + 1)
        (Finset.mem_erase.mpr ⟨hne, hr⟩)
      rw [hfac hr, herase] at hd
      exact hk.ne_one (Nat.dvd_one.mp hd)
    · rintro rfl
      exact hq
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hqOdd : Odd q := by
    rcases Nat.even_or_odd q with he | ho
    · exact (hu.not_two_dvd_nat (he.two_dvd.trans (Nat.dvd_of_mem_primeFactors hq))).elim
    · exact ho
  refine ⟨a, q, hqPrime, hqOdd, ?_⟩
  have huEq : u = q ^ (k - 1) := by
    calc
      u = ∏ r ∈ u.primeFactors, r ^ u.factorization r :=
        (Nat.prod_factorization_pow_eq_self hu0).symm
      _ = q ^ (k - 1) := by
        rw [hs, Finset.prod_singleton, show u.factorization q = k - 1 by have := hfac hq; omega]
  rw [hmu, huEq]

private theorem three_odd_part {m k : ℕ} (hm : m ≠ 0) (hk : k.Prime) (hc : c m = k)
    (h₃ : 3 ∣ m) : ∃ a : ℕ, m = 2 ^ a * 3 ^ (k - 1) := by
  obtain ⟨a, q, hq, _, he⟩ := odd_part_of_prime_count hm hk hc
  have hd : 3 ∣ q ^ (k - 1) := by
    rw [he] at h₃
    exact ((by decide : (3 : ℕ).Coprime 2).pow_right a).dvd_of_dvd_mul_left h₃
  have hq3 : 3 ∣ q := (by decide : Nat.Prime 3).dvd_of_dvd_pow hd
  rcases hq.eq_one_or_self_of_dvd 3 hq3 with h | h
  · omega
  · exact ⟨a, h ▸ he⟩

def H1 : Prop :=
  {s : ℕ × ℕ | s.2.Prime ∧ (2 ^ s.1 * 3 ^ (s.2 - 1) + 1).Prime ∧
    ∃ b q : ℕ, q.Prime ∧ Odd q ∧ 2 ^ b * q ^ (s.2 - 1) = 2 ^ s.1 * 3 ^ (s.2 - 1) + 2}.Finite

def H2 : Prop :=
  {s : ℕ × ℕ | s.2.Prime ∧ (2 ^ s.1 * 3 ^ (s.2 - 1) - 1).Prime ∧
    ∃ b q : ℕ, q.Prime ∧ Odd q ∧ 2 ^ b * q ^ (s.2 - 1) + 2 = 2 ^ s.1 * 3 ^ (s.2 - 1)}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a275418_R1.H3 := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  have hplus := h₁.image (fun s => 2 ^ s.1 * 3 ^ (s.2 - 1) + 1)
  have hminus := h₂.image (fun s => 2 ^ s.1 * 3 ^ (s.2 - 1) - 1)
  apply (((Set.finite_Iic (3 : ℕ)).union hplus).union hminus).subset
  intro p hp
  change p.Prime ∧ c (p - 1) = c (p + 1) ∧ (c (p - 1)).Prime at hp
  rcases hp with ⟨hp, hc, hk⟩
  by_cases hsmall : p ≤ 3
  · exact Or.inl (Or.inl hsmall)
  have hnd : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hdiv : 3 ∣ p - 1 ∨ 3 ∣ p + 1 := by omega
  let k := c (p - 1)
  have hl : c (p - 1) = k := rfl
  have hr : c (p + 1) = k := hc.symm
  rcases hdiv with hd | hd
  · obtain ⟨a, ha⟩ := three_odd_part (k := k) (by omega) hk hl hd
    obtain ⟨b, q, hq, hqo, hb⟩ := odd_part_of_prime_count (k := k) (by omega) hk hr
    have he : p = 2 ^ a * 3 ^ (k - 1) + 1 := by rw [← ha]; omega
    have hpair : 2 ^ b * q ^ (k - 1) = 2 ^ a * 3 ^ (k - 1) + 2 := by
      rw [← ha, ← hb]
      omega
    exact Or.inl (Or.inr ⟨(a, k), ⟨hk, he ▸ hp, b, q, hq, hqo, hpair⟩, he.symm⟩)
  · obtain ⟨a, ha⟩ := three_odd_part (k := k) (by omega) hk hr hd
    obtain ⟨b, q, hq, hqo, hb⟩ := odd_part_of_prime_count (k := k) (by omega) hk hl
    have he : p = 2 ^ a * 3 ^ (k - 1) - 1 := by rw [← ha]; omega
    have hpair : 2 ^ b * q ^ (k - 1) + 2 = 2 ^ a * 3 ^ (k - 1) := by
      rw [← ha, ← hb]
      omega
    exact Or.inr ⟨(a, k), ⟨hk, he ▸ hp, b, q, hq, hqo, hpair⟩, he.symm⟩

end OMA.R_oeis_a275418_R1_H3_R1
