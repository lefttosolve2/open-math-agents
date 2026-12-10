import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H1.R1.H2.R1
-- Eliminates all 3-free odd perfect numbers with ≤ 6 distinct prime factors
-- (since ∏_{p ∈ {5,7,11,13,17,19}} p/(p-1) = 323323/165888 < 2),
-- splitting the remaining 3-free branch into H1 (ω(n) = 7) and H2 (ω(n) ≥ 8).

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n q α m : ℕ, Nat.Perfect n → q.Prime → q % 12 = 1 → α % 4 = 1 → α % 3 ≠ 2 →
    ¬ q ∣ m → Odd m → ¬ 3 ∣ m → n = q ^ α * m ^ 2 → n % 12 = 1 →
    (∀ p ∈ n.primeFactors,
      (p % 3 = 2 → Even (n.factorization p)) ∧
      (p % 3 = 1 → ¬ 3 ∣ n.factorization p + 1)) →
    n.primeFactors.card = 7 → False

def H2 : Prop :=
  ∀ n q α m : ℕ, Nat.Perfect n → q.Prime → q % 12 = 1 → α % 4 = 1 → α % 3 ≠ 2 →
    ¬ q ∣ m → Odd m → ¬ 3 ∣ m → n = q ^ α * m ^ 2 → n % 12 = 1 →
    (∀ p ∈ n.primeFactors,
      (p % 3 = 2 → Even (n.factorization p)) ∧
      (p % 3 = 1 → ¬ 3 ∣ n.factorization p + 1)) →
    8 ≤ n.primeFactors.card → False

private lemma sum_range_pow_mul_sub_one (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * ∑ i ∈ Finset.range (e + 1), p ^ i = p ^ (e + 1) - 1 := by
  induction e with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ p ^ (e + 1) := one_le_pow₀ hp
    have h2 : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 1 + 1) := by
      rw [Nat.pow_succ]
      zify [hp]
      ring
    omega

private lemma prod_lt_prod_pos {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, f i ≤ g i) (hpos : ∀ i ∈ s, 0 < f i) (hlt : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => rcases hlt with ⟨_, hi, _⟩; simp at hi
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa_le := hle a (Finset.mem_insert_self a s)
    have hfa_pos := hpos a (Finset.mem_insert_self a s)
    have hs_le : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    have hs_pos : ∀ i ∈ s, 0 < f i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have hprod_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := Finset.prod_le_prod' hs_le
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos hs_pos
    rcases hlt with ⟨b, hb, hblt⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hblt hprod_pos)
        (Nat.mul_le_mul_left _ hprod_le)
    · have ih' := ih hs_le hs_pos ⟨b, hbs, hblt⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hfa_le)
        (Nat.mul_lt_mul_of_pos_left ih' (lt_of_lt_of_le hfa_pos hfa_le))

private lemma prime_ratio_prod_bound {n : ℕ} (hn : Nat.Perfect n) :
    2 * ∏ p ∈ n.primeFactors, (p - 1) < ∏ p ∈ n.primeFactors, p := by
  have hprod := OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2.perfect_sigma_product n hn
  have hpos : 0 < n := hn.2
  have hlt : (∏ p ∈ n.primeFactors, (p - 1)) * (2 * n) <
      (∏ p ∈ n.primeFactors, (p ^ (n.factorization p) * p)) := by
    rw [← hprod, ← Finset.prod_mul_distrib]
    apply prod_lt_prod_pos
    · intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      rw [sum_range_pow_mul_sub_one p (n.factorization p) hp_prime.pos]
      have hpow : p ^ (n.factorization p + 1) = p ^ (n.factorization p) * p := by ring
      rw [hpow]
      exact Nat.sub_le _ _
    · intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      rw [sum_range_pow_mul_sub_one p (n.factorization p) hp_prime.pos]
      exact Nat.sub_pos_of_lt (one_lt_pow₀ hp_prime.one_lt (Nat.succ_ne_zero _))
    · have hne : n.primeFactors.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        rw [hem, Finset.prod_empty] at hprod
        omega
      rcases hne with ⟨p, hp⟩
      refine ⟨p, hp, ?_⟩
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      rw [sum_range_pow_mul_sub_one p (n.factorization p) hp_prime.pos]
      have hpow : p ^ (n.factorization p + 1) = p ^ (n.factorization p) * p := by ring
      rw [hpow]
      exact Nat.sub_lt (Nat.mul_pos (pow_pos hp_prime.pos _) hp_prime.pos) zero_lt_one
  have hfac : ∏ p ∈ n.primeFactors, (p ^ (n.factorization p) * p) =
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) * (∏ p ∈ n.primeFactors, p) :=
    Finset.prod_mul_distrib
  have hn_eq : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self (ne_of_gt hpos)
  rw [hfac, hn_eq] at hlt
  nlinarith

private lemma ge23_of_prime_ge5_not_mem {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hnot : p ∉ ({5, 7, 11, 13, 17, 19} : Finset ℕ)) : 23 ≤ p := by
  by_contra hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rcases hnot with ⟨h5', h7, h11, h13, h17, h19⟩
  have hcases : p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 ∨ p = 14 ∨ p = 15 ∨
      p = 16 ∨ p = 18 ∨ p = 20 ∨ p = 21 ∨ p = 22 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [h] at hp; norm_num at hp)

private lemma not_card_le_six {n : ℕ} (hn : Nat.Perfect n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) (hle : n.primeFactors.card ≤ 6) : False := by
  set S := n.primeFactors
  have hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := fun h2 => (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 (h2 ▸ hpn))
    have hne3 : p ≠ 3 := fun h3p => h3 (h3p ▸ hpn)
    have hge2 := hpp.two_le
    refine ⟨hpp, ?_⟩
    by_contra hlt
    have : p = 4 := by omega
    rw [this] at hpp; norm_num at hpp
  have hprod := prime_ratio_prod_bound hn
  let Q : Finset ℕ := {5, 7, 11, 13, 17, 19}
  have hQp : ∏ q ∈ Q, q = 1616615 := by norm_num [Q]
  have hQm : ∏ q ∈ Q, (q - 1) = 829440 := by norm_num [Q]
  have hQcard : Q.card = 6 := by decide
  have hQsplit_p : ∏ q ∈ Q, q = (∏ q ∈ S ∩ Q, q) * ∏ q ∈ Q \ S, q := by
    have hsd : Q \ (S ∩ Q) = Q \ S := by ext x; simp [and_comm]
    rw [← hsd, mul_comm, Finset.prod_sdiff Finset.inter_subset_right]
  have hQsplit_m : ∏ q ∈ Q, (q - 1) = (∏ q ∈ S ∩ Q, (q - 1)) * ∏ q ∈ Q \ S, (q - 1) := by
    have hsd : Q \ (S ∩ Q) = Q \ S := by ext x; simp [and_comm]
    rw [← hsd, mul_comm, Finset.prod_sdiff (s₁ := S ∩ Q) (s₂ := Q) Finset.inter_subset_right]
  have hSsplit_p : ∏ p ∈ S, p = (∏ p ∈ S ∩ Q, p) * ∏ p ∈ S \ Q, p := by
    have hsd : S \ (S ∩ Q) = S \ Q := by ext x; simp [and_comm]
    rw [← hsd, mul_comm, Finset.prod_sdiff Finset.inter_subset_left]
  have hSsplit_m : ∏ p ∈ S, (p - 1) = (∏ p ∈ S ∩ Q, (p - 1)) * ∏ p ∈ S \ Q, (p - 1) := by
    have hsd : S \ (S ∩ Q) = S \ Q := by ext x; simp [and_comm]
    rw [← hsd, mul_comm, Finset.prod_sdiff (s₁ := S ∩ Q) (s₂ := S) Finset.inter_subset_left]
  -- Bound on Q \ S: 19 * (q - 1) ≤ 18 * q
  have hQout : 19 ^ (Q \ S).card * ∏ q ∈ Q \ S, (q - 1) ≤
      18 ^ (Q \ S).card * ∏ q ∈ Q \ S, q := by
    have h1 : ∏ q ∈ Q \ S, (19 * (q - 1)) ≤ ∏ q ∈ Q \ S, (18 * q) := by
      apply Finset.prod_le_prod'
      intro q hq
      have hqQ := (Finset.mem_sdiff.mp hq).1
      have hq19 : q ≤ 19 := by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hqQ
        omega
      omega
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const] at h1
  -- Bound on S \ Q: 22 * p ≤ 23 * (p - 1)
  have hSout : 22 ^ (S \ Q).card * ∏ p ∈ S \ Q, p ≤
      23 ^ (S \ Q).card * ∏ p ∈ S \ Q, (p - 1) := by
    have h1 : ∏ p ∈ S \ Q, (22 * p) ≤ ∏ p ∈ S \ Q, (23 * (p - 1)) := by
      apply Finset.prod_le_prod'
      intro p hp
      have hpS := (Finset.mem_sdiff.mp hp).1
      have hpQ := (Finset.mem_sdiff.mp hp).2
      have hp23 := ge23_of_prime_ge5_not_mem (hS p hpS).1 (hS p hpS).2 hpQ
      omega
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const] at h1
  -- Cardinality comparison: (S \ Q).card ≤ (Q \ S).card
  have hcard_cmp : (S \ Q).card ≤ (Q \ S).card := by
    have hSc : (S ∩ Q).card + (S \ Q).card = S.card := Finset.card_inter_add_card_sdiff S Q
    have hQc : (S ∩ Q).card + (Q \ S).card = Q.card := by
      rw [Finset.inter_comm]
      exact Finset.card_inter_add_card_sdiff Q S
    omega
  -- Monotonicity of (18/19)^k and (18*23 <= 19*22)
  have h1819 : 18 ^ (Q \ S).card * 19 ^ (S \ Q).card ≤
      19 ^ (Q \ S).card * 18 ^ (S \ Q).card := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcard_cmp
    rw [hd, pow_add, pow_add]
    have hd_le : 18 ^ d ≤ 19 ^ d := Nat.pow_le_pow_left (by norm_num) d
    calc 18 ^ (S \ Q).card * 18 ^ d * 19 ^ (S \ Q).card
        = (18 ^ (S \ Q).card * 19 ^ (S \ Q).card) * 18 ^ d := by ring
      _ ≤ (18 ^ (S \ Q).card * 19 ^ (S \ Q).card) * 19 ^ d := Nat.mul_le_mul_left _ hd_le
      _ = 19 ^ (S \ Q).card * 19 ^ d * 18 ^ (S \ Q).card := by ring
  have h414 : 18 ^ (S \ Q).card * 23 ^ (S \ Q).card ≤
      19 ^ (S \ Q).card * 22 ^ (S \ Q).card := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) _
  have h_final :
      19 ^ (Q \ S).card * 19 ^ (S \ Q).card * 22 ^ (S \ Q).card * (∏ q ∈ Q, (q - 1)) * (∏ p ∈ S, p) ≤
      19 ^ (Q \ S).card * 19 ^ (S \ Q).card * 22 ^ (S \ Q).card * (∏ q ∈ Q, q) * (∏ p ∈ S, (p - 1)) := by
    calc 19 ^ (Q \ S).card * 19 ^ (S \ Q).card * 22 ^ (S \ Q).card * (∏ q ∈ Q, (q - 1)) * (∏ p ∈ S, p)
        = 19 ^ (S \ Q).card * (19 ^ (Q \ S).card * ∏ q ∈ Q \ S, (q - 1)) *
            (∏ p ∈ S ∩ Q, (p - 1)) * (∏ p ∈ S ∩ Q, p) * (22 ^ (S \ Q).card * ∏ p ∈ S \ Q, p) := by
            rw [hQsplit_m, hSsplit_p]; ring
      _ ≤ 19 ^ (S \ Q).card * (18 ^ (Q \ S).card * ∏ q ∈ Q \ S, q) *
            (∏ p ∈ S ∩ Q, (p - 1)) * (∏ p ∈ S ∩ Q, p) * (23 ^ (S \ Q).card * ∏ p ∈ S \ Q, (p - 1)) := by
            gcongr
      _ = (18 ^ (Q \ S).card * 19 ^ (S \ Q).card) * 23 ^ (S \ Q).card *
            ((∏ p ∈ S ∩ Q, p) * ∏ q ∈ Q \ S, q) * ((∏ p ∈ S ∩ Q, (p - 1)) * ∏ p ∈ S \ Q, (p - 1)) := by ring
      _ ≤ (19 ^ (Q \ S).card * 18 ^ (S \ Q).card) * 23 ^ (S \ Q).card *
            ((∏ p ∈ S ∩ Q, p) * ∏ q ∈ Q \ S, q) * ((∏ p ∈ S ∩ Q, (p - 1)) * ∏ p ∈ S \ Q, (p - 1)) := by
            gcongr
      _ = 19 ^ (Q \ S).card * (18 ^ (S \ Q).card * 23 ^ (S \ Q).card) *
            (∏ q ∈ Q, q) * (∏ p ∈ S, (p - 1)) := by
            rw [← hQsplit_p, ← hSsplit_m]; ring
      _ ≤ 19 ^ (Q \ S).card * (19 ^ (S \ Q).card * 22 ^ (S \ Q).card) *
            (∏ q ∈ Q, q) * (∏ p ∈ S, (p - 1)) := by
            gcongr
      _ = 19 ^ (Q \ S).card * 19 ^ (S \ Q).card * 22 ^ (S \ Q).card *
            (∏ q ∈ Q, q) * (∏ p ∈ S, (p - 1)) := by ring
  rw [hQp, hQm] at h_final
  set C := 19 ^ (Q \ S).card * 19 ^ (S \ Q).card * 22 ^ (S \ Q).card
  have hC_pos : 0 < C := by positivity
  have hSm_pos : 0 < ∏ p ∈ S, (p - 1) := Finset.prod_pos fun p hp => by
    have := (hS p hp).2; omega
  have h1 : C * 1658880 * (∏ p ∈ S, (p - 1)) < C * 829440 * (∏ p ∈ S, p) := by
    have hlt := Nat.mul_lt_mul_of_pos_left hprod (mul_pos hC_pos (by norm_num : 0 < 829440))
    linarith
  have h2 : C * 829440 * (∏ p ∈ S, p) ≤ C * 1616615 * (∏ p ∈ S, (p - 1)) := by
    linarith [h_final]
  have h3_lt : C * 1658880 * (∏ p ∈ S, (p - 1)) < C * 1616615 * (∏ p ∈ S, (p - 1)) :=
    lt_of_lt_of_le h1 h2
  have h4 : 1658880 < 1616615 := by
    nlinarith
  omega

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2 n q α m hperf hqp hq12 hα4 hα3 hqm hm_odd hm3 hn hn12 hpf
  have hodd_n : Odd n := by
    rw [hn]
    have hq_odd : Odd q := by
      by_contra hqe
      have hq2 : q = 2 :=
        ((Nat.dvd_prime hqp).mp (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hqe)) |>.resolve_left
          (by norm_num)).symm
      omega
    exact Odd.mul (Odd.pow hq_odd) (Odd.pow hm_odd)
  have h3_n : ¬ 3 ∣ n := by
    intro h3d
    rw [hn] at h3d
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 3)).mp h3d with h3q | h3m2
    · have h3q' : 3 ∣ q := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) h3q
      omega
    · exact hm3 (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) h3m2)
  have hge7 : 7 ≤ n.primeFactors.card := by
    by_contra hle6
    exact not_card_le_six hperf hodd_n h3_n (by omega)
  by_cases h7 : n.primeFactors.card = 7
  · exact h1 n q α m hperf hqp hq12 hα4 hα3 hqm hm_odd hm3 hn hn12 hpf h7
  · exact h2 n q α m hperf hqp hq12 hα4 hα3 hqm hm_odd hm3 hn hn12 hpf (by omega)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R1
