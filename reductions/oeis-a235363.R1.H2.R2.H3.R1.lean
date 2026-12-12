import OMAReductions.R_oeis_a235363_R1_H2_R2

-- Credit: @para1lel
-- Source: https://oeis.org/A235363 (Giuga and Carmichael conditions)

namespace OMA.R_oeis_a235363_R1_H2_R2_H3_R1

private def reciprocal (p : ℕ) : ℚ := (p : ℚ)⁻¹

private theorem sum_reciprocal_ge_one {m : ℕ} (hm : 2 < m)
    (hcomp : ¬ m.Prime) (hsq : Squarefree m)
    (hg : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ m/p-1) :
    1 ≤ ∑ p ∈ m.primeFactors, reciprocal p := by
  let s := m.primeFactors
  let total := ∑ p ∈ s, m/p
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hpm : p ∈ s := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
  have hpq : 2 ≤ m/p := by
    have h := Nat.div_mul_cancel hpd
    by_contra! hlt
    interval_cases m/p
    · simp at h; omega
    · simp at h; exact hcomp (h ▸ hp)
  have ht : 2 ≤ total := hpq.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hpm)
  have hdivs (q : ℕ) (hqmem : q ∈ s) : q ∣ total-1 := by
    obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.mp hqmem
    have hsdiv : q ∣ ∑ r ∈ s.erase q, m/r := by
      refine Finset.dvd_sum fun r hr => ?_
      obtain ⟨hrq, hrs⟩ := Finset.mem_erase.mp hr
      obtain ⟨hrp, hrd, _⟩ := Nat.mem_primeFactors.mp hrs
      have hcop : q.Coprime r := hq.coprime_iff_not_dvd.mpr fun hd =>
        hrq ((Nat.prime_dvd_prime_iff_eq hq hrp).mp hd).symm
      rw [Nat.dvd_div_iff_mul_dvd hrd]
      exact hcop.symm.mul_dvd_of_dvd_of_dvd hrd hqd
    have hsum : (∑ r ∈ s.erase q, m/r) + m/q = total :=
      Finset.sum_erase_add _ _ hqmem
    have hqpos : 1 ≤ m/q := Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hq.pos
    rw [show total-1 = (∑ r ∈ s.erase q, m/r) + (m/q-1) by omega]
    exact dvd_add hsdiv (hg q hq hqd)
  have hfull : m ∣ total-1 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply (Nat.prod_primeFactors_dvd_iff (by omega : total-1 ≠ 0)).mpr
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hdivs q hq, by omega⟩
  have hmle : m ≤ total := (Nat.le_of_dvd (by omega) hfull).trans (Nat.sub_le _ _)
  have hrat : (total : ℚ) = (m : ℚ) * ∑ p ∈ s, reciprocal p := by
    simp only [total, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.cast_div_charZero (Nat.dvd_of_mem_primeFactors hp), div_eq_mul_inv, reciprocal]
  have hle : (m : ℚ) ≤ total := by exact_mod_cast hmle
  rw [hrat] at hle
  have hmpos : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  exact (le_of_mul_le_mul_left (by simpa using hle) hmpos)

private def correction (b : ℕ) (small : Finset ℕ) (p : ℕ) : ℚ :=
  if p ∈ small then reciprocal p - reciprocal b else 0

private theorem reciprocal_bound {s small : Finset ℕ} {count b : ℕ}
    (hsize : s.card ≤ count) (heligible : ∀ p ∈ s, p ∈ small ∨ b ≤ p)
    (hb : 0 < b) (hsmall : ∀ p ∈ small, 0 < p ∧ p ≤ b) :
    ∑ p ∈ s, reciprocal p ≤ count * reciprocal b + ∑ p ∈ small, correction b small p := by
  have hc (p : ℕ) (h : p ∈ small) : 0 ≤ correction b small p := by
    rw [correction, if_pos h, sub_nonneg, reciprocal, reciprocal]
    obtain ⟨hp, hpb⟩ := hsmall p h
    gcongr
  calc
    _ ≤ ∑ p ∈ s, (reciprocal b + correction b small p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rcases heligible p hp with hin | hbig
      · rw [correction, if_pos hin]; linarith
      · by_cases hin : p ∈ small
        · rw [correction, if_pos hin]; linarith
        · rw [correction, if_neg hin, add_zero, reciprocal, reciprocal]
          gcongr
    _ = s.card * reciprocal b + ∑ p ∈ s, correction b small p := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by unfold reciprocal; positivity)) (by
      calc
        _ = ∑ p ∈ s.filter (· ∈ small), correction b small p := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro p hp hnot
          have h : p ∉ small := fun hin => hnot (Finset.mem_filter.mpr ⟨hp, hin⟩)
          simp [correction, h]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
          (fun p hp _ => hc p hp))

private theorem odd_prime_factor {n p : ℕ} (hp : p ∈ (2*n+1).primeFactors) : p.Prime ∧ 3 ≤ p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hne : p ≠ 2 := by
    intro h
    subst p
    omega
  exact ⟨hprime, by have := hprime.two_le; omega⟩

set_option maxRecDepth 22000 in
private theorem bound_no_three {n : ℕ} (h3 : ¬ 3 ∣ 2*n+1) (hs : (2*n+1).primeFactors.card ≤ 26) :
    (∑ p ∈ (2*n+1).primeFactors, reciprocal p) < 1 := by
  let small : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103}
  have hcases : ∀ q ∈ Finset.Ico 4 107, q.Prime → q ∈ small := by decide +kernel
  have hsmall : ∀ p ∈ small, 0 < p ∧ p ≤ 107 := by decide +kernel
  have hval : (26 : ℚ) * reciprocal 107 + ∑ p ∈ small, correction 107 small p < 1 := by decide +kernel
  refine (reciprocal_bound hs (b := 107) ?_ (by decide) hsmall).trans_lt hval
  intro p hp
  obtain ⟨hprime, hlow⟩ := odd_prime_factor hp
  by_cases hb : 107 ≤ p
  · exact Or.inr hb
  · have hne : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    exact Or.inl (hcases p (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hprime)

set_option maxRecDepth 22000 in
private theorem bound_with_three {n : ℕ} (h3 : 3 ∣ 2*n+1)
    (hc : ∀ p : ℕ, p.Prime → p ∣ 2*n+1 → p-1 ∣ 2*n)
    (hs : (2*n+1).primeFactors.card ≤ 35) : (∑ p ∈ (2*n+1).primeFactors, reciprocal p) < 1 := by
  let small : Finset ℕ := {3, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101,
    107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263,
    269, 281, 293, 311}
  have hcases : ∀ q ∈ Finset.Ico 3 317, q.Prime → (q = 3 ∨ q%3 = 2) → q ∈ small := by decide +kernel
  have hsmall : ∀ p ∈ small, 0 < p ∧ p ≤ 317 := by decide +kernel
  have hval : (35 : ℚ) * reciprocal 317 + ∑ p ∈ small, correction 317 small p < 1 := by decide +kernel
  refine (reciprocal_bound hs (b := 317) ?_ (by decide) hsmall).trans_lt hval
  intro p hp
  obtain ⟨hprime, hlow⟩ := odd_prime_factor hp
  by_cases hb : 317 ≤ p
  · exact Or.inr hb
  · have hr : p = 3 ∨ p%3 = 2 := by
      by_cases he : p = 3
      · exact Or.inl he
      · right
        have hm0 : ¬ 3 ∣ p := fun hd => he ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp hd).symm
        have hm1 : p%3 ≠ 1 := by
          intro hr
          have hd : 3 ∣ p-1 := by omega
          have := hd.trans (hc p hprime (Nat.dvd_of_mem_primeFactors hp))
          omega
        omega
    exact Or.inl (hcases p (Finset.mem_Ico.mpr ⟨hlow, by omega⟩) hprime hr)

private def NonzeroSum (n : ℕ) : Prop :=
  (1 + ∑ k ∈ Finset.Icc 1 (2*n), k^(2*n)) % (2*n+1) ≠ 0

/-- Giuga–Carmichael candidates not divisible by three have at least 27 distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ¬ (2*n+1).Prime → Squarefree (2*n+1) →
  (∀ p : ℕ, p.Prime → p ∣ 2*n+1 → p-1 ∣ 2*n) →
  (∀ p : ℕ, p.Prime → p ∣ 2*n+1 → p ∣ (2*n+1)/p-1) →
  (¬ 3 ∣ 2*n+1) → 27 ≤ (2*n+1).primeFactors.card → NonzeroSum n

/-- Giuga–Carmichael candidates divisible by three have at least 36 distinct prime factors. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ¬ (2*n+1).Prime → Squarefree (2*n+1) →
  (∀ p : ℕ, p.Prime → p ∣ 2*n+1 → p-1 ∣ 2*n) →
  (∀ p : ℕ, p.Prime → p ∣ 2*n+1 → p ∣ (2*n+1)/p-1) →
  3 ∣ 2*n+1 → 36 ≤ (2*n+1).primeFactors.card → NonzeroSum n

theorem main : H1 → H2 → OMA.R_oeis_a235363_R1_H2_R2.H3 := by
  intro h1 h2 n hn hcomp hsq hc hg
  have hs := sum_reciprocal_ge_one (by omega : 2 < 2*n+1) hcomp hsq hg
  by_cases h3 : 3 ∣ 2*n+1
  · by_cases hcard : 36 ≤ (2*n+1).primeFactors.card
    · exact h2 n hn hcomp hsq hc hg h3 hcard
    · exact (not_lt_of_ge hs (bound_with_three h3 hc (by omega))).elim
  · by_cases hcard : 27 ≤ (2*n+1).primeFactors.card
    · exact h1 n hn hcomp hsq hc hg h3 hcard
    · exact (not_lt_of_ge hs (bound_no_three h3 (by omega))).elim

end OMA.R_oeis_a235363_R1_H2_R2_H3_R1
