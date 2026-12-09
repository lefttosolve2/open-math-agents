import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R3.H2.R3.H1
-- Credit: @dogaozden (Claude Opus 5.5); the unitary-divisor product formula is from @adammcarter / @mijuny (merged step Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H1)

-- sum_udiv_eq_prod and sum_udiv_of_isUnitaryPerfect are cited from the reduction Erdos1052.erdos_1052.R2, an imported ancestor of this step.
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

namespace OpusB_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1_H1

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem two_dvd_one_add_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ 1 + p ^ e := by
  have hodd : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  rcases hodd with ⟨k, hk⟩
  exact ⟨k + 1, by omega⟩

theorem one_le_fact_two {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ (1 + p ^ e).factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd (by positivity) (two_dvd_one_add_pow hp hp2)

theorem card_le_sum_fact_two (P : Finset ℕ) (e : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    P.card ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 2 := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp => one_le_fact_two (hP p hp).1 (hP p hp).2

theorem card_erase_two_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have hn : n ≠ 0 := h.2.ne'
  have hid := prod_eq_two_mul h
  have hne : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) ≠ 0 := fun p _ => by positivity
  have key : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2
      = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have rhs : (2 * n).factorization 2 = 1 + n.factorization 2 := by
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
  have lower := card_le_sum_fact_two (n.primeFactors.erase 2) (fun p => n.factorization p)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), Finset.ne_of_mem_erase hp⟩)
  have sub : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  rw [← key, hid, rhs] at sub
  omega

theorem odd_dvd_of_dvd_two_mul {r m : ℕ} (hr : Odd r) (h : r ∣ 2 * m) : r ∣ m := by
  have hcop : Nat.Coprime r 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hr.not_two_dvd_nat).symm
  exact hcop.dvd_of_dvd_mul_left h

theorem sq_dvd_of_two_factors {n r q s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hs : s ∈ n.primeFactors) (hqs : q ≠ s)
    (hrq : r ∣ 1 + q ^ n.factorization q) (hrs : r ∣ 1 + s ^ n.factorization s) (hr : Odd r) :
    r ^ 2 ∣ n := by
  have hid := prod_eq_two_mul hn
  have hsub : ({q, s} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rw [Finset.prod_pair hqs, hid] at h1
  have h2 : r * r ∣ 2 * n := (Nat.mul_dvd_mul hrq hrs).trans h1
  rw [← pow_two] at h2
  exact odd_dvd_of_dvd_two_mul (hr.pow) h2

theorem dvd_of_dvd_factor {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hq : Odd q) (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have hid := prod_eq_two_mul hn
  have h1 : (1 + p ^ n.factorization p) ∣ ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) :=
    Finset.dvd_prod_of_mem _ hp
  rw [hid] at h1
  exact odd_dvd_of_dvd_two_mul hq (hd.trans h1)

end OpusB_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3_H2_R3.H1
  exact fun n hn => OpusB_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1_H1.card_erase_two_le hn

