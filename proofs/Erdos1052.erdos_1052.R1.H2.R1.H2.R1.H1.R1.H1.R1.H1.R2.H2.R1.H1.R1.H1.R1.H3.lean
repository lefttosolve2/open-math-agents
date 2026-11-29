import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H3: the 2-adic balance when every repeated prime is at least 2100.
-- Credit: @sarrazola
-- Take the 2-adic valuation of the unitary divisor sum, which is 2n. The factor 1+2^a is
-- odd, the seven simple primes 3, 5, 7, 19, 31, 223 and 607 contribute 23 in total, the
-- repeated primes contribute their own terms and every other odd prime is simple.

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

namespace OffSeedBalance

theorem fact2 (k m : ℕ) (hm : ¬ 2 ∣ m) : (2 ^ k * m).factorization 2 = k := by
  have m0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 2)
  rw [Nat.factorization_mul (pow_ne_zero k two_ne_zero) m0, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hm]
  simp

theorem two_adic (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (big : ∀ q ∈ S, 2100 ≤ q)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n)
    (h607 : 607 ∣ n) (ha : 1 ≤ padicValNat 2 n) :
    padicValNat 2 n + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 := by
  classical
  have n0 : n ≠ 0 := hn.2.ne'
  have simple (x : ℕ) (hx : x.Prime) (x2 : x ≠ 2) (xS : x ∉ S) (hd : x ∣ n) :
      n.factorization x = 1 := by
    have nsq : ¬ x ^ 2 ∣ n := fun sq => xS ((hS x).mpr ⟨hx, x2, sq⟩)
    have lo1 := hx.factorization_pos_of_dvd n0 hd
    have hi : ¬ 2 ≤ n.factorization x := fun le =>
      nsq ((hx.pow_dvd_iff_le_factorization n0).mpr le)
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hi)) lo1
  have small (x : ℕ) (hx : x < 2100) : x ∉ S := fun xm => absurd hx (not_lt.mpr (big x xm))
  have n2 : 2 ∣ n := dvd_of_one_le_padicValNat ha
  let f : ℕ → ℕ := fun p => 1 + p ^ n.factorization p
  have prod : ∏ p ∈ n.primeFactors, f p = 2 * n := prod_eq_two_mul hn
  have fz : ∀ p ∈ n.primeFactors, f p ≠ 0 := fun p _ => (Nat.add_pos_left Nat.one_pos _).ne'
  have key : 1 + padicValNat 2 n = ∑ p ∈ n.primeFactors, (f p).factorization 2 := by
    have e := congrArg (fun m => m.factorization 2) prod
    rw [Nat.factorization_prod fz, Finsupp.finsetSum_apply,
      Nat.factorization_mul two_ne_zero n0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two] at e
    exact e.symm
  have K : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h7, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h19, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h31, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h223, n0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h607, n0⟩
  have SS : S ⊆ n.primeFactors := by
    intro x hx
    obtain ⟨xp, -, xsq⟩ := (hS x).mp hx
    exact Nat.mem_primeFactors.mpr ⟨xp, (dvd_pow_self x two_ne_zero).trans xsq, n0⟩
  have T : insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S) ⊆ n.primeFactors :=
    Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, n2, n0⟩) (Finset.union_subset K SS)
  have disj : Disjoint ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) S := by
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact small _ (by norm_num)
  have two_notin : (2 : ℕ) ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ∪ S := by
    rw [Finset.mem_union, not_or]
    exact ⟨by decide, small 2 (by norm_num)⟩
  rw [← Finset.sum_sdiff T, Finset.sum_insert two_notin, Finset.sum_union disj] at key
  have rest : ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S), (f p).factorization 2 =
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S), (1 + p).factorization 2 := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, not_or, not_or] at hp
    obtain ⟨pm, p2, -, pS⟩ := hp
    show (1 + p ^ n.factorization p).factorization 2 = (1 + p).factorization 2
    rw [simple p (Nat.prime_of_mem_primeFactors pm) p2 pS (Nat.dvd_of_mem_primeFactors pm), pow_one]
  rw [rest] at key
  have f3 := simple 3 Nat.prime_three (by decide) (small 3 (by norm_num)) h3
  have f5 := simple 5 (by norm_num) (by decide) (small 5 (by norm_num)) h5
  have f7 := simple 7 (by norm_num) (by decide) (small 7 (by norm_num)) h7
  have f19 := simple 19 (by norm_num) (by decide) (small 19 (by norm_num)) h19
  have f31 := simple 31 (by norm_num) (by decide) (small 31 (by norm_num)) h31
  have f223 := simple 223 (by norm_num) (by decide) (small 223 (by norm_num)) h223
  have f607 := simple 607 (by norm_num) (by decide) (small 607 (by norm_num)) h607
  have v2 : (f 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    show ¬ 2 ∣ 1 + 2 ^ n.factorization 2
    rw [Nat.factorization_def n Nat.prime_two]
    intro d
    have even : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (Nat.one_le_iff_ne_zero.mp ha)
    exact absurd ((Nat.dvd_add_left even).mp d) (by decide)
  have cK : ∑ x ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (f x).factorization 2 = 23 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [f]
    rw [f3, f5, f7, f19, f31, f223, f607,
      show 1 + 3 ^ 1 = 2 ^ 2 * 1 by norm_num, fact2 2 1 (by decide),
      show 1 + 5 ^ 1 = 2 ^ 1 * 3 by norm_num, fact2 1 3 (by decide),
      show 1 + 7 ^ 1 = 2 ^ 3 * 1 by norm_num, fact2 3 1 (by decide),
      show 1 + 19 ^ 1 = 2 ^ 2 * 5 by norm_num, fact2 2 5 (by decide),
      show 1 + 31 ^ 1 = 2 ^ 5 * 1 by norm_num, fact2 5 1 (by decide),
      show 1 + 223 ^ 1 = 2 ^ 5 * 7 by norm_num, fact2 5 7 (by decide),
      show 1 + 607 ^ 1 = 2 ^ 5 * 19 by norm_num, fact2 5 19 (by decide)]
    norm_num
  rw [v2, cK] at key
  rw [Nat.add_comm (padicValNat 2 n) 1, key]
  simp only [f]
  ring

end OffSeedBalance

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H3 := by
  intro n hn S hS big h3 h5 h7 h19 h31 h223 h607 ha
  exact OffSeedBalance.two_adic n hn S hS big h3 h5 h7 h19 h31 h223 h607 ha
