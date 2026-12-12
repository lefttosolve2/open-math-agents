import OMAReductions.R_mo_461219_R2

/-!
If `n = q^k` and `2*n-1` is composite, the geometric divisor sum of each
maximal prime power in either neighbor is not divisible by `q^k`. This uses
`SigmaPrimeCase.block` from the parent, whose argument only needs `5 ≤ n`.
The totient requires at least `2*k-1` factors of `q` in the product of the
geometric sums (and `2*k` for `q = 2`). Thus at least three distinct prime
powers in the neighbors must contribute.
-/

namespace OMA.R_mo_461219_R2_H1_R1

open ArithmeticFunction Finset

private def geom (value base : ℕ) : ℕ :=
  ∑ i ∈ range (value.factorization base + 1), base ^ i

private def blocks (q value : ℕ) : Finset ℕ :=
  value.primeFactors.filter fun base => q ∣ geom value base

private theorem geom_pos (value base : ℕ) : 0 < geom value base := by
  unfold geom
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr (by omega), by simp⟩

private theorem block_not_dvd {n value base : ℕ} (hn : 5 ≤ n)
    (side : value + 1 = 2 * n ∨ value = 2 * n + 1) (odd : Odd value)
    (composite : ¬ (2 * n - 1).Prime) (hb : base ∈ value.primeFactors) :
    ¬ n ∣ geom value base := by
  intro hd
  have hp := Nat.prime_of_mem_primeFactors hb
  have hdiv := Nat.dvd_of_mem_primeFactors hb
  have hv : value ≠ 0 := by omega
  have hbase : 3 ≤ base := by
    by_contra! h
    have he : base = 2 := by have := hp.two_le; omega
    exact odd.not_two_dvd_nat (he ▸ hdiv)
  let e := value.factorization base
  let t := ∑ i ∈ range e, base ^ i
  have he : 0 < e := hp.factorization_pos_of_dvd hv hdiv
  have ht : 0 < t := by
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr he, by simp⟩
  apply composite (SigmaPrimeCase.block hn side odd hp hbase ht
    (m := base ^ e) (c := value / base ^ e) (S := geom value base) _ _ _ _ hd)
  · exact sum_range_succ _ _
  · dsimp only [geom, t, e]
    rw [sum_range_succ']
    simp only [pow_zero, pow_succ, ← sum_mul]
    ring
  · exact Nat.ordProj_mul_ordCompl_eq_self value base
  · exact Nat.not_dvd_ordCompl hp hv

private theorem factorization_sigma_bound {q k value : ℕ} (hq : q.Prime) (hk : 0 < k)
    (hv : value ≠ 0) (hblocks : ∀ base ∈ value.primeFactors, ¬ q ^ k ∣ geom value base) :
    (sigma 1 value).factorization q ≤ (blocks q value).card * (k - 1) := by
  have hprod : sigma 1 value = ∏ base ∈ value.primeFactors, geom value base := by
    simp only [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hv, Nat.mul_one, geom]
  have hval : (sigma 1 value).factorization q =
      ∑ base ∈ value.primeFactors, (geom value base).factorization q := by
    rw [hprod, Nat.factorization_prod (fun base _ => (geom_pos value base).ne')]
    exact Finsupp.finsetSum_apply _ _ _
  have hlocal (base : ℕ) (hb : base ∈ value.primeFactors) :
      (geom value base).factorization q ≤ k - 1 := by
    have hh := hblocks base hb
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero k hq.ne_zero) (geom_pos value base).ne'] at hh
    have hlt : (geom value base).factorization q < k := by
      by_contra! hge
      apply hh
      intro p
      rw [hq.factorization_pow, Finsupp.single_apply]
      split_ifs with he
      · subst p
        exact hge
      · exact Nat.zero_le _
    omega
  rw [hval, ← show (∑ base ∈ blocks q value, (geom value base).factorization q) =
      ∑ base ∈ value.primeFactors, (geom value base).factorization q by
    rw [blocks, sum_filter]
    apply sum_congr rfl
    intro base _
    split_ifs with hb
    · rfl
    · exact (Nat.factorization_eq_zero_of_not_dvd hb).symm]
  simpa [nsmul_eq_mul] using
    (blocks q value).sum_le_card_nsmul (fun base => (geom value base).factorization q) (k - 1)
      (fun base hb => hlocal base (mem_filter.mp hb).1)

private theorem totient_power_dvd {q k : ℕ} (hq : q.Prime) (hk : 2 ≤ k) :
    q ^ (2 * k - 1) ∣ (2 * (q ^ k) ^ 2).totient := by
  rw [← pow_mul, mul_comm k 2]
  by_cases hq2 : q = 2
  · subst q
    rw [← pow_succ', Nat.totient_prime_pow_succ Nat.prime_two]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 2 * k - 1 ≤ 2 * k)) _
  · have hc : Nat.Coprime 2 (q ^ (2 * k)) :=
      ((Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)).pow_right _
    rw [Nat.totient_mul hc, Nat.totient_two, one_mul,
      Nat.totient_prime_pow hq (by omega : 0 < 2 * k)]
    exact dvd_mul_right _ _

private theorem contribution_bound {q k : ℕ} (hq : q.Prime) (hk : 2 ≤ k)
    (hn : 5 ≤ q ^ k) (composite : ¬ (2 * q ^ k - 1).Prime)
    (test : (2 * (q ^ k) ^ 2).totient ∣ ∑ d ∈ (4 * (q ^ k) ^ 2 - 1).divisors, d) :
    2 * k - 1 ≤ ((blocks q (2 * q ^ k - 1)).card + (blocks q (2 * q ^ k + 1)).card) * (k - 1) := by
  let n := q ^ k
  let left := 2 * n - 1
  let right := 2 * n + 1
  have hleft : left + 1 = 2 * n := by dsimp [left]; omega
  have hright : right = 2 * n + 1 := rfl
  have hln : left ≠ 0 := by omega
  have hrn : right ≠ 0 := by omega
  have hol : Odd left := ⟨n - 1, by dsimp [left]; omega⟩
  have hor : Odd right := ⟨n, rfl⟩
  have cop : left.Coprime right := by
    have he : right = left + 2 := by omega
    rw [he, Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr hol
  have hs : 4 * n ^ 2 - 1 = left * right := by
    dsimp only [left, right]
    have hnpos : 1 ≤ n := by omega
    have hsq : 1 ≤ 4 * n ^ 2 := by
      nlinarith only [Nat.le_mul_self n, hnpos]
    zify [show 1 ≤ 2 * n by omega, hsq]
    ring
  change (2 * n ^ 2).totient ∣ ∑ d ∈ (4 * n ^ 2 - 1).divisors, d at test
  rw [← sigma_one_apply, hs, isMultiplicative_sigma.map_mul_of_coprime cop] at test
  have hd := (totient_power_dvd hq hk).trans test
  have hsigl : sigma 1 left ≠ 0 := ((sigma_pos_iff (k := 1)).mpr (Nat.pos_of_ne_zero hln)).ne'
  have hsigr : sigma 1 right ≠ 0 := ((sigma_pos_iff (k := 1)).mpr (Nat.pos_of_ne_zero hrn)).ne'
  have hle := ((Nat.factorization_le_iff_dvd (pow_ne_zero _ hq.ne_zero)
    (mul_ne_zero hsigl hsigr)).mpr hd) q
  rw [hq.factorization_pow, Finsupp.single_eq_same, Nat.factorization_mul hsigl hsigr,
    Finsupp.add_apply] at hle
  have hl := factorization_sigma_bound hq (by omega : 0 < k) hln
    (fun _ hb => block_not_dvd hn (Or.inl hleft) hol composite hb)
  have hr := factorization_sigma_bound hq (by omega : 0 < k) hrn
    (fun _ hb => block_not_dvd hn (Or.inr hright) hor composite hb)
  exact hle.trans ((Nat.add_le_add hl hr).trans_eq (Nat.add_mul _ _ _).symm)

private theorem three_blocks {a b k : ℕ} (hk : 2 ≤ k)
    (h : 2 * k - 1 ≤ (a + b) * (k - 1)) : 3 ≤ a + b := by
  by_contra! hsmall
  have hcap := Nat.mul_le_mul_right (k - 1) (show a + b ≤ 2 by omega)
  omega

/-- Powers of two with at least three contributing blocks among their two neighbors. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k →
  3 ≤ (blocks 2 (2 * 2 ^ k - 1)).card + (blocks 2 (2 * 2 ^ k + 1)).card →
  (2 * (2 ^ k) ^ 2).totient ∣ ∑ d ∈ (4 * (2 ^ k) ^ 2 - 1).divisors, d →
  (2 * 2 ^ k - 1).Prime

/-- Powers of odd primes with at least three contributing blocks. -/
def H2 : Prop := ∀ q k : ℕ, q.Prime → 3 ≤ q → 2 ≤ k →
  3 ≤ (blocks q (2 * q ^ k - 1)).card + (blocks q (2 * q ^ k + 1)).card →
  (2 * (q ^ k) ^ 2).totient ∣ ∑ d ∈ (4 * (q ^ k) ^ 2 - 1).divisors, d →
  (2 * q ^ k - 1).Prime

theorem main : H1 → H2 → OMA.R_mo_461219_R2.H1 := by
  intro two odd q k hq hk test
  by_contra bad
  by_cases hq2 : q = 2
  · subst q
    by_cases hk2 : k = 2
    · subst k
      exact bad (by decide)
    have hn : 5 ≤ (2 : ℕ) ^ k := (by decide : 5 ≤ (2 : ℕ) ^ 3).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact bad (two k (by omega) (three_blocks hk (contribution_bound hq hk hn bad test)) test)
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hqk : 5 ≤ q ^ k := by
      exact (by decide : 5 ≤ (3 : ℕ) ^ 2).trans
        ((Nat.pow_le_pow_left hq3 2).trans (Nat.pow_le_pow_right hq.pos hk))
    exact bad (odd q k hq hq3 hk (three_blocks hk (contribution_bound hq hk hqk bad test)) test)

end OMA.R_mo_461219_R2_H1_R1
