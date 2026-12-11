import OMAStatements.S_oeis_a372524

-- Reduction oeis-a372524.R1 of A372524: The smallest composite number k that shares exactly n distinct prime factors with sopfr(k), the sum of the primes dividing k, with
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a372524_R1

open scoped BigOperators
open OMA.S_oeis_a372524 (a shared sopfr)

private theorem sopfr_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sopfr (x * y) = sopfr x + sopfr y := by
  simpa [sopfr] using (Nat.perm_primeFactorsList_mul hx hy).sum_eq

private theorem sopfr_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sopfr (p ^ e) = e * p := by
  simp [sopfr, hp.primeFactorsList_pow]

private theorem prime_support_filter {k : ℕ} (hk : 1 < k) :
    k.primeFactors ∩ (sopfr k).primeFactors =
      k.primeFactors.filter (fun p ↦ p ∣ sopfr k) := by
  have hs : sopfr k ≠ 0 := by
    have hp := Nat.minFac_prime (Nat.ne_of_gt hk)
    have hm : k.minFac ∈ k.primeFactorsList :=
      (Nat.mem_primeFactorsList_iff_dvd (by omega) hp).mpr k.minFac_dvd
    exact (hp.pos.trans_le (List.le_sum_of_mem hm)).ne'
  ext p
  simp only [Finset.mem_inter, Finset.mem_filter, Nat.mem_primeFactors]
  tauto

private theorem prod_prime_support (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpp := hs p (Finset.mem_insert_self p s)
    have hss : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hprod : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hss q hq).ne_zero
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hprod, hpp.primeFactors, ih hss]
    simp

private theorem shared_of_card_ge_two {n k : ℕ} (hn : 2 ≤ n) (hk : shared k = n) :
    1 < k ∧ ¬ k.Prime := by
  have hcard : n ≤ k.primeFactors.card := hk ▸ Finset.card_le_card Finset.inter_subset_left
  have hnot : ¬ k.Prime := by
    intro hp
    rw [hp.primeFactors] at hcard
    simp at hcard
    omega
  refine ⟨?_, hnot⟩
  by_contra! hl
  interval_cases k <;> simp at hcard <;> omega

private theorem candidates_nonempty {n : ℕ} (hn : 2 ≤ n) :
    {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ shared k = n}.Nonempty := by
  classical
  have hinf : ({p : ℕ | p.Prime} \ (↑({2, 3} : Finset ℕ) : Set ℕ)).Infinite :=
    Nat.infinite_setOfPred_prime.sdiff (Finset.finite_toSet _)
  obtain ⟨s, hsub, hcard⟩ := hinf.exists_subset_card_eq (n - 2)
  let t := insert 2 (insert 3 s)
  have hnot (p : ℕ) (hp : p ∈ s) : p ≠ 2 ∧ p ≠ 3 := by
    have h := (hsub hp).2
    simpa using h
  have h2 : 2 ∉ s := fun h ↦ (hnot 2 h).1 rfl
  have h3 : 3 ∉ s := fun h ↦ (hnot 3 h).2 rfl
  have htcard : t.card = n := by
    dsimp [t]
    rw [Finset.card_insert_of_notMem (by simp [h2]), Finset.card_insert_of_notMem h3, hcard]
    omega
  have ht (p : ℕ) (hp : p ∈ t) : p.Prime := by
    simp only [t, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact (hsub hp).1
  let r := ∏ p ∈ t, p
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (ht p hp).ne_zero
  have hrs : r.primeFactors = t := prod_prime_support t ht
  let c := sopfr r % 2
  let v := sopfr r + c * 3
  let e := r * (v + 1) - v / 2
  have hv : v % 2 = 0 := by dsimp [v, c]; omega
  have hle : v / 2 ≤ r * (v + 1) := by
    exact (Nat.div_le_self v 2).trans ((Nat.le_succ v).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hr)))
  have hsum : v + e * 2 = 2 * (r * (v + 1)) := by dsimp [e]; omega
  let k := (r * 3 ^ c) * 2 ^ e
  have hks : k.primeFactors = t := by
    dsimp [k]
    rw [Nat.primeFactors_mul (mul_ne_zero hr (by positivity)) (by positivity),
      Nat.primeFactors_mul hr (by positivity), hrs]
    ext p
    simp only [Finset.mem_union]
    constructor
    · rintro ((hp | hp) | hp)
      · exact hp
      · have h := (Nat.mem_primeFactors.mp hp)
        have := h.1.dvd_of_dvd_pow h.2.1
        have heq := (Nat.prime_dvd_prime_iff_eq h.1 Nat.prime_three).mp this
        simp [heq, t]
      · have h := (Nat.mem_primeFactors.mp hp)
        have := h.1.dvd_of_dvd_pow h.2.1
        have heq := (Nat.prime_dvd_prime_iff_eq h.1 Nat.prime_two).mp this
        simp [heq, t]
    · exact fun hp ↦ Or.inl (Or.inl hp)
  have hksum : sopfr k = 2 * (r * (v + 1)) := by
    simp only [k, sopfr_mul hr (show 3 ^ c ≠ 0 by positivity),
      sopfr_mul (mul_ne_zero hr (show 3 ^ c ≠ 0 by positivity)) (show 2 ^ e ≠ 0 by positivity),
      sopfr_pow Nat.prime_two, sopfr_pow Nat.prime_three]
    exact hsum
  have hsumpos : sopfr k ≠ 0 := by rw [hksum]; positivity
  have hshared : shared k = n := by
    unfold shared
    rw [hks, Finset.inter_eq_left.mpr, htcard]
    intro p hp
    refine Nat.mem_primeFactors.mpr ⟨ht p hp, ?_, hsumpos⟩
    rw [hksum]
    exact (Finset.dvd_prod_of_mem id hp : p ∣ r).trans
      ((dvd_mul_right r (v + 1)).trans (dvd_mul_left _ _))
  exact ⟨k, (shared_of_card_ge_two hn hshared).1, (shared_of_card_ge_two hn hshared).2, hshared⟩

private theorem minimal_exponents {k : ℕ} (hk : 1 < k)
    (hmin : ∀ j, shared j = shared k → k ≤ j) (p : ℕ) (hp : p ∈ k.primeFactors) :
    k.factorization p ≤ (∏ q ∈ k.primeFactors, q) / p := by
  let r := ∏ q ∈ k.primeFactors, q
  let d := r / p
  have hpp := Nat.mem_primeFactors.mp hp
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ (Nat.mem_primeFactors.mp hq).1.ne_zero
  have hpd : p ∣ r := Finset.dvd_prod_of_mem id hp
  have hdp : d * p = r := Nat.div_mul_cancel hpd
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ hr (by simpa only [h, zero_mul] using hdp.symm)
  change k.factorization p ≤ d
  by_contra! hlarge
  have hdvd := (hpp.1.pow_dvd_iff_le_factorization hpp.2.2).2 (show d + 1 ≤ k.factorization p by omega)
  obtain ⟨b, hb⟩ := hdvd
  let j := p * b
  have hfac : k = p ^ d * j := by rw [hb, pow_succ, mul_assoc]
  have hj : j ≠ 0 := by
    intro h
    rw [hfac, h, mul_zero] at hk
    exact (Nat.not_succ_le_zero _) hk
  have hjp : p ∈ j.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp.1, dvd_mul_right p b, hj⟩
  have hsup : k.primeFactors = j.primeFactors := by
    rw [hfac, Nat.primeFactors_mul (pow_ne_zero _ hpp.1.ne_zero) hj]
    refine Finset.union_eq_right.mpr ?_
    intro q hq
    have h := Nat.mem_primeFactors.mp hq
    have heq := (Nat.prime_dvd_prime_iff_eq h.1 hpp.1).mp (h.1.dvd_of_dvd_pow h.2.1)
    simpa [heq] using hjp
  have hjlt : j < k := by
    rw [hfac]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hj) (one_lt_pow₀ hpp.1.one_lt hd.ne')
  have hjone : 1 < j := (Nat.mem_primeFactors.mp hjp).1.one_lt.trans_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) (dvd_mul_right p b))
  have hsv : sopfr k = r + sopfr j := by
    rw [hfac, sopfr_mul (pow_ne_zero _ hpp.1.ne_zero) hj, sopfr_pow hpp.1, hdp]
  have hshared : shared j = shared k := by
    unfold shared
    rw [prime_support_filter hk, prime_support_filter hjone]
    congr 1
    ext q
    simp only [Finset.mem_filter]
    rw [← hsup]
    constructor <;> rintro ⟨hq, hh⟩ <;> refine ⟨hq, ?_⟩
    · rw [hsv]
      exact dvd_add (Finset.dvd_prod_of_mem id hq) hh
    · rw [hsv] at hh
      exact (Nat.dvd_add_iff_right (Finset.dvd_prod_of_mem id hq)).mpr hh
  exact (not_lt_of_ge (hmin j hshared)) hjlt

-- Saturated competitors: the entire squarefree support divides the factor sum.
def H1 : Prop :=
  ∀ k : ℕ, 1 < k → 2 ≤ k.primeFactors.card →
    (∏ p ∈ k.primeFactors, p) ∣ sopfr k →
    (∀ p ∈ k.primeFactors, k.factorization p ≤ (∏ q ∈ k.primeFactors, q) / p) →
    ∃ j : ℕ, j < k ∧ shared j = k.primeFactors.card

-- Oversize competitors: at least two support primes are absent from the factor sum.
def H2 : Prop :=
  ∀ k : ℕ, 1 < k → 2 ≤ shared k →
    2 ≤ (k.primeFactors.filter (fun p ↦ ¬ p ∣ sopfr k)).card →
    (∀ p ∈ k.primeFactors, k.factorization p ≤ (∏ q ∈ k.primeFactors, q) / p) →
    ∃ j : ℕ, j < k ∧ shared j = shared k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372524.main := by
  intro hsaturated hoversize n hn
  have hmem : a n ∈ {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ shared k = n} :=
    csInf_mem (candidates_nonempty hn)
  obtain ⟨hgt, _, hshared⟩ := hmem
  have hmin : ∀ j, shared j = shared (a n) → a n ≤ j := by
    intro j hj
    rw [hshared] at hj
    have h := shared_of_card_ge_two hn hj
    exact csInf_le' (show j ∈ {k : ℕ | 1 < k ∧ ¬ k.Prime ∧ shared k = n} from ⟨h.1, h.2, hj⟩)
  have hexp := minimal_exponents hgt hmin
  let s := (a n).primeFactors
  have hsum : (s.filter (fun p ↦ p ∣ sopfr (a n))).card +
      (s.filter (fun p ↦ ¬ p ∣ sopfr (a n))).card = s.card :=
    Finset.card_filter_add_card_filter_not _
  have hshared' : (s.filter (fun p ↦ p ∣ sopfr (a n))).card = n := by
    simpa only [shared, prime_support_filter hgt] using hshared
  change s.card = n + 1
  by_contra hbad
  have hcases : s.card = n ∨ 2 ≤ (s.filter (fun p ↦ ¬ p ∣ sopfr (a n))).card := by omega
  rcases hcases with heq | hover
  · have hall : s.filter (fun p ↦ p ∣ sopfr (a n)) = s :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hdiv : (∏ p ∈ s, p) ∣ sopfr (a n) := by
      have hsub : s ⊆ (sopfr (a n)).primeFactors := by
        intro p hp
        have h := Finset.mem_inter.mp (show p ∈ s ∩ (sopfr (a n)).primeFactors by
          rw [prime_support_filter hgt, hall]; exact hp)
        exact h.2
      exact (Finset.prod_dvd_prod_of_subset s _ id hsub).trans (Nat.prod_primeFactors_dvd _)
    have hcard : 2 ≤ (a n).primeFactors.card := by change 2 ≤ s.card; omega
    obtain ⟨j, hjlt, hj⟩ := hsaturated (a n) hgt hcard hdiv hexp
    exact (not_lt_of_ge (hmin j (hj.trans (heq.trans hshared.symm)))) hjlt
  · obtain ⟨j, hjlt, hj⟩ := hoversize (a n) hgt (by omega) hover hexp
    exact (not_lt_of_ge (hmin j hj)) hjlt

end OMA.R_oeis_a372524_R1
