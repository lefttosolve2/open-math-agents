import OMAStatements.S_oeis_a091443

-- Reduction oeis-a091443.R1 of the multiperfect prime-factor sum conjecture.
-- Credit: @para1lel

namespace OMA.R_oeis_a091443_R1

open OMA.S_oeis_a091443 ArithmeticFunction

private theorem sigma_ge_successor {n : ℕ} (hn : 1 < n) : n + 1 ≤ sigma 1 n := by
  have hsubset : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have hs := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsubset
  rw [Finset.sum_insert (by simp [show 1 ≠ n by omega]), Finset.sum_singleton] at hs
  rw [sigma_one_apply]
  omega

private theorem sigma_ge_three_terms {n d : ℕ} (hd : 1 < d) (hdn : d < n) (hdiv : d ∣ n) :
    n + d + 1 ≤ sigma 1 n := by
  have hsubset : ({1, d, n} : Finset ℕ) ⊆ n.divisors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨hdiv, by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  have hs := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsubset
  rw [Finset.sum_insert (by simp [show 1 ≠ d by omega, show 1 ≠ n by omega]),
    Finset.sum_insert (by simp [show d ≠ n by omega]), Finset.sum_singleton] at hs
  rw [sigma_one_apply]
  omega

private theorem prime_of_sigma_eq_succ {n : ℕ} (hn : 1 < n) (hs : sigma 1 n = n + 1) : n.Prime := by
  refine Nat.prime_def_lt.mpr ⟨by omega, ?_⟩
  intro d hdn hdiv
  by_contra hne
  have hpos := Nat.pos_of_dvd_of_pos hdiv (by omega : 0 < n)
  have h := sigma_ge_three_terms (by omega : 1 < d) hdn hdiv
  omega

private theorem sigma_pow_geom {p a : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ a) + 1 = p * p ^ a := by
  rw [sigma_one_apply_prime_pow hp, mul_comm (p - 1), ← pow_succ']
  have h : p - 1 + 1 = p := by have := hp.two_le; omega
  simpa only [h] using geom_sum_mul_add (p - 1) (a + 1)

private theorem sigma_pow_bound {p a c : ℕ} (hp : p.Prime) (hc : c ≤ p) (hc0 : 0 < c) :
    (c - 1) * sigma 1 (p ^ a) < c * p ^ a := by
  have hself : p ^ a ≤ sigma 1 (p ^ a) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ (pow_ne_zero _ hp.ne_zero))
  have hle := Nat.mul_le_mul_left (p - c) hself
  have heq := sigma_pow_geom (a := a) hp
  have hl : p - 1 = (c - 1) + (p - c) := by omega
  have hr : p * p ^ a = c * p ^ a + (p - c) * p ^ a := by
    rw [← add_mul]
    congr 1
    omega
  rw [hl, add_mul, hr] at heq
  omega

private theorem sopfr_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    sopfr (m * n) = sopfr m + sopfr n := by
  unfold sopfr
  rw [(Nat.perm_primeFactorsList_mul hm hn).sum_eq, List.sum_append]

private theorem sopfr_pow_prime {p a : ℕ} (hp : p.Prime) : sopfr (p ^ a) = a * p := by
  rw [sopfr, hp.primeFactorsList_pow, List.sum_replicate, nsmul_eq_mul]
  rfl

private theorem two_not_dvd_iff_odd {n : ℕ} : ¬ 2 ∣ n ↔ Odd n := by
  rw [← even_iff_two_dvd, Nat.not_even_iff_odd]

private theorem even_perfect_excluded {n : ℕ} (hn : 1 < n) (hne : Even n)
    (hs : sigma 1 n = 2 * n) : ¬ sopfr n ∣ n := by
  obtain ⟨a, m, hm2, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 2 (by decide)
  have ha : 0 < a := by
    by_contra! h
    have h0 : a = 0 := by omega
    exact hm2 (by simpa [h0, hnm] using even_iff_two_dvd.mp hne)
  have hm0 : m ≠ 0 := by
    intro h
    simp [h] at hnm
    omega
  have hcop : (2 ^ a).Coprime m :=
    ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hm2).pow_left _
  let A := 2 ^ a
  let M := 2 * A - 1
  have hA2 : 2 ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hM3 : 3 ≤ M := by dsimp [M]; omega
  have hσA : sigma 1 A = M := by
    have h := sigma_pow_geom (a := a) (by decide : Nat.Prime 2)
    change (2 - 1) * sigma 1 A + 1 = 2 * A at h
    dsimp [M]
    omega
  have heq : M * sigma 1 m = M * m + m := calc
    _ = sigma 1 A * sigma 1 m := by rw [hσA]
    _ = sigma 1 n := by rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop]
    _ = 2 * n := hs
    _ = M * m + m := by
      have hM : M + 1 = 2 * A := by dsimp [M]; omega
      rw [hnm]
      change 2 * (A * m) = M * m + m
      rw [← mul_assoc, ← hM, add_mul, one_mul]
  have hmdvd : M ∣ m := (Nat.dvd_add_iff_right (dvd_mul_right M m)).2
    (heq ▸ dvd_mul_right M (sigma 1 m))
  obtain ⟨d, hd⟩ := hmdvd
  have hsum : sigma 1 m = m + d := Nat.mul_left_cancel (by omega : 0 < M) (by
    rw [heq, mul_add, ← hd])
  have hdpos : 0 < d := by
    by_contra! h
    have hd0 : d = 0 := by omega
    exact hm0 (by simpa [hd0] using hd)
  have hd1 : d = 1 := by
    by_contra h
    have hlt : d < m := by
      rw [hd]
      calc d < 2 * d := by omega
        _ ≤ M * d := Nat.mul_le_mul_right _ (by omega)
    have hge := sigma_ge_three_terms (by omega : 1 < d) hlt ⟨M, by simpa [mul_comm] using hd⟩
    omega
  have hmM : m = M := by simpa [hd1] using hd
  have hmprime : m.Prime := prime_of_sigma_eq_succ (by omega) (by simpa [hd1] using hsum)
  have hsp : sopfr n = a * 2 + m := by
    rw [hnm, sopfr_mul (pow_ne_zero _ (by decide : 2 ≠ 0)) hm0,
      sopfr_pow_prime (by decide : Nat.Prime 2), sopfr, Nat.primeFactorsList_prime hmprime, List.sum_singleton]
  intro hdvd
  have hsodd : ¬ 2 ∣ sopfr n := by
    intro hd'
    apply hm2
    rw [hsp] at hd'
    exact (Nat.dvd_add_iff_right (dvd_mul_left 2 a)).2 hd'
  have hsc : (sopfr n).Coprime (2 ^ a) :=
    (((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hsodd).symm).pow_right _
  have hdiv : sopfr n ∣ 2 ^ a * m := hnm ▸ hdvd
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (hsc.dvd_of_dvd_mul_left hdiv)
  omega

private theorem abundant_of_dvd {n : ℕ} (hn : 1 < n) (hd : n ∣ sigma 1 n) :
    2 * n ≤ sigma 1 n := by
  obtain ⟨k, hk⟩ := hd
  have hge := sigma_ge_successor hn
  have hk2 : 2 ≤ k := by
    by_contra! h
    have h' := Nat.mul_le_mul_left n (show k ≤ 1 by omega)
    rw [mul_one] at h'
    omega
  rw [hk, mul_comm 2]
  exact Nat.mul_le_mul_left _ hk2

private theorem triperfect_bound {n : ℕ} (hn : 1 < n) (hne : Even n)
    (hd : n ∣ sigma 1 n) (hs : sopfr n ∣ n) : 3 * n ≤ sigma 1 n := by
  have hge := abundant_of_dvd hn hd
  obtain ⟨k, hk⟩ := hd
  have hk3 : 3 ≤ k := by
    by_contra! h
    have hle := Nat.mul_le_mul_left n (show k ≤ 2 by omega)
    have hge' : 2 * n ≤ n * k := hk ▸ hge
    have heq : sigma 1 n = 2 * n := by
      rw [hk, mul_comm 2]
      omega
    exact even_perfect_excluded hn hne heq hs
  rw [hk, mul_comm 3]
  exact Nat.mul_le_mul_left _ hk3

private theorem sum_mod_two_of_odd_list (l : List ℕ) (hl : ∀ p ∈ l, Odd p) :
    l.sum % 2 = l.length % 2 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      have hp := Nat.odd_iff.1 (hl p (by simp))
      have h := ih (fun q hq => hl q (by simp [hq]))
      simp only [List.sum_cons, List.length_cons]
      omega

private theorem odd_factor_count {n : ℕ} (hn : Odd n) (hd : sopfr n ∣ n) :
    Odd n.primeFactorsList.length := by
  have hn2 : ¬ 2 ∣ n := two_not_dvd_iff_odd.2 hn
  have hs : Odd (sopfr n) := two_not_dvd_iff_odd.1 (fun h => hn2 (h.trans hd))
  have h := sum_mod_two_of_odd_list n.primeFactorsList fun p hp => by
    obtain ⟨hprime, hdiv⟩ := (Nat.mem_primeFactorsList (by obtain ⟨k, hk⟩ := hn; omega)).1 hp
    rcases hprime.eq_two_or_odd with h | h
    · exact (hn2 (h ▸ hdiv)).elim
    · exact Nat.odd_iff.2 h
  exact Nat.odd_iff.2 (h.symm.trans (Nat.odd_iff.1 hs))

private theorem sigma_two_prime_powers_bound {p q a b c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hc : c ≤ p) (hd : d ≤ q) (hc0 : 0 < c) (hd0 : 0 < d) :
    (c - 1) * (d - 1) * sigma 1 (p ^ a * q ^ b) < c * d * (p ^ a * q ^ b) := by
  have hcop : (p ^ a).Coprime (q ^ b) :=
    ((hp.coprime_iff_not_dvd.2 fun h => hpq (((Nat.dvd_prime hq).1 h).resolve_left hp.ne_one)).pow_left _).pow_right _
  have hs := isMultiplicative_sigma (k := 1) |>.map_mul_of_coprime hcop
  have hpσ := sigma_pow_bound (a := a) hp hc hc0
  have hqσ := sigma_pow_bound (a := b) hq hd hd0
  calc
    _ = ((d - 1) * sigma 1 (q ^ b)) * ((c - 1) * sigma 1 (p ^ a)) := by rw [hs]; ring
    _ ≤ d * q ^ b * ((c - 1) * sigma 1 (p ^ a)) := Nat.mul_le_mul_right _ hqσ.le
    _ < d * q ^ b * (c * p ^ a) := Nat.mul_lt_mul_of_pos_left hpσ
      (Nat.mul_pos hd0 (pow_pos hq.pos _))
    _ = _ := by ring

private theorem three_prime_factors {n : ℕ} (hn : 1 < n) (hd : n ∣ sigma 1 n)
    (hs : sopfr n ∣ n) : 3 ≤ n.primeFactors.card := by
  have hprod := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  have hc0 : n.primeFactors.card ≠ 0 := by
    intro h
    rcases Nat.primeFactors_eq_empty.1 (Finset.card_eq_zero.1 h) with h | h <;> omega
  by_contra! hsmall
  have hge := abundant_of_dvd hn hd
  interval_cases hc : n.primeFactors.card
  · exact hc0 (by decide)
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hc
    have hpp := Nat.prime_of_mem_primeFactors (by rw [hp]; simp : p ∈ n.primeFactors)
    simp only [hp, Finset.prod_singleton] at hprod
    have hlt := sigma_pow_bound (a := n.factorization p) (c := 2) hpp hpp.two_le (by decide)
    rw [hprod] at hlt
    omega
  · obtain ⟨p, q, hpq, hf⟩ := Finset.card_eq_two.1 hc
    have hpF : p ∈ n.primeFactors := by rw [hf]; simp
    have hqF : q ∈ n.primeFactors := by rw [hf]; simp
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.1 hpF
    obtain ⟨hq, hqd, _⟩ := Nat.mem_primeFactors.1 hqF
    rw [hf, Finset.prod_insert (by simpa using hpq), Finset.prod_singleton] at hprod
    have hsmallp : ∀ p q a b : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → p < q →
        p ^ a * q ^ b = n → False := by
      intro p q a b hp hq hpd hqd hpq he
      rcases Nat.even_or_odd n with hne | hno
      · have hlt := sigma_two_prime_powers_bound (a := a) (b := b) (c := 2) (d := 3)
          hp hq hpq.ne hp.two_le (hp.two_le.trans_lt hpq) (by decide) (by decide)
        rw [he] at hlt
        have hge := triperfect_bound hn hne hd hs
        omega
      · have hn2 := two_not_dvd_iff_odd.2 hno
        have hpodd := Nat.odd_iff.2 (hp.eq_two_or_odd.resolve_left (fun h => hn2 (h ▸ hpd)))
        have hqodd := Nat.odd_iff.2 (hq.eq_two_or_odd.resolve_left (fun h => hn2 (h ▸ hqd)))
        have hp3 : 3 ≤ p := by have := Nat.odd_iff.1 hpodd; have := hp.two_le; omega
        have hq5 : 5 ≤ q := by have := Nat.odd_iff.1 hqodd; omega
        have hlt := sigma_two_prime_powers_bound (a := a) (b := b) (c := 3) (d := 5)
          hp hq hpq.ne hp3 hq5 (by decide) (by decide)
        rw [he] at hlt
        omega
    rcases lt_or_gt_of_ne hpq with h | h
    · exact hsmallp p q _ _ hp hq hpd hqd h hprod
    · exact hsmallp q p _ _ hq hp hqd hpd h (by simpa [mul_comm] using hprod)

/-- The remaining even terms have abundancy at least three and at least three distinct primes. -/
def H1 : Prop := {n : ℕ | 1 < n ∧ Even n ∧ 3 * n ≤ sigma 1 n ∧
    3 ≤ n.primeFactors.card ∧ n ∣ sigma 1 n ∧ sopfr n ∣ n}.Finite

/-- The remaining odd terms have an odd number of prime factors with multiplicity. -/
def H2 : Prop := {n : ℕ | 1 < n ∧ Odd n ∧ Odd n.primeFactorsList.length ∧
    3 ≤ n.primeFactors.card ∧ n ∣ sigma 1 n ∧ sopfr n ∣ n}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091443.main := by
  intro h1 h2
  apply (h1.union h2).subset
  rintro n ⟨hn, hd, hs⟩
  have hn' : 1 < n := by
    by_contra! h
    have he : n = 1 := by omega
    subst n
    simp [sopfr] at hs
  have hf := three_prime_factors hn' hd hs
  rcases Nat.even_or_odd n with he | ho
  · exact Or.inl ⟨hn', he, triperfect_bound hn' he hd hs, hf, hd, hs⟩
  · exact Or.inr ⟨hn', ho, odd_factor_count ho hs, hf, hd, hs⟩

/-- Finiteness of the original set implies finiteness of each remaining set. -/
theorem of_original : (type_of% @OMA.S_oeis_a091443.main) → H1 ∧ H2 := by
  intro h
  constructor
  · exact h.subset fun _ ⟨hn, _, _, _, hd, hs⟩ => ⟨by omega, hd, hs⟩
  · exact h.subset fun _ ⟨hn, _, _, _, hd, hs⟩ => ⟨by omega, hd, hs⟩

end OMA.R_oeis_a091443_R1
