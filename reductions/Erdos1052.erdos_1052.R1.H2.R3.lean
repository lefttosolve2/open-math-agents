import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R3

Subbarao-Warren prime-count and 2-adic decomposition for the non-squarefree odd-part branch
of Erdos Problem 1052 (step `Erdos1052.erdos_1052.R1.H2`).

For any unitary perfect number `n` whose odd part `n / 2 ^ padicValNat 2 n` is not squarefree,
we partition the odd prime factors of `n` into:
* `S`: the simple odd primes (`p ≠ 2` with `n.factorization p = 1`),
* `R`: the repeated odd primes (`p ≠ 2` with `2 ≤ n.factorization p`).

We prove unconditionally (using `prod_eq_two_mul`, `card_odd_primeFactors_le`,
`prod_primeFactors_pow_self`, and `finite_card_primeFactors` from
`OMAReductions.R_Erdos1052_erdos_1052_R1`):
1. `two_dvd_of_isUnitaryPerfect`: `2 ∣ n`, `1 ≤ padicValNat 2 n`, and `2 ∈ n.primeFactors`
   (Subbarao-Warren 1966, Theorem 1: no odd unitary perfect number exists).
2. `nonempty_repeated_odd_primes`: `R.Nonempty`.
3. `primeFactors_card_eq`: `n.primeFactors.card = 1 + S.card + R.card`.
4. `two_adic_balance_eq`: exact 2-adic balance identity
   `(∑ p ∈ S, padicValNat 2 (1 + p)) + (∑ p ∈ R, padicValNat 2 (1 + p ^ n.factorization p)) = padicValNat 2 n + 1`.
5. `even_exp_two_adic_eq_one` and `odd_exp_two_adic_eq`: complete determination of
   `padicValNat 2 (1 + p ^ e)` for every odd prime `p` (`1` for even `e`, `padicValNat 2 (1 + p)`
   for odd `e`).
6. `bddAbove_padicValNat_of_primeFactors_card_le`: any uniform bound on `n.primeFactors.card`
   implies a uniform bound on `padicValNat 2 n` via Subbarao-Warren Theorem 4.

The reduction splits the remaining open problem into two strictly weaker subgoals carrying these
proved invariants:
* `H1`: uniform upper bound on the count `R.card` of repeated odd prime factors;
* `H2`: conditional on `R.card ≤ B`, a bound `S.card ≤ C` on the count of simple odd prime factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3

-- H1: uniform bound on the number of repeated odd prime factors, carrying the proved 2-adic invariants.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n →
    ∀ S R : Finset ℕ,
      S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
      R = n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p) →
      R.Nonempty →
      (∑ p ∈ S, padicValNat 2 (1 + p)) +
        (∑ p ∈ R, padicValNat 2 (1 + p ^ n.factorization p)) = padicValNat 2 n + 1 →
      (∀ p ∈ R, Even (n.factorization p) → padicValNat 2 (1 + p ^ n.factorization p) = 1) →
      (∀ p ∈ R, Odd (n.factorization p) →
        padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 (1 + p)) →
      R.card ≤ B

-- H2: for every bound B on the repeated odd primes, a bound C on the simple odd primes.
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n →
    ∀ S R : Finset ℕ,
      S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
      R = n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p) →
      R.Nonempty →
      R.card ≤ B →
      (∑ p ∈ S, padicValNat 2 (1 + p)) +
        (∑ p ∈ R, padicValNat 2 (1 + p ^ n.factorization p)) = padicValNat 2 n + 1 →
      (∀ p ∈ R, Even (n.factorization p) → padicValNat 2 (1 + p ^ n.factorization p) = 1) →
      (∀ p ∈ R, Odd (n.factorization p) →
        padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 (1 + p)) →
      S.card ≤ C

-- Subbarao-Warren 1966, Theorem 1: every unitary perfect number is even.
theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hpos : 0 < n := h.2
  have hn0 : n ≠ 0 := hpos.ne'
  by_contra h2
  have hval0 : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd h2
  have hcard := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h
  rw [hval0] at hcard
  have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
    apply Finset.filter_true_of_mem
    intro p hp hpeq
    subst hpeq
    exact h2 (Nat.dvd_of_mem_primeFactors hp)
  rw [hfilt] at hcard
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc0
    rw [hemp, Finset.prod_empty] at hbal hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hpmem : p ∈ n.primeFactors := hp.symm ▸ Finset.mem_singleton_self p
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    rw [hp, Finset.prod_singleton] at hbal hself
    have hn1 : n = 1 := by omega
    exact hpp.not_dvd_one (hn1 ▸ Nat.dvd_of_mem_primeFactors hpmem)

theorem two_mem_primeFactors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩

theorem one_le_padicValNat_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 1 ≤ padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le h.2.ne').mp (by simpa using two_dvd_of_isUnitaryPerfect h)

-- Non-squarefree odd part implies at least one repeated odd prime factor.
theorem nonempty_repeated_odd_primes {n : ℕ} (hn : n ≠ 0)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)).Nonempty := by
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac2] at hnsq
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hpp⟩ := hnsq
  have hp2 : p ≠ 2 := by
    intro hpeq
    subst hpeq
    exact Nat.not_dvd_ordCompl Nat.prime_two hn ((dvd_mul_left 2 2).trans hpp)
  have hp2n : p ^ 2 ∣ n := by
    rw [pow_two]
    exact hpp.trans (Nat.ordCompl_dvd n 2)
  have hpn : p ∣ n := (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hp2n
  refine ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, hp2, ?_⟩⟩
  exact (hp.pow_dvd_iff_le_factorization hn).mp hp2n

-- Partition of odd prime factors into simple (S) and repeated (R) primes.
theorem disjoint_simple_repeated (n : ℕ) :
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega

theorem erase_two_eq_union_simple_repeated {n : ℕ} (hn : n ≠ 0) :
    n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
        n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p) := by
  ext p
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hp2, hpm⟩
    have hpos : 0 < n.factorization p :=
      (Nat.prime_of_mem_primeFactors hpm).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hpm)
    by_cases h1 : n.factorization p = 1
    · exact Or.inl ⟨hpm, hp2, h1⟩
    · exact Or.inr ⟨hpm, hp2, by omega⟩
  · rintro (⟨hpm, hp2, -⟩ | ⟨hpm, hp2, -⟩) <;> exact ⟨hp2, hpm⟩

theorem primeFactors_card_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card =
      1 + (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
        (n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)).card := by
  have h2 := two_mem_primeFactors h
  have hcard := Finset.card_erase_add_one h2
  rw [erase_two_eq_union_simple_repeated h.2.ne',
    Finset.card_union_of_disjoint (disjoint_simple_repeated n)] at hcard
  omega

-- 2-adic valuation of a finite product of nonzero naturals.
theorem padicValNat_two_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod_ne : ∏ x ∈ s, f x ≠ 0 := Finset.prod_ne_zero_iff.mpr hf_s
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul hf_a hprod_ne, ih hf_s]

-- Exact 2-adic balance equation split over simple and repeated odd primes.
theorem two_adic_balance_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        padicValNat 2 (1 + p)) +
      (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
        padicValNat 2 (1 + p ^ n.factorization p)) =
      padicValNat 2 n + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p)
    (two_mem_primeFactors h)] at hbal
  have hval := congrArg (padicValNat 2) hbal
  have hfac2_pos : 1 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact one_le_padicValNat_two h
  have h2dvd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
  have hnot2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    intro hd
    have := (Nat.dvd_add_left h2dvd).mp hd
    omega
  have hleft_ne : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hright_ne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  rw [padicValNat.mul hleft_ne hright_ne, padicValNat.eq_zero_of_not_dvd hnot2, zero_add,
    padicValNat.mul (by norm_num : (2 : ℕ) ≠ 0) hn0, padicValNat_self] at hval
  rw [erase_two_eq_union_simple_repeated hn0,
    Finset.prod_union (disjoint_simple_repeated n)] at hval
  have hS_ne : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hR_ne : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
      (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  rw [padicValNat.mul hS_ne hR_ne,
    padicValNat_two_prod (fun _ _ => by positivity),
    padicValNat_two_prod (fun _ _ => by positivity)] at hval
  have hS_congr :
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        padicValNat 2 (1 + p ^ n.factorization p) =
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        padicValNat 2 (1 + p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS_congr] at hval
  omega

-- For any odd prime p and even exponent e, v_2(1 + p^e) = 1.
theorem even_exp_two_adic_eq_one {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : Even e) :
    padicValNat 2 (1 + p ^ e) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, rfl⟩ := he
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hpk_odd : p ^ k % 2 = 1 := by
    rw [Nat.pow_mod, hodd, one_pow]
    rfl
  have hmod4 : (1 + p ^ (k + k)) % 4 = 2 := by
    rw [pow_add, Nat.add_mod, Nat.mul_mod]
    have hcases : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by omega
    rcases hcases with h | h <;> simp [h]
  have hd2 : 2 ^ 1 ∣ 1 + p ^ (k + k) := by
    rw [pow_one]
    omega
  have hnd4 : ¬ 2 ^ 2 ∣ 1 + p ^ (k + k) := by
    omega
  have hle1 : 1 ≤ padicValNat 2 (1 + p ^ (k + k)) :=
    (padicValNat_dvd_iff_le (by positivity)).mp hd2
  have hlt2 : ¬ 2 ≤ padicValNat 2 (1 + p ^ (k + k)) := fun h2 =>
    hnd4 ((padicValNat_dvd_iff_le (by positivity)).mpr h2)
  omega

-- Lifting the exponent for p = 2 and odd exponent e: 1 + p^(2m+1) = (1 + p) * Q with Q odd.
theorem exists_odd_factor_of_odd_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ m : ℕ, ∃ Q : ℕ, Odd Q ∧ 1 + p ^ (2 * m + 1) = (1 + p) * Q := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  intro m
  induction m with
  | zero => exact ⟨1, odd_one, by ring⟩
  | succ m ih =>
    obtain ⟨Q, hQodd, hQeq⟩ := ih
    have hQpos : 1 ≤ Q := by
      obtain ⟨t, rfl⟩ := hQodd
      omega
    have hle : p - 1 ≤ p ^ 2 * Q := by
      have hp_le : p ≤ p ^ 2 * Q := by nlinarith
      omega
    refine ⟨p ^ 2 * Q - (p - 1), ?_, ?_⟩
    · rw [Nat.odd_iff]
      have hpmod : p % 2 = 1 := Nat.odd_iff.mp hpodd
      have hQmod : Q % 2 = 1 := Nat.odd_iff.mp hQodd
      have hmul_mod : (p ^ 2 * Q) % 2 = 1 := by
        rw [Nat.mul_mod, Nat.pow_mod, hpmod, hQmod]
      omega
    · have hQeqZ : (1 : ℤ) + (p : ℤ) ^ (2 * m + 1) = (1 + (p : ℤ)) * (Q : ℤ) := by
        exact_mod_cast hQeq
      zify [hle, (by omega : 1 ≤ p)]
      have hexp : (p : ℤ) ^ (2 * (m + 1) + 1) = (p : ℤ) ^ 2 * (p : ℤ) ^ (2 * m + 1) := by ring
      rw [hexp]
      linear_combination (p : ℤ) ^ 2 * hQeqZ

-- For any odd prime p and odd exponent e, v_2(1 + p^e) = v_2(1 + p).
theorem odd_exp_two_adic_eq {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : Odd e) :
    padicValNat 2 (1 + p ^ e) = padicValNat 2 (1 + p) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, rfl⟩ := he
  obtain ⟨Q, hQodd, hQeq⟩ := exists_odd_factor_of_odd_pow hp hp2 m
  have hQ0 : Q ≠ 0 := by
    obtain ⟨t, rfl⟩ := hQodd
    omega
  have hQnot2 : ¬ 2 ∣ Q := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hQodd
  rw [hQeq, padicValNat.mul (by omega : 1 + p ≠ 0) hQ0,
    padicValNat.eq_zero_of_not_dvd hQnot2, add_zero]

-- Any uniform bound on the number of distinct prime factors bounds padicValNat 2 n uniformly.
theorem bddAbove_padicValNat_of_primeFactors_card_le {K : ℕ}
    (hK : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      n.primeFactors.card ≤ K) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      padicValNat 2 n ≤ A := by
  have hfin : (⋃ k ∈ Set.Iic K,
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}).Finite :=
    (Set.finite_Iic K).biUnion fun k _ =>
      OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hfin.image (padicValNat 2)).bddAbove
  refine ⟨A, fun n hn hnsq => hA ⟨n, ?_, rfl⟩⟩
  exact Set.mem_biUnion (Set.mem_Iic.mpr (hK n hn hnsq)) ⟨hn, rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1.H2 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h1
  obtain ⟨C, hC⟩ := h2 B
  refine bddAbove_padicValNat_of_primeFactors_card_le (K := 1 + C + B) ?_
  intro n hn hnsq
  have ha : 1 ≤ padicValNat 2 n := one_le_padicValNat_two hn
  have hRne := nonempty_repeated_odd_primes hn.2.ne' hnsq
  have hbal := two_adic_balance_eq hn
  have heven : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
      Even (n.factorization p) → padicValNat 2 (1 + p ^ n.factorization p) = 1 := by
    intro p hp he
    have hpm := Finset.mem_filter.mp hp
    exact even_exp_two_adic_eq_one (Nat.prime_of_mem_primeFactors hpm.1) hpm.2.1 he
  have hodd : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p),
      Odd (n.factorization p) →
        padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 (1 + p) := by
    intro p hp ho
    have hpm := Finset.mem_filter.mp hp
    exact odd_exp_two_adic_eq (Nat.prime_of_mem_primeFactors hpm.1) hpm.2.1 ho
  have hRB : (n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)).card ≤ B :=
    hB n hn hnsq ha _ _ rfl rfl hRne hbal heven hodd
  have hSC : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ C :=
    hC n hn hnsq ha _ _ rfl rfl hRne hRB hbal heven hodd
  have hcard := primeFactors_card_eq hn
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3
