import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3

Unique 3-source extraction, mod-24 kernel seed classification, and source trichotomy for the
admissible-residue branch of Erdos Problem 1052 (step `Erdos1052.erdos_1052.R1.H2.R1.H2`).

Given a unitary perfect number `n` in the residue family of `Erdos1052.erdos_1052.R1.H2.R1.H2`
with admissible repeated-prime kernel `S` (`∀ z ∈ S, 128 ≤ z`), `4 ∣ padicValNat 2 n`, and
`3 ∣ n`, let `T := (n.primeFactors.erase 2) \ S` be the set of simple odd prime factors of `n`.

We prove unconditionally:
1. `two_dvd_of_isUnitaryPerfect`: `2 ∣ n` and `1 ≤ padicValNat 2 n` (hence `4 ≤ padicValNat 2 n`).
2. `prime_mod8_eq_one_of_dvd_two_pow_four_dvd`: for `4 ∣ a` with `1 ≤ a`, every prime divisor
   `q ∣ 2 ^ a + 1` has `8 ∣ orderOf (2 : (ZMod q)ˣ) ∣ q - 1`, hence `q % 8 = 1`.
3. `exists_kernel_seed_mod24_17`: instantiating the residue hypothesis at `N = S` yields a kernel
   prime `z₀ ∈ S` with `z₀ ∣ 2 ^ padicValNat 2 n + 1`, `z₀ % 3 = 2`, `z₀ % 8 = 1`, hence
   `z₀ % 24 = 17` (and `137 ≤ z₀`).
4. `not_three_dvd_two_pow_add_one` and `not_three_dvd_repeated`: neither `2 ^ a + 1` nor any
   kernel factor `1 + z ^ n.factorization z` (`z ∈ S`) is divisible by `3`.
5. `exists_unique_simple_three_source`: since `n.factorization 3 = 1` (`3 ∣ 2 * n`, `¬ 9 ∣ 2 * n`),
   there exists a UNIQUE simple odd prime `q ∈ T` with `q % 3 = 2`; moreover `q % 9 ≠ 8`, and
   every other simple odd prime `p ∈ T \ {3, q}` satisfies `p % 3 = 1`.
6. `three_source_trichotomy`: the unique 3-source `q ∈ T` divides one of:
   * `2 ^ a + 1` (forcing `q % 24 = 17`),
   * `1 + z ^ n.factorization z` for some `z ∈ S`,
   * `1 + r` for some simple prime `r ∈ T` with `r % 3 = 1`.

The reduction splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1.H2` into three hypotheses `H1`, `H2`,
`H3` corresponding to these three disjoint source classes for `q`, carrying all proved invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3

-- H1: seed-supplied unique 3-source q (q ∣ 2^a + 1 and q % 24 = 17).
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∃ z₀ ∈ S, z₀ ∣ 2 ^ padicValNat 2 n + 1 ∧ z₀ % 24 = 17) →
    ∀ q ∈ (n.primeFactors.erase 2) \ S,
      q % 3 = 2 → q % 9 ≠ 8 →
      (∀ p ∈ (n.primeFactors.erase 2) \ S, p % 3 = 2 → p = q) →
      q ∣ 2 ^ padicValNat 2 n + 1 → q % 24 = 17 →
      padicValNat 2 n ≤ A

-- H2: kernel-supplied unique 3-source q (q ∤ 2^a + 1 and q ∣ 1 + z^(v_z(n)) for some z ∈ S).
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∃ z₀ ∈ S, z₀ ∣ 2 ^ padicValNat 2 n + 1 ∧ z₀ % 24 = 17) →
    ∀ q ∈ (n.primeFactors.erase 2) \ S,
      q % 3 = 2 → q % 9 ≠ 8 →
      (∀ p ∈ (n.primeFactors.erase 2) \ S, p % 3 = 2 → p = q) →
      ¬ q ∣ 2 ^ padicValNat 2 n + 1 →
      (∃ z ∈ S, q ∣ 1 + z ^ n.factorization z) →
      padicValNat 2 n ≤ A

-- H3: simple-chain-supplied unique 3-source q (q ∣ 1 + r for some simple r ∈ T with r % 3 = 1).
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∃ z₀ ∈ S, z₀ ∣ 2 ^ padicValNat 2 n + 1 ∧ z₀ % 24 = 17) →
    ∀ q ∈ (n.primeFactors.erase 2) \ S,
      q % 3 = 2 → q % 9 ≠ 8 →
      (∀ p ∈ (n.primeFactors.erase 2) \ S, p % 3 = 2 → p = q) →
      ¬ q ∣ 2 ^ padicValNat 2 n + 1 →
      (∀ z ∈ S, ¬ q ∣ 1 + z ^ n.factorization z) →
      (∃ r ∈ (n.primeFactors.erase 2) \ S, r % 3 = 1 ∧ q ∣ 1 + r) →
      padicValNat 2 n ≤ A

-- Subbarao-Warren Theorem 1: every unitary perfect number is even.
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

theorem one_le_padicValNat_two {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 1 ≤ padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le h.2.ne').mp (by simpa using two_dvd_of_isUnitaryPerfect h)

-- If d ∣ 2 * a, ¬ d ∣ a, and 4 ∣ a (with a ≠ 0), then 8 ∣ d.
theorem eight_dvd_of_dvd_two_mul_not_dvd {d a : ℕ} (ha0 : a ≠ 0) (ha4 : 4 ∣ a)
    (hd1 : d ∣ 2 * a) (hd2 : ¬ d ∣ a) : 8 ∣ d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd0 : d ≠ 0 := by
    intro h0
    subst h0
    have := zero_dvd_iff.mp hd1
    omega
  have hva : 2 ≤ a.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp (by simpa using ha4)
  have hvd : a.factorization 2 + 1 ≤ d.factorization 2 := by
    by_contra hlt
    have hle : d.factorization 2 ≤ a.factorization 2 := by omega
    have hdvd_pow : 2 ^ d.factorization 2 ∣ a :=
      (Nat.pow_dvd_pow 2 hle).trans (Nat.ordProj_dvd a 2)
    have hodd : ¬ 2 ∣ d / 2 ^ d.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hd0
    have hcop2 : Nat.Coprime (d / 2 ^ d.factorization 2) 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
    have hdvd_odd : d / 2 ^ d.factorization 2 ∣ a :=
      hcop2.dvd_of_dvd_mul_left ((Nat.ordCompl_dvd d 2).trans hd1)
    have hcop_parts : Nat.Coprime (2 ^ d.factorization 2) (d / 2 ^ d.factorization 2) :=
      hcop2.symm.pow_left _
    have hda : d ∣ a := by
      rw [← Nat.ordProj_mul_ordCompl_eq_self d 2]
      exact hcop_parts.mul_dvd_of_dvd_of_dvd hdvd_pow hdvd_odd
    exact hd2 hda
  have h3 : 3 ≤ d.factorization 2 := by omega
  have h8 : 2 ^ 3 ∣ d := (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr h3
  simpa using h8

-- Every prime divisor of 2 ^ a + 1 with 4 ∣ a and 1 ≤ a satisfies q % 8 = 1.
theorem prime_mod8_eq_one_of_dvd_two_pow_four_dvd {a q : ℕ} (ha1 : 1 ≤ a) (ha4 : 4 ∣ a)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ a + 1) : q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    intro h2
    subst h2
    have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2a).mp hdvd
    omega
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2
    exact hq2 hqeq
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2ne
  have hua_val : (u : ZMod q) ^ a = -1 := by
    have hzero : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hua_ne : u ^ a ≠ 1 := by
    intro h1
    have hv : (u : ZMod q) ^ a = 1 := by
      have := congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) h1
      simpa using this
    rw [hua_val] at hv
    have h2z : (2 : ZMod q) = 0 := by
      calc (2 : ZMod q) = 1 + 1 := by norm_num
        _ = (-1) + 1 := congrArg (· + 1) hv.symm
        _ = 0 := by ring
    exact h2ne h2z
  have hu2a : u ^ (2 * a) = 1 := by
    apply Units.ext
    push_cast
    rw [mul_comm, pow_mul, hua_val]
    norm_num
  have hd_dvd : orderOf u ∣ 2 * a := orderOf_dvd_of_pow_eq_one hu2a
  have hd_ndvd : ¬ orderOf u ∣ a := fun h => hua_ne (orderOf_dvd_iff_pow_eq_one.mp h)
  have h8d : 8 ∣ orderOf u := eight_dvd_of_dvd_two_mul_not_dvd (by omega) ha4 hd_dvd hd_ndvd
  have hd_card : orderOf u ∣ q - 1 := by
    have hc := orderOf_dvd_card (x := u)
    rwa [ZMod.card_units q] at hc
  have h8q : 8 ∣ q - 1 := h8d.trans hd_card
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  omega

-- For 4 ∣ a, 3 does not divide 2 ^ a + 1.
theorem not_three_dvd_two_pow_add_one {a : ℕ} (ha4 : 4 ∣ a) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha4
  have hmod : (2 ^ (4 * k) + 1) % 3 = 2 := by
    rw [pow_mul, Nat.add_mod, Nat.pow_mod]
    simp
  omega

-- For an odd prime z ≥ 5 with (z % 3 = 2 → Even e), 3 does not divide 1 + z ^ e.
theorem not_three_dvd_one_add_pow {z e : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (heven : z % 3 = 2 → Even e) : ¬ 3 ∣ 1 + z ^ e := by
  have hz3ne : z % 3 ≠ 0 := by
    intro h0
    have h3z : 3 ∣ z := Nat.dvd_of_mod_eq_zero h0
    have h3eq : 3 = z := (Nat.prime_dvd_prime_iff_eq (by norm_num) hz).mp h3z
    omega
  have hcases : z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hcases with h1 | h2
  · have hmod : (1 + z ^ e) % 3 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod, h1, one_pow]
      rfl
    omega
  · obtain ⟨k, rfl⟩ := heven h2
    have hmod : (1 + z ^ (k + k)) % 3 = 2 := by
      rw [pow_add, Nat.add_mod, Nat.mul_mod]
      have hzk_ne : z ^ k % 3 ≠ 0 := by
        intro h0
        have h3zk : 3 ∣ z ^ k := Nat.dvd_of_mod_eq_zero h0
        have h3z : 3 ∣ z := (Nat.prime_three.dvd_of_dvd_pow h3zk)
        exact hz3ne (Nat.mod_eq_zero_of_dvd h3z)
      have hc : z ^ k % 3 = 1 ∨ z ^ k % 3 = 2 := by omega
      rcases hc with h | h <;> simp [h]
    omega

-- Factor the unitary-perfect balance product into 2-part, kernel S, and simple odd primes T.
theorem split_balance_product {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    (2 ^ padicValNat 2 n + 1) * (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + p)) = 2 * n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn0⟩
  have hSsub : S ⊆ n.primeFactors.erase 2 := by
    intro z hz
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hz
    exact Finset.mem_erase.mpr ⟨hz2,
      Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z two_ne_zero).trans hzsq, hn0⟩⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem,
    ← Finset.prod_sdiff hSsub, mul_comm (∏ x ∈ (n.primeFactors.erase 2) \ S, _),
    ← mul_assoc] at hbal
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [hfac2, add_comm 1 (2 ^ padicValNat 2 n)] at hbal
  have hT_congr : ∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + p ^ n.factorization p) =
      ∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpE, hpS⟩ := Finset.mem_sdiff.mp hp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hpE
    have hpm : p ∈ n.primeFactors := Finset.mem_of_mem_erase hpE
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpos : 1 ≤ n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpm)
    have hlt2 : ¬ 2 ≤ n.factorization p := by
      intro hge2
      exact hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr hge2⟩)
    have h1 : n.factorization p = 1 := by omega
    rw [h1, pow_one]
  rwa [hT_congr] at hbal

-- Existence and uniqueness of the simple 3-source q in T, with q % 9 ≠ 8.
theorem exists_unique_simple_three_source {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS128 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h4 : 4 ∣ padicValNat 2 n) (h3 : 3 ∣ n)
    (hSeven : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) :
    ∃ q ∈ (n.primeFactors.erase 2) \ S,
      q % 3 = 2 ∧ q % 9 ≠ 8 ∧
      ∀ p ∈ (n.primeFactors.erase 2) \ S, p % 3 = 2 → p = q := by
  have hbal := split_balance_product h hS
  have h3notS : 3 ∉ S := fun h3S => by
    have := (hS128 3 h3S).1
    omega
  have h9notn : ¬ 9 ∣ n := fun h9 =>
    h3notS ((hS 3).mpr ⟨by norm_num, by norm_num, by simpa using h9⟩)
  have h9not2n : ¬ 9 ∣ 2 * n := fun h9 =>
    h9notn ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9)
  have h3_dvd_lhs : 3 ∣ (2 ^ padicValNat 2 n + 1) * (∏ z ∈ S, (1 + z ^ n.factorization z)) *
      (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + p)) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right h3 2
  have h3_ndvd_a : ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 := not_three_dvd_two_pow_add_one h4
  have h3_ndvd_S : ¬ 3 ∣ ∏ z ∈ S, (1 + z ^ n.factorization z) := by
    intro hd
    obtain ⟨z, hzS, h3z⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hd
    have hzp := ((hS z).mp hzS).1
    have hz128 := (hS128 z hzS).1
    exact not_three_dvd_one_add_pow hzp (by omega) (hSeven z hzS) h3z
  have h3_dvd_T : 3 ∣ ∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + p) := by
    rcases (Nat.prime_three.dvd_mul).mp h3_dvd_lhs with h12 | hT
    · rcases (Nat.prime_three.dvd_mul).mp h12 with h1 | h2
      · exact absurd h1 h3_ndvd_a
      · exact absurd h2 h3_ndvd_S
    · exact hT
  obtain ⟨q, hqT, h3q⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3_dvd_T
  refine ⟨q, hqT, by omega, ?_, ?_⟩
  · intro hq9
    have h9q : 9 ∣ 1 + q := by omega
    have h9lhs : 9 ∣ 2 * n := by
      rw [← hbal]
      exact dvd_mul_of_dvd_right (h9q.trans (Finset.dvd_prod_of_mem (fun p => 1 + p) hqT)) _
    exact h9not2n h9lhs
  · intro p hpT hp3
    by_contra hpq
    have hsub : ({p, q} : Finset ℕ) ⊆ (n.primeFactors.erase 2) \ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hpT
      · rw [Finset.mem_singleton.mp hx]
        exact hqT
    have hprod_dvd : (1 + p) * (1 + q) ∣ ∏ x ∈ (n.primeFactors.erase 2) \ S, (1 + x) := by
      have hd := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
      rwa [Finset.prod_pair hpq] at hd
    have h9pq : 9 ∣ (1 + p) * (1 + q) := by
      have h3p : 3 ∣ 1 + p := by omega
      exact mul_dvd_mul h3p h3q
    have h9lhs : 9 ∣ 2 * n := by
      rw [← hbal]
      exact dvd_mul_of_dvd_right (h9pq.trans hprod_dvd) _
    exact h9not2n h9lhs

-- Source trichotomy for the unique simple 3-source q.
theorem three_source_trichotomy {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h4 : 4 ∣ padicValNat 2 n)
    {q : ℕ} (hqT : q ∈ (n.primeFactors.erase 2) \ S)
    (hq3 : q % 3 = 2)
    (huniq : ∀ p ∈ (n.primeFactors.erase 2) \ S, p % 3 = 2 → p = q) :
    (q ∣ 2 ^ padicValNat 2 n + 1 ∧ q % 24 = 17) ∨
    (¬ q ∣ 2 ^ padicValNat 2 n + 1 ∧ ∃ z ∈ S, q ∣ 1 + z ^ n.factorization z) ∨
    (¬ q ∣ 2 ^ padicValNat 2 n + 1 ∧ (∀ z ∈ S, ¬ q ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ (n.primeFactors.erase 2) \ S, r % 3 = 1 ∧ q ∣ 1 + r) := by
  have hbal := split_balance_product h hS
  have hqE : q ∈ n.primeFactors.erase 2 := (Finset.mem_sdiff.mp hqT).1
  have hq2 : q ≠ 2 := Finset.ne_of_mem_erase hqE
  have hqpf : q ∈ n.primeFactors := Finset.mem_of_mem_erase hqE
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hqpf
  by_cases hqa : q ∣ 2 ^ padicValNat 2 n + 1
  · left
    have hq8 : q % 8 = 1 :=
      prime_mod8_eq_one_of_dvd_two_pow_four_dvd (one_le_padicValNat_two h) h4 hqp hqa
    exact ⟨hqa, by omega⟩
  · right
    by_cases hqS : ∃ z ∈ S, q ∣ 1 + z ^ n.factorization z
    · left
      exact ⟨hqa, hqS⟩
    · right
      have hqS' : ∀ z ∈ S, ¬ q ∣ 1 + z ^ n.factorization z := fun z hz hd => hqS ⟨z, hz, hd⟩
      have hq_lhs : q ∣ (2 ^ padicValNat 2 n + 1) * (∏ z ∈ S, (1 + z ^ n.factorization z)) *
          (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + p)) := by
        rw [hbal]
        exact dvd_mul_of_dvd_right hqn 2
      have hq_ndvd_S : ¬ q ∣ ∏ z ∈ S, (1 + z ^ n.factorization z) := by
        intro hd
        obtain ⟨z, hzS, hqz⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hd
        exact hqS' z hzS hqz
      have hq_dvd_T : q ∣ ∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + p) := by
        rcases (hqp.dvd_mul).mp hq_lhs with h12 | hT
        · rcases (hqp.dvd_mul).mp h12 with h1 | h2
          · exact absurd h1 hqa
          · exact absurd h2 hq_ndvd_S
        · exact hT
      obtain ⟨r, hrT, hqr⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hq_dvd_T
      have hrE : r ∈ n.primeFactors.erase 2 := (Finset.mem_sdiff.mp hrT).1
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hrE)
      have hrne_q : r ≠ q := by
        intro hreq
        rw [hreq] at hqr
        have hq1 : q ∣ 1 := (Nat.dvd_add_left dvd_rfl).mp hqr
        exact hqp.not_dvd_one hq1
      have hrne_3 : r ≠ 3 := by
        intro hr3
        subst hr3
        have hq4 : q ∣ 4 := hqr
        have hqle : q ≤ 4 := Nat.le_of_dvd (by norm_num) hq4
        have := hqp.two_le
        omega
      have hr3ne0 : r % 3 ≠ 0 := by
        intro h0
        have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
        exact hrne_3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp h3r).symm
      have hr3ne2 : r % 3 ≠ 2 := fun h2 => hrne_q (huniq r hrT h2)
      refine ⟨hqa, hqS', r, hrT, by omega, hqr⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max (max A1 A2) A3, fun n hn hnsq S hS hS128 hSprod h4 h3 hall => ?_⟩
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hS128 z hz⟩
  obtain ⟨⟨z₀, hz₀S, hz₀dvd, hz₀mod3⟩, hSeven⟩ := hall S subset_rfl hNS hSprod
  have hz₀mod8 : z₀ % 8 = 1 :=
    prime_mod8_eq_one_of_dvd_two_pow_four_dvd (one_le_padicValNat_two hn) h4
      ((hS z₀).mp hz₀S).1 hz₀dvd
  have hseed : ∃ z₀ ∈ S, z₀ ∣ 2 ^ padicValNat 2 n + 1 ∧ z₀ % 24 = 17 :=
    ⟨z₀, hz₀S, hz₀dvd, by omega⟩
  obtain ⟨q, hqT, hq3, hq9, huniq⟩ :=
    exists_unique_simple_three_source hn hS hS128 h4 h3 hSeven
  rcases three_source_trichotomy hn hS h4 hqT hq3 huniq with
    ⟨hqa, hq24⟩ | ⟨hqa, hqS⟩ | ⟨hqa, hqS, hqr⟩
  · exact (hA1 n hn hnsq S hS hS128 hSprod h4 h3 hall hseed q hqT hq3 hq9 huniq hqa hq24).trans
      ((le_max_left A1 A2).trans (le_max_left _ A3))
  · exact (hA2 n hn hnsq S hS hS128 hSprod h4 h3 hall hseed q hqT hq3 hq9 huniq hqa hqS).trans
      ((le_max_right A1 A2).trans (le_max_left _ A3))
  · exact (hA3 n hn hnsq S hS hS128 hSprod h4 h3 hall hseed q hqT hq3 hq9 huniq hqa hqS hqr).trans
      (le_max_right _ A3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3
