import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R2

/-!
# Sums of distinct factorials containing 1!

This reduces the simultaneous finiteness assertion in the parent to two screened
families. The prime exponent in the second family varies inside the finite-set
claim. Finiteness for each fixed exponent would be insufficient.

For squares we test every lower truncation against the divisibility supplied by
its factorial tail, including after stripping a common square. For odd prime
exponents q, let s be the least index after 1 and N the greatest index.
The root is 1 modulo every divisor of s! whose totient is coprime to q.
In particular F = min(s, 2q-1)! is such a divisor, and (F+1)^q < (N+1)!.
When q ≤ s < 2q, a second index strictly between s and 2q is necessary.

The short-interval argument uses the factorial valuation lemmas of the parent
reduction by @MBimrose.
-/

namespace OMA.R_Erdos1108_erdos_1108_parts_i_R2_H1_R1

/-- A nonsquare positive integer has at least one prime with an odd exponent. -/
theorem nonsquare_prime_exponent {b : ℕ} (hb : ¬ ∃ q : ℕ, q^2 = b) :
    ∃ p : ℕ, p.Prime ∧ b.factorization p % 2 = 1 := by
  have hbn : b ≠ 0 := fun h => hb ⟨0, by simp [h]⟩
  by_contra h
  refine hb ⟨∏ p ∈ b.primeFactors, p ^ (b.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hbn).symm
  apply Finset.prod_congr rfl
  intro p hp
  have he : b.factorization p % 2 ≠ 1 :=
    fun he => h ⟨p, Nat.prime_of_mem_primeFactors hp, he⟩
  rw [← pow_mul, show b.factorization p / 2 * 2 = b.factorization p by omega]

/-- If the exponent of p in the prefix is odd then the factorial tail
cannot be divisible by the next power of p. -/
theorem odd_prefix_valuation {m b c t p : ℕ} (h : m^2 = b+c)
    (ht : t.factorial ∣ c) (hp : p.Prime) (hodd : b.factorization p % 2 = 1) :
    t.factorial.factorization p ≤ b.factorization p := by
  have hb : b ≠ 0 := by
    intro he
    simp [he] at hodd
  have hm : m^2 ≠ 0 := by omega
  by_contra hle
  have hd : p ^ (b.factorization p + 1) ∣ c :=
    dvd_trans ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero t)).mpr
      (by omega)) ht
  have hdc : p ^ (b.factorization p) ∣ c :=
    dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ _)) hd
  have hdb : p ^ (b.factorization p) ∣ b :=
    (hp.pow_dvd_iff_le_factorization hb).mpr le_rfl
  have lo : b.factorization p ≤ (m^2).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization hm).mp
    rw [h]
    exact Nat.dvd_add hdb hdc
  have hi : (m^2).factorization p < b.factorization p + 1 := by
    by_contra hn
    have hdm := (hp.pow_dvd_iff_le_factorization hm).mpr (le_of_not_gt hn)
    rw [h] at hdm
    have := (hp.pow_dvd_iff_le_factorization hb).mp ((Nat.dvd_add_left hd).mp hdm)
    omega
  have he : b.factorization p = (m^2).factorization p := by omega
  rw [he, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hodd
  omega

/-- Every odd exponent in a prefix gives an explicit upper bound on a gap.
In particular the corresponding prime power exceeds half the cutoff. -/
theorem odd_prefix_bound {t p e : ℕ} (hp : p.Prime) (hodd : e % 2 = 1)
    (hh : t.factorial.factorization p ≤ e) :
    t < p * (e+1) ∧ t < 2 * p^e := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, ← padicValNat_mul_div_factorial,
    padicValNat_factorial_mul] at hh
  have ht : t < p * (e+1) := by
    rw [Nat.mul_comm p, ← Nat.div_lt_iff_lt_mul hp.pos]
    omega
  refine ⟨ht, lt_of_lt_of_le ht ?_⟩
  cases e with
  | zero => simp at hodd
  | succ d =>
    have hd : d < p^d := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le d)
    rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]
    exact Nat.mul_le_mul_left p (by omega)

/-- At an arbitrary cut the odd valuations all bound the gap.
If the prefix is nonsquare, at least one such bound is available. -/
theorem nonsquare_prefix_gap {m : ℕ} {S : Finset ℕ}
    (hsq : m^2 = ∑ i ∈ S, i.factorial) (t : ℕ)
    (b : ℕ) (hb : b = ∑ i ∈ S with i < t, i.factorial) :
    (∀ p : ℕ, p.Prime → b.factorization p % 2 = 1 →
      t.factorial.factorization p ≤ b.factorization p) ∧
    ((¬ ∃ q : ℕ, q^2 = b) → ∃ p : ℕ, p.Prime ∧ b.factorization p % 2 = 1 ∧
      t < p * (b.factorization p + 1) ∧ t < 2 * p ^ b.factorization p) := by
  let c := ∑ i ∈ S with ¬ i < t, i.factorial
  have hc : t.factorial ∣ c := Finset.dvd_sum fun i hi =>
    Nat.factorial_dvd_factorial (le_of_not_gt (Finset.mem_filter.mp hi).2)
  have h : m^2 = b+c := by
    rw [hsq, hb]
    exact (Finset.sum_filter_add_sum_filter_not S (· < t) Nat.factorial).symm
  refine ⟨fun _ hp ho => odd_prefix_valuation h hc hp ho, ?_⟩
  intro hns
  obtain ⟨p, hp, ho⟩ := nonsquare_prime_exponent hns
  exact ⟨p, hp, ho, odd_prefix_bound hp ho (odd_prefix_valuation h hc hp ho)⟩

/-- Remove any square divisor shared with the tail *before* reducing.
Taking d to remove the full even valuation tests the unit part, even if the original
prefix is zero modulo q. The modulus q need not itself be a prime. -/
theorem stripped_prefix_residue {m : ℕ} {S : Finset ℕ}
    (hsq : m^2 = ∑ i ∈ S, i.factorial) (t b : ℕ)
    (hb : b = ∑ i ∈ S with i < t, i.factorial)
    (d q : ℕ) (hd : 0 < d) (hq : 0 < q)
    (hdb : d^2 ∣ b) (hdt : d^2 * q ∣ t.factorial) :
    ∃ x : ℕ, x < q ∧ x^2 % q = (b / d^2) % q := by
  let c := ∑ i ∈ S with ¬ i < t, i.factorial
  have hc : t.factorial ∣ c := Finset.dvd_sum fun i hi =>
    Nat.factorial_dvd_factorial (le_of_not_gt (Finset.mem_filter.mp hi).2)
  have h : m^2 = b+c := by
    rw [hsq, hb]
    exact (Finset.sum_filter_add_sum_filter_not S (· < t) Nat.factorial).symm
  obtain ⟨w, hw⟩ := dvd_trans hdt hc
  have hdm : d^2 ∣ m^2 := by
    rw [h, hw, Nat.mul_assoc]
    exact Nat.dvd_add hdb (dvd_mul_right _ _)
  obtain ⟨y,hy⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdm
  have hy2 : y^2 = b / d^2 + q*w := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hd : 0 < d^2)
    rw [Nat.mul_add, Nat.mul_div_cancel' hdb, ← Nat.mul_assoc, ← hw, ← h, hy, mul_pow]
  refine ⟨y%q,Nat.mod_lt y hq,?_⟩
  rw [← Nat.pow_mod, hy2, Nat.add_mul_mod_self_left]

/-- Square branch after filtering the nonsquare low parts at *every* cut
and testing all residues after removal of common square factors.
The test needs only the low digits, independently of the higher ones. -/
def H1 : Prop :=
  Set.Finite {a : ℕ | a ∈ Erdos1108.FactorialSums ∧
    (∃ m : ℕ, m ^ 2 = a) ∧ ∃ S : Finset ℕ,
      (∀ n ∈ S, 0 < n) ∧ 1 ∈ S ∧ a = (∑ n ∈ S, n.factorial) ∧
      ∀ t b : ℕ, b = (∑ i ∈ S with i < t, i.factorial) →
        ((∀ p : ℕ, p.Prime → b.factorization p % 2 = 1 →
            t.factorial.factorization p ≤ b.factorization p) ∧
          ((¬ ∃ q : ℕ, q^2 = b) → ∃ p : ℕ, p.Prime ∧ b.factorization p % 2 = 1 ∧
            t < p * (b.factorization p + 1) ∧ t < 2 * p ^ b.factorization p)) ∧
        ∀ d q : ℕ, 0 < d → 0 < q → d^2 ∣ b → d^2 * q ∣ t.factorial →
          ∃ x : ℕ, x < q ∧ x^2 % q = (b / d^2) % q}

theorem square_branch (h : H1) :
    Set.Finite {a : ℕ | a ∈ Erdos1108.FactorialSums ∧
      (∃ m : ℕ, m ^ 2 = a) ∧ ∃ S : Finset ℕ,
        (∀ n ∈ S, 0 < n) ∧ 1 ∈ S ∧ a = ∑ n ∈ S, n.factorial} := by
  refine Set.Finite.subset h ?_
  rintro a ⟨ha, ⟨m,hm⟩, S,hS,h1,he⟩
  refine ⟨ha,⟨m,hm⟩,S,hS,h1,he,?_⟩
  intro t b hb
  exact ⟨nonsquare_prefix_gap (hm.trans he) t b hb,
    stripped_prefix_residue (hm.trans he) t b hb⟩

/-- No prime at most r can be 1 mod q when q is odd and r < 2q.
The only possible factor of q in r! itself has multiplicity one. -/
private theorem factorial_cut {q r : ℕ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hr : r < 2 * q) (hval : q ≤ r → padicValNat q r.factorial = 1) :
    q.Coprime r.factorial.totient := by
  rw [Nat.totient_eq_prod_factorization (Nat.factorial_ne_zero r), Finsupp.prod,
    Nat.coprime_prod_right_iff]
  intro p hp
  have hp' : p ∈ r.factorial.primeFactors := hp
  have hpp := Nat.prime_of_mem_primeFactors hp'
  have hpr : p ≤ r := hpp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp')
  rw [hq.coprime_iff_not_dvd, hq.dvd_mul]
  rintro (hd | hd)
  · have he := (Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow hd)
    subst p
    rw [Nat.factorization_def r.factorial hq, hval hpr, Nat.sub_self, pow_zero] at hd
    exact hq.not_dvd_one hd
  · have hp2 := hpp.two_le
    obtain ⟨k, hk⟩ := hd
    have hk1 : k = 1 := by
      by_cases h : 2 ≤ k
      · have := Nat.mul_le_mul_left q h
        omega
      have hk0 : k ≠ 0 := by intro he; rw [he, mul_zero] at hk; omega
      omega
    rw [hk1, mul_one] at hk
    rcases hpp.eq_two_or_odd with h | h <;> rcases hq.eq_two_or_odd with h' | h' <;> omega

/-- An exponent coprime to the totient cannot hide a nontrivial root of unity. -/
private theorem pull_root {q m d : ℕ} (hq : 0 < q) (hm : 1 < m)
    (hd : d ∣ m ^ q - 1) (hc : q.Coprime d.totient) : d ∣ m - 1 := by
  have hp : 1 ≤ m ^ q := Nat.one_le_pow q m (by omega)
  have hmd : m.Coprime d := by
    apply Nat.coprime_of_dvd'
    intro p _ hpm hpd
    have h₁ : p ∣ m ^ q := dvd_trans hpm (dvd_pow_self m hq.ne')
    have h₂ := Nat.dvd_sub h₁ (hpd.trans hd)
    rwa [show m ^ q - (m ^ q - 1) = 1 by omega] at h₂
  have hq' : (m : ZMod d) ^ q = 1 := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.modEq_iff_dvd' hp).mpr hd).symm
    simpa only [Nat.cast_pow, Nat.cast_one] using he
  have he' : (m : ZMod d) ^ d.totient = 1 := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hmd)
    simpa only [Nat.cast_pow, Nat.cast_one] using he
  have hord : orderOf (m : ZMod d) ∣ q.gcd d.totient :=
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hq') (orderOf_dvd_iff_pow_eq_one.mpr he')
  rw [hc.gcd_eq_one] at hord
  have hroot := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
  apply (Nat.modEq_iff_dvd' (show 1 ≤ m by omega)).mp
  apply (ZMod.natCast_eq_natCast_iff 1 m d).mp
  rw [Nat.cast_one, hroot]

/-- The first-order term of a q-th power is already a multiple of q². -/
private theorem lift_square {q m : ℕ} (hm : 1 < m) (hd : q ∣ m - 1) :
    q ^ 2 ∣ m ^ q - 1 := by
  obtain ⟨u, hu⟩ := hd
  have he : m = 1 + q * u := by omega
  have expand (l : ℕ) : ∃ v : ℕ, m ^ l = 1 + q * (l * u) + q ^ 2 * v := by
    induction l with
    | zero => exact ⟨0, by simp⟩
    | succ l ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨v + l * u ^ 2 + q * v * u, ?_⟩
      rw [pow_succ, hv, he]
      ring
  obtain ⟨v,hv⟩ := expand q
  refine ⟨u + v, ?_⟩
  rw [hv, show 1 + q * (q * u) + q ^ 2 * v = q ^ 2 * (u + v) + 1 by ring]
  exact Nat.add_sub_cancel _ _

/-- The sum over any positive digit set up to N is strictly below (N+1)!. -/
private theorem factorial_cap {S : Finset ℕ} {N : ℕ} (hpos : ∀ i ∈ S, 0 < i)
    (hle : ∀ i ∈ S, i ≤ N) : (∑ i ∈ S, i.factorial) < (N + 1).factorial := by
  have hsum (k : ℕ) : (∑ i ∈ Finset.range (k + 1), i.factorial) ≤ (k + 1).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.factorial_succ (k + 1)]
      exact (Nat.add_le_add_right ih _).trans (by
        rw [← two_mul]
        exact Nat.mul_le_mul_right _ (by omega))
  have hsub : insert 0 S ⊆ Finset.range (N + 1) := by
    intro i hi
    rw [Finset.mem_range]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · omega
    · exact Nat.lt_succ_of_le (hle i hi)
  have h0 : 0 ∉ S := fun h => (Nat.lt_irrefl 0) (hpos 0 h)
  have hsum' : (∑ i ∈ insert 0 S, i.factorial) ≤ (N + 1).factorial :=
    (Finset.sum_le_sum_of_subset hsub).trans (hsum N)
  rw [Finset.sum_insert h0, Nat.factorial_zero] at hsum'
  omega

/-- If q ≤ s < 2q, another index in this short interval is compulsory.
Indeed q² divides the tail after 1!, but does not divide s!. -/
private theorem rescued_digit {q s m : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hs : s ∈ T) (hl : ∀ i ∈ T, s ≤ i) (hqs : q ≤ s) (hsq : s < 2 * q)
    (hm : 1 < m) (hd : q ∣ m - 1) (he : m ^ q = 1 + ∑ i ∈ T, i.factorial) :
    ∃ t ∈ T, s < t ∧ t < 2 * q := by
  have hall : q ^ 2 ∣ ∑ i ∈ T, i.factorial := by
    have h := lift_square hm hd
    rwa [he, Nat.add_sub_cancel_left] at h
  by_contra hn
  have htail : q ^ 2 ∣ ∑ i ∈ T.erase s, i.factorial := by
    refine Finset.dvd_sum fun i hi => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    apply OMA.R_Erdos1108_erdos_1108_parts_i_R2.sq_dvd_factorial hq
    exact Nat.le_of_not_gt fun hlt => hn ⟨i, hmem, lt_of_le_of_ne (hl i hmem) hne.symm, hlt⟩
  rw [← Finset.sum_erase_add T (fun i => i.factorial) hs] at hall
  exact OMA.R_Erdos1108_erdos_1108_parts_i_R2.not_sq_dvd_factorial hq hqs hsq
    ((Nat.dvd_add_iff_right htail).mpr hall)

/-- The odd prime branch, with T the indices after 1!, s and N its endpoints.
The root is confined to one progression, even when s exceeds 2q.
The cap compares only three indices and can be applied before searching for a root.
The final short-interval condition in particular excludes s = 2q - 1. -/
def H2 : Prop :=
  Set.Finite {a : ℕ | ∃ (q u s N : ℕ) (T : Finset ℕ),
    q.Prime ∧ 3 ≤ q ∧ 0 < u ∧ 2 ≤ s ∧ s ∈ T ∧ N ∈ T ∧
    (∀ i ∈ T, s ≤ i ∧ i ≤ N) ∧ a = 1 + ∑ i ∈ T, i.factorial ∧
    (let F := (min s (2 * q - 1)).factorial
     a = (1 + F * u) ^ q ∧
     (∀ d : ℕ, d ∣ s.factorial → q.Coprime d.totient → d ∣ F * u) ∧
     (F + 1) ^ q < (N + 1).factorial) ∧
    (q ≤ s → s < 2 * q → ∃ t ∈ T, s < t ∧ t < 2 * q)}

/-- Extract one prime exponent. The case a=1 costs just a singleton. -/
theorem combine
    (hsq : Set.Finite {a : ℕ | a ∈ Erdos1108.FactorialSums ∧
      (∃ m : ℕ, m ^ 2 = a) ∧ ∃ S : Finset ℕ, (∀ n ∈ S, 0 < n) ∧
        1 ∈ S ∧ a = ∑ n ∈ S, n.factorial})
    (hodd : H2) : OMA.R_Erdos1108_erdos_1108_parts_i_R2.H1 := by
  refine Set.Finite.subset ((Set.finite_singleton (1 : ℕ)).union (hsq.union hodd)) ?_
  rintro a ⟨ha, b, k, hk, hpow, S, hpos, hone, hsum⟩
  by_cases ha1 : a = 1
  · exact Or.inl ha1
  right
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  obtain ⟨l, hl⟩ := hqk
  let m := b ^ l
  have hma : m ^ q = a := by
    rw [hl, Nat.mul_comm, pow_mul] at hpow
    exact hpow
  by_cases hqt : q = 2
  · left
    exact ⟨ha, ⟨m, hqt ▸ hma⟩, S, hpos, hone, hsum⟩
  right
  have h3 : 3 ≤ q := by have := hq.two_le; omega
  let T := S.erase 1
  have htotal : a = 1 + ∑ i ∈ T, i.factorial := by
    rw [hsum, ← Finset.sum_erase_add S (fun i => i.factorial) hone, Nat.factorial_one, Nat.add_comm]
  have hne : T.Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty, Finset.sum_empty, Nat.add_zero] at htotal
    exact ha1 htotal
  have hm : 1 < m := by
    by_contra h
    have hle : m ^ q ≤ 1 ^ q := Nat.pow_le_pow_left (Nat.le_of_not_gt h) q
    rw [hma, one_pow] at hle
    omega
  let s := T.min' hne
  let N := T.max' hne
  have hs : s ∈ T := T.min'_mem hne
  have hN : N ∈ T := T.max'_mem hne
  have hs2 : 2 ≤ s := by
    obtain ⟨hne1, hsS⟩ := Finset.mem_erase.mp hs
    have := hpos s hsS
    omega
  have hmin (i : ℕ) (hi : i ∈ T) : s ≤ i := T.min'_le i hi
  have hmax (i : ℕ) (hi : i ∈ T) : i ≤ N := T.le_max' i hi
  have hd : s.factorial ∣ m ^ q - 1 := by
    rw [hma, htotal, Nat.add_sub_cancel_left]
    exact Finset.dvd_sum fun i hi => Nat.factorial_dvd_factorial (hmin i hi)
  have extract (d : ℕ) (hds : d ∣ s.factorial) (hcop : q.Coprime d.totient) : d ∣ m - 1 :=
    pull_root hq.pos hm (hds.trans hd) hcop
  let r := min s (2 * q - 1)
  have hrs : r ≤ s := min_le_left _ _
  have hrq : r < 2 * q := by dsimp [r]; omega
  have hcop : q.Coprime r.factorial.totient :=
    factorial_cut hq h3 hrq fun hqr =>
      OMA.R_Erdos1108_erdos_1108_parts_i_R2.padicValNat_factorial_eq_one hq hqr hrq
  obtain ⟨u, hu⟩ := extract r.factorial (Nat.factorial_dvd_factorial hrs) hcop
  have hu0 : 0 < u := by
    by_contra h
    rw [show u = 0 by omega, mul_zero] at hu
    omega
  have hub : r.factorial + 1 ≤ m := by
    have hle : r.factorial ≤ r.factorial * u := Nat.le_mul_of_pos_right _ hu0
    omega
  have cap : a < (N + 1).factorial := by
    rw [hsum]
    apply factorial_cap hpos
    intro i hi
    by_cases h : i = 1
    · have := hmin N hN
      omega
    exact hmax i (Finset.mem_erase.mpr ⟨h, hi⟩)
  refine ⟨q, u, s, N, T, hq, h3, hu0, hs2, hs, hN, fun i hi => ⟨hmin i hi, hmax i hi⟩,
    htotal, ⟨?_, ?_, ?_⟩, ?_⟩
  · have he : m = 1 + r.factorial * u := by omega
    exact hma.symm.trans (congrArg (fun x : ℕ => x ^ q) he)
  · intro d hd' hc
    exact hu ▸ extract d hd' hc
  · exact lt_of_le_of_lt (Nat.pow_le_pow_left hub q) (hma ▸ cap : m ^ q < (N + 1).factorial)
  · intro hqs hsq'
    have hqr : q ≤ r := by dsimp [r]; omega
    have hdiv : q ∣ m - 1 := by
      rw [hu]
      exact dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos hqr) u
    exact rescued_digit hq hs hmin hqs hsq' hm hdiv (hma.trans htotal)

theorem main : H1 → H2 → OMA.R_Erdos1108_erdos_1108_parts_i_R2.H1 := by
  intro h₁ h₂
  exact combine (square_branch h₁) h₂

end OMA.R_Erdos1108_erdos_1108_parts_i_R2_H1_R1
