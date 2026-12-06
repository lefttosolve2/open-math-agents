import OMAReductions.R_oeis_a326042_R1

/-!
# Proof of Step `oeis-a326042.R1.H1`

Proves that `a n = n` for `1 ≤ n ≤ 5000` forces `n = 1`, where
`a n = A064989 (sigma 1 (A003961 n))`.
We establish multiplicativity of `a` on coprime positive integers, deduce that any
nontrivial fixed point must admit a prime-power factor `p ^ e` (`e ≥ 2`, `p ≤ 67`)
with `p ^ e ≤ a (p ^ e)`, and eliminate all 42 candidate prime powers via upper bounds,
large prime divisors of `sigma (q ^ e)`, and case analysis of the 6 small survivors.
-/

namespace OMA.P_oeis_a326042_R1_H1

open OMA.S_oeis_a326042 OMA.R_oeis_a326042_R1

private noncomputable def nextP (p : ℕ) : ℕ :=
  Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)

private noncomputable def prevP (p : ℕ) : ℕ :=
  Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)

private lemma infinite_prime : (Set.ofPred Nat.Prime).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, Set.mem_ofPred_eq.mpr hp, by omega⟩

private lemma nextP_prime (p : ℕ) : (nextP p).Prime :=
  Nat.prime_nth_prime _

private lemma prevP_prime (p : ℕ) : (prevP p).Prime :=
  Nat.prime_nth_prime _

private lemma nextP_gt {p : ℕ} (hp : p.Prime) : p < nextP p := by
  unfold nextP
  conv_lhs => rw [← Nat.nth_count hp]
  exact Nat.nth_strictMono infinite_prime (Nat.lt_succ_self _)

private lemma nextP_le_of_prime_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    nextP p ≤ q := by
  unfold nextP
  have hsucc : Nat.count Nat.Prime p + 1 = Nat.count Nat.Prime (p + 1) := by
    rw [Nat.count_succ, if_pos hp]
  have hc : Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime q := by
    rw [hsucc]
    exact Nat.count_monotone Nat.Prime hpq
  calc
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
      Nat.nth_monotone infinite_prime hc
    _ = q := Nat.nth_count hq

private lemma nextP_lt_two_mul {p : ℕ} (hp : p.Prime) : nextP p < 2 * p := by
  obtain ⟨q, hq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hle : nextP p ≤ 2 * p := le_trans (nextP_le_of_prime_gt hp hq hpq) hq2
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hnp : (nextP p).Prime := nextP_prime p
  rw [heq] at hnp
  rcases hnp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 p) with h2 | h2
  · omega
  · have := hp.two_le
    omega

private lemma nextP_injective {p₁ p₂ : ℕ} (h1 : p₁.Prime) (h2 : p₂.Prime)
    (heq : nextP p₁ = nextP p₂) : p₁ = p₂ := by
  unfold nextP at heq
  have hinj := (Nat.nth_strictMono infinite_prime).injective heq
  have hcnt : Nat.count Nat.Prime p₁ = Nat.count Nat.Prime p₂ := by omega
  rw [← Nat.nth_count h1, ← Nat.nth_count h2, hcnt]

private lemma count_nth_prime (k : ℕ) : Nat.count Nat.Prime (Nat.nth Nat.Prime k) = k :=
  (Nat.nth_strictMono infinite_prime).injective (Nat.nth_count (Nat.prime_nth_prime k))

private lemma count_pos_of_gt_two {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    0 < Nat.count Nat.Prime r := by
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    omega
  have hc2 : Nat.count Nat.Prime 3 = 1 := by decide
  have hmono := Nat.count_monotone Nat.Prime hr3
  omega

private lemma nextP_prevP {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : nextP (prevP r) = r := by
  unfold nextP prevP
  rw [count_nth_prime]
  have hpos : 0 < Nat.count Nat.Prime r := count_pos_of_gt_two hr hr2
  rw [Nat.sub_add_cancel hpos, Nat.nth_count hr]

private lemma prevP_lt {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : prevP r < r := by
  have h := nextP_gt (prevP_prime r)
  rwa [nextP_prevP hr hr2] at h

private lemma lt_two_mul_prevP {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) : r < 2 * prevP r := by
  have h := nextP_lt_two_mul (prevP_prime r)
  rwa [nextP_prevP hr hr2] at h

private lemma prevP_le_sub_two {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) : prevP r ≤ r - 2 := by
  have hr2 : r ≠ 2 := by omega
  have hlt : prevP r < r := prevP_lt hr hr2
  have hp : (prevP r).Prime := prevP_prime r
  by_cases hp2 : prevP r = 2
  · omega
  · have hrodd : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
    have hpod : prevP r % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega

private lemma nextP_prevP_of_between {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hno : ∀ k, p < k → k < q → ¬ k.Prime) : nextP p = q ∧ prevP q = p := by
  have hnext : nextP p = q := by
    refine le_antisymm (nextP_le_of_prime_gt hp hq hlt) ?_
    by_contra hlt'
    push Not at hlt'
    exact hno (nextP p) (nextP_gt hp) hlt' (nextP_prime p)
  have hq2 : q ≠ 2 := by
    have := hp.two_le
    omega
  have hprev : prevP q = p := by
    refine nextP_injective (prevP_prime q) hp ?_
    rw [nextP_prevP hq hq2, hnext]
  exact ⟨hnext, hprev⟩

private lemma pair_2_3 : nextP 2 = 3 ∧ prevP 3 = 2 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by omega)
private lemma pair_3_5 : nextP 3 = 5 ∧ prevP 5 = 3 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k; decide)
private lemma pair_5_7 : nextP 5 = 7 ∧ prevP 7 = 5 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k; decide)
private lemma pair_7_11 : nextP 7 = 11 ∧ prevP 11 = 7 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide)
private lemma pair_11_13 : nextP 11 = 13 ∧ prevP 13 = 11 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k; decide)
private lemma pair_13_17 : nextP 13 = 17 ∧ prevP 17 = 13 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide)
private lemma pair_17_19 : nextP 17 = 19 ∧ prevP 19 = 17 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k; decide)
private lemma pair_19_23 : nextP 19 = 23 ∧ prevP 23 = 19 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide)
private lemma pair_23_29 : nextP 23 = 29 ∧ prevP 29 = 23 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide)
private lemma pair_29_31 : nextP 29 = 31 ∧ prevP 31 = 29 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k; decide)
private lemma pair_31_37 : nextP 31 = 37 ∧ prevP 37 = 31 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide)
private lemma pair_37_41 : nextP 37 = 41 ∧ prevP 41 = 37 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide)
private lemma pair_41_43 : nextP 41 = 43 ∧ prevP 43 = 41 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k; decide)
private lemma pair_43_47 : nextP 43 = 47 ∧ prevP 47 = 43 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide)
private lemma pair_47_53 : nextP 47 = 53 ∧ prevP 53 = 47 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide)
private lemma pair_53_59 : nextP 53 = 59 ∧ prevP 59 = 53 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide)
private lemma pair_59_61 : nextP 59 = 61 ∧ prevP 61 = 59 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k; decide)
private lemma pair_61_67 : nextP 61 = 67 ∧ prevP 67 = 61 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide)
private lemma pair_67_71 : nextP 67 = 71 ∧ prevP 71 = 67 :=
  nextP_prevP_of_between (by decide) (by decide) (by decide) (fun k h1 h2 => by interval_cases k <;> decide)

private lemma A003961_one : A003961 1 = 1 := by
  simp [A003961]

private lemma A003961_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    A003961 (x * y) = A003961 x * A003961 y := by
  unfold A003961
  rw [Nat.factorization_mul hx hy, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private lemma A003961_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    A003961 (p ^ e) = nextP p ^ e := by
  unfold A003961 nextP
  rw [hp.factorization_pow]
  simp [Finsupp.prod_single_index]

private lemma A003961_ne_zero (n : ℕ) : A003961 n ≠ 0 := by
  unfold A003961 Finsupp.prod
  refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
  exact pow_ne_zero _ (Nat.prime_nth_prime _).ne_zero

private lemma A003961_eq_prod (n : ℕ) :
    A003961 n = ∏ p ∈ n.primeFactors, nextP p ^ n.factorization p := by
  unfold A003961 Finsupp.prod nextP
  rw [Nat.support_factorization]

private lemma A003961_coprime {x y : ℕ} (hxy : x.Coprime y) :
    (A003961 x).Coprime (A003961 y) := by
  by_contra hnc
  set g := (A003961 x).gcd (A003961 y)
  have hg1 : g ≠ 1 := hnc
  have hg0 : g ≠ 0 := by
    intro h0
    have := Nat.gcd_eq_zero_iff.mp h0
    exact A003961_ne_zero x this.1
  set q := g.minFac
  have hq : q.Prime := Nat.minFac_prime hg1
  have hqdvd : q ∣ g := Nat.minFac_dvd g
  have hqx : q ∣ A003961 x := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
  have hqy : q ∣ A003961 y := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
  rw [A003961_eq_prod] at hqx hqy
  obtain ⟨px, hpx, hqpx⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqx
  obtain ⟨py, hpy, hqpy⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqy
  have hx_eq : q = nextP px := by
    have hd : q ∣ nextP px := hq.prime.dvd_of_dvd_pow hqpx
    rcases (nextP_prime px).eq_one_or_self_of_dvd q hd with h1 | h2
    · exact False.elim (hq.ne_one h1)
    · exact h2
  have hy_eq : q = nextP py := by
    have hd : q ∣ nextP py := hq.prime.dvd_of_dvd_pow hqpy
    rcases (nextP_prime py).eq_one_or_self_of_dvd q hd with h1 | h2
    · exact False.elim (hq.ne_one h1)
    · exact h2
  have hpxy : px = py := nextP_injective (Nat.prime_of_mem_primeFactors hpx)
    (Nat.prime_of_mem_primeFactors hpy) (hx_eq.symm.trans hy_eq)
  subst hpxy
  have hd1 : px ∣ x := Nat.dvd_of_mem_primeFactors hpx
  have hd2 : px ∣ y := Nat.dvd_of_mem_primeFactors hpy
  exact (Nat.prime_of_mem_primeFactors hpx).not_dvd_one (hxy ▸ Nat.dvd_gcd hd1 hd2)

private lemma A064989_one : A064989 1 = 1 := by
  simp [A064989]

private lemma A064989_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    A064989 (x * y) = A064989 x * A064989 y := by
  unfold A064989
  rw [Nat.factorization_mul hx hy, Finsupp.prod_add_index']
  · intro p
    split_ifs <;> simp
  · intro p e₁ e₂
    split_ifs <;> simp [pow_add]

private lemma A064989_prime_pow {r : ℕ} (hr : r.Prime) (e : ℕ) :
    A064989 (r ^ e) = if r = 2 then 1 else prevP r ^ e := by
  unfold A064989 prevP
  rw [hr.factorization_pow]
  simp [Finsupp.prod_single_index]

private lemma A064989_two : A064989 2 = 1 := by
  simpa using A064989_prime_pow Nat.prime_two 1

private lemma A064989_ne_zero (m : ℕ) : A064989 m ≠ 0 := by
  unfold A064989 Finsupp.prod
  refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
  dsimp only
  split_ifs
  · exact one_ne_zero
  · exact pow_ne_zero _ (Nat.prime_nth_prime _).ne_zero

private lemma A064989_dvd_of_dvd {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) :
    A064989 a ∣ A064989 b := by
  rcases hdvd with ⟨k, rfl⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hk : k ≠ 0 := right_ne_zero_of_mul hb
  rw [A064989_mul ha hk]
  exact dvd_mul_right _ _

private lemma prevP_dvd_A064989 {m r : ℕ} (hm : m ≠ 0) (hr : r.Prime) (hr2 : r ≠ 2)
    (hdvd : r ∣ m) : prevP r ∣ A064989 m := by
  have h1 : A064989 r = prevP r := by
    simpa [hr2] using A064989_prime_pow hr 1
  rw [← h1]
  exact A064989_dvd_of_dvd hm hdvd

private lemma A064989_lt_self {m : ℕ} (hm : 2 ≤ m) : A064989 m < m := by
  have hm0 : m ≠ 0 := by omega
  have hlhs : A064989 m = ∏ r ∈ m.primeFactors,
      if r = 2 then 1 else prevP r ^ m.factorization r := by
    unfold A064989 Finsupp.prod prevP
    rw [Nat.support_factorization]
  have hrhs : m = ∏ r ∈ m.primeFactors, r ^ m.factorization r := by
    have := Nat.prod_factorization_pow_eq_self hm0
    unfold Finsupp.prod at this
    rw [Nat.support_factorization] at this
    exact this.symm
  rw [hlhs]
  conv_rhs => rw [hrhs]
  refine Finset.prod_lt_prod_of_nonempty ?_ ?_
    ⟨m.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩⟩
  · intro r _
    split_ifs
    · exact Nat.one_pos
    · exact pow_pos (prevP_prime r).pos _
  · intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have he : m.factorization r ≠ 0 :=
      (hrp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hr)).ne'
    split_ifs with hr2
    · subst hr2
      exact Nat.one_lt_pow he (by omega)
    · exact Nat.pow_lt_pow_left (prevP_lt hrp hr2) he

private lemma A064989_prime_le_sub_two {r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) :
    A064989 r ≤ r - 2 := by
  have hr2 : r ≠ 2 := by omega
  have h1 : A064989 r = prevP r := by simpa [hr2] using A064989_prime_pow hr 1
  rw [h1]
  exact prevP_le_sub_two hr hr5

private lemma a_one : a 1 = 1 := by
  simp [a, A003961_one, A064989_one]

private lemma a_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x.Coprime y) :
    a (x * y) = a x * a y := by
  unfold a
  rw [A003961_mul hx hy]
  have hcop : (A003961 x).Coprime (A003961 y) := A003961_coprime hxy
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsigma_ne : ∀ z : ℕ, z ≠ 0 → ArithmeticFunction.sigma 1 z ≠ 0 := by
    intro z hz
    have hmem : z ∈ z.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hz⟩
    have hle : z ≤ ArithmeticFunction.sigma 1 z := by
      rw [ArithmeticFunction.sigma_apply]
      simpa using Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hmem
    have hzpos : 0 < z := Nat.pos_of_ne_zero hz
    omega
  exact A064989_mul (hsigma_ne _ (A003961_ne_zero x)) (hsigma_ne _ (A003961_ne_zero y))

private lemma a_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a (p ^ e) = A064989 (∑ i ∈ Finset.range (e + 1), nextP p ^ i) := by
  unfold a
  rw [A003961_prime_pow hp e]
  rw [ArithmeticFunction.sigma_apply_prime_pow (nextP_prime p)]
  simp only [mul_one]

private lemma prod_primeFactors_apply_a (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (e : ℕ → ℕ) :
    (0 < ∏ p ∈ s, p ^ e p) ∧
    (∀ q : ℕ, q.Prime → q ∣ ∏ p ∈ s, p ^ e p → q ∈ s) ∧
    a (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, a (p ^ e p) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by simp, fun q hq hdvd => by simp at hdvd; exact False.elim (hq.ne_one hdvd), by simp [a_one]⟩
  | @insert p s hps ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    obtain ⟨hpos, hdvd_mem, ha_prod⟩ := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
    rw [Finset.prod_insert hps]
    have hcop : (p ^ e p).Coprime (∏ r ∈ s, r ^ e r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hrp : r.Prime := hs r (Finset.mem_insert_of_mem hr)
      have hne : p ≠ r := fun heq => hps (heq ▸ hr)
      exact (hp.coprime_iff_not_dvd.mpr fun h =>
        hne ((Nat.Prime.dvd_iff_eq hrp hp.ne_one).mp h).symm).pow _ _
    refine ⟨mul_pos (pow_pos hp.pos _) hpos, ?_, ?_⟩
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with h1 | h2
      · have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
        rcases hp.eq_one_or_self_of_dvd q hqp with hq1 | hqp_eq
        · exact False.elim (hq.ne_one hq1)
        · rw [hqp_eq]
          exact Finset.mem_insert_self p s
      · exact Finset.mem_insert_of_mem (hdvd_mem q hq h2)
    · rw [Finset.prod_insert hps, a_mul (pow_ne_zero _ hp.ne_zero) hpos.ne' hcop, ha_prod]

private lemma a_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    a n = ∏ p ∈ n.primeFactors, a (p ^ n.factorization p) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    unfold Finsupp.prod at this
    rw [Nat.support_factorization] at this
    exact this
  have hres := prod_primeFactors_apply_a n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun p => n.factorization p)
  rw [hprod] at hres
  exact hres.2.2

private lemma a_prime_pow_dvd_a {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    a (p ^ n.factorization p) ∣ a n := by
  rw [a_eq_prod_primeFactors hn]
  exact Finset.dvd_prod_of_mem _ hp

private lemma a_prime_lt {p : ℕ} (hp : p.Prime) : a p < p := by
  have h1 : a p = A064989 (1 + nextP p) := by
    simpa [Finset.sum_range_succ] using a_prime_pow hp 1
  have hq : (nextP p).Prime := nextP_prime p
  have hqp : 3 ≤ nextP p := by
    have := hp.two_le
    have := nextP_gt hp
    omega
  have hq2 : nextP p ≠ 2 := by omega
  have hodd : (nextP p) % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have hdvd2 : 2 ∣ 1 + nextP p := by omega
  rcases hdvd2 with ⟨t, ht⟩
  have ht2 : 2 ≤ t := by omega
  have htp : t ≤ p := by
    have := nextP_lt_two_mul hp
    omega
  rw [h1, ht, A064989_mul (by omega) (by omega), A064989_two, one_mul]
  exact lt_of_lt_of_le (A064989_lt_self ht2) htp

private lemma a_ne_zero (m : ℕ) : a m ≠ 0 := A064989_ne_zero _

private lemma exists_ge_of_a_eq_self {n : ℕ} (hn : 2 ≤ n) (ha : a n = n) :
    ∃ p ∈ n.primeFactors, p ^ n.factorization p ≤ a (p ^ n.factorization p) := by
  by_contra hlt
  push Not at hlt
  have hn0 : n ≠ 0 := by omega
  have hprod_lt : ∏ p ∈ n.primeFactors, a (p ^ n.factorization p) <
      ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    refine Finset.prod_lt_prod_of_nonempty ?_ hlt
      ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩⟩
    intro p _
    exact Nat.pos_of_ne_zero (a_ne_zero _)
  have hprod_n : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn0
    unfold Finsupp.prod at this
    rw [Nat.support_factorization] at this
    exact this
  rw [← a_eq_prod_primeFactors hn0, hprod_n, ha] at hprod_lt
  exact lt_irrefl n hprod_lt

private lemma sigma_prime_pow_not_dvd {q : ℕ} (hq : q.Prime) (e : ℕ) :
    ¬ (q ∣ ∑ i ∈ Finset.range (e + 1), q ^ i) := by
  have hsplit : ∑ i ∈ Finset.range (e + 1), q ^ i = 1 + q * ∑ i ∈ Finset.range e, q ^ i := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
  rw [hsplit]
  intro hd
  have hq1 : q ∣ 1 := (Nat.dvd_add_left (dvd_mul_right q _)).mp hd
  exact hq.ne_one (Nat.eq_one_of_dvd_one hq1)

private def noDivBelow (M d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => if M % d == 0 then false else noDivBelow M (d + 1) fuel

private lemma noDivBelow_spec (M d fuel : ℕ) (h : noDivBelow M d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → ¬ (k ∣ M) := by
  induction fuel generalizing d with
  | zero =>
    intro k hk1 hk2
    omega
  | succ fuel ih =>
    simp only [noDivBelow] at h
    by_cases hmod : M % d == 0
    · simp [hmod] at h
    · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
      intro k hk1 hk2
      rcases eq_or_lt_of_le hk1 with rfl | hklt
      · intro hd
        exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
      · exact ih (d + 1) h k (by omega) (by omega)

private lemma no_pp_of_big_factor {n p e M B : ℕ}
    (hn1 : 1 ≤ n) (hn5 : n ≤ 5000) (ha : a n = n)
    (hp : p ∈ n.primeFactors) (he : n.factorization p = e)
    (hM2 : 2 ≤ M) (hM_odd : ¬ 2 ∣ M) (hM_dvd : M ∣ ∑ i ∈ Finset.range (e + 1), nextP p ^ i)
    (hB2 : 2 ≤ B) (hbig : 10000 ≤ p ^ e * B) (hno : noDivBelow M 2 (B - 2) = true) : False := by
  set r := M.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrM : r ∣ M := Nat.minFac_dvd M
  have hr2 : r ≠ 2 := by
    intro h2
    rw [h2] at hrM
    exact hM_odd hrM
  have hr_ge : B ≤ r := by
    by_contra hlt
    push Not at hlt
    exact noDivBelow_spec M 2 (B - 2) hno r hr.two_le (by omega) hrM
  have hr_sig : r ∣ ∑ i ∈ Finset.range (e + 1), nextP p ^ i := dvd_trans hrM hM_dvd
  have hsig_ne : ∑ i ∈ Finset.range (e + 1), nextP p ^ i ≠ 0 := by
    have h0 : 1 ≤ ∑ i ∈ Finset.range (e + 1), nextP p ^ i := by
      have : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (Nat.succ_pos e)
      exact le_trans (by simp) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) this)
    omega
  have hprev_dvd_pp : prevP r ∣ a (p ^ e) := by
    rw [a_prime_pow (Nat.prime_of_mem_primeFactors hp) e]
    exact prevP_dvd_A064989 hsig_ne hr hr2 hr_sig
  have hprev_dvd_n : prevP r ∣ n := by
    rw [← ha]
    have h1 := a_prime_pow_dvd_a (by omega : n ≠ 0) hp
    rw [he] at h1
    exact dvd_trans hprev_dvd_pp h1
  have hprev_ne_p : prevP r ≠ p := by
    intro heq
    have hnext_r : nextP (prevP r) = r := nextP_prevP hr hr2
    rw [heq] at hnext_r
    rw [← hnext_r] at hr_sig
    exact sigma_prime_pow_not_dvd (nextP_prime p) e hr_sig
  have hcop : (p ^ e).Coprime (prevP r) := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hprp := prevP_prime r
    exact (hpp.coprime_iff_not_dvd.mpr fun hd =>
      hprev_ne_p (hprp.eq_one_or_self_of_dvd p hd |>.resolve_left hpp.ne_one).symm).pow_left e
  have hpe_dvd : p ^ e ∣ n := by
    rw [← he]
    exact Nat.ordProj_dvd n p
  have hmul_dvd : p ^ e * prevP r ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpe_dvd hprev_dvd_n
  have hmul_le : p ^ e * prevP r ≤ 5000 := le_trans (Nat.le_of_dvd (by omega) hmul_dvd) hn5
  have h2mul : r < 2 * prevP r := lt_two_mul_prevP hr hr2
  have hle_two : B ≤ 2 * prevP r := le_trans hr_ge h2mul.le
  nlinarith

private lemma no_pp_of_prevP_gt {n p e r s : ℕ}
    (hn1 : 1 ≤ n) (hn5 : n ≤ 5000) (ha : a n = n)
    (hp : p ∈ n.primeFactors) (he : n.factorization p = e)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr_dvd : r ∣ ∑ i ∈ Finset.range (e + 1), nextP p ^ i)
    (hs : prevP r = s) (hne : s ≠ p) (hbig : 5000 < p ^ e * s) : False := by
  have hsig_ne : ∑ i ∈ Finset.range (e + 1), nextP p ^ i ≠ 0 := by
    have h0 : 1 ≤ ∑ i ∈ Finset.range (e + 1), nextP p ^ i := by
      have : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (Nat.succ_pos e)
      exact le_trans (by simp) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) this)
    omega
  have hs_dvd_pp : s ∣ a (p ^ e) := by
    rw [a_prime_pow (Nat.prime_of_mem_primeFactors hp) e, ← hs]
    exact prevP_dvd_A064989 hsig_ne hr hr2 hr_dvd
  have hs_dvd_n : s ∣ n := by
    rw [← ha]
    have h1 := a_prime_pow_dvd_a (by omega : n ≠ 0) hp
    rw [he] at h1
    exact dvd_trans hs_dvd_pp h1
  have hcop : (p ^ e).Coprime s := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hsp : s.Prime := hs ▸ prevP_prime r
    exact (hpp.coprime_iff_not_dvd.mpr fun hd =>
      hne (hsp.eq_one_or_self_of_dvd p hd |>.resolve_left hpp.ne_one).symm).pow_left e
  have hpe_dvd : p ^ e ∣ n := by
    rw [← he]
    exact Nat.ordProj_dvd n p
  have hmul_dvd : p ^ e * s ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpe_dvd hs_dvd_n
  have hmul_le : p ^ e * s ≤ 5000 := le_trans (Nat.le_of_dvd (by omega) hmul_dvd) hn5
  omega

private lemma a_2 : a 2 = 1 := by
  have h : a (2 ^ 1) = A064989 (∑ i ∈ Finset.range 2, nextP 2 ^ i) := a_prime_pow (by decide) 1
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pair_2_3.1] at h
  rw [h, show 1 + 3 = 2 ^ 2 by norm_num, A064989_prime_pow Nat.prime_two 2]
  simp

private lemma a_3 : a 3 = 2 := by
  have h : a (3 ^ 1) = A064989 (∑ i ∈ Finset.range 2, nextP 3 ^ i) := a_prime_pow (by decide) 1
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pair_3_5.1] at h
  rw [h, show 1 + 5 = 2 * 3 by norm_num, A064989_mul (by omega) (by omega), A064989_two, one_mul]
  simpa [pair_2_3.2] using A064989_prime_pow (by decide : Nat.Prime 3) 1

private lemma a_4 : a 4 = 11 := by
  have h : a (2 ^ 2) = A064989 (1 + 3 + 9) := by
    rw [a_prime_pow (by decide) 2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, pair_2_3.1]
    ring_nf
  rw [show (2 ^ 2 : ℕ) = 4 by norm_num] at h
  rw [h, show (1 + 3 + 9 : ℕ) = 13 ^ 1 by norm_num]
  simpa [pair_11_13.2] using A064989_prime_pow (by decide : Nat.Prime 13) 1

private lemma a_5 : a 5 = 1 := by
  have h : a (5 ^ 1) = A064989 (∑ i ∈ Finset.range 2, nextP 5 ^ i) := a_prime_pow (by decide) 1
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pair_5_7.1] at h
  rw [h, show 1 + 7 = 2 ^ 3 by norm_num, A064989_prime_pow Nat.prime_two 3]
  simp

private lemma a_8 : a 8 = 3 := by
  have h : a (2 ^ 3) = A064989 (∑ i ∈ Finset.range 4, nextP 2 ^ i) := a_prime_pow (by decide) 3
  rw [show (2 ^ 3 : ℕ) = 8 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, pair_2_3.1] at h
  rw [h, show 3 ^ 0 + 3 ^ 1 + 3 ^ 2 + 3 ^ 3 = 2 ^ 3 * 5 by norm_num,
    A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 3]
  simp only [↓reduceIte, one_mul]
  simpa [pair_3_5.2] using A064989_prime_pow (by decide : Nat.Prime 5) 1

private lemma a_9 : a 9 = 29 := by
  have h : a (3 ^ 2) = A064989 (∑ i ∈ Finset.range 3, nextP 3 ^ i) := a_prime_pow (by decide) 2
  rw [show (3 ^ 2 : ℕ) = 9 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pair_3_5.1] at h
  rw [h, show 5 ^ 0 + 5 ^ 1 + 5 ^ 2 = 31 ^ 1 by norm_num]
  simpa [pair_29_31.2] using A064989_prime_pow (by decide : Nat.Prime 31) 1

private lemma a_11 : a 11 = 5 := by
  have h : a (11 ^ 1) = A064989 (∑ i ∈ Finset.range 2, nextP 11 ^ i) := a_prime_pow (by decide) 1
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pair_11_13.1] at h
  rw [h, show 1 + 13 = 2 * 7 by norm_num, A064989_mul (by omega) (by omega), A064989_two, one_mul]
  simpa [pair_5_7.2] using A064989_prime_pow (by decide : Nat.Prime 7) 1

private lemma a_16 : a 16 = 49 := by
  have h : a (2 ^ 4) = A064989 (∑ i ∈ Finset.range 5, nextP 2 ^ i) := a_prime_pow (by decide) 4
  rw [show (2 ^ 4 : ℕ) = 16 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pair_2_3.1] at h
  rw [h, show 3 ^ 0 + 3 ^ 1 + 3 ^ 2 + 3 ^ 3 + 3 ^ 4 = 11 ^ 2 by norm_num]
  simpa [pair_7_11.2] using A064989_prime_pow (by decide : Nat.Prime 11) 2

private lemma a_17 : a 17 = 3 := by
  have h : a (17 ^ 1) = A064989 (∑ i ∈ Finset.range 2, nextP 17 ^ i) := a_prime_pow (by decide) 1
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pair_17_19.1] at h
  rw [h, show 1 + 19 = 2 ^ 2 * 5 by norm_num,
    A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 2]
  simp only [↓reduceIte, one_mul]
  simpa [pair_3_5.2] using A064989_prime_pow (by decide : Nat.Prime 5) 1

private lemma a_25 : a 25 = 34 := by
  have h : a (5 ^ 2) = A064989 (∑ i ∈ Finset.range 3, nextP 5 ^ i) := a_prime_pow (by decide) 2
  rw [show (5 ^ 2 : ℕ) = 25 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pair_5_7.1] at h
  rw [h, show 7 ^ 0 + 7 ^ 1 + 7 ^ 2 = 3 * 19 by norm_num,
    A064989_mul (by omega) (by omega)]
  have h3 : A064989 3 = 2 := by
    simpa [pair_2_3.2] using A064989_prime_pow (by decide : Nat.Prime 3) 1
  have h19 : A064989 19 = 17 := by
    simpa [pair_17_19.2] using A064989_prime_pow (by decide : Nat.Prime 19) 1
  rw [h3, h19]

private lemma a_29 : a 29 = 1 := by
  have h : a (29 ^ 1) = A064989 (∑ i ∈ Finset.range 2, nextP 29 ^ i) := a_prime_pow (by decide) 1
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pair_29_31.1] at h
  rw [h, show 1 + 31 = 2 ^ 5 by norm_num, A064989_prime_pow Nat.prime_two 5]
  simp

private lemma a_32 : a 32 = 55 := by
  have h : a (2 ^ 5) = A064989 (∑ i ∈ Finset.range 6, nextP 2 ^ i) := a_prime_pow (by decide) 5
  rw [show (2 ^ 5 : ℕ) = 32 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pair_2_3.1] at h
  rw [h, show 3 ^ 0 + 3 ^ 1 + 3 ^ 2 + 3 ^ 3 + 3 ^ 4 + 3 ^ 5 = 2 ^ 2 * (7 * 13) by norm_num,
    A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 2,
    A064989_mul (by omega) (by omega)]
  simp only [↓reduceIte, one_mul]
  have h7 : A064989 7 = 5 := by
    simpa [pair_5_7.2] using A064989_prime_pow (by decide : Nat.Prime 7) 1
  have h13 : A064989 13 = 11 := by
    simpa [pair_11_13.2] using A064989_prime_pow (by decide : Nat.Prime 13) 1
  rw [h7, h13]

private lemma a_49 : a 49 = 85 := by
  have h : a (7 ^ 2) = A064989 (∑ i ∈ Finset.range 3, nextP 7 ^ i) := a_prime_pow (by decide) 2
  rw [show (7 ^ 2 : ℕ) = 49 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pair_7_11.1] at h
  rw [h, show 11 ^ 0 + 11 ^ 1 + 11 ^ 2 = 7 * 19 by norm_num,
    A064989_mul (by omega) (by omega)]
  have h7 : A064989 7 = 5 := by
    simpa [pair_5_7.2] using A064989_prime_pow (by decide : Nat.Prime 7) 1
  have h19 : A064989 19 = 17 := by
    simpa [pair_17_19.2] using A064989_prime_pow (by decide : Nat.Prime 19) 1
  rw [h7, h19]

private lemma factorization_eq_of_dvd_not_dvd {n p e : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hd1 : p ^ e ∣ n) (hd2 : ¬ p ^ (e + 1) ∣ n) : n.factorization p = e := by
  have hle : e ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hd1
  have hgt : ¬ e + 1 ≤ n.factorization p := fun h => hd2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

private lemma no_7_sq {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5000) (ha : a n = n)
    (hp : 7 ∈ n.primeFactors) (he : n.factorization 7 = 2) : False := by
  have h49 : 49 ∣ n := by
    have := Nat.ordProj_dvd n 7
    rwa [he, show (7 ^ 2 : ℕ) = 49 by norm_num] at this
  have h85 : 85 ∣ n := by
    rw [← ha]
    have h1 := a_prime_pow_dvd_a (by omega : n ≠ 0) hp
    rwa [he, show (7 ^ 2 : ℕ) = 49 by norm_num, a_49] at h1
  have h4165 : 4165 ∣ n :=
    (show Nat.Coprime 49 85 by decide).mul_dvd_of_dvd_of_dvd h49 h85
  rcases h4165 with ⟨k, hk⟩
  have hk1 : k = 1 := by
    have : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · omega
      · exact hpos
    omega
  subst hk1
  rw [mul_one] at hk
  subst hk
  have ha_val : a 4165 = 255 := by
    rw [show (4165 : ℕ) = 5 * (49 * 17) by norm_num]
    rw [a_mul (by omega) (by omega) (by decide),
      a_mul (by omega) (by omega) (by decide), a_5, a_49, a_17]
  omega

private lemma no_2_pow4 {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5000) (ha : a n = n)
    (hp : 2 ∈ n.primeFactors) (he : n.factorization 2 = 4) : False := by
  have h16 : 16 ∣ n := by
    have := Nat.ordProj_dvd n 2
    rwa [he, show (2 ^ 4 : ℕ) = 16 by norm_num] at this
  have h49 : 49 ∣ n := by
    rw [← ha]
    have h1 := a_prime_pow_dvd_a (by omega : n ≠ 0) hp
    rwa [he, show (2 ^ 4 : ℕ) = 16 by norm_num, a_16] at h1
  have h784 : 784 ∣ n :=
    (show Nat.Coprime 16 49 by decide).mul_dvd_of_dvd_of_dvd h16 h49
  have h7_mem : 7 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans (by decide : 7 ∣ 784) h784, by omega⟩
  have h343_ndvd : ¬ 7 ^ 3 ∣ n := by
    intro h343
    have hbig : 16 * 343 ∣ n := (show Nat.Coprime 16 (7 ^ 3) by decide).mul_dvd_of_dvd_of_dvd h16 h343
    have := Nat.le_of_dvd (by omega) hbig
    omega
  have he7 : n.factorization 7 = 2 :=
    factorization_eq_of_dvd_not_dvd (by omega) (by decide)
      (dvd_trans (by decide : 7 ^ 2 ∣ 784) h784) h343_ndvd
  exact no_7_sq hn1 hn5 ha h7_mem he7

private lemma no_2_pow5 {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5000) (ha : a n = n)
    (hp : 2 ∈ n.primeFactors) (he : n.factorization 2 = 5) : False := by
  have h32 : 32 ∣ n := by
    have := Nat.ordProj_dvd n 2
    rwa [he, show (2 ^ 5 : ℕ) = 32 by norm_num] at this
  have h55 : 55 ∣ n := by
    rw [← ha]
    have h1 := a_prime_pow_dvd_a (by omega : n ≠ 0) hp
    rwa [he, show (2 ^ 5 : ℕ) = 32 by norm_num, a_32] at h1
  have h1760 : 1760 ∣ n :=
    (show Nat.Coprime 32 55 by decide).mul_dvd_of_dvd_of_dvd h32 h55
  rcases h1760 with ⟨k, rfl⟩
  have hk_ne2 : k ≠ 2 := by
    intro hk2
    subst hk2
    have h64 : 2 ^ 6 ∣ 1760 * 2 := by norm_num
    have hle := ((Nat.prime_two).pow_dvd_iff_le_factorization (by omega)).mp h64
    omega
  have hk1 : k = 1 := by
    have : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · omega
      · exact hpos
    omega
  subst hk1
  rw [mul_one] at ha
  have ha_val : a 1760 = 275 := by
    rw [show (1760 : ℕ) = 32 * (5 * 11) by norm_num]
    rw [a_mul (by omega) (by omega) (by decide),
      a_mul (by omega) (by omega) (by decide), a_32, a_5, a_11]
  omega

private lemma no_5_sq {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5000) (ha : a n = n)
    (hp : 5 ∈ n.primeFactors) (he : n.factorization 5 = 2) : False := by
  have h25 : 25 ∣ n := by
    have := Nat.ordProj_dvd n 5
    rwa [he, show (5 ^ 2 : ℕ) = 25 by norm_num] at this
  have h34 : 34 ∣ n := by
    rw [← ha]
    have h1 := a_prime_pow_dvd_a (by omega : n ≠ 0) hp
    rwa [he, show (5 ^ 2 : ℕ) = 25 by norm_num, a_25] at h1
  have h850 : 850 ∣ n :=
    (show Nat.Coprime 25 34 by decide).mul_dvd_of_dvd_of_dvd h25 h34
  have h17_mem : 17 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans (by decide : 17 ∣ 850) h850, by omega⟩
  have h289_ndvd : ¬ 17 ^ 2 ∣ n := by
    intro h289
    have hbig : 25 * 289 ∣ n := (show Nat.Coprime 25 (17 ^ 2) by decide).mul_dvd_of_dvd_of_dvd h25 h289
    have := Nat.le_of_dvd (by omega) hbig
    omega
  have he17 : n.factorization 17 = 1 :=
    factorization_eq_of_dvd_not_dvd (by omega) (by decide)
      (dvd_trans (by decide : 17 ∣ 850) h850) h289_ndvd
  have h3 : 3 ∣ n := by
    rw [← ha]
    have h1 := a_prime_pow_dvd_a (by omega : n ≠ 0) h17_mem
    rwa [he17, pow_one, a_17] at h1
  have h2550 : 2550 ∣ n :=
    (show Nat.Coprime 850 3 by decide).mul_dvd_of_dvd_of_dvd h850 h3
  rcases h2550 with ⟨k, rfl⟩
  have hk1 : k = 1 := by
    have : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · omega
      · exact hpos
    omega
  subst hk1
  rw [mul_one] at ha
  have ha_val : a 2550 = 204 := by
    rw [show (2550 : ℕ) = 2 * (3 * (25 * 17)) by norm_num]
    rw [a_mul (by omega) (by omega) (by decide),
      a_mul (by omega) (by omega) (by decide),
      a_mul (by omega) (by omega) (by decide),
      a_2, a_3, a_25, a_17]
  omega

private lemma a_le_of_squarefree_le_22 {m : ℕ} (hm1 : 1 ≤ m)
    (hsq : ∀ p ∈ m.primeFactors, m.factorization p = 1) : a m ≤ m := by
  have hm0 : m ≠ 0 := by omega
  rw [a_eq_prod_primeFactors hm0]
  have hrhs : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    have := Nat.prod_factorization_pow_eq_self hm0
    unfold Finsupp.prod at this
    rw [Nat.support_factorization] at this
    exact this.symm
  conv_rhs => rw [hrhs]
  refine Finset.prod_le_prod' fun p hp => ?_
  rw [hsq p hp, pow_one]
  exact (a_prime_lt (Nat.prime_of_mem_primeFactors hp)).le

private lemma no_3_sq {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5000) (ha : a n = n)
    (hp : 3 ∈ n.primeFactors) (he : n.factorization 3 = 2) : False := by
  have h9 : 9 ∣ n := by
    have := Nat.ordProj_dvd n 3
    rwa [he, show (3 ^ 2 : ℕ) = 9 by norm_num] at this
  have h29 : 29 ∣ n := by
    rw [← ha]
    have h1 := a_prime_pow_dvd_a (by omega : n ≠ 0) hp
    rwa [he, show (3 ^ 2 : ℕ) = 9 by norm_num, a_9] at h1
  have h261 : 261 ∣ n :=
    (show Nat.Coprime 9 29 by decide).mul_dvd_of_dvd_of_dvd h9 h29
  have h3_ndvd : ¬ 3 ^ 3 ∣ n := by
    intro h27
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp h27
    omega
  have h29_mem : 29 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h29, by omega⟩
  have h29_sq_ndvd : ¬ 29 ^ 2 ∣ n := by
    intro h2
    have hbig : 9 * 29 ^ 2 ∣ n := (show Nat.Coprime 9 (29 ^ 2) by decide).mul_dvd_of_dvd_of_dvd h9 h2
    have := Nat.le_of_dvd (by omega) hbig
    omega
  rcases h261 with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · omega
    · exact hpos
  have hk19 : k ≤ 19 := by omega
  have hk3 : ¬ 3 ∣ k := by
    intro h3
    exact h3_ndvd (by rcases h3 with ⟨t, rfl⟩; exact ⟨29 * t, by ring⟩)
  have hk29 : ¬ 29 ∣ k := by
    intro h29k
    exact h29_sq_ndvd (by rcases h29k with ⟨t, rfl⟩; exact ⟨9 * t, by ring⟩)
  have hcop : Nat.Coprime 261 k := by
    rw [show (261 : ℕ) = 3 ^ 2 * 29 by norm_num]
    exact ((Nat.prime_three.coprime_iff_not_dvd.mpr hk3).pow_left 2).mul_left
      ((by decide : Nat.Prime 29).coprime_iff_not_dvd.mpr hk29)
  have hak : a k = 9 * k := by
    have ha_mul := a_mul (by omega) (by omega) hcop
    have ha261 : a 261 = 29 := by
      rw [show (261 : ℕ) = 9 * 29 by norm_num,
        a_mul (by omega) (by omega) (by decide), a_9, a_29, mul_one]
    rw [ha, ha261] at ha_mul
    omega
  obtain ⟨e2, he2_eq⟩ : ∃ e2, k.factorization 2 = e2 := ⟨_, rfl⟩
  set m := k / 2 ^ e2
  have hm_mul : 2 ^ e2 * m = k := by
    dsimp only [m]
    rw [← he2_eq]
    exact Nat.mul_div_cancel' (Nat.ordProj_dvd k 2)
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, mul_zero] at hm_mul
      omega
    · exact hpos
  have hm19 : m ≤ 19 := by
    have := Nat.div_le_self k (2 ^ e2)
    omega
  have hm_odd : ¬ 2 ∣ m := by
    rw [show m = k / 2 ^ k.factorization 2 by rw [he2_eq]]
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hm_n3 : ¬ 3 ∣ m := fun h3 => hk3 (hm_mul ▸ dvd_mul_of_dvd_right h3 _)
  have hcop2m : (2 ^ e2).Coprime m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd).pow_left e2
  have h2pow_le : 2 ^ e2 ≤ 19 := by
    have : 2 ^ e2 ∣ k := by
      rw [← he2_eq]
      exact Nat.ordProj_dvd k 2
    exact le_trans (Nat.le_of_dvd (by omega) this) hk19
  have he2_lt5 : e2 ≤ 4 := by
    by_contra hge
    have : 2 ^ 5 ≤ 2 ^ e2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have he2_ne4 : e2 ≠ 4 := by
    intro he24
    have h2_16 : 2 ^ 4 ∣ k := by
      rw [← he24, ← he2_eq]
      exact Nat.ordProj_dvd k 2
    have h2mem : 2 ∈ (261 * k).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 2 ^ 4) h2_16) _, by omega⟩
    have he2_n : (261 * k).factorization 2 = 4 := by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.coe_add, Pi.add_apply]
      have h261_0 : (261 : ℕ).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by decide)
      rw [h261_0, zero_add, he2_eq, he24]
    exact no_2_pow4 hn1 hn5 ha h2mem he2_n
  have ha_2pow_le : a (2 ^ e2) ≤ 3 * 2 ^ e2 := by
    interval_cases e2
    · simp [a_one]
    · simp [a_2]
    · rw [show (2 ^ 2 : ℕ) = 4 by norm_num, a_4]; norm_num
    · rw [show (2 ^ 3 : ℕ) = 8 by norm_num, a_8]; norm_num
    · contradiction
  have hm_sqf : ∀ q ∈ m.primeFactors, m.factorization q = 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_ge : 5 ≤ q := by
      have := hqp.two_le
      have hq2 : q ≠ 2 := fun h => hm_odd (h ▸ Nat.dvd_of_mem_primeFactors hq)
      have hq3 : q ≠ 3 := fun h => hm_n3 (h ▸ Nat.dvd_of_mem_primeFactors hq)
      have hq4 : q ≠ 4 := fun h => by subst h; exact absurd hqp (by decide)
      omega
    have hndvd2 : ¬ q ^ 2 ∣ m := by
      intro hq2
      have hle : q ^ 2 ≤ m := Nat.le_of_dvd (by omega) hq2
      have : 25 ≤ q ^ 2 := by nlinarith
      omega
    exact factorization_eq_of_dvd_not_dvd (by omega) hqp
      (by simpa only [pow_one] using Nat.dvd_of_mem_primeFactors hq) hndvd2
  have ha_m_le : a m ≤ m := a_le_of_squarefree_le_22 hm1 hm_sqf
  have ha_k_le : a k ≤ 3 * k := by
    rw [← hm_mul, a_mul (pow_ne_zero _ (by omega)) (by omega) hcop2m]
    nlinarith
  omega

private lemma no_2_sq_no_11_sq {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5000) (ha : a n = n)
    (h4 : 4 ∣ n) (h11_mem : 11 ∈ n.primeFactors) : ¬ 11 ^ 2 ∣ n := by
  intro h121
  have h11_3_ndvd : ¬ 11 ^ 3 ∣ n := by
    intro h3
    have hcop : Nat.Coprime 4 (11 ^ 3) := (by decide : Nat.Coprime 4 11).pow_right 3
    have hbig : 4 * 11 ^ 3 ∣ n := hcop.mul_dvd_of_dvd_of_dvd h4 h3
    have hle : 4 * 11 ^ 3 ≤ n := Nat.le_of_dvd hn1 hbig
    have hlt : n < 4 * 11 ^ 3 := lt_of_le_of_lt hn5 (by norm_num)
    exact (Nat.not_le_of_lt hlt) hle
  have he11 : n.factorization 11 = 2 :=
    factorization_eq_of_dvd_not_dvd (Nat.ne_of_gt hn1) (by norm_num) h121 h11_3_ndvd
  have hsig11 : ∑ i ∈ Finset.range 3, nextP 11 ^ i = 3 * 61 := by
    simp only [Finset.sum_range_succ, pair_11_13.1]
    norm_num
  have h61_dvd : 61 ∣ ∑ i ∈ Finset.range 3, nextP 11 ^ i := by
    rw [hsig11]
    exact dvd_mul_left 61 3
  exact no_pp_of_prevP_gt hn1 hn5 ha h11_mem he11 (by norm_num) (by decide) h61_dvd
    pair_59_61.2 (by decide) (by norm_num)

private lemma no_2_sq {n : ℕ} (hn1 : 1 ≤ n) (hn5 : n ≤ 5000) (ha : a n = n)
    (hp : 2 ∈ n.primeFactors) (he : n.factorization 2 = 2) : False := by
  have h4 : 4 ∣ n := by
    have := Nat.ordProj_dvd n 2
    rwa [he, show (2 ^ 2 : ℕ) = 4 by norm_num] at this
  have h11 : 11 ∣ n := by
    rw [← ha]
    have h1 := a_prime_pow_dvd_a (by omega : n ≠ 0) hp
    rwa [he, show (2 ^ 2 : ℕ) = 4 by norm_num, a_4] at h1
  have h44 : 44 ∣ n :=
    (show Nat.Coprime 4 11 by decide).mul_dvd_of_dvd_of_dvd h4 h11
  have h2_ndvd : ¬ 2 ^ 3 ∣ n := by
    intro h8
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp h8
    omega
  have h11_mem : 11 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h11, by omega⟩
  have h11_sq_ndvd : ¬ 11 ^ 2 ∣ n := no_2_sq_no_11_sq hn1 hn5 ha h4 h11_mem
  rcases h44 with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · omega
    · exact hpos
  have hk113 : k ≤ 113 := by omega
  have hk2 : ¬ 2 ∣ k := by
    intro h2
    exact h2_ndvd (by rcases h2 with ⟨t, rfl⟩; exact ⟨11 * t, by ring⟩)
  have hk11 : ¬ 11 ∣ k := by
    intro h11k
    exact h11_sq_ndvd (by rcases h11k with ⟨t, rfl⟩; exact ⟨4 * t, by ring⟩)
  have hcop : Nat.Coprime 44 k := by
    rw [show (44 : ℕ) = 2 ^ 2 * 11 by norm_num]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hk2).pow_left 2).mul_left
      ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr hk11)
  have h5ak : 5 * a k = 4 * k := by
    have ha_mul := a_mul (by omega) (by omega) hcop
    have ha44 : a 44 = 55 := by
      rw [show (44 : ℕ) = 4 * 11 by norm_num,
        a_mul (by omega) (by omega) (by decide), a_4, a_11]
    rw [ha, ha44] at ha_mul
    omega
  have h5k : 5 ∣ k := by
    have h54k : 5 ∣ 4 * k := ⟨a k, h5ak.symm⟩
    exact (show Nat.Coprime 5 4 by decide).dvd_of_dvd_mul_left h54k
  have hk_ne0 : k ≠ 0 := Nat.ne_of_gt hk1
  have h44k_ne0 : 44 * k ≠ 0 := mul_ne_zero (by norm_num) hk_ne0
  have h25_ndvd : ¬ 5 ^ 2 ∣ k := by
    intro h25
    have h125_ndvd : ¬ 5 ^ 3 ∣ 44 * k := by
      intro h3
      have h125k : 5 ^ 3 ∣ k := (show Nat.Coprime (5 ^ 3) 44 by norm_num).dvd_of_dvd_mul_left h3
      have hle : 5 ^ 3 ≤ k := Nat.le_of_dvd hk1 h125k
      have hlt : k < 5 ^ 3 := lt_of_le_of_lt hk113 (by norm_num)
      exact (Nat.not_le_of_lt hlt) hle
    have he5 : (44 * k).factorization 5 = 2 :=
      factorization_eq_of_dvd_not_dvd h44k_ne0 (by decide)
        (dvd_mul_of_dvd_right h25 44) h125_ndvd
    have h5mem : 5 ∈ (44 * k).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_of_dvd_right h5k 44, h44k_ne0⟩
    exact no_5_sq hn1 hn5 ha h5mem he5
  rcases h5k with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact False.elim (hk_ne0 rfl)
    · exact hpos
  have hm_ne0 : m ≠ 0 := Nat.ne_of_gt hm1
  have h445m_ne0 : 44 * (5 * m) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hm_ne0)
  have hm22 : m ≤ 22 := by linarith
  have hm5 : ¬ 5 ∣ m := fun h5m => h25_ndvd (by rcases h5m with ⟨t, rfl⟩; exact ⟨t, by ring⟩)
  have hm2 : ¬ 2 ∣ m := fun h2m => hk2 (dvd_mul_of_dvd_right h2m 5)
  have ham : a m = 4 * m := by
    have ha_m5 := a_mul (by norm_num) hm_ne0 ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hm5)
    rw [a_5, one_mul] at ha_m5
    rw [ha_m5] at h5ak
    linarith
  have hm3 : ¬ 3 ^ 2 ∣ m := by
    intro h9m
    have h27_ndvd : ¬ 3 ^ 3 ∣ 44 * (5 * m) := by
      intro h3
      have h9m_big : 220 * 27 ∣ 44 * (5 * m) := by
        have hcop4 : (44 * 5 : ℕ).Coprime (3 ^ 3) := by norm_num
        have hd9 : 44 * 5 ∣ 44 * (5 * m) := ⟨m, by ring⟩
        have := hcop4.mul_dvd_of_dvd_of_dvd hd9 h3
        simpa using this
      have hle : 220 * 27 ≤ 44 * (5 * m) := Nat.le_of_dvd hn1 h9m_big
      linarith
    have he3 : (44 * (5 * m)).factorization 3 = 2 :=
      factorization_eq_of_dvd_not_dvd h445m_ne0 (by decide)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h9m 5) 44) h27_ndvd
    have h3mem : 3 ∈ (44 * (5 * m)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide,
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_trans (by decide : 3 ∣ 9) h9m) 5) 44,
        h445m_ne0⟩
    exact no_3_sq hn1 hn5 ha h3mem he3
  have hm_sqf : ∀ q ∈ m.primeFactors, m.factorization q = 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hndvd2 : ¬ q ^ 2 ∣ m := by
      intro hq2
      rcases eq_or_ne q 2 with rfl | hq2ne
      · exact hm2 (dvd_trans (by decide : 2 ∣ 4) hq2)
      rcases eq_or_ne q 3 with rfl | hq3ne
      · exact hm3 hq2
      rcases eq_or_ne q 5 with rfl | hq5ne
      · exact hm5 (dvd_trans (by decide : 5 ∣ 25) hq2)
      have hq7 : 7 ≤ q := by
        have := hqp.two_le
        have hq4 : q ≠ 4 := fun h => by subst h; exact absurd hqp (by decide)
        have hq6 : q ≠ 6 := fun h => by subst h; exact absurd hqp (by decide)
        omega
      have hle : q ^ 2 ≤ m := Nat.le_of_dvd hm1 hq2
      have : 49 ≤ q ^ 2 := by nlinarith
      linarith
    exact factorization_eq_of_dvd_not_dvd hm_ne0 hqp
      (by simpa only [pow_one] using Nat.dvd_of_mem_primeFactors hq) hndvd2
  have ham_le : a m ≤ m := a_le_of_squarefree_le_22 hm1 hm_sqf
  linarith

private lemma le_a_prime_pow_absurd_lt {p e M : ℕ} (hle : p ^ e ≤ a (p ^ e))
    (hp : p.Prime) (heq : ∑ i ∈ Finset.range (e + 1), nextP p ^ i = M) (hub : A064989 M < p ^ e) :
    False := by
  rw [a_prime_pow hp e, heq] at hle
  omega

private lemma ub_2_pow3 {p e : ℕ} (hp : p = 2) (he : e = 3) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 4, nextP 2 ^ i = 2 ^ 3 * 5 := by
    simp only [Finset.sum_range_succ, pair_2_3.1]
    norm_num
  have hub : A064989 (2 ^ 3 * 5) < 2 ^ 3 := by
    rw [A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 3]
    simp only [↓reduceIte, one_mul]
    have h5 : A064989 5 ≤ 3 := A064989_prime_le_sub_two (by decide) (by decide)
    omega
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_2_pow7 {p e : ℕ} (hp : p = 2) (he : e = 7) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 8, nextP 2 ^ i = 2 ^ 4 * (5 * 41) := by
    simp only [Finset.sum_range_succ, pair_2_3.1]
    norm_num
  have hub : A064989 (2 ^ 4 * (5 * 41)) < 2 ^ 7 := by
    rw [A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 4,
      A064989_mul (by omega) (by omega)]
    simp only [↓reduceIte, one_mul]
    have h5 : A064989 5 ≤ 3 := A064989_prime_le_sub_two (by decide) (by decide)
    have h41 : A064989 41 ≤ 39 := A064989_prime_le_sub_two (by decide) (by decide)
    calc A064989 5 * A064989 41 ≤ 3 * 39 := Nat.mul_le_mul h5 h41
      _ < 2 ^ 7 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_3_pow3 {p e : ℕ} (hp : p = 3) (he : e = 3) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 4, nextP 3 ^ i = 2 ^ 2 * (3 * 13) := by
    simp only [Finset.sum_range_succ, pair_3_5.1]
    norm_num
  have hub : A064989 (2 ^ 2 * (3 * 13)) < 3 ^ 3 := by
    rw [A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 2,
      A064989_mul (by omega) (by omega)]
    simp only [↓reduceIte, one_mul]
    have h3 : A064989 3 ≤ 2 := Nat.lt_succ_iff.mp (A064989_lt_self (by omega : 2 ≤ 3))
    have h13 : A064989 13 ≤ 11 := A064989_prime_le_sub_two (by decide) (by decide)
    calc A064989 3 * A064989 13 ≤ 2 * 11 := Nat.mul_le_mul h3 h13
      _ < 3 ^ 3 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_5_pow3 {p e : ℕ} (hp : p = 5) (he : e = 3) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 4, nextP 5 ^ i = 2 ^ 4 * 5 ^ 2 := by
    simp only [Finset.sum_range_succ, pair_5_7.1]
    norm_num
  have hub : A064989 (2 ^ 4 * 5 ^ 2) < 5 ^ 3 := by
    rw [A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 4,
      A064989_prime_pow (by decide : Nat.Prime 5) 2]
    simp only [show (5 : ℕ) ≠ 2 by omega, ↓reduceIte, one_mul]
    have h5 : prevP 5 ≤ 3 := prevP_le_sub_two (by decide) (by decide)
    calc prevP 5 ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left h5 2
      _ < 5 ^ 3 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_5_pow5 {p e : ℕ} (hp : p = 5) (he : e = 5) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 6, nextP 5 ^ i = 2 ^ 3 * (3 * (19 * 43)) := by
    simp only [Finset.sum_range_succ, pair_5_7.1]
    norm_num
  have hub : A064989 (2 ^ 3 * (3 * (19 * 43))) < 5 ^ 5 := by
    rw [A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 3,
      A064989_mul (by omega) (by omega), A064989_mul (by omega) (by omega)]
    simp only [↓reduceIte, one_mul]
    have h3 : A064989 3 ≤ 2 := Nat.lt_succ_iff.mp (A064989_lt_self (by omega : 2 ≤ 3))
    have h19 : A064989 19 ≤ 17 := A064989_prime_le_sub_two (by decide) (by decide)
    have h43 : A064989 43 ≤ 41 := A064989_prime_le_sub_two (by decide) (by decide)
    calc A064989 3 * (A064989 19 * A064989 43) ≤ 2 * (17 * 41) :=
        Nat.mul_le_mul h3 (Nat.mul_le_mul h19 h43)
      _ < 5 ^ 5 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_7_pow3 {p e : ℕ} (hp : p = 7) (he : e = 3) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 4, nextP 7 ^ i = 2 ^ 3 * (3 * 61) := by
    simp only [Finset.sum_range_succ, pair_7_11.1]
    norm_num
  have hub : A064989 (2 ^ 3 * (3 * 61)) < 7 ^ 3 := by
    rw [A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 3,
      A064989_mul (by omega) (by omega)]
    simp only [↓reduceIte, one_mul]
    have h3 : A064989 3 ≤ 2 := Nat.lt_succ_iff.mp (A064989_lt_self (by omega : 2 ≤ 3))
    have h61 : A064989 61 ≤ 59 := A064989_prime_le_sub_two (by decide) (by decide)
    calc A064989 3 * A064989 61 ≤ 2 * 59 := Nat.mul_le_mul h3 h61
      _ < 7 ^ 3 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_11_pow2 {p e : ℕ} (hp : p = 11) (he : e = 2) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 3, nextP 11 ^ i = 3 * 61 := by
    simp only [Finset.sum_range_succ, pair_11_13.1]
    norm_num
  have hub : A064989 (3 * 61) < 11 ^ 2 := by
    rw [A064989_mul (by omega) (by omega)]
    have h3 : A064989 3 ≤ 2 := Nat.lt_succ_iff.mp (A064989_lt_self (by omega : 2 ≤ 3))
    have h61 : A064989 61 ≤ 59 := A064989_prime_le_sub_two (by decide) (by decide)
    calc A064989 3 * A064989 61 ≤ 2 * 59 := Nat.mul_le_mul h3 h61
      _ < 11 ^ 2 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_11_pow3 {p e : ℕ} (hp : p = 11) (he : e = 3) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 4, nextP 11 ^ i = 2 ^ 2 * (5 * (7 * 17)) := by
    simp only [Finset.sum_range_succ, pair_11_13.1]
    norm_num
  have hub : A064989 (2 ^ 2 * (5 * (7 * 17))) < 11 ^ 3 := by
    rw [A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 2,
      A064989_mul (by omega) (by omega), A064989_mul (by omega) (by omega)]
    simp only [↓reduceIte, one_mul]
    have h5 : A064989 5 ≤ 3 := A064989_prime_le_sub_two (by decide) (by decide)
    have h7 : A064989 7 ≤ 5 := A064989_prime_le_sub_two (by decide) (by decide)
    have h17 : A064989 17 ≤ 15 := A064989_prime_le_sub_two (by decide) (by decide)
    calc A064989 5 * (A064989 7 * A064989 17) ≤ 3 * (5 * 15) :=
        Nat.mul_le_mul h5 (Nat.mul_le_mul h7 h17)
      _ < 11 ^ 3 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_13_pow3 {p e : ℕ} (hp : p = 13) (he : e = 3) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 4, nextP 13 ^ i = 2 ^ 2 * (3 ^ 2 * (5 * 29)) := by
    simp only [Finset.sum_range_succ, pair_13_17.1]
    norm_num
  have hub : A064989 (2 ^ 2 * (3 ^ 2 * (5 * 29))) < 13 ^ 3 := by
    rw [A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 2,
      A064989_mul (by omega) (by omega), A064989_prime_pow (by decide : Nat.Prime 3) 2,
      A064989_mul (by omega) (by omega)]
    simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, one_mul, pair_2_3.2]
    have h5 : A064989 5 ≤ 3 := A064989_prime_le_sub_two (by decide) (by decide)
    have h29 : A064989 29 ≤ 27 := A064989_prime_le_sub_two (by decide) (by decide)
    calc 2 ^ 2 * (A064989 5 * A064989 29) ≤ 4 * (3 * 27) :=
        Nat.mul_le_mul le_rfl (Nat.mul_le_mul h5 h29)
      _ < 13 ^ 3 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_17_pow2 {p e : ℕ} (hp : p = 17) (he : e = 2) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 3, nextP 17 ^ i = 3 * 127 := by
    simp only [Finset.sum_range_succ, pair_17_19.1]
    norm_num
  have hub : A064989 (3 * 127) < 17 ^ 2 := by
    rw [A064989_mul (by omega) (by omega)]
    have h3 : A064989 3 ≤ 2 := Nat.lt_succ_iff.mp (A064989_lt_self (by omega : 2 ≤ 3))
    have h127 : A064989 127 ≤ 125 := A064989_prime_le_sub_two (by decide) (by decide)
    calc A064989 3 * A064989 127 ≤ 2 * 125 := Nat.mul_le_mul h3 h127
      _ < 17 ^ 2 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_17_pow3 {p e : ℕ} (hp : p = 17) (he : e = 3) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 4, nextP 17 ^ i = 2 ^ 3 * (5 * 181) := by
    simp only [Finset.sum_range_succ, pair_17_19.1]
    norm_num
  have hub : A064989 (2 ^ 3 * (5 * 181)) < 17 ^ 3 := by
    rw [A064989_mul (by omega) (by omega), A064989_prime_pow Nat.prime_two 3,
      A064989_mul (by omega) (by omega)]
    simp only [↓reduceIte, one_mul]
    have h5 : A064989 5 ≤ 3 := A064989_prime_le_sub_two (by decide) (by decide)
    have h181 : A064989 181 ≤ 179 := A064989_prime_le_sub_two (by norm_num) (by omega)
    calc A064989 5 * A064989 181 ≤ 3 * 179 := Nat.mul_le_mul h5 h181
      _ < 17 ^ 3 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_29_pow2 {p e : ℕ} (hp : p = 29) (he : e = 2) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 3, nextP 29 ^ i = 3 * 331 := by
    simp only [Finset.sum_range_succ, pair_29_31.1]
    norm_num
  have hub : A064989 (3 * 331) < 29 ^ 2 := by
    rw [A064989_mul (by omega) (by omega)]
    have h3 : A064989 3 ≤ 2 := Nat.lt_succ_iff.mp (A064989_lt_self (by omega : 2 ≤ 3))
    have h331 : A064989 331 ≤ 329 := A064989_prime_le_sub_two (by norm_num) (by omega)
    calc A064989 3 * A064989 331 ≤ 2 * 329 := Nat.mul_le_mul h3 h331
      _ < 29 ^ 2 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_31_pow2 {p e : ℕ} (hp : p = 31) (he : e = 2) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 3, nextP 31 ^ i = 3 * (7 * 67) := by
    simp only [Finset.sum_range_succ, pair_31_37.1]
    norm_num
  have hub : A064989 (3 * (7 * 67)) < 31 ^ 2 := by
    rw [A064989_mul (by omega) (by omega), A064989_mul (by omega) (by omega)]
    have h3 : A064989 3 ≤ 2 := Nat.lt_succ_iff.mp (A064989_lt_self (by omega : 2 ≤ 3))
    have h7 : A064989 7 ≤ 5 := A064989_prime_le_sub_two (by decide) (by decide)
    have h67 : A064989 67 ≤ 65 := A064989_prime_le_sub_two (by decide) (by decide)
    calc A064989 3 * (A064989 7 * A064989 67) ≤ 2 * (5 * 65) :=
        Nat.mul_le_mul h3 (Nat.mul_le_mul h7 h67)
      _ < 31 ^ 2 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_41_pow2 {p e : ℕ} (hp : p = 41) (he : e = 2) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 3, nextP 41 ^ i = 3 * 631 := by
    simp only [Finset.sum_range_succ, pair_41_43.1]
    norm_num
  have hub : A064989 (3 * 631) < 41 ^ 2 := by
    rw [A064989_mul (by omega) (by omega)]
    have h3 : A064989 3 ≤ 2 := Nat.lt_succ_iff.mp (A064989_lt_self (by omega : 2 ≤ 3))
    have h631 : A064989 631 ≤ 629 := A064989_prime_le_sub_two (by norm_num) (by omega)
    calc A064989 3 * A064989 631 ≤ 2 * 629 := Nat.mul_le_mul h3 h631
      _ < 41 ^ 2 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_47_pow2 {p e : ℕ} (hp : p = 47) (he : e = 2) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 3, nextP 47 ^ i = 7 * 409 := by
    simp only [Finset.sum_range_succ, pair_47_53.1]
    norm_num
  have hub : A064989 (7 * 409) < 47 ^ 2 := by
    rw [A064989_mul (by omega) (by omega)]
    have h7 : A064989 7 ≤ 5 := A064989_prime_le_sub_two (by decide) (by decide)
    have h409 : A064989 409 ≤ 407 := A064989_prime_le_sub_two (by norm_num) (by omega)
    calc A064989 7 * A064989 409 ≤ 5 * 407 := Nat.mul_le_mul h7 h409
      _ < 47 ^ 2 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_59_pow2 {p e : ℕ} (hp : p = 59) (he : e = 2) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 3, nextP 59 ^ i = 3 * (13 * 97) := by
    simp only [Finset.sum_range_succ, pair_59_61.1]
    norm_num
  have hub : A064989 (3 * (13 * 97)) < 59 ^ 2 := by
    rw [A064989_mul (by omega) (by omega), A064989_mul (by omega) (by omega)]
    have h3 : A064989 3 ≤ 2 := Nat.lt_succ_iff.mp (A064989_lt_self (by omega : 2 ≤ 3))
    have h13 : A064989 13 ≤ 11 := A064989_prime_le_sub_two (by decide) (by decide)
    have h97 : A064989 97 ≤ 95 := A064989_prime_le_sub_two (by decide) (by decide)
    calc A064989 3 * (A064989 13 * A064989 97) ≤ 2 * (11 * 95) :=
        Nat.mul_le_mul h3 (Nat.mul_le_mul h13 h97)
      _ < 59 ^ 2 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma ub_61_pow2 {p e : ℕ} (hp : p = 61) (he : e = 2) (hle : p ^ e ≤ a (p ^ e)) : False := by
  subst hp; subst he
  have hsum : ∑ i ∈ Finset.range 3, nextP 61 ^ i = 3 * (7 ^ 2 * 31) := by
    simp only [Finset.sum_range_succ, pair_61_67.1]
    norm_num
  have hub : A064989 (3 * (7 ^ 2 * 31)) < 61 ^ 2 := by
    rw [A064989_mul (by omega) (by omega), A064989_mul (by omega) (by omega),
      A064989_prime_pow (by decide : Nat.Prime 7) 2]
    simp only [show (7 : ℕ) ≠ 2 by omega, ↓reduceIte, pair_5_7.2]
    have h3 : A064989 3 ≤ 2 := Nat.lt_succ_iff.mp (A064989_lt_self (by omega : 2 ≤ 3))
    have h31 : A064989 31 ≤ 29 := A064989_prime_le_sub_two (by decide) (by decide)
    calc A064989 3 * (5 ^ 2 * A064989 31) ≤ 2 * (25 * 29) :=
        Nat.mul_le_mul h3 (Nat.mul_le_mul le_rfl h31)
      _ < 61 ^ 2 := by norm_num
  exact le_a_prime_pow_absurd_lt hle (by decide) hsum hub

private lemma prime_le_70_mem {p : ℕ} (hp : p.Prime) (hp70 : p ≤ 70) :
    p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67} : Finset ℕ) := by
  have h : ∀ k ≤ 70, Nat.Prime k →
      k ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67} : Finset ℕ) := by
    decide
  exact h p hp70 hp

end OMA.P_oeis_a326042_R1_H1

open OMA.S_oeis_a326042 OMA.R_oeis_a326042_R1 OMA.P_oeis_a326042_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a326042_R1.H1 := by
  intro n hn1 hn5000 ha
  by_contra hn_ne1
  have hn2 : 2 ≤ n := by omega
  obtain ⟨p, hp, hpe_le⟩ := exists_ge_of_a_eq_self hn2 ha
  obtain ⟨e, he_def⟩ : ∃ e, n.factorization p = e := ⟨_, rfl⟩
  rw [he_def] at hpe_le
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he_ge2 : 2 ≤ e := by
    have he1 : 1 ≤ e := by
      rw [← he_def]
      exact Nat.succ_le_of_lt (hpp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
    by_contra hlt
    have he_eq : e = 1 := by omega
    rw [he_eq, pow_one] at hpe_le
    exact (lt_of_lt_of_le (a_prime_lt hpp) hpe_le).false
  have hpe_le_n : p ^ e ≤ 5000 := by
    rw [← he_def]
    exact le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)) hn5000
  have hp_sq : p ^ 2 ≤ 5000 := le_trans (Nat.pow_le_pow_right hpp.pos he_ge2) hpe_le_n
  have hp70 : p ≤ 70 := by nlinarith
  have hp_mem := prime_le_70_mem hpp hp70
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he12 : e ≤ 12 := by
      by_contra hgt
      have : 2 ^ 13 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases e
    · exact no_2_sq hn1 hn5000 ha hp he_def
    · exact ub_2_pow3 rfl rfl hpe_le
    · exact no_2_pow4 hn1 hn5000 ha hp he_def
    · exact no_2_pow5 hn1 hn5000 ha hp he_def
    · refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 1093) (B := 157) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, pair_2_3.1]; norm_num
    · exact ub_2_pow7 rfl rfl hpe_le
    · refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 757) (B := 40) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, pair_2_3.1]; refine ⟨13, by norm_num⟩
    · refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 61) (B := 61) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, pair_2_3.1]; refine ⟨484, by norm_num⟩
    · refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 23) (B := 23) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, pair_2_3.1]; refine ⟨3851, by norm_num⟩
    · refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 5) (B := 5) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, pair_2_3.1]; refine ⟨53144, by norm_num⟩
    · refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 797161) (B := 3) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, pair_2_3.1]; norm_num
  · have he7 : e ≤ 7 := by
      by_contra hgt
      have : 3 ^ 8 ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases e
    · exact no_3_sq hn1 hn5000 ha hp he_def
    · exact ub_3_pow3 rfl rfl hpe_le
    · refine no_pp_of_prevP_gt hn1 hn5000 ha hp he_def (r := 71) (s := 67) (by decide) (by decide) ?_ pair_67_71.2 (by decide) (by norm_num)
      simp only [Finset.sum_range_succ, pair_3_5.1]; refine ⟨11, by norm_num⟩
    · refine no_pp_of_prevP_gt hn1 hn5000 ha hp he_def (r := 31) (s := 29) (by decide) (by decide) ?_ pair_29_31.2 (by decide) (by norm_num)
      simp only [Finset.sum_range_succ, pair_3_5.1]; refine ⟨126, by norm_num⟩
    · refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 19531) (B := 14) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, pair_3_5.1]; norm_num
    · refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 13) (B := 13) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, pair_3_5.1]; refine ⟨7512, by norm_num⟩
  · have he5 : e ≤ 5 := by
      by_contra hgt
      have : 5 ^ 6 ≤ 5 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases e
    · exact no_5_sq hn1 hn5000 ha hp he_def
    · exact ub_5_pow3 rfl rfl hpe_le
    · refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 2801) (B := 16) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, pair_5_7.1]; norm_num
    · exact ub_5_pow5 rfl rfl hpe_le
  · have he4 : e ≤ 4 := by
      by_contra hgt
      have : 7 ^ 5 ≤ 7 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases e
    · exact no_7_sq hn1 hn5000 ha hp he_def
    · exact ub_7_pow3 rfl rfl hpe_le
    · refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 5) (B := 5) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, pair_7_11.1]; refine ⟨3221, by norm_num⟩
  · have he3 : e ≤ 3 := by
      by_contra hgt
      have : 11 ^ 4 ≤ 11 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases e
    · exact ub_11_pow2 rfl rfl hpe_le
    · exact ub_11_pow3 rfl rfl hpe_le
  · have he3 : e ≤ 3 := by
      by_contra hgt
      have : 13 ^ 4 ≤ 13 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases e
    · refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 307) (B := 60) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
      simp only [Finset.sum_range_succ, pair_13_17.1]; norm_num
    · exact ub_13_pow3 rfl rfl hpe_le
  · have he3 : e ≤ 3 := by
      by_contra hgt
      have : 17 ^ 4 ≤ 17 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    interval_cases e
    · exact ub_17_pow2 rfl rfl hpe_le
    · exact ub_17_pow3 rfl rfl hpe_le
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 19 ^ 3 ≤ 19 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have he_eq : e = 2 := by omega
    subst he_eq
    refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 79) (B := 79) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, pair_19_23.1]; refine ⟨7, by norm_num⟩
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 23 ^ 3 ≤ 23 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have he_eq : e = 2 := by omega
    subst he_eq
    refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 67) (B := 67) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, pair_23_29.1]; refine ⟨13, by norm_num⟩
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 29 ^ 3 ≤ 29 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ub_29_pow2 rfl (by omega) hpe_le
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 31 ^ 3 ≤ 31 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ub_31_pow2 rfl (by omega) hpe_le
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 37 ^ 3 ≤ 37 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have he_eq : e = 2 := by omega
    subst he_eq
    refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 1723) (B := 8) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, pair_37_41.1]; norm_num
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 41 ^ 3 ≤ 41 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ub_41_pow2 rfl (by omega) hpe_le
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 43 ^ 3 ≤ 43 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have he_eq : e = 2 := by omega
    subst he_eq
    refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 37) (B := 37) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, pair_43_47.1]; refine ⟨61, by norm_num⟩
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 47 ^ 3 ≤ 47 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ub_47_pow2 rfl (by omega) hpe_le
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 53 ^ 3 ≤ 53 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have he_eq : e = 2 := by omega
    subst he_eq
    refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 3541) (B := 4) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, pair_53_59.1]; norm_num
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 59 ^ 3 ≤ 59 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ub_59_pow2 rfl (by omega) hpe_le
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 61 ^ 3 ≤ 61 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ub_61_pow2 rfl (by omega) hpe_le
  · have he2 : e ≤ 2 := by
      by_contra hgt
      have : 67 ^ 3 ≤ 67 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have he_eq : e = 2 := by omega
    subst he_eq
    refine no_pp_of_big_factor hn1 hn5000 ha hp he_def (M := 5113) (B := 3) (by omega) (by decide) ?_ (by omega) (by norm_num) (by decide)
    simp only [Finset.sum_range_succ, pair_67_71.1]; norm_num
