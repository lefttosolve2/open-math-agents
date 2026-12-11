import OMAStatements.S_oeis_a349837

/-!
# Divisor sums that are powers of the divisor count

Credit: @rongou

For a solution, the largest prime factor of the divisor count must be two.
A geometric sum of odd prime length has a larger prime factor. The local
divisor sums then show that all prime factors of the solution occur once
and are Mersenne primes. This gives the arithmetic-mean criterion from
the November 30 team notes and its converse. The forward implication of
the OEIS conjecture is a finite question, whereas its unrestricted converse
would imply the existence of arbitrarily large Mersenne primes.

Source https://oeis.org/A349837
-/

namespace OMA.R_oeis_a349837_R1

open Finset

/-- If every prime factor has the same value, the integer is a power of that prime. -/
theorem pure_of_factors {v r : ℕ} (hv : 1 < v)
    (h : ∀ q ∈ v.primeFactors, q = r) : v = r ^ v.factorization r := by
  obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr hv
  have eqs : v.primeFactors = {r} := by
    ext i
    simp only [mem_singleton]
    exact ⟨h i, fun hi => by rw [hi, ← h q hq]; exact hq⟩
  simpa [eqs] using Nat.prod_primeFactors_pow_factorization (n := v) (by omega)

/-- A shorter geometric sum divides a longer sum when its length divides the longer length. -/
theorem geom_dvd_geom (p : ℕ) {r a : ℕ} (h : r ∣ a) :
    (∑ i ∈ range r, p^i) ∣ ∑ i ∈ range a, p^i := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp_rw [pow_add, ← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

private theorem small_geo_prime {p r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hle : q ≤ r)
    (hd : q ∣ ∑ i ∈ range r, p^i) : q = r ∧ (p : ZMod q) = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : ∑ i ∈ range r, (p : ZMod q)^i = 0 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (p : ZMod q)^r = 1 := by
    have hh := geom_sum_mul (p : ZMod q) r
    rw [hz, zero_mul] at hh
    exact sub_eq_zero.mp hh.symm
  have hp0 : (p : ZMod q) ≠ 0 := fun h => by simp [h, zero_pow hr.ne_zero] at hpow
  have h1 : (p : ZMod q) = 1 := by
    rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hpow) with ho|ho
    · exact orderOf_eq_one_iff.mp ho
    · have hdiv := ZMod.orderOf_dvd_card_sub_one hp0
      rw [ho] at hdiv
      have hq2 := hq.two_le
      have hl : r ≤ q-1 := Nat.le_of_dvd (by omega) hdiv
      omega
  refine ⟨(Nat.prime_dvd_prime_iff_eq hq hr).mp ((ZMod.natCast_eq_zero_iff _ _).mp ?_), h1⟩
  simpa [h1] using hz

/-- For an odd prime length r and base at least two, some prime divisor is larger than r. -/
theorem large_geo_prime {p r : ℕ} (hp : 2 ≤ p) (hr : r.Prime) (hr2 : r ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ ∑ i ∈ range r, p^i ∧ r < q := by
  let g := ∑ i ∈ range r, p^i
  have hgt : r < g := by
    have h := sum_lt_sum (s := range r) (f := fun _ => 1) (g := fun i => p^i)
      (fun i _ => Nat.one_le_pow _ _ (by omega))
      ⟨1, mem_range.mpr hr.one_lt, by simpa using (show 1 < p by omega)⟩
    simpa [g] using h
  by_contra! h
  have same : ∀ q ∈ g.primeFactors, q = r := by
    intro q hq
    obtain ⟨hq', hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    exact (small_geo_prime hr hq' (h q hq' hdiv) hdiv).1
  have hrlo := hr.two_le
  have powg := pure_of_factors (r := r) (v := g) (hr.one_lt.trans hgt) same
  have hex : 2 ≤ g.factorization r := by
    by_contra! hl
    have ho : g.factorization r = 0 ∨ g.factorization r = 1 := by omega
    rcases ho with h0|h1
    · rw [h0, pow_zero] at powg; omega
    · rw [h1, pow_one] at powg; omega
  have hd2 : r^2 ∣ g := powg ▸ pow_dvd_pow r hex
  have hd : r ∣ g := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd2
  have hone := (small_geo_prime hr hr le_rfl hd).2
  have hdZ : (r : ℤ) ∣ (p:ℤ) - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [hone])
  obtain ⟨k,hk⟩ := hdZ
  have hbase : (p:ℤ) = 1 + (r:ℤ)*k := by linarith
  have hgZ : (r:ℤ)^2 ∣ (g:ℤ) - r := by
    have hh := odd_sq_dvd_geom_sum₂_sub (1:ℤ) k (hr.odd_of_ne_two hr2)
    simpa [g, Nat.cast_sum, Nat.cast_pow, ← hbase] using hh
  have hdZ2 : (r:ℤ)^2 ∣ (g:ℤ) := by exact_mod_cast hd2
  have hdZr : (r:ℤ)^2 ∣ (r:ℤ) := (dvd_iff_dvd_of_dvd_sub hgZ).mp hdZ2
  have hdNr : r^2 ∣ r := by exact_mod_cast hdZr
  have := Nat.le_of_dvd hr.pos hdNr
  have := hr.one_lt
  nlinarith

/-- The largest prime divisor of the divisor count cannot be odd. -/
theorem count_power_two {m n : ℕ} (hm : 1 < m)
    (heq : ∑ d ∈ m.divisors, d = m.divisors.card ^ n) :
    m.divisors.card = 2 ^ m.divisors.card.factorization 2 := by
  have hm0 : m ≠ 0 := by omega
  let t := m.divisors.card
  have ht : 1 < t := by
    have hpos : 0 < m.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hm0⟩
    have hne : m.divisors.card ≠ 1 := fun h => (by have := (Nat.divisors_card_eq_one_iff m).mp h; omega)
    dsimp [t]; omega
  have hne := Nat.nonempty_primeFactors.mpr ht
  let r := t.primeFactors.max' hne
  have hrmem : r ∈ t.primeFactors := max'_mem _ _
  obtain ⟨hr, hrt, _⟩ := Nat.mem_primeFactors.mp hrmem
  have hr2 : r = 2 := by
    by_contra hne2
    have hprod : r ∣ ∏ p ∈ m.primeFactors, (m.factorization p + 1) := by
      simpa only [t, Nat.card_divisors hm0] using hrt
    obtain ⟨p,hp,hrp⟩ := (hr.prime.dvd_finsetProd_iff _).mp hprod
    obtain ⟨q,hq,hqg,hrq⟩ := large_geo_prime (Nat.prime_of_mem_primeFactors hp).two_le hr hne2
    have hqs : q ∣ ∑ d ∈ m.divisors, d := by
      rw [Nat.sum_divisors hm0]
      exact (hqg.trans (geom_dvd_geom p hrp)).trans (dvd_prod_of_mem _ hp)
    rw [heq] at hqs
    have hqt : q ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hq.dvd_of_dvd_pow hqs, by omega⟩
    exact (not_lt_of_ge (le_max' _ q hqt)) hrq
  apply pure_of_factors ht
  intro q hq
  have hl : q ≤ r := le_max' _ _ hq
  have hp := (Nat.prime_of_mem_primeFactors hq).two_le
  omega


private theorem square_add_one_not_power_two {p j : ℕ} (hp : 2 ≤ p) (hj : p^2+1 = 2^j) : False := by
  have hj2 : 2 ≤ j := by
    by_contra! h
    interval_cases j <;> norm_num at hj <;> nlinarith
  have hd : 4 ∣ p^2+1 := by rw [hj]; exact pow_dvd_pow 2 hj2
  have hz := Nat.mod_eq_zero_of_dvd hd
  have hr := Nat.mod_lt p (by decide : 0 < 4)
  rw [Nat.add_mod, Nat.pow_mod] at hz
  interval_cases u : p%4 <;> norm_num [u] at hz

/-- Every exponent in the prime factorization is one, and every prime factor is Mersenne. -/
theorem local_factors {m n p : ℕ} (hm : 1 < m) (he : ∑ d ∈ m.divisors, d = m.divisors.card^n)
    (hp : p ∈ m.primeFactors) : m.factorization p = 1 ∧ ∃ e, p = mersenne e := by
  have hm0 : m ≠ 0 := by omega
  have pp := Nat.prime_of_mem_primeFactors hp
  have hp2 := pp.two_le
  have ha0 := pp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
  let k := m.divisors.card.factorization 2
  have ht : m.divisors.card = 2^k := count_power_two hm he
  have hda : m.factorization p+1 ∣ 2^k := by
    rw [← ht, Nat.card_divisors hm0]
    exact dvd_prod_of_mem _ hp
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hda
  have hj0 : j ≠ 0 := by rintro rfl; simp at hj; omega
  have hsig (r : ℕ) (hd : r ∣ m.factorization p+1) : (∑ i ∈ range r, p^i) ∣ 2^(k*n) := by
    rw [pow_mul, ← ht, ← he, Nat.sum_divisors hm0]
    exact (geom_dvd_geom p hd).trans (dvd_prod_of_mem _ hp)
  have h2 : 2 ∣ m.factorization p+1 := hj ▸ dvd_pow_self 2 hj0
  have hp1 : p+1 ∣ 2^(k*n) := by simpa [sum_range_succ, Nat.add_comm] using hsig 2 h2
  obtain ⟨e,_,hpe⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hp1
  refine ⟨?_, e, ?_⟩
  · by_contra ha
    have hj2 : 2 ≤ j := by
      by_contra! h
      have : j = 1 := by omega
      rw [this, pow_one] at hj; omega
    have h4 : 4 ∣ m.factorization p+1 := hj ▸ pow_dvd_pow 2 hj2
    have hpart : p^2+1 ∣ ∑ i ∈ range 4, p^i := by
      refine ⟨p+1, ?_⟩
      simp [sum_range_succ]; ring
    obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hpart.trans (hsig 4 h4))
    exact square_add_one_not_power_two hp2 hl
  · rw [← Nat.add_left_inj (n := 1), succ_mersenne]; exact hpe

/-- Recover the distinct Mersenne exponents from a solution and compare the two powers of two. -/
theorem necessary {m n : ℕ} (hm : 1 < m) (he : ∑ d ∈ m.divisors, d = m.divisors.card^n) :
    ∃ s : Finset ℕ, s.Nonempty ∧ (∀ e ∈ s, (mersenne e).Prime) ∧ ∑ e ∈ s, e = s.card*n := by
  let ex (p : ℕ) := Nat.log 2 (p+1)
  have hfactor := fun p hp => local_factors hm he (p := p) hp
  have inverse (p : ℕ) (hp : p ∈ m.primeFactors) : mersenne (ex p) = p := by
    obtain ⟨e,h⟩ := (hfactor p hp).2
    simp [ex, h, succ_mersenne, Nat.log_pow (by decide : 1 < 2)]
  have inj : Set.InjOn ex (m.primeFactors : Set ℕ) := by
    intro p hp q hq heq
    rw [← inverse _ hp, ← inverse _ hq, heq]
  have hm0 : m ≠ 0 := by omega
  have hsum : ∑ d ∈ m.divisors, d = 2^(∑ p ∈ m.primeFactors, ex p) := by
    rw [Nat.sum_divisors hm0, ← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro p hp
    rw [(hfactor p hp).1, ← succ_mersenne (ex p), inverse p hp]
    simp [sum_range_succ, Nat.add_comm]
  have hcnt : m.divisors.card = 2^m.primeFactors.card := by
    rw [Nat.card_divisors hm0]
    calc
      _ = ∏ _p ∈ m.primeFactors, 2 := prod_congr rfl (fun p hp => by rw [(hfactor p hp).1])
      _ = _ := by simp
  refine ⟨m.primeFactors.image ex, (Nat.nonempty_primeFactors.mpr hm).image ex, ?_, ?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    rw [inverse _ hp]; exact Nat.prime_of_mem_primeFactors hp
  · rw [sum_image (fun _ h _ h' => inj h h'), card_image_of_injOn inj]
    rw [hsum, hcnt, ← pow_mul] at he
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) he

private theorem values_on_set (s : Finset ℕ) (hp : ∀ e ∈ s, (mersenne e).Prime) :
    (∑ d ∈ (∏ e ∈ s, mersenne e).divisors, d) = 2^(∑ e ∈ s,e) ∧
    (∏ e ∈ s, mersenne e).divisors.card = 2^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hpa := hp a (mem_insert_self _ _)
    have hps (e) (he : e ∈ s) := hp e (mem_insert_of_mem he)
    obtain ⟨hs,hc⟩ := ih hps
    have hcop : (mersenne a).Coprime (∏ e ∈ s, mersenne e) := by
      apply hpa.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨e,he,hdiv⟩ := (hpa.prime.dvd_finsetProd_iff _).mp hd
      have hme := (Nat.prime_dvd_prime_iff_eq hpa (hps e he)).mp hdiv
      exact ha (strictMono_mersenne.injective hme ▸ he)
    rw [prod_insert ha, hcop.sum_divisors_mul, hcop.card_divisors_mul, hs, hc,
        sum_insert ha, card_insert_of_notMem ha, pow_add, pow_succ']
    have hdivs := hpa.divisors
    rw [hdivs]
    simp [Ne.symm hpa.ne_one, Nat.add_comm]

/-- Multiplying a finite set of distinct Mersenne primes realizes its mean. -/
theorem sufficient {n : ℕ} {s : Finset ℕ} (hne : s.Nonempty) (hp : ∀ e ∈ s, (mersenne e).Prime)
    (hmean : ∑ e ∈ s, e = s.card*n) :
    ∃ m : ℕ, 1 < m ∧ ∑ d ∈ m.divisors, d = m.divisors.card^n := by
  let m := ∏ e ∈ s, mersenne e
  obtain ⟨hs,hc⟩ := values_on_set s hp
  refine ⟨m, ?_, ?_⟩
  · obtain ⟨e,he⟩ := hne
    have hmpos : 0 < m := Finset.prod_pos (fun e he => (hp e he).pos)
    exact (hp e he).one_lt.trans_le (Nat.le_of_dvd hmpos (dvd_prod_of_mem _ he))
  · dsimp [m]; rw [hs,hc,hmean,pow_mul]

/-- Each one of the positive deviations fits within the sum of all negative deviations. -/
theorem member_le_mean_add_deficits {s exponents : Finset ℕ} {n e : ℕ} (he : e ∈ s)
    (hm : ∑ i ∈ s, i = s.card * n) (hlo : ∀ i ∈ s, i < n → i ∈ exponents) :
    e ≤ n + ∑ i ∈ exponents, (n-i) := by
  have bal : ∑ i ∈ s, (i + (n-i)) = ∑ i ∈ s, (n + (i-n)) :=
    sum_congr rfl (fun i _ => by omega)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hm] at bal
  have member := single_le_sum (f := fun i => i-n) (fun i _ => Nat.zero_le _) he
  have low : ∑ i ∈ s, (n-i) = ∑ i ∈ s.filter (· < n), (n-i) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have : ¬ i < n := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    omega
  have sub : s.filter (· < n) ⊆ exponents := by
    intro i hi
    exact hlo i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have total := sum_le_sum_of_subset_of_nonneg (f := fun i => n-i) sub (fun _ _ _ => Nat.zero_le _)
  have eqs : ∑ i ∈ s, (n-i) = ∑ i ∈ s, (i-n) := Nat.add_left_cancel bal
  have le : e - n ≤ ∑ i ∈ exponents, (n-i) := member.trans (eqs.symm.le.trans (low.le.trans total))
  omega

/-- The conjecture would imply that the Mersenne prime exponents are unbounded. -/
theorem unbounded_exponents (h : ∀ n : ℕ, 2 ≤ n → n ≠ 76 → n ≠ 81 →
    ∃ m : ℕ, 1 < m ∧ ∑ d ∈ m.divisors, d = m.divisors.card ^ n) (b : ℕ) :
    ∃ e > b, (mersenne e).Prime := by
  obtain ⟨m,hm,he⟩ := h (b+82) (by omega) (by omega) (by omega)
  obtain ⟨s,hs,hp,hmean⟩ := necessary hm he
  by_contra! hl
  have hall : ∀ e ∈ s, e ≤ b := by
    intro e he
    by_contra! hgt
    exact hl e hgt (hp e he)
  have hle := Finset.sum_le_sum hall
  simp only [Finset.sum_const, nsmul_eq_mul, hmean] at hle
  have hc := Finset.card_pos.mpr hs
  nlinarith

/-- If all the proposed powers are attained, any catalogue of k exponents misses a
    Mersenne-prime exponent at most (k+1)(2^k+4). A catalogue has only 2^k subsets. -/
theorem exponent_outside_catalogue (h : ∀ n : ℕ, 2 ≤ n → n ≠ 76 → n ≠ 81 →
    ∃ m : ℕ, 1 < m ∧ ∑ d ∈ m.divisors, d = m.divisors.card^n) (c : Finset ℕ) :
    ∃ e ≤ (c.card+1)*(2^c.card+4), e ∉ c ∧ (mersenne e).Prime := by
  let L := 2^c.card + 4
  let banned : Finset ℕ := {0,1,76,81}
  let domain := range (L+1) \ banned
  let means := c.powerset.image (fun s => (∑ i ∈ s, i)/s.card)
  have hbig : 2^c.card < domain.card := by
    have hf : banned.card = 4 := by decide
    have hc := card_le_card_sdiff_add_card (s := range (L+1)) (t := banned)
    change (range (L+1)).card ≤ domain.card + banned.card at hc
    rw [card_range,hf] at hc
    dsimp [L] at hc; omega
  have hsmall : means.card ≤ 2^c.card := by
    calc
      means.card ≤ c.powerset.card := card_image_le
      _ = 2^c.card := card_powerset c
  by_contra! hb
  have incl : domain ⊆ means := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hn
    have hle : n ≤ L := by have := mem_range.mp h1; omega
    simp [banned] at h2
    have hnlo : 2 ≤ n := by omega
    obtain ⟨m,hm,he⟩ := h n hnlo (by omega) (by omega)
    obtain ⟨s,hs,hp,hmean⟩ := necessary hm he
    have hbudget : n ≤ (c.card+1)*L := by
      apply hle.trans
      simpa only [one_mul] using Nat.mul_le_mul_right L (show 1 ≤ c.card+1 by omega)
    have low : ∀ i ∈ s, i < n → i ∈ c := by
      intro i hi hil
      by_contra hbad
      exact hb i (hil.le.trans hbudget) hbad (hp i hi)
    have hsum : ∑ i ∈ c, (n-i) ≤ c.card*n := by
      simpa using sum_le_sum (s := c) (g := fun _ => n) (fun i _ => Nat.sub_le n i)
    have sub : s ⊆ c := by
      intro e he
      by_contra hbad
      apply hb e _ hbad (hp e he)
      calc
        e ≤ n + ∑ i ∈ c, (n-i) := member_le_mean_add_deficits he hmean low
        _ ≤ n + c.card*n := Nat.add_le_add_left hsum _
        _ = (c.card+1)*n := by ring
        _ ≤ (c.card+1)*L := Nat.mul_le_mul_left _ hle
    exact mem_image.mpr ⟨s,mem_powerset.mpr sub,by rw [hmean,Nat.mul_div_cancel_left _ (card_pos.mpr hs)]⟩
  exact (not_lt_of_ge ((card_le_card incl).trans hsmall)) hbig

/-- Both exceptional powers are impossible. -/
def H1 : Prop := ∀ n : ℕ, n = 76 ∨ n = 81 →
  ¬ ∃ m : ℕ, 1 < m ∧ ∑ d ∈ m.divisors, d = m.divisors.card ^ n

/-- The finite range covered by the first 27 Mersenne primes. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 14263 → n ≠ 76 → n ≠ 81 →
  ∃ s : Finset ℕ, s.Nonempty ∧ (∀ e ∈ s, (mersenne e).Prime) ∧ ∑ e ∈ s, e = s.card * n

/-- The remaining unbounded representation problem. -/
def H3 : Prop := ∀ n : ℕ, 14263 < n →
  ∃ s : Finset ℕ, s.Nonempty ∧ (∀ e ∈ s, (mersenne e).Prime) ∧ ∑ e ∈ s, e = s.card * n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a349837.main := by
  intro hbad hfinite hrest n hn
  constructor
  · intro hex
    exact ⟨fun h => hbad n (Or.inl h) hex, fun h => hbad n (Or.inr h) hex⟩
  · rintro ⟨h76,h81⟩
    have hw := if h : n ≤ 14263 then hfinite n hn h h76 h81 else hrest n (by omega)
    obtain ⟨s,hs,hp,hm⟩ := hw
    exact sufficient hs hp hm

end OMA.R_oeis_a349837_R1
