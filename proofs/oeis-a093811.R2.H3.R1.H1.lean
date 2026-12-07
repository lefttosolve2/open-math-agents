import OMAReductions.R_oeis_a093811_R2_H3_R1

-- Step oeis-a093811.R2.H3.R1.H1: hypothesis H1 of reduction oeis-a093811.R2.H3.R1
-- Credit: @para1lel
-- H1 := recordAt (10 ^ 5 - 2)

namespace OMA.P_oeis_a093811_R2_H3_R1_H1

open OMA.S_oeis_a093811 Finset

private def dprodFast (n : ℕ) : ℕ :=
  if n < 10 then n
  else if n < 100 then (n % 10) * (n / 10)
  else if n < 1000 then (n % 10) * ((n / 10) % 10) * (n / 100)
  else if n < 10000 then (n % 10) * ((n / 10) % 10) * ((n / 100) % 10) * (n / 1000)
  else (n % 10) * ((n / 10) % 10) * ((n / 100) % 10) * ((n / 1000) % 10) * (n / 10000)

private lemma digits_prod_eq_of_lt_ten {n : ℕ} (h0 : 0 < n) (h10 : n < 10) :
    (Nat.digits 10 n).prod = n := by
  rw [Nat.digits_of_lt 10 n h0.ne' h10]
  simp

private lemma digits_prod_step {n : ℕ} (h10 : 10 ≤ n) :
    (Nat.digits 10 n).prod = (n % 10) * (Nat.digits 10 (n / 10)).prod := by
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n)]
  simp

private lemma dprodFast_eq {n : ℕ} (h0 : 0 < n) (hlt : n < 100000) :
    dprodFast n = (Nat.digits 10 n).prod := by
  unfold dprodFast
  split_ifs with h1 h2 h3 h4
  · exact (digits_prod_eq_of_lt_ten h0 h1).symm
  · rw [digits_prod_step (by omega), digits_prod_eq_of_lt_ten (by omega) (by omega)]
  · rw [digits_prod_step (by omega), digits_prod_step (by omega),
      digits_prod_eq_of_lt_ten (by omega) (by omega)]
    have hdiv : n / 10 / 10 = n / 100 := by omega
    rw [hdiv, mul_assoc]
  · rw [digits_prod_step (by omega), digits_prod_step (by omega),
      digits_prod_step (by omega), digits_prod_eq_of_lt_ten (by omega) (by omega)]
    have h1' : n / 10 / 10 = n / 100 := by omega
    have h2' : n / 100 / 10 = n / 1000 := by omega
    rw [h1', h2']
    ring
  · rw [digits_prod_step (by omega), digits_prod_step (by omega),
      digits_prod_step (by omega), digits_prod_step (by omega),
      digits_prod_eq_of_lt_ten (by omega) (by omega)]
    have h1' : n / 10 / 10 = n / 100 := by omega
    have h2' : n / 100 / 10 = n / 1000 := by omega
    have h3' : n / 1000 / 10 = n / 10000 := by omega
    rw [h1', h2', h3']
    ring

private lemma digits_prod_le_self : ∀ n : ℕ, 0 < n → (Nat.digits 10 n).prod ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h0
    by_cases h10 : n < 10
    · rw [digits_prod_eq_of_lt_ten h0 h10]
    · rw [digits_prod_step (by omega)]
      have hdiv_lt : n / 10 < n := Nat.div_lt_self h0 (by decide)
      have hdiv_pos : 0 < n / 10 := by omega
      have hrec := ih (n / 10) hdiv_lt hdiv_pos
      have hmod : n % 10 ≤ 9 := by omega
      calc
        (n % 10) * (Nat.digits 10 (n / 10)).prod
            ≤ 9 * (n / 10) := Nat.mul_le_mul hmod hrec
        _ ≤ n := by omega

private def sig (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

private lemma sig_eq_sigma (n : ℕ) : sig n = ArithmeticFunction.sigma 1 n := by
  simp [sig, ArithmeticFunction.sigma_apply]

private lemma sig_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sig (a * b) = sig a * sig b := by
  rw [sig_eq_sigma, sig_eq_sigma, sig_eq_sigma]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sig_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sig (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  simp [sig, Nat.sum_divisors_prime_pow hp]

private def stripPrime (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, r, _, s => (r, s)
  | fuel + 1, r, pw, s =>
    if r % p = 0 then stripPrime p fuel (r / p) (pw * p) (s + pw * p)
    else (r, s)

private lemma stripPrime_spec (p : ℕ) (hp : p.Prime) :
    ∀ (fuel k r : ℕ), 0 < r → r < p ^ (fuel + 1) →
      let res := stripPrime p fuel r (p ^ k) (∑ i ∈ Finset.range (k + 1), p ^ i)
      0 < res.1 ∧ res.1 ∣ r ∧ res.1 ≤ r ∧ ¬ p ∣ res.1 ∧
        sig (p ^ k * r) = res.2 * sig res.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k r hr hlt
    have hndvd : ¬ p ∣ r := by
      intro hd
      have hle : p ≤ r := Nat.le_of_dvd hr hd
      simp only [zero_add, pow_one] at hlt
      omega
    have hcop : Nat.Coprime (p ^ k) r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
    refine ⟨hr, dvd_refl r, le_rfl, hndvd, ?_⟩
    rw [sig_mul_coprime hcop, sig_prime_pow hp]
    rfl
  | succ fuel ih =>
    intro k r hr hlt
    dsimp only [stripPrime]
    split_ifs with hmod
    · have hdvd : p ∣ r := Nat.dvd_of_mod_eq_zero hmod
      have hppos : 0 < p := hp.pos
      have hr'pos : 0 < r / p := Nat.div_pos (Nat.le_of_dvd hr hdvd) hppos
      have hr'lt : r / p < p ^ (fuel + 1) := by
        rw [Nat.div_lt_iff_lt_mul hppos]
        simpa [pow_succ] using hlt
      have hsum : (∑ i ∈ Finset.range (k + 1), p ^ i) + p ^ k * p =
          ∑ i ∈ Finset.range (k + 2), p ^ i := by
        symm
        rw [Finset.sum_range_succ, pow_succ]
      have hpow : p ^ k * p = p ^ (k + 1) := (pow_succ p k).symm
      rw [hsum, hpow]
      have hrec := ih (k + 1) (r / p) hr'pos hr'lt
      refine ⟨hrec.1, hrec.2.1.trans (Nat.div_dvd_of_dvd hdvd),
        hrec.2.2.1.trans (Nat.div_le_self r p), hrec.2.2.2.1, ?_⟩
      have heq : p ^ k * r = p ^ (k + 1) * (r / p) := by
        calc
          p ^ k * r = p ^ k * (p * (r / p)) := by rw [Nat.mul_div_cancel' hdvd]
          _ = p ^ (k + 1) * (r / p) := by rw [pow_succ, mul_assoc]
      rw [heq]
      exact hrec.2.2.2.2
    · have hndvd : ¬ p ∣ r := fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
      have hcop : Nat.Coprime (p ^ k) r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      refine ⟨hr, dvd_refl r, le_rfl, hndvd, ?_⟩
      rw [sig_mul_coprime hcop, sig_prime_pow hp]

private lemma stripPrime_start {p fuel r : ℕ} (hp : p.Prime) (hr : 0 < r) (hlt : r < p ^ (fuel + 1)) :
    let res := stripPrime p fuel r 1 1
    0 < res.1 ∧ res.1 ∣ r ∧ res.1 ≤ r ∧ ¬ p ∣ res.1 ∧ sig r = res.2 * sig res.1 := by
  simpa using stripPrime_spec p hp fuel 0 r hr hlt

private lemma sig_prime_pow_bound {p : ℕ} (hp : p.Prime) (h13 : 13 ≤ p) (e : ℕ) :
    12 * sig (p ^ e) ≤ 13 * p ^ e := by
  rw [sig_prime_pow hp]
  have hgeom : (p - 1) * ∑ i ∈ Finset.range (e + 1), p ^ i = p ^ (e + 1) - 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
      have hmul : (p - 1) * p ^ (e + 1) = p ^ (e + 1 + 1) - p ^ (e + 1) := by
        rw [Nat.sub_mul, one_mul, ← pow_succ']
      have hle : p ^ (e + 1) ≤ p ^ (e + 1 + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
  have hp1 : 0 < p - 1 := by omega
  have h1 : 12 * ((p - 1) * ∑ i ∈ Finset.range (e + 1), p ^ i) ≤ 12 * (p * p ^ e) := by
    rw [hgeom, pow_succ']
    exact Nat.mul_le_mul_left 12 (Nat.sub_le _ 1)
  have h2 : 12 * (p * p ^ e) ≤ 13 * ((p - 1) * p ^ e) := by
    have hc : 12 * p ≤ 13 * (p - 1) := by omega
    calc
      12 * (p * p ^ e) = (12 * p) * p ^ e := by ring
      _ ≤ (13 * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ hc
      _ = 13 * ((p - 1) * p ^ e) := by ring
  have h3 : (p - 1) * (12 * ∑ i ∈ Finset.range (e + 1), p ^ i) ≤
      (p - 1) * (13 * p ^ e) := by
    calc
      (p - 1) * (12 * ∑ i ∈ Finset.range (e + 1), p ^ i)
          = 12 * ((p - 1) * ∑ i ∈ Finset.range (e + 1), p ^ i) := by ring
      _ ≤ 13 * ((p - 1) * p ^ e) := h1.trans h2
      _ = (p - 1) * (13 * p ^ e) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hp1

private lemma sig_rough_bound {r t : ℕ} (hr : 0 < r)
    (hmin : ∀ p ∈ r.primeFactors, 13 ≤ p) (hlt : r < 13 ^ (t + 1)) :
    12 ^ t * sig r ≤ 13 ^ t * r := by
  let S := r.primeFactors
  have hcard : S.card ≤ t := by
    have hpow : 13 ^ S.card < 13 ^ (t + 1) := by
      calc
        13 ^ S.card = ∏ _p ∈ S, 13 := by simp
        _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => hmin p hp
        _ ≤ r := Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)
        _ < 13 ^ (t + 1) := hlt
    have hlt' : S.card < t + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 13)).mp hpow
    omega
  have hsig_prod : sig r = ∏ p ∈ S, sig (p ^ (r.factorization p)) := by
    rw [sig_eq_sigma, ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hr.ne']
    apply Finset.prod_congr r.support_factorization
    intro p _
    rw [sig_eq_sigma]
  have hmain : 12 ^ S.card * sig r ≤ 13 ^ S.card * r := by
    calc
      12 ^ S.card * sig r
          = (∏ _p ∈ S, 12) * ∏ p ∈ S, sig (p ^ (r.factorization p)) := by rw [hsig_prod]; simp
      _ = ∏ p ∈ S, (12 * sig (p ^ (r.factorization p))) := by rw [Finset.prod_mul_distrib]
      _ ≤ ∏ p ∈ S, (13 * p ^ (r.factorization p)) :=
        Finset.prod_le_prod' fun p hp =>
          sig_prime_pow_bound (Nat.prime_of_mem_primeFactors hp) (hmin p hp) _
      _ = (∏ _p ∈ S, 13) * ∏ p ∈ S, p ^ (r.factorization p) := by rw [Finset.prod_mul_distrib]
      _ = 13 ^ S.card * r := by
        simp only [Finset.prod_const]
        congr 1
        exact (Nat.prod_primeFactors_pow_factorization hr.ne').symm
  have hpow_le : 12 ^ (t - S.card) ≤ 13 ^ (t - S.card) :=
    Nat.pow_le_pow_left (by decide) _
  have ht : S.card + (t - S.card) = t := by omega
  calc
    12 ^ t * sig r = 12 ^ (t - S.card) * (12 ^ S.card * sig r) := by
      rw [← mul_assoc, ← pow_add, Nat.add_comm, ht]
    _ ≤ 13 ^ (t - S.card) * (13 ^ S.card * r) := Nat.mul_le_mul hpow_le hmain
    _ = 13 ^ t * r := by rw [← mul_assoc, ← pow_add, Nat.add_comm, ht]

private def sigUB (m : ℕ) : ℕ :=
  let (r1, s1) := stripPrime 2 17 m 1 1
  let (r2, s2) := stripPrime 3 11 r1 1 1
  let (r3, s3) := stripPrime 5 8 r2 1 1
  let (r4, s4) := stripPrime 7 6 r3 1 1
  let (r5, s5) := stripPrime 11 5 r4 1 1
  let s := s1 * s2 * s3 * s4 * s5
  if r5 = 1 then s
  else if r5 < 169 then (s * r5 * 13) / 12
  else if r5 < 2197 then (s * r5 * 169) / 144
  else if r5 < 28561 then (s * r5 * 2197) / 1728
  else (s * r5 * 28561) / 20736

private lemma prime_ge_13 {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) (h11 : p ≠ 11) : 13 ≤ p := by
  by_contra hlt
  push Not at hlt
  interval_cases p <;> first | omega | exact absurd hp (by decide)

private lemma sig_le_sigUB {m : ℕ} (hm0 : 0 < m) (hmlt : m < 99998) : sig m ≤ sigUB m := by
  unfold sigUB
  have h1 := stripPrime_start (p := 2) (fuel := 17) (r := m) (by decide) hm0 (by omega)
  rcases h1def : stripPrime 2 17 m 1 1 with ⟨r1, s1⟩
  rw [h1def] at h1
  rcases h1 with ⟨hr1pos, hr1dvd, hr1le, hnd2, hsig1⟩
  have h2 := stripPrime_start (p := 3) (fuel := 11) (r := r1) (by decide) hr1pos (by omega)
  rcases h2def : stripPrime 3 11 r1 1 1 with ⟨r2, s2⟩
  rw [h2def] at h2
  rcases h2 with ⟨hr2pos, hr2dvd, hr2le, hnd3, hsig2⟩
  have h3 := stripPrime_start (p := 5) (fuel := 8) (r := r2) (by decide) hr2pos (by omega)
  rcases h3def : stripPrime 5 8 r2 1 1 with ⟨r3, s3⟩
  rw [h3def] at h3
  rcases h3 with ⟨hr3pos, hr3dvd, hr3le, hnd5, hsig3⟩
  have h4 := stripPrime_start (p := 7) (fuel := 6) (r := r3) (by decide) hr3pos (by omega)
  rcases h4def : stripPrime 7 6 r3 1 1 with ⟨r4, s4⟩
  rw [h4def] at h4
  rcases h4 with ⟨hr4pos, hr4dvd, hr4le, hnd7, hsig4⟩
  have h5 := stripPrime_start (p := 11) (fuel := 5) (r := r4) (by decide) hr4pos (by omega)
  rcases h5def : stripPrime 11 5 r4 1 1 with ⟨r5, s5⟩
  rw [h5def] at h5
  rcases h5 with ⟨hr5pos, hr5dvd, hr5le, hnd11, hsig5⟩
  set s := s1 * s2 * s3 * s4 * s5
  have hsig_eq : sig m = s * sig r5 := by
    rw [hsig1, hsig2, hsig3, hsig4, hsig5]
    dsimp only [s]
    ring
  have hmin : ∀ p ∈ r5.primeFactors, 13 ≤ p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd5 : p ∣ r5 := Nat.dvd_of_mem_primeFactors hp
    have hd4 : p ∣ r4 := hd5.trans hr5dvd
    have hd3 : p ∣ r3 := hd4.trans hr4dvd
    have hd2 : p ∣ r2 := hd3.trans hr3dvd
    have hd1 : p ∣ r1 := hd2.trans hr2dvd
    exact prime_ge_13 hprime
      (fun h => hnd2 (h ▸ hd1))
      (fun h => hnd3 (h ▸ hd2))
      (fun h => hnd5 (h ▸ hd3))
      (fun h => hnd7 (h ▸ hd4))
      (fun h => hnd11 (h ▸ hd5))
  simp only [h2def, h3def, h4def, h5def]
  change sig m ≤ if r5 = 1 then s
    else if r5 < 169 then (s * r5 * 13) / 12
    else if r5 < 2197 then (s * r5 * 169) / 144
    else if r5 < 28561 then (s * r5 * 2197) / 1728
    else (s * r5 * 28561) / 20736
  rw [hsig_eq]
  split_ifs with hr5_1 hr5_2 hr5_3 hr5_4
  · rw [hr5_1]
    simp [sig]
  · have hb := sig_rough_bound (t := 1) hr5pos hmin (by omega)
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 12)]
    calc
      s * sig r5 * 12 = s * (12 ^ 1 * sig r5) := by ring
      _ ≤ s * (13 ^ 1 * r5) := Nat.mul_le_mul_left s hb
      _ = s * r5 * 13 := by ring
  · have hb := sig_rough_bound (t := 2) hr5pos hmin (by omega)
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 144)]
    calc
      s * sig r5 * 144 = s * (12 ^ 2 * sig r5) := by ring
      _ ≤ s * (13 ^ 2 * r5) := Nat.mul_le_mul_left s hb
      _ = s * r5 * 169 := by ring
  · have hb := sig_rough_bound (t := 3) hr5pos hmin (by omega)
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 1728)]
    calc
      s * sig r5 * 1728 = s * (12 ^ 3 * sig r5) := by ring
      _ ≤ s * (13 ^ 3 * r5) := Nat.mul_le_mul_left s hb
      _ = s * r5 * 2197 := by ring
  · have hb := sig_rough_bound (t := 4) hr5pos hmin (by omega)
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 20736)]
    calc
      s * sig r5 * 20736 = s * (12 ^ 4 * sig r5) := by ring
      _ ≤ s * (13 ^ 4 * r5) := Nat.mul_le_mul_left s hb
      _ = s * r5 * 28561 := by ring

private def savingsAux (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | q + 1, acc =>
    let acc' :=
      if m % (q + 1) = 0 then
        let d := m / (q + 1)
        acc + (d - dprodFast d)
      else acc
    savingsAux m q acc'

private lemma savingsAux_eq (m : ℕ) : ∀ (k acc : ℕ),
    savingsAux m k acc = acc + ∑ q ∈ Finset.Icc 1 k,
      if m % q = 0 then (m / q) - dprodFast (m / q) else 0 := by
  intro k
  induction k with
  | zero =>
    intro acc
    simp [savingsAux]
  | succ k ih =>
    intro acc
    dsimp only [savingsAux]
    rw [ih]
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    split_ifs <;> omega

private lemma dps_add_savings_le_sig {m k : ℕ} (hm0 : 0 < m) (hmlt : m < 100000) :
    digitProductSum m + savingsAux m k 0 ≤ sig m := by
  rw [savingsAux_eq, zero_add]
  let Q := (Finset.Icc 1 k).filter (fun q => m % q = 0)
  have hsumQ : (∑ q ∈ Finset.Icc 1 k, if m % q = 0 then (m / q) - dprodFast (m / q) else 0) =
      ∑ q ∈ Q, ((m / q) - (Nat.digits 10 (m / q)).prod) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    split_ifs with hmod
    · have hdvd : q ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
      have hdpos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm0 hdvd) hqpos
      have hdlt : m / q < 100000 := (Nat.div_le_self m q).trans_lt hmlt
      rw [dprodFast_eq hdpos hdlt]
    · rfl
  rw [hsumQ]
  have hinj : Set.InjOn (fun q => m / q) (Q : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    dsimp only at heq
    have hd1 : q1 ∣ m := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hq1).2
    have hd2 : q2 ∣ m := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hq2).2
    have hq1p : 0 < q1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).1
    have hd1p : 0 < m / q1 := Nat.div_pos (Nat.le_of_dvd hm0 hd1) hq1p
    have hmul : q1 * (m / q1) = q2 * (m / q1) := by
      rw [Nat.mul_div_cancel' hd1, heq, Nat.mul_div_cancel' hd2]
    exact Nat.eq_of_mul_eq_mul_right hd1p hmul
  have hsub : Q.image (fun q => m / q) ⊆ m.divisors := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
    have hdvd : q ∣ m := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hq).2
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0.ne'⟩
  have himg : ∑ q ∈ Q, ((m / q) - (Nat.digits 10 (m / q)).prod) =
      ∑ d ∈ Q.image (fun q => m / q), (d - (Nat.digits 10 d).prod) :=
    (Finset.sum_image (f := fun d => d - (Nat.digits 10 d).prod) hinj).symm
  rw [himg]
  have hle_all : ∑ d ∈ Q.image (fun q => m / q), (d - (Nat.digits 10 d).prod) ≤
      ∑ d ∈ m.divisors, (d - (Nat.digits 10 d).prod) :=
    Finset.sum_le_sum_of_subset hsub
  have hadd : digitProductSum m + ∑ d ∈ m.divisors, (d - (Nat.digits 10 d).prod) = sig m := by
    unfold digitProductSum sig
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hdp := digits_prod_le_self d (Nat.pos_of_mem_divisors hd)
    omega
  omega

private def exactDPSAux (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let d := k + 1
    let acc' :=
      if m % d = 0 then
        let q := m / d
        if d < q then acc + dprodFast d + dprodFast q
        else if d = q then acc + dprodFast d
        else acc
      else acc
    exactDPSAux m k acc'

private lemma exactDPSAux_eq (m : ℕ) : ∀ (k acc : ℕ),
    exactDPSAux m k acc = acc + ∑ d ∈ Finset.Icc 1 k,
      if m % d = 0 then
        if d < m / d then dprodFast d + dprodFast (m / d)
        else if d = m / d then dprodFast d
        else 0
      else 0 := by
  intro k
  induction k with
  | zero =>
    intro acc
    simp [exactDPSAux]
  | succ k ih =>
    intro acc
    dsimp only [exactDPSAux]
    rw [ih]
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    split_ifs <;> omega

private lemma dps_le_exactDPS {m : ℕ} (hm0 : 0 < m) (hmlt : m < 99998) :
    digitProductSum m ≤ exactDPSAux m 316 0 := by
  rw [exactDPSAux_eq, zero_add]
  unfold digitProductSum
  let A := m.divisors.filter (fun d => d ≤ m / d)
  let B := m.divisors.filter (fun d => m / d < d)
  have hsplit : ∑ d ∈ m.divisors, (Nat.digits 10 d).prod =
      (∑ d ∈ A, (Nat.digits 10 d).prod) + (∑ d ∈ B, (Nat.digits 10 d).prod) := by
    have := (Finset.sum_filter_add_sum_filter_not m.divisors (fun d => d ≤ m / d)
      (fun d => (Nat.digits 10 d).prod)).symm
    simpa only [A, B, not_le] using this
  rw [hsplit]
  have hA_sub : A ⊆ Finset.Icc 1 316 := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdiv, hle⟩
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hdiv
    have hsq : d * d ≤ m := by
      calc
        d * d ≤ d * (m / d) := Nat.mul_le_mul_left d hle
        _ = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdiv)
    have hd316 : d ≤ 316 := by nlinarith
    exact Finset.mem_Icc.mpr ⟨hdpos, hd316⟩
  have hB_map : ∑ x ∈ B, (Nat.digits 10 x).prod =
      ∑ d ∈ B.image (fun x => m / x), (Nat.digits 10 (m / d)).prod := by
    have hinj : Set.InjOn (fun x => m / x) (B : Set ℕ) := by
      intro x1 hx1 x2 hx2 heq
      dsimp only at heq
      have hd1 : x1 ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx1).1
      have hd2 : x2 ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx2).1
      have hx1p : 0 < x1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hx1).1
      have hqp : 0 < m / x1 := Nat.div_pos (Nat.le_of_dvd hm0 hd1) hx1p
      have hmul : x1 * (m / x1) = x2 * (m / x1) := by
        rw [Nat.mul_div_cancel' hd1, heq, Nat.mul_div_cancel' hd2]
      exact Nat.eq_of_mul_eq_mul_right hqp hmul
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro x hx
    have hd : x ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx).1
    have hdiv_inv : m / (m / x) = x := Nat.div_div_self hd hm0.ne'
    rw [hdiv_inv]
  let B' := B.image (fun x => m / x)
  have hB'_sub : B' ⊆ Finset.Icc 1 316 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hdiv, hlt⟩
    have hxdiv : x ∣ m := Nat.dvd_of_mem_divisors hdiv
    have hxpos : 0 < x := Nat.pos_of_mem_divisors hdiv
    have hdpos : 0 < m / x := Nat.div_pos (Nat.le_of_dvd hm0 hxdiv) hxpos
    have hsq : (m / x) * (m / x) < m := by
      calc
        (m / x) * (m / x) < (m / x) * x := Nat.mul_lt_mul_of_pos_left hlt hdpos
        _ = m := Nat.div_mul_cancel hxdiv
    have hd316 : m / x ≤ 316 := by nlinarith
    exact Finset.mem_Icc.mpr ⟨hdpos, hd316⟩
  rw [hB_map]
  have hA_eq : ∑ d ∈ A, (Nat.digits 10 d).prod =
      ∑ d ∈ Finset.Icc 1 316, if d ∈ A then (Nat.digits 10 d).prod else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hA_sub h, h⟩, fun h => h.2⟩
  have hB'_eq : ∑ d ∈ B', (Nat.digits 10 (m / d)).prod =
      ∑ d ∈ Finset.Icc 1 316, if d ∈ B' then (Nat.digits 10 (m / d)).prod else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hB'_sub h, h⟩, fun h => h.2⟩
  rw [hA_eq, hB'_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdlt : d < 100000 := by
    have := (Finset.mem_Icc.mp hd).2
    omega
  by_cases hmod : m % d = 0
  · have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
    have hqpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm0 hdvd) hdpos
    have hqlt : m / d < 100000 := (Nat.div_le_self m d).trans_lt (by omega)
    have hdp1 : dprodFast d = (Nat.digits 10 d).prod := dprodFast_eq hdpos hdlt
    have hdp2 : dprodFast (m / d) = (Nat.digits 10 (m / d)).prod := dprodFast_eq hqpos hqlt
    have hmemA : d ∈ A ↔ d ≤ m / d := by
      simp [A, Nat.mem_divisors, hdvd, hm0.ne']
    have hmemB' : d ∈ B' ↔ d < m / d := by
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨x, hx, hxd⟩
        rcases Finset.mem_filter.mp hx with ⟨hxdiv, hxlt⟩
        have hxdvd : x ∣ m := Nat.dvd_of_mem_divisors hxdiv
        have hinv : m / d = x := by rw [← hxd, Nat.div_div_self hxdvd hm0.ne']
        omega
      · intro hlt
        refine Finset.mem_image.mpr ⟨m / d, ?_, Nat.div_div_self hdvd hm0.ne'⟩
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0.ne'⟩, ?_⟩
        rw [Nat.div_div_self hdvd hm0.ne']
        exact hlt
    simp only [hmod, ↓reduceIte, hdp1, hdp2, hmemA, hmemB']
    split_ifs <;> omega
  · have hndvd : ¬ d ∣ m := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
    have hnotA : d ∉ A := fun h => hndvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h).1)
    have hnotB' : d ∉ B' := by
      intro h
      rcases Finset.mem_image.mp h with ⟨x, hx, hxd⟩
      have hxdvd : x ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx).1
      exact hndvd (hxd ▸ Nat.div_dvd_of_dvd hxdvd)
    simp [hmod, hnotA, hnotB']

private def checkOne (m : ℕ) : Bool :=
  if m = 0 then true
  else
    let ub := sigUB m
    if ub < 78735 then true
    else if ub < 78735 + savingsAux m 1 0 then true
    else if ub < 78735 + savingsAux m 2 0 then true
    else if ub < 78735 + savingsAux m 15 0 then true
    else exactDPSAux m 316 0 < 78735

private lemma checkOne_sound {m : ℕ} (hm0 : 0 < m) (hmlt : m < 99998) (h : checkOne m = true) :
    digitProductSum m < 78735 := by
  have hmne : m ≠ 0 := hm0.ne'
  have hmlt' : m < 100000 := by omega
  have hsig : sig m ≤ sigUB m := sig_le_sigUB hm0 hmlt
  unfold checkOne at h
  simp only [hmne, ↓reduceIte] at h
  split_ifs at h with h0 h1 h2 h15
  · have hle : digitProductSum m ≤ sig m := by
      have := dps_add_savings_le_sig (k := 0) hm0 hmlt'
      simp [savingsAux] at this
      exact this
    omega
  · have := dps_add_savings_le_sig (k := 1) hm0 hmlt'
    omega
  · have := dps_add_savings_le_sig (k := 2) hm0 hmlt'
    omega
  · have := dps_add_savings_le_sig (k := 15) hm0 hmlt'
    omega
  · have hlt : exactDPSAux m 316 0 < 78735 := of_decide_eq_true h
    exact (dps_le_exactDPS hm0 hmlt).trans_lt hlt

private def checkRange (base : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkOne (base + n) && checkRange base n

private lemma checkRange_sound (base : ℕ) :
    ∀ n : ℕ, checkRange base n = true → ∀ k < n, checkOne (base + k) = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact checkRange_sound base n h.2 k hlt
    · exact h.1

private def checkBlocks (base stride : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => checkRange (base + b * stride) stride && checkBlocks base stride b

private lemma checkBlocks_sound (base stride : ℕ) (hstride : 0 < stride) :
    ∀ b : ℕ, checkBlocks base stride b = true → ∀ k < b * stride, checkOne (base + k) = true
  | 0, _, _, hk => by simp at hk
  | b + 1, h, k, hk => by
    simp only [checkBlocks, Bool.and_eq_true] at h
    by_cases hlt : k < b * stride
    · exact checkBlocks_sound base stride hstride b h.2 k hlt
    · have hksub : k - b * stride < stride := by
        have : (b + 1) * stride = b * stride + stride := by ring
        omega
      have heq : base + k = (base + b * stride) + (k - b * stride) := by omega
      rw [heq]
      exact checkRange_sound (base + b * stride) stride h.1 (k - b * stride) hksub

private lemma blk0 : checkBlocks 0 1000 10 = true := by decide +kernel
private lemma blk1 : checkBlocks 10000 1000 10 = true := by decide +kernel
private lemma blk2 : checkBlocks 20000 1000 10 = true := by decide +kernel
private lemma blk3 : checkBlocks 30000 1000 10 = true := by decide +kernel
private lemma blk4 : checkBlocks 40000 1000 10 = true := by decide +kernel
private lemma blk5 : checkBlocks 50000 1000 10 = true := by decide +kernel
private lemma blk6 : checkBlocks 60000 1000 10 = true := by decide +kernel
private lemma blk7 : checkBlocks 70000 1000 10 = true := by decide +kernel
private lemma blk8 : checkBlocks 80000 1000 10 = true := by decide +kernel
private lemma blk9a : checkBlocks 90000 1000 9 = true := by decide +kernel
private lemma blk9b : checkRange 99000 998 = true := by decide +kernel

private lemma all_checkOne {m : ℕ} (hmlt : m < 99998) : checkOne m = true := by
  by_cases h0 : m < 10000
  · simpa using checkBlocks_sound 0 1000 (by decide) 10 blk0 m h0
  by_cases h1 : m < 20000
  · have := checkBlocks_sound 10000 1000 (by decide) 10 blk1 (m - 10000) (by omega)
    simpa [show 10000 + (m - 10000) = m by omega] using this
  by_cases h2 : m < 30000
  · have := checkBlocks_sound 20000 1000 (by decide) 10 blk2 (m - 20000) (by omega)
    simpa [show 20000 + (m - 20000) = m by omega] using this
  by_cases h3 : m < 40000
  · have := checkBlocks_sound 30000 1000 (by decide) 10 blk3 (m - 30000) (by omega)
    simpa [show 30000 + (m - 30000) = m by omega] using this
  by_cases h4 : m < 50000
  · have := checkBlocks_sound 40000 1000 (by decide) 10 blk4 (m - 40000) (by omega)
    simpa [show 40000 + (m - 40000) = m by omega] using this
  by_cases h5 : m < 60000
  · have := checkBlocks_sound 50000 1000 (by decide) 10 blk5 (m - 50000) (by omega)
    simpa [show 50000 + (m - 50000) = m by omega] using this
  by_cases h6 : m < 70000
  · have := checkBlocks_sound 60000 1000 (by decide) 10 blk6 (m - 60000) (by omega)
    simpa [show 60000 + (m - 60000) = m by omega] using this
  by_cases h7 : m < 80000
  · have := checkBlocks_sound 70000 1000 (by decide) 10 blk7 (m - 70000) (by omega)
    simpa [show 70000 + (m - 70000) = m by omega] using this
  by_cases h8 : m < 90000
  · have := checkBlocks_sound 80000 1000 (by decide) 10 blk8 (m - 80000) (by omega)
    simpa [show 80000 + (m - 80000) = m by omega] using this
  by_cases h9 : m < 99000
  · have := checkBlocks_sound 90000 1000 (by decide) 9 blk9a (m - 90000) (by omega)
    simpa [show 90000 + (m - 90000) = m by omega] using this
  · have := checkRange_sound 99000 998 blk9b (m - 99000) (by omega)
    simpa [show 99000 + (m - 99000) = m by omega] using this

private lemma dps_99998_ge : 78735 ≤ digitProductSum 99998 := by
  unfold digitProductSum
  have hsub : ({1, 2, 49999, 99998} : Finset ℕ) ⊆ (99998 : ℕ).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      exact Nat.mem_divisors.mpr ⟨by decide, by decide⟩
  have hval : ∑ d ∈ ({1, 2, 49999, 99998} : Finset ℕ), (Nat.digits 10 d).prod = 78735 := by
    decide
  rw [← hval]
  exact Finset.sum_le_sum_of_subset hsub

end OMA.P_oeis_a093811_R2_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R1.H1 := by
  change OMA.S_oeis_a093811.recordAt 99998
  refine ⟨by decide, fun m hm0 hmlt => ?_⟩
  have hlt := OMA.P_oeis_a093811_R2_H3_R1_H1.checkOne_sound hm0 hmlt
    (OMA.P_oeis_a093811_R2_H3_R1_H1.all_checkOne hmlt)
  exact lt_of_lt_of_le hlt OMA.P_oeis_a093811_R2_H3_R1_H1.dps_99998_ge
