import OMAStatements.S_mo_258197

-- Credit: @Ethant35
/-!
A cube-root sieve for the prime rows.

The Möbius floor sum counts the survivors after removing multiples of
primes up to y. At y equal to the integer cube root of the upper endpoint,
the composite survivors correspond bijectively to ordered pairs of
primes p ≤ q whose product lies in the row. The p range stops at n.

For M the primorial of y, V = (2n−1)φ(M)/M is the periodic mean count.
The first estimate ensures that the survivor count exceeds 1 + 7V/10.
The second bounds the number of surviving composites by 7V/10.

The two estimates concern different objects. The first uses only
divisibility by small integers. The second uses prime counts at the
hyperbola endpoints, with arguments at most (n²+n-1)/(y+1).
-/

namespace OMA.R_mo_258197_R2

open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Green1.green_1.R1.H1.lean#L885-L901 (via LTS Wiki)
-- Adapted to integer coefficients.
private theorem moebius_common_divisors {M n : ℕ} (hM : M ≠ 0) :
    (∑ d ∈ M.divisors, if d ∣ n then ArithmeticFunction.moebius d else 0) =
      if M.Coprime n then 1 else 0 := by
  have gne : M.gcd n ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hM))
  have eq : (M.divisors.filter fun d => d ∣ n) = (M.gcd n).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hM, gne, ne_eq,
      not_false_eq_true, and_true, Nat.dvd_gcd_iff]
  rw [← Finset.sum_filter, eq]
  have inv := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta (M.gcd n)
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at inv
  change _ = if M.gcd n = 1 then 1 else 0
  split_ifs with heq
  · rw [if_pos heq] at inv
    exact inv
  · rw [if_neg heq] at inv
    exact inv

lemma sift_prefix (M x : ℕ) (hM : M ≠ 0) :
    (∑ d ∈ M.divisors, moebius d * ((x / d : ℕ) : ℤ)) =
      ∑ m ∈ Ioc 0 x, if M.Coprime m then (1 : ℤ) else 0 := by
  simp_rw [← moebius_common_divisors hM]
  rw [sum_comm (s := Ioc 0 x)]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

lemma sieve_count (M a b : ℕ) (hM : M ≠ 0) (hab : a ≤ b) :
    (∑ d ∈ M.divisors, moebius d * (((b / d : ℕ) : ℤ) - ((a / d : ℕ) : ℤ))) =
      (((Ioc a b).filter fun m => M.Coprime m).card : ℤ) := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, sift_prefix M b hM, sift_prefix M a hM, ← sum_boole]
  have hs := sum_Ioc_consecutive (fun m => if M.Coprime m then (1 : ℤ) else 0)
    (Nat.zero_le a) hab
  exact sub_eq_iff_eq_add'.mpr hs.symm

lemma prime_interval_count (a b : ℕ) :
    (b.primesLE \ a.primesLE).card = b.primeCounting - a.primeCounting := by
  rcases le_total a b with h | h
  · rw [card_sdiff_of_subset (Nat.primesLE_mono h), Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  · rw [sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h), card_empty,
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting h)]

lemma floor_cube (b : ℕ) : ∃ y : ℕ, y^3 ≤ b ∧ b < (y+1)^3 := by
  have h : ∃ t : ℕ, b < t^3 :=
    ⟨b+1, (Nat.lt_succ_self _).trans_le (Nat.le_self_pow (by decide : 3 ≠ 0) _)⟩
  have hlt := Nat.find_spec h
  have hp : 0 < Nat.find h := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero] at hlt
    simp at hlt
  refine ⟨Nat.find h - 1, le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel hp]

lemma row_primes (n : ℕ) (hn : 2 ≤ n) :
    ((Ioc (n^2-n) (n^2+n-1)).filter Nat.Prime).card =
      ((range n).filter fun i => (n^2-n+1+2*i).Prime).card := by
  have hsq : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have ha : 2 ≤ n^2-n := Nat.le_sub_of_add_le (by nlinarith)
  have he : 2 ∣ n^2-n := by rw [sq, ← Nat.mul_sub_one]; exact Nat.two_dvd_mul_sub_one n
  symm
  apply card_bij (fun i _ => n^2-n+1+2*i)
  · intro i hi
    obtain ⟨hi, hp⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega), hp⟩
  · intro i _ j _ hij
    omega
  · intro m hm
    obtain ⟨hm, hp⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hm
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have eq : n^2-n+1+2*((m-(n^2-n+1))/2) = m := by omega
    exact ⟨(m-(n^2-n+1))/2, mem_filter.mpr ⟨mem_range.mpr (by omega), eq.symm ▸ hp⟩, eq⟩

lemma factor_window {a b p q : ℕ} (hp : p.Prime) :
    q ∈ (b / p).primesLE \ (max (p-1) (a/p)).primesLE ↔
      q.Prime ∧ p ≤ q ∧ p*q ∈ Ioc a b := by
  rw [mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, mem_Ioc, Nat.le_div_iff_mul_le hp.pos,
    Nat.mul_comm p q, ← Nat.div_lt_iff_lt_mul hp.pos]
  have := hp.two_le
  constructor
  · rintro ⟨⟨hu,hq⟩,hl⟩
    have he : max (p-1) (a/p) < q := lt_of_not_ge fun h => hl ⟨h,hq⟩
    exact ⟨hq, by omega, (max_lt_iff.mp he).2, hu⟩
  · rintro ⟨hq,hpq,hl,hu⟩
    exact ⟨⟨hu,hq⟩, fun h => (show max (p-1) (a/p) < q by omega).not_ge h.1⟩

lemma least_of_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p*q).minFac = p := by
  have hm := Nat.minFac_prime (show p*q ≠ 1 from fun e => hp.ne_one
    (Nat.eq_one_of_dvd_one (e ▸ dvd_mul_right p q)))
  have hle := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with hl | hr
  · exact (Nat.prime_dvd_prime_iff_eq hm hp).mp hl
  · exact hle.antisymm (hpq.trans ((Nat.prime_dvd_prime_iff_eq hm hq).mp hr).ge)

lemma rough_iff {m y : ℕ} (hm : m ≠ 1) :
    m.Coprime (primorial y) ↔ y < m.minFac := by
  rw [← not_le, iff_not_comm, Nat.Prime.not_coprime_iff_dvd]
  constructor
  · intro h
    have hp := Nat.minFac_prime hm
    exact ⟨m.minFac, hp, Nat.minFac_dvd m, hp.dvd_primorial_iff.mpr h⟩
  · rintro ⟨p, hp, hpm, hpy⟩
    exact le_trans (Nat.minFac_le_of_dvd hp.two_le hpm) (hp.dvd_primorial_iff.mp hpy)

lemma composite_count (n a b y : ℕ) (ha : 1 ≤ a) (hb : b < (n+1)^2)
    (hy : b < (y+1)^3) :
    (((Ioc a b).filter fun m => (primorial y).Coprime m).filter fun m => ¬m.Prime).card =
      ∑ p ∈ n.primesLE.filter (fun p => y < p),
        ((b / p).primeCounting - (max (p-1) (a/p)).primeCounting) := by
  let P := n.primesLE.filter (fun p => y < p)
  let F := fun p : ℕ => (b / p).primesLE \ (max (p-1) (a/p)).primesLE
  let T : Finset (Σ _ : ℕ, ℕ) := P.sigma F
  have hT : T.card = ∑ p ∈ P, ((b/p).primeCounting - (max (p-1) (a/p)).primeCounting) := by
    unfold T F
    rw [card_sigma]
    simp_rw [prime_interval_count]
  have info (z : Σ _ : ℕ, ℕ) (hz : z ∈ T) :
      z.1.Prime ∧ y < z.1 ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.1*z.2 ∈ Ioc a b := by
    obtain ⟨hp, hq⟩ := mem_sigma.mp hz
    obtain ⟨hp, hpy⟩ := mem_filter.mp hp
    have hp' := (Nat.mem_primesLE.mp hp).2
    exact ⟨hp', hpy, (factor_window hp').mp hq⟩
  rw [← hT]
  symm
  apply card_bij (fun z _ => z.1*z.2)
  · intro z hz
    obtain ⟨hp, hpy, hq, hpq, hmem⟩ := info z hz
    have he : (primorial y).Coprime (z.1*z.2) := by
      rw [Nat.coprime_comm, rough_iff (by
        have := (mem_Ioc.mp hmem).1
        omega), least_of_pair hp hq hpq]
      exact hpy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hmem, he⟩, Nat.not_prime_mul hp.ne_one hq.ne_one⟩
  · rintro ⟨p,q⟩ hz ⟨u,v⟩ hw he
    obtain ⟨hp, _, hq, hpq, _⟩ := info _ hz
    obtain ⟨hu, _, hv, huv, _⟩ := info _ hw
    change p*q = u*v at he
    have e : p = u := (least_of_pair hp hq hpq).symm.trans
      ((congrArg Nat.minFac he).trans (least_of_pair hu hv huv))
    subst u
    have := Nat.eq_of_mul_eq_mul_left hp.pos he
    subst v
    rfl
  · intro m hm
    obtain ⟨hm, hc⟩ := mem_filter.mp hm
    obtain ⟨hmem, hcop⟩ := mem_filter.mp hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hmem
    have hm1 : 1 < m := ha.trans_lt hl
    have hrough := (rough_iff hm1.ne').mp hcop.symm
    have hp := Nat.minFac_prime hm1.ne'
    have hcube := (hu.trans_lt hy).trans_le (Nat.pow_le_pow_left hrough 3)
    obtain ⟨q, hq, hpq, he⟩ := semiprime_of_rough_composite hm1 hc hcube
    have hpbound : m.minFac ≤ n := by
      by_contra! hn
      exact (hu.trans_lt hb).not_ge
        ((Nat.pow_le_pow_left hn 2).trans (Nat.minFac_sq_le_self (by omega) hc))
    refine ⟨⟨m.minFac,q⟩, mem_sigma.mpr ⟨?_,?_⟩, he.symm⟩
    · exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpbound,hp⟩,hrough⟩
    · exact (factor_window hp).mpr ⟨hq, hpq, by rw [← he]; exact hmem⟩

/-- Exact decomposition, prior to any estimates. Each product, including
    a prime square, contributes once to the second term. -/
lemma row_decomposition (n y : ℕ) (hn : 2 ≤ n)
    (hlo : y^3 ≤ n^2+n-1) (hhi : n^2+n-1 < (y+1)^3) :
    (∑ d ∈ (primorial y).divisors, moebius d *
      ((((n^2+n-1) / d : ℕ) : ℤ) - (((n^2-n) / d : ℕ) : ℤ))) =
    (((((range n).filter fun i => (n^2-n+1+2*i).Prime).card +
      ∑ p ∈ n.primesLE.filter (fun p => y < p),
        (((n^2+n-1) / p).primeCounting -
          (max (p-1) ((n^2-n)/p)).primeCounting)) : ℕ) : ℤ) := by
  have ha : n ≤ n^2-n := Nat.le_sub_of_add_le (by nlinarith)
  have hab : n^2-n ≤ n^2+n-1 := by omega
  have hb : n^2+n-1 < (n+1)^2 := (Nat.sub_le _ _).trans_lt (by nlinarith)
  have hyle : y ≤ n := by
    by_contra! he
    have he' := Nat.pow_le_pow_left (show n+1 ≤ y by omega) 3
    nlinarith
  let U := Ioc (n^2-n) (n^2+n-1)
  have hs : (U.filter fun m => (primorial y).Coprime m).filter Nat.Prime = U.filter Nat.Prime := by
    ext m
    simp only [mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩
    rintro ⟨hm, hp⟩
    have hm' : n^2-n < m := (mem_Ioc.mp hm).1
    refine ⟨⟨hm, ?_⟩, hp⟩
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, hp.dvd_primorial_iff]
    omega
  rw [sieve_count _ _ _ (primorial_ne_zero _) hab,
    ← composite_count n _ _ _ (by omega) hb hhi, ← row_primes n hn, ← hs,
    card_filter_add_card_filter_not]

lemma totient_expansion {M : ℕ} (hM : 0 < M) :
    (∑ d ∈ M.divisors, moebius d * ((M/d : ℕ) : ℤ)) = M.totient := by
  have ht : ∀ n > 0, ∑ i ∈ Nat.divisors n, (i.totient : ℤ) = (n : ℤ) := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  rw [← Nat.sum_divisorsAntidiagonal (fun d q => moebius d * (q : ℤ))]
  exact (sum_eq_iff_sum_mul_moebius_eq (f := fun i => (i.totient : ℤ))
    (g := fun n => (n : ℤ))).mp ht M hM

lemma centered_count (M a b : ℕ) (hM : 0 < M) :
    (M : ℤ) * (∑ d ∈ M.divisors, moebius d *
      (((b/d : ℕ) : ℤ) - ((a/d : ℕ) : ℤ))) +
      (∑ d ∈ M.divisors, moebius d * ((M/d : ℕ) : ℤ) *
        (((b%d : ℕ) : ℤ) - ((a%d : ℕ) : ℤ))) =
        ((b : ℤ) - a) * M.totient := by
  rw [← totient_expansion hM, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hmd : (M : ℤ) = (d : ℤ) * ((M/d : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
  have he (x : ℕ) : (x : ℤ) = (d : ℤ) * ((x/d : ℕ) : ℤ) + ((x%d : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod x d).symm
  rw [hmd, he a, he b]
  ring

lemma two_left {M P R : ℕ} {D E : ℤ} (hm : 0 < M)
    (he : (M : ℤ) * ((P + R : ℕ) : ℤ) + E = D)
    (hl : 10 * ((M : ℤ) + E) < 3 * D) (hu : 10 * (M : ℤ) * R ≤ 7 * D) :
    2 ≤ P := by
  by_contra! h
  have hP : (P : ℤ) ≤ 1 := by omega
  have hM : 0 < (M : ℤ) := by exact_mod_cast hm
  push_cast at he
  linarith only [he, hl, hu, mul_le_mul_of_nonneg_left hP hM.le]

/-- One-sided cancellation of the Möbius-weighted endpoint residues. -/
def H1 : Prop :=
  ∀ n y : ℕ, 6 ≤ n → y^3 ≤ n^2+n-1 → n^2+n-1 < (y+1)^3 →
    let M := primorial y
    10 * ((M : ℤ) + ∑ d ∈ M.divisors, ArithmeticFunction.moebius d * ((M/d : ℕ) : ℤ) *
      ((((n^2+n-1)%d : ℕ) : ℤ) - (((n^2-n)%d : ℕ) : ℤ))) <
      3 * ((((n^2+n-1 : ℕ) : ℤ) - ((n^2-n : ℕ) : ℤ)) * M.totient)

/-- A bilinear upper bound at seven tenths of the local density prediction. -/
def H2 : Prop :=
  ∀ n y : ℕ, 6 ≤ n → y^3 ≤ n^2+n-1 → n^2+n-1 < (y+1)^3 →
    10 * (primorial y) *
      (∑ p ∈ n.primesLE.filter (fun p => y < p),
        (((n^2+n-1) / p).primeCounting - (max (p-1) ((n^2-n)/p)).primeCounting))
        ≤ 7 * ((2*n-1) * (primorial y).totient)

theorem main : H1 → H2 → type_of% @OMA.S_mo_258197.main := by
  intro hlow hupp n hn
  by_cases h : 6 ≤ n
  · obtain ⟨y, hy, hy'⟩ := floor_cube (n^2+n-1)
    have he := centered_count (primorial y) (n^2-n) (n^2+n-1) (primorial_pos y)
    rw [row_decomposition n y hn hy hy'] at he
    refine two_left (primorial_pos y) he (hlow n y h hy hy') ?_
    have hs : n ≤ n^2 := Nat.le_self_pow (by decide) n
    have hw : ((n^2+n-1 : ℕ) : ℤ) - ((n^2-n : ℕ) : ℤ) = ((2*n-1 : ℕ) : ℤ) := by omega
    rw [hw]
    exact_mod_cast hupp n y h hy hy'
  · interval_cases n <;> decide

end OMA.R_mo_258197_R2
