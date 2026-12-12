import OMAReductions.R_oeis_a078615_R1_H2_R1

/-!
# Recovering both odd-exponent primes in the even Mersenne case

Credit: @para1lel. This continues @ordinarybob #151702 and @yuka30240 #34992.
It adapts our sibling #269578, including @chillout222's residue split (desk
#805668) and @dk8827's cyclotomic argument (#1112 via the LTS Wiki).
See Broughan, De Koninck, Kátai and Luca, JIS 15 (2012), 12.7.5, Lemma 1,
and Yamada (arXiv:1906.10001), Theorem 1.2.

Hold fixed the exponent of 2, the part h of s supported on 3 and repeated
primes, and any prime power q^(4j+1) with j positive. The hypotheses are
finite searches for each choice of those data. The uniform exclusions are open.

* Pair adjacent terms of the geometric sum at q. This leaves a symmetric
  factor (p+1)(q+1) and a known multiplier, even when both primes are simple.
* Among the primes occurring once in s, outside 3, at most one is 1 mod 3.
  Its value x, or 1 for absence, is determined up to this choice by division.
* A seventh power inequality bounds pq independently of the square primes.
  Their product outside x and h has square dividing (p+1)(q+1)D.
* Conversely, fix those square primes. If p,q are both simple the largest
  prime factor of the reduced numerator of T/Z is the larger of p,q.
  The smaller follows by division, even if it cancelled in the fraction.
-/

namespace OMA.R_oeis_a078615_R1_H2_R1_H1_R1
open ArithmeticFunction OMA.S_oeis_a078615 OMA.R_oeis_a078615_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega

private lemma rad_split (s : ℕ) (hs : Odd s) :
    ∃ (h : ℕ) (B C : Finset ℕ), 0 < h ∧
      (∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) ∧
      (∀ q ∈ B, q.Prime ∧ q % 3 = 2) ∧
      (∀ q ∈ C, q.Prime ∧ q % 3 = 1) ∧ Disjoint B C ∧
      h.Coprime ((∏ q ∈ B, q) * (∏ q ∈ C, q)) ∧
      s = h * ((∏ q ∈ B, q) * (∏ q ∈ C, q)) := by
  let S := s.primeFactors.filter fun q => q ≠ 3 ∧ ¬ q ^ 2 ∣ s
  obtain ⟨h, he⟩ : (∏ q ∈ S, q) ∣ s :=
    (Finset.prod_dvd_prod_of_subset S s.primeFactors (fun q => q)
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd s)
  have hd : h ∣ s := ⟨_, he.trans (mul_comm _ _)⟩
  have hco : h.Coprime (∏ q ∈ S, q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨hp, _, hn⟩ := Finset.mem_filter.mp hq
    apply Nat.Coprime.symm
    apply (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr
    intro hqh
    apply hn
    rw [sq, he]
    exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun p => p) hq) hqh
  let B := S.filter fun q => q % 3 = 2
  let C := S.filter fun q => ¬ q % 3 = 2
  have hprod : (∏ q ∈ B, q) * (∏ q ∈ C, q) = ∏ q ∈ S, q :=
    Finset.prod_filter_mul_prod_filter_not S (fun q => q % 3 = 2) (fun q => q)
  refine ⟨h, B, C, Nat.pos_of_dvd_of_pos hd hs.pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hp, hqh, _⟩ := Nat.mem_primeFactors.mp hq
    have hqt := hco.of_dvd_left hqh
    refine or_iff_not_imp_left.mpr fun hne => ?_
    apply (hqt.pow_left 2).dvd_of_dvd_mul_left
    rw [← he]
    by_contra hn
    have hqs : q ∈ S := Finset.mem_filter.mpr
      ⟨hp.mem_primeFactors (hqh.trans hd) hs.pos.ne', hne, hn⟩
    exact hp.coprime_iff_not_dvd.mp hqt (Finset.dvd_prod_of_mem (fun p => p) hqs)
  · intro q hq
    obtain ⟨hqS, hmod⟩ := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1, hmod⟩
  · intro q hq
    obtain ⟨hqS, hmod⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqs, hne, _⟩ := Finset.mem_filter.mp hqS
    have hp := Nat.prime_of_mem_primeFactors hqs
    have hn : q % 3 ≠ 0 := fun hz => hne
      ((Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp (Nat.dvd_of_mod_eq_zero hz)).symm
    exact ⟨hp, by omega⟩
  · exact Finset.disjoint_left.mpr fun _ hb hc =>
      (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hb).2
  · rw [hprod]
    exact hco
  · rw [hprod]
    exact he.trans (mul_comm _ _)


private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2

private lemma inert_coprime (B S : Finset ℕ) (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) :
    ((∏ q ∈ B, q)^2).Coprime (∏ q ∈ S, (q^2+q+1)) := by
  apply Nat.Coprime.pow_left
  refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r _ => ?_
  obtain ⟨hprime, hres⟩ := hb q hq
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have := cyclotomic_prime_mod_three hprime hd
  omega

private lemma block_formulas (s h : ℕ) (B C : Finset ℕ)
    (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) (hc : ∀ q ∈ C, q.Prime ∧ q%3 = 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (∏ q ∈ C, q)))
    (hs : s = h * ((∏ q ∈ B, q) * (∏ q ∈ C, q))) :
    a (s^2) = a (h^2) * (∏ q ∈ B, q)^2 * (∏ q ∈ C, q)^2 ∧
    sigma 1 (s^2) = sigma 1 (h^2) * (∏ q ∈ B, (q^2+q+1)) * (∏ q ∈ C, (q^2+q+1)) := by
  have hb' : ∀ q ∈ B, q.Prime := fun q hq => (hb q hq).1
  have hc' : ∀ q ∈ C, q.Prime := fun q hq => (hc q hq).1
  have hbc : (∏ q ∈ B, q).Coprime (∏ q ∈ C, q) := by
    refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r hr => ?_
    apply (Nat.coprime_primes (hb' q hq) (hc' r hr)).mpr
    rintro rfl
    have := (hb q hq).2
    have := (hc q hr).2
    omega
  have h0 := (hcop.pow_left 2).pow_right 2
  rw [mul_pow] at h0
  have h1 := (hbc.pow_left 2).pow_right 2
  rw [hs, mul_pow, mul_pow, a_mul_of_coprime h0, a_mul_of_coprime h1,
    isMultiplicative_sigma.map_mul_of_coprime h0, isMultiplicative_sigma.map_mul_of_coprime h1,
    phi_product B hb', phi_product C hc']
  have aux (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) : a ((∏ q ∈ S, q)^2) = (∏ q ∈ S, q)^2 := by
    unfold a rad
    rw [Nat.primeFactors_pow _ (by decide : 2 ≠ 0), Nat.primeFactors_prod hS]
  rw [aux B hb', aux C hc', mul_assoc, mul_assoc (sigma 1 (h^2))]
  exact ⟨rfl,rfl⟩



/-- For primes at least five the local abundance has seventh power at
most the prime. The endpoint is 31⁷ < 5¹⁵. -/
private lemma inert_seventh (B : Finset ℕ) (hb : ∀ q ∈ B, 5 ≤ q) :
    (∏ q ∈ B, (q^2+q+1))^7 ≤ (∏ q ∈ B, q)^15 := by
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_le_prod' (fun q hq => ?_)
  have h := hb q hq
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 25^7)
  calc
    25^7 * (q^2+q+1)^7 = (25*(q^2+q+1))^7 := (mul_pow _ _ _).symm
    _ ≤ (31*q^2)^7 := Nat.pow_le_pow_left (by nlinarith) 7
    _ = 31^7 * q^14 := by ring
    _ ≤ (25^7 * q) * q^14 := by gcongr; omega
    _ = 25^7 * q^15 := by ring

/-- The Mersenne factor has already spent a factor of 3. -/
private lemma terminal_budget (C : Finset ℕ) (hc : ∀ r ∈ C, r.Prime ∧ r%3 = 1)
    (w : ℕ) (hw : w ≠ 0) (hv : w.factorization 3 ≤ 1)
    (hd : (∏ r ∈ C, (r^2+r+1)) ∣ w) : C.card ≤ 1 := by
  apply le_trans _ hv
  apply (Nat.prime_three.pow_dvd_iff_le_factorization hw).mp
  refine Dvd.dvd.trans ?_ hd
  rw [← Finset.prod_const]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun r hr => ?_
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (r^2), Nat.pow_mod, (hc r hr).2]

private lemma pair_bound (v M D a b c X Y : ℕ) (hv : 0 < v) (hb : 0 < b) (hc : 0 < c)
    (he : 4*a*v^2*b^2*c^2 = M*D*X*Y)
    (hi : b^2 ∣ M*D) (hd : 0 < M*D) (hx : X^7 ≤ b^15) (hy : Y ≤ 2*c^2)
    (hm : M ≤ 2*v) : v^13*a^14 ≤ 2*D^15 := by
  have h : a*v*b^2 ≤ D*X := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*v*c^2 by positivity)
    calc
      a*v*b^2*(4*v*c^2) = 4*a*v^2*b^2*c^2 := by ring
      _ = _ := he
      _ ≤ (2*v)*D*X*(2*c^2) := by gcongr
      _ = D*X*(4*v*c^2) := by ring
  have h7 : (a*v)^7 ≤ D^7*b := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^14 by positivity)
    calc
      (a*v)^7*b^14 = (a*v*b^2)^7 := by ring
      _ ≤ (D*X)^7 := Nat.pow_le_pow_left h 7
      _ = D^7 * X^7 := mul_pow _ _ _
      _ ≤ D^7 * b^15 := Nat.mul_le_mul_left _ hx
      _ = D^7*b*b^14 := by ring
  apply Nat.le_of_mul_le_mul_right _ hv
  calc
    v^13*a^14*v = ((a*v)^7)^2 := by ring
    _ ≤ (D^7*b)^2 := Nat.pow_le_pow_left h7 2
    _ = D^14 * b^2 := by ring
    _ ≤ D^14 * ((2*v)*D) := Nat.mul_le_mul_left _ ((Nat.le_of_dvd hd hi).trans (Nat.mul_le_mul_right D hm))
    _ = 2*D^15*v := by ring

private lemma simple_quotient (p T Z : ℕ) (hp : 0 < p) (hz : 0 < Z)
    (he : Z*p^2 = (p+1)*T) : p = 1 + T/Z := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h : T/Z = r := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < r.succ+1 by omega)
      rw [← he]
      nlinarith only [hz]
    · apply Nat.lt_of_mul_lt_mul_left (a := r.succ+1)
      rw [← he]
      nlinarith only [hz, Nat.zero_le (Z*r)]
  omega

private lemma rt_quotient {B U y : ℕ} (hu : 0 < U) (hy : 0 < y)
    (he : B * y ^ 2 = U * (y ^ 2 + y + 1)) :
    B > U ∧ y = 1 + U / (B - U) := by
  have hb : U < B := by
    apply Nat.lt_of_mul_lt_mul_right (a := y ^ 2)
    rw [he]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hu
  have hv : (B - U) * y ^ 2 = U * (y + 1) := by
    rw [Nat.sub_mul, he, add_assoc, Nat.mul_add, Nat.add_sub_cancel_left]
  refine ⟨hb, ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  have hd : U / (B - U) = t := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (t + 1))
      rw [← hv]
      nlinarith only [Nat.zero_le (B - U)]
    · apply Nat.lt_of_mul_lt_mul_right (a := t.succ + 1)
      rw [← hv]
      nlinarith only [Nat.sub_pos_of_lt hb, Nat.zero_le (t * (B - U))]
  omega

/-- In lowest terms, the numerator of T/Z has no prime outside p,q, and
contains the square of the larger one. The denominator can lose the smaller
prime, so use division for the second recovery. -/
private lemma recover_pair {p q Z T : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hgap : p+1 < q) (hz : 0 < Z) (ht : 0 < T)
    (he : Z*(p*q)^2 = (p+1)*(q+1)*T) :
    q = (T / Nat.gcd T Z).primeFactors.sup id ∧
    q^2 ∣ T / Nat.gcd T Z ∧ p = 1 + ((q+1)*T)/(Z*q^2) := by
  let g := Nat.gcd T Z
  have hg := Nat.gcd_pos_of_pos_left Z ht
  have hd := Nat.gcd_dvd_left T Z
  have hr : (Z/g)*(p*q)^2 = (p+1)*(q+1)*(T/g) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right T Z),
        mul_left_comm g, Nat.mul_div_cancel' hd, he]
  have hco := Nat.coprime_div_gcd_div_gcd hg
  have hu : T/g ∣ (p*q)^2 := hco.dvd_of_dvd_mul_left (by rw [hr]; exact dvd_mul_left _ _)
  have h1 : q.Coprime (p+1) := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hgap)
  have h2 : q.Coprime (q+1) := Nat.coprime_self_add_right.mpr (by simp)
  have hq2 : q^2 ∣ T/g := by
    apply ((h1.mul_right h2).pow_left 2).dvd_of_dvd_mul_left
    rw [← hr, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hmem : q ∈ (T/g).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,
    (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2, (Nat.div_pos (Nat.le_of_dvd ht hd) hg).ne'⟩
  refine ⟨le_antisymm (Finset.le_sup (f := id) hmem) (Finset.sup_le ?_), hq2, ?_⟩
  · intro r hr'
    obtain ⟨hpr, hd', _⟩ := Nat.mem_primeFactors.mp hr'
    change r ≤ q
    rcases hpr.dvd_mul.mp (hpr.dvd_of_dvd_pow (hd'.trans hu)) with h|h
    · exact (Nat.le_of_dvd hp.pos h).trans (by omega)
    · exact Nat.le_of_dvd hq.pos h
  · exact simple_quotient p _ _ hp.pos (Nat.mul_pos hz (pow_pos hq.pos _)) (by
      calc
        _ = Z*(p*q)^2 := by ring
        _ = _ := he.trans (by ring))

private lemma pair_sigma {q : ℕ} (hq : q.Prime) (j : ℕ) :
    sigma 1 (q^(4*j+1)) = (q+1)*(∑ i ∈ Finset.range (2*j+1), (q^2)^i) := by
  rw [sigma_one_apply_prime_pow hq, show 4*j+1+1 = 2*(2*j+1) by omega]
  generalize 2*j+1 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (f := fun i => (q^2)^i), pow_succ q (2*n), pow_mul]
    ring

private lemma last_square (C : Finset ℕ) (hc : ∀ r ∈ C, r.Prime ∧ r%3 = 1)
    (hn : C.card ≤ 1) (A U : ℕ) (hu : 0 < U)
    (he : A*(∏ r ∈ C, r)^2 = U*(∏ r ∈ C, (r^2+r+1))) :
    let x := ∏ r ∈ C, r
    (x = 1 ∨ (x.Prime ∧ x%3 = 1 ∧ A > U ∧ x = 1 + U/(A-U))) ∧
    (∏ r ∈ C, (r^2+r+1)) = (if x = 1 then 1 else x^2+x+1) ∧
    (∏ r ∈ C, (r^2+r+1)) ≤ 2*x^2 := by
  by_cases h : C = ∅
  · simp [h]
  have : 0 < C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  obtain ⟨r,rfl⟩ := Finset.card_eq_one.mp (show C.card = 1 by omega)
  obtain ⟨hp,hm⟩ := hc r (by simp)
  simp only [Finset.prod_singleton] at he ⊢
  have hh := hp.two_le
  exact ⟨Or.inr ⟨hp, hm, rt_quotient hu hp.pos he⟩, by rw [if_neg hp.ne_one], by nlinarith⟩

private lemma sorted_recovery {p q Z T : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp4 : p%4 = 1) (hq4 : q%4 = 1) (hne : p ≠ q) (hz : 0 < Z) (ht : 0 < T)
    (he : Z*(p*q)^2 = (p+1)*(q+1)*T) :
    max p q = (T / Nat.gcd T Z).primeFactors.sup id ∧
    (max p q)^2 ∣ T / Nat.gcd T Z ∧ min p q = 1 + ((max p q+1)*T)/(Z*(max p q)^2) := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [max_eq_right h.le, min_eq_left h.le]
    exact recover_pair hp hq (by omega) hz ht he
  · rw [max_eq_left h.le, min_eq_right h.le]
    rw [mul_comm p q, mul_comm (p+1) (q+1)] at he
    exact recover_pair hq hp (by omega) hz ht he

/-- Both odd-exponent primes occur just once. -/
def H1 : Prop :=
  ∀ h half : ℕ, 0 < half → Odd h → 3 ∣ h → (∀ r ∈ h.primeFactors, r = 3 ∨ r^2 ∣ h) →
    let D := (4^half-1)*sigma 1 (h^2)
    ∀ p q : ℕ, p.Prime → q.Prime → p%4 = 1 → q%4 = 1 → p ≠ q →
      (p*q)^13*a (h^2)^14 ≤ 2*D^15 →
    ∀ B : Finset ℕ, (∀ r ∈ B, r.Prime ∧ r%3 = 2 ∧ 5 ≤ r) →
      let b := ∏ r ∈ B, r
      let A := 4*a (h^2)*(p*q)^2*b^2
      let F := D*(∏ r ∈ B, (r^2+r+1))
      let U := (p+1)*(q+1)*F
      b^2 ∣ (p+1)*(q+1)*D → ∀ x : ℕ,
        (x = 1 ∨ (x.Prime ∧ x%3 = 1 ∧ A > U ∧ x = 1 + U/(A-U))) →
        let T := F*(if x = 1 then 1 else x^2+x+1)
        let Z := 4*a (h^2)*b^2*x^2
        h.Coprime (b*x) → ¬p ∣ h*(b*x) → ¬q ∣ h*(b*x) →
        max p q = (T / Nat.gcd T Z).primeFactors.sup id → (max p q)^2 ∣ T / Nat.gcd T Z →
        min p q = 1 + ((max p q+1)*T)/(Z*(max p q)^2) → Z*(p*q)^2 ≠ (p+1)*(q+1)*T

/-- The high odd power of q is part of the fixed data. -/
def H2 : Prop :=
  ∀ h half : ℕ, 0 < half → Odd h → 3 ∣ h → (∀ r ∈ h.primeFactors, r = 3 ∨ r^2 ∣ h) →
    ∀ q j : ℕ, q.Prime → q%4 = 1 → 0 < j →
    let D := (4^half-1)*sigma 1 (h^2)*(∑ i ∈ Finset.range (2*j+1), (q^2)^i)
    ∀ p : ℕ, p.Prime → p%4 = 1 → p ≠ q → (p*q)^13*a (h^2)^14 ≤ 2*D^15 →
    ∀ B : Finset ℕ, (∀ r ∈ B, r.Prime ∧ r%3 = 2 ∧ 5 ≤ r) →
      let b := ∏ r ∈ B, r
      let A := 4*a (h^2)*(p*q)^2*b^2
      let F := D*(∏ r ∈ B, (r^2+r+1))
      let U := (p+1)*(q+1)*F
      b^2 ∣ (p+1)*(q+1)*D → ∀ x : ℕ,
        (x = 1 ∨ (x.Prime ∧ x%3 = 1 ∧ A > U ∧ x = 1 + U/(A-U))) →
        let T := F*(if x = 1 then 1 else x^2+x+1)
        let Z := 4*a (h^2)*b^2*x^2
        h.Coprime (b*x) → ¬p ∣ h*(b*x) → ¬q ∣ h*(b*x) →
        p = 1 + ((q+1)*T)/(Z*q^2) → Z*(p*q)^2 ≠ (p+1)*(q+1)*T

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → OMA.R_oeis_a078615_R1_H2_R1.H1 := by
  intro h1 h2 q j s p half hq hq4 hs hqs hp hp4 u w hpu hh hs3 hw he
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hne : p ≠ q := by
    rintro rfl
    exact hpu (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : 4*j+1 ≠ 0)) _)
  have hps : ¬p ∣ s := fun hd => hpu (dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _)
  obtain ⟨h,B,C,hh0,hshape,hb,hc,_,hcop,hfac⟩ := rad_split s hs
  let b := ∏ r ∈ B, r
  let x := ∏ r ∈ C, r
  let X := ∏ r ∈ B, (r^2+r+1)
  let Y := ∏ r ∈ C, (r^2+r+1)
  let E := ∑ i ∈ Finset.range (2*j+1), (q^2)^i
  let D := (4^half-1)*sigma 1 (h^2)*E
  let M := (p+1)*(q+1)
  have hb0 : 0 < b := Finset.prod_pos fun r hr => (hb r hr).1.pos
  have hx0 : 0 < x := Finset.prod_pos fun r hr => (hc r hr).1.pos
  have hX : 0 < X := Finset.prod_pos fun _ _ => by omega
  have hY : 0 < Y := Finset.prod_pos fun _ _ => by omega
  have hE : 0 < E := by
    apply Finset.sum_pos (fun i _ => pow_pos (pow_pos hq0 _) _)
    exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsig0 : 0 < sigma 1 (h^2) := sigma_pos_iff.mpr (by positivity)
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt
    (one_lt_pow₀ (by decide : 1 < (4:ℕ)) hh.ne')) hsig0) hE
  have hM : 0 < M := by unfold M; positivity
  have ho : Odd h := hs.of_dvd_nat ⟨b*x,hfac⟩
  have h3 : 3 ∣ h := by
    rw [hfac] at hs3
    refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.mul_right ?_ ?_) hs3
    · refine Nat.coprime_prod_right_iff.mpr fun r hr => (Nat.coprime_primes Nat.prime_three (hb r hr).1).mpr ?_
      have := (hb r hr).2
      omega
    · refine Nat.coprime_prod_right_iff.mpr fun r hr => (Nat.coprime_primes Nat.prime_three (hc r hr).1).mpr ?_
      have := (hc r hr).2
      omega
  have hb5 (r : ℕ) (hr : r ∈ B) : 5 ≤ r := by
    have hdr : r ∣ b := Finset.dvd_prod_of_mem _ hr
    have hodd := hs.of_dvd_nat (hdr.trans (show b ∣ s by rw [hfac]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _))
    have := (hb r hr).2
    rw [Nat.odd_iff] at hodd
    omega
  obtain ⟨hrad,hsig⟩ := block_formulas s h B C hb hc hcop hfac
  have hco := ((hq.coprime_iff_not_dvd.mpr hqs).pow_left (4*j+1)).pow_right 2
  have hblock : w = M*sigma 1 (h^2)*E*X*Y := by
    unfold w u
    rw [isMultiplicative_sigma.map_mul_of_coprime hco, pair_sigma hq j, hsig]
    unfold M E X Y
    ring
  have hsize := terminal_budget C hc w (by rw [hblock]; positivity) (by omega)
    (by rw [hblock]; exact dvd_mul_left _ _)
  have hprod : 4*a (h^2)*(p*q)^2*b^2*x^2 = M*D*X*Y := by
    have hr : a u = q^2*(a (h^2)*b^2*x^2) := by
      unfold u
      rw [a_mul_of_coprime hco, a_prime_pow hq (by omega : 4*j+1 ≠ 0), hrad]
    have hz : (2*rad u*p)^2 = 4*a u*p^2 := by unfold a; ring
    rw [hz, hr, hblock] at he
    calc
      _ = 4*(q^2*(a (h^2)*b^2*x^2))*p^2 := by ring
      _ = _ := he.symm.trans (by unfold D; ring)
  have hbd : b^2 ∣ M*D := by
    apply (inert_coprime B B hb).dvd_of_dvd_mul_right
    apply (inert_coprime B C hb).dvd_of_dvd_mul_right
    change b^2 ∣ M*D*X*Y
    rw [← hprod]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  let A := 4*a (h^2)*(p*q)^2*b^2
  let F := D*X
  have hF : 0 < F := Nat.mul_pos hD hX
  have ha : A*x^2 = M*F*Y := by rw [show M*F = M*D*X by unfold F; ring]; exact hprod
  obtain ⟨hlast,hformula,hy⟩ := last_square C hc hsize A (M*F) (Nat.mul_pos hM hF) ha
  have hm : M ≤ 2*(p*q) := by
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hq5 : 5 ≤ q := by have := hq.two_le; omega
    unfold M
    nlinarith only [hp5, hq5]
  have bound := pair_bound (p*q) M D _ b x X Y (Nat.mul_pos hp0 hq0) hb0 hx0 hprod hbd
    (Nat.mul_pos hM hD) (inert_seventh B hb5) hy hm
  have bset (r : ℕ) (hr : r ∈ B) := And.intro (hb r hr).1 (And.intro (hb r hr).2 (hb5 r hr))
  let T := F*(if x = 1 then 1 else x^2+x+1)
  let Z := 4*a (h^2)*b^2*x^2
  have ht : 0 < T := Nat.mul_pos hF (by split <;> omega)
  have hz : 0 < Z := by unfold Z a; have := rad_pos (h^2); positivity
  have e : Z*(p*q)^2 = (p+1)*(q+1)*T := by
    calc
      _ = A*x^2 := by unfold Z A; ring
      _ = M*F*Y := ha
      _ = _ := by
        change M*F*Y = M*T
        exact (congrArg (M*F * ·) hformula).trans (mul_assoc M F _)
  change s = h*(b*x) at hfac
  rw [hfac] at hps hqs
  by_cases hj : j = 0
  · obtain ⟨hmax,hdiv,hmin⟩ := sorted_recovery hp hq hp4 hq4 hne hz ht e
    have hd : D = (4^half-1)*sigma 1 (h^2) := by simp [D, E, hj]
    have step := h1 h half hh ho h3 hshape
    rw [← hd] at step
    exact step p q hp hq hp4 hq4 hne bound B bset hbd x hlast hcop hps hqs hmax hdiv hmin e
  · have hre := simple_quotient p ((q+1)*T) (Z*q^2) hp0 (by positivity) (by
      calc
        _ = Z*(p*q)^2 := by ring
        _ = _ := e.trans (by ring))
    exact h2 h half hh ho h3 hshape q j hq hq4 (by omega) p hp hp4 hne bound B bset hbd
      x hlast hcop hps hqs hre e

end OMA.R_oeis_a078615_R1_H2_R1_H1_R1

