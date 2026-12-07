import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @Cylonyx

/-!
# Odd-prime exponents shared across the equality

For a putative solution `d^p + e^q = c^p`, factor the difference on
the right. Away from the exponent prime both factors are q-th powers.
At that prime the geometric factor has valuation one. Moving its copy
of the prime to the linear factor makes both adjusted factors q-th powers.
Distinct exponents carry the local
product bound, including its square form below the reciprocal-sum cutoff.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1

open Finset

private theorem cofactor_prime {c d p l : ℕ} (hlt : d < c) (hdc : d.Coprime c)
    (hp : p.Prime) (hl : l.Prime) (hld : l ∣ c - d)
    (hlQ : l ∣ ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) : l = p := by
  have hmod : d ≡ c [MOD l] := (Nat.modEq_iff_dvd' hlt.le).mpr hld
  have hsum : (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) ≡ p * d ^ (p - 1) [MOD l] := by
    have hterms := Nat.ModEq.sum (s := range p)
      (fun i _ => (hmod.symm.pow i).mul_right (d ^ (p - 1 - i)))
    have hself : (∑ i ∈ range p, d ^ i * d ^ (p - 1 - i)) = p * d ^ (p - 1) :=
      geom_sum₂_self d p
    rw [hself] at hterms
    exact hterms
  have hdiv := (hsum.dvd_iff (dvd_refl l)).mp hlQ
  rcases hl.dvd_mul.mp hdiv with hlp | hldp
  · exact (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp
  · have hd := hl.dvd_of_dvd_pow hldp
    have hc : l ∣ c := by
      simpa only [Nat.sub_add_cancel hlt.le] using Nat.dvd_add hld hd
    exact ((hl.coprime_iff_not_dvd.mp (hdc.coprime_dvd_left hd)) hc).elim

-- Use the same finite-field order argument as the accepted even quartic reduction.
private theorem cofactor_support {c d p l : ℕ} (hlt : d < c) (hdc : d.Coprime c)
    (hp : p.Prime) (hpo : Odd p) (hl : l.Prime) (hlp : l ≠ p)
    (hlQ : l ∣ ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) : 2 * p ∣ l - 1 := by
  let Q := ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)
  have : Fact l.Prime := ⟨hl⟩
  have : Fact p.Prime := ⟨hp⟩
  have hprod : d ^ p + Q * (c - d) = c ^ p := by
    rw [geom_sum₂_mul_of_ge hlt.le p, Nat.add_sub_of_le (Nat.pow_le_pow_left hlt.le p)]
  have hpow : (d : ZMod l) ^ p = (c : ZMod l) ^ p := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod l)) hprod
    have hzero : (Q : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff Q l).2 hlQ
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hzero, zero_mul, add_zero] using hcast
  have hd : (d : ZMod l) ≠ 0 := by
    intro hz
    have hcz : (c : ZMod l) = 0 := by
      by_contra h
      exact (pow_ne_zero p h) (by simpa [hz, hp.ne_zero] using hpow.symm)
    exact (hl.coprime_iff_not_dvd.mp (hdc.coprime_dvd_left
      ((ZMod.natCast_eq_zero_iff d l).1 hz))) ((ZMod.natCast_eq_zero_iff c l).1 hcz)
  have hc : (c : ZMod l) ≠ 0 := by
    intro hz
    exact (pow_ne_zero p hd) (by simpa [hz, hp.ne_zero] using hpow)
  have hneq : (d : ZMod l) ≠ (c : ZMod l) := by
    intro he
    have hcast := congrArg (fun n : ℕ => (n : ZMod l)) (Nat.sub_add_cancel hlt.le)
    rw [Nat.cast_add, ← he] at hcast
    have hzero : ((c - d : ℕ) : ZMod l) = 0 := by linear_combination hcast
    exact hlp (cofactor_prime hlt hdc hp hl ((ZMod.natCast_eq_zero_iff _ _).1 hzero) hlQ)
  have hratio : ((d : ZMod l) / (c : ZMod l)) ^ p = 1 := by
    rw [div_pow, hpow, div_self (pow_ne_zero _ hc)]
  have hord : orderOf ((d : ZMod l) / (c : ZMod l)) = p :=
    orderOf_eq_prime hratio (fun h => hneq ((div_eq_one_iff_eq hc).1 h))
  have hdvd : p ∣ l - 1 :=
    hord ▸ ZMod.orderOf_dvd_card_sub_one (div_ne_zero hd hc)
  have hl2 : l ≠ 2 := by
    intro h
    simp [h, hp.not_dvd_one] at hdvd
  obtain ⟨k, hk⟩ := hl.odd_of_ne_two hl2
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr hpo.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (⟨k, by omega⟩ : 2 ∣ l - 1) hdvd

private theorem coprime_power_factors {x y e q : ℕ} (hq : 0 < q) (hcop : x.Coprime y)
    (he : x * y = e ^ q) :
    ∃ s t : ℕ, s.Coprime t ∧ e = s * t ∧ x = s ^ q ∧ y = t ^ q := by
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hcop) he
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hcop.symm)
    (by simpa only [mul_comm] using he : y * x = e ^ q)
  have hst : s.Coprime t := by
    rw [hs, ht] at hcop
    exact (Nat.coprime_pow_right_iff hq s t).mp
      ((Nat.coprime_pow_left_iff hq s (t ^ q)).mp hcop)
  have hest : e = s * t := by
    apply (Nat.pow_left_inj hq.ne').mp
    rw [mul_pow, ← hs, ← ht, he]
  exact ⟨s, t, hst, hest, hs, ht⟩

private theorem ramified_factors {c d e p q : ℕ} (hlt : d < c) (hdc : d.Coprime c)
    (hp : p.Prime) (hq : 0 < q)
    (he : (c - d) * (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = e ^ q)
    (hv : padicValNat p (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = 1) :
    ∃ s t : ℕ, s.Coprime t ∧ ¬ p ∣ t ∧ e = p * s * t ∧
      c - d = p ^ (q - 1) * s ^ q ∧
      (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = p * t ^ q := by
  let Q := ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)
  have : Fact p.Prime := ⟨hp⟩
  have hpQ : p ∣ Q := dvd_of_one_le_padicValNat (by simp [Q, hv])
  have hQ : p * (Q / p) = Q := Nat.mul_div_cancel' hpQ
  have hval : padicValNat p (Q / p) = 0 := by
    rw [padicValNat.div hpQ]
    simp [Q, hv]
  have hQdiv : Q / p ≠ 0 := by
    intro h
    have hzero : Q = 0 := by simpa [h] using hQ.symm
    simp [Q, hzero] at hv
  have hnp : ¬ p ∣ Q / p := by
    intro h
    exact (by simpa [hval] using one_le_padicValNat_of_dvd hQdiv h : False)
  have hcop : (p * (c - d)).Coprime (Q / p) := by
    apply Nat.coprime_of_dvd
    intro l hl hlD hlQ
    have hlQ' : l ∣ Q := hQ ▸ hlQ.mul_left p
    rcases hl.dvd_mul.mp hlD with hlp | hld
    · exact hnp (((Nat.prime_dvd_prime_iff_eq hl hp).mp hlp) ▸ hlQ)
    · exact hnp (cofactor_prime hlt hdc hp hl hld hlQ' ▸ hlQ)
  have hmul : (p * (c - d)) * (Q / p) = e ^ q := by
    rw [mul_comm p (c - d), mul_assoc, hQ]
    exact he
  obtain ⟨w, t, hwt, hew, hw, ht⟩ := coprime_power_factors hq hcop hmul
  obtain ⟨s, hws⟩ := hp.dvd_of_dvd_pow (hw ▸ dvd_mul_right p (c - d))
  have hst : s.Coprime t := hwt.coprime_dvd_left ⟨p, by rw [hws, mul_comm]⟩
  have hpt : ¬ p ∣ t := fun h => hnp (ht.symm ▸ dvd_pow h hq.ne')
  have hlin : c - d = p ^ (q - 1) * s ^ q := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [hw, hws, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hq]
  exact ⟨s, t, hst, hpt, by rwa [hws] at hew, hlin, by
    change Q = p * t ^ q
    rw [← hQ, ht]⟩

private theorem lt_top {A B C x y z : ℕ} (hB : 0 < B) (heq : A ^ x + B ^ y = C ^ z) :
    A ^ x < C ^ z := by
  have : 0 < B ^ y := pow_pos hB _
  omega

private theorem base_prod_bound {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (heq : A ^ x + B ^ y = C ^ z) :
    (A * B * C) ^ (x * y) < C ^ (z * y + z * x + x * y) := by
  have hAx : A ^ x < C ^ z := lt_top hB heq
  have hBy : B ^ y < C ^ z := by
    have : 0 < A ^ x := pow_pos hA _
    omega
  have h1 : A ^ (x * y) < C ^ (z * y) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hAx hy.ne'
  have h2 : B ^ (x * y) < C ^ (z * x) := by
    rw [Nat.mul_comm x y, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hBy hx.ne'
  calc (A * B * C) ^ (x * y)
      = A ^ (x * y) * B ^ (x * y) * C ^ (x * y) := by rw [mul_pow, mul_pow]
    _ < C ^ (z * y) * C ^ (z * x) * C ^ (x * y) := by
        have hCpos : 0 < C ^ (x * y) := pow_pos hC _
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h1 h2) le_rfl hCpos
    _ = C ^ (z * y + z * x + x * y) := by rw [← pow_add, ← pow_add]

private theorem square_product_lt {a b c x y z : ℕ}
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hP : (a * b * c) ^ (x * y) < c ^ (z * y + z * x + x * y))
    (hbound : 2 * (x * y + x * z + y * z) ≤ x * y * z) :
    (a * b * c) ^ 2 < c ^ z := by
  have hExp : (z * y + z * x + x * y) * 2 ≤ z * (x * y) := by
    nlinarith only [hbound]
  apply (Nat.pow_lt_pow_iff_left (Nat.mul_ne_zero hx.ne' hy.ne')).mp
  calc
    ((a * b * c) ^ 2) ^ (x * y) = ((a * b * c) ^ (x * y)) ^ 2 := pow_right_comm _ _ _
    _ < (c ^ (z * y + z * x + x * y)) ^ 2 := Nat.pow_lt_pow_left hP (by decide)
    _ = c ^ ((z * y + z * x + x * y) * 2) := (pow_mul _ _ _).symm
    _ ≤ c ^ (z * (x * y)) := Nat.pow_le_pow_right hc hExp
    _ = (c ^ z) ^ (x * y) := pow_mul _ _ _

/-- The linear factor and the geometric cofactor are coprime q-th powers. -/
def H1 : Prop :=
  ∀ d e c p q : ℕ, (0 < d ∧ 0 < e ∧ d < c ∧ d.Coprime e ∧ d.Coprime c ∧ e.Coprime c ∧
  p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p ≠ q ∧ 2 ≤ c ∧ 2 ≤ max d e ∧
  ((Even d ∧ Odd e ∧ Odd c) ∨ (Odd d ∧ Even e ∧ Odd c) ∨
    (Odd d ∧ Odd e ∧ Even c)) ∧ (Even c → 8 ∣ d + e)) → ¬ p ∣ c - d →
    (∃ s t : ℕ, s.Coprime t ∧ e = s * t ∧
      c - d = s ^ q ∧ (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = t ^ q ∧
      (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1)) →
    d ^ p + e ^ q ≠ c ^ p

/-- The geometric factor has valuation one at p. -/
def H2 : Prop :=
  ∀ d e c p q : ℕ, (0 < d ∧ 0 < e ∧ d < c ∧ d.Coprime e ∧ d.Coprime c ∧ e.Coprime c ∧
  p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p ≠ q ∧ 2 ≤ c ∧ 2 ≤ max d e ∧
  ((Even d ∧ Odd e ∧ Odd c) ∨ (Odd d ∧ Even e ∧ Odd c) ∨
    (Odd d ∧ Odd e ∧ Even c)) ∧ (Even c → 8 ∣ d + e)) → p ∣ c - d → p ∣ e →
    padicValNat p (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = 1 →
    padicValNat p (c - d) + 1 = q * padicValNat p e →
    (∃ s t : ℕ, s.Coprime t ∧ ¬ p ∣ t ∧ e = p * s * t ∧
      c - d = p ^ (q - 1) * s ^ q ∧
      (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = p * t ^ q ∧
      (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1)) →
    d ^ p + e ^ q ≠ c ^ p

/-- The three exponents are distinct odd primes. -/
def H3 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i.Prime ∧ Odd i) → (j.Prime ∧ Odd j) → (r.Prime ∧ Odd r) → i < j →
    i ≠ r → j ≠ r → (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → 8 ∣ a + b) →
    (a * b * c) ^ (i * j) < c ^ (r * j + r * i + i * j) →
    (2 * (i * j + i * r + j * r) ≤ i * j * r → (a * b * c) ^ 2 < c ^ r) →
    a ^ i + b ^ j ≠ c ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 a b c i j r ha hb hc hab hi hj hr hij hcop hsize hpar h8 heq
  by_cases hir : i = r
  · subst r
    have hlt : a < c := by
      have hpos := pow_pos hb j
      exact (Nat.pow_lt_pow_iff_left hi.1.ne_zero).mp (by omega)
    exact exclude_shared h1 h2
      ⟨ha, hb, hlt, hab, hcop.1, hcop.2, hi.1, hi.2, hj.1, hj.2, hij.ne,
        hsize.1, hsize.2, hpar, h8⟩ heq
  by_cases hjr : j = r
  · subst r
    have hlt : b < c := by
      have hpos := pow_pos ha i
      exact (Nat.pow_lt_pow_iff_left hj.1.ne_zero).mp (by omega)
    have hswap :
        (Even b ∧ Odd a ∧ Odd c) ∨ (Odd b ∧ Even a ∧ Odd c) ∨
          (Odd b ∧ Odd a ∧ Even c) := by
      rcases hpar with ⟨hae, hbo, hco⟩ | ⟨hao, hbe, hco⟩ | ⟨hao, hbo, hce⟩
      · exact Or.inr (Or.inl ⟨hbo, hae, hco⟩)
      · exact Or.inl ⟨hbe, hao, hco⟩
      · exact Or.inr (Or.inr ⟨hbo, hao, hce⟩)
    exact exclude_shared h1 h2
      ⟨hb, ha, hlt, hab.symm, hcop.2, hcop.1, hj.1, hj.2, hi.1, hi.2, hij.ne.symm,
        hsize.1, by simpa only [max_comm] using hsize.2, hswap,
        fun hce => by simpa only [add_comm] using h8 hce⟩
      (by simpa only [add_comm] using heq)
  have hprod := base_prod_bound ha hb hc hi.1.pos hj.1.pos heq
  exact h3 a b c i j r ha hb hc hab hi hj hr hij hir hjr hcop hsize hpar h8
    hprod (square_product_lt hc hi.1.pos hj.1.pos hprod) heq

where
  exclude_shared (h1 : H1) (h2 : H2) {d e c p q : ℕ}
      (h : (0 < d ∧ 0 < e ∧ d < c ∧ d.Coprime e ∧ d.Coprime c ∧ e.Coprime c ∧
    p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p ≠ q ∧ 2 ≤ c ∧ 2 ≤ max d e ∧
    ((Even d ∧ Odd e ∧ Odd c) ∨ (Odd d ∧ Even e ∧ Odd c) ∨
      (Odd d ∧ Odd e ∧ Even c)) ∧ (Even c → 8 ∣ d + e))) (heq : d ^ p + e ^ q = c ^ p) : False := by
    have hdata := h
    obtain ⟨_, he, hlt, _, hdc, _, hp, hpo, hq, _, _⟩ := hdata
    let Q := ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)
    have hprod : Q * (c - d) = c ^ p - d ^ p := geom_sum₂_mul_of_ge hlt.le p
    have hmul : (c - d) * Q = e ^ q := by
      rw [mul_comm, hprod]
      omega
    by_cases hdvd : p ∣ c - d
    · have hpd : ¬ p ∣ c := by
        intro hpc
        have hpd' : p ∣ d := by
          simpa only [Nat.sub_sub_self hlt.le] using Nat.dvd_sub hpc hdvd
        exact (hp.coprime_iff_not_dvd.mp (hdc.coprime_dvd_left hpd')) hpc
      have hpe : p ∣ e := hp.dvd_of_dvd_pow (hmul ▸ hdvd.mul_right _)
      have hQ : Q ≠ 0 := by
        intro hzero
        rw [hzero, mul_zero] at hmul
        exact (pow_ne_zero _ he.ne') hmul.symm
      have : Fact p.Prime := ⟨hp⟩
      have hval := padicValNat.pow_sub_pow hpo hlt hdvd hpd hp.ne_zero
      rw [padicValNat.self hp.one_lt] at hval
      have hvQ : padicValNat p Q = 1 := by
        rw [← hprod, padicValNat.mul hQ (by omega)] at hval
        omega
      have hvalmul := congrArg (padicValNat p) hmul
      rw [padicValNat.mul (by omega) hQ, hvQ, padicValNat.pow] at hvalmul
      obtain ⟨s, t, hst, hpt, het, hs, ht⟩ :=
        ramified_factors hlt hdc hp hq.pos hmul hvQ
      refine h2 d e c p q h hdvd hpe hvQ hvalmul ⟨s, t, hst, hpt, het, hs, ht, ?_⟩ heq
      intro l hl hlt'
      have hlp : l ≠ p := fun heq => hpt (heq ▸ hlt')
      exact cofactor_support hlt hdc hp hpo hl hlp (ht.symm ▸ (dvd_pow hlt' hq.ne_zero).mul_left p)
    · have hcop : (c - d).Coprime Q := by
        apply Nat.coprime_of_dvd
        intro l hl hlD hlQ
        exact hdvd (cofactor_prime hlt hdc hp hl hlD hlQ ▸ hlD)
      obtain ⟨s, t, hst, het, hs, ht⟩ := coprime_power_factors hq.pos hcop hmul
      refine h1 d e c p q h hdvd ⟨s, t, hst, het, hs, ht, ?_⟩ heq
      intro l hl hlt'
      have hlQ : l ∣ Q := ht.symm ▸ dvd_pow hlt' hq.ne_zero
      have hlp : l ≠ p := by
        intro heq
        have : Fact p.Prime := ⟨hp⟩
        have hz : (Q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff Q p).2 (heq ▸ hlQ)
        have hsum : Q * (c - d) + d ^ p = c ^ p := by
          rw [hprod, Nat.sub_add_cancel (Nat.pow_le_pow_left hlt.le p)]
        have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hsum
        push_cast at hcast
        rw [hz, zero_mul, zero_add, ZMod.pow_card, ZMod.pow_card] at hcast
        exact hdvd ((Nat.modEq_iff_dvd' hlt.le).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 hcast))
      exact cofactor_support hlt hdc hp hpo hl hlp hlQ

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1
