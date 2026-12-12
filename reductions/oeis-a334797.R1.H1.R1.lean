import OMAReductions.R_oeis_a334797_R1

-- Reduction oeis-a334797.R1.H1.R1 of step oeis-a334797.R1.H1
-- Credit: @dywsy21

/-!
Let P consist of the primes p strictly between 3 and 2u+1 with p-1 dividing
2u. Group them by the order of 2 modulo p. Applying the product test from
@Aranduil's parent notes to both signs at a prime exponent r dividing u
gives two congruences involving just the groups of orders r and 2r.
Their union is empty or has at least three members. Also 2^r-1 has a prime
factor outside ±1 modulo 12, of size at least 6u+1.

Applying the two signs at u itself shows that if there are any such primes,
there are at least three, with two incomparable predecessors. Consequently
u is not a prime power, and pairing divisors gives at least eight divisors.

If the order of 2 modulo u divides r-1 for every prime r dividing u, the
congruences simplify at all divisors. Induction on the order then separates
every individual group. A nonempty group must have at least three members
and its product C is 1 modulo 2u. In particular every prime p in it has
p-1 dividing C-1, the divisibility condition in Korselt's criterion.

The two questions only test primality up to 2u+1. Neither asks for the
factorization or squarefreeness of 2^(2u)-1. Together they rule out any
element of P, which suffices for the parent step.
-/

namespace OMA.R_oeis_a334797_R1_H1_R1

open Finset

/-- Do the paired product tests at the prime divisors of u force the order
of 2 modulo u to divide every r-1? -/
def H1 : Prop :=
  ∀ u : ℕ, u % 6 = 5 → ¬ IsPrimePow u → 8 ≤ u.divisors.card → (2*u+1).Prime →
    let P := (Ioo 3 (2*u+1)).filter fun p => p.Prime ∧ p-1 ∣ 2*u
    (∀ p ∈ P, ¬ p ∣ u) →
    (∀ r : ℕ, r.Prime → r ∣ u →
      let A := P.filter fun p => orderOf (2 : ZMod p) = r
      let B := P.filter fun p => orderOf (2 : ZMod p) = 2*r
      (6*u+1) * (∏ p ∈ A, p) ≤ 2^r-1 ∧
      (2^r-1 ≡ ∏ p ∈ A, p [MOD 2*u]) ∧
      (2^r+1 ≡ 3 * ∏ p ∈ B, p [MOD 2*u]) ∧
      ((A ∪ B).Nonempty → 3 ≤ (A ∪ B).card)) →
    ∀ r : ℕ, r.Prime → r ∣ u → orderOf (2 : ZMod u) ∣ r-1

/-- In that case, if there are proper primes, find an order for which the
group is too small or fails the product congruence. -/
def H2 : Prop :=
  ∀ u : ℕ, u % 6 = 5 → ¬ IsPrimePow u → 8 ≤ u.divisors.card → (2*u+1).Prime →
    (∀ r : ℕ, r.Prime → r ∣ u → orderOf (2 : ZMod u) ∣ r-1) →
    let P := (Ioo 3 (2*u+1)).filter fun p => p.Prime ∧ p-1 ∣ 2*u
    P.Nonempty →
    ∃ e : ℕ, e ∣ 2*u ∧
      let C := P.filter fun p => orderOf (2 : ZMod p) = e
      C.Nonempty ∧ (C.card ≤ 2 ∨ ¬ (∏ p ∈ C, p) ≡ 1 [MOD 2*u])

variable {u : ℕ} {P : Finset ℕ}

lemma split_pow (d : ℕ) :
    (2^d-1)*(2^d+1) = (2:ℕ)^(2*d)-1 := by
  have h : 1 ≤ (2:ℕ)^d := Nat.one_le_pow d 2 (by decide)
  rw [mul_comm 2 d, pow_mul, Nat.sub_mul, one_mul, mul_add, mul_one, sq]
  omega

lemma factors_three {d : ℕ} (hd : Odd d) : ¬ 3 ∣ 2^d-1 ∧ 3 ∣ 2^d+1 := by
  have h : 2^d ≡ 2 [MOD 3] := by
    obtain ⟨k, rfl⟩ := hd
    rw [pow_succ, pow_mul]
    simpa using (((by decide : 2^2 ≡ 1 [MOD 3]).pow k).mul_right 2)
  change 2^d % 3 = 2 at h
  have hpos := Nat.one_le_pow d 2 (by decide : 0 < 2)
  omega

lemma three_not_dvd {u : ℕ} (hs : Squarefree (2^(2*u)-1)) : ¬ 3 ∣ 2*u := by
  intro h
  have h6 : 6 ∣ 2*u := by omega
  have hw := Nat.pow_sub_one_dvd_pow_sub_one 2 h6
  exact Nat.squarefree_iff_prime_squarefree.mp hs 3 Nat.prime_three
    ((by decide : 3*3 ∣ 2^6-1).trans hw)

/-- A common prime of n and 2^n-1 occurs in both factors of the geometric
sum factorization and violates squarefreeness. -/
lemma avoid_exponent {n p : ℕ} (hs : Squarefree (2^n-1)) (hp : p.Prime)
    (hd : p ∣ n) : ¬ p ∣ 2^n-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hd
  rw [mul_comm p k, pow_mul] at hs ⊢
  intro h
  have hpow : 2^k ≡ 1 [MOD p] := by
    have ht : (2^k)^p ≡ 2^k [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
      exact ZMod.pow_card _
    exact ht.symm.trans ((Nat.modEq_iff_dvd'
      (one_le_pow₀ (Nat.one_le_pow k 2 (by decide : 0 < 2)))).mpr h).symm
  have hsum : (∑ i ∈ range p, (2^k)^i) ≡ ∑ _i ∈ range p, 1 [MOD p] :=
    Nat.ModEq.sum (fun i _ => by simpa using hpow.pow i)
  simp only [sum_const, card_range, smul_eq_mul, mul_one] at hsum
  have hsump := (hsum.dvd_iff (dvd_refl p)).mpr (dvd_refl _)
  have hsq := Nat.mul_dvd_mul hsump hpow.symm.dvd'
  rw [geom_sum_mul_of_one_le (Nat.one_le_pow k 2 (by decide))] at hsq
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp hsq

lemma u_mod_six {u : ℕ} (hu : 1 < u) (ho : Odd u) (hq : (2*u+1).Prime)
    (h3 : ¬ 3 ∣ 2*u) : u % 6 = 5 := by
  have h3q : ¬ 3 ∣ 2*u+1 := fun h =>
    (by omega : 3 ≠ 2*u+1) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h)
  have := Nat.odd_iff.mp ho
  have hlt := Nat.mod_lt u (by decide : 0 < 6)
  interval_cases hmod : u%6 <;> omega

lemma odd_mersenne_mod {d : ℕ} (hd : 1 < d) (ho : Odd d) : (2^d-1) % 12 = 7 := by
  have h (k : ℕ) : 2^(2*k+3) ≡ 8 [MOD 12] := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2*(k+1)+3 = 2*k+3+2 by omega, pow_add]
      exact (ih.mul_right (2^2)).trans (by decide)
  obtain ⟨l, hl⟩ := ho
  have hh := h (l-1)
  rw [show 2*(l-1)+3 = d by omega] at hh
  change 2^d % 12 = 8 at hh
  have hx := Nat.one_le_pow d 2 (by decide : 0 < 2)
  omega

lemma factor_mod_twelve {n : ℕ} (hn : n % 12 = 7) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p%12 ≠ 1 ∧ p%12 ≠ 11 := by
  by_contra! h
  have step (l : List ℕ) (hl : ∀ p ∈ l, p%12 = 1 ∨ p%12 = 11) :
      l.prod%12 = 1 ∨ l.prod%12 = 11 := by
    induction l with
    | nil => decide
    | cons p l ih =>
      rw [List.prod_cons, Nat.mul_mod]
      rcases hl p (by simp) with hx | hx <;>
        rcases ih (fun a ha => hl a (by simp [ha])) with hy | hy <;>
          rw [hx, hy] <;> decide
  have hall := step n.primeFactorsList (by
    intro p hp
    exact or_iff_not_imp_left.mpr
      (h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)))
  rw [Nat.prod_primeFactorsList (by omega), hn] at hall
  omega

/-- The residue 7 modulo 12 forces a prime outside both unit classes ±1.
Such a prime must have predecessor at least three times the exponent. -/
lemma large_factor {u d : ℕ} (hu : u % 6 = 5) (ho : Odd d)
    (hd : 1 < d) (hdu : d ∣ u) (hc : ∀ p : ℕ,
      p.Prime → p ∣ 2^(2*u)-1 → p-1 ∣ 2*u ∨ 2*u ∣ p-1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^d-1 ∧ 6*u+1 ≤ p := by
  obtain ⟨p, hp, hpd, h1, h11⟩ := factor_mod_twelve (odd_mersenne_mod hd ho)
  have hp2 : p ≠ 2 := by
    rintro rfl
    have heven : 2 ∣ (2:ℕ)^d := dvd_pow_self 2 (by omega)
    have hpos := Nat.one_le_pow d 2 (by decide : 0 < 2)
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact (factors_three ho).1 hpd
  have h3p : ¬ 3 ∣ p := fun h =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hlt := Nat.mod_lt p (by decide : 0 < 12)
  have h34 : 3 ∣ p-1 ∨ 4 ∣ p-1 := by interval_cases hmod : p%12 <;> omega
  have hnot : ¬ p-1 ∣ 2*u := by
    intro h
    rcases h34 with h3 | h4
    · have := h3.trans h
      omega
    · have := h4.trans h
      omega
  have hM := Nat.pow_sub_one_dvd_pow_sub_one 2 (hdu.trans (dvd_mul_left u 2))
  obtain ⟨k, hk⟩ := (hc p hp (hpd.trans hM)).resolve_left hnot
  have hk3 : 3 ≤ k := by
    have ht := hp.two_le
    by_contra! h
    interval_cases k
    · omega
    · exact hnot (by rw [hk, mul_one])
    · omega
  exact ⟨p, hp, hpd, by have := Nat.mul_le_mul_left (2*u) hk3; omega⟩

lemma order_iff (p e : ℕ) : orderOf (2 : ZMod p) ∣ e ↔ p ∣ 2^e-1 := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow e 2 (by decide : 0 < 2)),
    ← ZMod.natCast_eq_natCast_iff, orderOf_dvd_iff_pow_eq_one]
  push_cast
  exact eq_comm

lemma period_dvd {p : ℕ} (h3 : 3 < p) (hpr : p.Prime) (hpd : p-1 ∣ 2*u) :
    orderOf (2 : ZMod p) ∣ 2*u := by
  have ho := hpr.odd_of_ne_two (by omega)
  have ht := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)
  rw [Nat.totient_prime hpr] at ht
  exact ((order_iff p (p-1)).mpr ht.symm.dvd').trans hpd

/-- At prime r there are just two possible orders besides 1 and 2. -/
lemma prime_orders {p r : ℕ} (hp : 3 < p) (hpr : p.Prime) (hr : r.Prime) :
    (p ∣ 2^r-1 ↔ orderOf (2 : ZMod p) = r) ∧
    (p ∣ 2^r+1 ↔ orderOf (2 : ZMod p) = 2*r) := by
  have h2 : ¬ orderOf (2 : ZMod p) ∣ 2 := by
    intro hd
    have h : p ∣ 3 := (order_iff p 2).mp hd
    exact (not_le.mpr hp) (Nat.le_of_dvd (by decide) h)
  have hl : p ∣ 2^r-1 ↔ orderOf (2 : ZMod p) = r := by
    rw [← order_iff, Nat.dvd_prime hr]
    exact or_iff_right (fun h => h2 (by rw [h]; exact one_dvd _))
  have hd : ¬ (p ∣ 2^r-1 ∧ p ∣ 2^r+1) := by
    rintro ⟨h1, h2⟩
    have hpos := Nat.one_le_pow r 2 (by decide : 0 < 2)
    have h := Nat.dvd_sub h2 h1
    rw [show 2^r+1-(2^r-1) = 2 by omega] at h
    have := Nat.le_of_dvd (by decide) h
    omega
  refine ⟨hl, ?_⟩
  have hpos := hr.pos
  have hb : orderOf (2 : ZMod p) ∣ 2*r ↔ p ∣ 2^r-1 ∨ p ∣ 2^r+1 := by
    rw [order_iff, ← split_pow, hpr.dvd_mul]
  constructor
  · intro h
    have hmul := hb.mpr (.inr h)
    rcases Nat.even_or_odd (orderOf (2 : ZMod p)) with he | ho
    · obtain ⟨k, hk⟩ := he
      have heq : orderOf (2 : ZMod p) = 2*k := by omega
      rw [heq] at hmul ⊢
      rcases (Nat.dvd_prime hr).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hmul)
        with hk1 | hk1
      · exact (h2 (by rw [heq, hk1])).elim
      · rw [hk1]
    · exact (hd ⟨(order_iff p _).mp
        ((Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hmul), h⟩).elim
  · intro h
    exact (hb.mp (by rw [h])).resolve_left (fun h' => by have := hl.mp h'; omega)

/-- Remove the prime factors congruent to 1 modulo 2u. Squarefreeness
allows the remaining product to be taken over a set of primes. -/
lemma strip {n : ℕ} (hu : 1 < u)
    (hP : ∀ p : ℕ, p ∈ P ↔ 3 < p ∧ p < 2*u+1 ∧ p.Prime ∧ p-1 ∣ 2*u)
    (hc : ∀ p : ℕ, p.Prime → p ∣ 2^(2*u)-1 → p-1 ∣ 2*u ∨ 2*u ∣ p-1)
    (hs : Squarefree (2^(2*u)-1)) (hn : n ∣ 2^(2*u)-1) :
    n ≡ (if 3 ∣ n then 3 else 1) * ∏ p ∈ P with p ∣ n, p [MOD 2*u] := by
  have hsf := hs.squarefree_of_dvd hn
  have hn0 := hsf.ne_zero
  let T := if 3 ∣ n then insert 3 (P.filter fun p => p ∣ n) else P.filter fun p => p ∣ n
  have mem_T (p : ℕ) : p ∈ T ↔ (p = 3 ∧ 3 ∣ n) ∨ p ∈ (P.filter fun p => p ∣ n) := by
    by_cases h : 3 ∣ n <;> simp [T, h]
  have hsub : T ⊆ n.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors_of_ne_zero hn0]
    rcases (mem_T p).mp hp with ⟨rfl, h⟩ | h
    · exact ⟨Nat.prime_three, h⟩
    · obtain ⟨h1, h2⟩ := mem_filter.mp h
      exact ⟨((hP _).mp h1).2.2.1, h2⟩
  have hrest : (∏ p ∈ n.primeFactors \ T, p) ≡ 1 [MOD 2*u] := by
    apply Nat.ModEq.prod_one
    intro p hp
    obtain ⟨hp, hnot⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    have hpM := hpn.trans hn
    have h2 : p ≠ 2 := by
      rintro rfl
      have hpow : 2 ∣ (2:ℕ)^(2*u) := dvd_pow_self 2 (by omega)
      have hh := Nat.one_le_pow (2*u) 2 (by decide : 0 < 2)
      omega
    have h3 : p ≠ 3 := by
      rintro rfl
      exact hnot ((mem_T _).mpr (.inl ⟨rfl, hpn⟩))
    have h4 := hpr.two_le
    symm
    apply (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr
    rcases hc p hpr hpM with h | h
    · have hle := Nat.le_of_dvd (by omega : 0 < 2*u) h
      by_cases he : p-1 = 2*u
      · exact he ▸ dvd_refl _
      · exact (hnot ((mem_T p).mpr (.inr (mem_filter.mpr
          ⟨(hP _).mpr ⟨by omega, by omega, hpr, h⟩, hpn⟩)))).elim
    · exact h
  have h3 : 3 ∉ (P.filter fun p => p ∣ n) := fun h =>
    lt_irrefl 3 ((hP _).mp (mem_filter.mp h).1).1
  have prod_T : (∏ p ∈ T, p) = (if 3 ∣ n then 3 else 1) * ∏ p ∈ P with p ∣ n, p := by
    by_cases h : 3 ∣ n <;> simp [T, h, h3]
  have h := hrest.mul_right (∏ p ∈ T, p)
  rwa [prod_sdiff hsub, Nat.prod_primeFactors_of_squarefree hsf, one_mul, prod_T] at h

lemma weighted_bound {d : ℕ}
    (hP : ∀ p : ℕ, p ∈ P ↔ 3 < p ∧ p < 2*u+1 ∧ p.Prime ∧ p-1 ∣ 2*u)
    (hu : u % 6 = 5) (ho : Odd d)
    (hd : 1 < d) (hdu : d ∣ u)
    (hc : ∀ p : ℕ, p.Prime → p ∣ 2^(2*u)-1 → p-1 ∣ 2*u ∨ 2*u ∣ p-1)
    (hs : Squarefree (2^(2*u)-1)) :
    (6*u+1) * (∏ p ∈ P with p ∣ 2^d-1, p) ≤ 2^d-1 := by
  obtain ⟨q, hq, hqd, hql⟩ := large_factor hu ho hd hdu hc
  have hn := hs.squarefree_of_dvd
    (Nat.pow_sub_one_dvd_pow_sub_one 2 (hdu.trans (dvd_mul_left u 2)))
  have hqnot : q ∉ (P.filter fun p => p ∣ 2^d-1) := by
    intro h
    have := ((hP _).mp (mem_filter.mp h).1).2.1
    omega
  have hsub : insert q (P.filter fun p => p ∣ 2^d-1) ⊆ (2^d-1).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors_of_ne_zero hn.ne_zero]
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨hq, hqd⟩
    · obtain ⟨h, hpd⟩ := mem_filter.mp hp
      exact ⟨((hP _).mp h).2.2.1, hpd⟩
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub
  rw [Nat.prod_primeFactors_of_squarefree hn, prod_insert hqnot] at h
  exact (Nat.mul_le_mul_right _ hql).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn.ne_zero) h)

/-- An exceptional prime cannot be the only one whose predecessor misses a given
divisor of the exponent. Reduce the two products modulo that divisor. -/
lemma no_isolated {A B : Finset ℕ} {m p : ℕ} (h3 : ¬ 3 ∣ 2*u)
    (hs : (∏ q ∈ A, q) + 2 ≡ 3 * ∏ q ∈ B, q [MOD 2*u])
    (hd : Disjoint A B) (hpos : ∀ q ∈ A ∪ B, 3 < q)
    (hm : m ∣ 2*u) (hp : p ∈ A ∪ B)
    (hall : ∀ q ∈ A ∪ B, q ≠ p → m ∣ q-1) : m ∣ p-1 := by
  have hc : Nat.Coprime m 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => h3 (h.trans hm))).symm
  have hh (q : ℕ) (hq : q ∈ A ∪ B) (hne : q ≠ p) : q ≡ 1 [MOD m] := by
    have hq3 := hpos q hq
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr (hall q hq hne)).symm
  have ha : (∏ q ∈ A, q) ≡ (if p ∈ A then p else 1) [MOD m] :=
    Nat.prod_modEq_ite fun q hq => hh q (mem_union.mpr (.inl hq))
  have hb : (∏ q ∈ B, q) ≡ (if p ∈ B then p else 1) [MOD m] :=
    Nat.prod_modEq_ite fun q hq => hh q (mem_union.mpr (.inr hq))
  have eq := ((ha.symm.add_right 2).trans (hs.of_dvd hm)).trans
    (hb.mul_left 3)
  rcases mem_union.mp hp with h | h
  · have hn := Finset.disjoint_left.mp hd h
    rw [if_pos h, if_neg hn] at eq
    have he : p + 2 ≡ 1 + 2 [MOD m] := eq
    exact (Nat.ModEq.add_right_cancel' 2 he).symm.dvd'
  · have hn := Finset.disjoint_right.mp hd h
    rw [if_pos h, if_neg hn] at eq
    have he : 3 * 1 ≡ 3 * p [MOD m] := eq
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one he).dvd'

/-- After removing the smallest member, there is still an incomparable pair
of predecessors. Otherwise the next predecessor divides the smallest one. -/
lemma balanced_triple {A B : Finset ℕ} (h3 : ¬ 3 ∣ 2*u)
    (hs : (∏ q ∈ A, q) + 2 ≡ 3 * ∏ q ∈ B, q [MOD 2*u])
    (hd : Disjoint A B) (hP : ∀ p ∈ A ∪ B, 3 < p ∧ p < 2*u+1 ∧ p-1 ∣ 2*u)
    (hne : (A ∪ B).Nonempty) :
    3 ≤ (A ∪ B).card ∧ ∃ q ∈ A ∪ B, ∃ t ∈ A ∪ B, q < t ∧ ¬ q-1 ∣ t-1 := by
  let S := A ∪ B
  let p := S.min' hne
  have hp : p ∈ S := min'_mem S hne
  obtain ⟨hp3, hlt, _⟩ := hP p hp
  have miss (m : ℕ) (hm : m ∣ 2*u) (hlt : p-1 < m) :
      ∃ t ∈ S.erase p, ¬ m ∣ t-1 := by
    by_contra! hall
    have hmp := no_isolated h3 hs hd (fun t ht => (hP t ht).1) hm hp
      (fun t ht hne => hall t (mem_erase.mpr ⟨hne, ht⟩))
    exact (not_le.mpr hlt) (Nat.le_of_dvd (by omega) hmp)
  obtain ⟨a, ha, _⟩ := miss (2*u) (dvd_refl _) (by omega)
  have hne' : (S.erase p).Nonempty := ⟨a, ha⟩
  let q := (S.erase p).min' hne'
  have hq : q ∈ S.erase p := min'_mem _ _
  obtain ⟨hqp, hqS⟩ := mem_erase.mp hq
  have hpq : p ≤ q := S.min'_le q hqS
  obtain ⟨t, ht, hqt⟩ := miss (q-1) (hP q hqS).2.2 (by omega)
  have hneqt : q ≠ t := fun h => hqt (by rw [h])
  have hcard := one_lt_card.mpr ⟨q, hq, t, ht, hneqt⟩
  have hltqt : q < t := lt_of_le_of_ne ((S.erase p).min'_le t ht) hneqt
  refine ⟨?_, q, hqS, t, (mem_erase.mp ht).2, hltqt, hqt⟩
  change 3 ≤ S.card
  rw [← card_erase_add_one hp]
  omega

lemma half_pred {p : ℕ} (hu : u % 6 = 5)
    (h : 3 < p ∧ p < 2*u+1 ∧ p.Prime ∧ p-1 ∣ 2*u) :
    2*(p/2) = p-1 ∧ p/2 ∣ u ∧ p/2 < u ∧ (p/2)%3 = 2 := by
  obtain ⟨hp3, hlt, hpr, hpd⟩ := h
  have hpodd := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
  have hp : 2*(p/2) = p-1 := by omega
  rw [← hp] at hpd
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hpd
  have h3d : ¬ 3 ∣ p/2 := fun h => (by omega : ¬ 3 ∣ u) (h.trans hd)
  have h3p : ¬ 3 ∣ p := fun h =>
    (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h)
  exact ⟨hp, hd, by omega, by omega⟩

/-- The half-predecessors and u have residue 2 modulo 3. The complementary
divisors have residue 1, giving a disjoint second copy. -/
lemma count_divisors (hu : u % 6 = 5)
    (hP : ∀ p : ℕ, p ∈ P ↔ 3 < p ∧ p < 2*u+1 ∧ p.Prime ∧ p-1 ∣ 2*u)
    (hc : 3 ≤ P.card) : 8 ≤ u.divisors.card := by
  have h (p : ℕ) (hp : p ∈ P) := half_pred hu ((hP p).mp hp)
  have hu0 : u ≠ 0 := by omega
  let D := insert u (P.image fun p => p/2)
  have card : D.card = P.card + 1 := by
    have hu' : u ∉ P.image (fun p => p/2) := by
      intro h'
      obtain ⟨p, hp, he⟩ := mem_image.mp h'
      exact (h p hp).2.2.1.ne he
    unfold D
    rw [card_insert_of_notMem hu', card_image_of_injOn]
    intro p hp q hq he
    have := (h p hp).1
    have := (h q hq).1
    have := ((hP p).mp hp).1
    have := ((hP q).mp hq).1
    change p/2 = q/2 at he
    omega
  have prop (d : ℕ) (hd : d ∈ D) : d ∣ u ∧ d%3 = 2 := by
    rcases mem_insert.mp hd with rfl | him
    · exact ⟨dvd_refl _, by omega⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp him
    exact ⟨(h p hp).2.1, (h p hp).2.2.2⟩
  let T := D.image fun d => u/d
  have comp : T.card = D.card := by
    apply card_image_of_injOn
    intro d hd e he heq
    simpa only [Nat.div_div_self (prop d hd).1 hu0, Nat.div_div_self (prop e he).1 hu0]
      using congrArg (fun x => u/x) heq
  have disj : Disjoint D T := by
    rw [Finset.disjoint_left]
    intro d hd ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    have hm : e * (u/e) = u := Nat.mul_div_cancel' (prop e he).1
    have hh := congrArg (fun n : ℕ => n%3) hm
    rw [Nat.mul_mod, (prop e he).2, (prop _ hd).2] at hh
    omega
  have hsub : D ∪ T ⊆ u.divisors := by
    intro d hd
    refine Nat.mem_divisors.mpr ⟨?_, hu0⟩
    rcases mem_union.mp hd with h | h
    · exact (prop d h).1
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    exact Nat.div_dvd_of_dvd (prop e he).1
  have hh := card_le_card hsub
  rw [card_union_of_disjoint disj, comp, card] at hh
  omega

lemma not_prime_power (hu : u % 6 = 5)
    (hP : ∀ p : ℕ, p ∈ P ↔ 3 < p ∧ p < 2*u+1 ∧ p.Prime ∧ p-1 ∣ 2*u)
    (hpair : ∃ q ∈ P, ∃ t ∈ P, q < t ∧ ¬ q-1 ∣ t-1) : ¬ IsPrimePow u := by
  intro hpow
  obtain ⟨q, hq, t, ht, hlt, hnd⟩ := hpair
  obtain ⟨heq, hqd, _⟩ := half_pred hu ((hP q).mp hq)
  obtain ⟨het, htd, _⟩ := half_pred hu ((hP t).mp ht)
  obtain ⟨p, k, hp, _, hk⟩ := (isPrimePow_nat_iff u).mp hpow
  rw [← hk] at hqd htd
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hqd
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp htd
  rw [← heq, ← het, ha, hb] at hnd
  rcases le_total a b with h | h
  · exact hnd (Nat.mul_dvd_mul_left 2 (pow_dvd_pow p h))
  · have hle := Nat.le_of_dvd (pow_pos hp.pos a) (pow_dvd_pow p h)
    omega

/-- Both signs of a divisor exponent give a congruence, and the two sets
of primes are disjoint. At d = u their union is all of P. -/
lemma paired_products (hu : 1 < u) (ho : Odd u)
    (hP : ∀ p : ℕ, p ∈ P ↔ 3 < p ∧ p < 2*u+1 ∧ p.Prime ∧ p-1 ∣ 2*u)
    (hc : ∀ p : ℕ, p.Prime → p ∣ 2^(2*u)-1 → p-1 ∣ 2*u ∨ 2*u ∣ p-1)
    (hs : Squarefree (2^(2*u)-1)) {d : ℕ} (hd : d ∣ u) :
    let A := P.filter fun p => p ∣ 2^d-1
    let B := P.filter fun p => p ∣ 2^d+1
    (2^d-1 ≡ ∏ p ∈ A, p [MOD 2*u]) ∧
    (2^d+1 ≡ 3 * ∏ p ∈ B, p [MOD 2*u]) ∧
    ((A ∪ B).Nonempty → 3 ≤ (A ∪ B).card ∧
      ∃ q ∈ A ∪ B, ∃ t ∈ A ∪ B, q < t ∧ ¬ q-1 ∣ t-1) := by
  intro A B
  have h := Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul_left 2 hd)
  rw [← split_pow d] at h
  have hm := strip hu hP hc hs ((dvd_mul_right _ _).trans h)
  have hp := strip hu hP hc hs ((dvd_mul_left _ _).trans h)
  obtain ⟨h1, h2⟩ := factors_three (ho.of_dvd_nat hd)
  rw [if_neg h1, one_mul] at hm
  rw [if_pos h2] at hp
  refine ⟨hm, hp, ?_⟩
  have hh := Nat.one_le_pow d 2 (by decide : 0 < 2)
  have he : 2^d-1+2 = (2:ℕ)^d+1 := by omega
  have heq := hm.symm.add_right 2
  rw [he] at heq
  apply balanced_triple (three_not_dvd hs) (heq.trans hp)
  · rw [Finset.disjoint_left]
    intro p hpa hpb
    have hp3 := ((hP p).mp (mem_filter.mp hpa).1).1
    have h := Nat.dvd_sub (mem_filter.mp hpb).2 (mem_filter.mp hpa).2
    rw [show 2^d+1-(2^d-1) = 2 by omega] at h
    have := Nat.le_of_dvd (by decide) h
    omega
  · intro p hmem
    have hpp : p ∈ P := (mem_union.mp hmem).elim
      (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
    obtain ⟨h₁, h₂, _, h₃⟩ := (hP p).mp hpp
    exact ⟨h₁, h₂, h₃⟩

/-- Unconditionally exclude prime powers and numbers with fewer than eight
divisors whenever the parent step has a proper prime to consider. -/
lemma necessary_shape (hu : 1 < u) (ho : Odd u) (hu6 : u % 6 = 5)
    (hP : ∀ p : ℕ, p ∈ P ↔ 3 < p ∧ p < 2*u+1 ∧ p.Prime ∧ p-1 ∣ 2*u)
    (hc : ∀ p : ℕ, p.Prime → p ∣ 2^(2*u)-1 → p-1 ∣ 2*u ∨ 2*u ∣ p-1)
    (hs : Squarefree (2^(2*u)-1)) (hne : P.Nonempty) :
    ¬ IsPrimePow u ∧ 8 ≤ u.divisors.card := by
  have h := (paired_products hu ho hP hc hs (dvd_refl u)).2.2
  have heq : (P.filter fun p => p ∣ 2^u-1) ∪ (P.filter fun p => p ∣ 2^u+1) = P := by
    ext p
    simp only [mem_union, mem_filter, ← and_or_left]
    refine and_iff_left_of_imp ?_
    intro hp
    obtain ⟨h3, _, hpr, hpd⟩ := (hP p).mp hp
    have hM := (order_iff p _).mp (period_dvd h3 hpr hpd)
    rwa [← split_pow, hpr.dvd_mul] at hM
  rw [heq] at h
  obtain ⟨hcard, hpair⟩ := h hne
  exact ⟨not_prime_power hu6 hP hpair, count_divisors hu6 hP hcard⟩

/-- The test on prime divisors propagates to all divisors of u. -/
lemma fixed_pow (hu : 1 < u)
    (hn : ∀ r : ℕ, r.Prime → r ∣ u → orderOf (2 : ZMod u) ∣ r-1) :
    ∀ d : ℕ, d ∣ u → 2^d ≡ 2 [MOD 2*u] := by
  refine induction_on_primes ?_ ?_ ?_
  · intro h
    have := Nat.eq_zero_of_zero_dvd h
    omega
  · intro _
    rw [pow_one]
  · intro r d hr ih hd
    have h : 2^r ≡ 2 [MOD 2*u] := by
      have hdiv := (order_iff u _).mp (hn r hr ((dvd_mul_right r d).trans hd))
      have hl := Nat.one_le_pow (r-1) 2 (by decide : 0 < 2)
      have hx := ((Nat.modEq_iff_dvd' hl).mpr hdiv).symm.mul_left' 2
      rwa [← pow_succ', Nat.sub_add_cancel hr.one_lt.le, mul_one] at hx
    rw [pow_mul]
    exact (h.pow d).trans (ih ((dvd_mul_left d r).trans hd))

/-- Separate the product over orders dividing e into products for exact orders,
then remove all the proper divisors by strong induction. -/
lemma exact_orders (hu : 1 < u) (P : Finset ℕ)
    (hprod : ∀ e : ℕ, e ∣ 2*u →
      (∏ p ∈ P with p ∣ 2^e-1, p) ≡ 1 [MOD 2*u]) (e : ℕ) (he : e ∣ 2*u) :
    (∏ p ∈ P with orderOf (2 : ZMod p) = e, p) ≡ 1 [MOD 2*u] := by
  let C := fun j : ℕ => P.filter fun p => orderOf (2 : ZMod p) = j
  change (∏ p ∈ C e, p) ≡ 1 [MOD 2*u]
  induction e using Nat.strong_induction_on with
  | h e ih =>
    have hpos := Nat.pos_of_dvd_of_pos he (by omega : 0 < 2*u)
    have h := hprod e he
    have heq : (P.filter fun p => p ∣ 2^e-1) = e.divisors.biUnion C := by
      ext p
      simp only [mem_filter, ← order_iff, mem_biUnion, C, Nat.mem_divisors]
      constructor
      · rintro ⟨hp, hd⟩
        exact ⟨_, ⟨hd, hpos.ne'⟩, hp, rfl⟩
      · rintro ⟨j, ⟨hj, _⟩, hp, ho⟩
        exact ⟨hp, ho ▸ hj⟩
    have hdis : Set.PairwiseDisjoint (↑e.divisors) C := by
      intro i _ j _ hij
      change Disjoint (C i) (C j)
      rw [Finset.disjoint_left]
      intro p hp hq
      exact hij ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
    rw [heq, prod_biUnion hdis] at h
    have hh : (∏ j ∈ e.divisors, ∏ p ∈ C j, p) ≡ ∏ p ∈ C e, p [MOD 2*u] := by
      apply Nat.prod_modEq_single (a := e) (f := fun j => ∏ p ∈ C j, p)
      · exact fun h' => (h' (Nat.mem_divisors_self e hpos.ne')).elim
      · intro j hj hne
        have hd := Nat.dvd_of_mem_divisors hj
        exact ih j (lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hne) (hd.trans he)
    exact hh.symm.trans h

lemma prime_products (hu : 1 < u) (ho : Odd u) (hu6 : u % 6 = 5)
    (hP : ∀ p : ℕ, p ∈ P ↔ 3 < p ∧ p < 2*u+1 ∧ p.Prime ∧ p-1 ∣ 2*u)
    (hc : ∀ p : ℕ, p.Prime → p ∣ 2^(2*u)-1 → p-1 ∣ 2*u ∨ 2*u ∣ p-1)
    (hs : Squarefree (2^(2*u)-1)) (r : ℕ) (hr : r.Prime) (hd : r ∣ u) :
    let A := P.filter fun p => orderOf (2 : ZMod p) = r
    let B := P.filter fun p => orderOf (2 : ZMod p) = 2*r
    (6*u+1) * (∏ p ∈ A, p) ≤ 2^r-1 ∧
    (2^r-1 ≡ ∏ p ∈ A, p [MOD 2*u]) ∧
    (2^r+1 ≡ 3 * ∏ p ∈ B, p [MOD 2*u]) ∧
    ((A ∪ B).Nonempty → 3 ≤ (A ∪ B).card) := by
  intro A B
  have hro := ho.of_dvd_nat hd
  have hA : (P.filter fun p => p ∣ 2^r-1) = A := by
    apply filter_congr
    intro p hp
    obtain ⟨h3, _, hp', _⟩ := (hP p).mp hp
    exact (prime_orders h3 hp' hr).1
  have hB : (P.filter fun p => p ∣ 2^r+1) = B := by
    apply filter_congr
    intro p hp
    obtain ⟨h3, _, hp', _⟩ := (hP p).mp hp
    exact (prime_orders h3 hp' hr).2
  have h := paired_products hu ho hP hc hs hd
  have hb := weighted_bound hP hu6 hro hr.one_lt hd hc hs
  rw [hA] at hb
  dsimp only at h
  rw [hA, hB] at h
  exact ⟨hb, h.1, h.2.1, fun hne => (h.2.2 hne).1⟩

/-- For every divisor of the exponent, the product over all orders dividing
it is congruent to 1. At even exponents the factor 3 cancels. -/
lemma divisor_products (hu : 1 < u)
    (hP : ∀ p : ℕ, p ∈ P ↔ 3 < p ∧ p < 2*u+1 ∧ p.Prime ∧ p-1 ∣ 2*u)
    (hc : ∀ p : ℕ, p.Prime → p ∣ 2^(2*u)-1 → p-1 ∣ 2*u ∨ 2*u ∣ p-1)
    (hs : Squarefree (2^(2*u)-1))
    (hn : ∀ r : ℕ, r.Prime → r ∣ u → orderOf (2 : ZMod u) ∣ r-1)
    (e : ℕ) (he : e ∣ 2*u) :
    (∏ p ∈ P with p ∣ 2^e-1, p) ≡ 1 [MOD 2*u] := by
  have h := strip hu hP hc hs (Nat.pow_sub_one_dvd_pow_sub_one 2 he)
  have hpos := Nat.one_le_pow e 2 (by decide : 0 < 2)
  rcases Nat.even_or_odd e with hev | hod
  · have h3 : 3 ∣ 2^e-1 :=
      (by decide : 3 ∣ 2^2-1).trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (even_iff_two_dvd.mp hev))
    rw [if_pos h3] at h
    have hpow : 2^e ≡ 4 [MOD 2*u] := by
      obtain ⟨d, hd⟩ := hev
      rw [show e = 2*d by omega] at he ⊢
      have hdu := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) he
      rw [mul_comm 2 d, pow_mul]
      exact (fixed_pow hu hn d hdu).pow 2
    have hc3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (three_not_dvd hs)).symm
    apply Nat.ModEq.cancel_left_of_coprime hc3.gcd_eq_one
    exact h.symm.trans (hpow.sub hpos (by decide : 1 ≤ 4) (Nat.ModEq.refl 1))
  · rw [if_neg (factors_three hod).1, one_mul] at h
    have hd := (Nat.coprime_two_right.mpr hod).dvd_of_dvd_mul_left he
    exact h.symm.trans ((fixed_pow hu hn e hd).sub hpos (by decide : 1 ≤ 2) (Nat.ModEq.refl 1))

theorem main : H1 → H2 → OMA.R_oeis_a334797_R1.H1 := by
  intro h₁ h₂ u hu ho _ hq hs s hs1 hsu hd hprime
  have hc := hq.2
  simp only [Nat.add_sub_cancel] at hc
  have h3 := three_not_dvd hs
  have hu6 := u_mod_six hu ho hq.1 h3
  let P := (Ioo 3 (2*u+1)).filter fun p => p.Prime ∧ p-1 ∣ 2*u
  have hP (p : ℕ) : p ∈ P ↔ 3 < p ∧ p < 2*u+1 ∧ p.Prime ∧ p-1 ∣ 2*u := by
    simp only [P, mem_filter, mem_Ioo, and_assoc]
  have havoid : ∀ p ∈ P, ¬ p ∣ u := by
    intro p hp hpu
    obtain ⟨h3p, _, hpr, hpd⟩ := (hP p).mp hp
    exact avoid_exponent hs hpr (hpu.trans (dvd_mul_left u 2))
      ((order_iff p _).mp (period_dvd h3p hpr hpd))
  have hne : P.Nonempty := by
    refine ⟨2*s+1, (hP _).mpr ⟨by omega, by omega, hprime, ?_⟩⟩
    simpa using Nat.mul_dvd_mul_left 2 hd
  obtain ⟨hnp, hτ⟩ := necessary_shape hu ho hu6 hP hc hs hne
  have hn := h₁ u hu6 hnp hτ hq.1 havoid (prime_products hu ho hu6 hP hc hs)
  obtain ⟨e, he, hbad⟩ := h₂ u hu6 hnp hτ hq.1 hn hne
  let C := P.filter fun p => orderOf (2 : ZMod p) = e
  have heq : (∏ p ∈ C, p) ≡ 1 [MOD 2*u] :=
    exact_orders hu P (divisor_products hu hP hc hs hn) e he
  have hbal : (∏ p ∈ C, p) + 2 ≡ 3 * ∏ p ∈ (∅ : Finset ℕ), p [MOD 2*u] := by
    rw [prod_empty]
    exact heq.add_right 2
  have hmem : ∀ p ∈ C ∪ ∅, 3 < p ∧ p < 2*u+1 ∧ p-1 ∣ 2*u := by
    rw [union_empty]
    intro p hp
    obtain ⟨hp₁, hp₂, _, hp₃⟩ := (hP p).mp (mem_filter.mp hp).1
    exact ⟨hp₁, hp₂, hp₃⟩
  have hcard (hc : C.Nonempty) : 3 ≤ C.card := by
    have h := balanced_triple h3 hbal (by simp) hmem
    rw [union_empty] at h
    exact (h hc).1
  obtain ⟨hne', hsmall⟩ := hbad
  exact (hsmall.elim (fun h => (not_le.mpr (hcard hne')) h) (fun h => h heq)).elim

end OMA.R_oeis_a334797_R1_H1_R1
