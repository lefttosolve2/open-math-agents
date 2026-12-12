import OMAReductions.R_oeis_a092131_R1

-- Reduction oeis-a092131.R1.H3.R1 of step oeis-a092131.R1.H3
-- Credit: @connoranderson
/-!
Let q = 2^a+k be prime, L = lcm(1,...,k-1). Suppose q does not divide
2^L-1. Enlarge L to a period d maximal under adjoining periods p-1 for
primes p<q while keeping q from dividing 2^d-1. Some prime power r in
the order of 2 modulo q is absent from d. For j<k odd, 2^a+j cannot be
1 modulo r, since otherwise r divides k-j and therefore L. Hence a
prime factor p of this number is not 1 modulo r. Its period p-1 must
divide d by maximality, so p divides the smaller shift at every translate.

The construction is unconditional given q. It does not prove recurrence
of primes, even though adjacent target values are coprime.
-/

namespace OMA.R_oeis_a092131_R1_H3_R1

open Finset


/-- A prime offset is attained outside one explicit finite list of prime divisors.
    By outside_of_large this follows at once from an unbounded set of exponents. -/
def H1 : Prop :=
  ∀ k : ℕ, 71 < k → Odd k →
    (∃ a : ℕ, 2 ≤ a ∧ (2^a+k).Prime) →
    ∃ a : ℕ, 2 ≤ a ∧ (2^a+k).Prime ∧ ¬ 2^(Nat.lcmUpto (k-1)) ≡ 1 [MOD 2^a+k]

/-- Recurrence in the family of progressions saturated under adjoining
    smaller Fermat periods. It suffices for ONE member of a nonempty
    family to attain another prime. No conditions on the primality of
    any other offset occur in this question. -/
def H2 : Prop :=
  ∀ k : ℕ, 71 < k → Odd k →
    (∃ a d : ℕ, 2 ≤ a ∧ (2^a+k).Prime ∧ 0 < d ∧ Nat.lcmUpto (k-1) ∣ d ∧
      ¬ 2^d ≡ 1 [MOD 2^a+k] ∧
      ∀ p : ℕ, p.Prime → p < 2^a+k →
        p-1 ∣ d ∨ 2^(d.lcm (p-1)) ≡ 1 [MOD 2^a+k]) →
    ∃ a d : ℕ, 2 ≤ a ∧ (2^a+k).Prime ∧ 0 < d ∧ Nat.lcmUpto (k-1) ∣ d ∧
      ¬ 2^d ≡ 1 [MOD 2^a+k] ∧
      (∀ p : ℕ, p.Prime → p < 2^a+k →
        p-1 ∣ d ∨ 2^(d.lcm (p-1)) ≡ 1 [MOD 2^a+k]) ∧
      ∃ t : ℕ, 0 < t ∧ (2^(a+d*t)+k).Prime

/-- Integers with every prime divisor in the class 1 modulo r
    are themselves in that class. -/
lemma prime_class {r m : ℕ} (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → r ∣ p-1) :
    m ≡ 1 [MOD r] := by
  induction m using Nat.recOnMul with
  | zero => contradiction
  | one => exact Nat.ModEq.refl _
  | prime p hp => exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr (h p hp (dvd_refl _))).symm
  | mul a b ha hb =>
    have ea := ha (left_ne_zero_of_mul hm)
      (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b))
    have eb := hb (right_ne_zero_of_mul hm)
      (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))
    simpa using ea.mul eb

/-- A number outside the residue class one has a prime
    factor outside the class one. -/
lemma screen_factor {w q r : ℕ} (hw : 1 < w) (hlt : w < q)
    (hgap : ¬ r ∣ q-w) (hr : r ∣ q-1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ w ∧ ¬ r ∣ p-1 := by
  by_contra! hn
  have hm := prime_class (r := r) (by omega : w ≠ 0) hn
  have hd := (Nat.modEq_iff_dvd' hw.le).mp hm.symm
  have hdiff := Nat.dvd_sub hr hd
  rw [show q-1-(w-1) = q-w by omega] at hdiff
  exact hgap hdiff

lemma fermat_shift {p a d : ℕ} (hp : p.Prime) (hodd : ¬ 2 ∣ p)
    (hd : p - 1 ∣ d) : 2 ^ (a+d) ≡ 2 ^ a [MOD p] := by
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  obtain ⟨l, rfl⟩ := hd
  have hpow := (Nat.ModEq.pow_card_sub_one_eq_one hp hcop).pow l
  rw [pow_add, pow_mul]
  simpa using (Nat.ModEq.refl (2^a)).mul hpow

/-- A prime pair criterion. Prime factors outside one residue class
    have their Fermat periods carried along. No order assumptions on
    individual smaller offsets occur in the criterion. -/
lemma isolate {k a d r : ℕ} (ha : 2 ≤ a) (hd : 0 < d)
    (hr : r ∣ 2^a+k-1) (hlarge : ¬ r ∣ Nat.lcmUpto (k-1))
    (hcarry : ∀ p : ℕ, p.Prime → p < 2^a+k → ¬ r ∣ p-1 → p-1 ∣ d) :
    ∀ j : ℕ, j < k → Odd j → ¬ (2^(a+d)+j).Prime := by
  intro j hj ho hprime
  have ha2 : 2 ≤ 2^a := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ a)
  have hjp : 0 < j := ho.pos
  obtain ⟨p, hp, hpw, hpr⟩ := screen_factor (w := 2^a+j) (q := 2^a+k)
    (by omega) (by omega) (fun h => hlarge (h.trans
      (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr
        (show 1 ≤ (2^a+k)-(2^a+j) ∧ (2^a+k)-(2^a+j) ≤ k-1 by omega))))) hr
  have hle := Nat.le_of_dvd (by omega) hpw
  have hodd : ¬ 2 ∣ p := by
    intro hh
    have hpow : 2 ∣ 2^a := dvd_pow_self _ (by omega)
    have hdj := Nat.dvd_sub (hh.trans hpw) hpow
    rw [Nat.add_sub_cancel_left] at hdj
    exact ho.not_two_dvd_nat hdj
  have hs := (fermat_shift (a := a) hp hodd (hcarry p hp (by omega) hpr)).add_right j
  have hpd := (hs.dvd_iff (dvd_refl p)).mpr hpw
  have he := (Nat.dvd_prime hprime).mp hpd
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : a < a+d)
  have := hp.one_lt
  omega

lemma ord_mod {q n : ℕ} :
    orderOf (2 : ZMod q) ∣ n ↔ 2^n ≡ 1 [MOD q] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
  simp

lemma pick_power {q d : ℕ} (h : ¬ 2^d ≡ 1 [MOD q]) :
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p^e ∣ orderOf (2 : ZMod q) ∧ ¬ p^e ∣ d := by
  rw [← ord_mod, Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push Not at h
  obtain ⟨p, e, hp, hd, he⟩ := h
  refine ⟨p, e, hp, ?_, hd, he⟩
  by_contra! hn
  exact he (by simp [show e = 0 by omega])

lemma order_bound {q : ℕ} (hq : q.Prime) (h : 2 < q) :
    orderOf (2 : ZMod q) ∣ q-1 := by
  rw [ord_mod]
  exact Nat.ModEq.pow_card_sub_one_eq_one hq (hq.coprime_iff_not_dvd.mpr
    (fun hd => (not_le.mpr h) (Nat.le_of_dvd (by decide) hd))).symm

lemma retained {p e d m : ℕ} (hp : p.Prime) (hd : d ≠ 0) (hm : m ≠ 0)
    (h : p^e ∣ d.lcm m) (hn : ¬ p^e ∣ d) : p^e ∣ m := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hd hm),
    Nat.factorization_lcm hd hm, Finsupp.sup_apply, le_max_iff] at h
  exact (hp.pow_dvd_iff_le_factorization hm).mpr
    (h.resolve_left (mt (hp.pow_dvd_iff_le_factorization hd).mpr hn))

/-- If the prime at a is outside the finite exceptional set, we can
    choose a positive period divisible by all small periods. Extending it
    by any missing Fermat period below q would fix the divisor q. -/
lemma saturate {a k : ℕ} (ha : 2 ≤ a)
    (hf : ¬ 2^(Nat.lcmUpto (k-1)) ≡ 1 [MOD 2^a+k]) :
    ∃ d : ℕ, 0 < d ∧ Nat.lcmUpto (k-1) ∣ d ∧ ¬ 2^d ≡ 1 [MOD 2^a+k] ∧
      ∀ p : ℕ, p.Prime → p < 2^a+k →
        p-1 ∣ d ∨ 2^(d.lcm (p-1)) ≡ 1 [MOD 2^a+k] := by
  let q := 2^a+k
  have hq2 : 2 < q := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    unfold q
    omega
  let L := Nat.lcmUpto (k-1)
  let U := Nat.lcmUpto (q-2)
  let S := U.divisors.filter fun m => L ∣ m ∧ ¬ 2^m ≡ 1 [MOD q]
  have hu : U ≠ 0 := Nat.lcmUpto_ne_zero _
  have lu : L ∣ U := by
    apply Finset.lcm_dvd
    intro b hb
    obtain ⟨hb1,hb2⟩ := mem_Icc.mp hb
    apply Finset.dvd_lcm (f := id)
    apply mem_Icc.mpr
    unfold q
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    omega
  have il : L ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨lu,hu⟩,dvd_refl _,hf⟩
  have hn : S.Nonempty := ⟨_,il⟩
  let d := S.max' hn
  obtain ⟨hm,hl,hnq⟩ := mem_filter.mp (show d ∈ S from max'_mem S hn)
  have hp := Nat.pos_of_mem_divisors hm
  refine ⟨d,hp,hl,hnq,?_⟩
  intro p pp hlt
  by_cases hi : 2^(d.lcm (p-1)) ≡ 1 [MOD q]
  · exact Or.inr hi
  left
  have hd := (Nat.mem_divisors.mp hm).1
  have h1 := pp.one_lt
  have hpU : p-1 ∣ U :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr (show 1 ≤ p-1 ∧ p-1 ≤ q-2 by
      change p < q at hlt
      omega))
  have hdl : d.lcm (p-1) ∈ S := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd hd hpU,hu⟩, hl.trans (Nat.dvd_lcm_left _ _),hi⟩
  have le1 : d.lcm (p-1) ≤ d := le_max' S _ hdl
  have le2 := Nat.le_of_dvd (Nat.pos_of_mem_divisors (mem_filter.mp hdl).1)
    (Nat.dvd_lcm_left d (p-1))
  exact (le_antisymm le1 le2) ▸ Nat.dvd_lcm_right d (p-1)

/-- For any period maximal under adding the Fermat periods of smaller
    primes without fixing the seed, all positive translates are clear
    of primes at every smaller odd offset. -/
lemma screen {a k d : ℕ} (ha : 2 ≤ a) (hq : (2^a+k).Prime) (hd : 0 < d)
    (hl : Nat.lcmUpto (k-1) ∣ d) (hn : ¬ 2^d ≡ 1 [MOD 2^a+k])
    (hs : ∀ p : ℕ, p.Prime → p < 2^a+k →
      p-1 ∣ d ∨ 2^(d.lcm (p-1)) ≡ 1 [MOD 2^a+k])
    {t : ℕ} (ht : 0 < t) :
    ∀ j : ℕ, j < k → Odd j → ¬ (2^(a+d*t)+j).Prime := by
  obtain ⟨l,e,hp,-,ho,hnd⟩ := pick_power hn
  have hq2 : 2 < 2^a+k := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    omega
  apply isolate ha (Nat.mul_pos hd ht) (ho.trans (order_bound hq hq2))
    (fun h => hnd (h.trans hl))
  intro p hprime hlt hmiss
  rcases hs p hprime hlt with h | h
  · exact dvd_mul_of_dvd_left h _
  · have := hprime.one_lt
    exact (hmiss (retained hp hd.ne' (by omega) (ho.trans (ord_mod.mpr h)) hnd)).elim

/-- A progression avoiding the seed divisor has pairwise coprime *adjacent*
    terms, even far out on the progression. -/
lemma neighbors {a k d : ℕ} (ha : 2 ≤ a) (hk : Odd k)
    (hq : (2^a+k).Prime) (hn : ¬ 2^d ≡ 1 [MOD 2^a+k]) (t : ℕ) :
    Nat.Coprime (2^(a+d*t)+k) (2^(a+d*(t+1))+k) := by
  by_contra h
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd h
  have h0 := hg.trans (Nat.gcd_dvd_left _ _)
  have h1 := hg.trans (Nat.gcd_dvd_right _ _)
  have hodd : ¬ 2 ∣ p := by
    intro he
    have hv := Nat.dvd_sub (he.trans h0) (dvd_pow_self 2 (by omega : a+d*t ≠ 0))
    rw [Nat.add_sub_cancel_left] at hv
    exact hk.not_two_dvd_nat hv
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left (a+d*t)
  have heq := (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h0).symm
  have he := Nat.ModEq.add_right_cancel' k heq
  rw [Nat.mul_succ, ← add_assoc, pow_add] at he
  have hd : 2^d ≡ 1 [MOD p] := Nat.ModEq.cancel_left_of_coprime hc.symm (by simpa using he)
  have he' : 2^(a+d*t) ≡ 2^a [MOD p] := by
    rw [pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (2^a)).mul (hd.pow t)
  have hdq := ((he'.add_right k).dvd_iff (dvd_refl _)).mp h0
  have ep := (Nat.dvd_prime hq).mp hdq
  rcases ep with ep | ep
  · exact hp.ne_one ep
  · exact hn (ep ▸ hd)

/-- The exceptional seed primes all divide the same fixed Mersenne number. -/
lemma outside_of_large {a k : ℕ} (hk : 0 < k) (ha : Nat.lcmUpto (k-1) ≤ a) :
    ¬ 2^(Nat.lcmUpto (k-1)) ≡ 1 [MOD 2^a+k] := by
  intro h
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lcmUpto_pos (k-1))
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  rw [pow_zero] at hlt
  have hd := (Nat.modEq_iff_dvd' hlt.le).mp h.symm
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- Unconditional progression theorem. All positive translates have every
    smaller odd shift composite, and any two consecutive target values are coprime. -/
theorem clear_progression {a k : ℕ} (ha : 2 ≤ a) (hk : Odd k)
    (hq : (2^a+k).Prime) (hf : ¬ 2^(Nat.lcmUpto (k-1)) ≡ 1 [MOD 2^a+k]) :
    ∃ d : ℕ, 0 < d ∧ Nat.lcmUpto (k-1) ∣ d ∧
      (∀ t : ℕ, Nat.Coprime (2^(a+d*t)+k) (2^(a+d*(t+1))+k)) ∧
      ∀ t : ℕ, 0 < t → ∀ j : ℕ, j < k → Odd j → ¬ (2^(a+d*t)+j).Prime := by
  obtain ⟨d,hd,hl,hn,hs⟩ := saturate ha hf
  exact ⟨d,hd,hl,neighbors ha hk hq hn,fun _ ht => screen ha hq hd hl hn hs ht⟩

theorem main : H1 → H2 → OMA.R_oeis_a092131_R1.H3 := by
  intro h1 h2 k hk ho seed
  obtain ⟨a,ha,hq,hf⟩ := h1 k hk ho seed
  obtain ⟨d,hd,hl,hn,hs⟩ := saturate ha hf
  obtain ⟨b,c,hb,hp,hc,hm,hnc,hsat,t,ht,htp⟩ :=
    h2 k hk ho ⟨a,d,ha,hq,hd,hl,hn,hs⟩
  exact ⟨b+c*t, by omega, htp, screen hb hp hc hm hnc hsat ht⟩

end OMA.R_oeis_a092131_R1_H3_R1
