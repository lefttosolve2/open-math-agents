import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Exact valuation six at five in the no-seven case

Write n = 3 * 5^6 * X * k with X the product of eight distinct primes.
Deficiency implies X > 43^8, hence k ≤ 1825. A Bernoulli estimate with
weight four on the smallest prime of k gives k < minFac(k)^3 for k > 1.
Thus at most two extra factors occur. We exclude excesses σ(n)-2n below
600 by Euclidean descent for each of the four resulting multiplicity patterns.

The interval [600,100000] is realized on the divisors of 3 * 5^6 * q for
the smallest prime q of X. Grow it over the other seven primes. For a large
excess, take its remainder from the initial interval and scale the quotient's
representation by k. In this case k > 43 and cannot divide an initial divisor.

The subset-mask and complement arguments follow the support-10 reductions
under Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.
The weighted estimate and Euclidean descent build on PRs #273155,
#273309 and #273799.
-/

namespace OMA.E470AtFive6
open Finset ArithmeticFunction
lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega
private def subsetMask : List ℕ → ℕ
  | [] => 1

  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def Rep (m x : ℕ) : Prop :=
  ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ ∑ d ∈ t, d = x


-- Every possible smallest prime gives the same long initial interval.
private def seed (q : ℕ) : List ℕ :=
  let L := [1,3,5,15,25,75,125,375,625,1875,3125,9375,15625,46875]
  L ++ (L.map (q*·)).filter (· ≤ 100000)

set_option maxHeartbeats 800000 in
private lemma seed_rep (q : ℕ) (hp : q.Prime) (hq : 11 ≤ q) (hu : q ≤ 43)
    (x : ℕ) (h : 600 ≤ x) (hx : x ≤ 100000) : Rep (46875*q) x := by
  have cases : q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨
      q = 37 ∨ q = 41 ∨ q = 43 := by
    have hc : ∀ i : Fin 44, i.val.Prime → 11 ≤ i.val → i.val = 11 ∨ i.val = 13 ∨
        i.val = 17 ∨ i.val = 19 ∨ i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨
        i.val = 37 ∨ i.val = 41 ∨ i.val = 43 := by decide +kernel
    exact hc ⟨q,by omega⟩ hp hq
  have checked : checkBitsRange (subsetMask (seed q)) 600 100000 = true ∧
      (seed q).Nodup ∧ (∀ d ∈ seed q, d ∣ 46875*q) := by
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit checked.2.1 (testBit_of_checkBitsRange checked.1 h hx)
  exact ⟨t,fun d hd => checked.2.2 d (List.mem_toFinset.mp (ht hd)),hs⟩

private def Dense (m X : ℕ) := ∀ x : ℕ, 600 ≤ x → x ≤ 100000*X → Rep (m*X) x

private lemma grow {m p X : ℕ} (hp : 0 < p) (_hX : 0 < X) (h : Dense m X)
    (hfree : ¬ p ∣ m*X) (hstep : p ≤ 160*X) : Dense m (p*X) := by
  intro x hmin hmax
  have hm : m * (p*X) = p*(m*X) := by ring
  rw [hm]
  by_cases hsmall : x ≤ 100000*X
  · obtain ⟨t,ht,hs⟩ := h x hmin hsmall
    exact ⟨t, fun d hd => (ht d hd).trans (dvd_mul_left _ _), hs⟩
  let q := (x-600)/p
  let r := (x-600)%p+600
  have heq : r + p*q = x := by
    unfold r q
    have := Nat.mod_add_div (x-600) p
    omega
  have hr : 600 ≤ r ∧ r < p+600 := by unfold r; have := Nat.mod_lt (x-600) hp; omega
  have hq : 600 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hq' : q ≤ 100000*X := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [show p * (100000*X) = 100000*(p*X) by ring]
    omega
  obtain ⟨a,ha,hsa⟩ := h r hr.1 (by omega)
  obtain ⟨b,hb,hsb⟩ := h q hq hq'
  have hd : Disjoint a (b.image (p*·)) := by
    refine disjoint_left.mpr ?_
    intro t ht htb
    obtain ⟨v,_,rfl⟩ := mem_image.mp htb
    exact hfree ((dvd_mul_right p v).trans (ha _ ht))
  refine ⟨a ∪ b.image (p*·), ?_, ?_⟩
  · intro t ht
    rcases mem_union.mp ht with h1 | h2
    · exact (ha t h1).trans (dvd_mul_left _ _)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h2
    exact Nat.mul_dvd_mul_left p (hb v hv)
  · rw [sum_union hd, sum_image (fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hp hh),
        ← mul_sum, hsa, hsb, heq]

private lemma dense_all (m : ℕ) (hd : Dense m 1) (S : Finset ℕ) (hc : S.card ≤ 7)
    (hS : ∀ p ∈ S, p.Prime ∧ 13 ≤ p)
    (hcop : ∀ p ∈ S, p.Coprime m)
    (hlim : ∀ p ∈ S, (∏ r ∈ S, r) * p^(7-S.card) ≤ 2000000000000000) :
    Dense m (∏ r ∈ S, r) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let p := S.max' hs
      have hp : p ∈ S := S.max'_mem hs
      let T := S.erase p
      have hT : T ⊆ S := erase_subset _ _
      have hcard : T.card + 1 = S.card := card_erase_add_one hp
      let X := ∏ r ∈ T, r
      have he : p*X = ∏ r ∈ S, r := mul_prod_erase S (fun r => r) hp
      have hh : Dense m X := by
        refine ih T (erase_ssubset hp) (by omega) (fun r hr => hS r (hT hr))
          (fun r hr => hcop r (hT hr)) ?_
        intro r hr
        rw [show 7-T.card = 7-S.card+1 by omega, pow_succ', ← mul_assoc]
        have hg : X*r ≤ ∏ r ∈ S, r := by
          rw [← he, mul_comm X]
          exact Nat.mul_le_mul_right _ (S.le_max' r (hT hr))
        exact (Nat.mul_le_mul_right _ hg).trans (hlim r (hT hr))
      have hl : 13^T.card ≤ X := by
        rw [← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun r hr => (hS r (hT hr)).2)
      have hstep : p ≤ 160*X := by
        by_contra! h
        have hn : 13^T.card * (160*13^T.card)^(7-T.card) ≤ 2000000000000000 := by
          have hhi := hlim p hp
          rw [← he, mul_comm p X, mul_assoc, ← pow_succ', show 7-S.card+1 = 7-T.card by omega] at hhi
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hhi
        have ht : ∀ i : Fin 7, 2000000000000000 < 13^i.val * (160*13^i.val)^(7-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩)
      have hpr := (hS p hp).1
      have hfree : ¬ p ∣ m*X := by
        apply hpr.coprime_iff_not_dvd.mp
        apply Nat.Coprime.mul_right (hcop p hp)
        apply Nat.Coprime.prod_right
        exact fun r hr => (Nat.coprime_primes hpr (hS r (hT hr)).1).mpr
          (Ne.symm (mem_erase.mp hr).1)
      rw [← he]
      exact grow hpr.pos (lt_of_lt_of_le (by positivity) hl) hh hfree hstep
    · rw [not_nonempty_iff_eq_empty.mp hs,prod_empty]
      exact hd


private lemma cover (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (hmin : ∃ q ∈ S, q ≤ 43)
    (hn : 46875 * (∏ p ∈ S, p) < 10^21)
    (k : ℕ) (hk : 0 < k) (hku : k ≤ 1825) (hcop : Nat.Coprime 46875 k)
    (e : ℕ) (he : 600 ≤ e) (hu : e ≤ 6*((∏ p ∈ S, p)*k)) :
    Rep (46875 * (∏ p ∈ S, p) * k) e := by
  obtain ⟨q₀,hq₀,h43⟩ := hmin
  let q := S.min' ⟨q₀,hq₀⟩
  have hq : q ∈ S := S.min'_mem _
  have hq43 : q ≤ 43 := (S.min'_le q₀ hq₀).trans h43
  have hh := hp q hq
  let T := S.erase q
  have ht : T ⊆ S := erase_subset _ _
  have hc' : T.card = 7 := by have hg : T.card + 1 = S.card := card_erase_add_one hq; omega
  have hT (r : ℕ) (hr : r ∈ T) : r.Prime ∧ 13 ≤ r := by
    obtain ⟨h1,h2⟩ := hp r (ht hr)
    have h3 : q ≤ r := S.min'_le r (ht hr)
    have h4 : r ≠ q := (mem_erase.mp hr).1
    obtain ⟨u,hu⟩ := h1.odd_of_ne_two (by omega)
    exact ⟨h1,by omega⟩
  let X := ∏ p ∈ T, p
  have hX : q * X = ∏ p ∈ S, p := mul_prod_erase S (fun p => p) hq
  have hbound := Nat.mul_le_mul_right X hh.2
  have hd : Dense (46875*q) 1 := by
    unfold Dense
    simp only [mul_one]
    exact seed_rep _ hh.1 hh.2 hq43
  have d := dense_all (46875*q) hd T hc'.le hT (by
    intro p hm
    have h := hp p (ht hm)
    have h3 := (Nat.coprime_primes h.1 Nat.prime_three).mpr (by omega)
    have h5 := (Nat.coprime_primes h.1 Nat.prime_five).mpr (by omega)
    exact (h3.mul_right (h5.pow_right 6)).mul_right
      ((Nat.coprime_primes h.1 hh.1).mpr (mem_erase.mp hm).1)) (by
    intro p _
    rw [hc', Nat.sub_self, pow_zero, mul_one]
    change X ≤ _
    omega)
  rw [← hX, ← mul_assoc, mul_comm _ k]
  rw [← hX] at hu
  by_cases hsmall : e ≤ 100000*X
  · obtain ⟨t,ht',hs⟩ := d e he hsmall
    exact ⟨t,fun v hv => (ht' v hv).trans (dvd_mul_left _ _),hs⟩
  have hcap : e ≤ 258*X*k := by
    have hs := Nat.mul_le_mul_right (X*k) hq43
    rw [mul_assoc q] at hu
    rw [mul_assoc]
    omega
  have hlarge : 43 < k := by
    by_contra! h
    have := Nat.mul_le_mul_left (258*X) h
    omega
  have hn : ¬ k ∣ 46875*q := fun h =>
    (not_lt_of_ge (Nat.le_of_dvd hh.1.pos (hcop.symm.dvd_of_dvd_mul_left h))) (by omega)
  have hl : 13^7 ≤ X := by
    rw [← hc', ← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h => (hT p h).2)
  let u := (e-600)/k
  let r := (e-600)%k+600
  have heq : r + k*u = e := by
    unfold r u
    have := Nat.mod_add_div (e-600) k
    omega
  have hr : 600 ≤ r ∧ r < k+600 := by unfold r; have := Nat.mod_lt (e-600) hk; omega
  have hu0 : 600 ≤ u := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hu' : u ≤ 100000*X := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [show k*(100000*X) = 100000*(X*k) by ring]
    rw [mul_assoc] at hcap
    omega
  obtain ⟨a,ha,hsa⟩ := seed_rep q hh.1 hh.2 hq43 r hr.1 (by omega)
  obtain ⟨b,hb,hsb⟩ := d u hu0 hu'
  have hd' : Disjoint a (b.image (k*·)) := by
    refine disjoint_left.mpr ?_
    intro t ht' htb
    obtain ⟨v,_,rfl⟩ := mem_image.mp htb
    exact hn ((dvd_mul_right k v).trans (ha _ ht'))
  refine ⟨a ∪ b.image (k*·), ?_, ?_⟩
  · intro t ht'
    rcases mem_union.mp ht' with h1 | h2
    · exact ((ha t h1).trans (dvd_mul_right _ X)).trans (dvd_mul_left _ _)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h2
    exact Nat.mul_dvd_mul_left k (hb v hv)
  · rw [sum_union hd', sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hk h),
        ← mul_sum, hsa, hsb, heq]
namespace Sieve

def cut : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, a, b, u, v =>
    if u == 0 || a == 0 then true
    else if a ≤ 299 then false
    else if v == 0 then true
    else if b ≤ 299 then false
    else if b < a then
      let c := a % b
      cut fuel c b u (c*u/b)
    else
      let c := b % a
      cut fuel a c ((c*v+299)/a) v

def test (a b : Nat) : Bool :=
  cut 42 a b ((10^21+299)/a) (10^21/b)

def sift (q : Nat) : Bool :=
  q % 3 != 0 && q % 5 != 0 && q % 7 != 0 && (q == 11 || q % 11 != 0) && (q == 13 || q % 13 != 0) && (q == 17 || q % 17 != 0) && (q == 19 || q % 19 != 0) && (q == 23 || q % 23 != 0)

def scan (r a b : Nat) (next : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, q =>
    if 10^21 ≤ b*q^r then true
    else if a*(q+1)^r ≤ b*q^r then true
    else if (!sift q || next q) then scan r a b next fuel (q+2)
    else false

def block (r a b : Nat) : Bool :=
  decide (10^21 ≤ b*(r*a/(b-a+300))^r)

def check : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, _ => block 2 a b || test (4*a) b
  | depth+1, a, b, q =>
    let r := depth+3
    if block r a b then true
    else if decide (depth ≤ 1) && test (2^r*a) b then true
    else scan r a b (fun x => check depth (a*(x+1)) (b*x) (x+2)) 420 q

-- The equation a*x = b*y + e is preserved by Euclidean division.
-- A vanishing upper bound excludes all positive solutions.
private lemma cut_false {e : Nat} (he : 0 < e) (he7 : e ≤ 299) (fuel a b u v x y : Nat)
    (hx : 0 < x) (hu : x ≤ u) (hv : y ≤ v) (h : a*x = b*y+e) :
    cut fuel a b u v = false := by
  induction fuel generalizing a b u v x y with
  | zero => rfl
  | succ fuel ih =>
    have ha : a ≠ 0 := by intro h0; rw [h0, zero_mul] at h; omega
    rw [cut]
    simp only [beq_eq_false_iff_ne.mpr (show u ≠ 0 by omega),
      beq_eq_false_iff_ne.mpr ha, Bool.false_or, Bool.false_eq_true, if_false]
    split
    · rfl
    next ha7 =>
      have hy : 0 < y := by
        by_contra! h0
        rw [show y = 0 by omega, mul_zero] at h
        have := Nat.mul_le_mul_left a (show 1 ≤ x from hx)
        rw [mul_one] at this
        omega
      rw [if_neg (show ¬ (v == 0) = true by simp; omega)]
      split
      · rfl
      next hb7 =>
        split
        · have hd : a*x = a%b*x + b*(a/b*x) := by
            rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
          have hq : a/b*x ≤ y := by
            have ht : b*(a/b*x) < b*(y+1) := by rw [mul_add, mul_one]; omega
            exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ht)
          have heq : a%b*x = b*(y-a/b*x)+e := by
            have := Nat.mul_le_mul_left b hq
            rw [Nat.mul_sub]
            omega
          exact ih _ _ _ _ x (y-a/b*x) hx hu
            ((Nat.le_div_iff_mul_le (by omega)).mpr (by
              rw [mul_comm]; exact le_trans (by omega : b*(y-a/b*x) ≤ a%b*x)
                (Nat.mul_le_mul_left _ hu))) heq
        · have hd : b*y = b%a*y + a*(b/a*y) := by
            rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
          have heq : a*(x-b/a*y) = b%a*y+e := by rw [Nat.mul_sub]; omega
          have hp : 0 < x-b/a*y := by
            by_contra! h0
            rw [show x-b/a*y = 0 by omega, mul_zero] at heq
            omega
          exact ih _ _ _ _ (x-b/a*y) y hp
            ((Nat.le_div_iff_mul_le (by omega)).mpr (by
              rw [mul_comm,heq]; exact Nat.add_le_add (Nat.mul_le_mul_left _ hv) he7)) hv heq

private lemma sift_true {q : Nat} (hp : q.Prime) (hq : 11 ≤ q) : sift q = true := by
  have h (d : Nat) (h1 : 1 < d) (h2 : d < 11) : q % d ≠ 0 := by
    intro hr
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hr) with h | h <;> omega
  have h' (d : ℕ) (hd : 1 < d) : q = d ∨ q % d ≠ 0 := by
    by_cases he : q % d = 0
    · have hg := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
      omega
    exact .inr he
  simp [sift,h' 11 (by decide), h' 13 (by decide),h' 17 (by decide), h' 19 (by decide), h' 23 (by decide),h 3 (by decide) (by decide),h 5 (by decide) (by decide),h 7 (by decide) (by decide)]

private lemma pointwise_bound (R p : ℕ) (hR : 0 < R) (hp : 0 < p) :
    (R+1)^(R+1) * p^R ≤ R^R * (p+1)^(R+1) := by
  let x : ℚ := R * ((p:ℚ) + 1) / (((R:ℚ)+1) * p)
  have hx : 0 < x := by unfold x; positivity
  have h := one_add_mul_le_pow (show (-2 : ℚ) ≤ x - 1 by linarith) (R+1)
  have he : 1 + ((R+1 : ℕ) : ℚ) * (x-1) = (R:ℚ) / p := by
    unfold x
    push_cast
    field_simp
    ring
  rw [he, add_sub_cancel] at h
  unfold x at h
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h
  have hc : R * ((R+1) * p)^(R+1) ≤ (R * (p+1))^(R+1) * p := by
    exact_mod_cast h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hR hp)
  rw [mul_pow, mul_pow, pow_succ p, pow_succ R] at hc
  nlinarith only [hc]

-- Multiplication of the pointwise estimates compares Y / X to (1 + 1/R)^r.
private lemma lower_bound (T : Finset ℕ) (r : ℕ) (hc : T.card = r)
    (hp : ∀ p ∈ T, 0 < p) (R : ℕ) (hR : 0 < R) (hX : (∏ p ∈ T, p) ≤ R^r) :
    (R+1)^r * (∏ p ∈ T, p) ≤ R^r * (∏ p ∈ T, (p+1)) := by
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  have hb : ((R+1)^(R+1))^r * X^R ≤ (R^R)^r * Y^(R+1) := by
    have h := prod_le_prod (s:=T) (f:=fun p => (R+1)^(R+1) * p^R)
      (g:=fun p => R^R * (p+1)^(R+1)) (fun _ _ => Nat.zero_le _)
      (fun p h => pointwise_bound R p hR (hp p h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc] at h
    exact h
  have hn : ((R+1)^r * X)^(R+1) ≤ (R^r * Y)^(R+1) := by
    calc
      _ = (((R+1)^(R+1))^r * X^R) * X := by
        rw [mul_pow, pow_succ X, ← pow_mul, ← pow_mul, Nat.mul_comm r]
        ring
      _ ≤ ((R^R)^r * Y^(R+1)) * R^r := Nat.mul_le_mul hb hX
      _ = _ := by
        rw [mul_pow, pow_succ (R^r), ← pow_mul, ← pow_mul, Nat.mul_comm r]
        ring
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by omega)))


private lemma bern (R r : ℕ) : (R+r) * R^r ≤ R*(R+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,← mul_assoc R]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    nlinarith only [Nat.zero_le (r*R^r)]

private structure Valid (S : Finset ℕ) (r a b e : ℕ) : Prop where
  hc : S.card = r
  hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p
  hb : 0 < b
  he : 0 < e
  he7 : e ≤ 299
  hcap : b*(∏ p ∈ S, p) < 10^21
  heq : a*(∏ p ∈ S, (p+1)) = b*(∏ p ∈ S, p)+e

variable {S : Finset ℕ} {r a b e : ℕ}

private lemma cap (h : Valid S r a b e) (hr : 0 < r) :
    b * (r*a/(b-a+300))^r < 10^21 := by
  let R := r*a/(b-a+300)
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hx : 0 < X := prod_pos (fun p hp => (h.hp p hp).1.pos)
  apply lt_of_le_of_lt _ h.hcap
  apply Nat.mul_le_mul_left
  change R^r ≤ X
  by_contra! hlt
  have hR : 0 < R := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_pow hr.ne'] at hlt
    omega
  have hlow : (R+1)^r * X ≤ R^r * Y :=
    lower_bound S r h.hc (fun p hp => (h.hp p hp).1.pos) R hR hlt.le
  have hc : (b+300)*R ≤ a*(R+r) := by
    have hdiv : R*(b-a+300) ≤ r*a := Nat.div_mul_le_self _ _
    have htr := Nat.mul_le_mul_right R (show b ≤ a+(b-a) by omega)
    nlinarith only [hdiv,htr]
  have hhi : (b+300) * R^r ≤ a * (R+1)^r := by
    apply Nat.le_of_mul_le_mul_left _ hR
    calc
      R * ((b+300)*R^r) = ((b+300)*R) * R^r := by ring
      _ ≤ a*(R+r) * R^r := Nat.mul_le_mul_right _ hc
      _ = a*((R+r)*R^r) := by ring
      _ ≤ a*(R*(R+1)^r) := Nat.mul_le_mul_left a (bern R r)
      _ = _ := by ring
  have hh : (b+300)*X ≤ a*Y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) hR)
    calc
      R^r * ((b+300)*X) = ((b+300)*R^r)*X := by ring
      _ ≤ a*(R+1)^r * X := Nat.mul_le_mul_right _ hhi
      _ = a*((R+1)^r * X) := by ring
      _ ≤ a*(R^r*Y) := Nat.mul_le_mul_left a hlow
      _ = _ := by ring
  have heq : a*Y = b*X+e := h.heq
  have he := h.he7
  rw [add_mul] at hh
  omega

private lemma test_false (h : Valid S r a b e) : test (2^r*a) b = false := by
  have hd : 2^r ∣ ∏ q ∈ S, (q+1) := by
    rw [← h.hc, ← prod_const]
    apply prod_dvd_prod_of_dvd
    intro q hq
    have hq' := (h.hp q hq).1.odd_of_ne_two (by have := (h.hp q hq).2; omega)
    obtain ⟨i,hi⟩ := hq'
    exact ⟨i+1, by omega⟩
  obtain ⟨x,hx⟩ := hd
  let y := ∏ q ∈ S, q
  have heq : 2^r*a*x = b*y + e := by
    rw [mul_comm (2^r) a, mul_assoc, ← hx]
    exact h.heq
  have ha : 0 < 2^r*a := by
    by_contra! h0
    rw [show 2^r*a = 0 by omega, zero_mul] at heq
    have := h.he
    omega
  have hx' : 0 < x := by
    by_contra! h0
    rw [show x = 0 by omega, mul_zero] at heq
    have := h.he
    omega
  have hcap : b*y < 10^21 := h.hcap
  exact cut_false h.he h.he7 _ _ _ _ _ x y hx'
    ((Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; have := h.he7; omega))
    ((Nat.le_div_iff_mul_le h.hb).mpr (by rw [mul_comm]; exact hcap.le)) heq

private lemma cutoff (h : Valid S r a b e) {q : Nat} (hlo : ∀ p ∈ S, q ≤ p) (hq : 0 < q) :
    b*q^r < 10^21 ∧ b*q^r < a*(q+1)^r := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hx : 0 < X := prod_pos (fun p hp => (h.hp p hp).1.pos)
  have hl : q^r ≤ X := by
    rw [← h.hc, ← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) hlo
  have hu : q^r * Y ≤ (q+1)^r * X := by
    rw [← h.hc, ← prod_const, ← prod_const]
    unfold X Y
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => by
      rw [mul_add, add_mul, one_mul, mul_one]
      exact Nat.add_le_add_left (hlo i hi) _)
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) h.hcap, ?_⟩
  have ht : b*X < a*Y := h.heq ▸ Nat.lt_add_of_pos_right h.he
  apply Nat.lt_of_mul_lt_mul_right (a:=X)
  calc
    b*q^r*X = q^r*(b*X) := by ring
    _ < q^r*(a*Y) := Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos hq)
    _ = a*(q^r*Y) := by ring
    _ ≤ a*((q+1)^r*X) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

private lemma scan_false (h : Valid S r a b e) (p : Nat) (hp : p ∈ S)
    (hmin : ∀ x ∈ S, p ≤ x) (next : Nat → Bool) (hn : next p = false)
    (fuel q : Nat) (hq : q ≤ p) (hq' : q%2 = 1) :
    scan r a b next fuel q = false := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨h1,h2⟩ := cutoff h (fun x hx => hq.trans (hmin x hx)) (by omega)
    rw [scan, if_neg (not_le_of_gt h1), if_neg (not_le_of_gt h2)]
    obtain ⟨hpr,hp18⟩ := h.hp p hp
    by_cases he : q = p
    · rw [he, sift_true hpr hp18, hn]; rfl
    have hp6 : p%2 = 1 := by
      obtain ⟨t,ht⟩ := hpr.odd_of_ne_two (by omega)
      omega
    split
    · exact ih _ (by omega) (by omega)
    · rfl

private lemma check_false (j a b q : Nat) (S : Finset Nat) (h : Valid S (j+2) a b e)
    (hq : q%2 = 1) (hlo : ∀ p ∈ S, q ≤ p) : check j a b q = false := by
  induction j generalizing a b q S with
  | zero =>
    have hc := cap h (by decide)
    have ht : test (4*a) b = false := test_false h
    simp only [check, block, decide_eq_false (not_le_of_gt hc), ht, Bool.false_or]
  | succ j ih =>
    have hc := cap h (by omega)
    have ht : (decide (j ≤ 1) && test (2^(j+3)*a) b) = false := by
      rw [show test (2^(j+3)*a) b = false from test_false h,Bool.and_false]
    have hs : S.Nonempty := card_pos.mp (h.hc.symm ▸ Nat.succ_pos _)
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    have hmin : ∀ x ∈ S, p ≤ x := fun x hm => S.min'_le x hm
    obtain ⟨hpr,hp18⟩ := h.hp p hp
    have hp6 : p%2 = 1 := by
      obtain ⟨t,ht'⟩ := hpr.odd_of_ne_two (by omega)
      omega
    have hx : Valid (S.erase p) (j+2) (a*(p+1)) (b*p) e := by
      refine ⟨?_,fun x hm => h.hp x (mem_of_mem_erase hm),Nat.mul_pos h.hb hpr.pos,
        h.he,h.he7,?_,?_⟩
      · have hcard := h.hc
        have := card_erase_add_one hp
        omega
      · rw [mul_assoc,mul_prod_erase S (fun x => x) hp]
        exact h.hcap
      · rw [mul_assoc, mul_assoc b, mul_prod_erase S (fun x => x) hp,
          mul_prod_erase S (fun x => x+1) hp]
        exact h.heq
    have hl : ∀ x ∈ S.erase p, p+2 ≤ x := by
      intro x hm
      obtain ⟨hne,hm'⟩ := mem_erase.mp hm
      obtain ⟨hxp,hx18⟩ := h.hp x hm'
      obtain ⟨t,ht'⟩ := hxp.odd_of_ne_two (by omega)
      have := hmin x hm'
      omega
    have hs' := scan_false h p hp hmin (fun x => check j (a*(x+1)) (b*x) (x+2))
      (ih _ _ _ _ hx (by omega) hl) 420 q (hlo p hp) hq
    have hb : block (j+3) a b = false := decide_eq_false (not_le_of_gt hc)
    simp only [check, hb, ht, hs', Bool.false_eq_true, if_false]



-- Partition the squarefree search by its two smallest primes, to keep
-- each individual reduction in the kernel small.
private def pairs (p q : ℕ) : Prop :=
  check 4 (39062*(p+1)*(q+1)) (46875*p*q) (q+2) = true

private instance (p q : ℕ) : Decidable (pairs p q) := by unfold pairs;infer_instance

private lemma seven {S : Finset ℕ} {a b e : ℕ} (h : Valid S (5+2) a b e)
    (hq : ℕ) (hl : ∀ q ∈ S, hq ≤ q)
    (num : a*90^7 ≤ b*89^7)
    (tested : ∀ q : ℕ, q.Prime → 11 ≤ q → hq ≤ q → q < 89 →
      check 4 (a*(q+1)) (b*q) (q+2) = true) : False := by
  let hs : S.Nonempty := card_pos.mp (h.hc.symm ▸ Nat.succ_pos _)
  let q := S.min' hs
  have hqS : q ∈ S := S.min'_mem _
  have hmin : ∀ x ∈ S, q ≤ x := fun x hx => S.min'_le x hx
  obtain ⟨pr,lo⟩ := h.hp q hqS
  have hu : q < 89 := by
    by_contra! he
    exact not_lt_of_ge num (cutoff h (q:=89) (fun x hx => he.trans (hmin x hx)) (by decide)).2
  have hx : Valid (S.erase q) (4+2) (a*(q+1)) (b*q) e := by
    refine ⟨?_,fun x h' => h.hp x (mem_of_mem_erase h'),Nat.mul_pos h.hb pr.pos,
      h.he,h.he7,?_,?_⟩
    · have := h.hc;have := card_erase_add_one hqS;omega
    · rw [mul_assoc,mul_prod_erase S (fun x => x) hqS];exact h.hcap
    · rw [mul_assoc, mul_assoc b, mul_prod_erase S (fun x => x) hqS,
        mul_prod_erase S (fun x => x+1) hqS]
      exact h.heq
  obtain ⟨w,hw⟩ := pr.odd_of_ne_two (by omega)
  have bad := check_false 4 _ _ (q+2) _ hx (by omega) (by
    intro x h'
    obtain ⟨hne,hmem⟩ := mem_erase.mp h'
    obtain ⟨pr',lo'⟩ := h.hp x hmem
    obtain ⟨y,hy⟩ := pr'.odd_of_ne_two (by omega)
    have := hmin x hmem
    omega)
  exact Bool.noConfusion ((tested q pr lo (hl q hqS) hu).symm.trans bad)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma pair11q13 :
    ∀ u : Fin 2, let p := u.val+11
    p%2 = 1 → sift p = true → ∀ v : Fin 6, let q := v.val+13
    q%2 = 1 → sift q = true → p+2 ≤ q → pairs p q := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma pair11q19 :
    ∀ u : Fin 2, let p := u.val+11
    p%2 = 1 → sift p = true → ∀ v : Fin 4, let q := v.val+19
    q%2 = 1 → sift q = true → p+2 ≤ q → pairs p q := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma pair11q23 :
    ∀ u : Fin 2, let p := u.val+11
    p%2 = 1 → sift p = true → ∀ v : Fin 6, let q := v.val+23
    q%2 = 1 → sift q = true → p+2 ≤ q → pairs p q := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma pair11q29 :
    ∀ u : Fin 2, let p := u.val+11
    p%2 = 1 → sift p = true → ∀ v : Fin 8, let q := v.val+29
    q%2 = 1 → sift q = true → p+2 ≤ q → pairs p q := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma pair11q37 :
    ∀ u : Fin 2, let p := u.val+11
    p%2 = 1 → sift p = true → ∀ v : Fin 52, let q := v.val+37
    q%2 = 1 → sift q = true → p+2 ≤ q → pairs p q := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma pair13q15 :
    ∀ u : Fin 4, let p := u.val+13
    p%2 = 1 → sift p = true → ∀ v : Fin 4, let q := v.val+15
    q%2 = 1 → sift q = true → p+2 ≤ q → pairs p q := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma pair13q19 :
    ∀ u : Fin 4, let p := u.val+13
    p%2 = 1 → sift p = true → ∀ v : Fin 4, let q := v.val+19
    q%2 = 1 → sift q = true → p+2 ≤ q → pairs p q := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma pair13q23 :
    ∀ u : Fin 4, let p := u.val+13
    p%2 = 1 → sift p = true → ∀ v : Fin 8, let q := v.val+23
    q%2 = 1 → sift q = true → p+2 ≤ q → pairs p q := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma pair13q31 :
    ∀ u : Fin 4, let p := u.val+13
    p%2 = 1 → sift p = true → ∀ v : Fin 58, let q := v.val+31
    q%2 = 1 → sift q = true → p+2 ≤ q → pairs p q := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma pair17q19 :
    ∀ u : Fin 2, let p := u.val+17
    p%2 = 1 → sift p = true → ∀ v : Fin 70, let q := v.val+19
    q%2 = 1 → sift q = true → p+2 ≤ q → pairs p q := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma pair19q21 :
    ∀ u : Fin 25, let p := u.val+19
    p%2 = 1 → sift p = true → ∀ v : Fin 68, let q := v.val+21
    q%2 = 1 → sift q = true → p+2 ≤ q → pairs p q := by decide +kernel

private lemma checked (p q : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) (hp44 : p < 44)
    (hq : q.Prime) (hpq : p+2 ≤ q) (hqu : q < 89) : pairs p q := by
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨y,hy⟩ := hq.odd_of_ne_two (by omega)
  by_cases h : p < 13
  · by_cases h' : q < 19
    · have hh := pair11q13 ⟨p-11,by omega⟩
      simp only [show p-11+11 = p by omega] at hh
      have gg := hh (by omega) (sift_true hp hp11) ⟨q-13,by omega⟩
      simp only [show q-13+13 = q by omega] at gg
      exact gg (by omega) (sift_true hq (by omega)) hpq
    by_cases h' : q < 23
    · have hh := pair11q19 ⟨p-11,by omega⟩
      simp only [show p-11+11 = p by omega] at hh
      have gg := hh (by omega) (sift_true hp hp11) ⟨q-19,by omega⟩
      simp only [show q-19+19 = q by omega] at gg
      exact gg (by omega) (sift_true hq (by omega)) hpq
    by_cases h' : q < 29
    · have hh := pair11q23 ⟨p-11,by omega⟩
      simp only [show p-11+11 = p by omega] at hh
      have gg := hh (by omega) (sift_true hp hp11) ⟨q-23,by omega⟩
      simp only [show q-23+23 = q by omega] at gg
      exact gg (by omega) (sift_true hq (by omega)) hpq
    by_cases h' : q < 37
    · have hh := pair11q29 ⟨p-11,by omega⟩
      simp only [show p-11+11 = p by omega] at hh
      have gg := hh (by omega) (sift_true hp hp11) ⟨q-29,by omega⟩
      simp only [show q-29+29 = q by omega] at gg
      exact gg (by omega) (sift_true hq (by omega)) hpq
    by_cases h' : q < 89
    · have hh := pair11q37 ⟨p-11,by omega⟩
      simp only [show p-11+11 = p by omega] at hh
      have gg := hh (by omega) (sift_true hp hp11) ⟨q-37,by omega⟩
      simp only [show q-37+37 = q by omega] at gg
      exact gg (by omega) (sift_true hq (by omega)) hpq
    omega
  by_cases h : p < 17
  · by_cases h' : q < 19
    · have hh := pair13q15 ⟨p-13,by omega⟩
      simp only [show p-13+13 = p by omega] at hh
      have gg := hh (by omega) (sift_true hp hp11) ⟨q-15,by omega⟩
      simp only [show q-15+15 = q by omega] at gg
      exact gg (by omega) (sift_true hq (by omega)) hpq
    by_cases h' : q < 23
    · have hh := pair13q19 ⟨p-13,by omega⟩
      simp only [show p-13+13 = p by omega] at hh
      have gg := hh (by omega) (sift_true hp hp11) ⟨q-19,by omega⟩
      simp only [show q-19+19 = q by omega] at gg
      exact gg (by omega) (sift_true hq (by omega)) hpq
    by_cases h' : q < 31
    · have hh := pair13q23 ⟨p-13,by omega⟩
      simp only [show p-13+13 = p by omega] at hh
      have gg := hh (by omega) (sift_true hp hp11) ⟨q-23,by omega⟩
      simp only [show q-23+23 = q by omega] at gg
      exact gg (by omega) (sift_true hq (by omega)) hpq
    by_cases h' : q < 89
    · have hh := pair13q31 ⟨p-13,by omega⟩
      simp only [show p-13+13 = p by omega] at hh
      have gg := hh (by omega) (sift_true hp hp11) ⟨q-31,by omega⟩
      simp only [show q-31+31 = q by omega] at gg
      exact gg (by omega) (sift_true hq (by omega)) hpq
    omega
  by_cases h : p < 19
  · by_cases h' : q < 89
    · have hh := pair17q19 ⟨p-17,by omega⟩
      simp only [show p-17+17 = p by omega] at hh
      have gg := hh (by omega) (sift_true hp hp11) ⟨q-19,by omega⟩
      simp only [show q-19+19 = q by omega] at gg
      exact gg (by omega) (sift_true hq (by omega)) hpq
    omega
  by_cases h : p < 44
  · by_cases h' : q < 89
    · have hh := pair19q21 ⟨p-19,by omega⟩
      simp only [show p-19+19 = p by omega] at hh
      have gg := hh (by omega) (sift_true hp hp11) ⟨q-21,by omega⟩
      simp only [show q-21+21 = q by omega] at gg
      exact gg (by omega) (sift_true hq (by omega)) hpq
    omega
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat11 : ∀ j : Fin 2, let i := j.val + 11
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat13 : ∀ j : Fin 4, let i := j.val + 13
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat17 : ∀ j : Fin 2, let i := j.val + 17
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat19 : ∀ j : Fin 4, let i := j.val + 19
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat23 : ∀ j : Fin 6, let i := j.val + 23
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat29 : ∀ j : Fin 2, let i := j.val + 29
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat31 : ∀ j : Fin 6, let i := j.val + 31
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat37 : ∀ j : Fin 4, let i := j.val + 37
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat41 : ∀ j : Fin 6, let i := j.val + 41
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat47 : ∀ j : Fin 12, let i := j.val + 47
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat59 : ∀ j : Fin 12, let i := j.val + 59
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat71 : ∀ j : Fin 12, let i := j.val + 71
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat83 : ∀ j : Fin 20, let i := j.val + 83
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat103 : ∀ j : Fin 34, let i := j.val + 103
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat137 : ∀ j : Fin 54, let i := j.val + 137
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat191 : ∀ j : Fin 162, let i := j.val + 191
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma checkRepeat353 : ∀ j : Fin 1473, let i := j.val + 353
    i%2 = 1 → sift i = true → check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by decide +kernel

private lemma checkRepeat (i : ℕ) (hp : i.Prime) (hl : 11 ≤ i) (hu : i < 1826) :
    check 5 (39062*(i^2+i+1)) (46875*i^2) 11 = true := by
  have ho : i % 2 = 1 := by obtain ⟨x,hx⟩ := hp.odd_of_ne_two (by omega);omega
  have hs := sift_true hp hl
  by_cases h : i < 13
  · have hh := checkRepeat11 ⟨i-11,by omega⟩
    simp only [show i-11+11 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 17
  · have hh := checkRepeat13 ⟨i-13,by omega⟩
    simp only [show i-13+13 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 19
  · have hh := checkRepeat17 ⟨i-17,by omega⟩
    simp only [show i-17+17 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 23
  · have hh := checkRepeat19 ⟨i-19,by omega⟩
    simp only [show i-19+19 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 29
  · have hh := checkRepeat23 ⟨i-23,by omega⟩
    simp only [show i-23+23 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 31
  · have hh := checkRepeat29 ⟨i-29,by omega⟩
    simp only [show i-29+29 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 37
  · have hh := checkRepeat31 ⟨i-31,by omega⟩
    simp only [show i-31+31 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 41
  · have hh := checkRepeat37 ⟨i-37,by omega⟩
    simp only [show i-37+37 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 47
  · have hh := checkRepeat41 ⟨i-41,by omega⟩
    simp only [show i-41+41 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 59
  · have hh := checkRepeat47 ⟨i-47,by omega⟩
    simp only [show i-47+47 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 71
  · have hh := checkRepeat59 ⟨i-59,by omega⟩
    simp only [show i-59+59 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 83
  · have hh := checkRepeat71 ⟨i-71,by omega⟩
    simp only [show i-71+71 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 103
  · have hh := checkRepeat83 ⟨i-83,by omega⟩
    simp only [show i-83+83 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 137
  · have hh := checkRepeat103 ⟨i-103,by omega⟩
    simp only [show i-103+103 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 191
  · have hh := checkRepeat137 ⟨i-137,by omega⟩
    simp only [show i-137+137 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 353
  · have hh := checkRepeat191 ⟨i-191,by omega⟩
    simp only [show i-191+191 = i by omega] at hh
    exact hh ho hs
  by_cases h : i < 1826
  · have hh := checkRepeat353 ⟨i-353,by omega⟩
    simp only [show i-353+353 = i by omega] at hh
    exact hh ho hs
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma ordinary (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (hmin : ∃ q ∈ S, q ≤ 43)
    (hn : 46875*(∏ p ∈ S, p) < 10^21)
    (e : ℕ) (he : 0 < e)
    (heq : 39062*(∏ p ∈ S, (p+1)) = 46875*(∏ p ∈ S, p)+e) :
    300 ≤ e := by
  by_contra! h
  have hh : Valid S (6+2) 39062 46875 e :=
    ⟨hc,hp,by decide,he,by omega,hn,heq⟩
  obtain ⟨q,hq,hq43⟩ := hmin
  let p := S.min' ⟨q,hq⟩
  have hm : p ∈ S := S.min'_mem _
  have hlo (x : ℕ) (hm : x ∈ S) : p ≤ x := S.min'_le x hm
  obtain ⟨hpr,hp11⟩ := hp p hm
  have hp2 : p%2=1 := by obtain ⟨u,hu⟩ := hpr.odd_of_ne_two (by omega);omega
  have hv : Valid (S.erase p) (5+2) (39062*(p+1)) (46875*p) e := by
    refine ⟨?_,fun x h => hp x (mem_of_mem_erase h),by positivity, he,by omega,?_,?_⟩
    · have := card_erase_add_one hm;omega
    · rw [mul_assoc,mul_prod_erase S (fun x => x) hm];exact hn
    · rw [mul_assoc,mul_assoc 46875,mul_prod_erase S (fun x => x+1) hm,
          mul_prod_erase S (fun x => x) hm]
      exact heq
  apply seven hv (p+2)
  · intro x hx
    obtain ⟨hne,hm'⟩ := mem_erase.mp hx
    obtain ⟨pr,hl⟩ := hp x hm'
    obtain ⟨i,hi⟩ := pr.odd_of_ne_two (by omega)
    have := hlo x hm'
    omega
  · omega
  · intro j hpr' _ hj hj89
    exact checked p j hpr hp11 (by have := hlo q hq;omega) hpr' hj hj89

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma square (S : Finset ℕ) (hc : S.card = 7)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (k : ℕ) (hk : k.Prime) (hl : 11 ≤ k) (hu : k ≤ 1825)
    (hn : 46875*k^2*(∏ p ∈ S, p) < 10^21)
    (e : ℕ) (he : 0 < e)
    (heq : 39062*(k^2+k+1)*(∏ p ∈ S, (p+1)) = 46875*k^2*(∏ p ∈ S, p)+e) :
    300 ≤ e := by
  by_contra! h
  have hh : Valid S (5+2) (39062*(k^2+k+1)) (46875*k^2) e :=
    ⟨hc,hp,by positivity,he,by omega,hn,heq⟩
  have hbad := check_false 5 _ _ 11 S hh (by decide) (fun p hm => (hp p hm).2)
  exact Bool.noConfusion ((checkRepeat k hk hl (by omega)).symm.trans hbad)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma cube (S : Finset ℕ) (hc : S.card = 7)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (k : ℕ) (hk : k.Prime) (hl : 11 ≤ k) (hu : k^2 ≤ 1825)
    (hn : 46875*k^3*(∏ p ∈ S, p) < 10^21)
    (e : ℕ) (he : 0 < e)
    (heq : 39062*(k^3+k^2+k+1)*(∏ p ∈ S, (p+1)) = 46875*k^3*(∏ p ∈ S, p)+e) :
    300 ≤ e := by
  by_contra! h
  have hh : Valid S (5+2) (39062*(k^3+k^2+k+1)) (46875*k^3) e :=
    ⟨hc,hp,by positivity,he,by omega,hn,heq⟩
  have hbad := check_false 5 _ _ 11 S hh (by decide) (fun p hm => (hp p hm).2)
  have ok : ∀ i : Fin 43, 11 ≤ i.val → i.val.Prime →
      check 5 (39062*(i.val^3+i.val^2+i.val+1)) (46875*i.val^3) 11 = true := by decide +kernel
  have uk : k < 43 := by nlinarith
  exact Bool.noConfusion ((ok ⟨k,uk⟩ hl hk).symm.trans hbad)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 45000000 in
private lemma double (S : Finset ℕ) (hc : S.card = 6)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (j k : ℕ) (hj : j.Prime) (hk : k.Prime) (hl : 11 ≤ j) (hl' : j < k) (hu : j*k ≤ 1825)
    (hn : 46875*j^2*k^2*(∏ p ∈ S, p) < 10^21)
    (e : ℕ) (he : 0 < e)
    (heq : 39062*(j^2+j+1)*(k^2+k+1)*(∏ p ∈ S, (p+1)) = 46875*j^2*k^2*(∏ p ∈ S, p)+e) :
    300 ≤ e := by
  by_contra! h
  have hk0 := hk.pos
  have hj0 := hj.pos
  have hh : Valid S (4+2) (39062*(j^2+j+1)*(k^2+k+1)) (46875*j^2*k^2) e :=
    ⟨hc,hp,by positivity,he,by omega,hn,heq⟩
  have hbad := check_false 4 _ _ 11 S hh (by decide) (fun p hm => (hp p hm).2)
  have ok : ∀ i : Fin 43, 11 ≤ i.val → i.val.Prime →
      ∀ l : Fin 166, i.val < l.val → i.val*l.val ≤ 1825 → l.val.Prime →
      check 4 (39062*(i.val^2+i.val+1)*(l.val^2+l.val+1)) (46875*i.val^2*l.val^2) 11 = true := by decide +kernel
  have uj : j < 43 := by nlinarith
  have uk : k < 166 := by nlinarith
  exact Bool.noConfusion ((ok ⟨j,uj⟩ hl hj ⟨k,uk⟩ hl' hu hk).symm.trans hbad)

end Sieve
namespace Sieve
private lemma geom (p j : ℕ) (hp : 47 ≤ p) :
    46 * (∑ i ∈ range (j+1), p^i) ≤ 47 * p^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    have := Nat.mul_le_mul_left (p^j) hp
    rw [mul_comm _ 47] at this
    omega

private lemma find_small (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (k : ℕ) (hk : 0 < k)
    (hmem : ∀ p : ℕ, p.Prime → p ∣ k → p ∈ S)
    (hab : 6*((∏ p ∈ S, p)*k) < 5*sigma 1 ((∏ p ∈ S, p)*k)) :
    ∃ q ∈ S, q ≤ 43 := by
  by_contra! h
  let X := ∏ p ∈ S, p
  let z := X*k
  have hx : 0 < X := prod_pos (fun r hm => (hp r hm).1.pos)
  have hz : z ≠ 0 := (Nat.mul_pos hx hk).ne'
  have hsub : z.primeFactors = S := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hpp,hd,_⟩
      rcases hpp.dvd_mul.mp hd with h | h
      · by_contra he
        apply hpp.coprime_iff_not_dvd.mp _ h
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes hpp (hp q hq).1).mpr (fun eq => he (eq ▸ hq))
      exact hmem p hpp h
    · intro hm
      exact ⟨(hp p hm).1,dvd_mul_of_dvd_left (dvd_prod_of_mem _ hm) k,hz⟩
  have he : (∏ p ∈ S, p^(z.factorization p)) = z := by
    rw [← hsub, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hz
  have hg : 46^8 * sigma 1 z ≤ 47^8 * z := by
    rw [sigma_one_apply, Nat.sum_divisors hz, hsub, ← hc, ← prod_const, ← prod_const]
    apply le_trans _ (le_of_eq (congrArg (fun u => (∏ _p ∈ S, 47)*u) he))
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hm
    have hl : 44 ≤ p := h p hm
    have hpr := (hp p hm).1
    have ho := hpr.odd_of_ne_two (by omega)
    have hne : p ≠ 45 := by rintro rfl;exact (by decide : ¬Nat.Prime 45) hpr
    obtain ⟨u,hu⟩ := ho
    exact geom _ _ (by omega)
  change 6*z < 5*sigma 1 z at hab
  omega
end Sieve

namespace Sieve
set_option maxHeartbeats 700000 in
private lemma weighted (T : Finset ℕ) (hc : T.card = 7)
    (hp : ∀ p ∈ T, 0 < p) (p : ℕ) (hp0 : 0 < p)
    (hX : p^4 * (∏ r ∈ T, r) ≤ 13^4 * 55^7) :
    (14*56^7) * (p * ∏ r ∈ T, r) ≤ (13*55^7) * ((p+1) * ∏ r ∈ T, (r+1)) := by
  let Z := ∏ r ∈ T, r
  let W := ∏ r ∈ T, (r+1)
  have hb : (56^56)^7 * Z^55 ≤ (55^55)^7 * W^56 := by
    have h := prod_le_prod (s:=T) (f:=fun r => (55+1)^(55+1) * r^55)
      (g:=fun r => 55^55 * (r+1)^(55+1)) (fun _ _ => Nat.zero_le _)
      (fun r h => pointwise_bound 55 r (by decide) (hp r h))
    simp only [prod_mul_distrib, prod_const, prod_pow, hc, show 55+1=56 by decide] at h
    exact h
  have hd : 14^56 * p^52 ≤ 13^52 * (p+1)^56 := by
    have h := Nat.pow_le_pow_left (pointwise_bound 13 p (by decide) hp0) 4
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h
    simpa only [show 13+1=14 by decide, show 13*4=52 by decide, show 14*4=56 by decide] using h
  have hh (x y : ℕ) :
      (14*56^7 * (x*y))^56 = (14^56 * x^52) * ((56^56)^7 * y^55) * (x^4*y) := by
    ring
  have hu (x y : ℕ) :
      (13*55^7 * (x*y))^56 = (13^52 * x^56) * ((55^55)^7 * y^56) * (13^4*55^7) := by
    ring
  have hn : (14*56^7 * (p*Z))^56 ≤ (13*55^7 * ((p+1)*W))^56 := by
    rw [hh,hu]
    exact Nat.mul_le_mul (Nat.mul_le_mul hd hb) hX
  exact le_of_not_gt (fun h => (not_lt_of_ge hn) (Nat.pow_lt_pow_left h (by decide)))

private lemma no_triple (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ r ∈ S, r.Prime) (k : ℕ) (hkm : k ∈ S)
    (hn : 46875 * (∏ r ∈ S, r) * k^3 < 10^21)
    (hr : 78124 * (∏ r ∈ S, (r+1)) < 2 * (46875 * ∏ r ∈ S, r)) : False := by
  let T := S.erase k
  let X := ∏ r ∈ S, r
  let Y := ∏ r ∈ S, (r+1)
  have hcard : T.card = 7 := by
    have h : T.card+1 = 8 := (card_erase_add_one hkm).trans hc
    omega
  have hx : k * (∏ r ∈ T, r) = X := mul_prod_erase S (fun r => r) hkm
  have hy : (k+1) * (∏ r ∈ T, (r+1)) = Y := mul_prod_erase S (fun r => r+1) hkm
  have hcap : k^4 * (∏ r ∈ T, r) ≤ 13^4 * 55^7 := by
    rw [show k^4 = k^3*k by ring, mul_assoc, hx, mul_comm]
    have hh : 46875 * (X*k^3) < 10^21 := by rw [← mul_assoc]; exact hn
    clear * - hh
    omega
  have hh := weighted T hcard (fun r hm => (hp r (mem_of_mem_erase hm)).pos) k
    (hp k hkm).pos hcap
  rw [hx, hy] at hh
  change 78124 * Y < 2 * (46875 * X) at hr
  clear * - hr hh
  omega


private lemma sig_pow (j : ℕ) :
    sigma 1 (3*5^j) = 4 * ∑ i ∈ range (j+1), 5^i := by
  have h3 : sigma 1 3 = 4 := by
    simpa [sum_range_succ] using sigma_one_apply_prime_pow (i:=1) Nat.prime_three
  rw [isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 3 5).pow_right j),
    h3,sigma_one_apply_prime_pow Nat.prime_five]

private lemma sig5 : sigma 1 9375 = 15624 := by
  rw [show 9375 = 3 * 5^5 by decide,sig_pow]; decide
private lemma sig6 : sigma 1 46875 = 78124 := by
  rw [show 46875 = 3 * 5^6 by decide,sig_pow]; decide
private lemma case_of_prime {r : ℕ} (hp : r.Prime) (h : 11 ≤ r) :
    Nat.Coprime 3 r ∧ Nat.Coprime 5 r :=
  ⟨(Nat.coprime_primes Nat.prime_three hp).mpr (by omega),
    (Nat.coprime_primes Nat.prime_five hp).mpr (by omega)⟩

private lemma sig_set (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) :
    sigma 1 (∏ p ∈ S, p) = ∏ p ∈ S, (p+1) := by
  rw [isMultiplicative_sigma.map_prod_of_prime S (fun r h => (hp r h).1)]
  apply prod_congr rfl
  intro p hm
  simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (hp p hm).1

private lemma sig_two {p : ℕ} (h : p.Prime) : sigma 1 (p^2) = p^2+p+1 := by
  rw [sigma_one_apply_prime_pow h]
  simp [sum_range_succ]
  ring

private lemma cop_set (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    {p : ℕ} (h : p.Prime) (he : p ∉ S) : p.Coprime (∏ r ∈ S, r) := by
  apply Nat.Coprime.prod_right
  intro r hr
  exact (Nat.coprime_primes h (hp r hr).1).mpr (fun eq => he (eq ▸ hr))

-- A factor with multiplicity three, or two different squared primes.
set_option maxHeartbeats 750000 in
private lemma pair (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (j k : ℕ) (hm : j ∈ S) (hm' : k ∈ S) (hle : j ≤ k) (hu : j*k ≤ 1825)
    (n : ℕ) (hn : n < 10^21) (hk : n = 46875 * (∏ p ∈ S, p)*(j*k))
    (e : ℕ) (he : 0 < e) (heq : 39062*sigma 1 ((∏ p ∈ S, p)*(j*k)) = n+e) :
    300 ≤ e := by
  let T := S.erase j
  have ht : T.card = 7 := by have hh : T.card + 1 = 8 := (card_erase_add_one hm).trans hc; omega
  have ht' : T ⊆ S := erase_subset _ _
  have hT (r : ℕ) (h : r ∈ T) := hp r (ht' h)
  have hx := mul_prod_erase S (fun r => r) hm
  change j*(∏ r ∈ T, r) = ∏ r ∈ S, r at hx
  rw [← hx] at hk heq
  obtain ⟨pj,lo⟩ := hp j hm
  have hj := cop_set T hT pj (notMem_erase _ _)
  by_cases h : j = k
  · subst k
    have hj3 : sigma 1 (j^3) = j^3+j^2+j+1 := by
      rw [sigma_one_apply_prime_pow pj]
      simp [sum_range_succ]
      ring
    have hn' : 46875*j^3*(∏ r ∈ T, r) = n := by rw [hk]; ring
    refine cube T ht hT j pj lo (by rwa [sq]) (hn'.trans_lt hn) e he ?_
    rw [hn', ← heq, show j*(∏ r ∈ T, r)*(j*j) = j^3*(∏ r ∈ T, r) by ring,
        isMultiplicative_sigma.map_mul_of_coprime (hj.pow_left 3),hj3,sig_set _ hT,mul_assoc]
  have hkm : k ∈ T := mem_erase.mpr ⟨Ne.symm h,hm'⟩
  let U := T.erase k
  have hs : U.card = 6 := by have hh : U.card + 1 = 7 := (card_erase_add_one hkm).trans ht; omega
  have hs' : U ⊆ T := erase_subset _ _
  have hU (r : ℕ) (h : r ∈ U) := hT r (hs' h)
  have hz := mul_prod_erase T (fun r => r) hkm
  change k*(∏ r ∈ U, r) = ∏ r ∈ T, r at hz
  rw [← hz] at hk heq
  have hn' : 46875*j^2*k^2*(∏ r ∈ U, r) = n := by rw [hk];ring
  have pk := (hp k hm').1
  have hk' := cop_set U hU pk (notMem_erase _ _)
  have hju := cop_set U hU pj (fun hh => notMem_erase _ _ (hs' hh))
  have hjk := (Nat.coprime_primes pj pk).mpr h
  have hcop := (hjk.pow_right 2).mul_right hju
  refine double U hs hU j k pj pk lo (lt_of_le_of_ne hle h) hu (hn'.trans_lt hn) e he ?_
  rw [hn', ← heq, show j*(k*(∏ r ∈ U, r))*(j*k) = j^2*(k^2*(∏ r ∈ U, r)) by ring,
      isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left 2),
      isMultiplicative_sigma.map_mul_of_coprime (hk'.pow_left 2),sig_two pj,sig_two pk,sig_set _ hU]
  ring

private lemma one_extra (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (k : ℕ) (hm : k ∈ S) (hu : k ≤ 1825)
    (n : ℕ) (hn : n < 10^21) (hk : n = 46875 * (∏ p ∈ S, p)*k)
    (e : ℕ) (he : 0 < e) (heq : 39062*sigma 1 ((∏ p ∈ S, p)*k) = n+e) :
    300 ≤ e := by
  let T := S.erase k
  have ht : T.card = 7 := by have hh : T.card + 1 = 8 := (card_erase_add_one hm).trans hc; omega
  have ht' : T ⊆ S := erase_subset _ _
  have hT (r : ℕ) (h : r ∈ T) := hp r (ht' h)
  have hx := mul_prod_erase S (fun r => r) hm
  change k*(∏ r ∈ T, r) = ∏ r ∈ S, r at hx
  rw [← hx] at hk heq
  obtain ⟨pk,lo⟩ := hp k hm
  have hc' := cop_set T hT pk (notMem_erase _ _)
  have hn' : 46875*k^2*(∏ r ∈ T, r) = n := by rw [hk];ring
  refine square T ht hT k pk lo hu (hn'.trans_lt hn) e he ?_
  rw [hn', ← heq, show k*(∏ r ∈ T, r)*k = k^2*(∏ r ∈ T, r) by ring,
      isMultiplicative_sigma.map_mul_of_coprime (hc'.pow_left 2),sig_two pk,sig_set _ hT,mul_assoc]

set_option maxHeartbeats 1400000 in
private lemma finish (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (n k : ℕ) (hk : n = 46875 * (∏ p ∈ S, p) * k)
    (hmem : ∀ p : ℕ, p.Prime → p ∣ k → p ∈ S)
    (hn : n < 10^21) (hn0 : 0 < n) (ha : n.Abundant)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : n.Pseudoperfect := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  change n = 46875*X*k at hk
  have hx : 0 < X := prod_pos (fun r hm => (hp r hm).1.pos)
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (Dvd.intro_left _ hk.symm) hn0
  have hbig : 46875*X ∣ n := ⟨k,hk⟩
  have hle := Nat.le_of_dvd hn0 hbig
  have hcop (j : ℕ) : Nat.Coprime (3*5^j) X := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨a,b⟩ := case_of_prime (hp r hr).1 (hp r hr).2
    exact a.mul_left (b.pow_left _)
  have hsX : sigma 1 X = Y := by
    unfold X Y
    rw [isMultiplicative_sigma.map_prod_of_prime S (fun r h => (hp r h).1)]
    apply prod_congr rfl
    intro p hm
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (hp p hm).1
  have hproper (d : ℕ) (hd : d ∣ 46875) (hl : d*X < n) :
      sigma 1 (d*X) < 2 * (d*X) := by
    have hsmall := hdef _ (Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul hd (dvd_refl X)).trans hbig,hl⟩)
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right hsmall _
  have hprev : 15624*Y < 2*(9375*X) := by
    have hh := hproper 9375 (by decide) (by omega)
    rw [isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 9375 X from hcop 5),
      sig5,hsX] at hh
    exact hh
  have hku : k ≤ 1825 := by
    have hlo : 43^8 < X := by
      by_contra! ht
      have hh : 44^8*X ≤ 43^8*Y := lower_bound S 8 hc (fun r h => (hp r h).1.pos) 43 (by decide) ht
      clear * - hprev hh
      omega
    by_contra! ht
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 46875 hlo.le) ht
    omega
  have hcopk (j : ℕ) : Nat.Coprime (3*5^j) k := by
    have h3 : Nat.Coprime 3 k := by
      apply Nat.prime_three.coprime_iff_not_dvd.mpr
      intro hd
      have := (hp _ (hmem _ Nat.prime_three hd)).2
      omega
    have h5 : Nat.Coprime 5 k := by
      apply Nat.prime_five.coprime_iff_not_dvd.mpr
      intro hd
      have := (hp _ (hmem _ Nat.prime_five hd)).2
      omega
    exact h3.mul_left (h5.pow_left _)
  have hcop' (j : ℕ) : Nat.Coprime (3*5^j) (X*k) := (hcop j).mul_right (hcopk j)
  let V := sigma 1 (X*k)
  have hab : 2*n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  have heq : sigma 1 n = 78124*V := by
    rw [hk,mul_assoc,isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime 46875 (X*k) from hcop' 6),sig6]
  have hnk : n = 46875*(X*k) := by rw [hk,mul_assoc]
  have hlim : 15624*V < 2*(9375*(X*k)) := by
    have hsmall := hdef (9375*(X*k)) (Nat.mem_properDivisors.mpr (by
      rw [hnk]
      exact ⟨Nat.mul_dvd_mul (by decide : 9375 ∣ 46875) (dvd_refl _),
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)⟩))
    have hh : sigma 1 (9375*(X*k)) < 2*(9375*(X*k)) := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
      exact Nat.add_lt_add_right hsmall _
    rw [isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime 9375 (X*k) from hcop' 5),sig5] at hh
    exact hh
  let e := 39062*V-n
  have he : 0 < e := by unfold e; omega
  have heq' : 39062*V = n+e := by unfold e; omega
  have hu : sigma 1 n - 2*n ≤ 6*(X*k) := by omega
  have hmin := find_small S hc hp k hk0 hmem (by change 6*(X*k) < 5*V; omega)
  have facts : 300 ≤ e := by
    by_cases h1 : k = 1
    · rw [h1,mul_one] at hk
      have hv : V = Y := by unfold V; rw [h1,mul_one,hsX]
      rw [hv,hk] at heq'
      exact ordinary S hc hp hmin (by rw [← hk];exact hn) e he heq'
    have hr : 78124 * Y < 2 * (46875*X) := by
      have hh := hproper 46875 (dvd_refl _) (by
        rw [hk];exact lt_mul_of_one_lt_right (by omega) (by omega))
      rw [isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 46875 X from hcop 6),
        sig6,hsX] at hh
      exact hh
    by_cases h : k.Prime
    · exact one_extra S hc hp k (hmem _ h (dvd_refl _)) hku n hn hk e he heq'
    let p := k.minFac
    have hpp : p.Prime := Nat.minFac_prime h1
    have hm : p ∈ S := hmem p hpp (Nat.minFac_dvd k)
    obtain ⟨q,hq⟩ : p ∣ k := Nat.minFac_dvd k
    have hd : q ∣ k := by rw [hq]; exact dvd_mul_left _ _
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hd hk0
    have hq1 : q ≠ 1 := by
      intro hq1
      rw [hq1,mul_one] at hq
      exact h (hq.symm ▸ hpp)
    have hqprime : q.Prime := by
      by_contra hnq
      have hle : p ≤ q.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le ((Nat.minFac_dvd q).trans hd)
      have hlim : p^2 ≤ q := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hq0 hnq)
      have hle' : p^3 ≤ k := by rw [hq,pow_succ']; exact Nat.mul_le_mul_left _ hlim
      exact no_triple S hc (fun r h => (hp r h).1) p hm
        ((Nat.mul_le_mul_left (46875*X) hle').trans_lt (hk ▸ hn)) hr
    have heq'' : 39062*sigma 1 (X*(p*q)) = n+e := by rw [← hq];exact heq'
    exact pair S hc hp p q hm (hmem _ hqprime hd) (Nat.minFac_le_of_dvd hqprime.two_le hd)
      (by rw [← hq];exact hku) n hn (by rw [← hq];exact hk) e he heq''
  obtain ⟨t,ht,hst⟩ := cover S hc hp hmin (hle.trans_lt hn) k hk0 hku (hcopk 6)
    (sigma 1 n - 2*n) (by omega) hu
  apply pseudoperfect_of_excess_subset ha _ hst
  intro d hd
  have hde : d ≤ sigma 1 n - 2*n := by
    rw [← hst]
    exact single_le_sum (f:=fun r => r) (fun _ _ => Nat.zero_le _) hd
  exact Nat.mem_properDivisors.mpr ⟨(ht d hd).trans (dvd_of_eq hk.symm), by omega⟩

end Sieve
theorem solve : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1.H1 := by
  intro n hn ho ha hdef h3 hcard h9 _ h7 h5 h5'
  have hn0 := ho.pos
  let A : Finset ℕ := {3,5}
  have hA : A ⊆ n.primeFactors := by
    intro p hp
    simp [A] at hp
    rcases hp with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide,(by decide : 5 ∣ 15625).trans h5,hn0.ne'⟩
  let S := n.primeFactors \ A
  have hc : S.card = 8 := by
    unfold S
    rw [card_sdiff_of_subset hA, hcard, show A.card = 2 by decide]
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 11 ≤ p := by
    obtain ⟨hm,he⟩ := mem_sdiff.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have hsmall : ∀ i : Fin 11, i.val.Prime → i.val ∉ A → i.val = 2 ∨ i.val = 7 := by
      unfold A
      decide
    rcases hsmall ⟨p,hlt⟩ hpr he with h|h
    · change p = 2 at h
      exact ho.not_two_dvd_nat (h ▸ hd)
    · change p = 7 at h
      exact h7 (h ▸ hd)
  let X := ∏ p ∈ S, p
  have hbase : 46875 ∣ n :=
    (by decide : Nat.Coprime 3 15625).mul_dvd_of_dvd_of_dvd h3 h5
  have hcop : Nat.Coprime 46875 X := by
    apply Nat.Coprime.prod_right
    intro p h
    obtain ⟨a,b⟩ := Sieve.case_of_prime (hp p h).1 (hp p h).2
    exact a.mul_left (b.pow_left 6)
  have hdiv : X ∣ n := dvd_trans
    (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
  obtain ⟨k,hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hbase hdiv
  have hkn : k ∣ n := by rw [hk]; exact dvd_mul_left k _
  have hmem (p : ℕ) (h : p.Prime) (hd : p ∣ k) : p ∈ S := by
    have hne : p ≠ 5 := by
      rintro rfl
      apply h5'
      rw [hk]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 15625 ∣ 46875) X) hd
    refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨h,hd.trans hkn,hn0.ne'⟩,?_⟩
    have hne3 : p ≠ 3 := by
      rintro rfl
      apply h9
      rw [hk]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (by decide : 3 ∣ 46875) X) hd
    simp [A,hne,hne3]
  exact Sieve.finish S hc hp n k hk hmem hn hn0 ha hdef

end OMA.E470AtFive6

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1.H1 := OMA.E470AtFive6.solve
