import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-
Suppose the valuation at three is four, five divides n and seven does not.
When 25 divides n, deficiency at two intermediate divisors and the
size cap leave only n = 2025 X and n = 10125 X, where X is the
product of eight distinct primes. To rule out a repeated prime p in X,
we bound the product of the seven remaining primes separately.

An upper bound for the least prime in X lets us propagate the interval
of multiples of three obtained from the divisors of 405. In the case
of 2025 X we also use 25 and 75 to shift this interval, and rule out
the exceptional excess 22 using Euclidean division.

The subset-mask certificate and complement argument are adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
namespace OMA.E470FourThrees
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


namespace Excess22

def cut : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, a, b, u, v =>
    if u == 0 || a == 0 then true
    else if a ≤ 22 then false
    else if v == 0 then true
    else if b ≤ 22 then false
    else if b < a then
      let c := a % b
      cut fuel c b u (c*u/b)
    else
      let c := b % a
      cut fuel a c ((c*v+22)/a) v

def test (a b : Nat) : Bool :=
  cut 40 a b ((2*10^21+22)/a) (2*10^21/b)

def sift (q : Nat) : Bool :=
  q % 5 != 0 && q % 7 != 0 && q % 11 != 0

def scan (r a b : Nat) (next : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, q =>
    if 2*10^21 ≤ b*q^r then true
    else if a*(q+1)^r ≤ b*q^r then true
    else if (!sift q || next q) then scan r a b next fuel (q+6)
    else false

def block (r a b : Nat) : Bool :=
  decide (2*10^21 ≤ b*(r*a/(b-a+23))^r)

def check : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, _ => block 3 a b || test (8*a) b
  | depth+1, a, b, q =>
    let r := depth+4
    if block r a b then true
    else if depth == 0 && test (16*a) b then true
    else scan r a b (fun x => check depth (a*(x+1)) (b*x) (x+6)) 128 q

-- The equation a*x = b*y + e is preserved by Euclidean division.
-- A vanishing upper bound excludes all positive solutions.
private lemma cut_false {e : Nat} (he : 0 < e) (he22 : e ≤ 22) (fuel a b u v x y : Nat)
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
              rw [mul_comm,heq]; exact Nat.add_le_add (Nat.mul_le_mul_left _ hv) he22)) hv heq

private lemma sift_true {q : Nat} (hp : q.Prime) (hq : 13 ≤ q) : sift q = true := by
  have h (d : Nat) (h1 : 1 < d) (h2 : d < 13) : q % d ≠ 0 := by
    intro hr
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hr) with h | h <;> omega
  simp [sift, h 5 (by decide) (by decide), h 7 (by decide) (by decide),
    h 11 (by decide) (by decide)]

private lemma bern (R r : ℕ) : (R+r) * R^r ≤ R*(R+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,← mul_assoc R]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    nlinarith only [Nat.zero_le (r*R^r)]

private structure Valid (S : Finset ℕ) (r a b e : ℕ) : Prop where
  hc : S.card = r
  hp : ∀ p ∈ S, p.Prime ∧ 13 ≤ p ∧ p%3 = 1
  hb : 0 < b
  he : 0 < e
  he22 : e ≤ 22
  hcap : b*(∏ p ∈ S, p) < 2*10^21
  heq : a*(∏ p ∈ S, (p+1)) = b*(∏ p ∈ S, p)+e

variable {S : Finset ℕ} {r a b e : ℕ}

private lemma cap (h : Valid S r a b e) (hr : 0 < r) :
    b * (r*a/(b-a+23))^r < 2*10^21 := by
  let R := r*a/(b-a+23)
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
  have hc : (b+23)*R ≤ a*(R+r) := by
    have hdiv : R*(b-a+23) ≤ r*a := Nat.div_mul_le_self _ _
    have htr := Nat.mul_le_mul_right R (show b ≤ a+(b-a) by omega)
    nlinarith only [hdiv,htr]
  have hhi : (b+23) * R^r ≤ a * (R+1)^r := by
    apply Nat.le_of_mul_le_mul_left _ hR
    calc
      R * ((b+23)*R^r) = ((b+23)*R) * R^r := by ring
      _ ≤ a*(R+r) * R^r := Nat.mul_le_mul_right _ hc
      _ = a*((R+r)*R^r) := by ring
      _ ≤ a*(R*(R+1)^r) := Nat.mul_le_mul_left a (bern R r)
      _ = _ := by ring
  have hh : (b+23)*X ≤ a*Y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) hR)
    calc
      R^r * ((b+23)*X) = ((b+23)*R^r)*X := by ring
      _ ≤ a*(R+1)^r * X := Nat.mul_le_mul_right _ hhi
      _ = a*((R+1)^r * X) := by ring
      _ ≤ a*(R^r*Y) := Nat.mul_le_mul_left a hlow
      _ = _ := by ring
  have heq : a*Y = b*X+e := h.heq
  have he := h.he22
  rw [add_mul] at hh
  omega

private lemma test_false (h : Valid S r a b e) : test (2^r*a) b = false := by
  have hd : 2^r ∣ ∏ q ∈ S, (q+1) := by
    rw [← h.hc, ← prod_const]
    apply prod_dvd_prod_of_dvd
    intro q hq
    have hq' := (h.hp q hq).1.odd_of_ne_two (by have := (h.hp q hq).2.1; omega)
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
  have hcap : b*y < 2*10^21 := h.hcap
  exact cut_false h.he h.he22 _ _ _ _ _ x y hx'
    ((Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; have := h.he22; omega))
    ((Nat.le_div_iff_mul_le h.hb).mpr (by rw [mul_comm]; exact hcap.le)) heq

private lemma cutoff (h : Valid S r a b e) {q : Nat} (hlo : ∀ p ∈ S, q ≤ p) (hq : 0 < q) :
    b*q^r < 2*10^21 ∧ b*q^r < a*(q+1)^r := by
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
    (fuel q : Nat) (hq : q ≤ p) (hq' : q%6 = 1) :
    scan r a b next fuel q = false := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨h1,h2⟩ := cutoff h (fun x hx => hq.trans (hmin x hx)) (by omega)
    rw [scan, if_neg (not_le_of_gt h1), if_neg (not_le_of_gt h2)]
    obtain ⟨hpr,hp13,hp3⟩ := h.hp p hp
    by_cases he : q = p
    · rw [he, sift_true hpr hp13, hn]; rfl
    have hp6 : p%6 = 1 := by
      obtain ⟨t,ht⟩ := hpr.odd_of_ne_two (by omega)
      omega
    split
    · exact ih _ (by omega) (by omega)
    · rfl

private lemma check_false (j a b q : Nat) (S : Finset Nat) (h : Valid S (j+3) a b e)
    (hq : q%6 = 1) (hlo : ∀ p ∈ S, q ≤ p) : check j a b q = false := by
  induction j generalizing a b q S with
  | zero =>
    have hc := cap h (by decide)
    have ht : test (8*a) b = false := test_false h
    simp only [check, block, decide_eq_false (not_le_of_gt hc), ht, Bool.false_or]
  | succ j ih =>
    have hc := cap h (by omega)
    have ht : (j == 0 && test (16*a) b) = false := by
      by_cases hj : j = 0
      · subst j
        exact (show test (16*a) b = false from test_false h)
      · simp [hj]
    have hs : S.Nonempty := card_pos.mp (h.hc.symm ▸ Nat.succ_pos _)
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    have hmin : ∀ x ∈ S, p ≤ x := fun x hm => S.min'_le x hm
    obtain ⟨hpr,hp13,hp3⟩ := h.hp p hp
    have hp6 : p%6 = 1 := by
      obtain ⟨t,ht'⟩ := hpr.odd_of_ne_two (by omega)
      omega
    have hx : Valid (S.erase p) (j+3) (a*(p+1)) (b*p) e := by
      refine ⟨?_,fun x hm => h.hp x (mem_of_mem_erase hm),Nat.mul_pos h.hb hpr.pos,
        h.he,h.he22,?_,?_⟩
      · have hcard := h.hc
        have := card_erase_add_one hp
        omega
      · rw [mul_assoc,mul_prod_erase S (fun x => x) hp]
        exact h.hcap
      · rw [mul_assoc, mul_assoc b, mul_prod_erase S (fun x => x) hp,
          mul_prod_erase S (fun x => x+1) hp]
        exact h.heq
    have hl : ∀ x ∈ S.erase p, p+6 ≤ x := by
      intro x hm
      obtain ⟨hne,hm'⟩ := mem_erase.mp hm
      obtain ⟨hxp,hx13,hx3⟩ := h.hp x hm'
      obtain ⟨t,ht'⟩ := hxp.odd_of_ne_two (by omega)
      have := hmin x hm'
      omega
    have hs' := scan_false h p hp hmin (fun x => check j (a*(x+1)) (b*x) (x+6))
      (ih _ _ _ _ hx (by omega) hl) 128 q (hlo p hp) hq
    have hb : block (j+4) a b = false := decide_eq_false (not_le_of_gt hc)
    simp only [check, hb, ht, hs', Bool.false_eq_true, if_false]


-- If no prime is 2 modulo 3, scan only primes 1 modulo 6.
-- The last three primes are handled at once by the Euclidean test.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
lemma exclude (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 13 ≤ p ∧ p%3 = 1)
    (hn : 2025 * (∏ p ∈ S, p) < 10^21) :
    3751 * (∏ p ∈ S, (p+1)) ≠ 4050 * (∏ p ∈ S, p) + 22 := by
  intro hh
  have h : Valid S 8 3751 4050 22 :=
    ⟨hc,hp,by decide,by decide,by decide,by omega,hh⟩
  have ht := check_false 5 3751 4050 13 S h (by decide) (fun p hm => (hp p hm).2.1)
  exact Bool.noConfusion ((show check 5 3751 4050 13 = true by decide +kernel).symm.trans ht)

end Excess22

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

private def Rep (m x : ℕ) : Prop :=
  ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ ∑ d ∈ t, d = x


-- A direct bit-mask certificate for consecutive multiples of three.
private def three (l : List ℕ) (C : ℕ) : Bool :=
  let m := subsetMask l
  (List.range (C+1)).all fun i => m.testBit (3*i)

private lemma bits {l : List ℕ} {B C : ℕ} (hn : l.Nodup)
    (hd : ∀ d ∈ l, d ∣ B) (hh : three l C = true) {i : ℕ}
    (hi : i ≤ C) : Rep B (3*i) := by
  have ht := List.all_eq_true.mp hh i (List.mem_range.mpr (by omega))
  obtain ⟨t,ht',hs⟩ := subsetSum_of_testBit hn ht
  exact ⟨t,fun d h => hd d (List.mem_toFinset.mp (ht' h)),hs⟩


-- Add one more p-adic layer. A divisor from the new layer is
-- divisible by p^(a+1), which no divisor from a previous layer is.
private lemma join {M p a x y : ℕ} (hp : 0 < p) (hf : ¬ p ∣ M)
    (hx : Rep (M*p^a) x) (hy : Rep M y) :
    Rep (M*p^(a+1)) (x + p^(a+1)*y) := by
  obtain ⟨t,ht,st⟩ := hx
  obtain ⟨u,hu,su⟩ := hy
  have hdis : Disjoint t (u.image (p^(a+1)*·)) := by
    refine disjoint_left.mpr ?_
    intro d hd hd'
    obtain ⟨v,_,rfl⟩ := mem_image.mp hd'
    have hh := (dvd_mul_right (p^(a+1)) v).trans (ht _ hd)
    rw [pow_succ,mul_comm M] at hh
    exact hf (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp a) hh)
  refine ⟨t ∪ u.image (p^(a+1)*·),?_,?_⟩
  · intro d hd
    rcases mem_union.mp hd with hd | hd
    · rw [pow_succ,← mul_assoc]
      exact (ht d hd).trans (dvd_mul_right _ _)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    rw [mul_comm M]
    exact Nat.mul_dvd_mul_left _ (hu _ hv)
  · rw [sum_union hdis,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left
        (pow_pos hp (a+1)) h), ← mul_sum, st, su]

private def Dense (B C X : ℕ) := ∀ i ≤ C*X, Rep (B*X) (3*i)

private lemma grow {B C X p : ℕ} (d : Dense B C X) (hp : 0 < p)
    (hf : ¬ p ∣ B*X) (hs : p ≤ C*X) (a : ℕ) : Dense B C (X*p^a) := by
  induction a with
  | zero => simpa using d
  | succ a ih =>
    intro i hi
    let w := p^(a+1)
    have hw : 0 < w := pow_pos hp _
    have hq : i / w ≤ C*X := (Nat.div_le_div_right (by rw [mul_assoc]; exact hi :
        i ≤ C*X*w)).trans (by rw [Nat.mul_div_cancel _ hw])
    have hr : i % w ≤ C*(X*p^a) := by
      rw [← mul_assoc]
      exact (Nat.mod_lt _ hw).le.trans (by unfold w; rw [pow_succ']; exact Nat.mul_le_mul_right _ hs)
    have hr' := ih _ hr
    rw [← mul_assoc B] at hr' ⊢
    have z := join hp hf hr' (d _ hq)
    rw [show 3 * (i % w) + p^(a+1) * (3*(i/w)) = 3*i by
      calc
        _ = 3 * (i % w + w*(i/w)) := by unfold w; ring
        _ = _ := by rw [Nat.mod_add_div]] at z
    exact z


private def seed : List ℕ := [1,3,5,9,15,27,45,81,135,405]

private lemma seed_dense : Dense 405 107 1 := by
  intro i hi
  rw [mul_one] at hi ⊢
  exact bits (l:=seed) (by decide) (by decide) (by decide +kernel) hi

private def small : List ℕ := [1,3,5,9,15,25,27,45,75,81]

private lemma small_four (i : ℕ) (hi : i < 100) (h4 : i%6 = 4) (hne : i ≠ 22) :
    Rep 2025 i := by
  have ht : ∀ j : Fin 100, j.val%6 = 4 → j.val ≠ 22 →
      (subsetMask small).testBit j.val = true := by decide +kernel
  obtain ⟨t,ht',hs⟩ := subsetSum_of_testBit (show small.Nodup by decide)
    (ht ⟨i,hi⟩ h4 hne)
  exact ⟨t,fun d hm => (by decide : ∀ d ∈ small, d ∣ 2025) d (List.mem_toFinset.mp (ht' hm)),hs⟩

-- At most two of the remaining primes can be below 17.
private def minprod (i : ℕ) := if i = 7 then 11^2*17^5 else 11^i

private lemma product_floor (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ 11 ≤ p) (hf : ∀ p ∈ T, 0 < f p) :
    minprod T.card ≤ ∏ p ∈ T, p^f p := by
  have hz (U : Finset ℕ) (hu : U ⊆ T) (m : ℕ) (h : ∀ p ∈ U, m ≤ p) :
      m^U.card ≤ ∏ p ∈ U, p^f p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm =>
      (h p hm).trans (Nat.le_self_pow (hf p (hu hm)).ne' p))
  unfold minprod
  split
  next hc =>
    let U := T.filter (· < 17)
    have hu : U ⊆ T := filter_subset _ _
    have hsmall : U ⊆ ({11,13} : Finset ℕ) := by
      intro p hm
      obtain ⟨hpr,hl⟩ := hp p (hu hm)
      have ht : ∀ i : Fin 17, i.val.Prime → 11 ≤ i.val → i.val ∈ ({11,13} : Finset ℕ) := by decide
      exact ht ⟨p,(mem_filter.mp hm).2⟩ hpr hl
    have hcard : U.card ≤ 2 := card_le_card hsmall
    rw [← prod_sdiff hu]
    apply le_trans _ (Nat.mul_le_mul (hz _ sdiff_subset 17 (fun p hm => by
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hm
      exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨ht,h⟩))))
      (hz U hu 11 (fun p hm => (hp p (hu hm)).2)))
    rw [card_sdiff_of_subset hu,hc]
    exact (by decide : ∀ i : Fin 3, 11^2*17^5 ≤ 17^(7-i.val)*11^i.val) ⟨U.card,by omega⟩
  · exact hz T (Subset.refl T) 11 (fun p h => (hp p h).2)

private lemma coprime_base {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (e : ℕ) :
    Nat.Coprime (3^4*5^e) p := by
  exact Nat.Coprime.mul_left
    (((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_left 4)
    (((Nat.coprime_primes Nat.prime_five hp).mpr (by omega)).pow_left e)

-- The size cap gives p ≤ 107 X at each step if the largest
-- remaining prime p is removed first in the induction.
private lemma dense_all
    (S : Finset ℕ) (hc : S.card ≤ 8) (f : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hf : ∀ p ∈ S, 0 < f p)
    (hmin : S.Nonempty → ∃ p ∈ S, p ≤ 107)
    (hlim : ∀ p ∈ S, (∏ r ∈ S, r^f r) * p^(8-S.card) ≤ 2470000000000000000) :
    Dense 405 107 (∏ r ∈ S, r^f r) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · let p := S.max' hs
      have hm : p ∈ S := S.max'_mem hs
      let T := S.erase p
      have hT : T ⊆ S := erase_subset _ _
      have hcard : T.card + 1 = S.card := card_erase_add_one hm
      let X := ∏ r ∈ T, r^f r
      have he : p^f p * X = ∏ r ∈ S, r^f r := mul_prod_erase S (fun r => r^f r) hm
      have hpr := (hp p hm).1
      have hpf : p ≤ p^f p := Nat.le_self_pow (hf p hm).ne' p
      have hh : Dense 405 107 X := by
        refine ih T (erase_ssubset hm) (by omega) (fun r hr => hp r (hT hr))
          (fun r hr => hf r (hT hr)) ?_ ?_
        · intro hne
          obtain ⟨q,hq,hq'⟩ := hmin hs
          by_cases hh : q = p
          · obtain ⟨r,hr⟩ := hne
            exact ⟨r,hr,(S.le_max' r (hT hr)).trans (by rw [hh] at hq'; exact hq')⟩
          · exact ⟨q,mem_erase.mpr ⟨hh,hq⟩,hq'⟩
        intro r hr
        rw [show 8-T.card = 8-S.card+1 by omega, pow_succ', ← mul_assoc]
        have hg : X*r ≤ ∏ r ∈ S, r^f r := by
          rw [← he, mul_comm X]
          exact Nat.mul_le_mul_right _ ((S.le_max' r (hT hr)).trans hpf)
        exact (Nat.mul_le_mul_right _ hg).trans (hlim r (hT hr))
      have hl : minprod T.card ≤ X := product_floor T f (fun r hr => hp r (hT hr))
        (fun r hr => hf r (hT hr))
      have hstep : p ≤ 107*X := by
        by_cases h0 : T.card = 0
        · obtain ⟨q,hq,hq'⟩ := hmin hs
          have heq : q = p := by
            by_contra hne
            have ht : 0 < T.card := card_pos.mpr ⟨q,mem_erase.mpr ⟨hne,hq⟩⟩
            omega
          have hx : 0 < X := prod_pos (fun r hr => pow_pos (hp r (hT hr)).1.pos _)
          rw [heq] at hq'
          omega
        by_contra! h
        have hn : minprod T.card * (107*minprod T.card)^(8-T.card) ≤ 2470000000000000000 := by
          have hhi := hlim p hm
          have hle : p*X * p^(8-S.card) ≤ 2470000000000000000 := by
            rw [← he] at hhi
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpf)).trans hhi
          rw [mul_comm p X, mul_assoc, ← pow_succ', show 8-S.card+1 = 8-T.card by omega] at hle
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hle
        have ht : ∀ i : Fin 8, 0 < i.val → 2470000000000000000 < minprod i.val * (107*minprod i.val)^(8-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩ (by change 0 < T.card; omega))
      have hcop : p.Coprime (405*X) := by
        apply Nat.Coprime.mul_right (coprime_base hpr (hp p hm).2 1).symm
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        exact ((Nat.coprime_primes hpr (hp q hq').1).mpr hne.symm).pow_right _
      rw [← he, mul_comm (p^f p)]
      exact grow hh hpr.pos (hpr.coprime_iff_not_dvd.mp hcop) hstep (f p)
    · rw [not_nonempty_iff_eq_empty.mp hs,prod_empty]
      exact seed_dense

private lemma excess_bound {n p m a : ℕ} (hn : 0 < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp : p.Prime) (ha : 0 < a) (hc : p.Coprime m) (he : n = p^a*m) :
    sigma 1 n - 2*n < 2*m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have heq : n = p*(p^k*m) := by rw [he,pow_succ',mul_assoc]
  have hd : p^k*m ∣ n := by rw [heq]; exact dvd_mul_left _ _
  have hx := Nat.pos_of_dvd_of_pos hd hn
  have hlt : p^k*m < n := heq.symm ▸ lt_mul_of_one_lt_left hx hp.one_lt
  have hm : m ∣ p^k*m := dvd_mul_left _ _
  have hs (d : ℕ) (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2*d := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right (hdef d (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)) _
  have hs1 := hs m (hm.trans hd) ((Nat.le_of_dvd hx hm).trans_lt hlt)
  have hs2 := Nat.mul_lt_mul_of_pos_left (hs _ hd hlt) hp.pos
  rw [show p*(2*(p^k*m)) = 2*n by rw [heq]; ring] at hs2
  have hw : sigma 1 (p^(k+1)) = p * sigma 1 (p^k) + 1 := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, sum_range_succ']
    simp only [pow_succ',pow_zero, mul_sum]
  have hh : sigma 1 n = p*sigma 1 (p^k*m) + sigma 1 m := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (k+1)),
      isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left k),hw]
    ring
  clear * - hs1 hs2 hh
  omega

private lemma sig405 : sigma 1 405 = 726 := by
  rw [show 405 = 3^4*5^1 by decide, isMultiplicative_sigma.map_mul_of_coprime
    (by decide : Nat.Coprime (3^4) (5^1)),sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow Nat.prime_five]
  decide

private lemma sig2025 : sigma 1 2025 = 3751 := by
  rw [show 2025 = 3^4*5^2 by decide, isMultiplicative_sigma.map_mul_of_coprime
    (by decide : Nat.Coprime (3^4) (5^2)),sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow Nat.prime_five]
  decide

private lemma sig10125 : sigma 1 10125 = 18876 := by
  rw [show 10125 = 3^4*5^3 by decide, isMultiplicative_sigma.map_mul_of_coprime
    (by decide : Nat.Coprime (3^4) (5^3)),sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow Nat.prime_five]
  decide

private lemma small_excess {n m : ℕ} (hn0 : 0 < n) (hno : ¬ 243 ∣ n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (heq : n = 3^4*m) :
    sigma 1 n - 2*n < 2*m := by
  have hc : Nat.Coprime 3 m := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    apply hno
    rw [heq]
    exact Nat.mul_dvd_mul (dvd_refl (3^4)) h
  exact excess_bound hn0 hdef Nat.prime_three (by decide : 0 < 4) hc heq

private lemma abundant_cover {n e : ℕ} (ha : n.Abundant) (he : e = sigma 1 n - 2*n)
    (hl : e < n) (hr : Rep n e) : n.Pseudoperfect := by
  obtain ⟨t,ht,hst⟩ := hr
  apply pseudoperfect_of_excess_subset ha _ (hst.trans he)
  intro d htd
  have hle : d ≤ e := by
    rw [← hst]
    exact single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _) htd
  exact Nat.mem_properDivisors.mpr ⟨ht d htd,hle.trans_lt hl⟩

private lemma dense_top {S : Finset ℕ} (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (f : ℕ → ℕ) (hf : ∀ p ∈ S, 0 < f p)
    (hmin : ∃ p ∈ S, p ≤ 107)
    (h : 405 * (∏ p ∈ S, p^f p) < 10^21) : Dense 405 107 (∏ p ∈ S, p^f p) := by
  apply dense_all S hc.le f hp hf (fun _ => hmin)
  intro p _
  rw [hc,Nat.sub_self,pow_zero,mul_one]
  omega

private lemma from_three {X e : ℕ} (hd : Dense 405 107 X) (he : e < 250*X)
    (hm : e%6 = 0) : Rep (405*X) e := by
  have hh := hd (e/3) (by omega)
  rw [show 3*(e/3) = e by omega] at hh
  exact hh

-- When the valuation at 5 is two, reserve the two extra divisors 25
-- and 75. They are absent from every representation coming from 405 X.
private lemma shifted {X e : ℕ} (hcop : Nat.Coprime 25 X) (hd : Dense 405 107 X)
    (he : e < 250*X) (hm : e%6 = 0 ∨ e%6 = 4) (hne : e ≠ 22) : Rep (2025*X) e := by
  have hdiv : 405*X ∣ 2025*X := Nat.mul_dvd_mul (by decide : 405 ∣ 2025) (dvd_refl X)
  rcases hm with h | h
  · obtain ⟨t,ht,hs⟩ := from_three hd he h
    exact ⟨t,fun d hm => (ht d hm).trans hdiv,hs⟩
  by_cases hsmall : e < 100
  · obtain ⟨t,ht,hs⟩ := small_four e hsmall h hne
    exact ⟨t,fun d hm => (ht d hm).trans (dvd_mul_right _ _),hs⟩
  obtain ⟨t,ht,hs⟩ := from_three (e:=e-100) hd (by omega) (by omega)
  have hno : ¬ 25 ∣ 405*X := fun h => (by decide : ¬ 25 ∣ 405)
    (hcop.dvd_of_dvd_mul_right h)
  have h25 : 25 ∉ t := fun h => hno (ht _ h)
  have h75 : 75 ∉ t := fun h => hno ((by decide : 25 ∣ 75).trans (ht _ h))
  refine ⟨insert 25 (insert 75 t),?_,?_⟩
  · intro d hm
    simp only [mem_insert] at hm
    rcases hm with rfl | rfl | hm
    · exact (by decide : 25 ∣ 2025).trans (dvd_mul_right _ _)
    · exact (by decide : 75 ∣ 2025).trans (dvd_mul_right _ _)
    · exact (ht d hm).trans hdiv
  · rw [sum_insert (by simp [h25]),sum_insert h75,hs]
    omega

private lemma mod_three (S : Finset ℕ) (hp : ∀ p ∈ S, p%3 = 1) :
    (∏ p ∈ S, (p+1)) % 3 = 2^S.card % 3 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hm ih =>
    have hp' := hp p (mem_insert_self _ _)
    rw [prod_insert hm,card_insert_of_notMem hm,pow_succ',Nat.mul_mod,Nat.mul_mod 2,
      show (p+1)%3 = 2%3 by omega,ih (fun q h => hp q (mem_insert_of_mem h))]

private lemma gaps (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (hn : 2025 * (∏ p ∈ S, p) < 10^21) :
    let e := 3751 * (∏ p ∈ S, (p+1)) - 4050 * (∏ p ∈ S, p)
    (e%6 = 0 ∨ e%6 = 4) ∧ e ≠ 22 := by
  let Y := ∏ p ∈ S, (p+1)
  have heven : 2 ∣ Y := by
    obtain ⟨p,hm⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨hpr,hl⟩ := hp p hm
    obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
    exact dvd_trans (show 2 ∣ p+1 from ⟨k+1,by omega⟩) (dvd_prod_of_mem (fun p => p+1) hm)
  by_cases h3 : 3 ∣ Y
  · change (_ % 6 = 0 ∨ _ % 6 = 4) ∧ _
    unfold Y at *
    omega
  have hall (p : ℕ) (hm : p ∈ S) : p.Prime ∧ 13 ≤ p ∧ p%3 = 1 := by
    obtain ⟨hpr,hl⟩ := hp p hm
    have h3' : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h)
    have hne : ¬ 3 ∣ p+1 := fun h => h3 (dvd_trans h (dvd_prod_of_mem (fun p => p+1) hm))
    exact ⟨hpr,by omega,by omega⟩
  have hres := mod_three S (fun p hm => (hall p hm).2.2)
  rw [hc] at hres
  have hgap := Excess22.exclude S hc hall hn
  unfold Y at heven
  clear * - heven hres hgap
  omega

-- A common lower bound R+1 for the primes bounds each divisor-sum ratio by (R+1)/R.
private lemma sp_power {p R : ℕ} (hp : p.Prime) (h : R + 1 ≤ p) (k : ℕ) :
    R * sigma 1 (p^k) ≤ (R+1) * p^k := by
  rw [sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    have hl := Nat.mul_le_mul_right (p^k) h
    nlinarith only [hl, ih]

private lemma sp_prod (T : Finset ℕ) (f : ℕ → ℕ) (R : ℕ)
    (h : ∀ p ∈ T, p.Prime ∧ R+1 ≤ p) :
    R^T.card * (∏ p ∈ T, sigma 1 (p^f p)) ≤ (R+1)^T.card * (∏ p ∈ T, p^f p) := by
  rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p hp => sp_power (h p hp).1 (h p hp).2 (f p))

-- If every prime were bigger than 107, at most two could be below 121.
private lemma minimum {S : Finset ℕ} (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (f : ℕ → ℕ) {X : ℕ}
    (hx : X = ∏ p ∈ S, p ^ f p) (ha : 20250*X < 18876*sigma 1 X) :
    ∃ p ∈ S, p ≤ 107 := by
  by_contra! h
  have hprod : sigma 1 X = ∏ p ∈ S, sigma 1 (p^f p) := by
    rw [hx]
    exact isMultiplicative_sigma.map_prod (fun p => p^f p) S
      (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)
  let U := S.filter (· < 121)
  have hu : U ⊆ S := filter_subset _ _
  have hsmall : U ⊆ ({109,113} : Finset ℕ) := by
    intro p hm
    have ht : ∀ i : Fin 121, i.val.Prime → 107 < i.val →
        i.val ∈ ({109,113} : Finset ℕ) := by decide
    exact ht ⟨p,(mem_filter.mp hm).2⟩ (hp p (hu hm)).1 (h p (hu hm))
  have hcard : U.card ≤ 2 := card_le_card hsmall
  have hU := sp_prod U f 108 (fun p hm => by
    obtain ⟨hpr,hl⟩ := hp p (hu hm)
    obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
    have := h p (hu hm)
    exact ⟨hpr,by omega⟩)
  have hV := sp_prod (S \ U) f 120 (fun p hm => by
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hm
    exact ⟨(hp p ht).1,le_of_not_gt (fun h => hn (mem_filter.mpr ⟨ht,h⟩))⟩)
  have he := Nat.mul_le_mul hV hU
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm _ _ (109^U.card),prod_sdiff hu,
    prod_sdiff hu,card_sdiff_of_subset hu,hc,← hprod,← hx] at he
  clear * - ha he hcard
  have hh : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
  rcases hh with hh | hh | hh <;> rw [hh] at he <;> omega

private def threshold (q : ℕ) := if q ≤ 26 then 170 else 132

-- Below the cap, a second copy of a prime q in X forces 2025 X
-- to be nondeficient, contradicting the minimality assumption.
private lemma repeated (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (q : ℕ) (hq : q ∈ S) (hl : q < 39)
    (hn : 2025 * (∏ p ∈ S, p) * q < 10^21)
    (hd : 3751 * (∏ p ∈ S, (p+1)) < 4050 * (∏ p ∈ S, p)) : False := by
  let T := S.erase q
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  let R := threshold q
  have hs : ∀ i : Fin 39, 11 ≤ i.val →
      10^21 ≤ 2025 * i.val * i.val * (threshold i.val)^7 ∧
      4050 * i.val * (threshold i.val)^7 ≤ 3751 * (i.val+1) * (threshold i.val + 1)^7 :=
    by decide
  obtain ⟨hbig,hcmp⟩ := hs ⟨q,hl⟩ (hp q hq).2
  change 10^21 ≤ 2025*q*q*R^7 at hbig
  change 4050*q*R^7 ≤ 3751*(q+1)*(R+1)^7 at hcmp
  have hx : X ≤ R^7 := by
    by_contra! h
    apply (not_lt_of_ge (hbig.trans (Nat.mul_le_mul_left _ h.le)))
    rw [← mul_prod_erase S (fun p => p) hq] at hn
    change 2025*(q*X)*q < 10^21 at hn
    exact (show 2025*q*q*X = 2025*(q*X)*q by ring).trans_lt hn
  have hr : 0 < R := by unfold R threshold; split <;> decide
  have htc : T.card = 7 := by
    have h : T.card + 1 = S.card := card_erase_add_one hq
    omega
  have hy : (R+1)^7 * X ≤ R^7 * Y := lower_bound T 7 htc
    (fun p hm => (hp p (mem_of_mem_erase hm)).1.pos) R hr hx
  rw [← mul_prod_erase S (fun p => p) hq,← mul_prod_erase S (fun p => p+1) hq] at hd
  change 3751*((q+1)*Y) < 4050*(q*X) at hd
  apply not_le_of_gt (Nat.mul_lt_mul_of_pos_left hd (pow_pos hr 7))
  calc
    R^7 * (4050*(q*X)) = 4050*q*R^7*X := by ring
    _ ≤ 3751*(q+1)*(R+1)^7*X := Nat.mul_le_mul_right _ hcmp
    _ = 3751*(q+1)*((R+1)^7*X) := by ring
    _ ≤ 3751*(q+1)*(R^7*Y) := Nat.mul_le_mul_left _ hy
    _ = _ := by ring

-- Deficiency gives X > 103^8 for n = 2025 X k with k > 1.
-- The cap then yields k < 39. We exclude k = 25 and k prime separately.
set_option maxHeartbeats 1000000 in
private lemma case_two {n : ℕ} (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hn : n < 10^21) (ho : Odd n)
    (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsupp : ∀ p : ℕ, p.Prime → 11 ≤ p → p ∣ n → p ∈ S)
    (hno : ¬ 243 ∣ n) (h7 : ¬ 7 ∣ n) (hb : 2025 ∣ n) (hx : (∏ p ∈ S, p) ∣ n) :
    n.Pseudoperfect := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hcop : Nat.Coprime 2025 X := Nat.Coprime.prod_right
    (fun p hm => coprime_base (hp p hm).1 (hp p hm).2 2)
  have hsX : sigma 1 X = Y := by
    unfold X Y
    rw [isMultiplicative_sigma.map_prod_of_prime S (fun p hm => (hp p hm).1)]
    apply prod_congr rfl
    intro p hm
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (hp p hm).1
  have hbig : 2025 * X ∣ n := hcop.mul_dvd_of_dvd_of_dvd hb hx
  have hcop' : Nat.Coprime 10125 X := Nat.Coprime.prod_right
    (fun p hm => coprime_base (hp p hm).1 (hp p hm).2 3)
  have hcases : n = 2025*X ∨ n = 10125*X := by
    by_cases hne : n = 2025*X
    · exact Or.inl hne
    have hlt := lt_of_le_of_ne (Nat.le_of_dvd ho.pos hbig) (Ne.symm hne)
    have hd := hdef _ (Nat.mem_properDivisors.mpr ⟨hbig,hlt⟩)
    have hs : sigma 1 (2025*X) < 2*(2025*X) := by
      rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
      exact Nat.add_lt_add_right hd _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,sig2025,hsX] at hs
    have hbound : 103^8 < X := by
      by_contra! h
      have hh : 104^8 * X ≤ 103^8 * Y :=
        lower_bound S 8 hc (fun p hm => (hp p hm).1.pos) 103 (by decide) h
      clear * - hh hs
      omega
    obtain ⟨k,hk⟩ := hbig
    have hkn : k ∣ n := by rw [hk]; exact dvd_mul_left _ _
    have hk0 := Nat.pos_of_dvd_of_pos hkn ho.pos
    have hk2 : ¬ 2 ∣ k := fun h => ho.not_two_dvd_nat (h.trans hkn)
    have hk3 : ¬ 3 ∣ k := by
      intro h
      apply hno
      rw [hk]
      exact Nat.mul_dvd_mul ((by decide : 81 ∣ 2025).trans (dvd_mul_right _ _)) h
    have hk7 : ¬ 7 ∣ k := fun h => h7 (h.trans hkn)
    have hlt : k < 39 := by
      by_contra! he
      have hle : 2025 * 103^8 * 39 ≤ n := by
        rw [hk]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hbound.le) he
      omega
    have hk1 : k ≠ 1 := fun h => hne (by rw [hk,h,mul_one])
    have hh : ∀ i : Fin 39, 0 < i.val → i.val ≠ 1 → ¬ 2 ∣ i.val →
        ¬ 3 ∣ i.val → ¬ 7 ∣ i.val → i.val = 5 ∨ i.val = 25 ∨ i.val.Prime ∧ 11 ≤ i.val :=
      by decide
    have hcases : k = 5 ∨ k = 25 ∨ k.Prime ∧ 11 ≤ k := hh ⟨k,hlt⟩ hk0 hk1 hk2 hk3 hk7
    rcases hcases with he | he | ⟨hpr,hlo⟩
    · right
      rw [hk,he]
      ring
    · have hne : n = 50625*X := by rw [hk,he]; ring
      have hproper : 10125*X ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors,hne]
        exact ⟨Nat.mul_dvd_mul (by decide : 10125 ∣ 50625) (dvd_refl X),by
          have hp := ho.pos
          omega⟩
      have hds : sigma 1 (10125*X) < 2*(10125*X) := by
        rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
        exact Nat.add_lt_add_right (hdef _ hproper) _
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop',sig10125,hsX] at hds
      have hx : X ≤ 110^8 := by omega
      have hh : 111^8 * X ≤ 110^8 * Y :=
        lower_bound S 8 hc (fun p hm => (hp p hm).1.pos) 110 (by decide) hx
      clear * - hh hds
      omega
    · exact (repeated S hc hp k (hsupp k hpr hlo hkn) hlt (hk ▸ hn)
        (by change 3751 * Y < 4050 * X; omega)).elim
  have hmin : ∃ p ∈ S, p ≤ 107 := by
    apply minimum hc hp (fun _ => 1) (show X = _ from by simp [X])
    have hs : 2*n < sigma 1 n := by
      rw [sigma_one_apply]
      exact Nat.abundant_iff_sum_divisors.mp ha
    rcases hcases with he | he
    · rw [he,isMultiplicative_sigma.map_mul_of_coprime hcop,sig2025] at hs
      omega
    · rw [he,isMultiplicative_sigma.map_mul_of_coprime hcop',sig10125] at hs
      omega
  have hd : Dense 405 107 X := by
    have hd := dense_top hc hp (fun _ => 1) (fun _ _ => by decide) hmin (by
      simp only [pow_one]
      have hl := Nat.le_of_dvd ho.pos hbig
      unfold X at hl
      omega)
    simpa only [pow_one] using hd
  let e := sigma 1 n - 2*n
  rcases hcases with heq | heq
  · have hn' : 2025 * X < 10^21 := heq ▸ hn
    have he : e < 50*X :=
      (small_excess ho.pos hno hdef (show n = 3^4*(25*X) by rw [heq]; ring)).trans_eq (by ring)
    have hm : (e%6 = 0 ∨ e%6 = 4) ∧ e ≠ 22 := by
      unfold e
      rw [heq,isMultiplicative_sigma.map_mul_of_coprime hcop,sig2025,hsX,← mul_assoc]
      exact gaps S hc hp hn'
    have hr := shifted (Nat.Coprime.of_dvd_left (by decide : 25 ∣ 2025) hcop) hd (by omega) hm.1 hm.2
    apply abundant_cover ha (show e = _ from rfl) (by clear * - he heq; omega)
    rw [heq]
    exact hr
  · have he : e < 250 * X :=
      (small_excess ho.pos hno hdef (show n = 3^4*(125*X) by rw [heq]; ring)).trans_eq (by ring)
    have hm : e%6 = 0 := by
      unfold e
      rw [heq,isMultiplicative_sigma.map_mul_of_coprime hcop',sig10125]
      omega
    obtain ⟨t,ht,hs⟩ := from_three hd he hm
    apply abundant_cover ha (show e = _ from rfl) (by clear * - he heq; omega)
    rw [heq]
    have hdvd : 405*X ∣ 10125*X := Nat.mul_dvd_mul (by decide : 405 ∣ 10125) (dvd_refl X)
    exact ⟨t,fun d h => (ht d h).trans hdvd,hs⟩

set_option maxHeartbeats 700000 in
lemma solve_all : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro n hn ho ha hdef h3 hcard _ _ h5 h7 _ _ hv3
  have hn0 := ho.pos
  let A : Finset ℕ := {3,5}
  have hA : A ⊆ n.primeFactors := by
    intro p h
    simp [A] at h
    rcases h with rfl | rfl <;>
      exact Nat.mem_primeFactors.mpr ⟨by decide, by assumption, hn0.ne'⟩
  let S := n.primeFactors \ A
  have hc : S.card = 8 := by
    unfold S
    rw [card_sdiff_of_subset hA,hcard,show A.card = 2 by decide]
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 11 ≤ p := by
    obtain ⟨hm,hex⟩ := mem_sdiff.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have hs : ∀ i : Fin 11, i.val.Prime → i.val ∉ A → i.val = 2 ∨ i.val = 7 := by
      unfold A; decide
    rcases hs ⟨p,hlt⟩ hpr hex with h | h
    · change p = 2 at h
      exact ho.not_two_dvd_nat (h ▸ hd)
    · change p = 7 at h
      exact h7 (h ▸ hd)
  have hno : ¬ 243 ∣ n := by
    intro h
    have hu : 5 ≤ n.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mp h
    omega
  have h81 : 81 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mpr hv3.ge
  by_cases h25 : 25 ∣ n
  · have hx : (∏ p ∈ S, p) ∣ n := dvd_trans
      (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
    have hb : 2025 ∣ n := (by decide : Nat.Coprime 81 25).mul_dvd_of_dvd_of_dvd h81 h25
    apply case_two S hc hp hn ho ha hdef _ hno h7 hb hx
    intro p hpr hl hd
    exact mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,hn0.ne'⟩,by simp [A]; omega⟩
  let f := fun p => n.factorization p
  let X := ∏ p ∈ S, p^f p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1)
  change f 3 = 4 at hv3
  have hv5 : f 5 = 1 := by
    have hlo : 0 < f 5 := Nat.prime_five.factorization_pos_of_dvd hn0.ne' h5
    have hhi : ¬ 2 ≤ f 5 :=
      fun h => h25 ((Nat.prime_five.pow_dvd_iff_le_factorization hn0.ne').mpr h)
    omega
  have heq : n = 405*X := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsub : (∏ p ∈ A, p^f p) = 405 := by
      simp [A,hv3,hv5]
    rw [← prod_sdiff hA,hsub,mul_comm] at hprod
    exact hprod.symm
  have hcop : Nat.Coprime 405 X := Nat.Coprime.prod_right
    (fun p hm => (coprime_base (hp p hm).1 (hp p hm).2 1).pow_right _)
  let e := sigma 1 n - 2*n
  have he : e < 10*X :=
    (small_excess hn0 hno hdef (show n = 3^4*(5*X) by rw [heq]; ring)).trans_eq (by ring)
  have hm : e%6 = 0 := by
    unfold e
    rw [heq,isMultiplicative_sigma.map_mul_of_coprime hcop,sig405]
    omega
  have hmin := minimum hc hp f (show X = _ from rfl) (by
    have hs : 2*n < sigma 1 n := by
      rw [sigma_one_apply]
      exact Nat.abundant_iff_sum_divisors.mp ha
    rw [heq,isMultiplicative_sigma.map_mul_of_coprime hcop,sig405] at hs
    omega)
  have hd : Dense 405 107 X := dense_top hc hp f hf hmin (heq ▸ hn)
  apply abundant_cover ha (show e = _ from rfl) (by clear * - he heq; omega)
  rw [heq]
  exact from_three hd (by omega) hm

end OMA.E470FourThrees

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := OMA.E470FourThrees.solve_all
