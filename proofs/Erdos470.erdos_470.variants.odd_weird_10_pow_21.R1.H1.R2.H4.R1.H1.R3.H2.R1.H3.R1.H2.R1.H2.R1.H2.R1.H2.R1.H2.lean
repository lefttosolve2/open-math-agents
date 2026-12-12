import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
Write n = 27 · 5^b · X, with b ≥ 2 and X supported on eight primes.
The divisors of 675 realize the three progressions 6i, 6i+8 and 6i+28
for 0 ≤ i ≤ 89. We extend this certificate to 675 X by attaching
prime powers and use deficiency at n/5 to bound the excess by 54 X.

The only positive even gaps are 2 and 22. A size bound and deficiency
restrict the possible factorizations in these two cases. A short
search with Euclidean division handles the remaining squarefree tails.

The subset-mask certificate and complement argument are adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
namespace OMA.E470ThreeThreesManyFives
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


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
lemma exclude {S : Finset ℕ} {a b e : ℕ} (hr : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 13 ≤ p ∧ p%3 = 1)
    (hn : b * (∏ p ∈ S, p) < 2*10^21)
    (hab : (a = 1240 ∧ b = 1350) ∨ (a = 31240 ∧ b = 33750))
    (he : e = 2 ∨ e = 22)
    (heq : a * (∏ p ∈ S, (p+1)) = b * (∏ p ∈ S, p) + e) : False := by
  have h : Valid S 8 a b e := ⟨hr,hp,by omega,by omega,by omega,hn,heq⟩
  have ht := check_false 5 a b 13 S h (by decide) (fun p hm => (hp p hm).2.1)
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Bool.noConfusion ((show check 5 1240 1350 13 = true by decide +kernel).symm.trans ht)
  · exact Bool.noConfusion ((show check 5 31240 33750 13 = true by decide +kernel).symm.trans ht)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
lemma square {S : Finset ℕ} {q e : ℕ} (hr : S.card = 7)
    (hp : ∀ p ∈ S, p.Prime ∧ 13 ≤ p ∧ p%3 = 1)
    (hn : 1350*q^2 * (∏ p ∈ S, p) < 2*10^21)
    (hq : q.Prime) (hl : 11 ≤ q) (hu : q < 265) (hm : q%3 = 2)
    (he : e = 2 ∨ e = 22)
    (heq : 1240*(q^2+q+1) * (∏ p ∈ S, (p+1)) =
      1350*q^2 * (∏ p ∈ S, p) + e) : False := by
  have h : Valid S 7 (1240*(q^2+q+1)) (1350*q^2) e :=
    ⟨hr,hp,by positivity,by omega,by omega,hn,heq⟩
  have ht := check_false 4 _ _ 13 S h (by decide) (fun p h => (hp p h).2.1)
  have hc : ∀ i : Fin 265, i.val.Prime → 11 ≤ i.val → i.val%3 = 2 →
      check 4 (1240*(i.val^2+i.val+1)) (1350*i.val^2) 13 = true := by decide +kernel
  exact Bool.noConfusion ((hc ⟨q,hu⟩ hq hl hm).symm.trans ht)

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


private def Shift (y : ℕ) := y = 0 ∨ y = 8 ∨ y = 28

private def seed : List ℕ := [1,3,5,9,15,25,27,45,75,135,225]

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

private def Dense (B C X : ℕ) := ∀ i ≤ C*X, ∀ y, Shift y → Rep (B*X) (6*i+y)

private lemma grow {B C X p : ℕ} (d : Dense B C X) (hp : 0 < p)
    (hf : ¬ p ∣ B*X) (hs : p ≤ C*X) (a : ℕ) : Dense B C (X*p^a) := by
  induction a with
  | zero => simpa using d
  | succ a ih =>
    intro i hi y hy
    let w := p^(a+1)
    have hw : 0 < w := pow_pos hp _
    have hq : i / w ≤ C*X := (Nat.div_le_div_right (by rw [mul_assoc]; exact hi :
        i ≤ C*X*w)).trans (by rw [Nat.mul_div_cancel _ hw])
    have hr : i % w ≤ C*(X*p^a) := by
      rw [← mul_assoc]
      exact (Nat.mod_lt _ hw).le.trans (by unfold w; rw [pow_succ']; exact Nat.mul_le_mul_right _ hs)
    have hr' := ih _ hr y hy
    rw [← mul_assoc B] at hr' ⊢
    have z := join hp hf hr' (d _ hq 0 (Or.inl rfl))
    rw [show 6 * (i % w) + y + p^(a+1) * (6*(i/w)+0) = 6*i+y by
      calc
        _ = 6 * (i % w + w*(i/w))+y := by unfold w; ring
        _ = _ := by rw [Nat.mod_add_div]] at z
    exact z


private lemma seed_dense : Dense 675 89 1 := by
  intro i hi y hy
  rw [mul_one] at hi ⊢
  have hh : ∀ j : Fin 90, (subsetMask seed).testBit (6*j.val) = true ∧
      (subsetMask seed).testBit (6*j.val+8) = true ∧
      (subsetMask seed).testBit (6*j.val+28) = true := by decide +kernel
  have ht : (subsetMask seed).testBit (6*i+y) = true := by
    specialize hh ⟨i,by omega⟩
    rcases hy with rfl | rfl | rfl
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  obtain ⟨t,ht',hs⟩ := subsetSum_of_testBit (by decide : seed.Nodup) ht
  exact ⟨t,fun d hm => (by decide : ∀ d ∈ seed, d ∣ 675) d (List.mem_toFinset.mp (ht' hm)),hs⟩

private lemma cover {X e : ℕ} (hd : Dense 675 89 X) (he : e < 54*X)
    (hm : e%2 = 0) (h2 : e ≠ 2) (h22 : e ≠ 22) : Rep (675*X) e := by
  by_cases h : e = 4 ∨ e = 10 ∨ e = 16
  · have hh : (subsetMask seed).testBit e = true := by
      rcases h with rfl | rfl | rfl <;> decide
    obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (by decide : seed.Nodup) hh
    exact ⟨t,fun d hm => dvd_trans ((by decide : ∀ d ∈ seed, d ∣ 675) d
      (List.mem_toFinset.mp (ht hm))) (dvd_mul_right _ _),hs⟩
  have hh : ∃ y, Shift y ∧ y ≤ e ∧ (e-y)%6 = 0 := by
    by_cases h0 : e%6 = 0
    · exact ⟨0,Or.inl rfl,by omega⟩
    by_cases h1 : e%6 = 2
    · exact ⟨8,Or.inr (Or.inl rfl),by omega⟩
    exact ⟨28,Or.inr (Or.inr rfl),by omega⟩
  obtain ⟨y,hy,hl,hc⟩ := hh
  have ht := hd ((e-y)/6) (by omega) y hy
  rw [show 6*((e-y)/6)+y = e by omega] at ht
  exact ht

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
    Nat.Coprime (3^3*5^e) p := by
  exact Nat.Coprime.mul_left
    (((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_left 3)
    (((Nat.coprime_primes Nat.prime_five hp).mpr (by omega)).pow_left e)

-- The size cap gives p ≤ 89 X at each step if the largest
-- remaining prime p is removed first in the induction.
private lemma dense_all
    (S : Finset ℕ) (hc : S.card ≤ 8) (f : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hf : ∀ p ∈ S, 0 < f p)
    (hmin : S.Nonempty → ∃ p ∈ S, p ≤ 89)
    (hlim : ∀ p ∈ S, (∏ r ∈ S, r^f r) * p^(8-S.card) ≤ 1490000000000000000) :
    Dense 675 89 (∏ r ∈ S, r^f r) := by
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
      have hh : Dense 675 89 X := by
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
      have hstep : p ≤ 89*X := by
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
        have hn : minprod T.card * (89*minprod T.card)^(8-T.card) ≤ 1490000000000000000 := by
          have hhi := hlim p hm
          have hle : p*X * p^(8-S.card) ≤ 1490000000000000000 := by
            rw [← he] at hhi
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpf)).trans hhi
          rw [mul_comm p X, mul_assoc, ← pow_succ', show 8-S.card+1 = 8-T.card by omega] at hle
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hle
        have ht : ∀ i : Fin 8, 0 < i.val → 1490000000000000000 < minprod i.val * (89*minprod i.val)^(8-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩ (by change 0 < T.card; omega))
      have hcop : p.Coprime (675*X) := by
        apply Nat.Coprime.mul_right (coprime_base hpr (hp p hm).2 2).symm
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
    (hmin : ∃ p ∈ S, p ≤ 89)
    (h : 675 * (∏ p ∈ S, p^f p) < 10^21) : Dense 675 89 (∏ p ∈ S, p^f p) := by
  apply dense_all S hc.le f hp hf (fun _ => hmin)
  intro p _
  rw [hc,Nat.sub_self,pow_zero,mul_one]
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

-- Apart from the smallest prime, at most five primes could lie below
-- 127 if the smallest were ≥ 97. Their product of ratios is then too small.
set_option maxHeartbeats 900000 in
private lemma minimum {S : Finset ℕ} (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (f : ℕ → ℕ) {X : ℕ}
    (hx : X = ∏ p ∈ S, p ^ f p) (ha : 54*X < 50*sigma 1 X) :
    ∃ p ∈ S, p ≤ 89 := by
  by_contra! h
  have hprod : sigma 1 X = ∏ p ∈ S, sigma 1 (p^f p) := by
    rw [hx]
    exact isMultiplicative_sigma.map_prod (fun p => p^f p) S
      (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)
  have hs : S.Nonempty := card_pos.mp (by omega)
  let q := S.min' hs
  have hq : q ∈ S := S.min'_mem hs
  let T := S.erase q
  have ht : T ⊆ S := erase_subset _ _
  have ht7 : T.card = 7 := by have hh : T.card+1 = S.card := card_erase_add_one hq; omega
  have h97 : 97 ≤ q := by
    by_contra! hh
    exact (by decide : ∀ i : Fin 97, i.val.Prime → 89 < i.val → False)
      ⟨q,hh⟩ (hp q hq).1 (h q hq)
  have h101 (p : ℕ) (hm : p ∈ T) : 101 ≤ p := by
    have hgt : q < p := lt_of_le_of_ne (S.min'_le p (ht hm)) (mem_erase.mp hm).1.symm
    by_contra! hh
    exact (by decide : ∀ i : Fin 101, i.val.Prime → 97 < i.val → False)
      ⟨p,hh⟩ (hp p (ht hm)).1 (h97.trans_lt hgt)
  let U := T.filter (· < 127)
  have hu : U ⊆ T := filter_subset _ _
  have hsmall : U ⊆ ({101,103,107,109,113} : Finset ℕ) := by
    intro p hm
    have hd : ∀ i : Fin 127, i.val.Prime → 101 ≤ i.val →
        i.val ∈ ({101,103,107,109,113} : Finset ℕ) := by decide
    exact hd ⟨p,(mem_filter.mp hm).2⟩ (hp p (ht (hu hm))).1 (h101 p (hu hm))
  have hcard : U.card ≤ 5 := card_le_card hsmall
  have hU := sp_prod U f 100 (fun p hm => ⟨(hp p (ht (hu hm))).1,h101 p (hu hm)⟩)
  have hV := sp_prod (T \ U) f 126 (fun p hm => by
    obtain ⟨ht',hn⟩ := mem_sdiff.mp hm
    exact ⟨(hp p (ht ht')).1,le_of_not_gt (fun h => hn (mem_filter.mpr ⟨ht',h⟩))⟩)
  have he := Nat.mul_le_mul hV hU
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm _ _ (101^U.card),prod_sdiff hu,
    prod_sdiff hu,card_sdiff_of_subset hu,ht7] at he
  have hr := Nat.mul_le_mul (sp_power (R:=96) (hp q hq).1 h97 (f q)) he
  unfold T at hr
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 97,mul_prod_erase S (fun p => sigma 1 (p^f p)) hq,
    mul_prod_erase S (fun p => p^f p) hq,← hprod,← hx] at hr
  clear * - ha hr hcard
  have hh : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 ∨ U.card = 5 :=
    by omega
  rcases hh with hh | hh | hh | hh | hh | hh <;> rw [hh] at hr <;> omega

private lemma sig675 : sigma 1 675 = 1240 := by
  rw [show 675 = 3^3*5^2 by decide,isMultiplicative_sigma.map_mul_of_coprime
    (by decide : Nat.Coprime (3^3) (5^2)),sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow Nat.prime_five]
  decide

private lemma sig16875 : sigma 1 16875 = 31240 := by
  rw [show 16875 = 3^3*5^4 by decide,isMultiplicative_sigma.map_mul_of_coprime
    (by decide : Nat.Coprime (3^3) (5^4)),sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow Nat.prime_five]
  decide

private lemma sum_factors (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) :
    sigma 1 (∏ p ∈ S, p) = ∏ p ∈ S, (p+1) := by
  rw [isMultiplicative_sigma.map_prod_of_prime S (fun p hm => (hp p hm).1)]
  apply prod_congr rfl
  intro p hm
  simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (hp p hm).1

private lemma sum_def {n d : ℕ} (ho : Odd n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (hd : d ∣ n) (hne : n ≠ d) :
    sigma 1 d < 2*d := by
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd ho.pos hd) (Ne.symm hne)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
  exact Nat.add_lt_add_right (hdef _ (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)) _

private lemma no_small (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (hn : 675 * (∏ p ∈ S, p) < 10^21)
    (hd : 1240 * (∏ p ∈ S, (p+1)) < 1350 * (∏ p ∈ S, p))
    (q : ℕ) (hq : q ∈ S) (hl : q = 11 ∨ q = 13) : False := by
  let T := S.erase q
  have ht : T.card = 7 := by
    have h : T.card + 1 = S.card := card_erase_add_one hq
    omega
  rw [← mul_prod_erase S (fun p => p) hq] at hn hd
  rw [← mul_prod_erase S (fun p => p+1) hq] at hd
  have hx : (∏ p ∈ T, p) ≤ 500^7 := by
    unfold T
    rcases hl with rfl | rfl <;> omega
  have hy := lower_bound T 7 ht (fun p hm => (hp p (mem_of_mem_erase hm)).1.pos)
    500 (by decide) hx
  unfold T at hy
  clear * - hy hd hl
  rcases hl with rfl | rfl <;> omega

-- With at least four factors of five, any additional factor exceeds
-- the size cap once the squarefree extension is deficient.
private lemma high_shape {n : ℕ} (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hn : n < 10^21) (ho : Odd n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) (hno : ¬ 81 ∣ n)
    (hb : 16875 ∣ n) (hx : (∏ p ∈ S, p) ∣ n) : n = 16875 * (∏ p ∈ S, p) := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hcop : Nat.Coprime 16875 X := Nat.Coprime.prod_right
    (fun p hm => coprime_base (hp p hm).1 (hp p hm).2 4)
  have hd : 16875*X ∣ n := hcop.mul_dvd_of_dvd_of_dvd hb hx
  by_contra hne
  have hs := sum_def ho hdef hd hne
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,sig16875,show sigma 1 X = Y
    from sum_factors S hp] at hs
  have hl : 103^8 < X := by
    by_contra! hh
    have hu : 104^8 * X ≤ 103^8 * Y :=
      lower_bound S 8 hc (fun p hm => (hp p hm).1.pos) 103 (by decide) hh
    clear * - hs hu
    omega
  obtain ⟨k,hk⟩ := hd
  have hkn : k ∣ n := by rw [hk]; exact dvd_mul_left _ _
  have hk0 := Nat.pos_of_dvd_of_pos hkn ho.pos
  have hk1 : k ≠ 1 := fun h => hne (by rw [hk,h,mul_one])
  have hk2 : ¬ 2 ∣ k := fun h => ho.not_two_dvd_nat (h.trans hkn)
  have hk3 : ¬ 3 ∣ k := by
    intro h
    apply hno
    rw [hk]
    exact Nat.mul_dvd_mul ((by decide : 27 ∣ 16875).trans (dvd_mul_right _ _)) h
  have hk5 : 5 ≤ k := by
    have hh : ∀ i : Fin 5, 0 < i.val → i.val ≠ 1 → ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → False :=
      by decide
    by_contra! h
    exact hh ⟨k,h⟩ hk0 hk1 hk2 hk3
  have hle : 16875 * 103^8 * 5 ≤ n := by
    rw [hk]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl.le) hk5
  omega

-- With exactly two factors of five, the cofactor is one or prime.
set_option maxHeartbeats 800000 in
private lemma low_shape {n : ℕ} (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hn : n < 10^21) (ho : Odd n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsupp : ∀ p : ℕ, p.Prime → 11 ≤ p → p ∣ n → p ∈ S)
    (hno : ¬ 81 ∣ n) (h7 : ¬ 7 ∣ n) (h5 : ¬ 125 ∣ n)
    (hb : 675 ∣ n) (hx : (∏ p ∈ S, p) ∣ n) :
    n = 675 * (∏ p ∈ S, p) ∨ ∃ q ∈ S, q < 265 ∧ n = 675 * (∏ p ∈ S, p) * q := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hcop : Nat.Coprime 675 X := Nat.Coprime.prod_right
    (fun p hm => coprime_base (hp p hm).1 (hp p hm).2 2)
  have hd : 675*X ∣ n := hcop.mul_dvd_of_dvd_of_dvd hb hx
  by_cases hne : n = 675*X
  · exact Or.inl hne
  have hs := sum_def ho hdef hd hne
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,sig675,show sigma 1 X = Y
    from sum_factors S hp] at hs
  have hl : 93^8 < X := by
    by_contra! hh
    have hu : 94^8 * X ≤ 93^8 * Y :=
      lower_bound S 8 hc (fun p hm => (hp p hm).1.pos) 93 (by decide) hh
    clear * - hs hu
    omega
  have hsmall : ∀ q : ℕ, q = 11 ∨ q = 13 → ¬ q ∣ n := by
    intro q hq h
    have hq' : q.Prime ∧ 11 ≤ q := by rcases hq with rfl | rfl <;> decide
    exact no_small S hc hp ((Nat.le_of_dvd ho.pos hd).trans_lt hn)
      (by change 1240*Y < 1350*X; omega) q (hsupp q hq'.1 hq'.2 h) hq
  obtain ⟨k,hk⟩ := hd
  have hkn : k ∣ n := by rw [hk]; exact dvd_mul_left _ _
  have hk0 := Nat.pos_of_dvd_of_pos hkn ho.pos
  have hk1 : k ≠ 1 := fun h => hne (by rw [hk,h,mul_one])
  have hk2 : ¬ 2 ∣ k := fun h => ho.not_two_dvd_nat (h.trans hkn)
  have hk3 : ¬ 3 ∣ k := by
    intro h
    apply hno
    rw [hk]
    exact Nat.mul_dvd_mul ((by decide : 27 ∣ 675).trans (dvd_mul_right _ _)) h
  have hk5 : ¬ 5 ∣ k := by
    intro h
    apply h5
    rw [hk]
    exact Nat.mul_dvd_mul ((by decide : 25 ∣ 675).trans (dvd_mul_right _ _)) h
  have hlt : k < 265 := by
    by_contra! h
    have hle : 675 * 93^8 * 265 ≤ n := by
      rw [hk]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl.le) h
    omega
  have hh : ∀ i : Fin 265, 0 < i.val → i.val ≠ 1 → ¬ 2 ∣ i.val → ¬ 3 ∣ i.val →
      ¬ 5 ∣ i.val → ¬ 7 ∣ i.val → ¬ 11 ∣ i.val → ¬ 13 ∣ i.val →
      i.val.Prime ∧ 11 ≤ i.val := by decide +kernel
  obtain ⟨hpr,hlo⟩ := hh ⟨k,hlt⟩ hk0 hk1 hk2 hk3 hk5 (fun h => h7 (h.trans hkn))
    (fun h => hsmall _ (Or.inl rfl) (h.trans hkn)) (fun h => hsmall _ (Or.inr rfl) (h.trans hkn))
  exact Or.inr ⟨k,hsupp k hpr hlo hkn,hlt,hk⟩

private lemma residue (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (h3 : ¬ 3 ∣ ∏ p ∈ S, (p+1)) (p : ℕ) (hm : p ∈ S) :
    p.Prime ∧ 13 ≤ p ∧ p%3 = 1 := by
  obtain ⟨hpr,hl⟩ := hp p hm
  have h3' : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h)
  have hne : ¬ 3 ∣ p+1 := fun h => h3 (dvd_trans h (dvd_prod_of_mem (fun p => p+1) hm))
  exact ⟨hpr,by omega,by omega⟩

private lemma squarefree_gap {n e : ℕ} (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hn : n < 10^21)
    (he : e = 2 ∨ e = 22) (heq : sigma 1 n = 2*n + e) (h3 : ¬ 3 ∣ sigma 1 n)
    (hcase : n = 675 * (∏ p ∈ S, p) ∨ n = 16875 * (∏ p ∈ S, p)) : False := by
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hh : ∃ a b : ℕ, ((a = 1240 ∧ b = 1350) ∨ (a = 31240 ∧ b = 33750)) ∧
      2*n = b*X ∧ sigma 1 n = a*Y := by
    rcases hcase with h | h
    · refine ⟨1240,1350,Or.inl ⟨rfl,rfl⟩,by change n = 675*X at h; omega,?_⟩
      have hc : Nat.Coprime 675 X := Nat.Coprime.prod_right
        (fun p hm => coprime_base (hp p hm).1 (hp p hm).2 2)
      change n = 675*X at h
      rw [h,isMultiplicative_sigma.map_mul_of_coprime hc,sig675,show sigma 1 X = Y
        from sum_factors S hp]
    · refine ⟨31240,33750,Or.inr ⟨rfl,rfl⟩,by change n = 16875*X at h; omega,?_⟩
      have hc : Nat.Coprime 16875 X := Nat.Coprime.prod_right
        (fun p hm => coprime_base (hp p hm).1 (hp p hm).2 4)
      change n = 16875*X at h
      rw [h,isMultiplicative_sigma.map_mul_of_coprime hc,sig16875,show sigma 1 X = Y
        from sum_factors S hp]
  obtain ⟨a,b,hab,hb,ha⟩ := hh
  have hy : ¬ 3 ∣ Y := by
    rw [ha] at h3
    exact fun h => h3 (dvd_mul_of_dvd_right h a)
  exact Excess22.exclude hc (residue S hp hy) (b:=b) (by change b*X < 2*10^21; omega)
    hab he (by change a*Y = b*X + e; omega)

private lemma repeated_gap {n e : ℕ} (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hn : n < 10^21)
    (he : e = 2 ∨ e = 22) (heq : sigma 1 n = 2*n + e) (h3 : ¬ 3 ∣ sigma 1 n)
    (q : ℕ) (hq : q ∈ S) (hu : q < 265) (hcase : n = 675 * (∏ p ∈ S, p) * q) : False := by
  let T := S.erase q
  let X := ∏ p ∈ T, p
  let Y := ∏ p ∈ T, (p+1)
  have ht : T ⊆ S := erase_subset _ _
  have ht7 : T.card = 7 := by have hh : T.card+1 = S.card := card_erase_add_one hq; omega
  have hx : n = 675 * (q^2*X) := by
    rw [hcase,← mul_prod_erase S (fun p => p) hq]
    change 675*(q*X)*q = _
    ring
  obtain ⟨hpr,hl⟩ := hp q hq
  have hcop : Nat.Coprime 675 (q^2*X) := Nat.Coprime.mul_right
    ((coprime_base hpr hl 2).pow_right 2)
    (Nat.Coprime.prod_right (fun p hm => coprime_base (hp p (ht hm)).1 (hp p (ht hm)).2 2))
  have hcop' : Nat.Coprime (q^2) X := Nat.Coprime.prod_right (fun p hm =>
    ((Nat.coprime_primes hpr (hp p (ht hm)).1).mpr (mem_erase.mp hm).1.symm).pow_left 2)
  have hs : sigma 1 n = 1240 * ((q^2+q+1)*Y) := by
    rw [hx,isMultiplicative_sigma.map_mul_of_coprime hcop,sig675,
      isMultiplicative_sigma.map_mul_of_coprime hcop',show sigma 1 X = Y
        from sum_factors T (fun p hm => hp p (ht hm)),sigma_one_apply_prime_pow hpr]
    simp only [sum_range_succ, sum_range_zero, pow_zero]
    ring
  rw [hs] at h3
  have hy : ¬ 3 ∣ Y := fun h => h3 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
  have hq3 : q%3 = 2 := by
    have h3' : ¬ 3 ∣ q := fun h => (by omega : 3 ≠ q)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h)
    have h3'' : ¬ 3 ∣ q^2+q+1 := fun h => h3 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)
    by_contra h
    have h1 : q%3 = 1 := by omega
    apply h3''
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.add_mod (q^2) q,Nat.pow_mod,h1]
  apply Excess22.square ht7 (residue T (fun p hm => hp p (ht hm)) hy) _ hpr hl hu hq3 he
  · change 1240 * (q^2+q+1)*Y = 1350*q^2*X + e
    rw [mul_assoc 1240,← hs,heq,hx]
    ring
  · change 1350*q^2*X < 2*10^21
    rw [← show 2*n = 1350*q^2*X by rw [hx]; ring]
    omega

set_option maxHeartbeats 1100000 in
lemma solve_all : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn ho ha hdef h3 hcard _ _ h5 h7 _ _ hv3 h25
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
  have hno : ¬ 81 ∣ n := by
    intro h
    have hu : 4 ≤ n.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mp h
    omega
  have h27 : 27 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization hn0.ne').mpr hv3.ge
  have hsupp : ∀ p : ℕ, p.Prime → 11 ≤ p → p ∣ n → p ∈ S := by
    intro p hpr hl hd
    exact mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,hn0.ne'⟩,by simp [A]; omega⟩
  have hx : (∏ p ∈ S, p) ∣ n := dvd_trans
    (prod_dvd_prod_of_subset S n.primeFactors _ sdiff_subset) (Nat.prod_primeFactors_dvd n)
  have hb : 675 ∣ n := (by decide : Nat.Coprime 27 25).mul_dvd_of_dvd_of_dvd h27 h25
  let f := fun p => n.factorization p
  let X := ∏ p ∈ S, p^f p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1)
  change f 3 = 3 at hv3
  let b := f 5
  have hb2 : 2 ≤ b := (Nat.prime_five.pow_dvd_iff_le_factorization hn0.ne').mp h25
  have heq : n = 27 * 5^b * X := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsub : (∏ p ∈ A, p^f p) = 27*5^b := by simp [A,hv3,b]
    rw [← prod_sdiff hA,hsub,mul_comm] at hprod
    exact hprod.symm
  have hcop : Nat.Coprime (27*5^b) X := Nat.Coprime.prod_right
    (fun p hm => (coprime_base (hp p hm).1 (hp p hm).2 b).pow_right _)
  have hs : sigma 1 n = 40 * sigma 1 (5^b) * sigma 1 X := by
    rw [heq,isMultiplicative_sigma.map_mul_of_coprime hcop,
      isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 27 5).pow_right b)]
    rw [show 27 = 3^3 by decide,sigma_one_apply_prime_pow Nat.prime_three]
    rfl
  have hsa : 2*n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hmin : ∃ p ∈ S, p ≤ 89 := by
    apply minimum hc hp f (show X = _ from rfl)
    have hh := sp_power (R:=4) Nat.prime_five (by decide) b
    apply Nat.lt_of_mul_lt_mul_left (a:=5^b)
    calc
      5^b * (54*X) = 2*n := by rw [heq]; ring
      _ < sigma 1 n := hsa
      _ = 10 * (4 * sigma 1 (5^b)) * sigma 1 X := by rw [hs]; ring
      _ ≤ 10 * (5 * 5^b) * sigma 1 X :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
      _ = _ := by ring
  have hdvd : 675*X ∣ n := by
    rw [heq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 27 (pow_dvd_pow 5 hb2)) (dvd_refl X)
  have hd : Dense 675 89 X :=
    dense_top hc hp f hf hmin ((Nat.le_of_dvd hn0 hdvd).trans_lt hn)
  let e := sigma 1 n - 2*n
  have he : e < 54*X := by
    have hcop' : Nat.Coprime 5 (27*X) := Nat.Coprime.mul_right (by decide)
      (Nat.Coprime.prod_right (fun p hm =>
        ((Nat.coprime_primes Nat.prime_five (hp p hm).1).mpr
          (by have := (hp p hm).2; omega)).pow_right _))
    exact (excess_bound hn0 hdef Nat.prime_five (by omega : 0 < b) hcop'
      (by rw [heq]; ring)).trans_eq (by ring)
  have hev : e%2 = 0 := by
    unfold e
    rw [hs,mul_assoc 40]
    omega
  have hgap (hbad : e = 2 ∨ e = 22) : False := by
    have heq' : sigma 1 n = 2*n+e := by unfold e; omega
    have h3' : ¬ 3 ∣ sigma 1 n := by omega
    by_cases h4 : 4 ≤ b
    · have hd4 : 16875 ∣ n := (by decide : Nat.Coprime 27 (5^4)).mul_dvd_of_dvd_of_dvd
        h27 ((Nat.prime_five.pow_dvd_iff_le_factorization hn0.ne').mpr h4)
      exact squarefree_gap S hc hp hn hbad heq' h3'
        (Or.inr (high_shape S hc hp hn ho hdef hno hd4 hx))
    by_cases h3b : b = 3
    · rw [h3b,sigma_one_apply_prime_pow Nat.prime_five] at hs
      apply h3'
      rw [hs]
      exact dvd_mul_of_dvd_left (by decide) _
    have h125 : ¬ 125 ∣ n := fun h =>
      have ht : 3 ≤ b := (Nat.prime_five.pow_dvd_iff_le_factorization hn0.ne').mp h
      by omega
    rcases low_shape S hc hp hn ho hdef hsupp hno h7 h125 hb hx with h | ⟨q,hq,hu,h⟩
    · exact squarefree_gap S hc hp hn hbad heq' h3' (Or.inl h)
    · exact repeated_gap S hc hp hn hbad heq' h3' q hq hu h
  obtain ⟨t,ht,hsum⟩ := cover hd he hev (fun h => hgap (Or.inl h)) (fun h => hgap (Or.inr h))
  apply abundant_cover ha (show e = _ from rfl)
  · have := Nat.le_of_dvd hn0 hdvd
    omega
  exact ⟨t,fun d hm => (ht d hm).trans hdvd,hsum⟩

end OMA.E470ThreeThreesManyFives

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := OMA.E470ThreeThreesManyFives.solve_all
