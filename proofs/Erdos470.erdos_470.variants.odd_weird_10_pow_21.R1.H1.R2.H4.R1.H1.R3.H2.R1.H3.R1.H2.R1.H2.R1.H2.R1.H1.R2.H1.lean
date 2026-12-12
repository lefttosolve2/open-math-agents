import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2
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
Write n = 45 X, where X is supported on eight primes. The excess
is six modulo twelve. Let q,r be the two smallest primes of X.
A bit mask for 45 q r gives the whole interval from 244 to 33 q r,
plus every required smaller value except possibly 42 in one case.
We enlarge the interval through the higher powers of q and r using
bounds on the gaps in subset sums of divisors of 45 q and 45 r.
The other primes are incorporated in increasing order.

The exceptional case is when q = 31 and r ≥ 43.
The exceptional excess 42 would give 13 σ(X) = 15 X + 7.
All eight prime factors of X are at least 31 and at most one is below 43.
For K the product of the extra prime powers, bounding the product of
seven distinct primes shows p K ≤ 27900000 for each p dividing X.
We enumerate repeated prime factors first, then the squarefree part,
testing the linear equation by Euclidean division.

The subset-mask certificate and complement argument are adapted from
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
-/
namespace OMA.E470GapFortyTwo
open Finset ArithmeticFunction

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


namespace Gap

def cut : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, a, b, u, v =>
    if u == 0 || a == 0 then true
    else if a ≤ 7 then false
    else if v == 0 then true
    else if b ≤ 7 then false
    else if b < a then
      let c := a % b
      cut fuel c b u (c*u/b)
    else
      let c := b % a
      cut fuel a c ((c*v+7)/a) v

def test (a b : Nat) : Bool :=
  cut 40 a b ((333333333333333333334+7)/a) (333333333333333333334/b)

def sift (q : Nat) : Bool :=
  q % 5 != 0 && q % 7 != 0 && q % 11 != 0

def scan (r a b : Nat) (next : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, q =>
    if 333333333333333333334 ≤ b*q^r then true
    else if a*(q+1)^r ≤ b*q^r then true
    else if (!sift q || next q) then scan r a b next fuel (q+6)
    else false

def block (r a b : Nat) : Bool :=
  decide (333333333333333333334 ≤ b*(r*a/(b-a+8))^r)

def check : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, _ => block 2 a b || test (4*a) b
  | depth+1, a, b, q =>
    let r := depth+3
    if block r a b then true
    else if test (2^r*a) b then true
    else scan r a b (fun x => check depth (a*(x+1)) (b*x) (x+6)) 128 q

-- The equation a*x = b*y + e is preserved by Euclidean division.
-- A vanishing upper bound excludes all positive solutions.
private lemma cut_false {e : Nat} (he : 0 < e) (he7 : e ≤ 7) (fuel a b u v x y : Nat)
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
  he7 : e ≤ 7
  hcap : b*(∏ p ∈ S, p) < 333333333333333333334
  heq : a*(∏ p ∈ S, (p+1)) = b*(∏ p ∈ S, p)+e

variable {S : Finset ℕ} {r a b e : ℕ}

private lemma cap (h : Valid S r a b e) (hr : 0 < r) :
    b * (r*a/(b-a+8))^r < 333333333333333333334 := by
  let R := r*a/(b-a+8)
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
  have hc : (b+8)*R ≤ a*(R+r) := by
    have hdiv : R*(b-a+8) ≤ r*a := Nat.div_mul_le_self _ _
    have htr := Nat.mul_le_mul_right R (show b ≤ a+(b-a) by omega)
    nlinarith only [hdiv,htr]
  have hhi : (b+8) * R^r ≤ a * (R+1)^r := by
    apply Nat.le_of_mul_le_mul_left _ hR
    calc
      R * ((b+8)*R^r) = ((b+8)*R) * R^r := by ring
      _ ≤ a*(R+r) * R^r := Nat.mul_le_mul_right _ hc
      _ = a*((R+r)*R^r) := by ring
      _ ≤ a*(R*(R+1)^r) := Nat.mul_le_mul_left a (bern R r)
      _ = _ := by ring
  have hh : (b+8)*X ≤ a*Y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) hR)
    calc
      R^r * ((b+8)*X) = ((b+8)*R^r)*X := by ring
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
  have hcap : b*y < 333333333333333333334 := h.hcap
  exact cut_false h.he h.he7 _ _ _ _ _ x y hx'
    ((Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; have := h.he7; omega))
    ((Nat.le_div_iff_mul_le h.hb).mpr (by rw [mul_comm]; exact hcap.le)) heq

private lemma cutoff (h : Valid S r a b e) {q : Nat} (hlo : ∀ p ∈ S, q ≤ p) (hq : 0 < q) :
    b*q^r < 333333333333333333334 ∧ b*q^r < a*(q+1)^r := by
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

private lemma check_false (j a b q : Nat) (S : Finset Nat) (h : Valid S (j+2) a b e)
    (hq : q%6 = 1) (hlo : ∀ p ∈ S, q ≤ p) : check j a b q = false := by
  induction j generalizing a b q S with
  | zero =>
    have hc := cap h (by decide)
    have ht : test (4*a) b = false := test_false h
    simp only [check, block, decide_eq_false (not_le_of_gt hc), ht, Bool.false_or]
  | succ j ih =>
    have hc := cap h (by omega)
    have ht : test (2^(j+3)*a) b = false := test_false h
    have hs : S.Nonempty := card_pos.mp (h.hc.symm ▸ Nat.succ_pos _)
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    have hmin : ∀ x ∈ S, p ≤ x := fun x hm => S.min'_le x hm
    obtain ⟨hpr,hp13,hp3⟩ := h.hp p hp
    have hp6 : p%6 = 1 := by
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
    have hl : ∀ x ∈ S.erase p, p+6 ≤ x := by
      intro x hm
      obtain ⟨hne,hm'⟩ := mem_erase.mp hm
      obtain ⟨hxp,hx13,hx3⟩ := h.hp x hm'
      obtain ⟨t,ht'⟩ := hxp.odd_of_ne_two (by omega)
      have := hmin x hm'
      omega
    have hs' := scan_false h p hp hmin (fun x => check j (a*(x+1)) (b*x) (x+6))
      (ih _ _ _ _ hx (by omega) hl) 128 q (hlo p hp) hq
    have hb : block (j+3) a b = false := decide_eq_false (not_le_of_gt hc)
    simp only [check, hb, ht, hs', Bool.false_eq_true, if_false]


-- Scan odd candidates for a repeated prime, skipping multiples of 3,5,7.
private def scanExtra (K : ℕ) (next : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, q =>
    if K < q then true
    else if q%3 == 0 || q%5 == 0 || q%7 == 0 || next q then
      scanExtra K next fuel (q+2)
    else false

private def geom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | q, t+1 => geom q t + q^(t+1)

private def branch (a b K q t : ℕ) (next : ℕ → ℕ → ℕ → Bool) : Bool :=
  let m := q^(t-1)
  let s := geom q t
  decide (K < m) || s%3 == 0 || next (a*s) (b*q^t) (min (K/m) (27900000/q^t))

private def extra : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, j, a, b, _ => check j a b 31
  | fuel+1, j, a, b, K =>
    check j a b 31 &&
      scanExtra (min K 5291) (fun q =>
        let go := branch a b K q
        let next := extra fuel (j-1)
        go 2 next && go 3 next && go 4 next) (min K 5291/2+1) 31

private lemma scanExtra_false {q K : ℕ} (hp : q.Prime) (hl : 11 ≤ q) (hu : q ≤ K)
    (next : ℕ → Bool) (hn : next q = false) (fuel i : ℕ) (hi : i ≤ q) (ho : Odd i) :
    scanExtra K next fuel i = false := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [scanExtra,if_neg (by omega : ¬ K < i)]
    by_cases he : q = i
    · subst i
      have h (d : ℕ) (h1 : 1 < d) (h2 : d < 11) : q%d ≠ 0 := by
        intro hr
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hr) with h | h <;> omega
      simp [hn,h 3 (by decide) (by decide),h 5 (by decide) (by decide),h 7 (by decide) (by decide)]
    obtain ⟨k,hk⟩ := ho
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    split
    · exact ih _ (by omega) ⟨k+1,by omega⟩
    · rfl

private lemma geom_eq {q : ℕ} (hq : q.Prime) (t : ℕ) : geom q t = sigma 1 (q^t) := by
  rw [sigma_one_apply_prime_pow hq]
  induction t with
  | zero => simp [geom]
  | succ t ih => rw [geom,sum_range_succ,ih]

private structure Full (S : Finset ℕ) (f : ℕ → ℕ) (j a b e K : ℕ) : Prop where
  hc : S.card = j + 2
  hp : ∀ p ∈ S, p.Prime ∧ 31 ≤ p
  hf : ∀ p ∈ S, 0 < f p
  hb : 0 < b
  he : e = 7
  hcap : b*(∏ p ∈ S, p^f p) < 333333333333333333334
  heq : a*(∏ p ∈ S, sigma 1 (p^f p)) = b*(∏ p ∈ S, p^f p)+e
  h3 : ¬ 3 ∣ a*(∏ p ∈ S, sigma 1 (p^f p))
  hk : (∏ p ∈ S, p^(f p-1)) ≤ K
  hx : ∀ q ∈ S, q * (∏ p ∈ S, p^(f p-1)) ≤ 27900000

variable {f : ℕ → ℕ} {j K : ℕ}

private lemma Full.not_three (h : Full S f j a b e K) (q : ℕ) (hm : q ∈ S) :
    ¬ 3 ∣ sigma 1 (q^f q) :=
  fun hd => h.h3 (dvd_mul_of_dvd_right
    (hd.trans (dvd_prod_of_mem (fun p => sigma 1 (p^f p)) hm)) _)

private lemma Full.simple (h : Full S f j a b e K) (hf : ∀ p ∈ S, f p = 1) :
    check j a b 31 = false := by
  have hs (p : ℕ) (hm : p ∈ S) : sigma 1 (p^f p) = p+1 := by
    rw [hf p hm]
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (h.hp p hm).1
  have hp (p : ℕ) (hm : p ∈ S) : p.Prime ∧ 13 ≤ p ∧ p%3 = 1 := by
    obtain ⟨hpr,hl⟩ := h.hp p hm
    have h3 := h.not_three p hm
    rw [hs p hm] at h3
    have h3' : ¬ 3 ∣ p := fun hd => (by omega : 3 ≠ p)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp hd)
    exact ⟨hpr,by omega,by omega⟩
  have hh : (∏ p ∈ S, p^f p) = ∏ p ∈ S, p :=
    prod_congr rfl (fun p hm => by rw [hf p hm,pow_one])
  have heq := h.heq
  have hcap := h.hcap
  rw [prod_congr rfl hs,hh] at heq
  rw [hh] at hcap
  have he := h.he
  exact check_false j a b 31 S
    (show Valid S (j+2) a b e from ⟨h.hc,hp,h.hb,by omega,by omega,hcap,heq⟩)
    (by decide) (fun p hm => (h.hp p hm).2)

private lemma Full.erase (h : Full S f j a b e K) (hj : 1 ≤ j) (q : ℕ) (hm : q ∈ S) :
    Full (S.erase q) f (j-1) (a*geom q (f q)) (b*q^f q) e (min (K/q^(f q-1)) (27900000/q^f q)) := by
  have hpr := (h.hp q hm).1
  rw [geom_eq hpr]
  refine ⟨?_,fun p hp => h.hp p (mem_of_mem_erase hp),
    fun p hp => h.hf p (mem_of_mem_erase hp),Nat.mul_pos h.hb (pow_pos hpr.pos _),h.he,
    ?_,?_,?_,?_,?_⟩
  · have := card_erase_add_one hm
    have := h.hc
    omega
  · rw [mul_assoc,mul_prod_erase S (fun p => p^f p) hm]
    exact h.hcap
  · rw [mul_assoc, mul_assoc b,mul_prod_erase S (fun p => p^f p) hm,
      mul_prod_erase S (fun p => sigma 1 (p^f p)) hm]
    exact h.heq
  · rw [mul_assoc,mul_prod_erase S (fun p => sigma 1 (p^f p)) hm]
    exact h.h3
  · apply le_min
    · rw [Nat.le_div_iff_mul_le (pow_pos hpr.pos _),mul_comm,
        mul_prod_erase S (fun p => p^(f p-1)) hm]
      exact h.hk
    rw [Nat.le_div_iff_mul_le (pow_pos hpr.pos _)]
    have hx := h.hx q hm
    rw [← mul_prod_erase S (fun p => p^(f p-1)) hm,← mul_assoc,
      ← pow_succ',Nat.sub_add_cancel (h.hf q hm),mul_comm] at hx
    exact hx
  · intro p hp
    apply le_trans _ (h.hx p (mem_of_mem_erase hp))
    apply Nat.mul_le_mul_left
    rw [← mul_prod_erase S (fun p => p^(f p-1)) hm]
    exact Nat.le_mul_of_pos_left _ (pow_pos hpr.pos _)

private lemma extra_false (fuel : ℕ) (h : Full S f j a b e K)
    (hj : fuel ≤ j) (hk : K < 31^(fuel+1)) (hlim : K ≤ 900000) :
    extra fuel j a b K = false := by
  induction fuel generalizing S j a b K with
  | zero =>
    rw [extra]
    apply h.simple
    intro p hp
    have hm := h.hf p hp
    have hl := (h.hp p hp).2
    by_contra he
    have ht : p^(f p-1) ≤ K := le_trans
      (single_le_prod' (f:=fun r => r^(f r-1))
        (fun r hr => pow_pos (h.hp r hr).1.pos _) hp) h.hk
    have := Nat.le_self_pow (by omega : f p-1 ≠ 0) p
    omega
  | succ fuel ih =>
    by_cases he : ∀ p ∈ S, f p = 1
    · simp only [extra,h.simple he,Bool.false_and]
    push Not at he
    obtain ⟨q,hm,he⟩ := he
    obtain ⟨hpr,hl⟩ := h.hp q hm
    have ht := h.hf q hm
    have hq : q^(f q-1) ≤ K := le_trans
      (single_le_prod' (f:=fun r => r^(f r-1))
        (fun r hr => pow_pos (h.hp r hr).1.pos _) hm) h.hk
    have hu : q ≤ q^(f q-1) := Nat.le_self_pow (by omega) q
    have ht4 : f q ≤ 4 := by
      by_contra! hhi
      have hh : 31^4 ≤ q^(f q-1) := (Nat.pow_le_pow_left hl _).trans
        (Nat.pow_le_pow_right hpr.pos (by omega))
      omega
    have hk' : K / q^(f q-1) < 31^(fuel+1) := by
      apply (Nat.div_lt_iff_lt_mul (pow_pos hpr.pos _)).mpr
      rw [pow_succ] at hk
      exact hk.trans_le (Nat.mul_le_mul_left _ (hl.trans hu))
    have hind := ih (h.erase (by omega) q hm) (by omega)
      ((min_le_left _ _).trans_lt hk') ((min_le_left _ _).trans ((Nat.div_le_self _ _).trans hlim))
    have hh : branch a b K q (f q) (extra fuel (j-1)) = false := by
      have h3 : geom q (f q)%3 ≠ 0 := by
        rw [geom_eq hpr]
        exact fun hq => h.not_three q hm (Nat.dvd_of_mod_eq_zero hq)
      simp only [branch,decide_eq_false (not_lt_of_ge hq),beq_eq_false_iff_ne.mpr h3,
        Bool.false_or,hind]
    rw [extra]
    apply Bool.and_eq_false_iff.mpr
    right
    have hsmall : q ≤ 5291 := by
      have hh : q^(f q-1) ≤ ∏ p ∈ S, p^(f p-1) :=
        single_le_prod' (f:=fun r => r^(f r-1)) (fun r hr => pow_pos (h.hp r hr).1.pos _) hm
      have hl' := (Nat.mul_le_mul_left q (hu.trans hh)).trans (h.hx q hm)
      by_contra! hhi
      have hcontra : 5292*5292 ≤ 27900000 := (Nat.mul_le_mul hhi hhi).trans hl'
      omega
    apply scanExtra_false hpr (by omega) (le_min (hu.trans hq) hsmall) _ _ _ _ hl (by decide)
    have hcase : f q = 2 ∨ f q = 3 ∨ f q = 4 := by omega
    rcases hcase with hv | hv | hv <;> rw [hv] at hh <;> simp only [hh,Bool.false_and,Bool.and_false]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private lemma cert : extra 3 6 13 15 900000 = true := by decide +kernel

lemma exclude (S : Finset ℕ) (f : ℕ → ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 31 ≤ p) (hf : ∀ p ∈ S, 0 < f p)
    (hcap : 15*(∏ p ∈ S, p^f p) < 333333333333333333334)
    (heq : 13*(∏ p ∈ S, sigma 1 (p^f p)) = 15*(∏ p ∈ S, p^f p)+7)
    (hx : ∀ q ∈ S, q * (∏ p ∈ S, p^(f p-1)) ≤ 27900000) : False := by
  obtain ⟨p,hm⟩ := card_pos.mp (show 0 < S.card by omega)
  have hk := (Nat.mul_le_mul_right _ (hp p hm).2).trans (hx p hm)
  have h : Full S f 6 13 15 7 900000 :=
    ⟨hc,hp,hf,by decide,rfl,hcap,heq,by omega,by omega,hx⟩
  have ht := extra_false 3 h (by decide) (by decide) le_rfl
  exact Bool.noConfusion (cert.symm.trans ht)

end Gap

private def low : Finset ℕ := {31,43,47,53,59,61,67}

private lemma product_floor (T : Finset ℕ) (hc : T.card = 7)
    (hp : ∀ p ∈ T, p.Prime ∧ 31 ≤ p ∧ (p = 31 ∨ 43 ≤ p)) :
    800682849899 ≤ ∏ p ∈ T, p := by
  let U := T ∩ low
  have hu : U ⊆ T := inter_subset_left
  have hv : U ⊆ low := inter_subset_right
  have he : (T \ U).card = (low \ U).card := by
    rw [card_sdiff_of_subset hu,card_sdiff_of_subset hv,hc,show low.card = 7 by decide]
  apply le_trans (by decide : 800682849899 ≤ ∏ p ∈ low, p)
  rw [← prod_sdiff hv,← prod_sdiff hu]
  apply Nat.mul_le_mul_right
  apply le_trans (b := 67^(low \ U).card)
  · rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm =>
      (by decide : ∀ x ∈ low, x ≤ 67) p (mem_sdiff.mp hm).1)
  rw [← he,← prod_const]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hm
  obtain ⟨h,hn⟩ := mem_sdiff.mp hm
  obtain ⟨hpr,_,hl⟩ := hp p h
  by_contra! hh
  have ht : ∀ i : Fin 67, i.val.Prime → (i.val = 31 ∨ 43 ≤ i.val) → i.val ∈ low :=
    by decide
  exact hn (mem_inter.mpr ⟨h,ht ⟨p,hh⟩ hpr hl⟩)

private lemma bound {S : Finset ℕ} (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 31 ≤ p ∧ (p = 31 ∨ 43 ≤ p)) (f : ℕ → ℕ)
    (hf : ∀ p ∈ S, 0 < f p) (hn : 45*(∏ p ∈ S, p^f p) < 10^21) :
    ∀ q ∈ S, q * (∏ p ∈ S, p^(f p-1)) ≤ 27900000 := by
  intro q hq
  have hk : (∏ p ∈ S, p^f p) = (∏ p ∈ S, p)*(∏ p ∈ S, p^(f p-1)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hm
    rw [← pow_succ',Nat.sub_add_cancel (hf p hm)]
  let k := ∏ p ∈ S, p^(f p-1)
  have ht : (S.erase q).card = 7 := by have := card_erase_add_one hq; omega
  have hl := product_floor (S.erase q) ht (fun p hm => hp p (mem_of_mem_erase hm))
  rw [hk,← mul_prod_erase S (fun p => p) hq] at hn
  have hu : 45*(800682849899*(q*k)) < 10^21 := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl))
    rw [← mul_assoc (∏ p ∈ S.erase q, p),mul_comm _ q]
    exact hn
  change q*k ≤ 27900000
  omega

lemma impossible {n : ℕ} (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 31 ≤ p ∧ (p = 31 ∨ 43 ≤ p)) (f : ℕ → ℕ)
    (hf : ∀ p ∈ S, 0 < f p) (hn : n < 10^21) (heq : n = 45*(∏ p ∈ S, p^f p))
    (hs : sigma 1 n = 78*sigma 1 (∏ p ∈ S, p^f p)) (he : sigma 1 n = 2*n+42) : False := by
  have hprod : sigma 1 (∏ p ∈ S, p^f p) = ∏ p ∈ S, sigma 1 (p^f p) :=
    isMultiplicative_sigma.map_prod (fun p => p^f p) S
      (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)
  rw [hprod] at hs
  exact Gap.exclude S f hc (fun p hm => ⟨(hp p hm).1,(hp p hm).2.1⟩) hf
    (by omega) (by omega) (bound hc hp f hf (heq ▸ hn))

end OMA.E470GapFortyTwo

namespace OMA.E470TwoThreesOneFive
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

private def Rep (m x : ℕ) : Prop :=
  ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ ∑ d ∈ t, d = x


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

private def Near (X D : ℕ) := ∀ i ≤ 33*X, ∃ j ≤ i, i < j+D ∧ Rep (45*X) j

private structure Dense (e X : ℕ) : Prop where
  near : Near X 8
  low : e < 244 → Rep (45*X) e
  high : ∀ i ≤ 33*X, 244 ≤ i → Rep (45*X) i

private def seed : List ℕ := [1,3,5,9,15,45]
private def one (q : ℕ) := seed ++ seed.map (q*·)
private def both (q r : ℕ) := one q ++ (one q).map (r*·)
private def gap (p : ℕ) := if p ≤ 31 then 2 else if p = 37 then 4 else if p = 41 then 8
  else if p ≤ 47 then 16 else 2*p-78
private def top (q : ℕ) := if q ≤ 13 then 149 else if q ≤ 23 then 89 else
  if q ≤ 31 then 65 else 60

private def spread (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => x ||| (spread x k <<< 1)

private lemma spread_bit {x i k : ℕ} (h : (spread x k).testBit i = true) :
    ∃ j ≤ i, i < j+k ∧ x.testBit j = true := by
  induction k generalizing i with
  | zero => simp [spread] at h
  | succ k ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨i,le_rfl,by omega,h⟩
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨j,hj,hl,ht⟩ := ih h.2
    exact ⟨j,by omega,by omega,ht⟩

private lemma from_bits {B i : ℕ} {l : List ℕ} (hn : l.Nodup) (hd : ∀ d ∈ l, d ∣ B)
    (hi : (subsetMask l).testBit i = true) : Rep B i := by
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit hn hi
  exact ⟨t,fun d h => hd d (List.mem_toFinset.mp (ht h)),hs⟩

private lemma mask_transfer {x i k : ℕ} (h : x &&& ((1 <<< k)-1) = (1 <<< k)-1)
    (hi : i < k) : x.testBit i = true := by
  have ht := congrArg (fun y : ℕ => y.testBit i) h
  simpa [Nat.testBit_and,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi] using ht

private def good (q : ℕ) : Prop :=
  (one q).Nodup ∧ (∀ d ∈ one q, d ∣ 45*q) ∧
  spread (subsetMask (one q)) (gap q) &&& ((1 <<< (33*q+1))-1) = (1 <<< (33*q+1))-1

private instance (q : ℕ) : Decidable (good q) := by unfold good; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma near {q : ℕ} (hp : q.Prime) (hl : 11 ≤ q) (hu : q ≤ 149) : Near q (gap q) := by
  have hh : ∀ p : Fin 150, p.val.Prime → 11 ≤ p.val → good p.val := by decide +kernel
  have hv : good q := hh ⟨q,by omega⟩ hp hl
  obtain ⟨hnd,hd,hs⟩ := hv
  intro i hi
  obtain ⟨j,hj,hl,ht⟩ := spread_bit (mask_transfer hs (Nat.lt_succ_of_le hi))
  exact ⟨j,hj,hl,from_bits hnd hd ht⟩

private def valid (q r : ℕ) : Prop :=
  (both q r).Nodup ∧ (∀ d ∈ both q r, d ∣ 45*(q*r)) ∧
  (∀ i : Fin 20, (12*i.val+6 ≠ 42 ∨ q ≠ 31 ∨ r < 43) →
    (subsetMask (both q r)).testBit (12*i.val+6) = true) ∧
  (spread (subsetMask (both q r)) 8 &&& ((1 <<< 244)-1) = (1 <<< 244)-1) ∧
  ((subsetMask (both q r) ||| ((1 <<< 244)-1)) &&&
      ((1 <<< (33*(q*r)+1))-1) = (1 <<< (33*(q*r)+1))-1) ∧
  gap q*r+23 ≤ 33*q ∧ gap r*q+23 ≤ 33*r

private instance (q r : ℕ) : Decidable (valid q r) := by unfold valid; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
private lemma pair_valid {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hl : 11 ≤ q)
    (hu : q ≤ 41) (hlt : q < r) (hb : r ≤ top q) : valid q r := by
  have hh : ∀ p : Fin 42, p.val.Prime → 11 ≤ p.val →
      ∀ t : Fin 150, t.val.Prime → p.val < t.val → t.val ≤ top p.val → valid p.val t.val :=
    by decide +kernel
  have ht : top q ≤ 149 := by unfold top; split_ifs <;> omega
  exact hh ⟨q,by omega⟩ hq hl ⟨r,by omega⟩ hr hlt hb

private lemma pair_dense {e q r : ℕ} (hv : valid q r) (he : e%12 = 6)
    (hex : e ≠ 42 ∨ q ≠ 31 ∨ r < 43) : Dense e (q*r) := by
  obtain ⟨hnd,hd,hs,hn,hh,_⟩ := hv
  have high (i : ℕ) (hi : i ≤ 33*(q*r)) (hb : 244 ≤ i) : Rep (45*(q*r)) i := by
    have ht := mask_transfer hh (Nat.lt_succ_of_le hi)
    apply from_bits hnd hd
    rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
      decide_eq_false (not_lt_of_ge hb),Bool.or_false] at ht
    exact ht
  refine ⟨?_,?_,high⟩
  · intro i hi
    by_cases h : i < 244
    · obtain ⟨j,hj,hl,ht⟩ := spread_bit (mask_transfer hn h)
      exact ⟨j,hj,hl,from_bits hnd hd ht⟩
    exact ⟨i,le_rfl,by omega,high i hi (by omega)⟩
  · intro hl
    have hh : 12*(e/12)+6 = e := by omega
    have ht := hs ⟨e/12,by omega⟩ (by
      change 12*(e/12)+6 ≠ 42 ∨ q ≠ 31 ∨ r < 43
      rw [hh]; exact hex)
    change (subsetMask (both q r)).testBit (12*(e/12)+6) = true at ht
    rw [hh] at ht
    exact from_bits hnd hd ht

private lemma scale {B y A : ℕ} (h : Rep B y) (ha : 0 < A) : Rep (B*A) (A*y) := by
  obtain ⟨t,ht,hs⟩ := h
  refine ⟨t.image (A*·),?_,?_⟩
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    rw [mul_comm B]
    exact Nat.mul_dvd_mul_left _ (ht _ hv)
  · rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ha h),← mul_sum,hs]

private lemma extend {e q A D p a : ℕ} (hn : Near q D) (hp : 0 < p) (ha : 0 < A)
    (hcop : ¬ p ∣ 45*(q*A)) (hbound : D*p*(A*p^a) + 244 ≤ 33*(q*A*p^a))
    (hd : Dense e (q*A*p^a)) : Dense e (q*A*p^(a+1)) := by
  let w := p^(a+1)
  let v := A*w
  have hv : 0 < v := Nat.mul_pos ha (pow_pos hp _)
  have hmon {i : ℕ} (h : Rep (45*(q*A*p^a)) i) : Rep (45*(q*A*w)) i := by
    obtain ⟨t,ht,hs⟩ := h
    have hu : 45*(q*A*p^a) ∣ 45*(q*A*w) := Nat.mul_dvd_mul_left _
      (Nat.mul_dvd_mul_left _ (pow_dvd_pow p (Nat.le_succ a)))
    exact ⟨t,fun d hm => (ht d hm).trans hu,hs⟩
  have high (i : ℕ) (hi : i ≤ 33*(q*A*w)) (hl : 244 ≤ i) : Rep (45*(q*A*w)) i := by
    have hq : (i-244)/v ≤ 33*q := by
      have ht : i ≤ 33*q*v := by unfold v; simpa only [mul_assoc] using hi
      exact (Nat.div_le_div_right ((Nat.sub_le _ _).trans ht)).trans (by rw [Nat.mul_div_cancel _ hv])
    obtain ⟨j,hj,hj',hr⟩ := hn _ hq
    have hjv : j*v ≤ i-244 := (Nat.le_div_iff_mul_le hv).mp hj
    have hu : i - j*v ≤ 33*(q*A*p^a) := by
      have hh : i-244 < (j+D)*v := (Nat.div_lt_iff_lt_mul hv).mp hj'
      rw [add_mul] at hh
      rw [show D*p*(A*p^a) = D*v by unfold v w; ring] at hbound
      omega
    have hx := hd.high _ hu (by omega)
    have hy := scale hr ha
    rw [← mul_assoc 45] at hx ⊢
    rw [mul_assoc 45] at hy
    have hh := join hp hcop hx hy
    rw [show i-j*v + p^(a+1)*(A*j) = i by
      rw [show p^(a+1)*(A*j) = j*v by unfold v w; ring]
      exact Nat.sub_add_cancel (by omega)] at hh
    exact hh
  refine ⟨?_,fun hi => hmon (hd.low hi),high⟩
  intro i hi
  by_cases h : 244 ≤ i
  · exact ⟨i,le_rfl,by omega,high i hi h⟩
  obtain ⟨j,hj,hl,ht⟩ := hd.near i (by omega)
  exact ⟨j,hj,hl,hmon ht⟩

private lemma grow {e X p : ℕ} (hd : Dense e X) (hp : 0 < p)
    (hcop : ¬ p ∣ 45*X) (hbound : 8*p+244 ≤ 33*X) (a : ℕ) : Dense e (X*p^a) := by
  induction a with
  | zero => simpa using hd
  | succ a ih =>
    have hh := extend (A:=1) (a:=a) (e:=e) hd.near hp (by decide)
      (by simpa using hcop) (by
        rw [one_mul,mul_one,← mul_assoc]
        have ht := Nat.mul_le_mul_right (p^a) hbound
        rw [add_mul] at ht
        have := pow_pos hp a
        omega) (by simpa using ih)
    simpa using hh

private lemma lift_pair {e p q A : ℕ} (hp : 11 ≤ p) (ha : 0 < A) (hnear : Near q (gap q))
    (hcop : ¬ p ∣ 45*(q*A)) (hstep : gap q*p+23 ≤ 33*q)
    (hd : Dense e (q*A*p)) (k : ℕ) : Dense e (q*A*p^(k+1)) := by
  induction k with
  | zero => simpa only [Nat.zero_add,pow_one] using hd
  | succ k ih =>
    apply extend hnear (by omega : 0 < p) ha hcop _ ih
    have hl : 11 ≤ A*p^(k+1) :=
      (hp.trans (Nat.le_self_pow (by omega : k+1 ≠ 0) p)).trans (Nat.le_mul_of_pos_left _ ha)
    have hu := Nat.mul_le_mul_right (A*p^(k+1)) hstep
    rw [add_mul,show 33*q*(A*p^(k+1)) = 33*(q*A*p^(k+1)) by ring] at hu
    omega

private lemma coprime_base {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) : Nat.Coprime 45 p := by
  exact Nat.Coprime.mul_left
    (((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_left 2)
    ((Nat.coprime_primes Nat.prime_five hp).mpr (by omega))

private lemma pair_powers {e q r a b : ℕ} (hq : q.Prime) (hr : r.Prime) (hl : 11 ≤ q)
    (hu : q ≤ 41) (hlt : q < r) (hb : r ≤ top q)
    (ha : 0 < a) (hb' : 0 < b) (he : e%12 = 6) (hex : e ≠ 42 ∨ q ≠ 31 ∨ r < 43) :
    Dense e (q^a*r^b) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb'.ne'
  have hc : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hlt.ne
  have hcq : ¬ q ∣ 45*(r*1) := hq.coprime_iff_not_dvd.mp
    ((coprime_base hq hl).symm.mul_right (by simpa using hc))
  have hv := pair_valid hq hr hl hu hlt hb
  have hd : Dense e (r*1*q) := by rw [mul_one,mul_comm]; exact pair_dense hv he hex
  have ht : top q ≤ 149 := by unfold top; split_ifs <;> omega
  have hdq := lift_pair hl (by decide : 0 < 1) (near hr (by omega) (by omega)) hcq
    hv.2.2.2.2.2.2 hd i
  rw [mul_one,mul_comm r,pow_succ' q] at hdq
  have hcr : ¬ r ∣ 45*(q*q^i) := hr.coprime_iff_not_dvd.mp
    ((coprime_base hr (by omega)).symm.mul_right (hc.symm.mul_right (hc.symm.pow_right i)))
  rw [pow_succ' q]
  exact lift_pair (by omega : 11 ≤ r) (pow_pos hq.pos i) (near hq hl (by omega)) hcr
    hv.2.2.2.2.2.1 hdq j

private def minprod (i : ℕ) := if i = 7 then 2718219097 else if i = 2 then 187 else 11^i

-- At most one of 11 and 13 occurs. Replace every prime outside
-- the benchmark list by a missing member of that list.
private lemma product_floor (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ 11 ≤ p) (hf : ∀ p ∈ T, 0 < f p)
    (hnot : ¬ (11 ∈ T ∧ 13 ∈ T)) :
    minprod T.card ≤ ∏ p ∈ T, p^f p := by
  apply le_trans _ (prod_le_prod (s:=T) (f:=fun p => p) (fun _ _ => Nat.zero_le _)
      (fun p hm => Nat.le_self_pow (hf p hm).ne' p))
  by_cases hh : T.card = 2 ∨ T.card = 7
  · let a := if 11 ∈ T then 11 else 13
    let W : Finset ℕ := if T.card = 2 then {a,17} else {a,17,19,23,29,31,37}
    let b := if T.card = 2 then 17 else 37
    have ha : a = 11 ∨ a = 13 := by unfold a; split <;> simp
    have hc : W.card = T.card ∧ minprod T.card ≤ ∏ p ∈ W, p ∧ ∀ p ∈ W, p ≤ b := by
      unfold W b
      rcases hh with h | h <;> rcases ha with h' | h' <;> rw [h,h'] <;> decide
    have hv (p : ℕ) (hm : p ∈ T) (hl : p < b) : p ∈ W := by
      obtain ⟨hpr,ht⟩ := hp p hm
      have hh' : ∀ x : Fin 37, x.val.Prime → 11 ≤ x.val →
          x.val ∈ ({11,13,17,19,23,29,31} : Finset ℕ) := by decide
      have hu : p < 37 := by unfold b at hl; split at hl <;> omega
      have hnear : p ∈ ({11,13,17,19,23,29,31} : Finset ℕ) := hh' ⟨p,hu⟩ hpr ht
      have hsmall : p = 11 ∨ p = 13 → p = a := by
        intro h
        unfold a
        rcases h with rfl | rfl
        · rw [if_pos hm]
        · rw [if_neg (fun h => hnot ⟨h,hm⟩)]
      simp only [mem_insert,mem_singleton] at hnear
      unfold b at hl
      unfold W
      split <;> simp only [mem_insert,mem_singleton] <;> split at hl <;> omega
    let U := T ∩ W
    have hu : U ⊆ T := inter_subset_left
    have hw : U ⊆ W := inter_subset_right
    have he : (T \ U).card = (W \ U).card := by
      rw [card_sdiff_of_subset hu,card_sdiff_of_subset hw,hc.1]
    apply le_trans hc.2.1
    rw [← prod_sdiff hw,← prod_sdiff hu]
    apply Nat.mul_le_mul_right
    apply le_trans (b := b^(W \ U).card)
    · rw [← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm => hc.2.2 p (mem_sdiff.mp hm).1)
    rw [← he,← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hm
    obtain ⟨h,hn⟩ := mem_sdiff.mp hm
    exact le_of_not_gt (fun ht => hn (mem_inter.mpr ⟨h,hv p h ht⟩))
  unfold minprod
  rw [if_neg (by omega),if_neg (by omega),← prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm => (hp p hm).2)

-- The size cap gives p ≤ (33 X - 244)/8 at each step if the largest
-- remaining prime p is removed first in the induction.
private lemma dense_all {e : ℕ}
    (S : Finset ℕ) (hc : S.card ≤ 8) (f : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hf : ∀ p ∈ S, 0 < f p)
    (hnot : ¬ (11 ∈ S ∧ 13 ∈ S))
    (P : Finset ℕ) (hne : P.card = 2) (hP : P ⊆ S) (hseed : Dense e (∏ p ∈ P, p^f p))
    (hlim : ∀ p ∈ S \ P, (∏ r ∈ S, r^f r) * p^(8-S.card) ≤ 22300000000000000000) :
    Dense e (∏ r ∈ S, r^f r) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : (S \ P).Nonempty
    · let p := (S \ P).max' hs
      have hm' : p ∈ S \ P := (S \ P).max'_mem hs
      have hm : p ∈ S := (mem_sdiff.mp hm').1
      let T := S.erase p
      have hT : T ⊆ S := erase_subset _ _
      have hcard : T.card + 1 = S.card := card_erase_add_one hm
      let X := ∏ r ∈ T, r^f r
      have he : p^f p * X = ∏ r ∈ S, r^f r := mul_prod_erase S (fun r => r^f r) hm
      have hpr := (hp p hm).1
      have hpf : p ≤ p^f p := Nat.le_self_pow (hf p hm).ne' p
      have hpT : P ⊆ T := by
        intro x hx
        exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hm').2 (h ▸ hx),hP hx⟩
      have hh : Dense e X := by
        refine ih T (erase_ssubset hm) (by omega) (fun r hr => hp r (hT hr))
          (fun r hr => hf r (hT hr)) (fun h => hnot ⟨hT h.1,hT h.2⟩) hpT ?_
        intro r hr
        have hr' : r ∈ S \ P :=
          mem_sdiff.mpr ⟨hT (mem_sdiff.mp hr).1,(mem_sdiff.mp hr).2⟩
        rw [show 8-T.card = 8-S.card+1 by omega, pow_succ', ← mul_assoc]
        have hg : X*r ≤ ∏ r ∈ S, r^f r := by
          rw [← he, mul_comm X]
          exact Nat.mul_le_mul_right _ (((S \ P).le_max' r hr').trans hpf)
        exact (Nat.mul_le_mul_right _ hg).trans (hlim r hr')
      have hl : minprod T.card ≤ X := product_floor T f (fun r hr => hp r (hT hr))
        (fun r hr => hf r (hT hr)) (fun h => hnot ⟨hT h.1,hT h.2⟩)
      have hstep : 8*p+244 ≤ 33*X := by
        have ht0 : 2 ≤ T.card := hne ▸ card_le_card hpT
        by_contra! h
        have hn : minprod T.card * ((33*minprod T.card-244)/8)^(8-T.card) ≤ 22300000000000000000 := by
          have hhi := hlim p hm'
          have hle : p*X * p^(8-S.card) ≤ 22300000000000000000 := by
            rw [← he] at hhi
            exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpf)).trans hhi
          rw [mul_comm p X, mul_assoc, ← pow_succ', show 8-S.card+1 = 8-T.card by omega] at hle
          exact (Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)).trans hle
        have ht : ∀ i : Fin 8, 2 ≤ i.val → 22300000000000000000 < minprod i.val * ((33*minprod i.val-244)/8)^(8-i.val) := by decide
        exact (not_lt_of_ge hn) (ht ⟨T.card,by omega⟩ (by change 2 ≤ T.card; omega))
      have hcop : p.Coprime (45*X) := by
        apply Nat.Coprime.mul_right (coprime_base hpr (hp p hm).2).symm
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        exact ((Nat.coprime_primes hpr (hp q hq').1).mpr hne.symm).pow_right _
      rw [← he, mul_comm (p^f p)]
      exact grow hh hpr.pos (hpr.coprime_iff_not_dvd.mp hcop) hstep (f p)
    · have he : S = P := Subset.antisymm (by
        intro x hx
        by_contra hn
        exact hs ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩) hP
      rwa [he]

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

private lemma even_sigma {p k : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (ho : Odd k) :
    2 ∣ sigma 1 (p^k) := by
  have h (a : ℕ) : (∑ i ∈ range a, p^i)%2 = a%2 := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hu : Odd (p^a) := (hp.odd_of_ne_two (by omega)).pow
      obtain ⟨j,hj⟩ := hu
      rw [sum_range_succ,Nat.add_mod,ih]
      omega
  rw [sigma_one_apply_prime_pow hp]
  apply Nat.dvd_of_mod_eq_zero
  rw [h]
  obtain ⟨j,hj⟩ := ho
  omega

private def first : Finset ℕ := {43,47,53,59,61,67,71,73}

-- The product of p/(p-1) is largest on the first eight eligible
-- primes. Compare the two set differences using 73/72.
private lemma minimum {S : Finset ℕ} (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (f : ℕ → ℕ)
    (ha : 15*(∏ p ∈ S, p^f p) < 13*(∏ p ∈ S, sigma 1 (p^f p))) :
    ∃ p ∈ S, p ≤ 41 := by
  by_contra! h
  let C := S ∩ first
  let U := first \ C
  let V := S \ C
  have hs : C ⊆ S := inter_subset_left
  have ht : C ⊆ first := inter_subset_right
  have he : V.card = U.card := by
    unfold V U
    rw [card_sdiff_of_subset hs,card_sdiff_of_subset ht,hc,show first.card = 8 by decide]
  have hV := sp_prod V f 72 (fun p hm => by
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hm
    refine ⟨(hp p hp').1,?_⟩
    by_contra! hh
    have hh' : ∀ i : Fin 73, i.val.Prime → 41 < i.val → i.val ∈ first := by decide
    exact hn (mem_inter.mpr ⟨hp',hh' ⟨p,hh⟩ (hp p hp').1 (h p hp')⟩))
  rw [he] at hV
  have hU : (∏ p ∈ U, (p-1)) * 73^U.card ≤ (∏ p ∈ U, p) * 72^U.card := by
    rw [← prod_const,← prod_const,← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hm
    have hl := (by decide : ∀ i ∈ first, i ≤ 73) p (mem_sdiff.mp hm).1
    omega
  have hUV : (∏ p ∈ U, (p-1))*(∏ p ∈ V, sigma 1 (p^f p)) ≤
      (∏ p ∈ U, p)*(∏ p ∈ V, p^f p) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 72^U.card)
    calc
      _ = (∏ p ∈ U, (p-1))*(72^U.card * ∏ p ∈ V, sigma 1 (p^f p)) := by ring
      _ ≤ (∏ p ∈ U, (p-1))*(73^U.card * ∏ p ∈ V, p^f p) := Nat.mul_le_mul_left _ hV
      _ = ((∏ p ∈ U, (p-1))*73^U.card) * ∏ p ∈ V, p^f p := by rw [mul_assoc]
      _ ≤ ((∏ p ∈ U, p)*72^U.card) * ∏ p ∈ V, p^f p := Nat.mul_le_mul_right _ hU
      _ = _ := by ring
  have hC : (∏ p ∈ C, (p-1))*(∏ p ∈ C, sigma 1 (p^f p)) ≤
      (∏ p ∈ C, p)*(∏ p ∈ C, p^f p) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hm
    obtain ⟨hpr,hl⟩ := hp p (hs hm)
    have hh := sp_power (R:=p-1) hpr (by omega) (f p)
    rwa [show p-1+1 = p by omega] at hh
  have hh := Nat.mul_le_mul hUV hC
  unfold U V at hh
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (∏ p ∈ first \ C, p),
    prod_sdiff ht,prod_sdiff ht,prod_sdiff hs,prod_sdiff hs,
    show (∏ p ∈ first, (p-1)) = 116295840460800 by decide,
    show (∏ p ∈ first, p) = 133869006807307 by decide] at hh
  clear * - ha hh
  omega

private lemma second {S : Finset ℕ} (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (f : ℕ → ℕ)
    (ha : 15*(∏ p ∈ S, p^f p) < 13*(∏ p ∈ S, sigma 1 (p^f p)))
    (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r ∈ S.erase q)
    (hmin : ∀ p ∈ S.erase q, r ≤ p) : r ≤ top q := by
  let T := S.erase q
  let U := T.erase r
  have ht : T ⊆ S := erase_subset _ _
  have hu : U ⊆ T := erase_subset _ _
  have hu6 : U.card = 6 := by
    have h1 : T.card+1 = S.card := card_erase_add_one hq
    have h2 : U.card+1 = T.card := card_erase_add_one hr
    omega
  obtain ⟨hpr,hl⟩ := hp q hq
  have hcontra (R V : ℕ) (hR : R+1 ≤ q) (hV : V+1 ≤ r) (h0 : 0 < R*V*(V+1)^6)
      (hlt : 13*((R+1)*(V+1)*(V+2)^6) ≤ 15*(R*V*(V+1)^6)) : False := by
    have hq' := sp_power hpr hR (f q)
    have hr' := sp_power (hp r (ht hr)).1 hV (f r)
    have hU := sp_prod U f (V+1) (fun p hm => by
      have hne : p ≠ r := (mem_erase.mp hm).1
      have hle := hmin p (hu hm)
      exact ⟨(hp p (ht (hu hm))).1,by omega⟩)
    rw [hu6] at hU
    have he := Nat.mul_le_mul hr' hU
    rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (V+1)] at he
    unfold U T at he
    rw [mul_prod_erase (S.erase q) (fun p => sigma 1 (p^f p)) hr,
      mul_prod_erase (S.erase q) (fun p => p^f p) hr] at he
    have hf := Nat.mul_le_mul hq' he
    rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm (R+1),
      mul_prod_erase S (fun p => sigma 1 (p^f p)) hq,
      mul_prod_erase S (fun p => p^f p) hq,← mul_assoc R,← mul_assoc (R+1)] at hf
    apply not_le_of_gt (Nat.mul_lt_mul_of_pos_left ha h0)
    calc
      _ = 13 * ((R*V*(V+1)^6)*(∏ p ∈ S, sigma 1 (p^f p))) := by ring
      _ ≤ 13 * (((R+1)*(V+1)*(V+2)^6)*(∏ p ∈ S, p^f p)) :=
        Nat.mul_le_mul_left _ hf
      _ = 13*((R+1)*(V+1)*(V+2)^6)*(∏ p ∈ S, p^f p) := by rw [mul_assoc 13]
      _ ≤ 15*(R*V*(V+1)^6)*(∏ p ∈ S, p^f p) := Nat.mul_le_mul_right _ hlt
      _ = _ := by ring
  by_contra! h
  unfold top at h
  split at h
  · exact hcontra 10 149 hl h (by decide) (by decide)
  next hn =>
    have h17 : 17 ≤ q := by
      by_contra! hh
      exact (by decide : ∀ i : Fin 17, i.val.Prime → ¬ i.val ≤ 13 → False) ⟨q,hh⟩ hpr hn
    split at h
    · exact hcontra 16 89 h17 h (by decide) (by decide)
    next hn' =>
      have h29 : 29 ≤ q := by
        by_contra! hh
        exact (by decide : ∀ i : Fin 29, i.val.Prime → ¬ i.val ≤ 23 → False) ⟨q,hh⟩ hpr hn'
      split at h
      · exact hcontra 28 65 h29 h (by decide) (by decide)
      next hn'' =>
        have h37 : 37 ≤ q := by
          by_contra! hh
          exact (by decide : ∀ i : Fin 37, i.val.Prime → ¬ i.val ≤ 31 → False)
            ⟨q,hh⟩ hpr hn''
        exact hcontra 36 60 h37 h (by decide) (by decide)

private lemma even_factor {S : Finset ℕ} (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (f : ℕ → ℕ) (hf : ∀ p ∈ S, 0 < f p)
    (hn : 45 * (∏ p ∈ S, p^f p) < 10^21) (hnot : ¬ (11 ∈ S ∧ 13 ∈ S)) :
    2 ∣ sigma 1 (∏ p ∈ S, p^f p) := by
  have hex : ∃ p ∈ S, Odd (f p) := by
    by_contra! h
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < S.card by omega)
    let T := S.erase q
    have ht : T ⊆ S := erase_subset _ _
    have ht7 : T.card = 7 := by have hh : T.card+1 = S.card := card_erase_add_one hq; omega
    have hl := product_floor T (fun _ => 1) (fun p hm => hp p (ht hm)) (fun _ _ => by decide)
      (fun h => hnot ⟨ht h.1,ht h.2⟩)
    simp only [minprod,ht7,if_true,pow_one] at hl
    have hh : (∏ p ∈ T, p)^2 ≤ ∏ p ∈ T, p^f p := by
      rw [← prod_pow]
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hm
      have h1 : f p ≠ 1 := fun he => h p (ht hm) (he.symm ▸ odd_one)
      have h0 := hf p (ht hm)
      exact Nat.pow_le_pow_right (hp p (ht hm)).1.pos (by omega)
    have hq' : 11 ≤ q^f q := (hp q hq).2.trans (Nat.le_self_pow (hf q hq).ne' _)
    have hu := Nat.mul_le_mul hq' ((Nat.pow_le_pow_left hl 2).trans hh)
    unfold T at hu
    rw [mul_prod_erase S (fun p => p^f p) hq] at hu
    omega
  obtain ⟨q,hq,hoq⟩ := hex
  rw [isMultiplicative_sigma.map_prod (fun p => p^f p) S
    (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)]
  exact (even_sigma (hp q hq).1 (hp q hq).2 hoq).trans
    (dvd_prod_of_mem (fun p => sigma 1 (p^f p)) hq)

private lemma small_not {n : ℕ} (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (f : ℕ → ℕ) (hf : ∀ p ∈ S, 0 < f p)
    (heq : n = 45 * (∏ p ∈ S, p^f p))
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : ¬ (11 ∈ S ∧ 13 ∈ S) := by
  rintro ⟨h11,h13⟩
  have hlow : 11^8 ≤ ∏ p ∈ S, p^f p := by
    rw [← hc,← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm =>
      (hp p hm).2.trans (Nat.le_self_pow (hf p hm).ne' p))
  have hd (p : ℕ) (hm : p ∈ S) : p ∣ ∏ p ∈ S, p^f p :=
    (dvd_pow_self p (hf p hm).ne').trans (dvd_prod_of_mem (fun p => p^f p) hm)
  have hd' : 6435 ∣ n := by
    rw [heq]
    exact Nat.mul_dvd_mul_left 45
      ((by decide : Nat.Coprime 11 13).mul_dvd_of_dvd_of_dvd (hd 11 h11) (hd 13 h13))
  have hs : sigma 1 6435 < 2*6435 := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
    exact Nat.add_lt_add_right (hdef _ (Nat.mem_properDivisors.mpr ⟨hd',by omega⟩)) _
  rw [show 6435 = (3^2*5^1)*(11^1*13^1) by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*5^1) (11^1*13^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (5^1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11^1) (13^1)),
    sigma_one_apply_prime_pow Nat.prime_three,sigma_one_apply_prime_pow Nat.prime_five,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 13)] at hs
  exact (by decide : ¬ (∑ i ∈ range (2+1), 3^i)*(∑ i ∈ range (1+1),5^i)*
    ((∑ i ∈ range (1+1),11^i)*(∑ i ∈ range (1+1),13^i)) < 2*6435) hs

set_option maxHeartbeats 1100000 in
lemma solve_all : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2.H1 := by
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
  let f := fun p => n.factorization p
  let X := ∏ p ∈ S, p^f p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1)
  change f 3 = 2 at hv3
  have hv5 : f 5 = 1 := by
    have hlo : 0 < f 5 := Nat.prime_five.factorization_pos_of_dvd hn0.ne' h5
    have hhi : ¬ 2 ≤ f 5 :=
      fun h => h25 ((Nat.prime_five.pow_dvd_iff_le_factorization hn0.ne').mpr h)
    omega
  have heq : n = 45*X := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsub : (∏ p ∈ A, p^f p) = 45 := by
      simp [A,hv3,hv5]
    rw [← prod_sdiff hA,hsub,mul_comm] at hprod
    exact hprod.symm
  have hcop : Nat.Coprime 45 X := Nat.Coprime.prod_right
    (fun p hm => (coprime_base (hp p hm).1 (hp p hm).2).pow_right _)
  have hs : sigma 1 n = 78 * sigma 1 X := by
    have hs45 : sigma 1 45 = 78 := by
      rw [show 45 = 3^2*5^1 by decide,isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (3^2) (5^1)),sigma_one_apply_prime_pow Nat.prime_three,
        sigma_one_apply_prime_pow Nat.prime_five]
      decide
    rw [heq,isMultiplicative_sigma.map_mul_of_coprime hcop,hs45]
  have hsa : 2*n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hcap : 45*X < 10^21 := heq ▸ hn
  have hnot := small_not S hc hp f hf heq hdef
  have hratio : 15*X < 13*(∏ p ∈ S, sigma 1 (p^f p)) := by
    have hprod : sigma 1 X = ∏ p ∈ S, sigma 1 (p^f p) :=
      isMultiplicative_sigma.map_prod (fun p => p^f p) S
        (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)
    rw [← hprod]
    clear * - hs heq hsa
    omega
  let e := sigma 1 n - 2*n
  have he : e < 10*X := by
    have hcop' : Nat.Coprime 3 (5*X) := Nat.Coprime.mul_right (by decide)
      (Nat.Coprime.prod_right (fun p hm =>
        ((Nat.coprime_primes Nat.prime_three (hp p hm).1).mpr
          (by have := (hp p hm).2; omega)).pow_right _))
    exact (excess_bound hn0 hdef Nat.prime_three (by decide : 0 < 2) hcop'
      (by rw [heq]; ring)).trans_eq (by ring)
  have hm : e%12 = 6 := by
    obtain ⟨t,ht⟩ := even_factor hc hp f hf hcap hnot
    change sigma 1 X = 2*t at ht
    obtain ⟨k,hk⟩ := ho
    have hx : n%6 = 3 := by clear * - hk h3; omega
    rw [ht] at hs
    unfold e
    clear * - hs hsa hx
    have he' : 2*n%12 = 6 := by omega
    omega
  have hsne : S.Nonempty := card_pos.mp (by omega)
  let q := S.min' hsne
  have hq : q ∈ S := S.min'_mem hsne
  have hq41 : q ≤ 41 := by
    obtain ⟨p,hm,hl⟩ := minimum hc hp f hratio
    exact (S.min'_le p hm).trans hl
  have htne : (S.erase q).Nonempty := card_pos.mp (by have := card_erase_add_one hq; omega)
  let r := (S.erase q).min' htne
  have hr : r ∈ S.erase q := (S.erase q).min'_mem htne
  have hr' : r ∈ S := mem_of_mem_erase hr
  have hlt : q < r := lt_of_le_of_ne (S.min'_le _ hr') (mem_erase.mp hr).1.symm
  have hmin (p : ℕ) (hm : p ∈ S.erase q) : r ≤ p := (S.erase q).min'_le p hm
  have hb := second hc hp f hratio q hq r hr hmin
  have hgap (hg : ∀ p ∈ n.primeFactors, 11 ≤ p → p ≠ 31 → 43 ≤ p)
      (he42 : sigma 1 n = 2*n+42) : False := by
    have hp' (p : ℕ) (h : p ∈ S) : p.Prime ∧ 31 ≤ p ∧ (p = 31 ∨ 43 ≤ p) := by
      obtain ⟨hpr,hl⟩ := hp p h
      by_cases h31 : p = 31
      · exact ⟨hpr,h31.ge,Or.inl h31⟩
      have hh := hg p (mem_sdiff.mp h).1 hl h31
      exact ⟨hpr,by omega,Or.inr hh⟩
    exact OMA.E470GapFortyTwo.impossible S hc hp' f hf hn heq hs he42
  have hex : e ≠ 42 ∨ q ≠ 31 ∨ r < 43 := by
    by_contra! h
    obtain ⟨he42,hq31,hr43⟩ := h
    apply hgap
    · intro p hp hl hne
      apply hr43.trans
      apply hmin
      exact mem_erase.mpr ⟨by omega,mem_sdiff.mpr ⟨hp,by simp [A]; omega⟩⟩
    · unfold e at he42
      clear * - he42
      omega
  let P : Finset ℕ := {q,r}
  have hP : P ⊆ S := insert_subset hq (singleton_subset_iff.mpr hr')
  have hP2 : P.card = 2 := by simp [P,hlt.ne]
  have hd : Dense e X := by
    apply dense_all S hc.le f hp hf hnot P hP2 hP
    · unfold P
      rw [prod_insert (by simp [hlt.ne] : q ∉ ({r} : Finset ℕ)),prod_singleton]
      exact pair_powers (hp q hq).1 (hp r hr').1 (hp q hq).2 hq41 hlt hb
        (hf q hq) (hf r hr') hm hex
    intro p _
    rw [hc,Nat.sub_self,pow_zero,mul_one]
    change X ≤ _
    clear * - hcap
    omega
  have ht : Rep (45*X) e := by
    by_cases h : e < 244
    · exact hd.low h
    exact hd.high e (by clear * - he; omega) (by omega)
  rw [← heq] at ht
  exact abundant_cover ha (show e = _ from rfl) (by clear * - he heq; omega) ht

end OMA.E470TwoThreesOneFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2.H1 := OMA.E470TwoThreesOneFive.solve_all
