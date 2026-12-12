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
For n = 9 · 5^b · X with b ≥ 2, exclude the two exceptional excesses
2 and 22. The squarefree product of the eight primes in X is denoted
by Z. Deficiency and the size cap bound b and X/Z. Enumerate first
the prime powers with exponent at least two, then the squarefree tail.
The equation for the excess is tested by Euclidean division, with
bounds on both unknown factors inherited from the size cap.
-/
namespace OMA.E470TwoThreesExcess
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
  | 0, a, b, _ => block 2 a b || test (4*a) b
  | depth+1, a, b, q =>
    let r := depth+3
    if block r a b then true
    else if test (2^r*a) b then true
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
  decide (K < m) || s%3 == 0 || next (a*s) (b*q^t) (K/m)

private def extra : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, j, a, b, _ => check j a b 13
  | fuel+1, j, a, b, K =>
    check j a b 13 &&
      scanExtra K (fun q =>
        let go := branch a b K q
        let next := extra fuel (j-1)
        go 2 next && go 3 next && go 4 next) (K/2+1) 11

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
  hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p
  hf : ∀ p ∈ S, 0 < f p
  hb : 0 < b
  he : e = 2 ∨ e = 22
  hcap : b*(∏ p ∈ S, p^f p) < 2*10^21
  heq : a*(∏ p ∈ S, sigma 1 (p^f p)) = b*(∏ p ∈ S, p^f p)+e
  h3 : ¬ 3 ∣ a*(∏ p ∈ S, sigma 1 (p^f p))
  hk : (∏ p ∈ S, p^(f p-1)) ≤ K

variable {f : ℕ → ℕ} {j K : ℕ}

private lemma Full.not_three (h : Full S f j a b e K) (q : ℕ) (hm : q ∈ S) :
    ¬ 3 ∣ sigma 1 (q^f q) :=
  fun hd => h.h3 (dvd_mul_of_dvd_right
    (hd.trans (dvd_prod_of_mem (fun p => sigma 1 (p^f p)) hm)) _)

private lemma Full.simple (h : Full S f j a b e K) (hf : ∀ p ∈ S, f p = 1) :
    check j a b 13 = false := by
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
  exact check_false j a b 13 S
    (show Valid S (j+2) a b e from ⟨h.hc,hp,h.hb,by omega,by omega,hcap,heq⟩)
    (by decide) (fun p hm => (hp p hm).2.1)

private lemma Full.erase (h : Full S f j a b e K) (hj : 1 ≤ j) (q : ℕ) (hm : q ∈ S) :
    Full (S.erase q) f (j-1) (a*geom q (f q)) (b*q^f q) e (K/q^(f q-1)) := by
  have hpr := (h.hp q hm).1
  rw [geom_eq hpr]
  refine ⟨?_,fun p hp => h.hp p (mem_of_mem_erase hp),
    fun p hp => h.hf p (mem_of_mem_erase hp),Nat.mul_pos h.hb (pow_pos hpr.pos _),h.he,
    ?_,?_,?_,?_⟩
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
  · rw [Nat.le_div_iff_mul_le (pow_pos hpr.pos _),mul_comm,
      mul_prod_erase S (fun p => p^(f p-1)) hm]
    exact h.hk

private lemma extra_false (fuel : ℕ) (h : Full S f j a b e K)
    (hj : fuel ≤ j) (hk : K < 11^(fuel+1)) (hlim : K ≤ 6154) :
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
      have hh : 11^4 ≤ q^(f q-1) := (Nat.pow_le_pow_left hl _).trans
        (Nat.pow_le_pow_right hpr.pos (by omega))
      omega
    have hk' : K / q^(f q-1) < 11^(fuel+1) := by
      apply (Nat.div_lt_iff_lt_mul (pow_pos hpr.pos _)).mpr
      rw [pow_succ] at hk
      exact hk.trans_le (Nat.mul_le_mul_left _ (hl.trans hu))
    have hind := ih (h.erase (by omega) q hm) (by omega) hk' ((Nat.div_le_self _ _).trans hlim)
    have hh : branch a b K q (f q) (extra fuel (j-1)) = false := by
      have h3 : geom q (f q)%3 ≠ 0 := by
        rw [geom_eq hpr]
        exact fun hq => h.not_three q hm (Nat.dvd_of_mod_eq_zero hq)
      simp only [branch,decide_eq_false (not_lt_of_ge hq),beq_eq_false_iff_ne.mpr h3,
        Bool.false_or,hind]
    rw [extra]
    apply Bool.and_eq_false_iff.mpr
    right
    apply scanExtra_false hpr hl (hu.trans hq) _ _ _ _ hl (by decide)
    have hcase : f q = 2 ∨ f q = 3 ∨ f q = 4 := by omega
    rcases hcase with hv | hv | hv <;> rw [hv] at hh <;> simp only [hh,Bool.false_and,Bool.and_false]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma cert2 : extra 3 6 403 450 6154 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma cert4 : extra 3 6 10153 11250 143 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma cert6 : extra 3 6 253903 281250 5 = true := by decide +kernel

lemma exclude (S : Finset ℕ) (f : ℕ → ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hf : ∀ p ∈ S, 0 < f p)
    (a b K e : ℕ) (he : e = 2 ∨ e = 22)
    (hcse : (a = 403 ∧ b = 450 ∧ K = 6154) ∨ (a = 10153 ∧ b = 11250 ∧ K = 143) ∨
      (a = 253903 ∧ b = 281250 ∧ K = 5))
    (hcap : b*(∏ p ∈ S, p^f p) < 2*10^21)
    (heq : a*(∏ p ∈ S, sigma 1 (p^f p)) = b*(∏ p ∈ S, p^f p)+e)
    (h3 : ¬ 3 ∣ a*(∏ p ∈ S, sigma 1 (p^f p))) (hk : (∏ p ∈ S, p^(f p-1)) ≤ K) : False := by
  have h : Full S f 6 a b e K := ⟨hc,hp,hf,by omega,he,hcap,heq,h3,hk⟩
  have ht := extra_false 3 h (by decide) (by omega) (by omega)
  have hh : extra 3 6 a b K = true := by
    rcases hcse with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact cert2
    · exact cert4
    · exact cert6
  exact Bool.noConfusion (hh.symm.trans ht)

end Excess22

private lemma coprime_base {p : ℕ} (hp : p.Prime) (hl : 11 ≤ p) (e : ℕ) :
    Nat.Coprime (3^2*5^e) p := by
  exact Nat.Coprime.mul_left
    (((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_left 2)
    (((Nat.coprime_primes Nat.prime_five hp).mpr (by omega)).pow_left e)

private lemma base_sum (b : ℕ) : sigma 1 (9*5^b) = 13 * ∑ i ∈ range (b+1), 5^i := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 9 5).pow_right b),
    show 9 = 3^2 by decide,sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow Nat.prime_five]
  rfl

private lemma bound {n : ℕ} (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hn : n < 10^21) (ho : Odd n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (b R K k : ℕ) (hR : 0 < R) (hK : 1 ≤ K)
    (hcmp : 2*(9*5^b)*R^8 ≤ (13 * ∑ i ∈ range (b+1), 5^i)*(R+1)^8)
    (hlim : 10^21 ≤ (9*5^b)*R^8*(K+1))
    (he : n = 9*5^b * (∏ p ∈ S, p) * k) : k ≤ K := by
  let d := 9*5^b
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hcop : Nat.Coprime d X := Nat.Coprime.prod_right
    (fun p hm => coprime_base (hp p hm).1 (hp p hm).2 b)
  have hsX : sigma 1 X = Y := by
    unfold X Y
    rw [isMultiplicative_sigma.map_prod_of_prime S (fun p hm => (hp p hm).1)]
    apply prod_congr rfl
    intro p hm
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) (hp p hm).1
  by_contra! hk
  have hd : d*X ∣ n := ⟨k,he⟩
  have hlt : d*X < n := by
    have hx := Nat.pos_of_dvd_of_pos hd ho.pos
    rw [he]
    exact lt_mul_of_one_lt_right hx (hK.trans_lt hk)
  have hs : sigma 1 (d*X) < 2*(d*X) := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
    exact Nat.add_lt_add_right (hdef _ (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)) _
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,hsX] at hs
  rw [← base_sum b] at hcmp
  have hx : X ≤ R^8 := by
    by_contra! h
    apply (not_lt_of_ge (hlim.trans _)) hn
    rw [he]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h.le) hk
  have hy : (R+1)^8 * X ≤ R^8 * Y :=
    lower_bound S 8 hc (fun p hm => (hp p hm).1.pos) R hR hx
  apply not_le_of_gt (Nat.mul_lt_mul_of_pos_left hs (pow_pos hR 8))
  calc
    R^8*(2*(d*X)) = 2*d*R^8*X := by ring
    _ ≤ sigma 1 d*(R+1)^8*X := Nat.mul_le_mul_right _ hcmp
    _ = sigma 1 d*((R+1)^8*X) := by ring
    _ ≤ sigma 1 d*(R^8*Y) := Nat.mul_le_mul_left _ hy
    _ = _ := by ring

private lemma capped {n : ℕ} (S : Finset ℕ) (hc : S.card = 8)
    (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) (hn : n < 10^21) (ho : Odd n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (b k : ℕ) (hb : 2 ≤ b) (he : n = 9*5^b * (∏ p ∈ S, p) * k)
    (h3 : ¬ 3 ∣ sigma 1 (9*5^b)) :
    (b = 2 ∧ k ≤ 6154) ∨ (b = 4 ∧ k ≤ 143) ∨ (b = 6 ∧ k ≤ 5) := by
  have hu : b < 8 := by
    by_contra! hh
    have heq : n = 9*5^6 * (∏ p ∈ S, p) * (5^(b-6)*k) := by
      rw [he]
      have hpow : 5^b = 5^6*5^(b-6) := by rw [← pow_add,Nat.add_sub_of_le (by omega : 6 ≤ b)]
      rw [hpow]
      ring
    have h := bound S hc hp hn ho hdef 6 77 5 _ (by decide) (by decide)
      (by decide) (by decide) heq
    have hpos := Nat.pos_of_dvd_of_pos (show k ∣ n by rw [he]; exact dvd_mul_left _ _) ho.pos
    have hl : 25 ≤ 5^(b-6)*k :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ b-6))
        (Nat.le_mul_of_pos_right _ hpos)
    omega
  rw [base_sum b] at h3
  have ht : ∀ i : Fin 8, 2 ≤ i.val → ¬ 3 ∣ 13*(∑ j ∈ range (i.val+1), 5^j) →
      i.val = 2 ∨ i.val = 4 ∨ i.val = 6 := by decide
  have hh : b = 2 ∨ b = 4 ∨ b = 6 := ht ⟨b,hu⟩ hb h3
  rcases hh with rfl | rfl | rfl
  · exact Or.inl ⟨rfl,bound S hc hp hn ho hdef 2 72 6154 k (by decide) (by decide)
      (by decide) (by decide) he⟩
  · exact Or.inr (Or.inl ⟨rfl,bound S hc hp hn ho hdef 4 77 143 k (by decide) (by decide)
      (by decide) (by decide) he⟩)
  · exact Or.inr (Or.inr ⟨rfl,bound S hc hp hn ho hdef 6 77 5 k (by decide) (by decide)
      (by decide) (by decide) he⟩)

set_option maxHeartbeats 1100000 in
lemma solve_all : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro n hn ho _ hdef h3 hcard _ _ h5 h7 _ _ hv3 h25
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
  let b := f 5
  have hb2 : 2 ≤ b := (Nat.prime_five.pow_dvd_iff_le_factorization hn0.ne').mp h25
  have heq : n = 9 * 5^b * X := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsub : (∏ p ∈ A, p^f p) = 9*5^b := by simp [A,hv3,b]
    rw [← prod_sdiff hA,hsub,mul_comm] at hprod
    exact hprod.symm
  have hcop : Nat.Coprime (9*5^b) X := Nat.Coprime.prod_right
    (fun p hm => (coprime_base (hp p hm).1 (hp p hm).2 b).pow_right _)
  let Z := ∏ p ∈ S, p
  let k := ∏ p ∈ S, p^(f p-1)
  have hk : X = Z*k := by
    unfold X Z k
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hm
    rw [← pow_succ',Nat.sub_add_cancel (hf p hm)]
  have hn' : n = 9*5^b * Z * k := by rw [heq,hk,mul_assoc (9*5^b)]
  let Y := ∏ p ∈ S, sigma 1 (p^f p)
  have hs : sigma 1 n = sigma 1 (9*5^b) * Y := by
    have hprod : sigma 1 X = Y :=
      isMultiplicative_sigma.map_prod (fun p => p^f p) S
        (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)
    rw [heq,isMultiplicative_sigma.map_mul_of_coprime hcop,hprod]
  have gap (e : ℕ) (he : e = 2 ∨ e = 22) (hgap : sigma 1 n = 2*n+e) : False := by
    have hsn : ¬ 3 ∣ sigma 1 n := by clear * - h3 hgap he; omega
    have hb3 : ¬ 3 ∣ sigma 1 (9*5^b) := by
      rw [hs] at hsn
      exact fun h => hsn (dvd_mul_of_dvd_left h _)
    have hh := capped S hc hp hn ho hdef b k hb2 hn' hb3
    have hcases : ∃ K, k ≤ K ∧
        ((sigma 1 (9*5^b) = 403 ∧ 2*(9*5^b) = 450 ∧ K = 6154) ∨
        (sigma 1 (9*5^b) = 10153 ∧ 2*(9*5^b) = 11250 ∧ K = 143) ∨
        (sigma 1 (9*5^b) = 253903 ∧ 2*(9*5^b) = 281250 ∧ K = 5)) := by
      rw [base_sum]
      rcases hh with ⟨h,hk⟩ | ⟨h,hk⟩ | ⟨h,hk⟩ <;> rw [h]
      · exact ⟨6154,hk,by decide⟩
      · exact ⟨143,hk,by decide⟩
      · exact ⟨5,hk,by decide⟩
    obtain ⟨K,hK,hcase⟩ := hcases
    apply Excess22.exclude S f hc hp hf _ _ K e he hcase _ _ _ hK
    · change 2*(9*5^b)*X < 2*10^21
      rw [mul_assoc,← heq]
      omega
    · change sigma 1 (9*5^b)*Y = 2*(9*5^b)*X+e
      rw [← hs,mul_assoc,← heq]
      exact hgap
    · change ¬ 3 ∣ sigma 1 (9*5^b)*Y
      rw [← hs]
      exact hsn
  exact ⟨gap 2 (Or.inl rfl),gap 22 (Or.inr rfl)⟩

end OMA.E470TwoThreesExcess

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R2.H2 := OMA.E470TwoThreesExcess.solve_all
