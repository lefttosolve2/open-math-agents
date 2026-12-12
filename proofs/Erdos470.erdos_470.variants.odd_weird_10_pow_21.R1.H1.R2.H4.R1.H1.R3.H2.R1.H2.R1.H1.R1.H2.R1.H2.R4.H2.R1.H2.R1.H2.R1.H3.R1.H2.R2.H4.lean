import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2
import Mathlib.Data.Nat.ModEq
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
# The remaining excess 30 for numbers divisible by 13

Remove 13 from X. With r primes remaining, maintain
a * σ(Y) = b * Y + 5 and b * Y < 10^21 / 3.
Geometric bounds on σ(Y)/Y limit the smallest possible prime.
The geometric mean of the remaining primes also has a lower bound:
use weighted AM-GM on (1 + 1/p), then Bernoulli's inequality.
Euclidean descent bounds both sides of the linear Diophantine equation.
The finite scan uses an overestimate of the possible primes.
All eliminated branches and all computations are checked by the kernel.
-/

namespace OMA.E470SingleThirteen
open Finset ArithmeticFunction
namespace Sieve

def cut : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, a, b, u, v =>
    if u == 0 || a == 0 then true
    else if a ≤ 5 then false
    else if v == 0 then true
    else if b ≤ 5 then false
    else if b < a then
      let c := a % b
      cut fuel c b u (c*u/b)
    else
      let c := b % a
      cut fuel a c ((c*v+5)/a) v

def test (a b : Nat) : Bool :=
  cut 42 a b ((333333333333333333334+5)/a) (333333333333333333334/b)

def sift (q : Nat) : Bool :=
  q != 29 && q%3 != 0 && q%5 != 0 && q%7 != 0 && q%11 != 0 && q%13 != 0 && q%17 != 0 &&
    (q==19 || q%19 != 0) && (q==23 || q%23 != 0) && (q==31 || q%31 != 0) &&
    (q==37 || q%37 != 0) && (q==41 || q%41 != 0) && (q==43 || q%43 != 0)

def floorBound (a b q : Nat) : Nat :=
  2 * (max q (a/(b-a+6)) / 2) + 1

def scan (r a b : Nat) (next : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, q =>
    if 333333333333333333334 ≤ b*q^r then true
    else if a*q^r ≤ b*(q-1)^r then true
    else if (!sift q || next q) then scan r a b next fuel (q+2)
    else false

def powers (r a b p : Nat) (next : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, u, v =>
    if 333333333333333333334 ≤ b*u*p^r then true
    else if next (a*v) (b*u) then powers r a b p next fuel (u*p) (v+u*p)
    else false

def block (r a b : Nat) : Bool :=
  decide (333333333333333333334 ≤ b*(r*a/(b-a+6))^r)

def check : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, _ => a != b+5
  | j+1, a, b, q =>
    let r := j+1
    if block r a b then true
    else if decide (j ≤ 2) && test a b then true
    else scan r a b (fun p => powers j a b p
      (fun c d => check j c d (p+2)) 18 p (1+p)) 55000 (floorBound a b q)

-- The equation a*x = b*y + e is preserved by Euclidean division.
-- A vanishing upper bound excludes all positive solutions.
private lemma cut_false {e : Nat} (he : 0 < e) (he7 : e ≤ 5) (fuel a b u v x y : Nat)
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

private lemma sift_true {q : Nat} (hp : q.Prime) (hq : 19 ≤ q) (hne : q ≠ 29) :
    sift q = true := by
  have h (d : Nat) (h1 : 1 < d) (h2 : d < 19) : q % d ≠ 0 := by
    intro hr
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hr) with h | h <;> omega
  have h' (d : ℕ) (hd : 1 < d) : q = d ∨ q % d ≠ 0 := by
    by_cases he : q % d = 0
    · have hg := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
      omega
    exact .inr he
  simp [sift,hne,h' 19 (by decide),h' 23 (by decide),h' 31 (by decide),h' 37 (by decide),
    h' 41 (by decide),h' 43 (by decide),h 3 (by decide) (by decide),h 5 (by decide) (by decide),
    h 7 (by decide) (by decide), h 11 (by decide) (by decide), h 13 (by decide) (by decide),
    h 17 (by decide) (by decide)]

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

private structure Valid (S : Finset ℕ) (f : ℕ → ℕ) (r a b : ℕ) : Prop where
  hc : S.card = r
  hp : ∀ p ∈ S, p.Prime ∧ 19 ≤ p ∧ p ≠ 29
  hf : ∀ p ∈ S, 0 < f p
  hb : 0 < b
  hcap : b*(∏ p ∈ S, p^(f p)) < 333333333333333333334
  heq : a*(∏ p ∈ S, sigma 1 (p^(f p))) = b*(∏ p ∈ S, p^(f p))+5

variable {S : Finset ℕ} {f : ℕ → ℕ} {r a b : ℕ}

private lemma first (h : Valid S f r a b) :
    a*(∏ p ∈ S, (p+1)) < (b+6)*(∏ p ∈ S, p) := by
  let X := ∏ p ∈ S, p^(f p)
  let Y := ∏ p ∈ S, sigma 1 (p^(f p))
  let U := ∏ p ∈ S, p
  let V := ∏ p ∈ S, (p+1)
  have hX : 0 < X := prod_pos (fun p hm => pow_pos (h.hp p hm).1.pos _)
  have hU : 0 < U := prod_pos (fun p hm => (h.hp p hm).1.pos)
  have hi : V*X ≤ Y*U := by
    unfold V X Y U
    rw [← prod_mul_distrib,← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro p hm
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (h.hf p hm).ne'
    rw [hi, sigma_one_apply_prime_pow (h.hp p hm).1,sum_range_succ,sum_range_succ]
    simp only [Nat.succ_eq_add_one, pow_succ]
    nlinarith only [Nat.zero_le ((∑ j ∈ range i, p^j)*p)]
  have he : a*Y = b*X + 5 := h.heq
  apply Nat.lt_of_mul_lt_mul_right (a:=X)
  calc
    a*V*X = a*(V*X) := mul_assoc _ _ _
    _ ≤ a*(Y*U) := Nat.mul_le_mul_left _ hi
    _ = (b*X+5)*U := by rw [← mul_assoc,he]
    _ < ((b+6)*X)*U := Nat.mul_lt_mul_of_pos_right (by rw [add_mul];omega) hU
    _ = (b+6)*U*X := by ring

private lemma lo (h : Valid S f r a b) {p : ℕ} (hp : p ∈ S) :
    a/(b-a+6) ≤ p := by
  let X := ∏ q ∈ S.erase p, q
  have hX : 0 < X := prod_pos (fun q hq => (h.hp q (mem_of_mem_erase hq)).1.pos)
  have hh := first h
  rw [← mul_prod_erase S (fun q => q+1) hp,← mul_prod_erase S (fun q => q) hp] at hh
  have hx : X ≤ ∏ q ∈ S.erase p, (q+1) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  have hg := lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.mul_le_mul_left (p+1) hx)) hh
  rw [← mul_assoc,← mul_assoc (b+6)] at hg
  have hd := Nat.lt_of_mul_lt_mul_right hg
  have htr := Nat.mul_le_mul_right p (show b ≤ a+(b-a) by omega)
  have hs : a ≤ p*(b-a+6) := by nlinarith only [hd,htr]
  exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hs)

private lemma cap (h : Valid S f r a b) (hr : 0 < r) :
    b * (r*a/(b-a+6))^r < 333333333333333333334 := by
  let R := r*a/(b-a+6)
  let X := ∏ p ∈ S, p
  let Y := ∏ p ∈ S, (p+1)
  have hx : 0 < X := prod_pos (fun p hp => (h.hp p hp).1.pos)
  apply lt_of_le_of_lt _ h.hcap
  apply Nat.mul_le_mul_left
  have small : X ≤ ∏ p ∈ S, p^f p :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => Nat.le_self_pow (h.hf p hp).ne' p)
  apply le_trans _ small
  change R^r ≤ X
  by_contra! hlt
  have hR : 0 < R := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_pow hr.ne'] at hlt
    omega
  have hlow : (R+1)^r * X ≤ R^r * Y :=
    lower_bound S r h.hc (fun p hp => (h.hp p hp).1.pos) R hR hlt.le
  have hc : (b+6)*R ≤ a*(R+r) := by
    have hdiv : R*(b-a+6) ≤ r*a := Nat.div_mul_le_self _ _
    have htr := Nat.mul_le_mul_right R (show b ≤ a+(b-a) by omega)
    nlinarith only [hdiv,htr]
  have hhi : (b+6) * R^r ≤ a * (R+1)^r := by
    apply Nat.le_of_mul_le_mul_left _ hR
    calc
      R * ((b+6)*R^r) = ((b+6)*R) * R^r := by ring
      _ ≤ a*(R+r) * R^r := Nat.mul_le_mul_right _ hc
      _ = a*((R+r)*R^r) := by ring
      _ ≤ a*(R*(R+1)^r) := Nat.mul_le_mul_left a (bern R r)
      _ = _ := by ring
  have hh : (b+6)*X ≤ a*Y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=r) hR)
    calc
      R^r * ((b+6)*X) = ((b+6)*R^r)*X := by ring
      _ ≤ a*(R+1)^r * X := Nat.mul_le_mul_right _ hhi
      _ = a*((R+1)^r * X) := by ring
      _ ≤ a*(R^r*Y) := Nat.mul_le_mul_left a hlow
      _ = _ := by ring
  exact (not_lt_of_ge hh) (first h)

private lemma test_false (h : Valid S f r a b) : test a b = false := by
  let x := ∏ q ∈ S, sigma 1 (q^f q)
  let y := ∏ q ∈ S, q^f q
  have heq : a*x = b*y+5 := h.heq
  have ha : 0 < a := Nat.pos_of_mul_pos_right (by rw [heq];omega : 0 < a*x)
  have hx : 0 < x := Nat.pos_of_mul_pos_left (by rw [heq];omega : 0 < a*x)
  have hcap : b*y < 333333333333333333334 := h.hcap
  exact cut_false (e:=5) (by decide) (by decide) _ _ _ _ _ x y hx
    ((Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm];omega))
    ((Nat.le_div_iff_mul_le h.hb).mpr (by rw [mul_comm];exact hcap.le)) heq

private lemma geometric (p q t : ℕ) (hq : 1 ≤ q) (hp : q ≤ p) :
    (q-1)*(∑ i ∈ range (t+1), p^i) ≤ q*p^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,mul_add]
    have hh := Nat.mul_le_mul_right (p^t) hp
    rw [← Nat.pow_succ'] at hh
    change q*p^t ≤ p^(t+1) at hh
    have he : q*p^(t+1) = (q-1)*p^(t+1)+p^(t+1) := by
      conv => lhs; lhs; rw [← Nat.sub_add_cancel hq]
      rw [add_mul,one_mul]
    rw [he,add_comm ((q-1)*p^(t+1)) (p^(t+1))]
    exact Nat.add_le_add_right (le_trans ih hh) _

private lemma cutoff (h : Valid S f r a b) {q : Nat} (hlo : ∀ p ∈ S, q ≤ p) (hq : 1 < q) :
    b*q^r < 333333333333333333334 ∧ b*(q-1)^r < a*q^r := by
  let X := ∏ p ∈ S, p^(f p)
  let Y := ∏ p ∈ S, sigma 1 (p^(f p))
  have hl : q^r ≤ X := by
    rw [← h.hc, ← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hm => (hlo p hm).trans (Nat.le_self_pow (h.hf p hm).ne' p))
  have hu : (q-1)^r * Y ≤ q^r * X := by
    rw [← h.hc, ← prod_const, ← prod_const]
    unfold X Y
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
    intro p hp
    rw [sigma_one_apply_prime_pow (h.hp p hp).1]
    exact geometric p q (f p) (by omega) (hlo p hp)
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) h.hcap, ?_⟩
  have ht : b*X < a*Y := h.heq ▸ Nat.lt_add_of_pos_right (by decide : 0 < 5)
  apply Nat.lt_of_mul_lt_mul_right (a:=X)
  calc
    b*(q-1)^r*X = (q-1)^r*(b*X) := by ring
    _ < (q-1)^r*(a*Y) := Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos (by omega))
    _ = a*((q-1)^r*Y) := by ring
    _ ≤ a*(q^r*X) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

private lemma scan_false (h : Valid S f r a b) (p : Nat) (hp : p ∈ S)
    (hmin : ∀ x ∈ S, p ≤ x) (next : Nat → Bool) (hn : next p = false)
    (fuel q : Nat) (hlo : 1 < q) (hq : q ≤ p) (hq' : q%2 = 1) :
    scan r a b next fuel q = false := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨h1,h2⟩ := cutoff h (fun x hx => hq.trans (hmin x hx)) hlo
    rw [scan, if_neg (not_le_of_gt h1), if_neg (not_le_of_gt h2)]
    obtain ⟨hpr,hp19,hne⟩ := h.hp p hp
    by_cases he : q = p
    · rw [he, sift_true hpr hp19 hne, hn];rfl
    obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
    split
    · exact ih _ (by omega) (by omega) (by omega)
    · rfl

private lemma powers_false (r a b p e : ℕ) (hp : p.Prime) (next : ℕ → ℕ → Bool)
    (hn : next (a*sigma 1 (p^e)) (b*p^e) = false)
    (hc : b*p^e*p^r < 333333333333333333334)
    (fuel t : ℕ) (ht : t ≤ e) :
    powers r a b p next fuel (p^t) (∑ i ∈ range (t+1), p^i) = false := by
  induction fuel generalizing t with
  | zero => rfl
  | succ fuel ih =>
    have hlim : b*p^t*p^r < 333333333333333333334 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hp.pos ht))) hc
    rw [powers, if_neg (not_le_of_gt hlim)]
    rcases ht.eq_or_lt with h|h
    · subst t
      rw [← sigma_one_apply_prime_pow hp,hn]
      rfl
    split
    · have hrec := ih (t+1) h
      rw [sum_range_succ, pow_succ p t] at hrec
      exact hrec
    · rfl

private lemma step (h : Valid S f (r+1) a b) (p : ℕ) (hp : p ∈ S) :
    Valid (S.erase p) f r (a*sigma 1 (p^f p)) (b*p^f p) := by
  refine ⟨?_,fun x h' => h.hp x (mem_of_mem_erase h'),fun x h' => h.hf x (mem_of_mem_erase h'),
    Nat.mul_pos h.hb (Nat.pow_pos (h.hp p hp).1.pos),?_,?_⟩
  · have hc := h.hc;have := card_erase_add_one hp;omega
  · rw [mul_assoc,mul_prod_erase S (fun x => x^f x) hp]
    exact h.hcap
  · rw [mul_assoc,mul_assoc b,mul_prod_erase S (fun x => x^f x) hp,
      mul_prod_erase S (fun x => sigma 1 (x^f x)) hp]
    exact h.heq

private lemma check_false (j : ℕ) (h : Valid S f j a b) (q : ℕ)
    (hq : 1 < q) (hlo : ∀ p ∈ S, q ≤ p) : check j a b q = false := by
  induction j generalizing a b q S with
  | zero =>
    have he := h.heq
    rw [card_eq_zero.mp h.hc,prod_empty,prod_empty,mul_one,mul_one] at he
    simp [check,he]
  | succ j ih =>
    have hc := cap h (by omega)
    have ht := test_false h
    have hs : S.Nonempty := card_pos.mp (h.hc.symm ▸ Nat.succ_pos _)
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    have hmin : ∀ x ∈ S, p ≤ x := fun x hm => S.min'_le x hm
    obtain ⟨hpr,hp19,hne⟩ := h.hp p hp
    obtain ⟨w,hw⟩ := hpr.odd_of_ne_two (by omega)
    have hx := step h p hp
    have hl : ∀ x ∈ S.erase p, p+2 ≤ x := by
      intro x hm
      obtain ⟨hn,hm'⟩ := mem_erase.mp hm
      obtain ⟨pr,low,_⟩ := h.hp x hm'
      obtain ⟨t,ht'⟩ := pr.odd_of_ne_two (by omega)
      have := hmin x hm'
      omega
    have he := powers_false j a b p (f p) hpr (fun c d => check j c d (p+2))
      (ih hx _ (by omega) hl)
      (cutoff hx (q:=p) (fun x hm => hmin x (mem_of_mem_erase hm)) (by omega)).1
      18 1 (h.hf p hp)
    rw [pow_one, sum_range_succ, sum_range_one, pow_one] at he
    have hlower := lo h hp
    have hu := hlo p hp
    have hs' := scan_false h p hp hmin
      (fun x => powers j a b x (fun c d => check j c d (x+2)) 18 x (1+x)) he
      55000 (floorBound a b q) (by unfold floorBound;omega) (by unfold floorBound;omega)
        (by unfold floorBound;omega)
    have hb : block (j+1) a b = false := decide_eq_false (not_le_of_gt hc)
    simp only [check, hb, ht, Bool.and_false, hs', Bool.false_eq_true, if_false]
private def a13 (v : ℕ) := 4*(∑ j ∈ range (v+1), 13^j)

private lemma normalize (X : ℕ) (hcap : 15*X < 10^21) (ho : Odd X)
    (hc : X.primeFactors.card = 8) (h3 : ¬ 3 ∣ X) (h5 : ¬ 5 ∣ X) (h7 : ¬ 7 ∣ X)
    (h11 : ¬ 11 ∣ X) (h17 : ¬ 17 ∣ X) (h29 : ¬ 29 ∣ X) (h13 : 13 ∣ X)
    (heq : 4*sigma 1 X = 5*X+5) :
    Valid (X.primeFactors.erase 13) X.factorization 7
      (a13 (X.factorization 13)) (5*13^(X.factorization 13)) := by
  let S := X.primeFactors.erase 13
  have hp : Nat.Prime 13 := by decide
  have hx := ho.pos.ne'
  have hm : 13 ∈ X.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h13,hx⟩
  have hX : 13^(X.factorization 13)*(∏ p ∈ S, p^(X.factorization p)) = X := by
    rw [mul_prod_erase X.primeFactors (fun p => p^(X.factorization p)) hm]
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hx
  refine ⟨?_,?_,?_,by positivity,?_,?_⟩
  · have := card_erase_add_one hm;omega
  · intro p h
    obtain ⟨hne,hmem⟩ := mem_erase.mp h
    obtain ⟨hpr,dv,_⟩ := Nat.mem_primeFactors.mp hmem
    refine ⟨hpr,?_,fun he => h29 (he ▸ dv)⟩
    by_contra! hl
    have tt : ∀ j : Fin 19, j.val.Prime → j.val = 2 ∨ j.val = 3 ∨ j.val = 5 ∨ j.val = 7 ∨
        j.val = 11 ∨ j.val = 13 ∨ j.val = 17 := by decide
    have tab := tt ⟨p,hl⟩ hpr
    simp only at tab
    have h2 := ho.not_two_dvd_nat
    rcases tab with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction
  · intro p h
    have hh := mem_of_mem_erase h
    exact (Nat.prime_of_mem_primeFactors hh).factorization_pos_of_dvd hx (Nat.dvd_of_mem_primeFactors hh)
  · rw [mul_assoc,hX];omega
  · have hs : sigma 1 X = ∏ p ∈ X.primeFactors, sigma 1 (p^(X.factorization p)) := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hx]
      refine prod_congr rfl ?_
      intro p hp
      rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
      simp only [mul_one]
    rw [← mul_prod_erase X.primeFactors (fun p => sigma 1 (p^(X.factorization p))) hm,
      sigma_one_apply_prime_pow hp] at hs
    rw [a13, mul_assoc,mul_assoc 5,hX,← hs]
    exact heq

private lemma exponent {X : ℕ} (hcap : 15*X < 10^21) (ho : Odd X) :
    X.factorization 13 < 18 := by
  have hd := ((show Nat.Prime 13 by decide).pow_dvd_iff_le_factorization ho.pos.ne').mpr
    (le_refl (X.factorization 13))
  by_contra! h
  have := (Nat.pow_le_pow_right (by decide : 0 < 13) h).trans (Nat.le_of_dvd ho.pos hd)
  omega

/- The splitting lemmas let the kernel check the largest initial
branches in independent pieces. No primality heuristic is assumed. -/
private def Closed (r a b q : ℕ) : Prop :=
  ∀ {S : Finset ℕ} {f : ℕ → ℕ}, Valid S f r a b → (∀ p ∈ S, q ≤ p) → False

private lemma closed {q : ℕ} (hq : 1 < q) (cert : check r a b q = true) :
    Closed r a b q := by
  intro S f h hl
  rw [check_false _ h q hq hl] at cert
  contradiction

private def Tail (r a b q t : ℕ) : Prop :=
  ∀ e : ℕ, t ≤ e → b*q^e*q^r < 333333333333333333334 →
    Closed r (a*(∑ j ∈ range (e+1), q^j)) (b*q^e) (q+1)

private lemma tails {q t : ℕ} (hq : Nat.Prime q)
    (cert : powers r a b q (fun c d => check r c d (q+1))
      18 (q^t) (∑ j ∈ range (t+1), q^j) = true) :
    Tail r a b q t := by
  intro e he hlim S f h hlo
  rw [← sigma_one_apply_prime_pow hq] at h
  have hn := check_false r h (q+1) (Nat.succ_lt_succ hq.pos) hlo
  have hh := powers_false r a b q e hq (fun c d => check r c d (q+1)) hn hlim 18 t he
  rw [hh] at cert
  contradiction

private lemma extendTail {q t c d : ℕ}
    (hv : a*(∑ j ∈ range (t+1), q^j) = c ∧ b*q^t = d)
    (first' : Closed r c d (q+1)) (later : Tail r a b q (t+1)) :
    Tail r a b q t := by
  intro e he lim
  rcases he.eq_or_lt with he|he
  · subst e
    rw [hv.1,hv.2]
    exact first'
  · exact later e he lim

private lemma consider {q m : ℕ} (hq : 1 < q)
    (jump : ∀ i : Fin m, q ≤ i.val → i.val.Prime → i.val ≠ 29 → i.val = q)
    (absent : Closed (r+1) a b m) (present : Tail r a b q 1) :
    Closed (r+1) a b q := by
  intro S f h hlo
  by_cases hm : q ∈ S
  · have hh := step h q hm
    have hrem : ∀ x ∈ S.erase q, q+1 ≤ x := by
      intro x hx
      exact lt_of_le_of_ne (hlo x (mem_of_mem_erase hx)) (mem_erase.mp hx).1.symm
    have lim := (cutoff hh (q:=q) (fun x hx => hlo x (mem_of_mem_erase hx)) hq).1
    rw [sigma_one_apply_prime_pow (h.hp q hm).1] at hh
    exact present _ (h.hf q hm) lim hh hrem
  · apply absent h
    intro p hp
    by_contra! hl
    have he : p = q := jump ⟨p,hl⟩ (hlo p hp) (h.hp p hp).1 (h.hp p hp).2.2
    exact hm (he ▸ hp)

private lemma larger {q m : ℕ}
    (jump : ∀ i : Fin m, q ≤ i.val → i.val.Prime → i.val ≠ 29 → False)
    (done : Closed r a b m) : Closed r a b q := by
  intro S f h hlo
  apply done h
  intro p hp
  by_contra! hl
  exact jump ⟨p,hl⟩ (hlo p hp) (h.hp p hp).1 (h.hp p hp).2.2

private lemma improved {q m : ℕ} (h : m ≤ a/(b-a+6))
    (done : Closed r a b m) : Closed r a b q :=
  fun v _ => done v fun _ hp => h.trans (lo v hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch1 : Closed 7 9520 10985 31 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch2 : Closed 6 228480 252655 37 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch3 : Tail 5 228480 252655 31 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch4 : Closed 6 228480 252655 31 :=
  consider (m:=37) (by decide) (by decide) branch2 branch3

private theorem branch5 : Closed 6 228480 252655 24 :=
  larger (m:=31) (by decide) branch4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch6 : Tail 6 9520 10985 23 2 :=
  tails (by decide) (by decide +kernel)

private theorem branch7 : Tail 6 9520 10985 23 1 :=
  extendTail (c:=228480) (d:=252655) (by decide +kernel) branch5 branch6

private theorem branch8 : Closed 7 9520 10985 23 :=
  consider (m:=31) (by decide) (by decide) branch1 branch7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch9 : Closed 6 190400 208715 41 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch10 : Tail 5 190400 208715 37 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch11 : Closed 6 190400 208715 37 :=
  consider (m:=41) (by decide) (by decide) branch9 branch10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch12 : Closed 5 6092800 6470165 32 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch13 : Tail 5 190400 208715 31 2 :=
  tails (by decide) (by decide +kernel)

private theorem branch14 : Tail 5 190400 208715 31 1 :=
  extendTail (c:=6092800) (d:=6470165) (by decide +kernel) branch12 branch13

private theorem branch15 : Closed 6 190400 208715 31 :=
  consider (m:=37) (by decide) (by decide) branch11 branch14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch16 : Closed 5 4569600 4800445 53 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch17 : Tail 4 4569600 4800445 47 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch18 : Closed 5 4569600 4800445 47 :=
  consider (m:=53) (by decide) (by decide) branch16 branch17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch19 : Tail 4 4569600 4800445 43 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch20 : Closed 5 4569600 4800445 43 :=
  consider (m:=47) (by decide) (by decide) branch18 branch19

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch21 : Tail 4 4569600 4800445 41 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch22 : Closed 5 4569600 4800445 41 :=
  consider (m:=43) (by decide) (by decide) branch20 branch21

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch23 : Tail 4 4569600 4800445 37 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch24 : Closed 5 4569600 4800445 37 :=
  consider (m:=41) (by decide) (by decide) branch22 branch23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch25 : Closed 4 146227200 148813795 71 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch26 : Tail 3 146227200 148813795 67 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch27 : Closed 4 146227200 148813795 67 :=
  consider (m:=71) (by decide) (by decide) branch25 branch26

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch28 : Tail 3 146227200 148813795 61 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch29 : Closed 4 146227200 148813795 61 :=
  consider (m:=67) (by decide) (by decide) branch27 branch28

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch30 : Tail 3 146227200 148813795 59 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch31 : Closed 4 146227200 148813795 59 :=
  consider (m:=61) (by decide) (by decide) branch29 branch30

private theorem branch32 : Closed 4 146227200 148813795 56 :=
  larger (m:=59) (by decide) branch31

private theorem branch33 : Closed 4 146227200 148813795 32 :=
  improved (m:=56) (by decide) branch32

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch34 : Tail 4 4569600 4800445 31 2 :=
  tails (by decide) (by decide +kernel)

private theorem branch35 : Tail 4 4569600 4800445 31 1 :=
  extendTail (c:=146227200) (d:=148813795) (by decide +kernel) branch33 branch34

private theorem branch36 : Closed 5 4569600 4800445 31 :=
  consider (m:=37) (by decide) (by decide) branch24 branch35

private theorem branch37 : Closed 5 4569600 4800445 24 :=
  larger (m:=31) (by decide) branch36

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch38 : Tail 5 190400 208715 23 2 :=
  tails (by decide) (by decide +kernel)

private theorem branch39 : Tail 5 190400 208715 23 1 :=
  extendTail (c:=4569600) (d:=4800445) (by decide +kernel) branch37 branch38

private theorem branch40 : Closed 6 190400 208715 23 :=
  consider (m:=31) (by decide) (by decide) branch15 branch39

private theorem branch41 : Closed 6 190400 208715 20 :=
  larger (m:=23) (by decide) branch40

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch42 : Closed 6 3627120 3965585 31 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch43 : Tail 5 3627120 3965585 23 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch44 : Closed 6 3627120 3965585 23 :=
  consider (m:=31) (by decide) (by decide) branch42 branch43

private theorem branch45 : Closed 6 3627120 3965585 20 :=
  larger (m:=23) (by decide) branch44

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch46 : Tail 6 9520 10985 19 3 :=
  tails (by decide) (by decide +kernel)

private theorem branch47 : Tail 6 9520 10985 19 2 :=
  extendTail (c:=3627120) (d:=3965585) (by decide +kernel) branch45 branch46

private theorem branch48 : Tail 6 9520 10985 19 1 :=
  extendTail (c:=190400) (d:=208715) (by decide +kernel) branch41 branch47

private theorem branch49 : Closed 7 9520 10985 19 :=
  consider (m:=23) (by decide) (by decide) branch8 branch48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch50 : Closed 7 123764 142805 31 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch51 : Closed 6 2970336 3284515 24 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch52 : Tail 6 123764 142805 23 2 :=
  tails (by decide) (by decide +kernel)

private theorem branch53 : Tail 6 123764 142805 23 1 :=
  extendTail (c:=2970336) (d:=3284515) (by decide +kernel) branch51 branch52

private theorem branch54 : Closed 7 123764 142805 23 :=
  consider (m:=31) (by decide) (by decide) branch50 branch53

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch55 : Closed 6 2475280 2713295 31 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch56 : Tail 5 2475280 2713295 23 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch57 : Closed 6 2475280 2713295 23 :=
  consider (m:=31) (by decide) (by decide) branch55 branch56

private theorem branch58 : Closed 6 2475280 2713295 20 :=
  larger (m:=23) (by decide) branch57

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch59 : Closed 6 47154084 51552605 20 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch60 : Tail 6 123764 142805 19 3 :=
  tails (by decide) (by decide +kernel)

private theorem branch61 : Tail 6 123764 142805 19 2 :=
  extendTail (c:=47154084) (d:=51552605) (by decide +kernel) branch59 branch60

private theorem branch62 : Tail 6 123764 142805 19 1 :=
  extendTail (c:=2475280) (d:=2713295) (by decide +kernel) branch58 branch61

private theorem branch63 : Closed 7 123764 142805 19 :=
  consider (m:=23) (by decide) (by decide) branch54 branch62

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch64 : Closed 7 1608936 1856465 23 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch65 : Closed 6 32178720 35272835 31 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch66 : Tail 5 32178720 35272835 23 1 :=
  tails (by decide) (by decide +kernel)

private theorem branch67 : Closed 6 32178720 35272835 23 :=
  consider (m:=31) (by decide) (by decide) branch65 branch66

private theorem branch68 : Closed 6 32178720 35272835 20 :=
  larger (m:=23) (by decide) branch67

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch69 : Tail 6 1608936 1856465 19 2 :=
  tails (by decide) (by decide +kernel)

private theorem branch70 : Tail 6 1608936 1856465 19 1 :=
  extendTail (c:=32178720) (d:=35272835) (by decide +kernel) branch68 branch69

private theorem branch71 : Closed 7 1608936 1856465 19 :=
  consider (m:=23) (by decide) (by decide) branch64 branch70

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch72 : Closed 7 20916172 24134045 19 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch73 : Closed 7 271910240 313742585 19 :=
  closed (by decide) (by decide +kernel)


set_option maxRecDepth 4096 in
private theorem atEight : ∀ j : Fin 10,
    check 7 (a13 (j.val+8)) (5*13^(j.val+8)) 19 = true := by decide +kernel

theorem solve :
  ∀ X : ℕ, 15*X < 10^21 → Odd X → X.primeFactors.card = 8 →
    ¬ 3 ∣ X → ¬ 5 ∣ X → ¬ 7 ∣ X → ¬ 11 ∣ X → ¬ 17 ∣ X → ¬ 29 ∣ X →
    13 ∣ X → 2197 ∣ X → 4*sigma 1 X ≠ 5*X+5
    := by
  intro X hcap ho hc h3 h5 h7 h11 h17 h29 h13 h2197 heq
  have h := normalize X hcap ho hc h3 h5 h7 h11 h17 h29 h13 heq
  have hl : 3 ≤ X.factorization 13 :=
    ((show Nat.Prime 13 by decide).pow_dvd_iff_le_factorization ho.pos.ne').mp h2197
  have hu := exponent hcap ho
  by_cases he3 : X.factorization 13 = 3
  · rw [he3,show a13 3 = 9520 by decide +kernel,show 5*13^3 = 10985 by decide] at h
    exact branch49 h (fun p hp => (h.hp p hp).2.1)
  by_cases he4 : X.factorization 13 = 4
  · rw [he4,show a13 4 = 123764 by decide +kernel,show 5*13^4 = 142805 by decide] at h
    exact branch63 h (fun p hp => (h.hp p hp).2.1)
  by_cases he5 : X.factorization 13 = 5
  · rw [he5,show a13 5 = 1608936 by decide +kernel,show 5*13^5 = 1856465 by decide] at h
    exact branch71 h (fun p hp => (h.hp p hp).2.1)
  by_cases he6 : X.factorization 13 = 6
  · rw [he6,show a13 6 = 20916172 by decide +kernel,show 5*13^6 = 24134045 by decide] at h
    exact branch72 h (fun p hp => (h.hp p hp).2.1)
  by_cases he7 : X.factorization 13 = 7
  · rw [he7,show a13 7 = 271910240 by decide +kernel,show 5*13^7 = 313742585 by decide] at h
    exact branch73 h (fun p hp => (h.hp p hp).2.1)
  have hf := check_false 7 h 19 (by decide) (fun p hp => (h.hp p hp).2.1)
  have ht := atEight ⟨X.factorization 13-8,by omega⟩
  dsimp only at ht
  rw [Nat.sub_add_cancel (by omega : 8 ≤ X.factorization 13)] at ht
  exact Bool.noConfusion (ht.symm.trans hf)

end Sieve
end OMA.E470SingleThirteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2.H4 :=
  OMA.E470SingleThirteen.Sieve.solve
