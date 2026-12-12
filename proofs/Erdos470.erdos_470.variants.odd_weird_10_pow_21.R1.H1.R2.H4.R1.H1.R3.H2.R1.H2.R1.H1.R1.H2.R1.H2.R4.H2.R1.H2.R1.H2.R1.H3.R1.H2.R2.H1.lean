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
namespace E470Pair

-- An inverse candidate suffices, as its congruence is checked independently.
private def inv (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b == 0 then u else inv m fuel b (a%b) v ((m+u-(a/b*v)%m)%m)

private def impossible (A B e L y : ℕ) : Bool :=
  let s := (B*y+e)/A-y-1
  let d := s^2-4*y
  y%2 != 1 || decide (s < 2*L) || decide (y+L^2 < L*s) ||
    decide (s^2 < 4*y) || (Nat.sqrt d)^2 != d

-- Try successive values of y = p*q in its required residue class.
private def walk (A B e C L m : ℕ) : ℕ → ℕ → Bool
  | 0, z => decide (C ≤ B*z)
  | fuel+1, z =>
    if C ≤ B*z then true
    else if impossible A B e L z then walk A B e C L m fuel (z+m)
    else false

def test (fuel A B e C L : ℕ) : Bool :=
  let g := Nat.gcd (4*A) B
  let m := 4*A/g
  let b := B/g
  let v := inv m 100 b m 1 0
  if e%g != 0 then true
  else if b*v%m == 1%m then
    walk A B e C L m fuel ((m-(v*(e/g))%m)%m)
  else false

private lemma discr {p q : ℕ} : Nat.sqrt ((p+q)^2-4*(p*q)) ^ 2 = (p+q)^2-4*(p*q) := by
  have aux (u v : ℕ) (hu : u ≤ v) : Nat.sqrt ((u+v)^2-4*(u*v)) ^ 2 = (u+v)^2-4*(u*v) := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [show (u+(u+w))^2 = w^2 + 4*(u*(u+w)) by ring,Nat.add_sub_cancel,Nat.sqrt_eq']
  rcases le_total p q with h | h
  · exact aux p q h
  rw [add_comm p q,mul_comm p q]
  exact aux q p h

variable {A B e C L p q : ℕ}

private lemma impossible_false (ha : 0 < A) (hp : Odd p) (hq : Odd q)
    (hl : L ≤ p) (hk : L ≤ q) (he : A*((p+1)*(q+1)) = B*(p*q)+e) :
    impossible A B e L (p*q) = false := by
  have hs : (B*(p*q)+e)/A-p*q-1 = p+q := by
    rw [← he,Nat.mul_div_cancel_left _ ha]
    rw [show (p+1)*(q+1) = p*q+(p+q+1) by ring,Nat.add_sub_cancel_left,Nat.add_sub_cancel]
  have ho : p*q%2 = 1 := by
    obtain ⟨i,hi⟩ := hp.mul hq
    omega
  have hb : L*(p+q) ≤ p*q+L^2 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    nlinarith only [Nat.zero_le (i*j)]
  have hc : 4*(p*q) ≤ (p+q)^2 := by
    have h (x y : ℕ) (hy : x ≤ y) : 4*(x*y) ≤ (x+y)^2 := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hy
      exact (Nat.le_add_right _ (z^2)).trans_eq (by ring)
    rcases le_total p q with ht | ht
    · exact h p q ht
    rw [mul_comm p q,add_comm p q]
    exact h q p ht
  simp [impossible,hs,ho,not_lt_of_ge hb,not_lt_of_ge hc,discr,
    show ¬ p+q < 2*L by omega]

private lemma residue {m b k v y : ℕ} (hm : 0 < m) (hi : b*v%m = 1%m)
    (hd : m ∣ b*y+k) : y%m = (m-(v*k)%m)%m := by
  have hi' : b*v ≡ 1 [MOD m] := hi
  have hh := (Nat.modEq_zero_iff_dvd.mpr hd).mul_left v
  rw [mul_add,show v*(b*y) = b*v*y by ring,mul_zero] at hh
  have h0 := ((hi'.mul_right y).add_right (v*k)).symm.trans hh
  rw [one_mul] at h0
  have hz : (m-(v*k)%m)+v*k ≡ 0 [MOD m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have hh' := Nat.mod_add_div (v*k) m
    have hu := Nat.mod_lt (v*k) hm
    exact ⟨v*k/m+1,by rw [mul_add,mul_one]; omega⟩
  exact Nat.ModEq.add_right_cancel' (v*k) (h0.trans hz.symm)

private lemma walk_false {m : ℕ} (hi : impossible A B e L (p*q) = false)
    (hc : B*(p*q) < C) (fuel z r : ℕ) (hy : p*q = z+m*r) :
    walk A B e C L m fuel z = false := by
  induction fuel generalizing z r with
  | zero =>
    have ht := Nat.mul_le_mul_left B (show z ≤ p*q by omega)
    exact decide_eq_false (not_le_of_gt (ht.trans_lt hc))
  | succ fuel ih =>
    have ht := Nat.mul_le_mul_left B (show z ≤ p*q by omega)
    rw [walk,if_neg (not_le_of_gt (ht.trans_lt hc))]
    cases r with
    | zero =>
      rw [mul_zero,add_zero] at hy
      rw [← hy,hi]
      rfl
    | succ r =>
      split
      · exact ih _ r (by rw [hy,mul_add,mul_one]; ring)
      · rfl

theorem test_false (fuel : ℕ) (ha : 0 < A) (hp : Odd p) (hq : Odd q)
    (hl : L ≤ p) (hk : L ≤ q) (hc : B*(p*q) < C)
    (he : A*((p+1)*(q+1)) = B*(p*q)+e) : test fuel A B e C L = false := by
  let g := Nat.gcd (4*A) B
  let m := 4*A/g
  let b := B/g
  let v := inv m 100 b m 1 0
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B (by omega : 0 < 4*A)
  have hgm : g*m = 4*A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g*b = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hm : 0 < m := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at hgm; omega
  have hd : 4*A ∣ B*(p*q)+e := by
    rw [← he,mul_comm 4]
    apply Nat.mul_dvd_mul_left
    have evenPlus (t : ℕ) (ht : Odd t) : 2 ∣ t+1 := by
      obtain ⟨k,hk⟩ := ht
      exact ⟨k+1,by omega⟩
    exact Nat.mul_dvd_mul (evenPlus p hp) (evenPlus q hq)
  have hge : g ∣ e := (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)).mp
    ((Nat.gcd_dvd_left _ _).trans hd)
  have hmod : m ∣ b*(p*q)+e/g := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [hgm,mul_add,← mul_assoc,hgb,Nat.mul_div_cancel' hge]
    exact hd
  unfold test
  dsimp only
  rw [if_neg (by simp [show e%(Nat.gcd (4*A) B) = 0 from Nat.mod_eq_zero_of_dvd hge])]
  split
  next h =>
    have hi : b*v%m = 1%m := beq_iff_eq.mp h
    have hz := residue hm hi hmod
    have hy := Nat.mod_add_div (p*q) m
    rw [hz] at hy
    exact walk_false (impossible_false ha hp hq hl hk he) hc _ _ _ hy.symm
  · rfl

end E470Pair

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

-- For a pair of primes of size at least L, b*L^3 excludes any
-- exponent larger than one. Check the possible products instead.
def canPair (r a b q : ℕ) : Bool :=
  if r = 2 ∧ 333333333333333333334 ≤ b*(max q (a/(b-a+6)))^3 then
    E470Pair.test 64 a b 5 333333333333333333334 (max q (a/(b-a+6)))
  else false

def check : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, _ => a != b+5
  | j+1, a, b, q =>
    let r := j+1
    if block r a b then true
    else if decide (j ≤ 2) && test a b then true
    else if canPair r a b q then true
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

private lemma pair_false (h : Valid S f 2 a b) (q : ℕ) (hlo : ∀ p ∈ S, q ≤ p)
    (hcube : 333333333333333333334 ≤ b*(max q (a/(b-a+6)))^3) :
    E470Pair.test 64 a b 5 333333333333333333334 (max q (a/(b-a+6))) = false := by
  obtain ⟨p,t,hpt,hs⟩ := Finset.card_eq_two.mp h.hc
  have hp : p ∈ S := hs ▸ (mem_insert_self p {t})
  have ht : t ∈ S := by rw [hs];simp
  let L := max q (a/(b-a+6))
  have lp : L ≤ p := max_le (hlo p hp) (lo h hp)
  have lt : L ≤ t := max_le (hlo t ht) (lo h ht)
  obtain ⟨pr,pl,_⟩ := h.hp p hp
  obtain ⟨tr,tl,_⟩ := h.hp t ht
  have cap' := h.hcap
  have eq' := h.heq
  rw [hs,prod_pair hpt] at cap'
  rw [hs,prod_pair hpt,prod_pair hpt] at eq'
  have bound : p^(f p)*t^(f t) < L^3 :=
    Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le cap' hcube)
  have fp : f p = 1 := by
    have := h.hf p hp
    by_contra! hne
    apply bound.not_ge
    rw [show L^3 = L^2*L by ring]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left lp 2).trans (Nat.pow_le_pow_right pr.pos (by omega)))
      (lt.trans (Nat.le_self_pow (h.hf t ht).ne' _))
  have ft : f t = 1 := by
    have := h.hf t ht
    by_contra! hne
    apply bound.not_ge
    rw [show L^3 = L*L^2 by ring]
    exact Nat.mul_le_mul
      (lp.trans (Nat.le_self_pow (h.hf p hp).ne' _))
      ((Nat.pow_le_pow_left lt 2).trans (Nat.pow_le_pow_right tr.pos (by omega)))
  rw [fp,ft,pow_one,pow_one] at cap'
  rw [fp,ft,sigma_one_apply_prime_pow pr,sigma_one_apply_prime_pow tr,
    sum_range_succ,sum_range_one,sum_range_succ,sum_range_one,pow_one,pow_one,
    pow_zero,pow_zero,add_comm 1 p,add_comm 1 t] at eq'
  have ha : 0 < a := Nat.pos_of_mul_pos_right (by rw [eq'];omega :
    0 < a*((p+1)*(t+1)))
  exact E470Pair.test_false _ ha (pr.odd_of_ne_two (by omega)) (tr.odd_of_ne_two (by omega))
    lp lt cap' eq'

private lemma canPair_false (h : Valid S f r a b) (q : ℕ) (hlo : ∀ p ∈ S, q ≤ p) :
    canPair r a b q = false := by
  unfold canPair
  split
  next hyp =>
    obtain ⟨he,hcube⟩ := hyp
    subst r
    exact pair_false h q hlo hcube
  · rfl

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
    simp only [check, hb, ht, canPair_false h q hlo, Bool.and_false, hs', Bool.false_eq_true, if_false]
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

private lemma odd_rem {p : ℕ} (hp : p.Prime) (hl : 19 ≤ p) : p%2 ≠ 0 := by
  intro he
  have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
  omega

private lemma consider {q m : ℕ} (hq : 1 < q)
    (jump : ∀ i : Fin (m-q), (q+i.val)%2 ≠ 0 → (q+i.val ≠ 841 ∧ sift (q+i.val) = true) → q+i.val = q)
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
    have low := hlo p hp
    have h' := jump ⟨p-q,by omega⟩
    dsimp only at h'
    rw [Nat.add_sub_of_le low] at h'
    have he : p = q := h' (odd_rem (h.hp p hp).1 (h.hp p hp).2.1)
      ⟨(fun he => (by norm_num : ¬ Nat.Prime 841) (he ▸ (h.hp p hp).1)),
       sift_true (h.hp p hp).1 (h.hp p hp).2.1 (h.hp p hp).2.2⟩
    exact hm (he ▸ hp)

private lemma larger {q m : ℕ}
    (jump : ∀ i : Fin (m-q), (q+i.val)%2 ≠ 0 → (q+i.val ≠ 841 ∧ sift (q+i.val) = true) → False)
    (done : Closed r a b m) : Closed r a b q := by
  intro S f h hlo
  apply done h
  intro p hp
  by_contra! hl
  have low := hlo p hp
  have h' := jump ⟨p-q,by omega⟩
  dsimp only at h'
  rw [Nat.add_sub_of_le low] at h'
  exact h' (odd_rem (h.hp p hp).1 (h.hp p hp).2.1)
      ⟨(fun he => (by norm_num : ¬ Nat.Prime 841) (he ▸ (h.hp p hp).1)),
       sift_true (h.hp p hp).1 (h.hp p hp).2.1 (h.hp p hp).2.2⟩

private lemma improved {q m : ℕ} (h : m ≤ a/(b-a+6))
    (done : Closed r a b m) : Closed r a b q :=
  fun v _ => done v fun _ hp => h.trans (lo v hp)


private lemma givenPrime {q : ℕ} (h : Valid S f (r+1) a b)
    (hq : 1 < q) (hm : q ∈ S) (hlo : ∀ p ∈ S, q ≤ p)
    (present : Tail r a b q 1) : False := by
  have hh := step h q hm
  have hrem : ∀ x ∈ S.erase q, q+1 ≤ x := by
    intro x hx
    exact lt_of_le_of_ne (hlo x (mem_of_mem_erase hx)) (mem_erase.mp hx).1.symm
  have lim := (cutoff hh (q:=q) (fun x hx => hlo x (mem_of_mem_erase hx)) hq).1
  rw [sigma_one_apply_prime_pow (h.hp q hm).1] at hh
  exact present _ (h.hf q hm) lim hh hrem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch1 : Closed 6 1120 1235 43 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch2 : Tail 5 1120 1235 41 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch3 : Closed 6 1120 1235 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch1 branch2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch4 : Tail 5 1120 1235 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch5 : Closed 6 1120 1235 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch3 branch4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch6 : Closed 5 35840 38285 47 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch7 : Tail 4 35840 38285 43 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch8 : Closed 5 35840 38285 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch6 branch7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch9 : Closed 4 1505280 1569685 47 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch10 : Tail 3 1505280 1569685 43 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch11 : Closed 4 1505280 1569685 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch9 branch10

private theorem branch12 : Closed 4 1505280 1569685 42 :=
  larger (m:=43) (by decide +kernel) branch11

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch13 : Tail 4 35840 38285 41 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch14 : Tail 4 35840 38285 41 1 :=
  extendTail (c:=1505280) (d:=1569685) (by decide +kernel) branch12 branch13

private theorem branch15 : Closed 5 35840 38285 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch8 branch14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch16 : Tail 4 35840 38285 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch17 : Closed 5 35840 38285 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch15 branch16

private theorem branch18 : Closed 5 35840 38285 32 :=
  larger (m:=37) (by decide +kernel) branch17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch19 : Closed 5 1112160 1186835 32 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch20 : Tail 5 1120 1235 31 3 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch21 : Tail 5 1120 1235 31 2 :=
  extendTail (c:=1112160) (d:=1186835) (by decide +kernel) branch19 branch20

private theorem branch22 : Tail 5 1120 1235 31 1 :=
  extendTail (c:=35840) (d:=38285) (by decide +kernel) branch18 branch21

private theorem branch23 : Closed 6 1120 1235 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch5 branch22

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch24 : Closed 5 26880 28405 61 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch25 : Tail 4 26880 28405 59 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch26 : Closed 5 26880 28405 59 :=
  consider (m:=61) (by decide) (by decide +kernel) branch24 branch25

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch27 : Closed 4 1451520 1505465 61 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch28 : Tail 3 1451520 1505465 59 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch29 : Closed 4 1451520 1505465 59 :=
  consider (m:=61) (by decide) (by decide +kernel) branch27 branch28

private theorem branch30 : Closed 4 1451520 1505465 54 :=
  larger (m:=59) (by decide +kernel) branch29

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch31 : Tail 4 26880 28405 53 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch32 : Tail 4 26880 28405 53 1 :=
  extendTail (c:=1451520) (d:=1505465) (by decide +kernel) branch30 branch31

private theorem branch33 : Closed 5 26880 28405 53 :=
  consider (m:=59) (by decide) (by decide +kernel) branch26 branch32

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch34 : Closed 4 1290240 1335035 67 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch35 : Tail 3 1290240 1335035 61 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch36 : Closed 4 1290240 1335035 61 :=
  consider (m:=67) (by decide) (by decide +kernel) branch34 branch35

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch37 : Tail 3 1290240 1335035 59 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch38 : Closed 4 1290240 1335035 59 :=
  consider (m:=61) (by decide) (by decide +kernel) branch36 branch37

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch39 : Tail 3 1290240 1335035 53 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch40 : Closed 4 1290240 1335035 53 :=
  consider (m:=59) (by decide) (by decide +kernel) branch38 branch39

private theorem branch41 : Closed 4 1290240 1335035 48 :=
  larger (m:=53) (by decide +kernel) branch40

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch42 : Tail 4 26880 28405 47 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch43 : Tail 4 26880 28405 47 1 :=
  extendTail (c:=1290240) (d:=1335035) (by decide +kernel) branch41 branch42

private theorem branch44 : Closed 5 26880 28405 47 :=
  consider (m:=53) (by decide) (by decide +kernel) branch33 branch43

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch45 : Closed 4 1182720 1221415 71 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch46 : Tail 3 1182720 1221415 67 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch47 : Closed 4 1182720 1221415 67 :=
  consider (m:=71) (by decide) (by decide +kernel) branch45 branch46

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch48 : Tail 3 1182720 1221415 61 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch49 : Closed 4 1182720 1221415 61 :=
  consider (m:=67) (by decide) (by decide +kernel) branch47 branch48

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch50 : Tail 3 1182720 1221415 59 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch51 : Closed 4 1182720 1221415 59 :=
  consider (m:=61) (by decide) (by decide +kernel) branch49 branch50

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch52 : Tail 3 1182720 1221415 53 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch53 : Closed 4 1182720 1221415 53 :=
  consider (m:=59) (by decide) (by decide +kernel) branch51 branch52

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch54 : Closed 3 56770560 57406505 48 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch55 : Tail 3 1182720 1221415 47 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch56 : Tail 3 1182720 1221415 47 1 :=
  extendTail (c:=56770560) (d:=57406505) (by decide +kernel) branch54 branch55

private theorem branch57 : Closed 4 1182720 1221415 47 :=
  consider (m:=53) (by decide) (by decide +kernel) branch53 branch56

private theorem branch58 : Closed 4 1182720 1221415 44 :=
  larger (m:=47) (by decide +kernel) branch57

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch59 : Tail 4 26880 28405 43 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch60 : Tail 4 26880 28405 43 1 :=
  extendTail (c:=1182720) (d:=1221415) (by decide +kernel) branch58 branch59

private theorem branch61 : Closed 5 26880 28405 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch44 branch60

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch62 : Closed 4 1128960 1164605 73 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch63 : Tail 3 1128960 1164605 71 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch64 : Closed 4 1128960 1164605 71 :=
  consider (m:=73) (by decide) (by decide +kernel) branch62 branch63

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch65 : Tail 3 1128960 1164605 67 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch66 : Closed 4 1128960 1164605 67 :=
  consider (m:=71) (by decide) (by decide +kernel) branch64 branch65

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch67 : Tail 3 1128960 1164605 61 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch68 : Closed 4 1128960 1164605 61 :=
  consider (m:=67) (by decide) (by decide +kernel) branch66 branch67

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch69 : Closed 3 67737600 68711695 73 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch70 : Tail 2 67737600 68711695 71 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch71 : Closed 3 67737600 68711695 71 :=
  consider (m:=73) (by decide) (by decide +kernel) branch69 branch70

private theorem branch72 : Closed 3 67737600 68711695 69 :=
  larger (m:=71) (by decide +kernel) branch71

private theorem branch73 : Closed 3 67737600 68711695 60 :=
  improved (m:=69) (by decide) branch72

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch74 : Tail 3 1128960 1164605 59 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch75 : Tail 3 1128960 1164605 59 1 :=
  extendTail (c:=67737600) (d:=68711695) (by decide +kernel) branch73 branch74

private theorem branch76 : Closed 4 1128960 1164605 59 :=
  consider (m:=61) (by decide) (by decide +kernel) branch68 branch75

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch77 : Closed 3 60963840 61724065 89 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch78 : Tail 2 60963840 61724065 83 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch79 : Closed 3 60963840 61724065 83 :=
  consider (m:=89) (by decide) (by decide +kernel) branch77 branch78

private theorem branch80 : Closed 3 60963840 61724065 80 :=
  larger (m:=83) (by decide +kernel) branch79

private theorem branch81 : Closed 3 60963840 61724065 54 :=
  improved (m:=80) (by decide) branch80

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch82 : Tail 3 1128960 1164605 53 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch83 : Tail 3 1128960 1164605 53 1 :=
  extendTail (c:=60963840) (d:=61724065) (by decide +kernel) branch81 branch82

private theorem branch84 : Closed 4 1128960 1164605 53 :=
  consider (m:=59) (by decide) (by decide +kernel) branch76 branch83

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch85 : Closed 3 54190080 54736435 109 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch86 : Tail 2 54190080 54736435 107 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch87 : Closed 3 54190080 54736435 107 :=
  consider (m:=109) (by decide) (by decide +kernel) branch85 branch86

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch88 : Tail 2 54190080 54736435 103 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch89 : Closed 3 54190080 54736435 103 :=
  consider (m:=107) (by decide) (by decide +kernel) branch87 branch88

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch90 : Tail 2 54190080 54736435 101 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch91 : Closed 3 54190080 54736435 101 :=
  consider (m:=103) (by decide) (by decide +kernel) branch89 branch90

private theorem branch92 : Closed 3 54190080 54736435 99 :=
  larger (m:=101) (by decide +kernel) branch91

private theorem branch93 : Closed 3 54190080 54736435 48 :=
  improved (m:=99) (by decide) branch92

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch94 : Tail 3 1128960 1164605 47 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch95 : Tail 3 1128960 1164605 47 1 :=
  extendTail (c:=54190080) (d:=54736435) (by decide +kernel) branch93 branch94

private theorem branch96 : Closed 4 1128960 1164605 47 :=
  consider (m:=53) (by decide) (by decide +kernel) branch84 branch95

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch97 : Closed 3 49674240 50078015 163 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch98 : Tail 2 49674240 50078015 157 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch99 : Closed 3 49674240 50078015 157 :=
  consider (m:=163) (by decide) (by decide +kernel) branch97 branch98

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch100 : Tail 2 49674240 50078015 151 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch101 : Closed 3 49674240 50078015 151 :=
  consider (m:=157) (by decide) (by decide +kernel) branch99 branch100

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch102 : Tail 2 49674240 50078015 149 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch103 : Closed 3 49674240 50078015 149 :=
  consider (m:=151) (by decide) (by decide +kernel) branch101 branch102

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch104 : Tail 2 49674240 50078015 139 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch105 : Closed 3 49674240 50078015 139 :=
  consider (m:=149) (by decide) (by decide +kernel) branch103 branch104

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch106 : Tail 2 49674240 50078015 137 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch107 : Closed 3 49674240 50078015 137 :=
  consider (m:=139) (by decide) (by decide +kernel) branch105 branch106

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch108 : Tail 2 49674240 50078015 131 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch109 : Closed 3 49674240 50078015 131 :=
  consider (m:=137) (by decide) (by decide +kernel) branch107 branch108

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch110 : Tail 2 49674240 50078015 127 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch111 : Closed 3 49674240 50078015 127 :=
  consider (m:=131) (by decide) (by decide +kernel) branch109 branch110

private theorem branch112 : Closed 3 49674240 50078015 123 :=
  larger (m:=127) (by decide +kernel) branch111

private theorem branch113 : Closed 3 49674240 50078015 44 :=
  improved (m:=123) (by decide) branch112

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch114 : Tail 3 1128960 1164605 43 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch115 : Tail 3 1128960 1164605 43 1 :=
  extendTail (c:=49674240) (d:=50078015) (by decide +kernel) branch113 branch114

private theorem branch116 : Closed 4 1128960 1164605 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch96 branch115

private theorem branch117 : Closed 4 1128960 1164605 42 :=
  larger (m:=43) (by decide +kernel) branch116

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch118 : Tail 4 26880 28405 41 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch119 : Tail 4 26880 28405 41 1 :=
  extendTail (c:=1128960) (d:=1164605) (by decide +kernel) branch117 branch118

private theorem branch120 : Closed 5 26880 28405 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch61 branch119

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch121 : Tail 4 26880 28405 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch122 : Closed 5 26880 28405 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch120 branch121

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch123 : Closed 4 860160 880555 103 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch124 : Tail 3 860160 880555 101 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch125 : Closed 4 860160 880555 101 :=
  consider (m:=103) (by decide) (by decide +kernel) branch123 branch124

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch126 : Tail 3 860160 880555 97 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch127 : Closed 4 860160 880555 97 :=
  consider (m:=101) (by decide) (by decide +kernel) branch125 branch126

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch128 : Tail 3 860160 880555 89 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch129 : Closed 4 860160 880555 89 :=
  consider (m:=97) (by decide) (by decide +kernel) branch127 branch128

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch130 : Closed 3 72253440 73086065 97 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch131 : Tail 2 72253440 73086065 89 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch132 : Closed 3 72253440 73086065 89 :=
  consider (m:=97) (by decide) (by decide +kernel) branch130 branch131

private theorem branch133 : Closed 3 72253440 73086065 86 :=
  larger (m:=89) (by decide +kernel) branch132

private theorem branch134 : Closed 3 72253440 73086065 84 :=
  improved (m:=86) (by decide) branch133

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch135 : Tail 3 860160 880555 83 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch136 : Tail 3 860160 880555 83 1 :=
  extendTail (c:=72253440) (d:=73086065) (by decide +kernel) branch134 branch135

private theorem branch137 : Closed 4 860160 880555 83 :=
  consider (m:=89) (by decide) (by decide +kernel) branch129 branch136

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch138 : Closed 3 68812800 69563845 101 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch139 : Tail 2 68812800 69563845 97 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch140 : Closed 3 68812800 69563845 97 :=
  consider (m:=101) (by decide) (by decide +kernel) branch138 branch139

private theorem branch141 : Closed 3 68812800 69563845 91 :=
  larger (m:=97) (by decide +kernel) branch140

private theorem branch142 : Closed 3 68812800 69563845 80 :=
  improved (m:=91) (by decide) branch141

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch143 : Tail 3 860160 880555 79 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch144 : Tail 3 860160 880555 79 1 :=
  extendTail (c:=68812800) (d:=69563845) (by decide +kernel) branch142 branch143

private theorem branch145 : Closed 4 860160 880555 79 :=
  consider (m:=83) (by decide) (by decide +kernel) branch137 branch144

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch146 : Closed 3 63651840 64280515 113 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch147 : Tail 2 63651840 64280515 109 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch148 : Closed 3 63651840 64280515 109 :=
  consider (m:=113) (by decide) (by decide +kernel) branch146 branch147

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch149 : Tail 2 63651840 64280515 107 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch150 : Closed 3 63651840 64280515 107 :=
  consider (m:=109) (by decide) (by decide +kernel) branch148 branch149

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch151 : Tail 2 63651840 64280515 103 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch152 : Closed 3 63651840 64280515 103 :=
  consider (m:=107) (by decide) (by decide +kernel) branch150 branch151

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch153 : Tail 2 63651840 64280515 101 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch154 : Closed 3 63651840 64280515 101 :=
  consider (m:=103) (by decide) (by decide +kernel) branch152 branch153

private theorem branch155 : Closed 3 63651840 64280515 74 :=
  improved (m:=101) (by decide) branch154

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch156 : Tail 3 860160 880555 73 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch157 : Tail 3 860160 880555 73 1 :=
  extendTail (c:=63651840) (d:=64280515) (by decide +kernel) branch155 branch156

private theorem branch158 : Closed 4 860160 880555 73 :=
  consider (m:=79) (by decide) (by decide +kernel) branch145 branch157

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch159 : Closed 3 61931520 62519405 113 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch160 : Tail 2 61931520 62519405 109 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch161 : Closed 3 61931520 62519405 109 :=
  consider (m:=113) (by decide) (by decide +kernel) branch159 branch160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch162 : Tail 2 61931520 62519405 107 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch163 : Closed 3 61931520 62519405 107 :=
  consider (m:=109) (by decide) (by decide +kernel) branch161 branch162

private theorem branch164 : Closed 3 61931520 62519405 105 :=
  larger (m:=107) (by decide +kernel) branch163

private theorem branch165 : Closed 3 61931520 62519405 72 :=
  improved (m:=105) (by decide) branch164

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch166 : Tail 3 860160 880555 71 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch167 : Tail 3 860160 880555 71 1 :=
  extendTail (c:=61931520) (d:=62519405) (by decide +kernel) branch165 branch166

private theorem branch168 : Closed 4 860160 880555 71 :=
  consider (m:=73) (by decide) (by decide +kernel) branch158 branch167

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch169 : Closed 3 58490880 58997185 149 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch170 : Tail 2 58490880 58997185 139 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch171 : Closed 3 58490880 58997185 139 :=
  consider (m:=149) (by decide) (by decide +kernel) branch169 branch170

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch172 : Tail 2 58490880 58997185 137 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch173 : Closed 3 58490880 58997185 137 :=
  consider (m:=139) (by decide) (by decide +kernel) branch171 branch172

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch174 : Tail 2 58490880 58997185 131 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch175 : Closed 3 58490880 58997185 131 :=
  consider (m:=137) (by decide) (by decide +kernel) branch173 branch174

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch176 : Tail 2 58490880 58997185 127 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch177 : Closed 3 58490880 58997185 127 :=
  consider (m:=131) (by decide) (by decide +kernel) branch175 branch176

private theorem branch178 : Closed 3 58490880 58997185 115 :=
  larger (m:=127) (by decide +kernel) branch177

private theorem branch179 : Closed 3 58490880 58997185 68 :=
  improved (m:=115) (by decide) branch178

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch180 : Tail 3 860160 880555 67 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch181 : Tail 3 860160 880555 67 1 :=
  extendTail (c:=58490880) (d:=58997185) (by decide +kernel) branch179 branch180

private theorem branch182 : Closed 4 860160 880555 67 :=
  consider (m:=71) (by decide) (by decide +kernel) branch168 branch181

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch183 : Tail 3 860160 880555 61 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch184 : Closed 4 860160 880555 61 :=
  consider (m:=67) (by decide) (by decide +kernel) branch182 branch183

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch185 : Closed 3 51609600 51952745 241 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch186 : Tail 2 51609600 51952745 239 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch187 : Closed 3 51609600 51952745 239 :=
  consider (m:=241) (by decide) (by decide +kernel) branch185 branch186

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch188 : Tail 2 51609600 51952745 233 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch189 : Closed 3 51609600 51952745 233 :=
  consider (m:=239) (by decide) (by decide +kernel) branch187 branch188

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch190 : Tail 2 51609600 51952745 229 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch191 : Closed 3 51609600 51952745 229 :=
  consider (m:=233) (by decide) (by decide +kernel) branch189 branch190

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch192 : Tail 2 51609600 51952745 227 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch193 : Closed 3 51609600 51952745 227 :=
  consider (m:=229) (by decide) (by decide +kernel) branch191 branch192

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch194 : Tail 2 51609600 51952745 223 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch195 : Closed 3 51609600 51952745 223 :=
  consider (m:=227) (by decide) (by decide +kernel) branch193 branch194

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch196 : Tail 2 51609600 51952745 211 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch197 : Closed 3 51609600 51952745 211 :=
  consider (m:=223) (by decide) (by decide +kernel) branch195 branch196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch198 : Tail 2 51609600 51952745 199 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch199 : Closed 3 51609600 51952745 199 :=
  consider (m:=211) (by decide) (by decide +kernel) branch197 branch198

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch200 : Tail 2 51609600 51952745 197 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch201 : Closed 3 51609600 51952745 197 :=
  consider (m:=199) (by decide) (by decide +kernel) branch199 branch200

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch202 : Tail 2 51609600 51952745 193 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch203 : Closed 3 51609600 51952745 193 :=
  consider (m:=197) (by decide) (by decide +kernel) branch201 branch202

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch204 : Tail 2 51609600 51952745 191 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch205 : Closed 3 51609600 51952745 191 :=
  consider (m:=193) (by decide) (by decide +kernel) branch203 branch204

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch206 : Tail 2 51609600 51952745 181 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch207 : Closed 3 51609600 51952745 181 :=
  consider (m:=191) (by decide) (by decide +kernel) branch205 branch206

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch208 : Tail 2 51609600 51952745 179 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch209 : Closed 3 51609600 51952745 179 :=
  consider (m:=181) (by decide) (by decide +kernel) branch207 branch208

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch210 : Tail 2 51609600 51952745 173 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch211 : Closed 3 51609600 51952745 173 :=
  consider (m:=179) (by decide) (by decide +kernel) branch209 branch210

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch212 : Tail 2 51609600 51952745 167 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch213 : Closed 3 51609600 51952745 167 :=
  consider (m:=173) (by decide) (by decide +kernel) branch211 branch212

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch214 : Tail 2 51609600 51952745 163 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch215 : Closed 3 51609600 51952745 163 :=
  consider (m:=167) (by decide) (by decide +kernel) branch213 branch214

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch216 : Tail 2 51609600 51952745 157 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch217 : Closed 3 51609600 51952745 157 :=
  consider (m:=163) (by decide) (by decide +kernel) branch215 branch216

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch218 : Tail 2 51609600 51952745 151 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch219 : Closed 3 51609600 51952745 151 :=
  consider (m:=157) (by decide) (by decide +kernel) branch217 branch218

private theorem branch220 : Closed 3 51609600 51952745 150 :=
  larger (m:=151) (by decide +kernel) branch219

private theorem branch221 : Closed 3 51609600 51952745 60 :=
  improved (m:=150) (by decide) branch220

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch222 : Tail 3 860160 880555 59 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch223 : Tail 3 860160 880555 59 1 :=
  extendTail (c:=51609600) (d:=51952745) (by decide +kernel) branch221 branch222

private theorem branch224 : Closed 4 860160 880555 59 :=
  consider (m:=61) (by decide) (by decide +kernel) branch184 branch223

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch225 : Closed 3 46448640 46669415 419 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch226 : Tail 2 46448640 46669415 409 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch227 : Closed 3 46448640 46669415 409 :=
  consider (m:=419) (by decide) (by decide +kernel) branch225 branch226

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch228 : Tail 2 46448640 46669415 401 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch229 : Closed 3 46448640 46669415 401 :=
  consider (m:=409) (by decide) (by decide +kernel) branch227 branch228

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch230 : Tail 2 46448640 46669415 397 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch231 : Closed 3 46448640 46669415 397 :=
  consider (m:=401) (by decide) (by decide +kernel) branch229 branch230

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch232 : Tail 2 46448640 46669415 389 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch233 : Closed 3 46448640 46669415 389 :=
  consider (m:=397) (by decide) (by decide +kernel) branch231 branch232

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch234 : Tail 2 46448640 46669415 383 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch235 : Closed 3 46448640 46669415 383 :=
  consider (m:=389) (by decide) (by decide +kernel) branch233 branch234

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch236 : Tail 2 46448640 46669415 379 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch237 : Closed 3 46448640 46669415 379 :=
  consider (m:=383) (by decide) (by decide +kernel) branch235 branch236

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch238 : Tail 2 46448640 46669415 373 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch239 : Closed 3 46448640 46669415 373 :=
  consider (m:=379) (by decide) (by decide +kernel) branch237 branch238

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch240 : Tail 2 46448640 46669415 367 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch241 : Closed 3 46448640 46669415 367 :=
  consider (m:=373) (by decide) (by decide +kernel) branch239 branch240

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch242 : Tail 2 46448640 46669415 359 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch243 : Closed 3 46448640 46669415 359 :=
  consider (m:=367) (by decide) (by decide +kernel) branch241 branch242

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch244 : Tail 2 46448640 46669415 353 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch245 : Closed 3 46448640 46669415 353 :=
  consider (m:=359) (by decide) (by decide +kernel) branch243 branch244

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch246 : Tail 2 46448640 46669415 349 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch247 : Closed 3 46448640 46669415 349 :=
  consider (m:=353) (by decide) (by decide +kernel) branch245 branch246

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch248 : Tail 2 46448640 46669415 347 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch249 : Closed 3 46448640 46669415 347 :=
  consider (m:=349) (by decide) (by decide +kernel) branch247 branch248

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch250 : Tail 2 46448640 46669415 337 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch251 : Closed 3 46448640 46669415 337 :=
  consider (m:=347) (by decide) (by decide +kernel) branch249 branch250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch252 : Tail 2 46448640 46669415 331 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch253 : Closed 3 46448640 46669415 331 :=
  consider (m:=337) (by decide) (by decide +kernel) branch251 branch252

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch254 : Tail 2 46448640 46669415 317 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch255 : Closed 3 46448640 46669415 317 :=
  consider (m:=331) (by decide) (by decide +kernel) branch253 branch254

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch256 : Tail 2 46448640 46669415 313 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch257 : Closed 3 46448640 46669415 313 :=
  consider (m:=317) (by decide) (by decide +kernel) branch255 branch256

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch258 : Tail 2 46448640 46669415 311 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch259 : Closed 3 46448640 46669415 311 :=
  consider (m:=313) (by decide) (by decide +kernel) branch257 branch258

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch260 : Tail 2 46448640 46669415 307 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch261 : Closed 3 46448640 46669415 307 :=
  consider (m:=311) (by decide) (by decide +kernel) branch259 branch260

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch262 : Tail 2 46448640 46669415 293 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch263 : Closed 3 46448640 46669415 293 :=
  consider (m:=307) (by decide) (by decide +kernel) branch261 branch262

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch264 : Tail 2 46448640 46669415 283 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch265 : Closed 3 46448640 46669415 283 :=
  consider (m:=293) (by decide) (by decide +kernel) branch263 branch264

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch266 : Tail 2 46448640 46669415 281 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch267 : Closed 3 46448640 46669415 281 :=
  consider (m:=283) (by decide) (by decide +kernel) branch265 branch266

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch268 : Tail 2 46448640 46669415 277 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch269 : Closed 3 46448640 46669415 277 :=
  consider (m:=281) (by decide) (by decide +kernel) branch267 branch268

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch270 : Tail 2 46448640 46669415 271 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch271 : Closed 3 46448640 46669415 271 :=
  consider (m:=277) (by decide) (by decide +kernel) branch269 branch270

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch272 : Tail 2 46448640 46669415 269 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch273 : Closed 3 46448640 46669415 269 :=
  consider (m:=271) (by decide) (by decide +kernel) branch271 branch272

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch274 : Tail 2 46448640 46669415 263 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch275 : Closed 3 46448640 46669415 263 :=
  consider (m:=269) (by decide) (by decide +kernel) branch273 branch274

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch276 : Tail 2 46448640 46669415 257 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch277 : Closed 3 46448640 46669415 257 :=
  consider (m:=263) (by decide) (by decide +kernel) branch275 branch276

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch278 : Tail 2 46448640 46669415 251 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch279 : Closed 3 46448640 46669415 251 :=
  consider (m:=257) (by decide) (by decide +kernel) branch277 branch278

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch280 : Tail 2 46448640 46669415 241 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch281 : Closed 3 46448640 46669415 241 :=
  consider (m:=251) (by decide) (by decide +kernel) branch279 branch280

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch282 : Tail 2 46448640 46669415 239 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch283 : Closed 3 46448640 46669415 239 :=
  consider (m:=241) (by decide) (by decide +kernel) branch281 branch282

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch284 : Tail 2 46448640 46669415 233 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch285 : Closed 3 46448640 46669415 233 :=
  consider (m:=239) (by decide) (by decide +kernel) branch283 branch284

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch286 : Tail 2 46448640 46669415 229 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch287 : Closed 3 46448640 46669415 229 :=
  consider (m:=233) (by decide) (by decide +kernel) branch285 branch286

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch288 : Tail 2 46448640 46669415 227 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch289 : Closed 3 46448640 46669415 227 :=
  consider (m:=229) (by decide) (by decide +kernel) branch287 branch288

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch290 : Tail 2 46448640 46669415 223 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch291 : Closed 3 46448640 46669415 223 :=
  consider (m:=227) (by decide) (by decide +kernel) branch289 branch290

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch292 : Tail 2 46448640 46669415 211 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch293 : Closed 3 46448640 46669415 211 :=
  consider (m:=223) (by decide) (by decide +kernel) branch291 branch292

private theorem branch294 : Closed 3 46448640 46669415 210 :=
  larger (m:=211) (by decide +kernel) branch293

private theorem branch295 : Closed 3 46448640 46669415 54 :=
  improved (m:=210) (by decide) branch294

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch296 : Tail 3 860160 880555 53 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch297 : Tail 3 860160 880555 53 1 :=
  extendTail (c:=46448640) (d:=46669415) (by decide +kernel) branch295 branch296

private theorem branch298 : Closed 4 860160 880555 53 :=
  consider (m:=59) (by decide) (by decide +kernel) branch224 branch297

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch299 : Closed 3 41287680 41386085 991 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch300 : Tail 2 41287680 41386085 983 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch301 : Closed 3 41287680 41386085 983 :=
  consider (m:=991) (by decide) (by decide +kernel) branch299 branch300

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch302 : Tail 2 41287680 41386085 977 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch303 : Closed 3 41287680 41386085 977 :=
  consider (m:=983) (by decide) (by decide +kernel) branch301 branch302

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch304 : Tail 2 41287680 41386085 971 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch305 : Closed 3 41287680 41386085 971 :=
  consider (m:=977) (by decide) (by decide +kernel) branch303 branch304

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch306 : Tail 2 41287680 41386085 967 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch307 : Closed 3 41287680 41386085 967 :=
  consider (m:=971) (by decide) (by decide +kernel) branch305 branch306

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch308 : Tail 2 41287680 41386085 953 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch309 : Closed 3 41287680 41386085 953 :=
  consider (m:=967) (by decide) (by decide +kernel) branch307 branch308

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch310 : Tail 2 41287680 41386085 947 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch311 : Closed 3 41287680 41386085 947 :=
  consider (m:=953) (by decide) (by decide +kernel) branch309 branch310

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch312 : Tail 2 41287680 41386085 941 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch313 : Closed 3 41287680 41386085 941 :=
  consider (m:=947) (by decide) (by decide +kernel) branch311 branch312

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch314 : Tail 2 41287680 41386085 937 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch315 : Closed 3 41287680 41386085 937 :=
  consider (m:=941) (by decide) (by decide +kernel) branch313 branch314

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch316 : Tail 2 41287680 41386085 929 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch317 : Closed 3 41287680 41386085 929 :=
  consider (m:=937) (by decide) (by decide +kernel) branch315 branch316

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch318 : Tail 2 41287680 41386085 919 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch319 : Closed 3 41287680 41386085 919 :=
  consider (m:=929) (by decide) (by decide +kernel) branch317 branch318

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch320 : Tail 2 41287680 41386085 911 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch321 : Closed 3 41287680 41386085 911 :=
  consider (m:=919) (by decide) (by decide +kernel) branch319 branch320

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch322 : Tail 2 41287680 41386085 907 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch323 : Closed 3 41287680 41386085 907 :=
  consider (m:=911) (by decide) (by decide +kernel) branch321 branch322

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch324 : Tail 2 41287680 41386085 887 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch325 : Closed 3 41287680 41386085 887 :=
  consider (m:=907) (by decide) (by decide +kernel) branch323 branch324

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch326 : Tail 2 41287680 41386085 883 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch327 : Closed 3 41287680 41386085 883 :=
  consider (m:=887) (by decide) (by decide +kernel) branch325 branch326

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch328 : Tail 2 41287680 41386085 881 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch329 : Closed 3 41287680 41386085 881 :=
  consider (m:=883) (by decide) (by decide +kernel) branch327 branch328

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch330 : Tail 2 41287680 41386085 877 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch331 : Closed 3 41287680 41386085 877 :=
  consider (m:=881) (by decide) (by decide +kernel) branch329 branch330

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch332 : Tail 2 41287680 41386085 863 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch333 : Closed 3 41287680 41386085 863 :=
  consider (m:=877) (by decide) (by decide +kernel) branch331 branch332

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch334 : Tail 2 41287680 41386085 859 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch335 : Closed 3 41287680 41386085 859 :=
  consider (m:=863) (by decide) (by decide +kernel) branch333 branch334

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch336 : Tail 2 41287680 41386085 857 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch337 : Closed 3 41287680 41386085 857 :=
  consider (m:=859) (by decide) (by decide +kernel) branch335 branch336

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch338 : Tail 2 41287680 41386085 853 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch339 : Closed 3 41287680 41386085 853 :=
  consider (m:=857) (by decide) (by decide +kernel) branch337 branch338

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch340 : Tail 2 41287680 41386085 839 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch341 : Closed 3 41287680 41386085 839 :=
  consider (m:=853) (by decide) (by decide +kernel) branch339 branch340

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch342 : Tail 2 41287680 41386085 829 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch343 : Closed 3 41287680 41386085 829 :=
  consider (m:=839) (by decide) (by decide +kernel) branch341 branch342

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch344 : Tail 2 41287680 41386085 827 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch345 : Closed 3 41287680 41386085 827 :=
  consider (m:=829) (by decide) (by decide +kernel) branch343 branch344

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch346 : Tail 2 41287680 41386085 823 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch347 : Closed 3 41287680 41386085 823 :=
  consider (m:=827) (by decide) (by decide +kernel) branch345 branch346

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch348 : Tail 2 41287680 41386085 821 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch349 : Closed 3 41287680 41386085 821 :=
  consider (m:=823) (by decide) (by decide +kernel) branch347 branch348

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch350 : Tail 2 41287680 41386085 811 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch351 : Closed 3 41287680 41386085 811 :=
  consider (m:=821) (by decide) (by decide +kernel) branch349 branch350

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch352 : Tail 2 41287680 41386085 809 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch353 : Closed 3 41287680 41386085 809 :=
  consider (m:=811) (by decide) (by decide +kernel) branch351 branch352

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch354 : Tail 2 41287680 41386085 797 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch355 : Closed 3 41287680 41386085 797 :=
  consider (m:=809) (by decide) (by decide +kernel) branch353 branch354

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch356 : Tail 2 41287680 41386085 787 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch357 : Closed 3 41287680 41386085 787 :=
  consider (m:=797) (by decide) (by decide +kernel) branch355 branch356

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch358 : Tail 2 41287680 41386085 773 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch359 : Closed 3 41287680 41386085 773 :=
  consider (m:=787) (by decide) (by decide +kernel) branch357 branch358

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch360 : Tail 2 41287680 41386085 769 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch361 : Closed 3 41287680 41386085 769 :=
  consider (m:=773) (by decide) (by decide +kernel) branch359 branch360

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch362 : Tail 2 41287680 41386085 761 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch363 : Closed 3 41287680 41386085 761 :=
  consider (m:=769) (by decide) (by decide +kernel) branch361 branch362

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch364 : Tail 2 41287680 41386085 757 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch365 : Closed 3 41287680 41386085 757 :=
  consider (m:=761) (by decide) (by decide +kernel) branch363 branch364

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch366 : Tail 2 41287680 41386085 751 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch367 : Closed 3 41287680 41386085 751 :=
  consider (m:=757) (by decide) (by decide +kernel) branch365 branch366

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch368 : Tail 2 41287680 41386085 743 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch369 : Closed 3 41287680 41386085 743 :=
  consider (m:=751) (by decide) (by decide +kernel) branch367 branch368

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch370 : Tail 2 41287680 41386085 739 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch371 : Closed 3 41287680 41386085 739 :=
  consider (m:=743) (by decide) (by decide +kernel) branch369 branch370

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch372 : Tail 2 41287680 41386085 733 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch373 : Closed 3 41287680 41386085 733 :=
  consider (m:=739) (by decide) (by decide +kernel) branch371 branch372

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch374 : Tail 2 41287680 41386085 727 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch375 : Closed 3 41287680 41386085 727 :=
  consider (m:=733) (by decide) (by decide +kernel) branch373 branch374

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch376 : Tail 2 41287680 41386085 719 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch377 : Closed 3 41287680 41386085 719 :=
  consider (m:=727) (by decide) (by decide +kernel) branch375 branch376

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch378 : Tail 2 41287680 41386085 709 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch379 : Closed 3 41287680 41386085 709 :=
  consider (m:=719) (by decide) (by decide +kernel) branch377 branch378

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch380 : Tail 2 41287680 41386085 701 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch381 : Closed 3 41287680 41386085 701 :=
  consider (m:=709) (by decide) (by decide +kernel) branch379 branch380

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch382 : Tail 2 41287680 41386085 691 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch383 : Closed 3 41287680 41386085 691 :=
  consider (m:=701) (by decide) (by decide +kernel) branch381 branch382

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch384 : Tail 2 41287680 41386085 683 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch385 : Closed 3 41287680 41386085 683 :=
  consider (m:=691) (by decide) (by decide +kernel) branch383 branch384

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch386 : Tail 2 41287680 41386085 677 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch387 : Closed 3 41287680 41386085 677 :=
  consider (m:=683) (by decide) (by decide +kernel) branch385 branch386

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch388 : Tail 2 41287680 41386085 673 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch389 : Closed 3 41287680 41386085 673 :=
  consider (m:=677) (by decide) (by decide +kernel) branch387 branch388

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch390 : Tail 2 41287680 41386085 661 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch391 : Closed 3 41287680 41386085 661 :=
  consider (m:=673) (by decide) (by decide +kernel) branch389 branch390

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch392 : Tail 2 41287680 41386085 659 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch393 : Closed 3 41287680 41386085 659 :=
  consider (m:=661) (by decide) (by decide +kernel) branch391 branch392

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch394 : Tail 2 41287680 41386085 653 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch395 : Closed 3 41287680 41386085 653 :=
  consider (m:=659) (by decide) (by decide +kernel) branch393 branch394

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch396 : Tail 2 41287680 41386085 647 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch397 : Closed 3 41287680 41386085 647 :=
  consider (m:=653) (by decide) (by decide +kernel) branch395 branch396

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch398 : Tail 2 41287680 41386085 643 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch399 : Closed 3 41287680 41386085 643 :=
  consider (m:=647) (by decide) (by decide +kernel) branch397 branch398

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch400 : Tail 2 41287680 41386085 641 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch401 : Closed 3 41287680 41386085 641 :=
  consider (m:=643) (by decide) (by decide +kernel) branch399 branch400

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch402 : Tail 2 41287680 41386085 631 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch403 : Closed 3 41287680 41386085 631 :=
  consider (m:=641) (by decide) (by decide +kernel) branch401 branch402

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch404 : Tail 2 41287680 41386085 619 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch405 : Closed 3 41287680 41386085 619 :=
  consider (m:=631) (by decide) (by decide +kernel) branch403 branch404

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch406 : Tail 2 41287680 41386085 617 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch407 : Closed 3 41287680 41386085 617 :=
  consider (m:=619) (by decide) (by decide +kernel) branch405 branch406

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch408 : Tail 2 41287680 41386085 613 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch409 : Closed 3 41287680 41386085 613 :=
  consider (m:=617) (by decide) (by decide +kernel) branch407 branch408

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch410 : Tail 2 41287680 41386085 607 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch411 : Closed 3 41287680 41386085 607 :=
  consider (m:=613) (by decide) (by decide +kernel) branch409 branch410

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch412 : Tail 2 41287680 41386085 601 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch413 : Closed 3 41287680 41386085 601 :=
  consider (m:=607) (by decide) (by decide +kernel) branch411 branch412

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch414 : Tail 2 41287680 41386085 599 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch415 : Closed 3 41287680 41386085 599 :=
  consider (m:=601) (by decide) (by decide +kernel) branch413 branch414

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch416 : Tail 2 41287680 41386085 593 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch417 : Closed 3 41287680 41386085 593 :=
  consider (m:=599) (by decide) (by decide +kernel) branch415 branch416

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch418 : Tail 2 41287680 41386085 587 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch419 : Closed 3 41287680 41386085 587 :=
  consider (m:=593) (by decide) (by decide +kernel) branch417 branch418

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch420 : Tail 2 41287680 41386085 577 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch421 : Closed 3 41287680 41386085 577 :=
  consider (m:=587) (by decide) (by decide +kernel) branch419 branch420

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch422 : Tail 2 41287680 41386085 571 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch423 : Closed 3 41287680 41386085 571 :=
  consider (m:=577) (by decide) (by decide +kernel) branch421 branch422

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch424 : Tail 2 41287680 41386085 569 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch425 : Closed 3 41287680 41386085 569 :=
  consider (m:=571) (by decide) (by decide +kernel) branch423 branch424

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch426 : Tail 2 41287680 41386085 563 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch427 : Closed 3 41287680 41386085 563 :=
  consider (m:=569) (by decide) (by decide +kernel) branch425 branch426

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch428 : Tail 2 41287680 41386085 557 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch429 : Closed 3 41287680 41386085 557 :=
  consider (m:=563) (by decide) (by decide +kernel) branch427 branch428

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch430 : Tail 2 41287680 41386085 547 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch431 : Closed 3 41287680 41386085 547 :=
  consider (m:=557) (by decide) (by decide +kernel) branch429 branch430

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch432 : Tail 2 41287680 41386085 541 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch433 : Closed 3 41287680 41386085 541 :=
  consider (m:=547) (by decide) (by decide +kernel) branch431 branch432

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch434 : Tail 2 41287680 41386085 523 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch435 : Closed 3 41287680 41386085 523 :=
  consider (m:=541) (by decide) (by decide +kernel) branch433 branch434

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch436 : Tail 2 41287680 41386085 521 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch437 : Closed 3 41287680 41386085 521 :=
  consider (m:=523) (by decide) (by decide +kernel) branch435 branch436

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch438 : Tail 2 41287680 41386085 509 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch439 : Closed 3 41287680 41386085 509 :=
  consider (m:=521) (by decide) (by decide +kernel) branch437 branch438

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch440 : Tail 2 41287680 41386085 503 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch441 : Closed 3 41287680 41386085 503 :=
  consider (m:=509) (by decide) (by decide +kernel) branch439 branch440

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch442 : Tail 2 41287680 41386085 499 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch443 : Closed 3 41287680 41386085 499 :=
  consider (m:=503) (by decide) (by decide +kernel) branch441 branch442

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch444 : Tail 2 41287680 41386085 491 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch445 : Closed 3 41287680 41386085 491 :=
  consider (m:=499) (by decide) (by decide +kernel) branch443 branch444

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch446 : Tail 2 41287680 41386085 487 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch447 : Closed 3 41287680 41386085 487 :=
  consider (m:=491) (by decide) (by decide +kernel) branch445 branch446

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch448 : Tail 2 41287680 41386085 479 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch449 : Closed 3 41287680 41386085 479 :=
  consider (m:=487) (by decide) (by decide +kernel) branch447 branch448

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch450 : Tail 2 41287680 41386085 467 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch451 : Closed 3 41287680 41386085 467 :=
  consider (m:=479) (by decide) (by decide +kernel) branch449 branch450

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch452 : Tail 2 41287680 41386085 463 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch453 : Closed 3 41287680 41386085 463 :=
  consider (m:=467) (by decide) (by decide +kernel) branch451 branch452

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch454 : Tail 2 41287680 41386085 461 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch455 : Closed 3 41287680 41386085 461 :=
  consider (m:=463) (by decide) (by decide +kernel) branch453 branch454

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch456 : Tail 2 41287680 41386085 457 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch457 : Closed 3 41287680 41386085 457 :=
  consider (m:=461) (by decide) (by decide +kernel) branch455 branch456

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch458 : Tail 2 41287680 41386085 449 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch459 : Closed 3 41287680 41386085 449 :=
  consider (m:=457) (by decide) (by decide +kernel) branch457 branch458

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch460 : Tail 2 41287680 41386085 443 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch461 : Closed 3 41287680 41386085 443 :=
  consider (m:=449) (by decide) (by decide +kernel) branch459 branch460

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch462 : Tail 2 41287680 41386085 439 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch463 : Closed 3 41287680 41386085 439 :=
  consider (m:=443) (by decide) (by decide +kernel) branch461 branch462

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch464 : Tail 2 41287680 41386085 433 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch465 : Closed 3 41287680 41386085 433 :=
  consider (m:=439) (by decide) (by decide +kernel) branch463 branch464

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch466 : Tail 2 41287680 41386085 431 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch467 : Closed 3 41287680 41386085 431 :=
  consider (m:=433) (by decide) (by decide +kernel) branch465 branch466

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch468 : Tail 2 41287680 41386085 421 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch469 : Closed 3 41287680 41386085 421 :=
  consider (m:=431) (by decide) (by decide +kernel) branch467 branch468

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch470 : Tail 2 41287680 41386085 419 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch471 : Closed 3 41287680 41386085 419 :=
  consider (m:=421) (by decide) (by decide +kernel) branch469 branch470

private theorem branch472 : Closed 3 41287680 41386085 48 :=
  improved (m:=419) (by decide) branch471

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch473 : Tail 3 860160 880555 47 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch474 : Tail 3 860160 880555 47 1 :=
  extendTail (c:=41287680) (d:=41386085) (by decide +kernel) branch472 branch473

private theorem branch475 : Closed 4 860160 880555 47 :=
  consider (m:=53) (by decide) (by decide +kernel) branch298 branch474

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch476 : Tail 3 860160 880555 43 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch477 : Closed 4 860160 880555 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch475 branch476

private theorem branch478 : Closed 4 860160 880555 42 :=
  larger (m:=43) (by decide +kernel) branch477

private theorem branch479 : Closed 4 860160 880555 32 :=
  improved (m:=42) (by decide) branch478

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch480 : Tail 4 26880 28405 31 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch481 : Tail 4 26880 28405 31 1 :=
  extendTail (c:=860160) (d:=880555) (by decide +kernel) branch479 branch480

private theorem branch482 : Closed 5 26880 28405 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch122 branch481

private theorem branch483 : Closed 5 26880 28405 24 :=
  larger (m:=31) (by decide +kernel) branch482

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch484 : Closed 5 619360 653315 53 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch485 : Tail 4 619360 653315 47 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch486 : Closed 5 619360 653315 47 :=
  consider (m:=53) (by decide) (by decide +kernel) branch484 branch485

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch487 : Tail 4 619360 653315 43 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch488 : Closed 5 619360 653315 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch486 branch487

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch489 : Tail 4 619360 653315 41 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch490 : Closed 5 619360 653315 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch488 branch489

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch491 : Tail 4 619360 653315 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch492 : Closed 5 619360 653315 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch490 branch491

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch493 : Closed 4 19819520 20252765 59 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch494 : Tail 3 19819520 20252765 53 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch495 : Closed 4 19819520 20252765 53 :=
  consider (m:=59) (by decide) (by decide +kernel) branch493 branch494

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch496 : Tail 3 19819520 20252765 47 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch497 : Closed 4 19819520 20252765 47 :=
  consider (m:=53) (by decide) (by decide +kernel) branch495 branch496

private theorem branch498 : Closed 4 19819520 20252765 45 :=
  larger (m:=47) (by decide +kernel) branch497

private theorem branch499 : Closed 4 19819520 20252765 32 :=
  improved (m:=45) (by decide) branch498

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch500 : Tail 4 619360 653315 31 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch501 : Tail 4 619360 653315 31 1 :=
  extendTail (c:=19819520) (d:=20252765) (by decide +kernel) branch499 branch500

private theorem branch502 : Closed 5 619360 653315 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch492 branch501

private theorem branch503 : Closed 5 619360 653315 24 :=
  larger (m:=31) (by decide +kernel) branch502

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch504 : Closed 5 14246400 15026245 37 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch505 : Tail 4 14246400 15026245 31 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch506 : Closed 5 14246400 15026245 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch504 branch505

private theorem branch507 : Closed 5 14246400 15026245 24 :=
  larger (m:=31) (by decide +kernel) branch506

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch508 : Tail 5 1120 1235 23 4 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch509 : Tail 5 1120 1235 23 3 :=
  extendTail (c:=14246400) (d:=15026245) (by decide +kernel) branch507 branch508

private theorem branch510 : Tail 5 1120 1235 23 2 :=
  extendTail (c:=619360) (d:=653315) (by decide +kernel) branch503 branch509

private theorem branch511 : Tail 5 1120 1235 23 1 :=
  extendTail (c:=26880) (d:=28405) (by decide +kernel) branch483 branch510

private theorem branch512 : Closed 6 1120 1235 23 :=
  consider (m:=31) (by decide) (by decide +kernel) branch23 branch511

private theorem branch513 : Closed 6 1120 1235 20 :=
  larger (m:=23) (by decide +kernel) branch512

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch514 : Closed 6 21336 23465 41 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch515 : Tail 5 21336 23465 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch516 : Closed 6 21336 23465 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch514 branch515

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch517 : Closed 5 682752 727415 43 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch518 : Tail 4 682752 727415 41 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch519 : Closed 5 682752 727415 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch517 branch518

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch520 : Tail 4 682752 727415 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch521 : Closed 5 682752 727415 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch519 branch520

private theorem branch522 : Closed 5 682752 727415 32 :=
  larger (m:=37) (by decide +kernel) branch521

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch523 : Tail 5 21336 23465 31 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch524 : Tail 5 21336 23465 31 1 :=
  extendTail (c:=682752) (d:=727415) (by decide +kernel) branch522 branch523

private theorem branch525 : Closed 6 21336 23465 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch516 branch524

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch526 : Closed 5 512064 539695 53 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch527 : Tail 4 512064 539695 47 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch528 : Closed 5 512064 539695 47 :=
  consider (m:=53) (by decide) (by decide +kernel) branch526 branch527

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch529 : Tail 4 512064 539695 43 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch530 : Closed 5 512064 539695 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch528 branch529

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch531 : Closed 4 21506688 22127495 42 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch532 : Tail 4 512064 539695 41 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch533 : Tail 4 512064 539695 41 1 :=
  extendTail (c:=21506688) (d:=22127495) (by decide +kernel) branch531 branch532

private theorem branch534 : Closed 5 512064 539695 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch530 branch533

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch535 : Tail 4 512064 539695 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch536 : Closed 5 512064 539695 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch534 branch535

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch537 : Closed 4 16386048 16730545 59 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch538 : Tail 3 16386048 16730545 53 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch539 : Closed 4 16386048 16730545 53 :=
  consider (m:=59) (by decide) (by decide +kernel) branch537 branch538

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch540 : Tail 3 16386048 16730545 47 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch541 : Closed 4 16386048 16730545 47 :=
  consider (m:=53) (by decide) (by decide +kernel) branch539 branch540

private theorem branch542 : Closed 4 16386048 16730545 32 :=
  improved (m:=47) (by decide) branch541

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch543 : Tail 4 512064 539695 31 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch544 : Tail 4 512064 539695 31 1 :=
  extendTail (c:=16386048) (d:=16730545) (by decide +kernel) branch542 branch543

private theorem branch545 : Closed 5 512064 539695 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch536 branch544

private theorem branch546 : Closed 5 512064 539695 24 :=
  larger (m:=31) (by decide +kernel) branch545

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch547 : Closed 5 11798808 12412985 43 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch548 : Tail 4 11798808 12412985 41 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch549 : Closed 5 11798808 12412985 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch547 branch548

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch550 : Tail 4 11798808 12412985 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch551 : Closed 5 11798808 12412985 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch549 branch550

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch552 : Tail 4 11798808 12412985 31 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch553 : Closed 5 11798808 12412985 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch551 branch552

private theorem branch554 : Closed 5 11798808 12412985 24 :=
  larger (m:=31) (by decide +kernel) branch553

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch555 : Tail 5 21336 23465 23 3 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch556 : Tail 5 21336 23465 23 2 :=
  extendTail (c:=11798808) (d:=12412985) (by decide +kernel) branch554 branch555

private theorem branch557 : Tail 5 21336 23465 23 1 :=
  extendTail (c:=512064) (d:=539695) (by decide +kernel) branch546 branch556

private theorem branch558 : Closed 6 21336 23465 23 :=
  consider (m:=31) (by decide) (by decide +kernel) branch525 branch557

private theorem branch559 : Closed 6 21336 23465 20 :=
  larger (m:=23) (by decide +kernel) branch558

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch560 : Closed 6 405440 445835 37 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch561 : Tail 5 405440 445835 31 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch562 : Closed 6 405440 445835 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch560 branch561

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch563 : Closed 5 9730560 10254205 43 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch564 : Tail 4 9730560 10254205 41 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch565 : Closed 5 9730560 10254205 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch563 branch564

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch566 : Tail 4 9730560 10254205 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch567 : Closed 5 9730560 10254205 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch565 branch566

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch568 : Tail 4 9730560 10254205 31 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch569 : Closed 5 9730560 10254205 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch567 branch568

private theorem branch570 : Closed 5 9730560 10254205 24 :=
  larger (m:=31) (by decide +kernel) branch569

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch571 : Tail 5 405440 445835 23 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch572 : Tail 5 405440 445835 23 1 :=
  extendTail (c:=9730560) (d:=10254205) (by decide +kernel) branch570 branch571

private theorem branch573 : Closed 6 405440 445835 23 :=
  consider (m:=31) (by decide) (by decide +kernel) branch562 branch572

private theorem branch574 : Closed 6 405440 445835 20 :=
  larger (m:=23) (by decide +kernel) branch573

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch575 : Closed 6 7703416 8470865 31 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch576 : Tail 5 7703416 8470865 23 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch577 : Closed 6 7703416 8470865 23 :=
  consider (m:=31) (by decide) (by decide +kernel) branch575 branch576

private theorem branch578 : Closed 6 7703416 8470865 20 :=
  larger (m:=23) (by decide +kernel) branch577

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch579 : Tail 6 56 65 19 5 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch580 : Tail 6 56 65 19 4 :=
  extendTail (c:=7703416) (d:=8470865) (by decide +kernel) branch578 branch579

private theorem branch581 : Tail 6 56 65 19 3 :=
  extendTail (c:=405440) (d:=445835) (by decide +kernel) branch574 branch580

private theorem branch582 : Tail 6 56 65 19 2 :=
  extendTail (c:=21336) (d:=23465) (by decide +kernel) branch559 branch581

private theorem branch583 : Tail 6 56 65 19 1 :=
  extendTail (c:=1120) (d:=1235) (by decide +kernel) branch513 branch582

theorem solve :
  ∀ X : ℕ, 15*X < 10^21 → Odd X → X.primeFactors.card = 8 →
    ¬ 3 ∣ X → ¬ 5 ∣ X → ¬ 7 ∣ X → ¬ 11 ∣ X → ¬ 17 ∣ X → ¬ 29 ∣ X →
    13 ∣ X → ¬ 169 ∣ X → 19 ∣ X → 4*sigma 1 X ≠ 5*X+5 := by
  intro X hcap ho hc h3 h5 h7 h11 h17 h29 h13 h169 h19 heq
  have h := normalize X hcap ho hc h3 h5 h7 h11 h17 h29 h13 heq
  have hp : Nat.Prime 13 := by decide
  have hl : 1 ≤ X.factorization 13 := (hp.pow_dvd_iff_le_factorization ho.pos.ne').mp (by rw [pow_one];exact h13)
  have hu : ¬ 2 ≤ X.factorization 13 := fun e => h169 ((hp.pow_dvd_iff_le_factorization ho.pos.ne').mpr e)
  rw [show X.factorization 13 = 1 by omega] at h
  have eq : a13 1 = 56 := by decide +kernel
  rw [eq, show 5*13^1 = 65 by decide] at h
  have hm : 19 ∈ X.primeFactors.erase 13 :=
    mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide,h19,ho.pos.ne'⟩⟩
  exact givenPrime (q:=19) h (by decide) hm (fun p hp => (h.hp p hp).2.1) branch583

end Sieve
end OMA.E470SingleThirteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2.H1 :=
  OMA.E470SingleThirteen.Sieve.solve
