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
private theorem branch1 : Closed 7 732 845 31 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch2 : Closed 6 17568 19435 37 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch3 : Closed 5 562176 602485 41 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch4 : Tail 4 562176 602485 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch5 : Closed 5 562176 602485 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch3 branch4

private theorem branch6 : Closed 5 562176 602485 32 :=
  larger (m:=37) (by decide +kernel) branch5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch7 : Tail 5 17568 19435 31 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch8 : Tail 5 17568 19435 31 1 :=
  extendTail (c:=562176) (d:=602485) (by decide +kernel) branch6 branch7

private theorem branch9 : Closed 6 17568 19435 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch2 branch8

private theorem branch10 : Closed 6 17568 19435 24 :=
  larger (m:=31) (by decide +kernel) branch9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch11 : Closed 6 404796 447005 37 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch12 : Tail 5 404796 447005 31 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch13 : Closed 6 404796 447005 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch11 branch12

private theorem branch14 : Closed 6 404796 447005 24 :=
  larger (m:=31) (by decide +kernel) branch13

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch15 : Tail 6 732 845 23 3 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch16 : Tail 6 732 845 23 2 :=
  extendTail (c:=404796) (d:=447005) (by decide +kernel) branch14 branch15

private theorem branch17 : Tail 6 732 845 23 1 :=
  extendTail (c:=17568) (d:=19435) (by decide +kernel) branch10 branch16

private theorem branch18 : Closed 7 732 845 23 :=
  consider (m:=31) (by decide) (by decide +kernel) branch1 branch17

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch19 : Closed 6 14640 16055 43 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch20 : Tail 5 14640 16055 41 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch21 : Closed 6 14640 16055 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch19 branch20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch22 : Tail 5 14640 16055 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch23 : Closed 6 14640 16055 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch21 branch22

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch24 : Closed 5 468480 497705 47 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch25 : Tail 4 468480 497705 43 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch26 : Closed 5 468480 497705 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch24 branch25

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch27 : Tail 4 468480 497705 41 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch28 : Closed 5 468480 497705 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch26 branch27

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch29 : Tail 4 468480 497705 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch30 : Closed 5 468480 497705 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch28 branch29

private theorem branch31 : Closed 5 468480 497705 32 :=
  larger (m:=37) (by decide +kernel) branch30

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch32 : Tail 5 14640 16055 31 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch33 : Tail 5 14640 16055 31 1 :=
  extendTail (c:=468480) (d:=497705) (by decide +kernel) branch31 branch32

private theorem branch34 : Closed 6 14640 16055 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch23 branch33

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch35 : Closed 5 351360 369265 59 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch36 : Tail 4 351360 369265 53 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch37 : Closed 5 351360 369265 53 :=
  consider (m:=59) (by decide) (by decide +kernel) branch35 branch36

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch38 : Tail 4 351360 369265 47 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch39 : Closed 5 351360 369265 47 :=
  consider (m:=53) (by decide) (by decide +kernel) branch37 branch38

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch40 : Closed 4 15459840 15878395 59 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch41 : Tail 3 15459840 15878395 53 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch42 : Closed 4 15459840 15878395 53 :=
  consider (m:=59) (by decide) (by decide +kernel) branch40 branch41

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch43 : Tail 3 15459840 15878395 47 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch44 : Closed 4 15459840 15878395 47 :=
  consider (m:=53) (by decide) (by decide +kernel) branch42 branch43

private theorem branch45 : Closed 4 15459840 15878395 44 :=
  larger (m:=47) (by decide +kernel) branch44

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch46 : Tail 4 351360 369265 43 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch47 : Tail 4 351360 369265 43 1 :=
  extendTail (c:=15459840) (d:=15878395) (by decide +kernel) branch45 branch46

private theorem branch48 : Closed 5 351360 369265 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch39 branch47

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch49 : Closed 4 14757120 15139865 59 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch50 : Tail 3 14757120 15139865 53 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch51 : Closed 4 14757120 15139865 53 :=
  consider (m:=59) (by decide) (by decide +kernel) branch49 branch50

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch52 : Tail 3 14757120 15139865 47 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch53 : Closed 4 14757120 15139865 47 :=
  consider (m:=53) (by decide) (by decide +kernel) branch51 branch52

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch54 : Tail 3 14757120 15139865 43 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch55 : Closed 4 14757120 15139865 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch53 branch54

private theorem branch56 : Closed 4 14757120 15139865 42 :=
  larger (m:=43) (by decide +kernel) branch55

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch57 : Tail 4 351360 369265 41 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch58 : Tail 4 351360 369265 41 1 :=
  extendTail (c:=14757120) (d:=15139865) (by decide +kernel) branch56 branch57

private theorem branch59 : Closed 5 351360 369265 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch48 branch58

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch60 : Tail 4 351360 369265 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch61 : Closed 5 351360 369265 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch59 branch60

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch62 : Closed 4 11243520 11447215 79 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch63 : Tail 3 11243520 11447215 73 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch64 : Closed 4 11243520 11447215 73 :=
  consider (m:=79) (by decide) (by decide +kernel) branch62 branch63

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch65 : Tail 3 11243520 11447215 71 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch66 : Closed 4 11243520 11447215 71 :=
  consider (m:=73) (by decide) (by decide +kernel) branch64 branch65

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch67 : Tail 3 11243520 11447215 67 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch68 : Closed 4 11243520 11447215 67 :=
  consider (m:=71) (by decide) (by decide +kernel) branch66 branch67

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch69 : Tail 3 11243520 11447215 61 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch70 : Closed 4 11243520 11447215 61 :=
  consider (m:=67) (by decide) (by decide +kernel) branch68 branch69

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch71 : Tail 3 11243520 11447215 59 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch72 : Closed 4 11243520 11447215 59 :=
  consider (m:=61) (by decide) (by decide +kernel) branch70 branch71

private theorem branch73 : Closed 4 11243520 11447215 55 :=
  larger (m:=59) (by decide +kernel) branch72

private theorem branch74 : Closed 4 11243520 11447215 32 :=
  improved (m:=55) (by decide) branch73

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch75 : Tail 4 351360 369265 31 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch76 : Tail 4 351360 369265 31 1 :=
  extendTail (c:=11243520) (d:=11447215) (by decide +kernel) branch74 branch75

private theorem branch77 : Closed 5 351360 369265 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch61 branch76

private theorem branch78 : Closed 5 351360 369265 24 :=
  larger (m:=31) (by decide +kernel) branch77

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch79 : Closed 5 8095920 8493095 47 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch80 : Tail 4 8095920 8493095 43 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch81 : Closed 5 8095920 8493095 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch79 branch80

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch82 : Tail 4 8095920 8493095 41 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch83 : Closed 5 8095920 8493095 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch81 branch82

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch84 : Tail 4 8095920 8493095 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch85 : Closed 5 8095920 8493095 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch83 branch84

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch86 : Closed 4 259069440 263285945 71 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch87 : Tail 3 259069440 263285945 67 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch88 : Closed 4 259069440 263285945 67 :=
  consider (m:=71) (by decide) (by decide +kernel) branch86 branch87

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch89 : Tail 3 259069440 263285945 61 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch90 : Closed 4 259069440 263285945 61 :=
  consider (m:=67) (by decide) (by decide +kernel) branch88 branch89

private theorem branch91 : Closed 4 259069440 263285945 32 :=
  improved (m:=61) (by decide) branch90

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch92 : Tail 4 8095920 8493095 31 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch93 : Tail 4 8095920 8493095 31 1 :=
  extendTail (c:=259069440) (d:=263285945) (by decide +kernel) branch91 branch92

private theorem branch94 : Closed 5 8095920 8493095 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch85 branch93

private theorem branch95 : Closed 5 8095920 8493095 24 :=
  larger (m:=31) (by decide +kernel) branch94

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch96 : Tail 5 14640 16055 23 3 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch97 : Tail 5 14640 16055 23 2 :=
  extendTail (c:=8095920) (d:=8493095) (by decide +kernel) branch95 branch96

private theorem branch98 : Tail 5 14640 16055 23 1 :=
  extendTail (c:=351360) (d:=369265) (by decide +kernel) branch78 branch97

private theorem branch99 : Closed 6 14640 16055 23 :=
  consider (m:=31) (by decide) (by decide +kernel) branch34 branch98

private theorem branch100 : Closed 6 14640 16055 20 :=
  larger (m:=23) (by decide +kernel) branch99

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch101 : Closed 6 278892 305045 41 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch102 : Tail 5 278892 305045 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch103 : Closed 6 278892 305045 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch101 branch102

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch104 : Tail 5 278892 305045 31 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch105 : Closed 6 278892 305045 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch103 branch104

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch106 : Closed 5 6693408 7016035 47 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch107 : Tail 4 6693408 7016035 43 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch108 : Closed 5 6693408 7016035 43 :=
  consider (m:=47) (by decide) (by decide +kernel) branch106 branch107

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch109 : Tail 4 6693408 7016035 41 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch110 : Closed 5 6693408 7016035 41 :=
  consider (m:=43) (by decide) (by decide +kernel) branch108 branch109

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch111 : Tail 4 6693408 7016035 37 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch112 : Closed 5 6693408 7016035 37 :=
  consider (m:=41) (by decide) (by decide +kernel) branch110 branch111

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch113 : Closed 4 214189056 217497085 79 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch114 : Tail 3 214189056 217497085 73 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch115 : Closed 4 214189056 217497085 73 :=
  consider (m:=79) (by decide) (by decide +kernel) branch113 branch114

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch116 : Tail 3 214189056 217497085 71 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch117 : Closed 4 214189056 217497085 71 :=
  consider (m:=73) (by decide) (by decide +kernel) branch115 branch116

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch118 : Tail 3 214189056 217497085 67 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch119 : Closed 4 214189056 217497085 67 :=
  consider (m:=71) (by decide) (by decide +kernel) branch117 branch118

private theorem branch120 : Closed 4 214189056 217497085 64 :=
  larger (m:=67) (by decide +kernel) branch119

private theorem branch121 : Closed 4 214189056 217497085 32 :=
  improved (m:=64) (by decide) branch120

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch122 : Tail 4 6693408 7016035 31 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch123 : Tail 4 6693408 7016035 31 1 :=
  extendTail (c:=214189056) (d:=217497085) (by decide +kernel) branch121 branch122

private theorem branch124 : Closed 5 6693408 7016035 31 :=
  consider (m:=37) (by decide) (by decide +kernel) branch112 branch123

private theorem branch125 : Closed 5 6693408 7016035 24 :=
  larger (m:=31) (by decide +kernel) branch124

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch126 : Tail 5 278892 305045 23 2 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch127 : Tail 5 278892 305045 23 1 :=
  extendTail (c:=6693408) (d:=7016035) (by decide +kernel) branch125 branch126

private theorem branch128 : Closed 6 278892 305045 23 :=
  consider (m:=31) (by decide) (by decide +kernel) branch105 branch127

private theorem branch129 : Closed 6 278892 305045 20 :=
  larger (m:=23) (by decide +kernel) branch128

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch130 : Closed 6 5299680 5795855 31 :=
  closed (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch131 : Tail 5 5299680 5795855 23 1 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch132 : Closed 6 5299680 5795855 23 :=
  consider (m:=31) (by decide) (by decide +kernel) branch130 branch131

private theorem branch133 : Closed 6 5299680 5795855 20 :=
  larger (m:=23) (by decide +kernel) branch132

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
private theorem branch134 : Tail 6 732 845 19 4 :=
  tails (by norm_num) (by decide +kernel)

private theorem branch135 : Tail 6 732 845 19 3 :=
  extendTail (c:=5299680) (d:=5795855) (by decide +kernel) branch133 branch134

private theorem branch136 : Tail 6 732 845 19 2 :=
  extendTail (c:=278892) (d:=305045) (by decide +kernel) branch129 branch135

private theorem branch137 : Tail 6 732 845 19 1 :=
  extendTail (c:=14640) (d:=16055) (by decide +kernel) branch100 branch136

private theorem branch138 : Closed 7 732 845 19 :=
  consider (m:=23) (by decide) (by decide +kernel) branch18 branch137

theorem solve :
  ∀ X : ℕ, 15*X < 10^21 → Odd X → X.primeFactors.card = 8 →
    ¬ 3 ∣ X → ¬ 5 ∣ X → ¬ 7 ∣ X → ¬ 11 ∣ X → ¬ 17 ∣ X → ¬ 29 ∣ X →
    13 ∣ X → 169 ∣ X → ¬ 2197 ∣ X → 4*sigma 1 X ≠ 5*X+5 := by
  intro X hcap ho hc h3 h5 h7 h11 h17 h29 h13 h169 h2197 heq
  have h := normalize X hcap ho hc h3 h5 h7 h11 h17 h29 h13 heq
  have hp : Nat.Prime 13 := by decide
  have hl : 2 ≤ X.factorization 13 := (hp.pow_dvd_iff_le_factorization ho.pos.ne').mp h169
  have hu : ¬ 3 ≤ X.factorization 13 := fun e => h2197 ((hp.pow_dvd_iff_le_factorization ho.pos.ne').mpr e)
  rw [show X.factorization 13 = 2 by omega] at h
  have eq : a13 2 = 732 := by decide +kernel
  rw [eq, show 5*13^2 = 845 by decide] at h
  exact branch138 h (fun p hp => (h.hp p hp).2.1)

end Sieve
end OMA.E470SingleThirteen

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R2.H3 :=
  OMA.E470SingleThirteen.Sieve.solve
