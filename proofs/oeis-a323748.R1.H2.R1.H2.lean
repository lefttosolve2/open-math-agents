import OMAReductions.R_oeis_a323748_R1_H2_R1
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

/-!
For an odd power with imaginary coefficient 1, the Gaussian base lies on
one of the lines a+b=1 or a-b=1, depending on the exponent modulo four.
Divisibility gives absolute value 1 and reduction modulo four fixes the sign.
The 3 residue uses a first-order expansion; the 1 residue uses repeated
squaring to control the terms beyond the linear term in X^4-1.

The Gaussian approach is inspired by Liqun Tao, *A note on two Diophantine
equations* (2012), Theorem 5. The repeated-squaring argument below supplies
the coefficient argument directly.
-/


namespace GaussNormalize
private abbrev G := GaussianInt
private def D : G := ⟨1,1⟩
private def E : G := ⟨-1,1⟩

private theorem im_scalar (n : ℤ) (w : G) : ((n : G) * w).im = n * w.im := by
  simp

private theorem im_power_difference (w z : G) (p : ℕ) (n : ℤ)
    (hz : w - z = (n : G)) :
    n ∣ (D * w ^ p).im - (D * z ^ p).im := by
  have hdiv := sub_dvd_pow_sub_pow w z p
  rw [hz] at hdiv
  obtain ⟨q,hq⟩ := hdiv
  refine ⟨(D*q).im, ?_⟩
  have hmul : D * w ^ p - D * z ^ p = (n : G) * (D*q) := by
    rw [← mul_sub, hq]
    ring
  have hh := congrArg Zsqrtd.im hmul
  simpa [im_scalar] using hh

private theorem im_line_one (b : ℤ) (p : ℕ) (hp : p % 4 = 1) :
    (D * ((b : G) * E)^p).im = 0 := by
  have hq : p = 4*(p/4)+1 := by omega
  have hE4 : E^4 = ((-4 : ℤ) : G) := by decide
  have hc : (D * E).im = 0 := by decide
  rw [mul_pow, show D * ((b : G)^p * E^p) = (b : G)^p * (D * E^p) by ring,
    ← Int.cast_pow, im_scalar]
  have ht : D * E^p = ((-4 : ℤ)^ (p/4) : ℤ) * (D*E) := by
    conv_lhs => rw [hq]
    rw [pow_add, pow_mul, hE4, Int.cast_pow, pow_one]
    ring
  rw [ht, im_scalar, hc, mul_zero, mul_zero]

private theorem im_line_three (b : ℤ) (p : ℕ) (hp : p % 4 = 3) :
    (D * ((b : G) * D)^p).im = 0 := by
  have hq : p = 4*(p/4)+3 := by omega
  have hD4 : D^4 = ((-4 : ℤ) : G) := by decide
  have hc : (D * D^3).im = 0 := by decide
  rw [mul_pow, show D * ((b : G)^p * D^p) = (b : G)^p * (D * D^p) by ring,
    ← Int.cast_pow, im_scalar]
  have ht : D * D^p = ((-4 : ℤ)^ (p/4) : ℤ) * (D*D^3) := by
    conv_lhs => rw [hq]
    rw [pow_add, pow_mul, hD4, Int.cast_pow]
    ring
  rw [ht, im_scalar, hc, mul_zero, mul_zero]

theorem gaussian_axis_dvd (a b : ℤ) (p : ℕ) (hp : Odd p)
    (h : (D * (⟨a,b⟩ : G)^p).im = 1) :
    (p % 4 = 1 ∧ (a+b = 1 ∨ a+b = -1)) ∨ (p % 4 = 3 ∧ (a-b = 1 ∨ a-b = -1)) := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨q,hq⟩ := hp; omega
  rcases hp4 with hp1|hp3
  · left
    refine ⟨hp1, ?_⟩
    have hz : (⟨a,b⟩ : G) - (b : G) * E = ((a+b : ℤ) : G) := by
      ext <;> simp [E]
    have hdiv := im_power_difference _ _ p (a+b) hz
    rw [h, im_line_one b p hp1, sub_zero] at hdiv
    obtain ⟨k,hk⟩ := hdiv
    exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hk.symm).imp And.left And.left
  · right
    refine ⟨hp3, ?_⟩
    have hz : (⟨a,b⟩ : G) - (b : G) * D = ((a-b : ℤ) : G) := by
      ext <;> simp [D]
    have hdiv := im_power_difference _ _ p (a-b) hz
    rw [h, im_line_three b p hp3, sub_zero] at hdiv
    obtain ⟨k,hk⟩ := hdiv
    exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hk.symm).imp And.left And.left


private abbrev Q := QuadraticAlgebra (ZMod 4) (-1) 0

private def red4 : G →+* Q where
  toFun w := ⟨w.re, w.im⟩
  map_zero' := by ext <;> simp
  map_one' := rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

private theorem axis_mod4 (a b : ZMod 4)
    (h : a+b=1 ∨ a+b= -1 ∨ a-b=1 ∨ a-b= -1) :
    ((⟨a,b⟩ : Q)^4 = 1) ∧ ((⟨a,b⟩ : Q)^3 = ⟨a,-b⟩) := by
  revert h
  fin_cases a <;> fin_cases b <;> decide

theorem gaussian_axis_normalized (a b : ℤ) (p : ℕ) (hp : Odd p)
    (h : (D * (⟨a,b⟩ : G)^p).im = 1) :
    (p % 4 = 1 ∧ a+b = 1) ∨ (p % 4 = 3 ∧ a-b = 1) := by
  rcases gaussian_axis_dvd a b p hp h with ⟨hr,hs⟩ | ⟨hr,hs⟩
  · left
    refine ⟨hr, ?_⟩
    have ha4 : (a : ZMod 4) + b = 1 ∨ (a : ZMod 4) + b = -1 := by
      rcases hs with hh|hh
      · left; simpa using congrArg (fun n : ℤ => (n : ZMod 4)) hh
      · right; simpa using congrArg (fun n : ℤ => (n : ZMod 4)) hh
    obtain ⟨hq4,_⟩ := axis_mod4 (a : ZMod 4) (b : ZMod 4) (ha4.imp id Or.inl)
    have hk : p = 4 * (p/4) + 1 := by omega
    have hw : (⟨a,b⟩ : Q)^p = ⟨a,b⟩ := by
      conv_lhs => rw [hk]
      simp [pow_add, pow_mul, hq4]
    have hd : red4 D = (⟨1,1⟩ : Q) := rfl
    have hg : (red4 (D * (⟨a,b⟩ : G)^p)).im = 1 := by
      change (((D * (⟨a,b⟩ : G)^p).im : ℤ) : ZMod 4) = 1
      rw [h]
      norm_num
    rw [map_mul, map_pow, hd, show red4 (⟨a,b⟩ : G) = (⟨a,b⟩ : Q) by rfl, hw] at hg
    have hpos : (b : ZMod 4) + a = 1 := by simpa using hg
    rcases hs with hs|hs
    · exact hs
    · have hn : (a : ZMod 4) + b = -1 := by simpa using congrArg (fun n : ℤ => (n : ZMod 4)) hs
      have hpos' : (a : ZMod 4) + b = 1 := by simpa [add_comm] using hpos
      have hf : (1 : ZMod 4) = -1 := hpos'.symm.trans hn
      exact ((by decide : (1 : ZMod 4) ≠ -1) hf).elim
  · right
    refine ⟨hr, ?_⟩
    have ha4 : (a : ZMod 4) - b = 1 ∨ (a : ZMod 4) - b = -1 := by
      rcases hs with hh|hh
      · left; simpa using congrArg (fun n : ℤ => (n : ZMod 4)) hh
      · right; simpa using congrArg (fun n : ℤ => (n : ZMod 4)) hh
    obtain ⟨hq4,hq3⟩ := axis_mod4 (a : ZMod 4) (b : ZMod 4) (Or.inr (Or.inr ha4))
    have hk : p = 4 * (p/4) + 3 := by omega
    have hw : (⟨a,b⟩ : Q)^p = ⟨a,-b⟩ := by
      conv_lhs => rw [hk]
      simp [pow_add, pow_mul, hq4, hq3]
    have hd : red4 D = (⟨1,1⟩ : Q) := rfl
    have hg : (red4 (D * (⟨a,b⟩ : G)^p)).im = 1 := by
      change (((D * (⟨a,b⟩ : G)^p).im : ℤ) : ZMod 4) = 1
      rw [h]
      norm_num
    rw [map_mul, map_pow, hd, show red4 (⟨a,b⟩ : G) = (⟨a,b⟩ : Q) by rfl, hw] at hg
    have hpos : (a : ZMod 4) - b = 1 := by
      simpa [sub_eq_add_neg, add_comm] using hg
    rcases hs with hs|hs
    · exact hs
    · have hn : (a : ZMod 4) - b = -1 := by simpa using congrArg (fun n : ℤ => (n : ZMod 4)) hs
      have hf : (1 : ZMod 4) = -1 := hpos.symm.trans hn
      exact ((by decide : (1 : ZMod 4) ≠ -1) hf).elim

end GaussNormalize


namespace GaussianLift
variable {R : Type} [CommRing R]

/-- For even P, repeated squaring preserves the linear term modulo a stronger ideal. -/
theorem lift_pow2 (P : R) (he : (2 : R) ∣ P) (r : ℕ) :
    ∃ Z : R, (1 + P) ^ ((2 : ℕ) ^ (r+1)) =
      1 + (2 : R) ^ (r+1) * P + (2 : R) ^ r * P^2 * Z := by
  obtain ⟨v, hv⟩ := he
  induction r with
  | zero =>
    refine ⟨1, ?_⟩
    norm_num
    ring
  | succ r ih =>
    obtain ⟨Z,hZ⟩ := ih
    refine ⟨Z + 2^(r+1) * (1 + v*Z)^2, ?_⟩
    rw [show r+1+1 = (r+1)+1 by rfl, pow_succ (2 : ℕ) (r+1), pow_mul, hZ]
    have hfac : (2 : R)^(r+1)*P + (2 : R)^r*P^2*Z =
        (2 : R)^(r+1)*P*(1+v*Z) := by rw [hv, pow_succ]; ring
    rw [add_assoc, hfac]
    rw [show (2 : R) ^ (r+1+1) = (2 : R)^(r+1)*2 by rw [pow_succ]]
    calc
      _ = 1 + 2 * ((2 : R)^(r+1) * P + (2 : R)^r*P^2*Z)
          + ((2 : R)^(r+1)*P*(1+v*Z))^2 := by rw [hfac]; ring
      _ = _ := by ring

theorem lift_pow2_mul (P : R) (he : (2 : R) ∣ P) (r m : ℕ) :
    ∃ Z : R, (1 + P) ^ ((2 : ℕ) ^ (r+1) * m) =
      1 + ((2 : R) ^ (r+1) * m) * P + (2 : R) ^ r * P^2 * Z := by
  obtain ⟨Z,hZ⟩ := lift_pow2 P he r
  let A : R := 2^(r+1)*P + 2^r*P^2*Z
  have hA : (1+P)^(2^(r+1)) = 1+A := by rw [hZ]; dsimp [A]; ring
  obtain ⟨q,hq⟩ := sq_dvd_add_pow_sub_sub A (1 : R) m
  rw [one_pow, one_pow, one_mul] at hq
  refine ⟨(m : R)*Z + (2 : R)^r*(2+P*Z)^2*q, ?_⟩
  rw [pow_mul, hA]
  have hAsq : A^2 = (2 : R)^r * P^2 * ((2 : R)^r*(2+P*Z)^2) := by
    dsimp [A]
    rw [pow_succ]
    ring
  calc
    _ = 1+A*m+A^2*q := by linear_combination hq
    _ = _ := by
      rw [hAsq]
      dsimp [A]
      ring

end GaussianLift


namespace GaussOddThree
private abbrev G := GaussianInt
private def D : G := ⟨1,1⟩
private def I : G := ⟨0,1⟩

theorem norm_one_even_coordinate (a : ℤ) (n : ℕ) (hp : n % 4 = 3) (ha : Even a)
    (h : (D * (⟨a,a-1⟩ : G)^n).im = 1) :
    (⟨a,a-1⟩ : G).norm = 1 := by
  let w : G := ⟨a,a-1⟩
  let delta : G := (a : G)*D
  have hw : w = -I + delta := by ext <;> simp [w, I, D, delta] <;> ring
  have hi4 : (-I)^4 = (1 : G) := by decide
  have hi3 : (-I)^3 = I := by decide
  have hi2 : (-I)^2 = (-1 : G) := by decide
  have hn : n = 4 * (n/4) + 3 := by omega
  have hn' : n - 1 = 4 * (n/4) + 2 := by omega
  have hpow : (-I)^n = I := by conv_lhs => rw [hn]; simp [pow_add, pow_mul, hi4, hi3]
  have hpow' : (-I)^(n-1) = (-1 : G) := by
    rw [hn']; simp [pow_add, pow_mul, hi4, hi2]
  obtain ⟨q,hq⟩ := sq_dvd_add_pow_sub_sub delta (-I) n
  rw [← hw, hpow, hpow'] at hq
  have hwq : w^n = I - ((a : G) * (n : G))*D + ((2*a^2 : ℤ) : G) * (I*q) := by
    have hd2 : D^2 = (2 : G)*I := by decide
    have hv : delta^2 = ((2*a^2 : ℤ) : G) * I := by
      rw [show delta = (a : G)*D by rfl, mul_pow, hd2]
      push_cast
      ring
    linear_combination hq + q*hv
  change (D*w^n).im = 1 at h
  have hD2 : D*D = (2 : G)*I := by decide
  have hi : (D*I).im = 1 := by decide
  have him (k : ℤ) (u : G) : ((k : G)*u).im = k*u.im := by simp
  have hlinear : D*w^n = D*I - ((2*a*(n : ℤ) : ℤ) : G)*I +
      ((2*a^2 : ℤ) : G)*(D*(I*q)) := by
    rw [hwq]
    push_cast
    linear_combination -((a : G)*(n : G))*hD2
  rw [hlinear] at h
  simp only [Zsqrtd.im_add, Zsqrtd.im_sub, hi, him, show I.im = 1 by rfl, mul_one] at h
  have hh : 2 * a * (n : ℤ) = (2*a^2) * (D*(I*q)).im := by linarith only [h]
  by_cases haz : a=0
  · norm_num [Zsqrtd.norm, haz]
  · have hz : (2*a) ≠ 0 := by exact mul_ne_zero (by decide) haz
    have hcancel : (n : ℤ) = a * (D*(I*q)).im := by
      apply mul_left_cancel₀ hz
      convert hh using 1 <;> ring
    have hnen : (n : ℤ) % 2 = 1 := by omega
    obtain ⟨k,hk⟩ := ha
    rw [hk] at hcancel
    have hc : (n : ℤ) = 2 * (k*(D*(I*q)).im) := by rw [hcancel]; ring
    omega

theorem norm_one_three_axis (a b : ℤ) (n : ℕ) (hp : n % 4 = 3) (hab : a-b=1)
    (h : (D * (⟨a,b⟩ : G)^n).im = 1) : (⟨a,b⟩ : G).norm = 1 := by
  by_cases ha : Even a
  · have hs : b = a-1 := by omega
    subst b
    exact norm_one_even_coordinate a n hp ha h
  · have hb : Even (-b) := by rw [Int.even_iff] at *; omega
    have hswap : (⟨-b,-a⟩ : G) = (-I) * star (⟨a,b⟩ : G) := by ext <;> simp [I]
    have hi4 : (-I)^4 = (1 : G) := by decide
    have hi3 : (-I)^3 = I := by decide
    have hpow : (-I)^n = I := by
      have hh : n = 4*(n/4)+3 := by omega
      conv_lhs => rw [hh]
      simp [pow_add, pow_mul, hi4, hi3]
    have hdi : D*I = -star D := by decide
    have heq : D * (⟨-b,-a⟩ : G)^n = -star (D * (⟨a,b⟩ : G)^n) := by
      rw [hswap, mul_pow, hpow, ← mul_assoc, hdi, star_mul, star_pow, neg_mul, mul_comm]
    have h' : (D * (⟨-b,-a⟩ : G)^n).im = 1 := by
      rw [heq, Zsqrtd.im_neg, Zsqrtd.im_star, neg_neg]
      exact h
    have hs : -a = -b-1 := by omega
    rw [hs] at h'
    have hn := norm_one_even_coordinate (-b) n hp hb h'
    rw [← hs] at hn
    change (-b)*(-b) - (-1 : ℤ)*(-a)*(-a) = 1 at hn
    change a*a - (-1 : ℤ)*b*b = 1
    nlinarith

end GaussOddThree


namespace OddOneCoeffs
abbrev G := GaussianInt

def C : G := ⟨-1,-1⟩
def E : G := ⟨-1,1⟩

theorem c_fourth (a : ℤ) :
    ∃ K : G, (1+(a : G)*C)^4 - 1 = ((4*a : ℤ) : G)*K := by
  have h2 : C^2 = (2 : G)*(⟨0,1⟩ : G) := by decide
  have h4 : C^4 = (-4 : G) := by decide
  refine ⟨C + (3 : G)*(a : G)*(⟨0,1⟩ : G) + (a : G)^2*C^3 - (a : G)^3, ?_⟩
  push_cast
  calc
    _ = 4*(a : G)*C + 6*(a : G)^2*C^2 + 4*(a : G)^3*C^3 + (a : G)^4*C^4 := by ring
    _ = _ := by rw [h2,h4]; ring

theorem coeff_fifth (a : ℤ) :
    (E*(1+(a : G)*C)*((1+(a : G)*C)^4-1)).im = -20*a^2*(a-1)^2 := by
  simp [E,C,pow_succ,Zsqrtd.im_mul,Zsqrtd.re_mul]
  ring

theorem coeff_first (a : ℤ) : (E*(1+(a : G)*C)).im = 1 := by
  simp [E,C,Zsqrtd.im_mul]

end OddOneCoeffs


namespace GaussOddOne
open OddOneCoeffs

private theorem im_expansion (V P K Q Y : G) (a m ell : ℤ)
    (hp : P = ((4*a : ℤ) : G)*K)
    (hy : Y = 1+(m : G)*P+(ell : G)*P^2*Q) :
    (V*Y).im = V.im + m*(V*P).im + (ell*(4*a)^2)*(V*(K^2*Q)).im := by
  have hscalar (n : ℤ) (x : G) : ((n : G)*x).im = n*x.im := by simp
  have heq : V*Y = V + (m : G)*(V*P) +
      ((ell*(4*a)^2 : ℤ) : G)*(V*(K^2*Q)) := by
    rw [hy, hp]
    push_cast
    ring
  rw [heq]
  simp only [Zsqrtd.im_add, hscalar]

private theorem cancel_im_odd (a t s c q : ℤ) (ha0 : a ≠ 0) (hs0 : s ≠ 0)
    (ha : Even a) (ht : Odd t) (hc : Even c)
    (h : 4*s*a^2*(-5*t*(a-1)^2+c*q) = 0) : False := by
  have hfactor : 4*s*a^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hs0) (pow_ne_zero _ ha0)
  have hz : -5*t*(a-1)^2+c*q = 0 := (mul_eq_zero.mp h).resolve_left hfactor
  have hu : Odd (-5*t*(a-1)^2) :=
    ((by decide : Odd (-5 : ℤ)).mul ht).mul ((ha.sub_odd (by decide : Odd (1:ℤ))).pow)
  have hv := hu.add_even (hc.mul_right q)
  rw [hz] at hv
  exact (by decide : ¬ Odd (0 : ℤ)) hv

theorem one_axis_even (a : ℤ) (n : ℕ) (hn : n % 4 = 1) (hn5 : 5 ≤ n)
    (ha : Even a)
    (h : ((⟨1,1⟩ : G) * (⟨a,1-a⟩ : G)^n).im = 1) :
    (⟨a,1-a⟩ : G).norm = 1 := by
  by_cases ha0 : a = 0
  · simp [ha0, Zsqrtd.norm]
  exfalso
  let I : G := ⟨0,1⟩
  let X : G := 1+(a : G)*C
  let P : G := X^4-1
  let V : G := E*X
  let m := n/4
  have hnm : n = 4*m+1 := by dsimp [m]; omega
  have hm0 : m ≠ 0 := by omega
  have hi4 : I^4 = (1 : G) := by decide
  have hi : I^n = I := by
    conv_lhs => rw [hnm]
    simp [pow_add,pow_mul,hi4]
  have hw : (⟨a,1-a⟩ : G) = I*X := by ext <;> simp [I,X,C] <;> ring
  have hE : (⟨1,1⟩ : G)*I = E := by decide
  have hx : X^4 = 1+P := by dsimp [P]; ring
  have hh : (V*(1+P)^m).im = 1 := by
    rw [hw,mul_pow,hi,← mul_assoc,hE] at h
    have heqp : E*X^n = V*(1+P)^m := by
      conv_lhs => rw [hnm]
      rw [pow_add,pow_mul,pow_one,hx]
      dsimp [V]
      ring
    rwa [heqp] at h
  obtain ⟨K,hK⟩ := c_fourth a
  change P = ((4*a : ℤ) : G)*K at hK
  have hv : V.im = 1 := coeff_first a
  have hc : (V*P).im = -20*a^2*(a-1)^2 := coeff_fifth a
  have hP2 : (2 : G) ∣ P := by
    refine ⟨((2*a : ℤ) : G)*K, ?_⟩
    rw [hK]
    push_cast
    ring
  obtain ⟨r,t,ht,hr⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have ht' : Odd (t : ℤ) := by exact_mod_cast ht
  cases r with
  | zero =>
      have hm : m = t := by simpa using hr
      obtain ⟨Q,hQ⟩ := sq_dvd_add_pow_sub_sub P (1 : G) t
      simp only [one_pow, one_mul] at hQ
      have hY : (1+P)^m = 1+((t : ℤ) : G)*P+((1 : ℤ) : G)*P^2*Q := by
        rw [hm]
        push_cast
        linear_combination hQ
      rw [im_expansion V P K Q _ a t 1 hK hY,hv,hc] at hh
      apply cancel_im_odd a t 1 4 (V*(K^2*Q)).im ha0 (by decide) ha ht' (by decide)
      linear_combination hh
  | succ r =>
      obtain ⟨Q,hQ⟩ := GaussianLift.lift_pow2_mul P hP2 r t
      have hY : (1+P)^m = 1 + (((2 : ℤ)^(r+1)*t : ℤ) : G)*P +
          (((2 : ℤ)^r : ℤ) : G)*P^2*Q := by
        rw [hr]
        push_cast
        exact hQ
      rw [im_expansion V P K Q _ a (2^(r+1)*t) (2^r) hK hY,hv,hc] at hh
      apply cancel_im_odd a t (2^(r+1)) 2 (V*(K^2*Q)).im ha0
        (pow_ne_zero _ (by decide)) ha ht' (by decide)
      rw [pow_succ (2 : ℤ) r] at hh ⊢
      linear_combination hh


theorem one_axis (a b : ℤ) (n : ℕ) (hp : n % 4 = 1) (hp5 : 5 ≤ n) (hab : a+b=1)
    (h : ((⟨1,1⟩ : G) * (⟨a,b⟩ : G)^n).im = 1) : (⟨a,b⟩ : G).norm = 1 := by
  by_cases ha : Even a
  · have hs : b = 1-a := by omega
    subst b
    exact one_axis_even a n hp hp5 ha h
  · let D : G := ⟨1,1⟩
    let I : G := ⟨0,1⟩
    have hb : Even b := by rw [Int.even_iff] at *; omega
    have hswap : (⟨b,a⟩ : G) = I * star (⟨a,b⟩ : G) := by ext <;> simp [I]
    have hi4 : I^4 = (1 : G) := by decide
    have hpow : I^n = I := by
      have hh : n = 4*(n/4)+1 := by omega
      conv_lhs => rw [hh]
      simp [pow_add, pow_mul, hi4]
    have hdi : D*I = -star D := by decide
    have heq : D * (⟨b,a⟩ : G)^n = -star (D * (⟨a,b⟩ : G)^n) := by
      rw [hswap, mul_pow, hpow, ← mul_assoc, hdi, star_mul, star_pow, neg_mul, mul_comm]
    have h' : (D * (⟨b,a⟩ : G)^n).im = 1 := by
      rw [heq, Zsqrtd.im_neg, Zsqrtd.im_star, neg_neg]
      exact h
    have hs : a = 1-b := by omega
    rw [hs] at h'
    have hn := one_axis_even b n hp hp5 hb h'
    rw [← hs] at hn
    change b*b - (-1 : ℤ)*a*a = 1 at hn
    change a*a - (-1 : ℤ)*b*b = 1
    nlinarith

/-- The entire odd-exponent Gaussian coefficient branch, requiring no primality. -/
theorem odd_norm_one (p : ℕ) (w : G) (hp : Odd p) (hp5 : 5 ≤ p)
    (h : ((⟨1,1⟩ : G) * w ^ p).im = 1) : w.norm = 1 := by
  obtain ⟨a,b⟩ := w
  rcases GaussNormalize.gaussian_axis_normalized a b p hp h with h1 | h3
  · exact one_axis a b p h1.1 hp5 h1.2 h
  · exact GaussOddThree.norm_one_three_axis a b p h3.1 h3.2 h

end GaussOddOne

theorem OMA.solution : OMA.R_oeis_a323748_R1_H2_R1.H2 := by
  intro p w hp hp11 hw
  exact GaussOddOne.odd_norm_one p w (hp.odd_of_ne_two (by omega)) (by omega) hw
