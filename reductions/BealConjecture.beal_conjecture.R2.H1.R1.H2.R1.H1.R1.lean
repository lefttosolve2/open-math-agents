import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1
import Mathlib.Data.Nat.Factors
import Mathlib

-- Credit: @Cylonyx

/-!
# Odd prime support in the coprime-exponent case

With an even base first and both bases greater than one, each summand
has an odd prime divisor because neither base is a power of two.
The two odd primes differ from each other and from the output prime.
The even base contributes the prime two as well.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1

private theorem odd_prime_dvd {n : ℕ} (hn : 1 < n)
    (hpow : ¬ ∃ j : ℕ, 0 < j ∧ n = 2 ^ j) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ Odd q := by
  rcases n.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨j, hj⟩ | h
  · have hj0 : 0 < j := by
      by_contra! h
      have hz : j = 0 := by omega
      simp [hz] at hj
      omega
    exact False.elim (hpow ⟨j, hj0, hj⟩)
  · exact h

private theorem no_output_prime_dvd {a b x y p k : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hk : k ≠ 0) (hab : a.Coprime b)
    (heq : a ^ x + b ^ y = p ^ k) : ¬ p ∣ a := by
  intro hpa
  have hsum : p ∣ a ^ x + b ^ y := by
    rw [heq]
    exact dvd_pow (dvd_refl p) hk
  have hpb := hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hpa hx)).mp hsum)
  exact (hp.coprime_iff_not_dvd.mp (hab.coprime_dvd_left hpa)) hpb

/- Lebesgue’s square-plus-one proof, using the Gaussian argument adapted
   in PR #221976 from the earlier quartic treatment in PR #33118. -/
namespace SquarePlusOne

open Zsqrtd

private theorem fourth_of_unit (e : GaussianIntˣ) : (e:GaussianInt)^4=1 := by
  have prove (v : GaussianInt) (h : IsUnit v) : v^4=1 := by
    obtain ⟨a,b⟩ := v
    have n := (norm_eq_one_iff' (by decide) (⟨a,b⟩:GaussianInt)).mpr h
    change a*a-(-1)*b*b=1 at n
    have al : -1≤a := by nlinarith [sq_nonneg b]
    have ar : a≤1 := by nlinarith [sq_nonneg b]
    have bl : -1≤b := by nlinarith [sq_nonneg a]
    have br : b≤1 := by nlinarith [sq_nonneg a]
    interval_cases a <;> interval_cases b <;> norm_num at n <;> decide
  exact prove e e.isUnit

private theorem gaussian_square_plus_one_root {x y k : ℕ} (hy : Odd y) (hk : Odd k)
    (he : x ^ 2 + 1 = y ^ k) :
    ∃ w : GaussianInt, w ^ k = ⟨1, (x : ℤ)⟩ := by
  let _ := IsBezout.toGCDDomain GaussianInt
  let z : GaussianInt := ⟨1, (x : ℤ)⟩
  have hcop : IsCoprime ((y : GaussianInt) ^ k) 2 := by
    have hc := (Nat.coprime_two_right.mpr hy).isCoprime
    simpa using (hc.pow_left (m := k)).map (Int.castRingHom GaussianInt)
  have hnorm : z.norm = (y : ℤ) ^ k := by
    have h : (x : ℤ) ^ 2 + 1 = (y : ℤ) ^ k := by exact_mod_cast he
    simp only [norm_def, z]
    linear_combination h
  have hfac : z * star z = (y : GaussianInt) ^ k := by
    rw [← norm_eq_mul_conj, hnorm, Int.cast_pow]
    rfl
  have hsum : z + star z = 2 := by
    apply Zsqrtd.ext <;> simp [z]
  have hrel : IsRelPrime z (star z) := by
    intro d hd hs
    apply hcop.isRelPrime
    · rw [← hfac]
      exact hd.trans (dvd_mul_right _ _)
    · exact hsum ▸ dvd_add hd hs
  obtain ⟨d, e, heq⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hrel) hfac
  refine ⟨d * (e : GaussianInt) ^ k, ?_⟩
  have heroot : ((e : GaussianInt) ^ k) ^ k = e := by
    obtain ⟨j, rfl⟩ := hk
    rw [← pow_mul, show (2*j+1)*(2*j+1) = 4*(j*j+j)+1 by ring,
      pow_succ, pow_mul, fourth_of_unit, one_pow, one_mul]
  simpa only [mul_pow, heroot, z] using heq

private theorem re_dvd_odd_pow_re (z : GaussianInt) (k : ℕ) :
    z.re ∣ (z ^ (2 * k + 1)).re := by
  have hi : z.re ∣ (z ^ (2 * k)).im := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, im_mul, pow_two, im_mul]
      exact dvd_add (dvd_mul_of_dvd_right
        (dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)) _) (dvd_mul_of_dvd_left ih _)
  rw [pow_succ, re_mul]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _)

private theorem mul_coords (a b c d : ℤ) :
    Zsqrtd.mk (d := -1) a b * Zsqrtd.mk (d := -1) c d =
      Zsqrtd.mk (d := -1) (a*c-b*d) (a*d+b*c) := by
  apply Zsqrtd.ext <;> dsimp
  ring

/-- Squaring doubles the scale of the first nonzero real correction. Its
coefficient stays odd, which prevents cancellation in the last multiplication. -/
private theorem even_power_shape (h : ℤ) (k : ℕ) (hk : 0 < k) :
    ∃ s a b : ℤ, 0 < s ∧ (Zsqrtd.mk (d := -1) 1 (2*h))^(2*k) =
      Zsqrtd.mk (d := -1) (1+4*s*h^2*(2*a+1)) (4*s*h*b) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases one : k=1
    · subst k
      refine ⟨1,-1,1,by decide,?_⟩
      rw [show 2*1=2 by decide,sq (Zsqrtd.mk (d := -1) 1 (2*h)),mul_coords]
      apply Zsqrtd.ext <;> dsimp <;> ring
    · let m := k/2
      have hm : 0 < m := by dsimp [m]; omega
      obtain ⟨s,a,b,hs,old⟩ := ih m (by dsimp [m]; omega) hm
      let A := a+s*(h^2*(2*a+1)^2-b^2)
      let B := b*(1+4*s*h^2*(2*a+1))
      have dbl : (Zsqrtd.mk (d := -1) 1 (2*h))^(2*(2*m)) =
          Zsqrtd.mk (d := -1) (1+4*(2*s)*h^2*(2*A+1)) (4*(2*s)*h*B) := by
        rw [show 2*(2*m)=(2*m)*2 by omega,pow_mul,old,sq,mul_coords]
        dsimp [A,B]
        congr 1 <;> ring
      have halves : k=2*m ∨ k=2*m+1 := by dsimp [m]; omega
      rcases halves with eq | eq
      · exact ⟨2*s,A,B,by omega,eq ▸ dbl⟩
      · refine ⟨1,s*(2*A+1)*(1-4*h^2)-1-4*s*B,
            1+8*s*h^2*(2*A+1)+2*s*B*(1-4*h^2),by decide,?_⟩
        rw [show 2*k=2*(2*m)+2 by omega, pow_add, dbl,
          sq (Zsqrtd.mk (d := -1) 1 (2*h)), mul_coords, mul_coords]
        congr 1 <;> ring

private theorem odd_power_real {h : ℤ} (hh : h ≠ 0) {k : ℕ} (hk : 0 < k) :
    let w := (Zsqrtd.mk (d := -1) 1 (2*h))^(2*k+1)
    w.re ≠ 1 ∧ w.re ≠ -1 := by
  obtain ⟨s,a,b,hs,shape⟩ := even_power_shape h k hk
  rw [pow_succ,shape,mul_coords]
  dsimp
  have hn : 2*a+1-2*b ≠ 0 := by omega
  have realpart : (1+4*s*h^2*(2*a+1))*1-4*s*h*b*(2*h) =
      1+4*(s*h^2*(2*a+1-2*b)) := by ring
  rw [realpart]
  have : s*h^2*(2*a+1-2*b) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) (pow_ne_zero _ hh)) hn
  omega

/-- A nonzero even square plus one cannot equal an odd power of an odd base. -/
theorem square_plus_one_ne_odd_pow {x y n : ℕ} (hx : 0 < x) (ex : Even x)
    (hy : Odd y) (hn : 2 < n) (odd : Odd n) : x ^ 2 + 1 ≠ y ^ n := by
  intro he
  obtain ⟨z, power⟩ := gaussian_square_plus_one_root hy odd he
  obtain ⟨k,pk⟩ := odd
  have hk : 0<k := by omega
  have hz : z ^ (2*k+1) = Zsqrtd.mk (d := -1) 1 (x : ℤ) := by
    simpa only [pk] using power
  have div : z.re ∣ 1 := by simpa only [hz] using re_dvd_odd_pow_re z k
  have signs := Int.isUnit_iff.mp (isUnit_of_dvd_one div)
  have norm : z.norm^(2*k+1) = 1+(x:ℤ)^2 := by
    change (Zsqrtd.normMonoidHom z)^(2*k+1) = _
    rw [←map_pow,hz]
    change 1*1-(-1:ℤ)*(x:ℤ)*(x:ℤ) = _
    ring
  have normOdd : Odd z.norm := (Int.odd_pow' (by omega : 2*k+1 ≠ 0)).mp (by
    obtain ⟨j,hj⟩ := ex
    rw [norm,hj]
    exact ⟨2*(j:ℤ)^2,by push_cast; ring⟩)
  have eb : Even z.im := by
    obtain ⟨j,even | odd⟩ := Int.even_or_odd' z.im
    · exact ⟨j,by omega⟩
    · obtain ⟨t,ht⟩ := normOdd
      change z.re*z.re-(-1)*z.im*z.im=2*t+1 at ht
      rcases signs with unit | unit <;> rw [unit,odd] at ht <;> ring_nf at ht <;> omega
  obtain ⟨h,hh⟩ := eb
  have him : z.im=2*h := by omega
  have hne : h ≠ 0 := by
    rintro rfl
    have zeq : z=(z.re:GaussianInt) := Zsqrtd.ext (by simp) (by simp [him])
    have bad := congrArg Zsqrtd.im hz
    rw [zeq,←Int.cast_pow,Zsqrtd.im_intCast] at bad
    change 0=(x:ℤ) at bad
    omega
  rcases signs with pos | neg
  · have zeq : z=Zsqrtd.mk (d := -1) 1 (2*h) := Zsqrtd.ext pos him
    exact (odd_power_real hne hk).1 (by rw [←zeq,hz])
  · have zeq : -z=Zsqrtd.mk (d := -1) 1 (2*(-h)) :=
      Zsqrtd.ext (by change -z.re=1; omega) (by change -z.im=2*(-h); omega)
    apply (odd_power_real (neg_ne_zero.mpr hne) hk).2
    rw [←zeq,(show Odd (2*k+1) from ⟨k,rfl⟩).neg_pow,hz]
    rfl

end SquarePlusOne

private theorem even_output_exp_of_even_base_and_exp {a c x z : ℕ}
    (ha : 0 < a) (hae : Even a) (hx : 0 < x) (hxe : Even x)
    (hz : 2 < z) (he : a ^ x + 1 = c ^ z) : Even z := by
  rcases Nat.even_or_odd z with hze | hzo
  · exact hze
  exfalso
  obtain ⟨m, hm⟩ := hxe
  have hmpos : 0 < m := by omega
  have hEq : (a ^ m) ^ 2 + 1 = c ^ z := by
    rw [← pow_mul, show m * 2 = x by omega]
    exact he
  have hOdd : Odd (c ^ z) := by
    rw [← he]
    obtain ⟨d, hd⟩ := hae.pow_of_ne_zero hx.ne'
    exact ⟨d, by omega⟩
  have hco : Odd c := by
    rcases Nat.even_or_odd c with hce | hco
    · have hEvenMod := Nat.even_iff.mp (hce.pow_of_ne_zero (show z ≠ 0 by omega))
      have hOddMod := Nat.odd_iff.mp hOdd
      omega
    · exact hco
  exact SquarePlusOne.square_plus_one_ne_odd_pow
    (pow_pos ha m) (hae.pow_of_ne_zero hmpos.ne') hco hz hzo hEq

/-- The unit odd summand. -/
def H1 : Prop :=
  ∀ {a x p k : ℕ}, 0 < a → Even a → 2 < x → 2 < k →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → 2 < p → p.Prime →
    (Even x → Even k) → a ^ x + 1 ≠ p ^ k

/-- The nonunit case, with two distinct odd primes other than the output prime. -/
def H2 : Prop :=
  ∀ {a b x y p k : ℕ}, 1 < a → 1 < b → 2 < x → 2 < y → 2 < k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → Nat.Coprime x y →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ Odd q ∧ Odd r ∧ q ∣ a ∧ r ∣ b ∧
      q ≠ r ∧ q ≠ p ∧ r ≠ p) → a ^ x + b ^ y ≠ p ^ k

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro hunit hnonunit a b x y p k ha hb hx hy hk hab hae hbo ha2 hb2 hp2 hp hxy heq
  by_cases hb1 : b = 1
  · subst b
    have hu : a ^ x + 1 = p ^ k := by simpa only [one_pow] using heq
    exact hunit ha hae hx hk ha2 hp2 hp
      (fun hxe => even_output_exp_of_even_base_and_exp ha hae (by omega) hxe hk hu) hu
  have ha1 : 1 < a := by
    have heven := Nat.even_iff.mp hae
    omega
  have hb_gt : 1 < b := by omega
  obtain ⟨q, hq, hqa, hqo⟩ := odd_prime_dvd ha1 ha2
  obtain ⟨r, hr, hrb, hro⟩ := odd_prime_dvd hb_gt hb2
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hpa := no_output_prime_dvd hp hx0 hk0 hab heq
  have heq_swap : b ^ y + a ^ x = p ^ k := (Nat.add_comm _ _).trans heq
  have hpb := no_output_prime_dvd hp hy0 hk0 hab.symm heq_swap
  have hqr : q ≠ r := by
    rintro rfl
    exact (hq.coprime_iff_not_dvd.mp (hab.coprime_dvd_left hqa)) hrb
  have hqp : q ≠ p := fun h => hpa (h ▸ hqa)
  have hrp : r ≠ p := fun h => hpb (h ▸ hrb)
  exact hnonunit ha1 hb_gt hx hy hk hab hae hbo ha2 hb2 hp2 hp hxy
    ⟨q, r, hq, hr, hqo, hro, hqa, hrb, hqr, hqp, hrp⟩ heq

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H1_R1
