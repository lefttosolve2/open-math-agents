import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @Cylonyx

/-!
# Mixed quartic equations with an equal cross-side exponent

When the output and odd summand have the same prime exponent, the
difference of powers is a fourth power. If the prime exponent does
not divide the base difference, the linear and geometric factors are
coprime and both must be fourth powers. If the prime divides the
difference, moving the single copy of the prime out of the cofactor
leaves two coprime fourth powers.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1

open Finset

private theorem cofactor_prime {c d p l : ℕ} (hlt : d < c) (hdc : d.Coprime c)
    (hp : p.Prime) (hl : l.Prime) (hld : l ∣ c - d)
    (hlQ : l ∣ ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) : l = p := by
  have hmod : d ≡ c [MOD l] := (Nat.modEq_iff_dvd' hlt.le).mpr hld
  have hsum : (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) ≡ p * d ^ (p - 1) [MOD l] := by
    have hterms := Nat.ModEq.sum (s := range p)
      (fun i _ => (hmod.symm.pow i).mul_right (d ^ (p - 1 - i)))
    have hself : (∑ i ∈ range p, d ^ i * d ^ (p - 1 - i)) = p * d ^ (p - 1) :=
      geom_sum₂_self d p
    rw [hself] at hterms
    exact hterms
  have hdiv := (hsum.dvd_iff (dvd_refl l)).mp hlQ
  rcases hl.dvd_mul.mp hdiv with hlp | hldp
  · exact (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp
  · have hd := hl.dvd_of_dvd_pow hldp
    have hc : l ∣ c := by
      simpa only [Nat.sub_add_cancel hlt.le] using Nat.dvd_add hld hd
    exact ((hl.coprime_iff_not_dvd.mp (hdc.coprime_dvd_left hd)) hc).elim

-- Use the same finite-field order argument as the accepted even quartic reduction.
private theorem cofactor_support {c d p l : ℕ} (hlt : d < c) (hdc : d.Coprime c)
    (hp : p.Prime) (hpo : Odd p) (hl : l.Prime) (hlp : l ≠ p)
    (hlQ : l ∣ ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) : 2 * p ∣ l - 1 := by
  let Q := ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)
  have : Fact l.Prime := ⟨hl⟩
  have : Fact p.Prime := ⟨hp⟩
  have hprod : d ^ p + Q * (c - d) = c ^ p := by
    rw [geom_sum₂_mul_of_ge hlt.le p, Nat.add_sub_of_le (Nat.pow_le_pow_left hlt.le p)]
  have hpow : (d : ZMod l) ^ p = (c : ZMod l) ^ p := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod l)) hprod
    have hzero : (Q : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff Q l).2 hlQ
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hzero, zero_mul, add_zero] using hcast
  have hd : (d : ZMod l) ≠ 0 := by
    intro hz
    have hcz : (c : ZMod l) = 0 := by
      by_contra h
      exact (pow_ne_zero p h) (by simpa [hz, hp.ne_zero] using hpow.symm)
    exact (hl.coprime_iff_not_dvd.mp (hdc.coprime_dvd_left
      ((ZMod.natCast_eq_zero_iff d l).1 hz))) ((ZMod.natCast_eq_zero_iff c l).1 hcz)
  have hc : (c : ZMod l) ≠ 0 := by
    intro hz
    exact (pow_ne_zero p hd) (by simpa [hz, hp.ne_zero] using hpow)
  have hneq : (d : ZMod l) ≠ (c : ZMod l) := by
    intro he
    have hcast := congrArg (fun n : ℕ => (n : ZMod l)) (Nat.sub_add_cancel hlt.le)
    rw [Nat.cast_add, ← he] at hcast
    have hzero : ((c - d : ℕ) : ZMod l) = 0 := by linear_combination hcast
    exact hlp (cofactor_prime hlt hdc hp hl ((ZMod.natCast_eq_zero_iff _ _).1 hzero) hlQ)
  have hratio : ((d : ZMod l) / (c : ZMod l)) ^ p = 1 := by
    rw [div_pow, hpow, div_self (pow_ne_zero _ hc)]
  have hord : orderOf ((d : ZMod l) / (c : ZMod l)) = p :=
    orderOf_eq_prime hratio (fun h => hneq ((div_eq_one_iff_eq hc).1 h))
  have hdvd : p ∣ l - 1 :=
    hord ▸ ZMod.orderOf_dvd_card_sub_one (div_ne_zero hd hc)
  have hl2 : l ≠ 2 := by
    intro h
    simp [h, hp.not_dvd_one] at hdvd
  obtain ⟨k, hk⟩ := hl.odd_of_ne_two hl2
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr hpo.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (⟨k, by omega⟩ : 2 ∣ l - 1) hdvd

private theorem coprime_power_factors {x y e q : ℕ} (hq : 0 < q) (hcop : x.Coprime y)
    (he : x * y = e ^ q) :
    ∃ s t : ℕ, s.Coprime t ∧ e = s * t ∧ x = s ^ q ∧ y = t ^ q := by
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hcop) he
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hcop.symm)
    (by simpa only [mul_comm] using he : y * x = e ^ q)
  have hst : s.Coprime t := by
    rw [hs, ht] at hcop
    exact (Nat.coprime_pow_right_iff hq s t).mp
      ((Nat.coprime_pow_left_iff hq s (t ^ q)).mp hcop)
  have hest : e = s * t := by
    apply (Nat.pow_left_inj hq.ne').mp
    rw [mul_pow, ← hs, ← ht, he]
  exact ⟨s, t, hst, hest, hs, ht⟩

private theorem ramified_factors {c d e p q : ℕ} (hlt : d < c) (hdc : d.Coprime c)
    (hp : p.Prime) (hq : 0 < q)
    (he : (c - d) * (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = e ^ q)
    (hv : padicValNat p (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = 1) :
    ∃ s t : ℕ, s.Coprime t ∧ ¬ p ∣ t ∧ e = p * s * t ∧
      c - d = p ^ (q - 1) * s ^ q ∧
      (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = p * t ^ q := by
  let Q := ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)
  have : Fact p.Prime := ⟨hp⟩
  have hpQ : p ∣ Q := dvd_of_one_le_padicValNat (by simpa [Q, hv])
  have hQ : p * (Q / p) = Q := Nat.mul_div_cancel' hpQ
  have hval : padicValNat p (Q / p) = 0 := by
    rw [padicValNat.div hpQ]
    simp [Q, hv]
  have hQdiv : Q / p ≠ 0 := by
    intro h
    have hzero : Q = 0 := by simpa [h] using hQ.symm
    simp [Q, hzero] at hv
  have hnp : ¬ p ∣ Q / p := by
    intro h
    exact (by simpa [hval] using one_le_padicValNat_of_dvd hQdiv h : False)
  have hcop : (p * (c - d)).Coprime (Q / p) := by
    apply Nat.coprime_of_dvd
    intro l hl hlD hlQ
    have hlQ' : l ∣ Q := hQ ▸ hlQ.mul_left p
    rcases hl.dvd_mul.mp hlD with hlp | hld
    · exact hnp (((Nat.prime_dvd_prime_iff_eq hl hp).mp hlp) ▸ hlQ)
    · exact hnp (cofactor_prime hlt hdc hp hl hld hlQ' ▸ hlQ)
  have hmul : (p * (c - d)) * (Q / p) = e ^ q := by
    rw [mul_comm p (c - d), mul_assoc, hQ]
    exact he
  obtain ⟨w, t, hwt, hew, hw, ht⟩ := coprime_power_factors hq hcop hmul
  obtain ⟨s, hws⟩ := hp.dvd_of_dvd_pow (hw ▸ dvd_mul_right p (c - d))
  have hst : s.Coprime t := hwt.coprime_dvd_left ⟨p, by rw [hws, mul_comm]⟩
  have hpt : ¬ p ∣ t := fun h => hnp (ht.symm ▸ dvd_pow h hq.ne')
  have hlin : c - d = p ^ (q - 1) * s ^ q := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [hw, hws, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hq]
  exact ⟨s, t, hst, hpt, by rwa [hws] at hew, hlin, by
    change Q = p * t ^ q
    rw [← hQ, ht]⟩


private theorem lt_top {A B C x y z : ℕ} (hB : 0 < B) (heq : A ^ x + B ^ y = C ^ z) :
    A ^ x < C ^ z := by
  have : 0 < B ^ y := pow_pos hB _
  omega

private theorem base_prod_bound {A B C x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (heq : A ^ x + B ^ y = C ^ z) :
    (A * B * C) ^ (x * y) < C ^ (z * y + z * x + x * y) := by
  have hAx : A ^ x < C ^ z := lt_top hB heq
  have hBy : B ^ y < C ^ z := by
    have : 0 < A ^ x := pow_pos hA _
    omega
  have h1 : A ^ (x * y) < C ^ (z * y) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hAx hy.ne'
  have h2 : B ^ (x * y) < C ^ (z * x) := by
    rw [Nat.mul_comm x y, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hBy hx.ne'
  calc (A * B * C) ^ (x * y)
      = A ^ (x * y) * B ^ (x * y) * C ^ (x * y) := by rw [mul_pow, mul_pow]
    _ < C ^ (z * y) * C ^ (z * x) * C ^ (x * y) := by
        have hCpos : 0 < C ^ (x * y) := pow_pos hC _
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h1 h2) le_rfl hCpos
    _ = C ^ (z * y + z * x + x * y) := by rw [← pow_add, ← pow_add]

private theorem square_product_lt {a b c x y z : ℕ}
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hP : (a * b * c) ^ (x * y) < c ^ (z * y + z * x + x * y))
    (hbound : 2 * (x * y + x * z + y * z) ≤ x * y * z) :
    (a * b * c) ^ 2 < c ^ z := by
  have hExp : (z * y + z * x + x * y) * 2 ≤ z * (x * y) := by
    nlinarith only [hbound]
  apply (Nat.pow_lt_pow_iff_left (Nat.mul_ne_zero hx.ne' hy.ne')).mp
  calc
    ((a * b * c) ^ 2) ^ (x * y) = ((a * b * c) ^ (x * y)) ^ 2 := pow_right_comm _ _ _
    _ < (c ^ (z * y + z * x + x * y)) ^ 2 := Nat.pow_lt_pow_left hP (by decide)
    _ = c ^ ((z * y + z * x + x * y) * 2) := (pow_mul _ _ _).symm
    _ ≤ c ^ (z * (x * y)) := Nat.pow_le_pow_right hc hExp
    _ = (c ^ z) ^ (x * y) := pow_mul _ _ _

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

/-- Equal cross-side exponents with coprime fourth-power factors. -/
def H1 : Prop :=
  ∀ d e c p : ℕ, 1 < d → 0 < e → 0 < c → d.Coprime e → d.Coprime c → e.Coprime c →
    p.Prime → Odd p → ¬ p ∣ c - d →
    (∃ s t : ℕ, s.Coprime t ∧ e = s * t ∧ c - d = s ^ 4 ∧
      (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = t ^ 4 ∧
      (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1)) →
    d ^ p + e ^ 4 ≠ c ^ p

/-- Equal cross-side exponents with the exponent prime dividing the base difference. -/
def H2 : Prop :=
  ∀ d e c p : ℕ, 1 < d → 0 < e → 0 < c → d.Coprime e → d.Coprime c → e.Coprime c →
    p.Prime → Odd p → p ∣ c - d →
    (∃ s t : ℕ, s.Coprime t ∧ ¬ p ∣ t ∧ e = p * s * t ∧ c - d = p ^ 3 * s ^ 4 ∧
      (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = p * t ^ 4 ∧
      (∀ l : ℕ, l.Prime → l ∣ t → 2 * p ∣ l - 1)) →
    d ^ p + e ^ 4 ≠ c ^ p

/-- The output exponent is different from the odd summand exponent. -/
def H3 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    ((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j.Prime ∧ Odd j ∧ 5 ≤ j)) →
    (r.Prime ∧ Odd r) → r ≠ i → r ≠ j → (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i = 4 → b % 8 = 7) ∧ (j = 4 → a % 8 = 7)) →
    (j = 4 → 1 < a) → (i = 4 → 1 < b) →
    (a * b * c) ^ (i * j) < c ^ (r * j + r * i + i * j) →
    (2 * (i * j + i * r + j * r) ≤ i * j * r → (a * b * c) ^ 2 < c ^ r) →
    a ^ i + b ^ j ≠ c ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1.H2 := by
  intro hunram hram hdiff a b c i j r ha hb hc hab hsig hr hcop hbound hpar hmod heq
  have hr3 : 2 < r := by
    have h2 := hr.1.two_le
    obtain ⟨n, hn⟩ := hr.2
    omega
  have left_nonunit (hj4 : j = 4) : 1 < a := by
    by_contra! h
    have hua : a = 1 := by omega
    have hpair : Even b ∧ Odd c := by
      rcases hpar with ⟨hae, _, _⟩ | ⟨_, hbe, hco⟩ | ⟨_, _, hce⟩
      · exact ((by decide : ¬ Even (1 : ℕ)) (hua ▸ hae)).elim
      · exact ⟨hbe, hco⟩
      · have hres := (hmod hce).2 hj4
        omega
    have he : 1 + b ^ 4 = c ^ r := by simpa only [hua, hj4, one_pow] using heq
    apply SquarePlusOne.square_plus_one_ne_odd_pow (x := b ^ 2)
      (pow_pos hb 2) (hpair.1.pow_of_ne_zero (by decide)) hpair.2 hr3 hr.2
    rw [← pow_mul]
    exact (Nat.add_comm _ _).trans he
  have right_nonunit (hi4 : i = 4) : 1 < b := by
    by_contra! h
    have hub : b = 1 := by omega
    have hpair : Even a ∧ Odd c := by
      rcases hpar with ⟨hae, _, hco⟩ | ⟨_, hbe, _⟩ | ⟨_, _, hce⟩
      · exact ⟨hae, hco⟩
      · exact ((by decide : ¬ Even (1 : ℕ)) (hub ▸ hbe)).elim
      · have hres := (hmod hce).1 hi4
        omega
    have he : a ^ 4 + 1 = c ^ r := by simpa only [hub, hi4, one_pow] using heq
    apply SquarePlusOne.square_plus_one_ne_odd_pow (x := a ^ 2)
      (pow_pos ha 2) (hpair.1.pow_of_ne_zero (by decide)) hpair.2 hr3 hr.2
    rwa [← pow_mul]
  have hsame {d e p : ℕ} (hd : 1 < d) (he : 0 < e) (hde : d.Coprime e)
      (hdc : d.Coprime c) (hec : e.Coprime c) (hp : p.Prime) (hpo : Odd p)
      (heq' : d ^ p + e ^ 4 = c ^ p) : False := by
    have hlt : d < c := by
      by_contra! h
      have hle := Nat.pow_le_pow_left h p
      have hpos := pow_pos he 4
      omega
    let Q := ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)
    have hprod : Q * (c - d) = c ^ p - d ^ p := geom_sum₂_mul_of_ge hlt.le p
    have hmul : (c - d) * Q = e ^ 4 := by
      rw [mul_comm, hprod]
      omega
    by_cases hpdiv : p ∣ c - d
    · have hpc : ¬ p ∣ c := by
        intro h
        have hpd : p ∣ d := by
          simpa only [Nat.sub_sub_self hlt.le] using Nat.dvd_sub h hpdiv
        exact (hp.coprime_iff_not_dvd.mp (hdc.coprime_dvd_left hpd)) h
      have hQ : Q ≠ 0 := by
        intro hzero
        rw [hzero, mul_zero] at hmul
        exact (pow_ne_zero _ he.ne') hmul.symm
      have : Fact p.Prime := ⟨hp⟩
      have hval := padicValNat.pow_sub_pow hpo hlt hpdiv hpc hp.ne_zero
      rw [padicValNat.self hp.one_lt] at hval
      have hvQ : padicValNat p Q = 1 := by
        rw [← hprod, padicValNat.mul hQ (by omega)] at hval
        omega
      obtain ⟨s, t, hst, hpt, het, hs, ht⟩ :=
        ramified_factors hlt hdc hp (by decide : 0 < 4) hmul hvQ
      refine hram d e c p hd he hc hde hdc hec hp hpo hpdiv ⟨s, t, hst, hpt, het, hs, ht, ?_⟩ heq'
      intro l hl hlt'
      have hlp : l ≠ p := fun heq => hpt (heq ▸ hlt')
      exact cofactor_support hlt hdc hp hpo hl hlp
        (ht.symm ▸ (dvd_pow hlt' (by decide : 4 ≠ 0)).mul_left p)
    · have hcop : (c - d).Coprime Q := by
        apply Nat.coprime_of_dvd
        intro l hl hld hlQ
        exact hpdiv (cofactor_prime hlt hdc hp hl hld hlQ ▸ hld)
      obtain ⟨s, t, hst, het, hs, ht⟩ := coprime_power_factors (by decide : 0 < 4) hcop hmul
      refine hunram d e c p hd he hc hde hdc hec hp hpo hpdiv ⟨s, t, hst, het, hs, ht, ?_⟩ heq'
      intro l hl hlt'
      have hlQ : l ∣ Q := ht.symm ▸ dvd_pow hlt' (by decide : 4 ≠ 0)
      have hlp : l ≠ p := by
        intro heq
        have : Fact p.Prime := ⟨hp⟩
        have hz : (Q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff Q p).2 (heq ▸ hlQ)
        have hsum : Q * (c - d) + d ^ p = c ^ p := by
          rw [hprod, Nat.sub_add_cancel (Nat.pow_le_pow_left hlt.le p)]
        have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hsum
        push_cast at hcast
        rw [hz, zero_mul, zero_add, ZMod.pow_card, ZMod.pow_card] at hcast
        exact hpdiv ((Nat.modEq_iff_dvd' hlt.le).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 hcast))
      exact cofactor_support hlt hdc hp hpo hl hlp hlQ
  have hr4 : r ≠ 4 := by
    intro he
    subst r
    exact (by decide : ¬ Odd (4 : ℕ)) hr.2
  by_cases hri : r = i
  · rcases hsig with ⟨_, rfl⟩ | ⟨hi, _⟩
    · subst r
      exact hsame (left_nonunit rfl) hb hab hcop.1 hcop.2 hr.1 hr.2 heq
    · exact hr4 (hri.trans hi)
  by_cases hrj : r = j
  · rcases hsig with ⟨_, hj⟩ | ⟨rfl, _⟩
    · exact hr4 (hrj.trans hj)
    · subst r
      exact hsame (right_nonunit rfl) ha hab.symm hcop.2 hcop.1 hr.1 hr.2 ((Nat.add_comm _ _).trans heq)
  have hpos : 0 < i ∧ 0 < j := by
    rcases hsig with ⟨rfl, rfl⟩ | ⟨rfl, hj, _, _⟩
    · decide
    · exact ⟨by decide, hj.pos⟩
  have hp := base_prod_bound ha hb hc hpos.1 hpos.2 heq
  exact hdiff a b c i j r ha hb hc hab hsig hr hri hrj hcop hbound hpar hmod
    left_nonunit right_nonunit hp (square_product_lt hc hpos.1 hpos.2 hp) heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1
