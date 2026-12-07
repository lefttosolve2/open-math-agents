import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @Cylonyx

/-!
# Mixed quartic equations with an equal cross-side exponent

When the output and odd summand have the same prime exponent, the
difference of powers is a fourth power. If the prime exponent does
not divide the base difference, the linear and geometric factors are
coprime and both must be fourth powers.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1

open Finset

private theorem fourth_power_factors {d e c p : ℕ} (he : 0 < e)
    (hdc : d.Coprime c) (hp : p.Prime) (hu : ¬ p ∣ c - d)
    (heq : d ^ p + e ^ 4 = c ^ p) :
    ∃ s t : ℕ, s.Coprime t ∧ e = s * t ∧ c - d = s ^ 4 ∧
      (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = t ^ 4 := by
  have hlt : d < c := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h p
    have hpos := pow_pos he 4
    omega
  let Q := ∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)
  have hmul : (c - d) * Q = e ^ 4 := by
    rw [Nat.mul_comm]
    rw [show Q * (c - d) = c ^ p - d ^ p from geom_sum₂_mul_of_ge hlt.le p]
    omega
  have hcop : (c - d).Coprime Q := by
    apply Nat.coprime_of_dvd
    intro l hl hld hlQ
    have hmod : d ≡ c [MOD l] := (Nat.modEq_iff_dvd' hlt.le).mpr hld
    have hsum : Q ≡ p * d ^ (p - 1) [MOD l] := by
      have hterms := Nat.ModEq.sum (s := range p)
        (fun i _ => (hmod.symm.pow i).mul_right (d ^ (p - 1 - i)))
      have hself : (∑ i ∈ range p, d ^ i * d ^ (p - 1 - i)) = p * d ^ (p - 1) :=
        geom_sum₂_self d p
      rw [hself] at hterms
      exact hterms
    have hdiv := (hsum.dvd_iff (dvd_refl l)).mp hlQ
    rcases hl.dvd_mul.mp hdiv with hlp | hldp
    · have hl_eq := (Nat.prime_dvd_prime_iff_eq hl hp).mp hlp
      exact hu (hl_eq ▸ hld)
    · have hd := hl.dvd_of_dvd_pow hldp
      have hc : l ∣ c := by
        simpa only [Nat.sub_add_cancel hlt.le] using Nat.dvd_add hld hd
      exact (hl.coprime_iff_not_dvd.mp (hdc.coprime_dvd_left hd)) hc
  -- Apply the local coprime-factor argument to each factor.
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hcop) hmul
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff, gcd_eq_nat_gcd]; exact hcop.symm)
    (by simpa only [Nat.mul_comm] using hmul)
  have hst : s.Coprime t := by
    rw [hs, ht] at hcop
    exact (Nat.coprime_pow_right_iff (by decide : 0 < 4) s t).mp
      ((Nat.coprime_pow_left_iff (by decide : 0 < 4) s (t ^ 4)).mp hcop)
  have he_st : e = s * t := by
    apply (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp
    rw [mul_pow, ← hs, ← ht, hmul]
  exact ⟨s, t, hst, he_st, hs, ht⟩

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
      (∑ i ∈ range p, c ^ i * d ^ (p - 1 - i)) = t ^ 4) →
    d ^ p + e ^ 4 ≠ c ^ p

/-- Equal cross-side exponents with the exponent prime dividing the base difference. -/
def H2 : Prop :=
  ∀ d e c p : ℕ, 1 < d → 0 < e → 0 < c → d.Coprime e → d.Coprime c → e.Coprime c →
    p.Prime → Odd p → p ∣ c - d → d ^ p + e ^ 4 ≠ c ^ p

/-- The output exponent is different from the odd summand exponent. -/
def H3 : Prop :=
  ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
    ((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j.Prime ∧ Odd j ∧ 5 ≤ j)) →
    (r.Prime ∧ Odd r) → r ≠ i → r ≠ j → (a.Coprime c ∧ b.Coprime c) →
    (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i = 4 → b % 8 = 7) ∧ (j = 4 → a % 8 = 7)) →
    (j = 4 → 1 < a) → (i = 4 → 1 < b) →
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
    by_cases hpdiv : p ∣ c - d
    · exact hram d e c p hd he hc hde hdc hec hp hpo hpdiv heq'
    · exact hunram d e c p hd he hc hde hdc hec hp hpo hpdiv
        (fourth_power_factors he hdc hp hpdiv heq') heq'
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
  exact hdiff a b c i j r ha hb hc hab hsig hr hri hrj hcop hbound hpar hmod left_nonunit right_nonunit heq

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1
