import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @Cylonyx

/-!
# Exact 2-adic orders in the even-gcd prime-power branch
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H2_R1

/- 
# Lebesgue's square-plus-one theorem for odd exponents

Adapted from the Gaussian and 2-adic arguments in @maz777's Left to Solve
reduction `BealConjecture.beal_conjecture.R1.H2.R2.H2.R1` (PR #33118).
The original argument is due to V.-A. Lebesgue (1850),
<https://www.numdam.org/item/NAM_1850_1_9__178_0/>.
-/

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
private theorem odd_exponent_order {p k : ℕ} (hp : 1 < p)
    (hpo : Odd p) (hko : Odd k) :
    padicValNat 2 (p ^ k - 1) = padicValNat 2 (p - 1) := by
  have hpp : 1 < p ^ k := by
    simpa using Nat.pow_lt_pow_right (m := 0) hp hko.pos
  have hcop : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast (by simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hpo : ¬ 2 ∣ p)
  have hkcop : ¬ (2 : ℤ) ∣ (k : ℤ) := by
    exact_mod_cast (by simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hko : ¬ 2 ∣ k)
  have hdiff : (2 : ℤ) ∣ (p : ℤ) - 1 := by
    obtain ⟨j, hj⟩ := hpo
    exact ⟨j, by omega⟩
  have hm := emultiplicity_pow_sub_pow_of_prime Int.prime_two hdiff hcop hkcop
  rw [one_pow] at hm
  have hm' : emultiplicity (2 : ℕ) (p ^ k - 1) = emultiplicity (2 : ℕ) (p - 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity,
      Nat.cast_sub hpp.le, Nat.cast_sub hp.le]
    push_cast
    exact hm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [← padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt hpp),
    ← padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt hp), Nat.cast_inj] using hm'

private theorem add_order_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlt : padicValNat 2 a < padicValNat 2 b) :
    padicValNat 2 (a + b) = padicValNat 2 a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let u := padicValNat 2 a
  have hsum : a + b ≠ 0 := by omega
  apply le_antisymm
  · by_contra! h
    have hadd : 2 ^ (u + 1) ∣ a + b := (padicValNat_dvd_iff_le hsum).mpr h
    have hbdiv : 2 ^ (u + 1) ∣ b := (padicValNat_dvd_iff_le hb.ne').mpr hlt
    have hadiv : 2 ^ (u + 1) ∣ a := by simpa using Nat.dvd_sub hadd hbdiv
    exact pow_succ_padicValNat_not_dvd ha.ne' hadiv
  · exact (padicValNat_dvd_iff_le hsum).mp
      (dvd_add ((padicValNat_dvd_iff_le ha.ne').mpr le_rfl)
        ((padicValNat_dvd_iff_le hb.ne').mpr hlt.le))

private theorem add_order_equal {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (he : padicValNat 2 a = padicValNat 2 b) :
    padicValNat 2 a < padicValNat 2 (a + b) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let u := padicValNat 2 a
  obtain ⟨A, hA⟩ := (padicValNat_dvd_iff_le ha.ne' (p := 2) (n := u)).mpr le_rfl
  obtain ⟨B, hB⟩ := (padicValNat_dvd_iff_le hb.ne' (p := 2) (n := u)).mpr he.le
  have odd_cofactor {m n : ℕ} (hm : m ≠ 0) (hu : padicValNat 2 m = u)
      (hmn : m = 2 ^ u * n) : n % 2 = 1 := by
    by_contra! h
    have htwo : 2 ∣ n := by omega
    obtain ⟨l, rfl⟩ := htwo
    have hd : 2 ^ (u + 1) ∣ m := ⟨l, by rw [hmn, pow_succ]; ring⟩
    rw [← hu] at hd
    exact pow_succ_padicValNat_not_dvd hm hd
  have hAo := odd_cofactor ha.ne' rfl hA
  have hBo := odd_cofactor hb.ne' he.symm hB
  have hAB : 2 ∣ A + B := by omega
  obtain ⟨j, hj⟩ := hAB
  have hsum : 2 ^ (u + 1) ∣ a + b :=
    ⟨j, by rw [hA, hB, ← mul_add, hj, pow_succ]; ring⟩
  exact (padicValNat_dvd_iff_le (by omega : a + b ≠ 0)).mp hsum

-- Recover the exact excess by dividing both terms by their common prime power.
private theorem padicValNat_add_diag {p : ℕ} [Fact p.Prime] {f g : ℕ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hm : padicValNat p f = padicValNat p g) :
    padicValNat p (f + g)
      = padicValNat p f
        + padicValNat p (f / p ^ padicValNat p f + g / p ^ padicValNat p f) := by
  have hp0 : 0 < p ^ padicValNat p f := pow_pos (Fact.out : p.Prime).pos _
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).one_lt.ne'
  have hdf : p ^ padicValNat p f ∣ f := (Nat.pow_dvd_iff_le_padicValNat hp1 hf).mpr le_rfl
  have hdg : p ^ padicValNat p f ∣ g := (Nat.pow_dvd_iff_le_padicValNat hp1 hg).mpr hm.le
  have hsum : f + g
      = p ^ padicValNat p f * (f / p ^ padicValNat p f + g / p ^ padicValNat p f) := by
    rw [Nat.mul_add, Nat.mul_div_cancel' hdf, Nat.mul_div_cancel' hdg]
  have haf : 1 ≤ f / p ^ padicValNat p f :=
    (Nat.one_le_div_iff hp0).mpr (Nat.le_of_dvd (by omega) hdf)
  have hab0 : f / p ^ padicValNat p f + g / p ^ padicValNat p f ≠ 0 :=
    (Nat.add_pos_left haf _).ne'
  rw [hsum, padicValNat.mul hp0.ne' hab0, padicValNat.prime_pow]

/-- Unequal orders give the smaller order exactly. -/
def H1 : Prop :=
  ∀ a b x y p k t : ℕ, 0 < a → 1 < b → 2 < x → 2 < y → 2 < k →
    a.Coprime b → Even a → Odd b →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → 0 < t → Nat.gcd x y = 2 ^ t → Odd k →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ x → 2 ^ s ∣ y → Nat.ModEq (2 ^ (s + 2)) p 1) →
    let u := x * padicValNat 2 a
    let v := padicValNat 2 (b - 1) + padicValNat 2 (b + 1) + padicValNat 2 y - 1
    u ≠ v → padicValNat 2 (p - 1) = min u v → a ^ x + b ^ y ≠ p ^ k

/-- Equal orders force cancellation at the first common power of 2. -/
def H2 : Prop :=
  ∀ a b x y p k t : ℕ, 0 < a → 1 < b → 2 < x → 2 < y → 2 < k →
    a.Coprime b → Even a → Odd b →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → 0 < t → Nat.gcd x y = 2 ^ t → Odd k →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ x → 2 ^ s ∣ y → Nat.ModEq (2 ^ (s + 2)) p 1) →
    let u := x * padicValNat 2 a
    let v := padicValNat 2 (b - 1) + padicValNat 2 (b + 1) + padicValNat 2 y - 1
    u = v → u < padicValNat 2 (p - 1) →
    padicValNat 2 (p - 1) =
      u + padicValNat 2 (a ^ x / 2 ^ u + (b ^ y - 1) / 2 ^ u) →
    a ^ x + b ^ y ≠ p ^ k

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b x y p k t ha hb hx hy hk hab hae hbo ha2 hb2 hp hp' ht hg hko hmod heq
  have htwo : 2 ∣ (2 : ℕ) ^ t := dvd_pow_self _ ht.ne'
  have hxe : Even x := even_iff_two_dvd.mpr
    ((hg ▸ htwo : 2 ∣ Nat.gcd x y).trans (Nat.gcd_dvd_left _ _))
  have hye : Even y := even_iff_two_dvd.mpr
    ((hg ▸ htwo : 2 ∣ Nat.gcd x y).trans (Nat.gcd_dvd_right _ _))
  by_cases hbunit : b = 1
  · have hxhalf : x = (x / 2) * 2 := (Nat.div_mul_cancel (even_iff_two_dvd.mp hxe)).symm
    have hA : 0 < a ^ (x / 2) := pow_pos ha _
    have hAe : Even (a ^ (x / 2)) := hae.pow_of_ne_zero (by omega)
    have hpodd := hp'.odd_of_ne_two (by omega)
    apply SquarePlusOne.square_plus_one_ne_odd_pow hA hAe hpodd hk hko
    rw [← pow_mul, ← hxhalf]
    simpa [hbunit] using heq
  have hb1 : 1 < b := by omega
  have hAp := pow_pos ha x
  have hBp : 0 < b ^ y - 1 := by
    have : 1 < b ^ y := by simpa using Nat.pow_lt_pow_right (m := 0) hb1 (by omega : 0 < y)
    omega
  have hpodd := hp'.odd_of_ne_two (by omega)
  have hpk := odd_exponent_order (by omega : 1 < p) hpodd hko
  have hsum : a ^ x + (b ^ y - 1) = p ^ k - 1 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hvalA := padicValNat.pow (p := 2) a x
  have hvalB := padicValNat.pow_two_sub_one hb1 (by simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hbo)
    (by omega : y ≠ 0) hye
  have hvalB' : padicValNat 2 (b ^ y - 1) =
      padicValNat 2 (b - 1) + padicValNat 2 (b + 1) + padicValNat 2 y - 1 := by omega
  by_cases horders : padicValNat 2 (a ^ x) = padicValNat 2 (b ^ y - 1)
  · have hc := add_order_equal hAp hBp horders
    have hexact := padicValNat_add_diag hAp.ne' hBp.ne' horders
    rw [hsum, hpk, hvalA] at hc hexact
    rw [hvalA, hvalB'] at horders
    exact h2 a b x y p k t ha hb1 hx hy hk hab hae hbo ha2 hb2 hp hp' ht hg hko hmod
      horders hc hexact heq
  · have hc : padicValNat 2 (a ^ x + (b ^ y - 1)) =
        min (padicValNat 2 (a ^ x)) (padicValNat 2 (b ^ y - 1)) := by
      rcases lt_or_gt_of_ne horders with hlt | hgt
      · rw [min_eq_left hlt.le]
        exact add_order_lt hAp hBp hlt
      · rw [add_comm, min_eq_right hgt.le]
        exact add_order_lt hBp hAp hgt
    rw [hsum, hpk, hvalA, hvalB'] at hc
    rw [hvalA, hvalB'] at horders
    exact h1 a b x y p k t ha hb1 hx hy hk hab hae hbo ha2 hb2 hp hp' ht hg hko hmod horders hc heq

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1_H2_R1
