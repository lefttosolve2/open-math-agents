import OMAReductions.R_mo_507228_R3
import Mathlib

-- Reduction mo-507228.R3.H2.R1 of step mo-507228.R3.H2
-- Credit: @Eloitor

/-!
Three consecutive products with a doubled factor.

If an odd prime p ≤ 2t divides 2t² - d² (d = 1 or 2), write p = x² - 2y²
with x > 2y > 0. Choosing the sign of e = ±d gives positive h,j with

    xh + (x-y)j = t,    2yh - (x-2y)j = e.

Thus 2yh and (x-2y)j are two of three consecutive factors. The summands
(x-2y)h and yj absorb half their product, leaving twice the third factor.
Together with the undoubled construction this leaves six simultaneous
prime conditions, with different primitive parts for even and odd sums.
The converse for doubled factors is proved in doubled_iff. A finite gcd
certificate and four explicit triples settle all sums from 15 to 1000000.
-/

namespace OMA.R_mo_507228_R3_H2_R1
open Finset OMA.S_mo_507228

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-507228.R2.lean#L15-L269 (via LTS Wiki)
-- Undoubled case by @diptobiswas.
private lemma square_ne_prime {p : ℕ} (hp : p.Prime) (a : ℤ) : a^2 ≠ (p:ℤ) := by
  intro he
  have hh : a.natAbs * a.natAbs = p := by
    simpa [pow_two,Int.natAbs_mul] using congrArg Int.natAbs he
  have hd : a.natAbs ∣ p := ⟨_,hh.symm⟩
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · rw [h] at hh; have := hp.two_le; omega
  · rw [h] at hh; have := hp.two_le; nlinarith

private lemma norm_positive {p : ℕ} (hp : p.Prime) (x y : ℤ)
    (he : x^2+x*y+y^2=(p:ℤ)) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) := by
  have xy (a b : ℤ) (ha : 0≤a) (hb : 0≤b) (h : a^2+a*b+b^2=(p:ℤ)) :
      ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) := by
    refine ⟨a,b,?_,?_,h⟩
    · by_contra! hz; have : a=0 := by omega
      subst a; exact square_ne_prime hp b (by simpa using h)
    · by_contra! hz; have : b=0 := by omega
      subst b; exact square_ne_prime hp a (by simpa using h)
  by_cases hx : 0≤x
  · by_cases hy : 0≤y
    · exact xy x y hx hy he
    · by_cases hs : 0≤x+y
      · exact xy (-y) (x+y) (by omega) hs (by nlinarith)
      · exact xy x (-(x+y)) hx (by omega) (by nlinarith)
  · by_cases hy : 0≤y
    · by_cases hs : 0≤x+y
      · exact xy (-x) (x+y) (by omega) hs (by nlinarith)
      · exact xy y (-(x+y)) hy (by omega) (by nlinarith)
    · exact xy (-x) (-y) (by omega) (by omega) (by nlinarith)

private lemma short_norm {p : ℕ} (hp : p.Prime) (m : ZMod p) (hm : m^2+m+1=0) :
    ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let s := p.sqrt
  have hsq : s*s < p := by
    have h := Nat.sqrt_le p
    change s*s ≤ p at h
    by_contra! ht
    have eq : s*s=p := by omega
    exact square_ne_prime hp (s:ℤ) (by exact_mod_cast (show s^2=p by simpa [pow_two] using eq))
  let f : Fin (s+1) × Fin (s+1) → ZMod p := fun z => z.1.val-m*z.2.val
  have card : Fintype.card (ZMod p) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    simpa [s, Fintype.card_prod, ZMod.card] using Nat.lt_succ_sqrt p
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have hx : -(s:ℤ) ≤ x ∧ x ≤ (s:ℤ) := by dsimp [x]; have := a.1.isLt; have := b.1.isLt; omega
  have hy : -(s:ℤ) ≤ y ∧ y ≤ (s:ℤ) := by dsimp [y]; have := a.2.isLt; have := b.2.isLt; omega
  have hne : x≠0 ∨ y≠0 := by
    by_contra! h; apply hab; apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at h <;> omega
  have hcast : (x : ZMod p)=m*(y : ZMod p) := by
    dsimp [f] at he; dsimp [x,y]; push_cast; linear_combination he
  have hd : (p:ℤ) ∣ x^2+x*y+y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [hcast]; linear_combination y^2 * hm
  obtain ⟨q,hq⟩ := hd
  have hs : (s:ℤ)*s < (p:ℤ) := by exact_mod_cast hsq
  have pos : 0<x^2+x*y+y^2 := by
    rcases hne with h|h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg y, sq_nonneg (x+y)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg x, sq_nonneg (x+y)]
  have xx : x*x ≤ (s:ℤ)*s := by nlinarith [mul_nonneg (by linarith [hx.1] : 0≤(s:ℤ)+x) (by linarith [hx.2] : 0≤(s:ℤ)-x)]
  have yy : y*y ≤ (s:ℤ)*s := by nlinarith [mul_nonneg (by linarith [hy.1] : 0≤(s:ℤ)+y) (by linarith [hy.2] : 0≤(s:ℤ)-y)]
  have bound : x^2+x*y+y^2 < 3*(p:ℤ) := by nlinarith [sq_nonneg (x-y)]
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have qpos : 0<q := by by_contra! hn; nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le hn]
  have qlt : q<3 := by by_contra! hn; nlinarith [mul_nonneg pp.le (show 0≤q-3 by omega)]
  have oddp : p%2=1 := by
    by_contra! hh
    have pe : p=2 := hp.eq_two_or_odd.resolve_right (by simpa [Nat.odd_iff] using hh)
    subst p; fin_cases m <;> revert hm <;> decide
  have qone : q=1 := by
    by_contra! h
    have htwo : q=2 := by omega
    have par : (x^2+x*y+y^2)%4 ≠ 2 := by
      have hx4 : x%4<4 := Int.emod_lt_of_pos _ (by decide)
      have hy4 : y%4<4 := Int.emod_lt_of_pos _ (by decide)
      have hx0 : 0≤x%4 := Int.emod_nonneg _ (by decide)
      have hy0 : 0≤y%4 := Int.emod_nonneg _ (by decide)
      have form : (x^2+x*y+y^2)%4 = ((x%4)^2+(x%4)*(y%4)+(y%4)^2)%4 := by
        simp [pow_two,Int.add_emod,Int.mul_emod]
      rw [form]; interval_cases x%4 <;> interval_cases y%4 <;> decide
    rw [hq,htwo] at par; omega
  apply norm_positive hp x y
  simpa [qone] using hq


private lemma parameters {p : ℕ} (hp : p.Prime) (m d : ℤ)
    (hm : (p:ℤ) ≤ m) (hd : 0<d) (hd2 : d≤2)
    (hdp : (d : ZMod p)≠0) (hroot : (p:ℤ) ∣ m^2+d*m+d^2) :
    ∃ u v h j : ℤ, 0<u ∧ 0<v ∧ 0<h ∧ 0<j ∧
      v*j=u*h+d ∧ v*h+u*j+u*h=m := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hroot
  push_cast at hz
  have hr : ((m:ZMod p)/(d:ZMod p))^2+(m:ZMod p)/(d:ZMod p)+1=0 := by
    field_simp; linear_combination hz
  obtain ⟨a,b,ha,hb,hn⟩ := short_norm hp _ hr
  have hnorm : ((a:ZMod p)^2+a*b+b^2)=0 := by
    have e := congrArg (fun x:ℤ => (x:ZMod p)) hn
    simpa using e
  have prod : ((d:ZMod p)*a-m*b)*(d*b-m*a)=0 := by
    linear_combination ((a:ZMod p)*b)*hz - ((d:ZMod p)*m)*hnorm
  have orient : ∃ u v : ℤ, 0<u ∧ 0<v ∧ u^2+u*v+v^2=(p:ℤ) ∧
      (d:ZMod p)*u=m*v := by
    rcases mul_eq_zero.mp prod with he|he
    · exact ⟨a,b,ha,hb,hn,sub_eq_zero.mp he⟩
    · exact ⟨b,a,hb,ha,by nlinarith,sub_eq_zero.mp he⟩
  obtain ⟨u,v,hu,hv,he,huv⟩ := orient
  have hh : (p:ℤ) ∣ m*v-d*u := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; linear_combination -huv
  have hj : (p:ℤ) ∣ u*m+d*(u+v) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    apply (mul_right_inj' hdp).mp
    linear_combination ((m:ZMod p)+d)*huv + (v:ZMod p)*hz
  obtain ⟨h,hh⟩ := hh
  obtain ⟨j,hj⟩ := hj
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hup : 2*u < (p:ℤ) := by
    nlinarith [mul_nonneg (show 0≤u-1 by omega) hu.le,
      mul_nonneg (show 0≤v-1 by omega) hu.le, sq_nonneg (v-1)]
  have hpos : 0<h := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le hn,
      mul_nonneg (show 0≤v-1 by omega) (show 0 ≤ m by omega),
      mul_nonneg (show 0≤2-d by omega) hu.le]
  have jpos : 0<j := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le hn,
      mul_pos hd (show 0<u+v by omega),mul_nonneg hu.le (show 0 ≤ m by omega)]
  refine ⟨u,v,h,j,hu,hv,hpos,jpos,?_,?_⟩
  · apply (mul_right_inj' pp.ne').mp
    linear_combination u*hh - v*hj + d*he
  · apply (mul_right_inj' pp.ne').mp
    linear_combination -(v+u)*hh - u*hj + m*he

private lemma triple {n r x y z : ℤ} (hr : 0<r) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hs : x+y+z=n) (hp : x*y*z=r*(r+1)*(r+2)) :
    sumWithProduct 3 n.toNat := by
  refine ⟨r.toNat,by omega,![x.toNat,y.toNat,z.toNat],?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_succ]; omega
  · simp [Fin.prod_univ_succ]
    zify
    simp [le_of_lt,hr,hx,hy,hz]
    nlinarith

private lemma sum_upper {m u v h j : ℤ} (hu : 0<u) (hv : 0<v) (hh : 0<h) (hj : 0<j)
    (hd : v*j=u*h+1) (hs : v*h+u*j+u*h=m) :
    sumWithProduct 3 (m+2).toNat := by
  apply triple (r:=u*h) (x:=v*h) (y:=u*j) (z:=u*h+2) (mul_pos hu hh) (mul_pos hv hh)
    (mul_pos hu hj) (by nlinarith [mul_pos hu hh]) (by linarith)
  linear_combination u*h*(u*h+2)*hd

private lemma sum_lower {m u v h j : ℤ} (hm : 5 ≤ m) (hu : 0<u) (hv : 0<v) (hh : 0<h) (hj : 0<j)
    (hd : v*j=u*h+1) (hs : v*h+u*j+u*h=m) :
    sumWithProduct 3 (m-1).toNat := by
  have htwo : 1<u*h := by
    by_contra! hn
    have he : u*h=1 := by have := mul_pos hu hh; omega
    have ub : u≤u*h := by nlinarith [mul_nonneg hu.le (show 0≤h-1 by omega)]
    have hb : h≤u*h := by nlinarith [mul_nonneg hh.le (show 0≤u-1 by omega)]
    have u1 : u=1 := by omega
    have h1 : h=1 := by omega
    subst u; subst h
    have vj : v*j=2 := by linarith
    have : v+j≤3 := by nlinarith [mul_nonneg (show 0≤v-1 by omega) (show 0≤j-1 by omega)]
    linarith
  apply triple (r:=u*h-1) (x:=v*h) (y:=u*j) (z:=u*h-1) (by omega) (mul_pos hv hh)
    (mul_pos hu hj) (by omega) (by linarith)
  linear_combination u*h*(u*h-1)*hd

private lemma sum_middle {m u v h j : ℤ} (hu : 0<u) (hv : 0<v) (hh : 0<h) (hj : 0<j)
    (hd : v*j=u*h+2) (hs : v*h+u*j+u*h=m) :
    sumWithProduct 3 (m+1).toNat := by
  apply triple (r:=u*h) (x:=v*h) (y:=u*j) (z:=u*h+1) (mul_pos hu hh) (mul_pos hv hh)
    (mul_pos hu hj) (by nlinarith [mul_pos hu hh]) (by linarith)
  linear_combination u*h*(u*h+1)*hd

private lemma composite_factor (m : ℕ) (hm : 1 ≤ m) (hc : ¬(m^2+m+1).Prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ p ∣ m^2+m+1 := by
  let a := m^2+m+1
  have ha : a≠1 := by dsimp [a]; omega
  have hs := Nat.minFac_sq_le_self (show 0<a by dsimp [a]; omega) hc
  refine ⟨a.minFac,Nat.minFac_prime ha,?_,Nat.minFac_dvd a⟩
  by_contra! h
  have hl := Nat.mul_self_le_mul_self (show m+1≤a.minFac by omega)
  dsimp [a] at hs
  nlinarith

theorem composite_shift (m : ℕ) (hm : 5 ≤ m) (hc : ¬(m^2+m+1).Prime) :
    sumWithProduct 3 (m+2) ∧ sumWithProduct 3 (m-1) ∧ sumWithProduct 3 (2*m+1) := by
  obtain ⟨p,hp,hpm,hpd⟩ := composite_factor m (by omega) hc
  let : Fact p.Prime := ⟨hp⟩
  have hd : ((p:ℤ) ∣ (m:ℤ)^2 + 1*m + 1^2) := by
    simpa using (show (p:ℤ) ∣ (m:ℤ)^2+m+1 by exact_mod_cast hpd)
  obtain ⟨u,v,h,j,hu,hv,hh,hj,hd,hs⟩ := parameters hp (m:ℤ) 1
    (by exact_mod_cast hpm) (by decide) (by decide) (by simp) hd
  refine ⟨?_,?_,?_⟩
  · have eq : ((m:ℤ)+2).toNat=m+2 := by omega
    simpa [eq] using sum_upper hu hv hh hj hd hs
  · have eq : ((m:ℤ)-1).toNat=m-1 := by omega
    simpa [eq] using sum_lower (by exact_mod_cast hm) hu hv hh hj hd hs
  · have eq : (2*(m:ℤ)+1).toNat=2*m+1 := by omega
    rw [←eq]
    exact sum_middle hu hv (show 0<2*h by omega) (show 0<2*j by omega)
      (by linear_combination 2*hd) (by linear_combination 2*hs)

theorem even_middle (n : ℕ) (hn : 6≤n) (he : n%2=0) (hc : ¬(n^2+3).Prime) :
    sumWithProduct 3 n := by
  let a:=n^2+3
  let p:=a.minFac
  have pp : p.Prime := Nat.minFac_prime (by dsimp [a]; omega)
  have dp : p ∣ a := Nat.minFac_dvd _
  have p_ne : p≠2 := by
    intro hh
    have : 2 ∣ n^2+3 := by simpa only [hh] using (show p ∣ n^2+3 from dp)
    have : (n^2+3)%2=0 := Nat.mod_eq_zero_of_dvd this
    simp [Nat.add_mod,Nat.pow_mod n 2 2,he] at this
  have pl : p≤n := by
    have sq := Nat.minFac_sq_le_self (show 0<a by dsimp [a]; omega) hc
    change p^2 ≤ n^2+3 at sq
    by_contra! h
    nlinarith [Nat.mul_self_le_mul_self (show n+1≤p by omega)]
  have pn : p<n := by
    have odd := pp.eq_two_or_odd.resolve_left p_ne
    omega
  have pp2 : 2<p := by have := pp.two_le; omega
  let : Fact p.Prime := ⟨pp⟩
  have two : ((2:ℤ):ZMod p)≠0 := by
    norm_cast
    have h : ¬ p ∣ 2 := fun z => (not_le.mpr pp2) (Nat.le_of_dvd (by decide) z)
    simpa [←ZMod.natCast_eq_zero_iff] using h
  have dz : (p:ℤ) ∣ ((n:ℤ)-1)^2+2*((n:ℤ)-1)+2^2 := by
    convert (show (p:ℤ) ∣ (n:ℤ)^2+3 by exact_mod_cast dp) using 1; ring
  obtain ⟨u,v,h,j,hu,hv,hh,hj,hd,hs⟩ := parameters pp ((n:ℤ)-1) 2
    (by omega) (by decide) (by decide) two dz
  simpa using sum_middle hu hv hh hj hd hs

theorem outside_prime_triple (n : ℕ) (hn : 11≤n) (he : ¬(((n-2)^2+(n-2)+1).Prime ∧ ((n+1)^2+(n+1)+1).Prime ∧
  (if n%2=0 then n^2+3 else ((n/2)^2+n/2+1)).Prime)) : sumWithProduct 3 n := by
  by_cases ha : ((n-2)^2+(n-2)+1).Prime
  · by_cases hb : ((n+1)^2+(n+1)+1).Prime
    · have hc := fun hp => he ⟨ha,hb,hp⟩
      by_cases even : n%2=0
      · exact even_middle n (by omega) even (by simpa [even] using hc)
      · have hh : ¬((n/2)^2+n/2+1).Prime := by simpa [even] using hc
        have hc' := (composite_shift (n/2) (by omega) hh).2.2
        convert hc' using 1; omega
    · simpa using (composite_shift (n+1) (by omega) hb).2.1
  · have hc' := (composite_shift (n-2) (by omega) ha).1
    convert hc' using 1; omega

/-- Multiplication by a unit reduces the second coordinate whenever x < 2y.
Including zero in the alternatives also rules out a nontrivial norm of zero. -/
private lemma reduce_pair {p : ℕ} (hp : p.Prime) (ho : p%2 = 1)
    (x y : ℤ) (hne : x ≠ 0 ∨ y ≠ 0)
    (he : x^2-2*y^2 = (p:ℤ) ∨ x^2-2*y^2 = 0 ∨ x^2-2*y^2 = -(p:ℤ)) :
    ∃ a b : ℤ, 0 < b ∧ 2*b < a ∧ a^2-2*b^2 = (p:ℤ) := by
  suffices aux : ∀ k : ℕ, ∀ u v : ℤ, 0 ≤ u → 0 ≤ v → v = (k:ℤ) → (u ≠ 0 ∨ v ≠ 0) →
      (u^2-2*v^2 = (p:ℤ) ∨ u^2-2*v^2 = 0 ∨ u^2-2*v^2 = -(p:ℤ)) →
      ∃ a b : ℤ, 0 < b ∧ 2*b < a ∧ a^2-2*b^2 = (p:ℤ) by
    apply aux y.natAbs |x| |y| (abs_nonneg _) (abs_nonneg _) (by simp) (by simpa using hne)
    simpa only [sq_abs] using he
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u v hu hv hk hn e
    have vp : 0 < v := by
      by_contra! h
      have v0 : v = 0 := by omega
      subst v
      have hsq := square_ne_prime hp u
      rcases e with e|e|e
      · exact hsq (by nlinarith)
      · nlinarith [sq_pos_of_ne_zero (show u ≠ 0 by omega)]
      · nlinarith [hp.pos]
    have up : 0 < u := by
      by_contra! h
      have uz : u = 0 := by omega
      rw [uz] at e
      have := sq_pos_of_pos vp
      norm_num at e
      omega
    by_cases h : 2*v < u
    · exact ⟨u,v,vp,h,by rcases e with e|e|e <;> nlinarith⟩
    have hne' : u ≠ 2*v := by
      intro h'
      rw [h'] at e
      ring_nf at e
      have := sq_pos_of_pos vp
      omega
    apply ih (u-v).natAbs (by omega) (2*v-u) |u-v| (by omega) (abs_nonneg _)
      (by simp) (Or.inl (by omega))
    rw [sq_abs, show (2*v-u)^2-2*(u-v)^2 = -(u^2-2*v^2) by ring]
    omega

/-- A collision modulo p gives a nonzero vector of absolute norm less than 2p. -/
private lemma pell_prime {p : ℕ} (hp : p.Prime) (ho : p%2 = 1)
    (m : ZMod p) (hm : m^2 = 2) :
    ∃ a b : ℤ, 0 < b ∧ 2*b < a ∧ a^2-2*b^2 = (p:ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let s := p.sqrt
  have hsq : s*s < p := by
    have h : s*s ≤ p := Nat.sqrt_le p
    by_contra! ht
    exact square_ne_prime hp (s:ℤ) (by exact_mod_cast (show s^2=p by rw [pow_two]; omega))
  let f : Fin (s+1) × Fin (s+1) → ZMod p := fun z => z.1.val-m*z.2.val
  have card : Fintype.card (ZMod p) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    simpa [s, Fintype.card_prod, ZMod.card] using Nat.lt_succ_sqrt p
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have hx : -(s:ℤ) ≤ x ∧ x ≤ (s:ℤ) := by dsimp [x]; have := a.1.isLt; have := b.1.isLt; omega
  have hy : -(s:ℤ) ≤ y ∧ y ≤ (s:ℤ) := by dsimp [y]; have := a.2.isLt; have := b.2.isLt; omega
  have hne : x≠0 ∨ y≠0 := by
    by_contra! h; apply hab; apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at h <;> omega
  have hcast : (x : ZMod p)=m*(y : ZMod p) := by
    dsimp [f] at he; dsimp [x,y]; push_cast; linear_combination he
  have hd : (p:ℤ) ∣ x^2-2*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [hcast, mul_pow, hm]; ring
  obtain ⟨q,hq⟩ := hd
  have hs : (s:ℤ)*s < (p:ℤ) := by exact_mod_cast hsq
  have xx : x*x ≤ (s:ℤ)*s := by nlinarith [mul_nonneg (by linarith [hx.1] : 0≤(s:ℤ)+x) (by linarith [hx.2] : 0≤(s:ℤ)-x)]
  have yy : y*y ≤ (s:ℤ)*s := by nlinarith [mul_nonneg (by linarith [hy.1] : 0≤(s:ℤ)+y) (by linarith [hy.2] : 0≤(s:ℤ)-y)]
  have pp : (0:ℤ)<p := by exact_mod_cast hp.pos
  have qlo : -2 < q := by
    by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le (show q+2≤0 by omega)]
  have qhi : q < 2 := by
    by_contra! h; nlinarith [mul_nonneg pp.le (show 0≤q-2 by omega)]
  apply reduce_pair hp ho x y hne
  rw [hq]
  rcases (show q = -1 ∨ q = 0 ∨ q = 1 by omega) with rfl|rfl|rfl <;> simp

private lemma oriented {p : ℕ} (hp : p.Prime) {t d x y : ℤ}
    (hn : x^2-2*y^2 = (p:ℤ)) (hy : 0 < y) (hx : 2*y < x)
    (hd : (p:ℤ) ∣ 2*t^2-d^2) :
    ∃ e h j : ℤ, (e = d ∨ e = -d) ∧
      (x-2*y)*t+(x-y)*e = p*h ∧ 2*y*t-x*e = p*j := by
  let : Fact p.Prime := ⟨hp⟩
  have prod : ((2:ZMod p)*y*t-x*d)*(2*y*t+x*d) = 0 := by
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    have E := congrArg (fun z : ℤ => (z : ZMod p)) hn
    push_cast at H E
    rw [ZMod.natCast_self] at E
    linear_combination 2*(y:ZMod p)^2 * H - (d:ZMod p)^2 * E
  obtain ⟨e,he,hj⟩ : ∃ e : ℤ, (e = d ∨ e = -d) ∧ (2:ZMod p)*y*t-x*e = 0 := by
    rcases mul_eq_zero.mp prod with h|h
    · exact ⟨d, Or.inl rfl, h⟩
    · exact ⟨-d, Or.inr rfl, by push_cast; linear_combination h⟩
  have xlt : x < (p:ℤ) := by
    nlinarith [mul_nonneg (show 0 ≤ x-2*y by omega) (show 0 ≤ x+2*y by omega)]
  have xn : (x:ZMod p) ≠ 0 := by
    intro hz
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have := Int.le_of_dvd (show 0 < x by omega) this
    omega
  have hh : (p:ℤ) ∣ (x-2*y)*t+(x-y)*e := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have E := congrArg (fun z : ℤ => (z : ZMod p)) hn
    push_cast at E ⊢
    rw [ZMod.natCast_self] at E
    apply (mul_right_inj' xn).mp
    linear_combination ((y:ZMod p)-x)*hj + (t:ZMod p)*E
  have hdiv : (p:ℤ) ∣ 2*y*t-x*e := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; exact hj
  obtain ⟨h,hh⟩ := hh
  obtain ⟨j,hj⟩ := hdiv
  exact ⟨e,h,j,he,hh,hj⟩

set_option maxHeartbeats 800000 in
private lemma doubled_pair {p : ℕ} (hp : p.Prime) (ho : p%2 = 1) {t d : ℤ}
    (ht : 20 ≤ t) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (hlt : (p:ℤ) ≤ 2*t) (hdvd : (p:ℤ) ∣ 2*t^2-d^2) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      2*b*c = a*(a+d) ∧ b+c+2*a+d = t := by
  let : Fact p.Prime := ⟨hp⟩
  have pp : (0:ℤ) < p := by exact_mod_cast hp.pos
  have dn : (d:ZMod p) ≠ 0 := by
    intro hz
    have := Int.le_of_dvd (show 0 < d by omega)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    have := hp.two_le
    omega
  have root : ((2:ZMod p)*t/d)^2 = 2 := by
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at H
    field_simp
    linear_combination 2*H
  obtain ⟨x,y,hy,hx,hn⟩ := pell_prime hp ho _ root
  obtain ⟨e,h,j,he,hh,hj⟩ := oriented hp hn hy hx hdvd
  have xt : 2*x < t := by
    have x2 : x^2 ≤ 4*t := by
      nlinarith [mul_nonneg (show 0 ≤ x-2*y by omega) (show 0 ≤ x+2*y by omega)]
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 2*x-t by omega) (show 0 ≤ 2*x+t by omega),
      mul_nonneg (show 0 ≤ t-20 by omega) (show 0 ≤ t by omega)]
  have hpos : 0 < h := by
    by_contra! hf
    nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le hf,
      mul_nonneg (show 0 ≤ x-2*y-1 by omega) (show 0 ≤ t by omega),
      mul_nonneg (show 0 ≤ x-y by omega) (show 0 ≤ e+2 by omega)]
  have jpos : 0 < j := by
    by_contra! jf
    nlinarith [mul_nonpos_of_nonneg_of_nonpos pp.le jf,
      mul_nonneg (show 0 ≤ y-1 by omega) (show 0 ≤ t by omega),
      mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ 2-e by omega)]
  have gap : 2*y*h - (x-2*y)*j = e := by
    apply (mul_right_inj' pp.ne').mp
    linear_combination -2*y*hh + (x-2*y)*hj + e*hn
  have total : x*h + (x-y)*j = t := by
    apply (mul_right_inj' pp.ne').mp
    linear_combination -x*hh - (x-y)*hj + t*hn
  have z : 0 < x-2*y := by omega
  rcases he with rfl|rfl
  · refine ⟨(x-2*y)*j,(x-2*y)*h,y*j,mul_pos z jpos,mul_pos z hpos,
      mul_pos hy jpos,?_,?_⟩
    · linear_combination (x-2*y)*j*gap
    · linear_combination total - gap
  · refine ⟨2*y*h,(x-2*y)*h,y*j,by positivity,mul_pos z hpos,mul_pos hy jpos,?_,?_⟩
    · linear_combination -2*y*h*gap
    · linear_combination total + gap

private lemma pair_of_composite {t d w f : ℕ} (ht : 20 ≤ t) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (hf : 0 < f) (hw : w%2 = 1) (hl : 1 < w) (he : f*w+d^2 = 2*t^2)
    (hc : ¬w.Prime) :
    ∃ a b c : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      2*b*c = a*(a+d) ∧ b+c+2*a+d = t := by
  let p := w.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ w := Nat.minFac_dvd _
  have ho : p%2 = 1 := by
    rcases hp.eq_two_or_odd with h|h
    · rw [h] at pd; omega
    · exact h
  have pl : p ≤ 2*t := by
    have ps : p^2 ≤ w := Nat.minFac_sq_le_self (by omega) hc
    have wf : w ≤ f*w := Nat.le_mul_of_pos_left w hf
    by_contra! h
    nlinarith
  apply doubled_pair hp ho (by exact_mod_cast ht) (by exact_mod_cast hd)
    (by exact_mod_cast hd') (by exact_mod_cast pl)
  have ee : 2*(t:ℤ)^2-(d:ℤ)^2 = (f:ℤ)*w := by
    have : (f:ℤ)*w+(d:ℤ)^2 = 2*(t:ℤ)^2 := by exact_mod_cast he
    linarith
  rw [ee]
  exact_mod_cast (pd.trans (dvd_mul_left w f))

/-- Doubling an endpoint gives two sums, separated by six. -/
theorem doubled_ends (t : ℕ) (ht : 20 ≤ t) (hc : ¬(2*t^2-1).Prime) :
    sumWithProduct 3 (t+3) ∧ sumWithProduct 3 (t-3) := by
  have pos : 400 ≤ t^2 := by nlinarith
  obtain ⟨a,b,c,ha,hb,hc,prod,total⟩ :=
    pair_of_composite (d:=1) (f:=1) ht (by decide) (by decide) (by decide)
      (by omega) (by omega) (by simp; omega) hc
  norm_num at prod total
  have ha' : 1 < a := by
    by_contra! h
    have ha1 : a = 1 := by omega
    subst a
    nlinarith [mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ c-1 by omega)]
  constructor
  · rw [← show ((t:ℤ)+3).toNat = t+3 by omega]
    apply triple (r:=a) (x:=b) (y:=c) (z:=2*(a+2)) ha hb hc (by omega) (by linarith)
    linear_combination (a+2)*prod
  · rw [← show ((t:ℤ)-3).toNat = t-3 by omega]
    apply triple (r:=a-1) (x:=b) (y:=c) (z:=2*(a-1)) (by omega) hb hc (by omega) (by linarith)
    linear_combination (a-1)*prod

theorem doubled_middle {n w f : ℕ} (hn : 20 ≤ n) (hf : 0 < f)
    (hw : w%2 = 1) (hl : 1 < w) (he : f*w+4 = 2*n^2)
    (hc : ¬w.Prime) : sumWithProduct 3 n := by
  obtain ⟨a,b,c,ha,hb,hc,prod,total⟩ :=
    pair_of_composite (d:=2) hn (by decide) (by decide) hf hw hl he hc
  norm_num at prod total
  rw [← Int.toNat_natCast n]
  apply triple (r:=a) (x:=b) (y:=c) (z:=2*(a+1)) ha hb hc (by omega) (by linarith)
  linear_combination (a+1)*prod

theorem doubled_even (n : ℕ) (hn : 20 ≤ n) (he : n%2 = 0)
    (hc : ¬(2*(n/2)^2-1).Prime) : sumWithProduct 3 n := by
  have hn' : 10 ≤ n/2 := by omega
  have hp : 100 ≤ (n/2)^2 := by nlinarith
  have en : n^2 = 4*(n/2)^2 := by
    have := congrArg (fun x : ℕ => x^2) (show n = 2*(n/2) by omega)
    simpa [mul_pow] using this
  exact doubled_middle (f:=4) hn (by decide) (by omega) (by omega) (by omega) hc

theorem doubled_odd (n : ℕ) (hn : 20 ≤ n) (he : n%2 ≠ 0)
    (hc : ¬(n^2-2).Prime) : sumWithProduct 3 n := by
  have hp : 400 ≤ n^2 := by nlinarith
  have en : n^2%2 = 1 := by rw [Nat.pow_mod, show n%2 = 1 by omega]
  exact doubled_middle (f:=2) hn (by decide) (by omega) (by omega) (by omega) hc

/-- The factorization behind the doubled construction.
Write the even factor as 2q, the other as r, and split q across b and c. -/
private lemma doubled_factorization {q r b c : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hp : q*r = b*c) :
    ∃ U V : ℕ, 7 ≤ U ∧ 7 ≤ V ∧
      U*V + (2*q)^2 + r^2 = 2*(2*q+r+b+c)^2 + 2*(2*q)*r := by
  obtain ⟨h,y,⟨u,hb⟩,⟨j,hc⟩,eq⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show q ∣ b*c from ⟨r,hp.symm⟩)
  subst b c q
  have er : r = u*j := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [hp]
    ring
  subst r
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro e; simp [e] at hq)
  have hy : 0 < y := Nat.pos_of_ne_zero (by intro e; simp [e] at hq)
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro e; simp [e] at hr)
  have hj : 0 < j := Nat.pos_of_ne_zero (by intro e; simp [e] at hr)
  have lower (x z : ℕ) (hx : 0 < x) (hz : 0 < z) : 7 ≤ 2*x^2 + 4*x*z + z^2 := by
    have := Nat.mul_pos hx hz
    nlinarith
  exact ⟨_,_,lower y u hy hu,lower h j hh hj,by ring⟩

/-- Converse to the composite test. No representation with the chosen
factor doubled can survive a prime primitive value of 2t² - d². -/
theorem doubled_iff {t d w f : ℕ} (ht : 20 ≤ t) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (hf : 0 < f) (hf' : f ≤ 4) (hw : w%2 = 1) (hl : 1 < w)
    (he : f*w+d^2 = 2*t^2) :
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      2*b*c = a*(a+d) ∧ b+c+2*a+d = t) ↔ ¬w.Prime := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,prod,rfl⟩ prime
    have aux (q r : ℕ)
        (er : (2*q = a ∧ r = a+d) ∨ (2*q = a+d ∧ r = a)) : False := by
      have qr : 2*q*r = a*(a+d) := by
        rcases er with ⟨h,k⟩|⟨h,k⟩
        · rw [h,k]
        · rw [h,k,mul_comm (a+d)]
      have pb : q*r = b*c := by nlinarith
      obtain ⟨U,V,hU,hV,h⟩ := doubled_factorization (by omega) (by omega) pb
      have e : U*V = f*w := by
        rcases er with ⟨e,g⟩|⟨e,g⟩ <;> rw [e,g] at h <;> nlinarith only [h,he]
      have dv : w ∣ U*V := e.symm ▸ dvd_mul_left w f
      rcases prime.dvd_mul.mp dv with u|v
      · have := Nat.le_of_dvd (by omega : 0 < U) u
        nlinarith [Nat.mul_le_mul this hV]
      · have := Nat.le_of_dvd (by omega : 0 < V) v
        nlinarith [Nat.mul_le_mul hU this]
    have two : 2 ∣ a*(a+d) := by rw [← prod, mul_assoc]; exact dvd_mul_right _ _
    rcases Nat.prime_two.dvd_mul.mp two with ⟨q,h⟩|⟨q,h⟩
    · exact aux q (a+d) (Or.inl ⟨h.symm,rfl⟩)
    · exact aux q a (Or.inr ⟨h.symm,rfl⟩)
  · intro hc
    obtain ⟨a,b,c,ha,hb,hc,hp,hs⟩ := pair_of_composite ht hd hd' hf hw hl he hc
    refine ⟨a.toNat,b.toNat,c.toNat,by omega,by omega,by omega,?_,?_⟩
    · zify
      simpa [ha.le,hb.le,hc.le] using hp
    · omega

/-- The six choices of distinct donor and recipient cover the nonzero residues. -/
theorem away_from_seven (n : ℕ) (hn : 15 ≤ n) (h : n%7 ≠ 0) : sumWithProduct 3 n := by
  have aux (r : ℕ) (i j : Fin 3) (hne : i ≠ j) (hr : 0 < r)
      (hs : 2*n+i.val = 7*r+6+2*j.val) : sumWithProduct 3 n := by
    exact OMA.R_mo_507228_R3.sumWithProduct_of_transfer hr i j hne
      (Nat.even_iff.mpr (by omega)) hs
  have cases : n%7=1 ∨ n%7=2 ∨ n%7=3 ∨ n%7=4 ∨ n%7=5 ∨ n%7=6 := by omega
  rcases cases with h₁|h₁|h₁|h₁|h₁|h₁
  · apply aux (2*(n/7)-1) 1 2 (by decide) (by omega); norm_num; omega
  · apply aux (2*(n/7)) 2 0 (by decide) (by omega); norm_num; omega
  · apply aux (2*(n/7)) 2 1 (by decide) (by omega); norm_num; omega
  · apply aux (2*(n/7)) 0 1 (by decide) (by omega); norm_num; omega
  · apply aux (2*(n/7)) 0 2 (by decide) (by omega); norm_num; omega
  · apply aux (2*(n/7)+1) 1 0 (by decide) (by omega); norm_num; omega

/-- All six primality conditions are necessary for a gap. -/
theorem six_primes (n : ℕ) (hn : 23 ≤ n) (bad : ¬sumWithProduct 3 n) :
    ((n-2)^2+(n-2)+1).Prime ∧ ((n+1)^2+(n+1)+1).Prime ∧
    (if n%2=0 then n^2+3 else (n/2)^2+n/2+1).Prime ∧
    (2*(n-3)^2-1).Prime ∧ (2*(n+3)^2-1).Prime ∧
    (if n%2=0 then 2*(n/2)^2-1 else n^2-2).Prime := by
  have hp := not_not.mp (mt (outside_prime_triple n (by omega)) bad)
  obtain ⟨hl,hr,hm⟩ := hp
  have h₁ : (2*(n-3)^2-1).Prime := by
    by_contra hc
    apply bad
    simpa [Nat.sub_add_cancel (show 3 ≤ n by omega)] using
      (doubled_ends (n-3) (by omega) hc).1
  have h₂ : (2*(n+3)^2-1).Prime := by
    by_contra hc
    apply bad
    simpa using (doubled_ends (n+3) (by omega) hc).2
  refine ⟨hl,hr,hm,h₁,h₂,?_⟩
  split
  · next he => exact not_not.mp (mt (doubled_even n (by omega) he) bad)
  · next he => exact not_not.mp (mt (doubled_odd n (by omega) he) bad)

private lemma sieve (n M : ℕ) (hn : 70 ≤ n) (bad : ¬sumWithProduct 3 n)
    (hM : ∀ q : ℕ, q.Prime → (n/2)^2 ≤ q → q.Coprime M) :
    let k := (n-2)^2+(n-2)+1
    let l := (n+1)^2+(n+1)+1
    let p := if n%2=0 then n^2+3 else (n/2)^2+n/2+1
    let a := 2*(n-3)^2-1
    let b := 2*(n+3)^2-1
    let c := if n%2=0 then 2*(n/2)^2-1 else n^2-2
    Nat.gcd (k*l*p*a*b*c) M = 1 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := six_primes n (by omega) bad
  have s (a : ℕ) (ha : n/2 ≤ a) : (n/2)^2 ≤ a^2 := Nat.pow_le_pow_left ha 2
  have l := s (n-2) (by omega)
  have r := s (n+1) (by omega)
  have t := s (n-3) (by omega)
  have u := s (n+3) (by omega)
  have v := Nat.pow_le_pow_left (show 35 ≤ n/2 by omega) 2
  have z : (n/2)^2+2 ≤ n^2 := by
    have := Nat.pow_le_pow_left (show n/2+2 ≤ n by omega) 2
    apply le_trans _ this
    rw [add_sq]
    omega
  exact (((((hM _ h₁ (by omega)).mul_left (hM _ h₂ (by omega))).mul_left
    (hM _ h₃ (by split <;> omega))).mul_left (hM _ h₄ (by omega))).mul_left
    (hM _ h₅ (by omega))).mul_left (hM _ h₆ (by split <;> omega))

private lemma explicit_triple (n r x y z : ℕ) (hr : 0 < r) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (hs : x+y+z = n) (hp : x*y*z = r*(r+1)*(r+2)) :
    sumWithProduct 3 n := by
  refine ⟨r, hr, ![x,y,z], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hx,hy,hz]
  · simpa [Fin.sum_univ_three] using hs
  · simpa [Fin.prod_univ_three] using hp

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private lemma initial (n : ℕ) (lo : 15 ≤ n) (hi : n < 7140) (hn : n%7 = 0) :
    sumWithProduct 3 n := by
  by_cases h : n < 70
  · have cases : n=21 ∨ n=28 ∨ n=35 ∨ n=42 ∨ n=49 ∨ n=56 ∨ n=63 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply explicit_triple _ 4 2 4 15 <;> decide
    · apply explicit_triple _ 5 2 5 21 <;> decide
    · apply explicit_triple _ 4 1 4 30 <;> decide
    · apply explicit_triple _ 5 1 6 35 <;> decide
    · apply explicit_triple _ 7 3 4 42 <;> decide
    · apply explicit_triple _ 6 1 7 48 <;> decide
    · apply explicit_triple _ 4 1 2 60 <;> decide
  by_contra bad
  have cop := sieve n (Nat.factorial 1024) (by omega) bad (by
    intro q hq hbig
    rw [hq.coprime_iff_not_dvd, hq.dvd_factorial]
    have := Nat.pow_le_pow_left (show 35 ≤ n/2 by omega) 2
    omega)
  have grid : ∀ i : Fin 1010, let n := 7*(i.val+10)
    let k := (n-2)^2+(n-2)+1
    let l := (n+1)^2+(n+1)+1
    let p := if n%2=0 then n^2+3 else (n/2)^2+n/2+1
    let a := 2*(n-3)^2-1
    let b := 2*(n+3)^2-1
    let c := if n%2=0 then 2*(n/2)^2-1 else n^2-2
    Nat.gcd (k*l*p*a*b*c) (Nat.factorial 1024) > 1 := by decide +kernel
  let i : Fin 1010 := ⟨n/7-10,by omega⟩
  have key : 7*(i.val+10) = n := by dsimp [i]; omega
  have ht := grid i
  rw [key] at ht
  exact (ne_of_gt ht) cop

/- A common divisor with this product rules out simultaneous primality.
All entries are strictly smaller than any of the six candidates here.
The four exceptions are checked directly. -/
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8192 in
private theorem certificate :
    let ps : List ℕ := [3,13,17,19,23,31,37,41,43,47,61,67,71,73,
      79,89,97,103,109,113,127,137,139,151,157,163,167,181,
      191,193,199,211,223,229,233,239,241,257,263,271,277,281,
      283,307,311,313,331,337,349,353,359,367,373,379,383,397,
      401,409,421,431,433,439,449,457,463,479,487,499,503,521,
      523,541,547,569,577,593,599,601,607,613,617,619,631,641,
      643,647,661,673,691,709,719,727,733,739,743,751,757,761,
      769,787,809,811,823,829,839,853,857,859,863,877,881,883,
      887,907,919,929,937,953,967,977,983,991,1009,1021,1033,1039,
      1049,1051,1063,1069,1087,1117,1123,1129,1151,1153,1171,1201,1213,1217,
      1223,1231,1237,1249,1279,1289,1291,1297,1303,1319,1321,1327,1361,1367,
      1399,1409,1429,1433,1439,1447,1459,1471,1483,1487,1489,1511,1543,1549,
      1567,1579,1583,1601,1607,1609,1621,1627,1657,1663,1697,1699,1723,1741,
      1747,1753,1759,1777,1789,1823,1831,1871,1873,1879,1889,1933,1951,1993,
      1999,2011,2017,2039,2081,2083,2087,2089,2111,2153,2161,2179,2221,2239,
      2251,2287,2297,2347,2377,2383,2389,2423,2503,2551,2617,2687,2707,2719,
      2731,2749,2753,2777,2791,2803,2851,2887,2953,3001,3019,3023,3041,3067,
      3079,3217,3301,3307,3319,3329,3361,3407,3511,3517,3631,3691,3719,3739,
      3761,3767,3769,3793,3847,3881,3889,3919,3929,3931,4177,4219,4273,4447,
      4507,4519,4703,4721,4759,4793,4817,4871,4903,4933,4943,4951,5179,5233,
      5407,5413,5417,5431,5503,5591,5653,5689,5743,5779,5791,5851,6089,6091,
      6287,6481,6673,6823,6857,7103,7351,7537,7951,8161,8273,8543,8779,9431,
      9463,9679,9697,9769,9859,9931,10009,10099,10271,10333,11497,11593,11617,12049,
      12373,13151,13729,14879,14929,15139,15667,16057,17383,18973,19861,22453,25537,25943,
      26959,28201,28297,30119,33223,33577,37409,42181,42751,44839,45737,48761,65983,67759,
      76369,84991,87421,101009,102367,105037,114199,127207,161743,169693,173297,219829,335207,561559]
    (∀ p ∈ ps, 0 < p ∧ p < 12000000) ∧
    ∀ i : Fin 142, ∀ j : Fin 1000, let n := 7*(1020+i.val*1000+j.val)
    let k := (n-2)^2+(n-2)+1
    let l := (n+1)^2+(n+1)+1
    let p := if n%2=0 then n^2+3 else (n/2)^2+n/2+1
    let a := 2*(n-3)^2-1
    let b := 2*(n+3)^2-1
    let c := if n%2=0 then 2*(n/2)^2-1 else n^2-2
    Nat.gcd (k*l*p*a*b*c) ps.prod > 1 ∨ n ∈ ([118244, 336014, 348425, 629762] : List ℕ) := by
  decide +kernel

/-- Finite verification up to one million, starting at Sun's conjectured threshold. -/
theorem through_million (n : ℕ) (lo : 15 ≤ n) (hi : n ≤ 1000000) :
    sumWithProduct 3 n := by
  by_cases hn : n%7 = 0
  · by_cases h : n < 7140
    · exact initial n lo h hn
    obtain ⟨hl,grid⟩ := certificate
    let i : Fin 142 := ⟨(n/7-1020)/1000,by omega⟩
    let j : Fin 1000 := ⟨(n/7-1020)%1000,by omega⟩
    have key : 7*(1020+i.val*1000+j.val) = n := by dsimp [i,j]; omega
    have hit := grid i j
    rw [key] at hit
    rcases hit with hg|he
    · by_contra bad
      apply (ne_of_gt hg)
      apply sieve n _ (by omega) bad
      intro q hq hbig
      rw [Nat.coprime_list_prod_right_iff]
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := hl p hp
      have := Nat.pow_le_pow_left (show 3570 ≤ n/2 by omega) 2
      exact hq.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr (by omega : p < q)) (Nat.le_of_dvd hp₁ hd))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · apply explicit_triple _ 28377 18918 14189 85137 <;> decide
      · apply explicit_triple _ 99805 119766 49903 166345 <;> decide
      · apply explicit_triple _ 69684 34842 278740 34843 <;> decide
      · apply explicit_triple _ 80885 23110 40443 566209 <;> decide
  · exact away_from_seven n lo hn

/-- The remaining even sums, with the powers of two removed from the middle tests. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 1000000 < n → n%7 = 0 → n%2 = 0 →
    ((n-2)^2+(n-2)+1).Prime → ((n+1)^2+(n+1)+1).Prime → (n^2+3).Prime →
    (2*(n-3)^2-1).Prime → (2*(n+3)^2-1).Prime → (2*(n/2)^2-1).Prime →
    sumWithProduct 3 n

/-- The remaining odd sums. Here the primitive middle tests are different. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, B ≤ n → 1000000 < n → n%7 = 0 → n%2 ≠ 0 →
    ((n-2)^2+(n-2)+1).Prime → ((n+1)^2+(n+1)+1).Prime → ((n/2)^2+n/2+1).Prime →
    (2*(n-3)^2-1).Prime → (2*(n+3)^2-1).Prime → (n^2-2).Prime →
    sumWithProduct 3 n

theorem main : H1 → H2 → OMA.R_mo_507228_R3.H2 := by
  rintro ⟨A,even⟩ ⟨B,odd⟩
  refine ⟨1,max 15 (max A B),by decide,?_⟩
  intro n hn _
  by_cases small : n ≤ 1000000
  · exact through_million n (by omega) small
  by_cases h : n%7 = 0
  · by_contra bad
    obtain ⟨hl,hr,hm,h₁,h₂,h₃⟩ := six_primes n (by omega) bad
    by_cases he : n%2 = 0
    · simp only [if_pos he] at hm h₃
      exact bad (even n (by omega) (by omega) h he hl hr hm h₁ h₂ h₃)
    · simp only [if_neg he] at hm h₃
      exact bad (odd n (by omega) (by omega) h he hl hr hm h₁ h₂ h₃)
  · exact away_from_seven n (by omega) h

end OMA.R_mo_507228_R3_H2_R1
