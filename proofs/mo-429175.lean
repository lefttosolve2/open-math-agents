import OMAStatements.S_mo_429175
import Mathlib

/-!
For every height N we construct two positive definite integral ternary forms
with fixed determinants 1 and 4 such that none of their nontrivial pencil
members of coefficient height at most N is rationally isotropic.
The main result for the original question is Pencil.no_discriminant_bound.
The project statement also asks for unbounded existence for arbitrary input
matrices. Evaluating at the first coordinate vector gives that separately.

Write A=I and B=TᵀT. The integral matrix T(d,e) has determinant 2, and
reduces to diag(2d²,e,e) wherever de=1. For each positive coefficient pair
u,v choose a fresh prime p congruent to 3 modulo 4 dividing 4vu³D⁴−1,
where D contains all previous primes and the nonzero integer |u³−4v³|.
Then d=uD makes the first diagonal coefficient zero modulo p. One of d and
d+p makes it nonzero modulo p². The binary coefficient is nonzero modulo p,
since its vanishing would force u³=4v³ modulo p. Chinese remaindering chooses
d and e satisfying all these conditions simultaneously. For each tested pair,
reduction modulo p forces y and z divisible by p. Reduction modulo p² then
forces x divisible by p as well. Infinite descent excludes nonzero rational
zeros after clearing denominators.
-/

namespace Pencil
open Matrix
variable {R : Type*} [CommRing R]

/-- This integral matrix has determinant two. Its reduction at de=1 is
diagonal with entries 2d²,e,e. -/
def transform (d e : R) : Matrix (Fin 3) (Fin 3) R :=
  let a := d*(2-d*e)
  let b := d*e-1
  let c := 1-d*e
  !![2*a^2,2*b,2*a*b; c*a,e,c*b; c,0,e]

theorem determinant (d e : R) : (transform d e).det = 2 := by
  simp [transform, Matrix.det_fin_three]; ring

theorem gram_det (d e : R) :
    ((transform d e).transpose * transform d e).det = 4 := by
  rw [Matrix.det_mul, Matrix.det_transpose,determinant]; ring

def valForm (u v d e x y z : R) : R :=
  let a := d*(2-d*e)
  let b := d*e-1
  let c := 1-d*e
  u*(x^2+y^2+z^2)-v*((2*a^2*x+2*b*y+2*a*b*z)^2+
    (c*a*x+e*y+c*b*z)^2+(c*x+e*z)^2)

theorem diagonal (u v d e x y z : R) (de : d*e=1) :
    valForm u v d e x y z = (u-4*v*d^4)*x^2+(u-v*e^2)*(y^2+z^2) := by
  simp [valForm,de]; ring

theorem sq_zero {p : ℕ} [Fact p.Prime] (hp : p%4=3) {y z : ZMod p}
    (h : y^2+z^2=0) : y=0 ∧ z=0 := by
  by_cases hz : z=0
  · subst z; simp at h; exact ⟨h,rfl⟩
  exfalso
  apply (ZMod.exists_sq_eq_neg_one_iff.mp ?_) hp
  use y/z
  field_simp
  linear_combination -h

theorem local_dvd {p : ℕ} [hp : Fact p.Prime] (hp3 : p%4=3)
    (u v d e x y z : ℤ) (hxy : (p:ℤ)^2 ∣ d*e-1)
    (hfirst : (p:ℤ) ∣ u-4*v*d^4) (hsimple : ¬ (p:ℤ)^2 ∣ u-4*v*d^4)
    (hbin : ¬ (p:ℤ) ∣ u-v*e^2) (h : valForm u v d e x y z=0) :
    (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z := by
  have hmod (n : ℕ) (hc : (n:ℤ) ∣ d*e-1) :
      (n:ℤ) ∣ (u-4*v*d^4)*x^2+(u-v*e^2)*(y^2+z^2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
    push_cast at he ⊢
    rw [← diagonal _ _ _ _ _ _ _ (sub_eq_zero.mp he)]
    have H := congrArg (fun r : ℤ => (r : ZMod n)) h
    unfold valForm at H ⊢
    push_cast at H
    exact H
  have hdvd : (p:ℤ) ∣ (p:ℤ)^2 := dvd_pow_self _ (by decide : 2 ≠ 0)
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hmod p (hdvd.trans hxy))
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hfirst
  have hne := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hbin
  push_cast at hm hzero hne
  rw [hzero,zero_mul,zero_add] at hm
  obtain ⟨hy,hz⟩ := sq_zero hp3 (mul_eq_zero.mp hm |>.resolve_left hne)
  have hy' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  refine ⟨?_,hy',hz'⟩
  have h2 := hmod (p^2) (by simpa using hxy)
  push_cast at h2
  have hs := dvd_add (pow_dvd_pow_of_dvd hy' 2) (pow_dvd_pow_of_dvd hz' 2)
  have hf := (dvd_add_left (hs.mul_left (u-v*e^2))).mp h2
  obtain ⟨k,hk⟩ := hfirst
  rw [hk,pow_two (p:ℤ),mul_assoc] at hf
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpk := (mul_dvd_mul_iff_left hp0).mp hf
  have hprim : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  rcases hprim.dvd_mul.mp hpk with ha|ha
  · exact False.elim (hsimple (hk ▸ by simpa [pow_two] using mul_dvd_mul_left (p:ℤ) ha))
  · exact hprim.dvd_of_dvd_pow ha

theorem prime_three {n : ℕ} : n%4=3 → ∃ p, p.Prime ∧ p%4=3 ∧ p ∣ n := by
  induction n using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime p hp => exact fun h => ⟨p,hp,h,dvd_refl _⟩
  | mul a b ha hb =>
    intro h
    have hor : a%4=3 ∨ b%4=3 := by
      rw [Nat.mul_mod] at h
      have ha' := Nat.mod_lt a (by decide : 0<4)
      have hb' := Nat.mod_lt b (by decide : 0<4)
      interval_cases a%4 <;> interval_cases b%4 <;> norm_num at *
    rcases hor with h | h
    · obtain ⟨p,hp,h3,hd⟩ := ha h; exact ⟨p,hp,h3,hd.trans (dvd_mul_right _ _)⟩
    · obtain ⟨p,hp,h3,hd⟩ := hb h; exact ⟨p,hp,h3,hd.trans (dvd_mul_left _ _)⟩

theorem cube_ne (u v : ℕ) (hv : v ≠ 0) : u^3 ≠ 4*v^3 := by
  intro eq
  have H := congrArg (fun n : ℕ => n.factorization 2) eq
  simp only [Nat.factorization_mul (by decide : 4 ≠ 0) (pow_ne_zero _ hv),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at H
  have h : (4:ℕ).factorization 2 = 2 := Nat.factorization_pow_self (n:=2) Nat.prime_two
  omega

/-- A fresh prime where the specified coefficient ratio becomes a fourth
power. For K divisible by every forbidden prime, 4 v u³ K⁴ − 1 is 3 mod 4. -/
theorem fresh (u v D : ℕ) (hu : 0<u) (hv : 0<v) (hD : 0<D) :
    ∃ p d : ℕ, p.Prime ∧ p%4=3 ∧ ¬ p ∣ D ∧
      (u : ZMod p) ≠ 0 ∧ (v : ZMod p) ≠ 0 ∧ (d : ZMod p) ≠ 0 ∧
      (u : ZMod p) = 4*v*(d:ZMod p)^4 := by
  let m := v*u^3*D^4
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨p,hp,h3,hd⟩ := prime_three (n:=4*m-1) (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have h1 : (4:ZMod p)*m=1 := by
    have H := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub (by omega : 1≤4*m)] at H
    push_cast at H; exact sub_eq_zero.mp H
  dsimp [m] at h1
  push_cast at h1
  have U : (u:ZMod p) ≠ 0 := by intro e; simp [e] at h1
  have V : (v:ZMod p) ≠ 0 := by intro e; simp [e] at h1
  have hD' : (D:ZMod p) ≠ 0 := by intro e; simp [e] at h1
  refine ⟨p,u*D,hp,h3,mt (ZMod.natCast_eq_zero_iff _ _).mpr hD', U,V,?_,?_⟩
  · push_cast; exact mul_ne_zero U hD'
  · push_cast; linear_combination -(u:ZMod p)*h1

structure Good (p u v d e : ℕ) : Prop where
  inv : (d:ZMod (p^2))*e=1
  simple : (u:ZMod (p^2)) ≠ 4*v*(d:ZMod (p^2))^4
  first : (u:ZMod p) = 4*v*(d:ZMod p)^4
  binary : (u:ZMod p) ≠ v*(e:ZMod p)^2

theorem tune {p u v d : ℕ} [hp : Fact p.Prime] (hp3 : p%4=3)
    (hv : (v:ZMod p)≠0) (hd : (d:ZMod p)≠0) :
    ∃ k : ℕ, (k:ZMod p)=d ∧ (u:ZMod (p^2)) ≠ 4*v*(k:ZMod (p^2))^4 := by
  by_cases H : (u:ZMod (p^2)) = 4*v*(d:ZMod (p^2))^4
  · refine ⟨d+p,by simp,?_⟩
    intro H'
    have convertDvd (a : ℤ) (ha : (a:ZMod (p^2))=0) : (p:ℤ)^2 ∣ a := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
    have hm : (p:ℤ)^2 ∣ (4:ℤ)*v*((d:ℤ)+p)^4 - 4*v*(d:ℤ)^4 := by
      apply convertDvd; push_cast at H' ⊢; rw [← H',← H,sub_self]
    have ht : (p:ℤ)^2 ∣ (4:ℤ)*v*((d:ℤ)+p)^4 - 4*v*(d:ℤ)^4 -
        (p:ℤ)*(16*v*(d:ℤ)^3) :=
      ⟨4*v*(6*(d:ℤ)^2 + 4*d*p + (p:ℤ)^2),by ring⟩
    have hh := dvd_sub hm ht
    rw [sub_sub_cancel, pow_two (p:ℤ)] at hh
    have hc := (mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero : (p:ℤ) ≠ 0)).mp hh
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
    push_cast at hz
    have ht : (2:ZMod p) ≠ 0 := by
      have hnp : ¬p ∣ 2 := by intro H2; have := Nat.le_of_dvd (by decide : 0<2) H2; omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hnp
    rw [show (16:ZMod p) = 2^4 by norm_num] at hz
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht) hv) (pow_ne_zero _ hd)) hz
  · exact ⟨d,rfl,H⟩

theorem pick (u v m : ℕ) (hu : 0<u) (hv : 0<v) (hm : 0 < m) :
    ∃ p d e : ℕ, p.Prime ∧ p%4=3 ∧ ¬p ∣ m ∧ Good p u v d e := by
  let t : ℤ := (u:ℤ)^3-4*(v:ℤ)^3
  have ht : t ≠ 0 := by
    apply sub_ne_zero.mpr; exact_mod_cast cube_ne u v hv.ne'
  have ha : 0<t.natAbs := Int.natAbs_pos.mpr ht
  obtain ⟨p,a,hp,h3,hf,hu',hv',ha',heq⟩ := fresh u v (m*t.natAbs) hu hv (Nat.mul_pos hm ha)
  let _ : Fact p.Prime := ⟨hp⟩
  have hf' : ¬p ∣ t.natAbs := fun h => hf (dvd_mul_of_dvd_right h _)
  have htc : (u:ZMod p)^3 ≠ 4*(v:ZMod p)^3 := by
    intro h
    apply hf'
    have hc : (t:ZMod p)=0 := by dsimp [t]; push_cast; exact sub_eq_zero.mpr h
    exact_mod_cast (Int.natCast_dvd_natCast.mp ((Int.dvd_natAbs).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)))
  obtain ⟨d,hda,hs⟩ := tune h3 hv' ha'
  have hdc : d.Coprime (p^2) := by
    apply Nat.Coprime.pow_right
    apply (hp.coprime_iff_not_dvd.mpr ?_).symm
    exact mt (ZMod.natCast_eq_zero_iff _ _).mpr (hda ▸ ha')
  let e := ((d:ZMod (p^2))⁻¹).val
  have H : (d:ZMod (p^2))*e=1 := ZMod.mul_val_inv hdc
  have H1 : (d:ZMod p)*e=1 := by
    have H' : ((d*e:ℕ):ZMod (p^2))=(1:ℕ) := by push_cast; exact H
    have hc := ((ZMod.natCast_eq_natCast_iff _ _ _).mp H').of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  refine ⟨p,d,e,hp,h3,fun h => hf (dvd_mul_of_dvd_left h _),H,hs,hda ▸ heq,?_⟩
  intro he
  apply htc
  calc (u:ZMod p)^3 = (4*v*(d:ZMod p)^4) * (v*(e:ZMod p)^2)^2 := by
         rw [← hda] at heq; rw [← heq,← he]; ring
       _ = 4*(v:ZMod p)^3*((d:ZMod p)*e)^4 := by ring
       _ = _ := by rw [H1]; ring

theorem Good.transfer {p u v a b d e : ℕ} (h : Good p u v a b)
    (hd : d ≡ a [MOD p^2]) (he : e ≡ b [MOD p^2]) : Good p u v d e := by
  have D := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
  have E := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have dvd : p ∣ p^2 := dvd_pow_self _ (by decide : 2 ≠ 0)
  have D' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hd.of_dvd dvd)
  have E' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (he.of_dvd dvd)
  exact ⟨D ▸ E ▸ h.inv,D ▸ h.simple,D' ▸ h.first,E' ▸ h.binary⟩

theorem simultaneous (s : List (ℕ × ℕ)) :
    ∃ m a b : ℕ, 0 < m ∧ ∀ d e : ℕ, d ≡ a [MOD m] → e ≡ b [MOD m] →
    ∀ w ∈ s, ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ Good p (w.1+1) (w.2+1) d e := by
  induction s with
  | nil => exact ⟨1,0,0,by decide,by simp⟩
  | cons w ws ih =>
    obtain ⟨m,r,t,hm,H⟩ := ih
    obtain ⟨p,a,b,hp,h3,hn,hgood⟩ := pick (w.1+1) (w.2+1) m (by omega) (by omega) hm
    have cop : m.Coprime (p^2) := (hp.coprime_iff_not_dvd.mpr hn).symm.pow_right _
    let dr := Nat.chineseRemainder cop r a
    let et := Nat.chineseRemainder cop t b
    refine ⟨m*p^2,dr.val,et.val,Nat.mul_pos hm (pow_pos hp.pos _),?_⟩
    intro d e hd he q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨p,hp,h3,hgood.transfer
        ((hd.of_dvd (dvd_mul_left _ _)).trans dr.property.2)
        ((he.of_dvd (dvd_mul_left _ _)).trans et.property.2)⟩
    · exact H d e ((hd.of_dvd (dvd_mul_right _ _)).trans dr.property.1)
        ((he.of_dvd (dvd_mul_right _ _)).trans et.property.1) q hq

theorem hom (u v d e t x y z : R) :
    valForm u v d e (t*x) (t*y) (t*z) = t^2*valForm u v d e x y z := by
  unfold valForm; ring

theorem primitive_obstruction {p u v d e : ℕ} (hp : p.Prime) (h3 : p%4=3)
    (h : Good p u v d e) (x y z : ℤ)
    (hzero : valForm (u:ℤ) v d e x y z=0) : x=0 ∧ y=0 ∧ z=0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have reduce (x y z : ℤ) (H : valForm (u:ℤ) v d e x y z=0) :
      (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z := by
    apply local_dvd h3 _ _ _ _ _ _ _ _ _ _ _ H
    · have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((d:ℤ)*e-1) (p^2)).mp
      push_cast at h1; exact h1 (sub_eq_zero.mpr h.inv)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast; exact sub_eq_zero.mpr h.first
    · have h1 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd ((u:ℤ)-4*v*(d:ℤ)^4) (p^2)).mpr
      push_cast at h1; exact h1 (sub_ne_zero.mpr h.simple)
    · apply mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr; push_cast
      exact sub_ne_zero.mpr h.binary
  generalize hn : x.natAbs + y.natAbs + z.natAbs = n
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    by_cases hn0 : n=0
    · subst n; simp_all
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := reduce x y z hzero
    subst x; subst y; subst z
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at hn
    have hn' : a.natAbs+b.natAbs+c.natAbs < n := by
      have eq : p*(a.natAbs+b.natAbs+c.natAbs)=n := by simpa [Nat.mul_add] using hn
      have pos : 0 < a.natAbs+b.natAbs+c.natAbs := by by_contra! h'; rw [show _+_+_=0 by omega,Nat.mul_zero] at eq; omega
      nlinarith [hp.two_le]
    rw [hom] at hzero
    have h0 := ih _ hn' a b c (by
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))) rfl
    simp [h0.1,h0.2.1,h0.2.2]

theorem rational_obstruction {p u v d e : ℕ} (hp : p.Prime) (h3 : p%4=3)
    (h : Good p u v d e) (x y z : ℚ) (hz : valForm (u:ℚ) v d e x y z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  let a : ℤ := x.num*y.den*z.den
  let b : ℤ := y.num*x.den*z.den
  let c : ℤ := z.num*x.den*y.den
  let D : ℚ := x.den*y.den*z.den
  have scale (t : ℚ) : (t.den:ℚ)*t=t.num := by
    calc _ = (t.den:ℚ)*((t.num:ℚ)/t.den) := by rw [Rat.num_div_den]
         _ = _ := by field_simp
  have hx : D*x=(a:ℚ) := by dsimp [D,a]; push_cast; linear_combination (y.den:ℚ)*z.den*scale x
  have hy : D*y=(b:ℚ) := by dsimp [D,b]; push_cast; linear_combination (x.den:ℚ)*z.den*scale y
  have hzz : D*z=(c:ℚ) := by dsimp [D,c]; push_cast; linear_combination (x.den:ℚ)*y.den*scale z
  have heq := hom (u:ℚ) v d e D x y z
  rw [hx,hy,hzz,hz,mul_zero] at heq
  have hint : valForm (u:ℤ) v d e a b c = 0 := by
    apply (Int.cast_injective (α:=ℚ))
    simp only [Int.cast_zero]
    unfold valForm; dsimp only; push_cast; exact heq
  obtain ⟨ha,hb,hc⟩ := primitive_obstruction hp h3 h _ _ _ hint
  have hD : D ≠ 0 := by dsimp [D]; positivity
  rw [ha,Int.cast_zero] at hx
  rw [hb,Int.cast_zero] at hy
  rw [hc,Int.cast_zero] at hzz
  exact ⟨(mul_eq_zero.mp hx).resolve_left hD,(mul_eq_zero.mp hy).resolve_left hD,
    (mul_eq_zero.mp hzz).resolve_left hD⟩

abbrev Vec := Fin 3 → ℚ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

def form (A : Mat) (x : Vec) : ℚ :=
  ∑ i, ∑ j, x i*(A i j:ℚ)*x j

def normSq (x : Vec) : ℚ := (x 0)^2+(x 1)^2+(x 2)^2

theorem normSq_pos {x : Vec} (hx : x ≠ 0) : 0 < normSq x := by
  by_contra! h
  apply hx; unfold normSq at h
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 2)]
  funext i; fin_cases i <;> assumption

theorem one_form (x : Vec) : form 1 x=normSq x := by
  simp [form,Fin.sum_univ_three,Matrix.one_apply,normSq]; ring

theorem gram_form (d e : ℕ) (x : Vec) :
    form ((transform (d:ℤ) e).transpose * transform (d:ℤ) e) x =
    normSq ((transform (d:ℚ) e).mulVec x) := by
  simp [form,Fin.sum_univ_three,Matrix.mul_apply,Matrix.mulVec,dotProduct,normSq,transform]; ring

theorem value (u v d e : ℕ) (x : Vec) :
    (u:ℚ)*form 1 x-v*form ((transform (d:ℤ) e).transpose * transform (d:ℤ) e) x =
      valForm (u:ℚ) v d e (x 0) (x 1) (x 2) := by
  rw [one_form,gram_form]
  simp [normSq,transform,Matrix.mulVec,dotProduct,Fin.sum_univ_three,valForm]

/-- Even among positive definite ternary Gram matrices of determinants 1 and 4,
no coefficient-height bound forces an isotropic member of the pencil. -/
theorem no_discriminant_bound (N : ℕ) :
    ∃ A B : Mat, A.IsSymm ∧ B.IsSymm ∧ A.det=1 ∧ B.det=4 ∧
      (∀ x : Vec, x ≠ 0 → 0 < form A x ∧ 0 < form B x) ∧
      ∀ u v : ℤ, u.natAbs ≤ N → v.natAbs ≤ N → (u ≠ 0 ∨ v ≠ 0) →
        ∀ x : Vec, x ≠ 0 → (u:ℚ)*form A x-(v:ℚ)*form B x ≠ 0 := by
  let s := (List.range N).product (List.range N)
  obtain ⟨m,d,e,_,H⟩ := simultaneous s
  let T := transform (d:ℤ) e
  let B := T.transpose*T
  have pos (x : Vec) (hx : x ≠ 0) : 0 < form 1 x ∧ 0 < form B x := by
    rw [one_form,gram_form]
    refine ⟨normSq_pos hx,normSq_pos ?_⟩
    intro h; apply hx
    apply Matrix.mulVec_injective_of_det_ne_zero (M:=transform (d:ℚ) e) (by rw [determinant]; norm_num)
    simpa using h
  refine ⟨1,B,by simp [Matrix.IsSymm],by simp [B,Matrix.IsSymm],
    Matrix.det_one,gram_det _ _,pos,?_⟩
  have prohibit (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hiN : i≤N) (hjN : j≤N)
      (x : Vec) (hx : x≠0) : (i:ℚ)*form 1 x-j*form B x ≠ 0 := by
    have hw : (i-1,j-1) ∈ s := by simp [s]; omega
    obtain ⟨p,hp,h3,h⟩ := H d e (Nat.ModEq.refl _) (Nat.ModEq.refl _) _ hw
    simp only [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] at h
    intro hzero
    rw [show B = _ from rfl,value] at hzero
    obtain ⟨h0,h1,h2⟩ := rational_obstruction hp h3 h _ _ _ hzero
    apply hx; funext k; fin_cases k <;> assumption
  intro u v hu hv huv x hx hzero
  obtain ⟨hA,hB⟩ := pos x hx
  have un : u ≠ 0 := by
    rintro rfl; simp at hzero; rcases hzero with hz|hz <;> simp_all [ne_of_gt]
  have vn : v ≠ 0 := by
    rintro rfl; simp at hzero; rcases hzero with hz|hz <;> simp_all [ne_of_gt]
  have P := prohibit u.natAbs v.natAbs (Int.natAbs_pos.mpr un) (Int.natAbs_pos.mpr vn) hu hv x hx
  apply P
  have habs := congrArg abs (sub_eq_zero.mp hzero)
  rw [abs_mul,abs_mul,abs_of_pos hA,abs_of_pos hB] at habs
  apply sub_eq_zero.mpr
  simpa only [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] using habs
end Pencil

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  let x : Fin 3 → ℚ := ![1,0,0]
  have hx : x ≠ 0 := by intro h; simpa [x] using congrFun h 0
  by_cases h : A 0 0 = 0
  · exact ⟨1,0,Or.inl one_ne_zero,x,hx,by simp [x,Fin.sum_univ_three,h]⟩
  · exact ⟨B 0 0,A 0 0,Or.inr h,x,hx,by simp [x,Fin.sum_univ_three]; ring⟩
