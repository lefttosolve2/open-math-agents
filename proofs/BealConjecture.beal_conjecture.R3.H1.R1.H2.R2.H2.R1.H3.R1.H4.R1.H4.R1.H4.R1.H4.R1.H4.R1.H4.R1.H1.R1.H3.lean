import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

namespace BealLayers.Golden

/-- Integers of the real quadratic field of discriminant five. -/
abbrev G := QuadraticAlgebra ℤ 1 1

theorem golden_norm (z:G) : z.norm=z.re^2+z.re*z.im-z.im^2 := by
  rw [QuadraticAlgebra.norm_def]; ring

private theorem golden_norm_ne {z:G} (hz:z≠0) : z.norm≠0 := by
  intro eq
  rw [golden_norm] at eq
  by_cases zi : z.im=0
  · rw [zi] at eq
    apply hz
    ext <;> simp <;> nlinarith
  · have ziQ : (z.im:ℚ)≠0 := by exact_mod_cast zi
    have eqQ : (z.re:ℚ)^2+z.re*z.im-(z.im:ℚ)^2=0 := by exact_mod_cast eq
    apply (by norm_num : ¬IsSquare (5:ℚ))
    refine ⟨(2*z.re+z.im)/z.im,?_⟩
    field_simp
    linarith only [eqQ]

private def gsize (z:G) := z.norm.natAbs

private def rounded (a b:ℤ) := if 0<b then round ((a:ℚ)/b) else -round ((a:ℚ)/(-b))

private theorem round_pos_bound {a b:ℤ} (hb:0<b) :
    4*(a-b*round ((a:ℚ)/b))^2≤b^2 := by
  let q := round ((a:ℚ)/b)
  have pos : (0:ℚ)<b := by exact_mod_cast hb
  obtain ⟨lo,hi⟩ := abs_le.mp (abs_sub_round ((a:ℚ)/b))
  have hh := (div_le_iff₀ pos).mp (show (a:ℚ)/b ≤ q+1/2 by dsimp [q]; linarith)
  have hl := (le_div_iff₀ pos).mp (show (q:ℚ)-1/2 ≤ a/b by dsimp [q]; linarith)
  have sq := mul_nonneg (show (0:ℚ)≤b+2*(a-b*q) by linarith)
    (show (0:ℚ)≤b-2*(a-b*q) by linarith)
  change 4*(a-b*q)^2≤b^2
  exact_mod_cast (show (4:ℚ)*((a:ℚ)-b*q)^2≤b^2 by nlinarith)

private theorem rounded_bound (a b:ℤ) (hb:b≠0) : 4*(a-b*rounded a b)^2≤b^2 := by
  by_cases pos : 0<b
  · simpa [rounded,pos] using round_pos_bound (a:=a) pos
  · have h := round_pos_bound (a:=a) (show 0< -b by omega)
    simpa [rounded,pos] using h

private def gquo (x y:G) : G :=
  ⟨rounded (x*star y).re y.norm,rounded (x*star y).im y.norm⟩
private def grem (x y:G) := x-y*gquo x y

private theorem gsmall (x y:G) (hy:y≠0) : gsize (grem x y)<gsize y := by
  have yn := golden_norm_ne hy
  let z := x*star y
  let r := z.re-y.norm*(gquo x y).re
  let s := z.im-y.norm*(gquo x y).im
  have rr : 4*r^2≤y.norm^2 := rounded_bound _ _ yn
  have ss : 4*s^2≤y.norm^2 := rounded_bound _ _ yn
  have rp : grem x y*star y=z-algebraMap ℤ G y.norm*gquo x y := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]; dsimp only [grem,z]; ring
  have np : (grem x y).norm*y.norm=r^2+r*s-s^2 := by
    rw [←QuadraticAlgebra.norm_star y,←map_mul,rp,golden_norm]
    dsimp only [r,s]
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  have h0 : 0<y.norm^2 := sq_pos_of_ne_zero yn
  have bound : |r^2+r*s-s^2|<y.norm^2 := abs_lt.mpr
    ⟨by nlinarith [sq_nonneg (r+s),sq_nonneg r],
     by nlinarith [sq_nonneg (r-s),sq_nonneg s]⟩
  rw [←np,abs_mul,←sq_abs y.norm,sq] at bound
  have lt : |(grem x y).norm| < |y.norm| := lt_of_mul_lt_mul_right bound (abs_nonneg _)
  exact_mod_cast (show ((gsize (grem x y):ℕ):ℤ)<((gsize y:ℕ):ℤ) by
    simpa only [gsize,Int.natCast_natAbs] using lt)

instance goldenEuclideanDomain : EuclideanDomain G :=
  { (inferInstance : CommRing G), (inferInstance : Nontrivial G) with
    quotient := gquo
    remainder := grem
    quotient_zero := by intro a; ext <;> simp [gquo,rounded]
    quotient_mul_add_remainder_eq := by intro a b; dsimp [grem]; ring
    r := fun x y => gsize x<gsize y
    r_wellFounded := (measure gsize).wf
    remainder_lt := gsmall
    mul_left_not_lt := by
      intro x y hy
      change ¬gsize (x*y)<gsize x
      simp only [gsize,map_mul,Int.natAbs_mul]
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (golden_norm_ne hy))) }

/-- Multiplying a scalar-mod-five unit by one of the adjacent fifth powers
of the fundamental unit shrinks its second coordinate. -/
private theorem golden_unit_shrink {a b:ℤ} (hb:b≠0) (hN:|a^2+5*a*b-25*b^2|=1) :
    |a+8*b| < |b| ∨ |a-3*b| < |b| := by
  by_contra! h
  let L := a+8*b
  let R := a-3*b
  have prod : L*R=b^2+(a^2+5*a*b-25*b^2) := by dsimp [L,R]; ring
  have bd : |L| * |R| ≤ b^2+1 := by
    rw [←abs_mul,prod,←hN]
    exact (abs_add_le ..).trans (by rw [abs_of_nonneg (sq_nonneg b)])
  have dif : 11 * |b| ≤ |L| + |R| := by
    have eq : L-R=11*b := by dsimp [L,R]; ring
    have e := abs_sub L R
    rw [eq,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤11)] at e
    exact e
  have l : |b| ≤ |L| := h.1
  have r : |b| ≤ |R| := h.2
  have m1 := mul_le_mul_of_nonneg_left r (abs_nonneg L)
  have m2 := mul_le_mul_of_nonneg_right l (abs_nonneg R)
  have m3 := mul_le_mul_of_nonneg_right dif (abs_nonneg b)
  nlinarith only [bd,m1,m2,m3,sq_abs b,sq_pos_of_ne_zero hb]

private abbrev phi : G := ⟨0,1⟩
private abbrev iphi : G := ⟨-1,1⟩

/-- The units of the golden integer ring congruent to a scalar modulo
five are exactly fifth powers of units. -/
theorem golden_scalar_unit_fifth (z:G) (hn:|z.norm|=1) (hz:5∣z.im) : ∃w:G,z=w^5 := by
  obtain ⟨b,hb⟩ := hz
  generalize he : b.natAbs=n
  induction n using Nat.strong_induction_on generalizing z b with
  | h n ih =>
    by_cases bn : b=0
    · have zi : z.im=0 := by simp [hb,bn]
      have eq : |z.re^2|=1 := by simpa [golden_norm,zi] using hn
      have zp : z.re=1 ∨ z.re= -1 := by rw [abs_of_nonneg (sq_nonneg _)] at eq; exact sq_eq_one_iff.mp eq
      rcases zp with e|e
      · exact ⟨1,by ext <;> simp [zi,e] <;> decide⟩
      · exact ⟨-1,by ext <;> simp [zi,e] <;> decide⟩
    · have hN : |z.re^2+5*z.re*b-25*b^2|=1 := by
        rw [golden_norm,hb] at hn
        convert hn using 2 <;> ring
      rcases golden_unit_shrink bn hN with l|r
      · let v := z*phi^5
        have hv : v.im=5*(z.re+8*b) := by
          dsimp only [v]; rw [show phi^5=(⟨3,5⟩:G) by decide,QuadraticAlgebra.im_mul,hb]; dsimp; ring
        have vn : |v.norm|=1 := by simp [v,map_mul,map_pow,show phi.norm= -1 by decide,hn]
        have lt : (z.re+8*b).natAbs<n := by rw [←he]; exact_mod_cast (show ((z.re+8*b).natAbs:ℤ)<(b.natAbs:ℤ) by simpa only [Int.natCast_natAbs])
        obtain ⟨w,hw⟩ := ih _ lt v vn _ hv rfl
        refine ⟨w*iphi,?_⟩
        rw [mul_pow,←hw]
        dsimp only [v]
        rw [mul_assoc,←mul_pow,show phi*iphi=1 by decide,one_pow,mul_one]
      · let v := z*iphi^5
        have hv : v.im=5*(z.re-3*b) := by
          dsimp only [v]; rw [show iphi^5=(⟨-8,5⟩:G) by decide,QuadraticAlgebra.im_mul,hb]; dsimp; ring
        have vn : |v.norm|=1 := by simp [v,map_mul,map_pow,show iphi.norm= -1 by decide,hn]
        have lt : (z.re-3*b).natAbs<n := by rw [←he]; exact_mod_cast (show ((z.re-3*b).natAbs:ℤ)<(b.natAbs:ℤ) by simpa only [Int.natCast_natAbs])
        obtain ⟨w,hw⟩ := ih _ lt v vn _ hv rfl
        refine ⟨w*phi,?_⟩
        rw [mul_pow,←hw]
        dsimp only [v]
        rw [mul_assoc,←mul_pow,show iphi*phi=1 by decide,one_pow,mul_one]

end BealLayers.Golden

namespace BealLayers.Golden

abbrev K := QuadraticAlgebra ℚ 1 1

instance goldenIrreducible : Fact (∀r:ℚ, r^2≠1+1*r) := ⟨by
  intro r h
  apply (by norm_num : ¬IsSquare (5:ℚ))
  exact ⟨2*r-1,by linear_combination -4*h⟩⟩

def phiK : K := ⟨0,1⟩
def phiG : G := ⟨0,1⟩

theorem phi_square : phiK^2=phiK+1 := by ext <;> norm_num [phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show (1:K).re=1 by rfl,show (1:K).im=0 by rfl]
theorem phiG_square : phiG^2=phiG+1 := by decide

def embed : G →+* K where
  toFun x := ⟨x.re,x.im⟩
  map_one' := by ext <;> rfl
  map_zero' := by ext <;> rfl
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

@[simp] theorem embed_phi : embed phiG=phiK := rfl

theorem embed_injective : Function.Injective embed := by
  intro a b h
  apply QuadraticAlgebra.ext
  · have e := congrArg QuadraticAlgebra.re h
    change (a.re:ℚ)=(b.re:ℚ) at e
    exact_mod_cast e
  · have e := congrArg QuadraticAlgebra.im h
    change (a.im:ℚ)=(b.im:ℚ) at e
    exact_mod_cast e

@[simp] theorem embed_zero_iff {a : G} : embed a=0 ↔ a=0 := by
  exact embed_injective.eq_iff' (map_zero embed)

theorem reduced_rep (x : K) : ∃ a b : G, b ≠ 0 ∧ IsRelPrime a b ∧ x=embed a/embed b := by
  let m := x.re.den
  let n := x.im.den
  let A : G := ⟨x.re.num*n,x.im.num*m⟩
  let B : G := ⟨(m:ℤ)*n,0⟩
  have m0 : m≠0 := x.re.den_ne_zero
  have n0 : n≠0 := x.im.den_ne_zero
  have B0 : B≠0 := by
    intro h
    have hh := congrArg QuadraticAlgebra.re h
    change (m:ℤ)*n=0 at hh
    exact (mul_ne_zero (by exact_mod_cast m0) (by exact_mod_cast n0)) hh
  have den (y : ℚ) : (y.num:ℚ)=y*y.den :=
    (div_eq_iff (by exact_mod_cast y.den_ne_zero)).mp y.num_div_den
  have first : x*embed B=embed A := by
    ext
    · change x.re*((m:ℤ)*n:ℤ)+(1:ℚ)*x.im*0 = ((x.re.num*(n:ℤ):ℤ):ℚ)
      push_cast
      rw [den x.re]
      dsimp [m]; ring
    · change x.re*0+x.im*((m:ℤ)*n:ℤ)+1*x.im*0 = ((x.im.num*(m:ℤ):ℤ):ℚ)
      push_cast
      rw [den x.im]
      dsimp [n]; ring
  obtain ⟨a,b,d,hcop,hA,hB⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A B B0
  have d0 : d≠0 := by intro h; exact B0 (by simpa [h] using hB.symm)
  have b0 : b≠0 := by intro h; exact B0 (by simpa [h] using hB.symm)
  refine ⟨a,b,b0,hcop,(eq_div_iff (mt embed_zero_iff.mp b0)).mpr ?_⟩
  rw [← hB,← hA,map_mul,map_mul] at first
  exact mul_left_cancel₀ (mt embed_zero_iff.mp d0) (by linear_combination first)

end BealLayers.Golden

namespace BealLayers.QuinticTransfer
open BealLayers.Golden


abbrev L := QuadraticAlgebra K (-1) (phiK-1)
def zz : L := ⟨0,1⟩
def zbar : L := ⟨phiK-1,-1⟩
def scalar (t:ℚ) : L := ⟨⟨t,0⟩,0⟩
def inc (k:K) : L := ⟨k,0⟩

def num {R:Type*} [CommRing R] (x:R) := -3*x^4+8*x^3-18*x^2+8*x-3
def den {R:Type*} [CommRing R] (x:R) := 4*(x^4-x^3+x^2-x+1)
def biq {R:Type*} [CommRing R] (S P D T:R) :=
  (S^2-4*P*D)*T^2+(-2*P*S-4*P*D+6*S*D+8*D^2)*T+(P^2+6*P*D+8*S*D+17*D^2)

def sumCoord (t:ℚ) : K := ⟨-24*t^8-44*t^7-64*t^6-104*t^5-120*t^4-104*t^3-64*t^2-44*t-24,44*t^7+84*t^6+60*t^5+40*t^4+60*t^3+84*t^2+44*t⟩

def prodCoord (t:ℚ) : K := ⟨9*t^8+24*t^7+64*t^6+144*t^5+315*t^4+144*t^3+64*t^2+24*t+9,-24*t^7-54*t^6-120*t^5-55*t^4-120*t^3-54*t^2-24*t⟩

def denCoord (t:ℚ) : K := ⟨16*t^8+16*t^7+16*t^6+16*t^5+16*t^3+16*t^2+16*t+16,-16*t^7-16*t^6-16*t^2-16*t⟩

end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden

def beta : K := -(phiK+2)
theorem inc_map (t:K) : inc t=algebraMap K L t := rfl

instance cyclotomic_field : Fact (∀ r:K,r^2≠ -1+(phiK-1)*r) := ⟨by
  intro r hr
  have eq : (2*r-(phiK-1))^2=beta := by
    dsimp [beta]; linear_combination 4*hr+phi_square
  have N:=congrArg QuadraticAlgebra.norm eq
  rw [map_pow] at N
  have b : QuadraticAlgebra.norm beta=5 := by
    norm_num [beta,phiK,QuadraticAlgebra.norm_def,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  rw [b] at N
  exact (by norm_num : ¬IsSquare (5:ℚ)) ⟨_,by simpa [sq] using N.symm⟩⟩

def quart {R:Type*} [CommRing R] (x:R) := x^4-x^3+x^2-x+1
def cubic {R:Type*} [CommRing R] (x:R) := (x+2)*(x^2-x-1)

/-- Covariants of the reciprocal binary quartic give a point on its Jacobian. -/
theorem quartic_hessian {F:Type*} [Field F] [CharZero F] {x v:F}
    (h:v^2=quart x) (nz:quart x≠0) :
    ∃Y:F, Y^2=cubic (num x/den x) := by
  refine ⟨v*(-5*x^6+30*x^5-25*x^4+25*x^2-30*x+5)/(8*(quart x)^2),?_⟩
  change _=cubic (num x/(4*quart x))
  dsimp only [cubic,num]
  rw [div_pow,mul_pow,h]
  field_simp [nz]
  dsimp [quart]; ring

def anti := zz-zbar
theorem anti_sq : anti^2=inc beta := by
  apply QuadraticAlgebra.ext
  · simp [anti,zz,zbar,inc,beta,sq,QuadraticAlgebra.re_mul] <;> linear_combination phi_square
  · simp [anti,zz,zbar,inc,beta,sq,QuadraticAlgebra.im_mul] <;> ring

theorem fixed_inc {t:L} (h:star t=t) : t=inc t.re := by
  have e:=congrArg QuadraticAlgebra.im h
  apply QuadraticAlgebra.ext
  · rfl
  change t.im=0
  change -t.im=t.im at e
  linear_combination -(1/2:K)*e

theorem anti_inc {s:L} (h:star s= -s) : s=anti*inc (s.im/2) := by
  have e:=congrArg QuadraticAlgebra.re h
  change s.re+(phiK-1)*s.im= -s.re at e
  apply QuadraticAlgebra.ext
  · simp [anti,zz,zbar,inc,QuadraticAlgebra.re_mul]; linear_combination (1/2:K)*e
  · simp [anti,zz,zbar,inc,QuadraticAlgebra.im_mul]; ring

private theorem transfer_eq {s t:K} {S T:L} (es:S=anti*inc s) (et:T=inc t)
    (pt:S^2=cubic T) : beta*s^2=cubic t := by
  rw [es,et,mul_pow,anti_sq] at pt
  have e : (algebraMap K L) (beta*s^2)=(algebraMap K L) (cubic t) := by
    simpa only [inc_map,map_mul,map_pow,cubic,map_add,map_sub,map_ofNat,map_one] using pt
  exact (algebraMap K L).injective e

private theorem chord_coordinates {F:Type*} [Field F] {u y v z l T S:F} (un:u-v≠0)
    (pu:y^2=cubic u) (pv:z^2=cubic v) (hl:l*(u-v)=y+z)
    (ht:T=l^2-1-u-v) (hs:S=l*(u-T)-y) :
    S^2=cubic T ∧ biq (u+v) (u*v) 1 T=0 := by
  have line : l^2*(u-v)-2*l*y+(u^2+u*v+v^2+u+v-3)=0 := by
    apply mul_right_cancel₀ un
    dsimp [cubic] at pu pv
    linear_combination (l*(u-v)-y+z)*hl-pu+pv
  constructor
  · rw [hs,ht]
    dsimp only [cubic] at pu ⊢
    linear_combination pu+(u-(l^2-1-u-v))*line
  · apply mul_left_cancel₀ (pow_ne_zero 2 un)
    calc
      (u-v)^2*biq (u+v) (u*v) 1 T =
          ((u-v)^2*(T+1+u+v)-cubic u-cubic v)^2-4*cubic u*cubic v := by dsimp [biq,cubic]; ring
      _ = ((l*(u-v))^2-y^2-z^2)^2-4*y^2*z^2 := by rw [←pu,←pv,ht]; ring
      _ = (u-v)^2*0 := by rw [hl]; ring

set_option maxHeartbeats 1000000 in
/-- Subtract conjugate points in coordinates. The resulting point descends
to the real quadratic twist, while its abscissa obeys the addition equation. -/
theorem conjugate_twist {u y:L} (pt:y^2=cubic u) (ne:u≠star u) :
    ∃ t s:K, beta*s^2=cubic t ∧ biq (u+star u) (u*star u) 1 (inc t)=0 := by
  let v:=star u
  let z:=star y
  have pv:z^2=cubic v := by
    simpa [z,v,cubic,star_sub,star_add,star_mul',star_pow] using congrArg star pt
  have un:u-v≠0 := sub_ne_zero.mpr ne
  let l:=(y+z)/(u-v)
  have hl:l*(u-v)=y+z := div_mul_cancel₀ _ un
  have sl:star l= -l := by
    dsimp only [l,z,v]
    simp only [star_div₀,star_add,star_sub,star_star]
    rw [add_comm (star y) y,←neg_sub u (star u),div_neg]
  let T:=l^2-1-u-v
  have ts:star T=T := by dsimp only [T]; simp [star_sub,star_pow,sl,v]; ring
  let S:=l*(u-T)-y
  have ss:star S= -S := by
    dsimp only [S]
    rw [star_sub,star_mul',star_sub,ts,sl]
    change _-z=_
    linear_combination hl
  obtain ⟨st,bq⟩:=chord_coordinates (T:=T) (S:=S) un pt pv hl rfl rfl
  have tr:=fixed_inc ts
  have sr:=anti_inc ss
  refine ⟨T.re,S.im/2,?_,?_⟩
  · exact transfer_eq sr tr st
  · exact (congrArg (biq (u+v) (u*v) 1) tr).symm.trans bq

end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden


def numAt (t:ℚ) : L := ⟨⟨3*t^4+8*t^3+18*t^2-3,-3*t^4-8*t^3⟩,⟨3*t^4+8*t^3+18*t^2+8*t,-8*t^3-18*t^2⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem numAt_eq (t:ℚ) : num (scalar t*zz)=numAt t := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> norm_num [num,numAt,scalar,zz,phiK,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

def denAt (t:ℚ) : L := ⟨⟨-4*t^4-4*t^3-4*t^2+4,4*t^4+4*t^3⟩,⟨-4*t^4-4*t^3-4*t^2-4*t,4*t^3+4*t^2⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem denAt_eq (t:ℚ) : den (scalar t*zz)=denAt t := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> norm_num [den,denAt,scalar,zz,phiK,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem sumCoord_eq (t:ℚ) : numAt t*star (denAt t)+star (numAt t)*denAt t=inc (sumCoord t) := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> norm_num [numAt,denAt,inc,sumCoord,phiK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem prodCoord_eq (t:ℚ) : numAt t*star (numAt t)=inc (prodCoord t) := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> norm_num [numAt,denAt,inc,prodCoord,phiK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem denCoord_eq (t:ℚ) : denAt t*star (denAt t)=inc (denCoord t) := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> norm_num [numAt,denAt,inc,denCoord,phiK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem equal_conjugate_roots {t:ℚ} (eq : numAt t*star (denAt t)=star (numAt t)*denAt t) :
    t=0 ∨ t=1 ∨ t= -1 := by
  have e:=congrArg (fun a:L => a.im.re) (sub_eq_zero.mpr eq)
  have h : -40*t*(t-1)*(t+1)^3*(t^2+t+1)=0 := by
    convert e using 1 <;> norm_num [numAt,denAt,phiK,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
  have pos : 0<t^2+t+1 := by nlinarith [sq_nonneg (2*t+1)]
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · rcases mul_eq_zero.mp h with h|h
      · left; rcases mul_eq_zero.mp h with h|h
        · norm_num at h
        · exact h
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (by have := eq_zero_of_pow_eq_zero h; linarith))
  · linarith


end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem candidate0 {t:ℚ} (bad:biq (sumCoord t) (prodCoord t) (denCoord t) (-2)=0) : t=0 ∨ t=1 ∨ t= -1 := by

  have ha:=congrArg QuadraticAlgebra.re bad
  have hb:=congrArg QuadraticAlgebra.im bad

  have co : (3025*t^16+8800*t^15+21600*t^14+42400*t^13+27850*t^12+13600*t^11+22500*t^10+43200*t^9+97300*t^8+43200*t^7+22500*t^6+13600*t^5+27850*t^4+42400*t^3+21600*t^2+8800*t+3025:ℚ)=0 ∧ (-8800*t^15-20700*t^14-12800*t^13-19450*t^12-8800*t^11-5100*t^10-46400*t^9-16225*t^8-46400*t^7-5100*t^6-8800*t^5-19450*t^4-12800*t^3-20700*t^2-8800*t:ℚ)=0 := by

    constructor
    · convert ha using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
    · convert hb using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

  have e : (10682666231168486328125:ℚ)*(1)=0 := by
    linear_combination (218163971695050050560*t^14+368404345989990993024*t^13+72307861111403325344*t^12+434311641383703315264*t^11-68396051549382773920*t^10+171585396307698289600*t^9+1039154767036724819128*t^8-287602407257346035712*t^7+1340328905823919804748*t^6-758113599842019521120*t^5+717144097963267238990*t^4+15016874484204907104*t^3+301355484166441620544*t^2+319441828275177469984*t+3531459911130078125)*co.1+(74993865270173454880*t^15+168396941641315077592*t^14+423556039290176654688*t^13+770007570499956357060*t^12+179223241859581555648*t^11+218487683371985063012*t^10+416407188075463727904*t^9+796000563265553654001*t^8+1885198487087534452320*t^7-179630096003327324604*t^6+676957724414300808064*t^5-102955961100128316688*t^4+756761368455819376288*t^3+554410525560350520960*t^2+165095282161875570848*t+113339588380722333432)*co.2

  norm_num at e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem candidate1 {t:ℚ} (bad:biq (sumCoord t) (prodCoord t) (denCoord t) phiK=0) : t=0 ∨ t=1 ∨ t= -1 := by

  have ha:=congrArg QuadraticAlgebra.re bad
  have hb:=congrArg QuadraticAlgebra.im bad

  have co : (2225*t^16+6200*t^15+15400*t^14+30600*t^13+46650*t^12+84400*t^11+91500*t^10+105800*t^9+173700*t^8+105800*t^7+91500*t^6+84400*t^5+46650*t^4+30600*t^3+15400*t^2+6200*t+2225:ℚ)=0 ∧ (-400*t^16-3600*t^15-5300*t^14-12200*t^13-39050*t^12-34400*t^11-75100*t^10-100600*t^9-15025*t^8-100600*t^7-75100*t^6-34400*t^5-39050*t^4-12200*t^3-5300*t^2-3600*t-400:ℚ)=0 := by

    constructor
    · convert ha using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
    · convert hb using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

  have e : (3434407701171875:ℚ)*(1)=0 := by
    linear_combination (-47827477120*t^15-327064181504*t^14+281289835232*t^13-242964716448*t^12-1855886495088*t^11+5296868769376*t^10-2160900251728*t^9+4570544007224*t^8+19782670817304*t^7-15705964776836*t^6+13145817023232*t^5+9156707385026*t^4-2762476382008*t^3+7282705603752*t^2-4575020398248*t+1386361422611)*co.1+(-266040341480*t^15-166257331656*t^14-324827464440*t^13-1684537188*t^12+1504209209400*t^11+128681096324*t^10+7818339095328*t^9+5709041360575*t^8-549962977776*t^7+24309915792020*t^6+4500395008648*t^5+3066501783984*t^4+7952130297640*t^3-627816385088*t^2+3909505642120*t-874383839656)*co.2

  norm_num at e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem candidate2 {t:ℚ} (bad:biq (sumCoord t) (prodCoord t) (denCoord t) (1-phiK)=0) : t=0 ∨ t=1 ∨ t= -1 := by

  have ha:=congrArg QuadraticAlgebra.re bad
  have hb:=congrArg QuadraticAlgebra.im bad

  have co : (1825*t^16-1600*t^15-8200*t^14-17800*t^13-6950*t^12+60800*t^11+210500*t^10+378600*t^9+476900*t^8+378600*t^7+210500*t^6+60800*t^5-6950*t^4-17800*t^3-8200*t^2-1600*t+1825:ℚ)=0 ∧ (400*t^16-1000*t^15+4900*t^14+11600*t^13+16150*t^12-45200*t^11-134100*t^10-235200*t^9-267425*t^8-235200*t^7-134100*t^6-45200*t^5+16150*t^4+11600*t^3+4900*t^2-1000*t+400:ℚ)=0 := by

    constructor
    · convert ha using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
    · convert hb using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

  have e : (2924973904533203125:ℚ)*(1)=0 := by
    linear_combination (109068122864640*t^15-283557090763648*t^14+1338258216675776*t^13+3124952240570848*t^12+3682318826076256*t^11-13049264540713888*t^10-35593534009571296*t^9-56866957407034648*t^8-62493060003269704*t^7-51125500638379988*t^6-26587838914638496*t^5-5910522751274898*t^4+5739708911465576*t^3+3660366119005448*t^2+1179354271312256*t+1300584160747157)*co.1+(-497623310569920*t^15+485943441642904*t^14+2306609200676080*t^13+4380841224012612*t^12+1105612564320520*t^11-17268943736049836*t^10-55104295140552192*t^9-93894175222249015*t^8-111802792757742976*t^7-81036689390079260*t^6-38988977586826312*t^5-9905954621842096*t^4+5403013737023280*t^3+5961686745374912*t^2+3267831599936720*t+1378519527924104)*co.2

  norm_num at e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem candidate3 {t:ℚ} (bad:biq (sumCoord t) (prodCoord t) (denCoord t) (-3+2*phiK)=0) : t=0 ∨ t=1 ∨ t= -1 := by

  have ha:=congrArg QuadraticAlgebra.re bad
  have hb:=congrArg QuadraticAlgebra.im bad

  have co : (3425*t^16+16600*t^15+41200*t^14+18800*t^13-102550*t^12-202800*t^11-136500*t^10+82400*t^9+250100*t^8+82400*t^7-136500*t^6-202800*t^5-102550*t^4+18800*t^3+41200*t^2+16600*t+3425:ℚ)=0 ∧ (-800*t^16-11400*t^15-22900*t^14-12600*t^13+73350*t^12+122000*t^11+73900*t^10-55800*t^9-115825*t^8-55800*t^7+73900*t^6+122000*t^5+73350*t^4-12600*t^3-22900*t^2-11400*t-800:ℚ)=0 := by

    constructor
    · convert ha using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
    · convert hb using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

  have e : (10500581376663185958025390625:ℚ)*(1)=0 := by
    linear_combination (-197686293952946772427520*t^15-2625266099620034000178624*t^14-2920670938297372052874144*t^13+2372509333736128133106080*t^12+20186060769331511693693456*t^11+10878179447372081085429216*t^10-11818168732265894207740688*t^9-24715505898628674612548168*t^8-7314977584255348837436240*t^7+16942389532188657264659092*t^6+25559760867171607158541632*t^5+5604418742193050350855686*t^4-12073232644184807133739024*t^3-13599748816209202469762320*t^2+4179198051189940838588136*t+4971485697319412266179521)*co.1+(-846344445986053369455320*t^15-3281002733220655576397464*t^14-6178339445532968720768760*t^13+4996516938627739025729588*t^12+28614933396248103395597440*t^11+22247485909575817962283676*t^10-15744293715136251888790848*t^9-43895229312371515814309035*t^8-28008153597364484274991024*t^7+45572345716824563658859420*t^6+43982494859654416116288832*t^5-56450518112885290846384*t^4-20914365463056525478565400*t^3-17304962347004300619562112*t^2+4792658379353282470477480*t+8158446420819751317049336)*co.2

  norm_num at e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem candidate4 {t:ℚ} (bad:biq (sumCoord t) (prodCoord t) (denCoord t) (-1-2*phiK)=0) : t=0 ∨ t=1 ∨ t= -1 := by

  have ha:=congrArg QuadraticAlgebra.re bad
  have hb:=congrArg QuadraticAlgebra.im bad

  have co : (2625*t^16+1000*t^15-6000*t^14+42000*t^13+10250*t^12+110000*t^11+161500*t^10+148000*t^9+296500*t^8+148000*t^7+161500*t^6+110000*t^5+10250*t^4+42000*t^3-6000*t^2+1000*t+2625:ℚ)=0 ∧ (800*t^16-6200*t^15-22500*t^14+35000*t^13-76250*t^12-19600*t^11-64100*t^10-205000*t^9-20625*t^8-205000*t^7-64100*t^6-19600*t^5-76250*t^4+35000*t^3-22500*t^2-6200*t+800:ℚ)=0 := by

    constructor
    · convert ha using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring
    · convert hb using 1 <;> norm_num [biq,sumCoord,prodCoord,denCoord,phiK,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] <;> ring

  have e : (13028311247759102706559315750390625:ℚ)*(1)=0 := by
    linear_combination (101051034278811293810950468864*t^15-928134143057959726954988225472*t^14-1753132281334329001373201520608*t^13+8779667446234361777833608686496*t^12-15091279397353851074489296343568*t^11+9533600188641321848117319409760*t^10-801454642055387002804821428464*t^9-14849834647605780364772102761096*t^8+38836224504697273175298537313872*t^7-17654977069592372601287756405116*t^6+30533680830540382733899007699008*t^5+16420142592097372916693600167398*t^4-7714311198889999304927656172528*t^3+23660981664106095167069743582416*t^2-12268753981371403679002335090088*t+5794538056271230984864261753377)*co.1+(-331573706227349557817181225960*t^15+349430140798457163724212527560*t^14+1053088837585638103286106396280*t^13-6387542980169033024324857363660*t^12+6051488164671830142780774466560*t^11-10175619454019634432982791310420*t^10-565304803369567618904372017600*t^9+15458143792147097012804658845685*t^8-6330625797385782546665495132880*t^7+41141645353352944539783056741740*t^6+15053533861231116579306528043840*t^5+18897593375508298300353918239760*t^4+25194249681915006638649310833560*t^3-3556740891658426040840164396800*t^2+11872149665867367875024049847960*t-2727938937441098285886714190280)*co.2

  norm_num at e

end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden

def beta_points : Prop := ∀ x y:K, y^2=x*(x-1)*(x+phiK) →
  x=0 ∨ x=1 ∨ x= -phiK ∨ x=1+phiK ∨ x=1-phiK

private theorem den_of_quart_zero {x:L} (h:quart x=0) : den x=0 := by
  change 4*quart x=0
  rw [h,mul_zero]

private theorem homog_biq {F:Type*} [Field F] {n n' d d' u u' T:F}
    (dn:d≠0) (dn':d'≠0) (eq:u=n/d) (eq':u'=n'/d') (bq:biq (u+u') (u*u') 1 T=0) :
    biq (n*d'+n'*d) (n*n') (d*d') T=0 := by
  have a:= (eq_div_iff dn).mp eq
  have b:= (eq_div_iff dn').mp eq'
  rw [←a,←b]
  dsimp only [biq] at bq ⊢
  linear_combination (d*d')^2*bq

theorem twist_candidates (pts:beta_points) {t s:K} (h:beta*s^2=cubic t) :
    t= -2 ∨ t=phiK ∨ t=1-phiK ∨ t= -3+2*phiK ∨ t= -1-2*phiK := by
  let d:=phiK-3
  have nz:d≠0 := by
    intro e
    have eq:phiK=3 := sub_eq_zero.mp e
    have pp:=phi_square
    rw [eq] at pp; norm_num at pp
  have id : phiK^2*s^2*d=(t+phiK-1)*(t+2)*(t+phiK-1+phiK*d) := by
    dsimp only [d,beta,cubic] at h ⊢
    linear_combination h+(phiK*s^2-phiK*t-2*phiK-2*s^2-t^2+4)*phi_square
  have e:(phiK*s/d)^2=((t+phiK-1)/d)*((t+phiK-1)/d-1)*((t+phiK-1)/d+phiK) := by
    field_simp [nz]
    dsimp only [d] at id ⊢
    linear_combination id
  rcases pts _ _ e with a|a|a|a|a
  all_goals have v:=(div_eq_iff nz).mp a; dsimp only [d] at v
  · exact Or.inr (Or.inr (Or.inl (by linear_combination v)))
  · exact Or.inl (by linear_combination v)
  · exact Or.inr (Or.inl (by linear_combination v-phi_square))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination v+phi_square))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination v-phi_square))))

set_option maxHeartbeats 1200000 in
/-- Eliminate every rational parameter of the quartic cover once the five
abscissae on the real quadratic twist have been determined. -/
theorem rational_quartic_cover (pts:beta_points) {t:ℚ} {v:L}
    (sol:v^2=quart (scalar t*zz)) : t=0 ∨ t=1 ∨ t= -1 := by
  let x:=scalar t*zz
  let n:=numAt t
  let d:=denAt t
  by_cases zero:d=0
  · apply equal_conjugate_roots
    change n*star d=star n*d
    simp [zero]
  have sn : star d≠0 := by simpa using zero
  have non : quart x≠0 := fun h => zero ((denAt_eq t).symm.trans (den_of_quart_zero h))
  obtain ⟨y,yp⟩:=quartic_hessian sol non
  let u:=n/d
  have yp' : y^2=cubic u := yp.trans
    (congrArg₂ (fun (p q:L) => cubic (p/q)) (numAt_eq t) (denAt_eq t))
  have su:star u=star n/star d := star_div₀ ..
  by_cases same:u=star u
  · apply equal_conjugate_roots
    change n*star d=star n*d
    rw [su] at same
    exact (div_eq_div_iff zero sn).mp same
  obtain ⟨a,b,ab,e⟩:=conjugate_twist yp' same
  have bh:=homog_biq zero sn (show u=n/d from rfl) su e
  have h : biq (sumCoord t) (prodCoord t) (denCoord t) a=0 := by
    apply (algebraMap K L).injective
    have lift (S P D T:K) : (algebraMap K L) (biq S P D T)=biq (inc S) (inc P) (inc D) (inc T) := by
      dsimp only [biq]; simp only [inc_map,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
    rw [map_zero,lift,←sumCoord_eq t,←prodCoord_eq t,←denCoord_eq t]
    exact bh
  rcases twist_candidates pts ab with hh|hh|hh|hh|hh
  all_goals rw [hh] at h
  · exact candidate0 h
  · exact candidate1 h
  · exact candidate2 h
  · exact candidate3 h
  · exact candidate4 h

end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden

private theorem square_complement {F:Type*} [Field F] {a b c s:F} (bn:b≠0) (cn:c≠0)
    (l:s^2=a+b) (eq:a^5+b^5=c^2) : ∃v:F,v^2=quart (a/b) := by
  have sn:s≠0 := by
    intro sz
    have e:a= -b := by rw [sz] at l; linear_combination -l
    rw [e] at eq
    have : c^2=0 := by linear_combination -eq
    exact cn (eq_zero_of_pow_eq_zero this)
  refine ⟨c/(s*b^2),?_⟩
  rw [div_pow,mul_pow,l]
  dsimp [quart]
  have ab:a+b≠0 := fun h => sn (eq_zero_of_pow_eq_zero (l.trans h))
  field_simp [ab,bn]
  linear_combination -eq

theorem fifth_roots_of_unity : zz*zbar=1 ∧ zbar^5=1 := by
  constructor <;> apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    norm_num [zz,zbar,phiK,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]

set_option maxHeartbeats 1200000 in
/-- Return from the quadratic twist to the original primitive integer equation. -/
theorem fifth_pair_square_from_linear_square (pts:beta_points) {x y c:ℤ}
    (xn:x≠0) (yn:y≠0) (cn:c≠0) (cop:IsCoprime x y) (eq:x^5+y^5=c^2)
    (cover:∃s:L,s^2=(x:L)+zz*(y:L)) : False := by
  obtain ⟨s,sc⟩:=cover
  have e: (x:L)^5+(y:L)^5=(c:L)^2 := by exact_mod_cast eq
  have cyc:=fifth_roots_of_unity
  have zn:zbar≠0 := by intro h; simpa [h] using cyc.1
  have yy : (y:L)≠0 := by exact_mod_cast yn
  have ein : (x:L)^5+(zbar*(y:L))^5=(c:L)^2 := by rwa [mul_pow,cyc.2,one_mul]
  have sbar : (star s)^2=(x:L)+zbar*(y:L) := by
    have ez:star zz=zbar := by apply QuadraticAlgebra.ext <;> simp [zz,zbar]
    simpa [star_add,star_mul',star_pow,ez] using congrArg star sc
  obtain ⟨v,hv⟩:=square_complement (mul_ne_zero zn yy) (by exact_mod_cast cn) sbar ein
  let t:ℚ:=(x:ℚ)/(y:ℚ)
  have ht : scalar t*zz=(x:L)/(zbar*(y:L)) := by
    change ((t:ℚ):L)*zz=_
    dsimp only [t]; push_cast
    field_simp [zn,yy]
    first | exact cyc.1 | linear_combination cyc.1
  rw [←ht] at hv
  have qy:(y:ℚ)≠0 := by exact_mod_cast yn
  rcases rational_quartic_cover pts hv with z|one|neg
  · exact xn (by exact_mod_cast (div_eq_zero_iff.mp z).resolve_right qy)
  · have same:x=y := by exact_mod_cast (div_eq_one_iff_eq qy).mp one
    subst y
    have unit:IsUnit x := cop.isRelPrime dvd_rfl dvd_rfl
    have xs:=Int.isUnit_iff.mp unit
    have red:=congrArg (fun t:ℤ => (t:ZMod 16)) eq
    push_cast at red
    have impossible : ∀ a b:ZMod 16, a=1 ∨ a= -1 → a^5+a^5≠b^2 := by decide
    apply impossible (x:ZMod 16) (c:ZMod 16) _ red
    rcases xs with h|h <;> subst x <;> norm_num
  · have same:x= -y := by exact_mod_cast (show (x:ℚ)= -(y:ℚ) by have z:=(div_eq_iff qy).mp neg; linear_combination z)
    rw [same] at eq
    exact cn (eq_zero_of_pow_eq_zero (by linear_combination -eq : c^2=0))

theorem fifth_pair_fourth_from_linear_square (pts:beta_points) {x y c:ℤ}
    (xn:x≠0) (yn:y≠0) (cn:c≠0) (cop:IsCoprime x y) (eq:x^5+y^5=c^4)
    (cover:∃s:L,s^2=(x:L)+zz*(y:L)) : False :=
  fifth_pair_square_from_linear_square pts xn yn (pow_ne_zero 2 cn) cop
    (by simpa only [←pow_mul] using eq) cover

end BealLayers.QuinticTransfer

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by intro pts x y z xn yn zn cp eq h; exact BealLayers.QuinticTransfer.fifth_pair_square_from_linear_square pts xn yn zn cp eq h
