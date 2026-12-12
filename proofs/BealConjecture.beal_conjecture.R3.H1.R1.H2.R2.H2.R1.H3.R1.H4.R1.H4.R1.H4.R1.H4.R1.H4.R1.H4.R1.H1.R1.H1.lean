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

namespace BealLayers.Golden

theorem integral_root {z : K} {n : G} (h : z^2=embed n) : ∃ t : G, embed t=z := by
  obtain ⟨a,b,b0,hco,rfl⟩ := reduced_rep z
  have nz : embed b≠0 := mt embed_zero_iff.mp b0
  have e : a^2=n*b^2 := by
    apply embed_injective
    simp only [map_pow,map_mul]
    field_simp [nz] at h
    simpa [mul_comm] using h
  have bd : b ∣ a^2 := ⟨n*b, by rw [e]; ring⟩
  obtain ⟨u,eu⟩ := hco.symm.pow_right.isUnit_of_dvd bd
  subst b
  refine ⟨a*↑u⁻¹,(eq_div_iff nz).mpr ?_⟩
  rw [← map_mul]
  simp [mul_assoc]

private theorem common_divisor {A B p q d : G} (co : IsRelPrime p q)
    (h1 : d∣p*q) (h2 : d∣p^2+A*p*q+B*q^2) : d∣B := by
  have dq : IsRelPrime d q := by
    intro t td tq
    have tf := td.trans h2
    have t1 : t∣A*p*q := tq.trans (dvd_mul_left q _)
    have t2 : t∣B*q^2 := tq.trans ⟨B*q,by ring⟩
    have tp : t∣p^2 := by
      convert dvd_sub (dvd_sub tf t2) t1 using 1 <;> ring
    exact co.symm.pow_right tq tp
  have dp := dq.dvd_of_dvd_mul_right h1
  have t1 : d∣p^2 := dp.trans ⟨p,by ring⟩
  have t2 : d∣A*p*q := dp.trans ⟨A*q,by ring⟩
  have db : d∣B*q^2 := by
    convert dvd_sub (dvd_sub h2 t1) t2 using 1 <;> ring
  exact dq.pow_right.dvd_of_dvd_mul_right db

theorem divisor_square_class {A B:G} (B_ne:B≠0) {x y : K} (x0 : x≠0)
    (h : y^2=x*(x^2+embed A*x+embed B)) :
    ∃ d : G, d∣B ∧ ∃ r : K, x=embed d*r^2 := by
  obtain ⟨p,q,q0,co,rfl⟩ := reduced_rep x
  have qn : embed q≠0 := mt embed_zero_iff.mp q0
  have p0 : p≠0 := by rintro rfl; simp at x0
  let F := p^2+A*p*q+B*q^2
  have eq : (y*embed q^2)^2=embed ((p*q)*F) := by
    simp only [F,map_mul,map_pow,map_add]
    field_simp [qn] at h
    linear_combination (embed q)*h
  obtain ⟨l,s,d,lc,hl,hs⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors (p*q) (mul_ne_zero p0 q0) F
  have db := common_divisor co (show d∣p*q from ⟨l,hl.symm⟩) ⟨s,hs.symm⟩
  have d0 : d≠0 := by intro h; exact B_ne (zero_dvd_iff.mp (h ▸ db))
  have dn : embed d≠0 := mt embed_zero_iff.mp d0
  obtain ⟨z,hz⟩ := integral_root (z:=y*embed q^2/embed d) (n:=l*s) (by
    rw [div_pow,eq,div_eq_iff (pow_ne_zero _ dn),← map_pow,← map_mul]
    apply congrArg embed
    rw [←hl,←hs]; ring)
  have zsq : l*s=z^2 := by
    apply embed_injective
    rw [map_pow,hz,div_pow,eq,eq_div_iff (pow_ne_zero _ dn),← map_pow,←map_mul]
    apply congrArg embed
    rw [←hl,←hs]; ring
  letI := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨a,u,eu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr lc) zsq
  refine ⟨d*(u:G),?_,embed a/embed q,?_⟩
  · exact (u.isUnit.mul_right_dvd.mpr db)
  · field_simp [qn]
    have ee := congrArg embed hl
    rw [←eu] at ee
    simp only [map_mul,map_pow] at *
    linear_combination -ee

end BealLayers.Golden

namespace BealLayers.Golden

def iphiG : G := ⟨-1,1⟩
theorem phi_inverse : phiG*iphiG=1 := by decide

def GClass (x:G) := ∃ w:G, x=w^2 ∨ x= -w^2 ∨ x=phiG*w^2 ∨ x= -phiG*w^2

private theorem undo {x:G} (i:Bool) (rep:GClass ((if i then phiG else iphiG)*x)) : GClass x := by
  have kill (w:G) : phiG*(iphiG*w)=w := by rw [←mul_assoc,phi_inverse,one_mul]
  have kill' (w:G) : iphiG*(phiG*w)=w := by rw [←mul_assoc,mul_comm iphiG,phi_inverse,one_mul]
  cases i
  · obtain ⟨w,h|h|h|h⟩ := rep
    · change iphiG*x=w^2 at h
      refine ⟨w,?_⟩; right; right; left
      rw [←kill x,h]
      try ring
    · change iphiG*x=-w^2 at h
      refine ⟨w,?_⟩; right; right; right
      rw [←kill x,h]
      try ring
    · change iphiG*x=phiG*w^2 at h
      refine ⟨phiG*w,?_⟩; left
      rw [←kill x,h]
      try ring
    · change iphiG*x=-phiG*w^2 at h
      refine ⟨phiG*w,?_⟩; right; left
      rw [←kill x,h]
      try ring
  · obtain ⟨w,h|h|h|h⟩ := rep
    · change phiG*x=w^2 at h
      refine ⟨iphiG*w,?_⟩; right; right; left
      rw [←kill' x,h]
      linear_combination -(iphiG*w^2)*phi_inverse
    · change phiG*x=-w^2 at h
      refine ⟨iphiG*w,?_⟩; right; right; right
      rw [←kill' x,h]
      linear_combination (iphiG*w^2)*phi_inverse
    · change phiG*x=phiG*w^2 at h
      refine ⟨w,?_⟩; left
      rw [←kill' x,h]
      linear_combination w^2*phi_inverse
    · change phiG*x=-phiG*w^2 at h
      refine ⟨w,?_⟩; right; left
      rw [←kill' x,h]
      linear_combination -w^2*phi_inverse
private theorem shrinks {a b:ℤ} (big:1 < |b|) (norm:|a^2+a*b-b^2|=1) :
    |a| < |b| ∨ |a+b| < |b| := by
  by_contra! bad
  have strong : 2 * |b| ≤ |a| ∨ 2 * |b| ≤ |a+b| := by
    simp only [abs_eq_max_neg] at *; omega
  have prod : 2 * |b| * |b| ≤ |a| * |a+b| := by
    rcases strong with s|s
    · exact mul_le_mul s bad.2 (abs_nonneg _) (abs_nonneg _)
    · have e := mul_le_mul bad.1 s (by positivity) (abs_nonneg _)
      linarith only [e]
  have upper : |a| * |a+b|≤b^2+1 := by
    rw [←abs_mul,show a*(a+b)=b^2+(a^2+a*b-b^2) by ring]
    exact (abs_add_le ..).trans (by rw [abs_of_nonneg (sq_nonneg b),norm])
  have two : 2 ≤ |b| := by omega
  nlinarith only [prod,upper,sq_abs b,mul_nonneg (sub_nonneg.mpr two) (show 0 ≤ |b|+2 by positivity)]

private theorem small {x:G} (bd:|x.im|≤1) (hn:|x.norm|=1) : GClass x := by
  obtain ⟨a,b⟩ := x
  change |b|≤1 at bd
  rw [golden_norm] at hn
  change |a^2+a*b-b^2|=1 at hn
  have bs : -1≤b ∧ b≤1 := abs_le.mp bd
  have as' : -2≤a ∧ a≤2 := by
    have nb : a^2+a*b-b^2≤1 := le_trans (le_abs_self _) hn.le
    obtain ⟨bl,bu⟩ := bs
    interval_cases b <;> constructor <;>
      first
      | (by_contra! h; have neg : a≤ -3 := by omega
         nlinarith only [nb,neg,mul_nonneg_of_nonpos_of_nonpos (show a+3≤0 by omega) (show a-2≤0 by omega)])
      | (by_contra! h; have pos : 3≤a := by omega
         nlinarith only [nb,pos,mul_nonneg (show 0≤a-3 by omega) (show 0≤a+2 by omega)])
  obtain ⟨al,au⟩ := as'
  obtain ⟨bl,bu⟩ := bs
  interval_cases a <;> interval_cases b <;> norm_num at hn
  all_goals first
    | (refine ⟨1,?_⟩; decide)
    | (refine ⟨phiG,?_⟩; decide)
    | (refine ⟨iphiG,?_⟩; decide)

theorem golden_unit_class {x:G} (h : IsUnit x) : GClass x := by
  have nunit := h.map QuadraticAlgebra.norm
  have hn : |x.norm|=1 := by rcases Int.isUnit_iff.mp nunit with hh|hh <;> simp [hh]
  generalize he : x.im.natAbs=n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases base : |x.im|≤1
    · exact small base hn
    have shrink (u : G) (un : IsUnit u) (lt : |(u*x).im| < |x.im|) : GClass (u*x) := by
      have hh := un.mul h
      have nabs : |(u*x).norm|=1 := by rcases Int.isUnit_iff.mp (hh.map QuadraticAlgebra.norm) with e|e <;> simp [e]
      apply ih (u*x).im.natAbs ?_ hh (hh.map QuadraticAlgebra.norm) nabs rfl
      rw [←he]; exact_mod_cast (show ((u*x).im.natAbs:ℤ)<(x.im.natAbs:ℤ) by simpa only [Int.natCast_natAbs] using lt)
    have uu : IsUnit phiG := isUnit_iff_exists_inv.mpr ⟨iphiG,phi_inverse⟩
    have iv : IsUnit iphiG := isUnit_iff_exists_inv.mpr ⟨phiG,(mul_comm ..).trans phi_inverse⟩
    rcases shrinks (lt_of_not_ge base) (by rwa [←golden_norm x]) with left|right
    · exact undo false (shrink iphiG iv (by simpa [iphiG,QuadraticAlgebra.im_mul] using left))
    · exact undo true (shrink phiG uu (by simpa [phiG,QuadraticAlgebra.im_mul] using right))

end BealLayers.Golden

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden

def numB (a b:G) := (a^2+phiG*b^2)^2
def denB (a b:G) := 4*a*b*(a-b)*(a+phiG*b)

def bDup (x:K) := (x^2+phiK)^2/(4*x*(x-1)*(x+phiK))
def bListed (x:K) := x=0 ∨ x=1 ∨ x= -phiK ∨ x=1+phiK ∨ x=1-phiK

theorem beta_gcd {a b g:G} (cop:IsRelPrime a b) (dd:g∣denB a b) (nn:g∣numB a b) : g∣4 := by
  let N := numB a b
  let D := a*b*(a-b)*(a+phiG*b)
  have four : denB a b=4*D := by dsimp [denB,D]; ring
  rw [four] at dd
  let A := (-6+3*phiG)*a*b^2+(10-6*phiG)*a^2*b+a^3
  let B := (3-3*phiG)*b^3+(3-2*phiG)*a*b^2+(-10+5*phiG)*a^2*b+(-10+6*phiG)*a^3
  let C := (2-phiG)*b^3+(42-26*phiG)*a*b^2+(-39+24*phiG)*a^2*b
  let E := (-26+16*phiG)*b^3+(-40+25*phiG)*a*b^2+(21-13*phiG)*a^2*b+(39-24*phiG)*a^3
  have p2 := phiG_square
  have p3 : phiG^3=2*phiG+1 := by linear_combination (phiG+1)*p2
  have aa : a^7=A*N+B*D := by
    dsimp [A,B,N,D,numB]; ring_nf; rw [p2,p3] <;> ring
  have bb : b^7=C*N+E*D := by
    dsimp [C,E,N,D,numB]; ring_nf; rw [p2,p3] <;> ring
  obtain ⟨s,t,st⟩ := (cop.isCoprime.pow_left (m:=7)).pow_right (n:=7)
  have ng : g∣(4*s*A+4*t*C)*N := dvd_mul_of_dvd_right nn _
  have dg : g∣(s*B+t*E)*(4*D) := dvd_mul_of_dvd_right dd _
  have e : (4*s*A+4*t*C)*N+(s*B+t*E)*(4*D)=4 := by
    linear_combination 4*st-4*s*aa-4*t*bb
  exact e ▸ dvd_add ng dg

theorem beta_dup_fraction {x:K} {a b:G} (b0:b≠0) (rep:x=embed a/embed b) :
    bDup x=embed (numB a b)/embed (denB a b) := by
  have bb := mt embed_zero_iff.mp b0
  have nd : embed (numB a b)=(x^2+phiK)^2*(embed b)^4 := by
    rw [rep]; dsimp [numB]; simp only [map_pow,map_add,map_mul,embed_phi]
    field_simp [bb] <;> ring
  have dd : embed (denB a b)=4*x*(x-1)*(x+phiK)*(embed b)^4 := by
    rw [rep]; dsimp [denB]; simp only [map_pow,map_add,map_mul,map_sub,map_ofNat,embed_phi]
    field_simp [bb] <;> ring
  rw [nd,dd,mul_div_mul_right _ _ (pow_ne_zero _ bb)]; rfl

theorem reduced_pair_multiple {p q a b:G} (q0:q≠0) (b0:b≠0)
    (cop:IsRelPrime a b) (eq:embed p/embed q=embed a/embed b) :
    ∃g:G, p=g*a ∧ q=g*b := by
  have e : p*b=a*q := embed_injective (by
    simpa only [map_mul] using (div_eq_div_iff (mt embed_zero_iff.mp q0) (mt embed_zero_iff.mp b0)).mp eq)
  have bd : b∣q := cop.symm.dvd_of_dvd_mul_left (e ▸ dvd_mul_left _ _)
  obtain ⟨g,qg⟩ := bd
  refine ⟨g,?_,by simpa [mul_comm] using qg⟩
  apply mul_right_cancel₀ b0
  rw [e,qg]; ring

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden

noncomputable def rootV (s:Bool) : ℝ := (1+(if s then Real.sqrt 5 else -Real.sqrt 5))/2

theorem root_sq (s:Bool) : (rootV s)^2=1+rootV s := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  cases s <;> dsimp [rootV] <;> nlinarith only [h]

theorem root_sizes : 1≤rootV true ∧ (3:ℝ)/5≤ -rootV false ∧ -rootV false≤2/3 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hp := Real.sqrt_nonneg (5:ℝ)
  have l : 11/5≤Real.sqrt 5 := by nlinarith
  have u : Real.sqrt 5≤7/3 := by nlinarith
  dsimp [rootV]; exact ⟨by linarith,by linarith,by linarith⟩

noncomputable def valK (s:Bool) : K →+* ℝ where
  toFun x := x.re+x.im*rootV s
  map_zero' := by simp
  map_one' := by simp only [show (1:K).re=1 by rfl,show (1:K).im=0 by rfl,Rat.cast_one,Rat.cast_zero,zero_mul,add_zero]
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    linear_combination (-(x.im:ℝ)*(y.im:ℝ))*(root_sq s)

noncomputable def valG (s:Bool) : G →+* ℝ := (valK s).comp embed

@[simp] theorem val_phi (s:Bool) : valK s phiK=rootV s := by simp [valK,phiK]
@[simp] theorem valG_phi (s:Bool) : valG s phiG=rootV s := by simp [valG]

theorem val_norm (a:G) : valG true a*valG false a=(a.norm:ℝ) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  rw [golden_norm]
  simp [valG,valK,embed,rootV]
  linear_combination -(a.im:ℝ)^2*sq/4

theorem val_conj (s:Bool) (a:G) : valG s (star a)=valG (!s) a := by
  cases s <;> simp [valG,valK,embed,rootV] <;> ring

noncomputable def archH (s:Bool) (a b:G) := max |valG s a| |valG s b|
noncomputable def pairH (a b:G) := archH true a b*archH false a b

theorem pair_norm_le (a b:G) : |(a.norm:ℝ)|≤pairH a b ∧ |(b.norm:ℝ)|≤pairH a b := by
  constructor <;> rw [←val_norm,abs_mul]
  · exact mul_le_mul (le_max_left ..) (le_max_left ..) (abs_nonneg _) ((abs_nonneg _).trans (le_max_left ..))
  · exact mul_le_mul (le_max_right ..) (le_max_right ..) (abs_nonneg _) ((abs_nonneg _).trans (le_max_right ..))

theorem pair_mul (g a b:G) : pairH (g*a) (g*b)=|(g.norm:ℝ)| * pairH a b := by
  have e (s:Bool) : archH s (g*a) (g*b)=|valG s g| * archH s a b := by
    dsimp [archH]
    rw [map_mul,map_mul,abs_mul,abs_mul,mul_max_of_nonneg _ _ (abs_nonneg (valG s g))]
  rw [pairH,e,e,pairH,←val_norm,abs_mul]; ring

private theorem neg_place (x y:ℝ) (pt:y^2=x*(x-1)*(x+rootV false)) :
    (max |x| 1)^2≤5*|x^2+rootV false| := by
  let t := -rootV false
  obtain ⟨_,lo,hi⟩ := root_sizes
  change 3/5≤t at lo
  change t≤2/3 at hi
  have rel : t^2=1-t := by dsimp [t]; rw [neg_sq,root_sq]; ring
  have sign : 0≤x*(x-1)*(x-t) := by dsimp [t]; rw [sub_neg_eq_add,←pt]; positivity
  have xp : 0≤x := by
    by_contra! neg
    have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg neg (by linarith : x-1<0)) (by linarith : x-t<0)
    linarith
  rw [abs_of_nonneg xp]
  rcases le_total 1 x with big|small
  · rw [max_eq_left big]
    have x2 : 1≤x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr big) (show 0≤x+1 by linarith)]
    have lower := le_abs_self (x^2+rootV false)
    dsimp [t] at hi; linarith
  · rcases eq_or_lt_of_le small with e|lt
    · subst x
      rw [max_self,one_pow]; have h := le_abs_self (1+rootV false)
      dsimp [t] at hi; linarith
    · have xt : x≤t := by
        by_contra! high
        have xx : 0<x := by linarith
        have bad := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg xx (sub_neg.mpr lt)) (sub_pos.mpr high)
        linarith
      have xx := pow_le_pow_left₀ xp xt 2
      rw [max_eq_right small,one_pow]
      have low := neg_abs_le (x^2+rootV false)
      dsimp [t] at lo rel; linarith

theorem gauss_arch {a b:G} {x y:K} (b0:b≠0) (rep:x=embed a/embed b)
    (pt:y^2=x*(x-1)*(x+phiK)) : pairH a b^4≤25*|((numB a b).norm:ℝ)| := by
  have first : (archH true a b)^2≤valG true a^2+rootV true*valG true b^2 := by
    have phi := root_sizes.1
    dsimp [archH]
    rcases le_total |valG true a| |valG true b| with lt|lt
    · rw [max_eq_right lt,sq_abs]; nlinarith only [mul_nonneg (sub_nonneg.mpr phi) (sq_nonneg (valG true b)),sq_nonneg (valG true a)]
    · rw [max_eq_left lt,sq_abs]; nlinarith only [mul_nonneg (by linarith : 0≤rootV true) (sq_nonneg (valG true b))]
  have pt' := congrArg (valK false) pt
  simp only [map_pow,map_mul,map_sub,map_one,map_add,val_phi] at pt'
  have rpt := congrArg (valK false) rep
  change valK false x=valK false (embed a/embed b) at rpt
  rw [map_div₀] at rpt
  change valK false x=valG false a/valG false b at rpt
  let B:=valG false b
  let X:=valK false x
  have B0 : B≠0 := by simpa only [B,valG,RingHom.comp_apply,map_zero] using (valK false).injective.ne (mt embed_zero_iff.mp b0)
  have eqA : valG false a=X*B := ((eq_div_iff B0).mp rpt).symm
  have neg := neg_place X (valK false y) pt'
  have second : (archH false a b)^2≤5*|valG false a^2+rootV false*valG false b^2| := by
    change (max |valG false a| |B|)^2≤5*|valG false a^2+rootV false*B^2|
    rw [eqA,abs_mul]
    have maxe : max (|X| * |B|) |B|=max |X| 1*|B| := by
      rw [max_mul_of_nonneg _ _ (abs_nonneg B),one_mul]
    have fac : (X*B)^2+rootV false*B^2=(X^2+rootV false)*B^2 := by ring
    rw [maxe,mul_pow,sq_abs,fac,abs_mul,abs_of_nonneg (sq_nonneg B)]
    nlinarith only [mul_le_mul_of_nonneg_right neg (sq_nonneg B)]
  have l1 := pow_le_pow_left₀ (sq_nonneg (archH true a b)) first 2
  have l2 := pow_le_pow_left₀ (sq_nonneg (archH false a b)) second 2
  dsimp [pairH]
  rw [←val_norm,abs_mul]
  simp only [numB,map_pow,map_add,map_mul,valG_phi,abs_pow,sq_abs]
  have fin := mul_le_mul l1 l2 (sq_nonneg _) (sq_nonneg _)
  rw [mul_pow,sq_abs] at fin
  nlinarith only [fin]

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden
open BetaHeight

theorem golden_positive_unit_square {e:G} (he:IsUnit e)
    (pos:0<valG true e) (neg:0<valG false e) : ∃ w:G,e=w^2 := by
  obtain ⟨w,h|h|h|h⟩ := golden_unit_class he
  · exact ⟨w,h⟩
  · rw [h,map_neg,map_pow] at pos
    nlinarith [sq_nonneg (valG true w)]
  · rw [h,map_mul,valG_phi,map_pow] at neg
    have non := mul_nonpos_of_nonpos_of_nonneg (show rootV false≤0 by linarith [root_sizes.2.1]) (sq_nonneg (valG false w))
    linarith
  · rw [h,map_mul,map_neg,valG_phi,map_pow] at pos
    have non := mul_nonpos_of_nonpos_of_nonneg (show -rootV true≤0 by linarith [root_sizes.1]) (sq_nonneg (valG true w))
    linarith

theorem golden_positive_fourth {α:G} (cp:IsRelPrime α (star α)) {b:ℤ}
    (eq:α.norm=b^4) (pp:0<valG true α) (pn:0<valG false α) :
    ∃w:G, α=w^4 ∨ α=phiG^2*w^4 := by
  have fac : α*star α=(b:G)^4 := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,eq,map_pow,algebraMap_int_eq]
    rfl
  let := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨t,u,hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cp) fac
  have upos (s:Bool) (p:0<valG s α) : 0<valG s (u:G) := by
    rw [←hu,map_mul,map_pow] at p
    exact pos_of_mul_pos_right p (by positivity)
  obtain ⟨v,hv⟩ := golden_positive_unit_square u.isUnit (upos true pp) (upos false pn)
  have vu : IsUnit v := isUnit_of_dvd_unit (show v∣(u:G) from hv ▸ ⟨v,by ring⟩) u.isUnit
  obtain ⟨r,h|h|h|h⟩ := golden_unit_class vu
  all_goals refine ⟨t*r,?_⟩
  all_goals rw [←hu,hv,h]
  all_goals first | (left;solve | ring) | (right;ring)

end BealLayers.Golden

namespace BealLayers.Golden
open BetaHeight
namespace Legendre

def cls (c x:K) := ∃ r:K,x=c*r^2

private theorem four_classes {A B:G} {x y:K} (bu:IsUnit B) (x0:x≠0)
    (pt:y^2=x*(x^2+embed A*x+embed B)) :
    cls 1 x ∨ cls (-1) x ∨ cls phiK x ∨ cls (-phiK) x := by
  obtain ⟨d,dd,r,hr⟩ := divisor_square_class bu.ne_zero x0 pt
  obtain ⟨w,h|h|h|h⟩ := golden_unit_class (isUnit_of_dvd_unit dd bu)
  all_goals rw [hr,h];simp only [map_pow,map_mul,map_neg,embed_phi]
  · exact Or.inl ⟨embed w*r,by ring⟩
  · exact Or.inr (Or.inl ⟨embed w*r,by ring⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨embed w*r,by ring⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨embed w*r,by ring⟩))

private theorem sig {c x:K} (s:Bool) (h:cls c x) (nx:x≠0) :
    (0<valK s c ↔ 0<valK s x) := by
  obtain ⟨v,hv⟩ := h
  have nv : v≠0 := by intro e;apply nx;simp [hv,e]
  have pos := sq_pos_of_ne_zero ((map_ne_zero (valK s)).mpr nv)
  rw [hv,map_mul,map_pow]
  exact (mul_pos_iff_of_pos_right pos).symm

theorem legendre_classes {x y:K} (pt:y^2=x*(x-1)*(x+phiK)) (nx:x≠0) (n1:x-1≠0) :
    (cls 1 x ∧ cls 1 (x-1)) ∨ (cls 1 x ∧ cls phiK (x-1)) ∨
    (cls (-phiK) x ∧ cls (-1) (x-1)) ∨ (cls (-phiK) x ∧ cls (-phiK) (x-1)) := by
  have unit : IsUnit phiG := isUnit_iff_exists_inv.mpr ⟨iphiG,phi_inverse⟩
  have c1 := four_classes (A:=phiG-1) (B:= -phiG) unit.neg nx (y:=y) (by
    simp only [map_sub,map_one,map_neg,embed_phi]; linear_combination pt)
  have c2 := four_classes (A:=phiG+2) (B:=phiG+1) (by rw [←phiG_square];exact unit.pow _) n1 (y:=y) (by
    simp only [map_add,map_one,map_ofNat,embed_phi];linear_combination pt)
  have ef := congrArg (valK false) pt
  have et := congrArg (valK true) pt
  simp only [map_pow,map_mul,map_sub,map_one,map_add,val_phi] at ef et
  have xf : 0<valK false x := by
    by_contra! bad
    have neg : valK false x<0 := lt_of_le_of_ne bad ((map_ne_zero _).mpr nx)
    have e1 := mul_pos_of_neg_of_neg neg (show valK false x-1<0 by linarith)
    have e2 := mul_neg_of_pos_of_neg e1 (show valK false x+rootV false<0 by linarith [root_sizes.2.1])
    nlinarith only [e2,ef,sq_nonneg (valK false y)]
  have sx : cls 1 x ∨ cls (-phiK) x := by
    rcases c1 with h|h|h|h
    · exact Or.inl h
    · have bad := (sig false h nx).mpr xf;norm_num at bad
    · have bad := (sig false h nx).mpr xf;rw [val_phi] at bad;linarith [root_sizes.2.1]
    · exact Or.inr h
  have same : 0<valK true x ↔ 0<valK true (x-1) := by
    rw [map_sub,map_one]
    refine ⟨fun h => ?_,fun h => by linarith⟩
    by_contra! bad
    have neg := lt_of_le_of_ne bad (show valK true x-1≠0 by simpa using ((map_ne_zero (valK true)).mpr n1))
    have e1 := mul_neg_of_pos_of_neg h neg
    have e2 := mul_neg_of_neg_of_pos e1 (show 0<valK true x+rootV true by linarith [root_sizes.1])
    nlinarith only [e2,et,sq_nonneg (valK true y)]
  have classpos := fun c (h:cls c (x-1)) => (sig true h n1).trans same.symm
  rcases sx with h|h
  · have p : 0<valK true x := (sig true h nx).mp (by simp)
    rcases c2 with r|r|r|r
    · exact Or.inl ⟨h,r⟩
    · have bad := (classpos _ r).mpr p;norm_num at bad
    · exact Or.inr (Or.inl ⟨h,r⟩)
    · have bad := (classpos _ r).mpr p;simp at bad;linarith [root_sizes.1]
  · have p : ¬0<valK true x := by intro p; have bad := (sig true h nx).mpr p;simp at bad;linarith [root_sizes.1]
    rcases c2 with r|r|r|r
    · exact (p ((classpos _ r).mp (by simp))).elim
    · exact Or.inr (Or.inr (Or.inl ⟨h,r⟩))
    · exact (p ((classpos _ r).mp (by simp;linarith [root_sizes.1]))).elim
    · exact Or.inr (Or.inr (Or.inr ⟨h,r⟩))

end Legendre
end BealLayers.Golden

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden

def bPoint (x:K) := ∃ y:K, y^2=x*(x-1)*(x+phiK)
def regular (x:K) := bPoint x ∧ ¬bListed x

private theorem regular_factors {x:K} (reg:regular x) :
    x≠0 ∧ x-1≠0 ∧ x+phiK≠0 := by
  obtain ⟨_,ne⟩ := reg
  refine ⟨fun h => ne (Or.inl h),fun h => ne (Or.inr (Or.inl (sub_eq_zero.mp h))),
    fun h => ne (Or.inr (Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))))⟩

theorem double_squares {x:K} (reg:regular x) :
    IsSquare (bDup x) ∧ IsSquare (bDup x-1) ∧ IsSquare (bDup x+phiK) := by
  obtain ⟨x0,x1,xp⟩ := regular_factors reg
  obtain ⟨y,hy⟩ := reg.1
  have y0 : y≠0 := fun h => (mul_ne_zero (mul_ne_zero x0 x1) xp) (by simpa [h] using hy.symm)
  have den : 4*x*(x-1)*(x+phiK)=4*y^2 := by rw [hy]; ring
  dsimp only [bDup]
  rw [den]
  refine ⟨⟨(x^2+phiK)/(2*y),?_⟩,⟨(x^2-2*x-phiK)/(2*y),?_⟩,⟨(x^2+2*phiK*x-phiK)/(2*y),?_⟩⟩
  · field_simp; ring
  · field_simp; rw [hy]; ring
  · field_simp; rw [hy]; ring

theorem regular_double {x:K} (reg:regular x) : regular (bDup x) := by
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩,⟨u,hu⟩⟩ := double_squares reg
  refine ⟨⟨s*t*u,by rw [hs,←hs,ht,hu,hs]; ring⟩,?_⟩
  intro listed
  have sizes := root_sizes
  have xreg := reg.2
  rcases listed with e|e|e|e|e
  · have f := regular_factors reg
    have d0 : 4*x*(x-1)*(x+phiK)≠0 := by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) f.1) f.2.1) f.2.2
    have nz := (div_eq_zero_iff.mp e).resolve_right d0
    have h := congrArg (valK true) ((sq_eq_zero_iff.mp nz))
    simp only [map_add,map_pow,val_phi,map_zero] at h
    nlinarith only [h,sq_nonneg (valK true x),sizes.1]
  · obtain ⟨x0,x1,xp⟩ := regular_factors reg
    have den0 : 4*x*(x-1)*(x+phiK)≠0 := by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) x0) x1) xp
    have a := (div_eq_iff den0).mp e
    have sqr : (x^2-2*x-phiK)^2=0 := by linear_combination a
    have zz := sq_eq_zero_iff.mp sqr
    have eq : (x-1)^2=phiK^2 := by linear_combination zz-phi_square
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · exact xreg (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination h)))))
    · exact xreg (Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination h)))))
  · rw [e] at hs
    have h := congrArg (valK true) hs
    simp only [map_neg,val_phi,map_mul] at h
    nlinarith only [h,mul_self_nonneg (valK true s),sizes.1]
  · rw [e] at ht
    have h := congrArg (valK false) ht
    simp only [map_add,map_sub,map_one,val_phi,map_mul,add_sub_cancel_left] at h
    nlinarith only [h,mul_self_nonneg (valK false t),sizes.2.1]
  · rw [e] at ht
    have h := congrArg (valK true) ht
    simp only [map_add,map_sub,map_one,val_phi,map_mul] at h
    nlinarith only [h,mul_self_nonneg (valK true t),sizes.1]

theorem bheight_growth {a b a' b':G} {x:K} (reg:regular x)
    (b0:b≠0) (cop:IsRelPrime a b) (rep:x=embed a/embed b)
    (b'0:b'≠0) (cop':IsRelPrime a' b') (rep':bDup x=embed a'/embed b') :
    pairH a b^4≤400*pairH a' b' := by
  have xa := regular_factors reg
  have q0 : denB a b≠0 := by
    intro zero
    have h := beta_dup_fraction b0 rep
    rw [zero,map_zero,div_zero] at h
    exact (regular_factors (regular_double reg)).1 h
  have val := (beta_dup_fraction b0 rep).symm.trans rep'
  obtain ⟨g,ng,dg⟩ := reduced_pair_multiple q0 b'0 cop' val
  have dvd := beta_gcd cop (show g∣denB a b from ⟨_,dg⟩) (show g∣numB a b from ⟨_,ng⟩)
  have nd : g.norm∣(16:ℤ) := by
    obtain ⟨t,ht⟩ := dvd
    use t.norm
    rw [←map_mul,←ht]
    decide
  have lim : |(g.norm:ℝ)|≤16 := by
    have h := Nat.le_of_dvd (by decide : 0<(16:ℤ).natAbs) (Int.natAbs_dvd_natAbs.mpr nd)
    exact_mod_cast (show |g.norm|≤16 by exact_mod_cast (by simpa only [Int.natCast_natAbs] using (show (g.norm.natAbs:ℤ)≤16 by exact_mod_cast h)))
  obtain ⟨y,pt⟩ := reg.1
  have arch := gauss_arch b0 rep pt
  have raw := (pair_norm_le (numB a b) (denB a b)).1
  rw [ng,dg,pair_mul] at raw
  rw [ng] at arch
  have pos : 0≤pairH a' b' := (abs_nonneg _).trans (pair_norm_le a' b').1
  nlinarith only [arch,raw,mul_le_mul_of_nonneg_right lim pos]

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden

private def sqTest (n:ℤ) := 0≤n ∧ n.toNat.sqrt^2=n.toNat
private def form (a b:ℤ) := a^2+a*b-b^2

private instance (n:ℤ) : Decidable (sqTest n) := inferInstanceAs (Decidable (0≤n ∧ n.toNat.sqrt^2=n.toNat))

private def checkTriple (a b d:ℤ) : Bool :=
  decide (d≠0 → (2*a+b-2*d)*d≥0 → sqTest (form a b) → sqTest (form (a-d) b) →
    sqTest (form a (b+d)) → a=d ∧ b=0)

private theorem terminal_table : ∀ A B C:Fin 19,
    checkTriple ((A.val:ℤ)-9) ((B.val:ℤ)-9) ((C.val:ℤ)-9)=true := by decide +kernel

private theorem to_test (n:ℤ) (hn:IsSquare (n:ℚ)) : sqTest n := by
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp hn
  unfold sqTest; rw [hw]
  refine ⟨mul_self_nonneg _,?_⟩
  have e : w*w=(w.natAbs*w.natAbs:ℕ) := by push_cast; rw [←sq,←sq,sq_abs]
  rw [e,Int.toNat_natCast,Nat.sqrt_eq,pow_two]

private theorem norm_test {z:G} {x:K} {d:ℤ} (e:embed z=x*(d:K)) (sqx:IsSquare x) :
    sqTest (form z.re z.im) := by
  have n : (embed z).norm=((form z.re z.im:ℤ):ℚ) := by
    simp [QuadraticAlgebra.norm_def,embed,form]; ring
  obtain ⟨t,ht⟩ := sqx
  have q := congrArg QuadraticAlgebra.norm e
  rw [n,ht,map_mul,map_mul,QuadraticAlgebra.norm_intCast] at q
  exact to_test _ ⟨t.norm*d,by rw [q]; ring⟩

private theorem bounded_coord (z:G) (ep:|valG true z|<10) (em:|valG false z|<10) :
    |z.re|<10 ∧ |z.im|<10 := by
  obtain ⟨a1,a2⟩ := abs_lt.mp ep
  obtain ⟨b1,b2⟩ := abs_lt.mp em
  change -10<(z.re:ℝ)+z.im*rootV true at a1
  change (z.re:ℝ)+z.im*rootV true<10 at a2
  change -10<(z.re:ℝ)+z.im*rootV false at b1
  change (z.re:ℝ)+z.im*rootV false<10 at b2
  have sizes := root_sizes
  have gap : 2<rootV true-rootV false := by
    dsimp [rootV]
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
    nlinarith [Real.sqrt_nonneg (5:ℝ)]
  have im : |(z.im:ℝ)|<10 := by
    have d : |(z.im:ℝ)*(rootV true-rootV false)|<20 := abs_lt.mpr ⟨by linarith,by linarith⟩
    rw [abs_mul,abs_of_pos (by linarith : 0<rootV true-rootV false)] at d
    by_contra! big
    nlinarith only [mul_le_mul_of_nonneg_right big (show 0≤rootV true-rootV false by linarith),d,gap]
  have re : |(z.re:ℝ)|<10 := by
    apply abs_lt.mpr
    rcases le_total (0:ℝ) z.im with plus|minus
    · have g := mul_nonneg plus (show 0≤rootV true by linarith [sizes.1])
      have h := mul_nonpos_of_nonneg_of_nonpos plus (show rootV false≤0 by linarith [sizes.2.1])
      exact ⟨by linarith,by linarith⟩
    · have g := mul_nonpos_of_nonpos_of_nonneg minus (show 0≤rootV true by linarith [sizes.1])
      have h := mul_nonneg_of_nonpos_of_nonpos minus (show rootV false≤0 by linarith [sizes.2.1])
      exact ⟨by linarith,by linarith⟩
  exact ⟨by exact_mod_cast re,by exact_mod_cast im⟩

private theorem norm_nonzero {b:G} (b0:b≠0) : b.norm≠0 := by
  intro hz
  have e := val_norm b
  rw [hz,Int.cast_zero] at e
  rcases mul_eq_zero.mp e with e|e
  all_goals apply b0; apply embed_zero_iff.mp; apply (valK _).injective; simpa only [valG,RingHom.comp_apply,map_zero] using e

theorem height_one_le {a b:G} (b0:b≠0) : 1≤pairH a b := by
  have n := Int.natAbs_pos.mpr (norm_nonzero b0)
  have h : (1:ℝ)≤|(b.norm:ℝ)| := by exact_mod_cast (show (1:ℤ)≤|b.norm| by have := abs_pos.mpr (norm_nonzero b0); omega)
  exact h.trans (pair_norm_le a b).2

/-- The denominator and both coefficients of a golden ratio of small
projective height are bounded by nine. The norm-square tests then force
any such doubled elliptic point to have x-coordinate one. -/
theorem small_doubled {s:K} {a b:G} (reg:regular s) (b0:b≠0)
    (rep:bDup s=embed a/embed b) (small:pairH a b<10) : bDup s=1 := by
  let z:=a*star b
  let d:=b.norm
  have df : d≠0 := norm_nonzero b0
  have dK : (d:K)≠0 := by exact_mod_cast df
  have bd : |d|<10 := by exact_mod_cast ((pair_norm_le a b).2.trans_lt small)
  have zp : |valG true z|<10 := by
    apply lt_of_le_of_lt _ small
    dsimp [z]; rw [map_mul,abs_mul,val_conj]
    exact mul_le_mul (le_max_left ..) (le_max_right ..) (abs_nonneg _) ((abs_nonneg _).trans (le_max_left ..))
  have zm : |valG false z|<10 := by
    apply lt_of_le_of_lt _ small
    dsimp [z]; rw [map_mul,abs_mul,val_conj,mul_comm]
    exact mul_le_mul (le_max_right ..) (le_max_left ..) (abs_nonneg _) ((abs_nonneg _).trans (le_max_right ..))
  obtain ⟨za,zb⟩ := bounded_coord z zp zm
  have ez : embed z=bDup s*(d:K) := by
    have bb := mt embed_zero_iff.mp b0
    have n : (d:K)=embed (b*star b) := by
      rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,algebraMap_int_eq]
      change (d:K)=embed (d:G)
      rw [map_intCast]
    change embed (a*star b)=_
    rw [n,rep]; simp only [map_mul]; field_simp
  obtain ⟨a0,a1,a2⟩ := double_squares reg
  have s0 := norm_test ez a0
  have s1 := norm_test (z:=z-(d:G)) (d:=d) (x:=bDup s-1)
    (by rw [map_sub,map_intCast,ez]; ring) a1
  have s2 := norm_test (z:=z+(d:G)*phiG) (d:=d) (x:=bDup s+phiK)
    (by rw [map_add,map_mul embed (d:G) phiG,map_intCast,embed_phi,ez]; ring) a2
  have s1' : sqTest (form (z.re-d) z.im) := by simpa using s1
  have s2' : sqTest (form z.re (z.im+d)) := by simpa [phiG,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] using s2
  have trace : (2*z.re+z.im-2*d)*d≥0 := by
    obtain ⟨t,ht⟩ := a1
    have xx := congrArg (valK true) ht
    have yy := congrArg (valK false) ht
    simp only [map_sub,map_one,map_mul] at xx yy
    have xx' := congrArg (valK true) ez
    have yy' := congrArg (valK false) ez
    simp only [map_mul,map_intCast] at xx' yy'
    have ns : valK true (embed z)+valK false (embed z)=2*(z.re:ℝ)+z.im := by
      simp [valK,embed,rootV]; ring
    have tr : (2*(z.re:ℝ)+z.im-2*d)*(d:ℝ)=
        ((valK true t)^2+(valK false t)^2)*(d:ℝ)^2 := by
      rw [←ns,xx',yy']
      linear_combination (d:ℝ)^2*xx+(d:ℝ)^2*yy
    exact_mod_cast (show 0≤(2*(z.re:ℝ)+z.im-2*d)*(d:ℝ) by rw [tr]; positivity)
  have idx (x:ℤ) (hx:|x|<10) : ∃i:Fin 19, (i.val:ℤ)-9=x := by
    obtain ⟨l,r⟩ := abs_lt.mp hx
    exact ⟨⟨(x+9).toNat,by omega⟩,by change ((x+9).toNat:ℤ)-9=x; omega⟩
  obtain ⟨i,hi⟩ := idx _ za
  obtain ⟨j,hj⟩ := idx _ zb
  obtain ⟨k,hk⟩ := idx _ bd
  have cert := terminal_table i j k
  rw [hi,hj,hk] at cert
  obtain ⟨zr,zi⟩ := of_decide_eq_true cert df trace s0 s1' s2'
  have zg : z=(d:G) := by ext <;> simpa only [QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,Int.cast_id] using ‹_›
  rw [zg,map_intCast] at ez
  apply mul_right_cancel₀ dK
  simpa only [one_mul] using ez.symm

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden

/-- For the golden Legendre curve, a rational four-torsion coset lift
of every unlisted point implies that the five specified x-coordinates
exhaust its affine golden-field points. -/
theorem all_points_listed_of_twisted_halving
    (lift:∀ x:K, regular x → ∃ u:K, regular u ∧
      bDup (bDup x)=bDup (bDup (bDup u))) {x:K} (pt:bPoint x) : bListed x := by
  by_contra unlisted
  have reg : regular x := ⟨pt,unlisted⟩
  let P (n:ℕ) := ∃s:K, regular s ∧ ∃a b:G, b≠0 ∧ IsRelPrime a b ∧
    bDup (bDup s)=embed a/embed b ∧ ⌊pairH a b⌋₊=n
  have ex : ∃n,P n := by
    obtain ⟨a,b,b0,cop,r⟩ := reduced_rep (bDup (bDup x))
    exact ⟨_,x,reg,a,b,b0,cop,r,rfl⟩
  classical
  obtain ⟨s,rs,a,b,b0,cop,rep,ht⟩ := Nat.find_spec ex
  obtain ⟨u,ru,e⟩ := lift s rs
  let v := bDup (bDup u)
  obtain ⟨p,q,q0,pr,qr⟩ := reduced_rep v
  have m := Nat.find_min' ex (show P ⌊pairH p q⌋₊ from ⟨u,ru,p,q,q0,pr,qr,rfl⟩)
  rw [←ht] at m
  have htq := height_one_le (a:=p) q0
  have lower := Nat.floor_le (show 0≤pairH p q by linarith)
  have upper := Nat.lt_floor_add_one (pairH a b)
  have mR : (⌊pairH a b⌋₊:ℝ)≤(⌊pairH p q⌋₊:ℝ) := by exact_mod_cast m
  have pre : bDup v=embed a/embed b := e ▸ rep
  have rv : regular v := regular_double (regular_double ru)
  have grow := bheight_growth rv q0 pr qr b0 cop pre
  have gr : pairH p q^4≤800*pairH p q := by linarith
  have cap : pairH p q<10 := by
    by_contra! high
    have e3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) high 3
    have e4 := mul_le_mul_of_nonneg_right e3 (by linarith : 0≤pairH p q)
    nlinarith only [gr,e4,high]
  have one := small_doubled (regular_double ru) q0 qr cap
  exact rv.2 (Or.inr (Or.inl one))

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden.Legendre
open BetaHeight

private theorem phi0 : phiK≠0 := by intro h;have e:=congrArg QuadraticAlgebra.im h;norm_num [phiK] at e
private theorem phi1 : phiK+1≠0 := by
  intro h;have e:=congrArg QuadraticAlgebra.im h;norm_num [phiK,show (1:K).im=0 by rfl] at e

/-- Three square roots of the differences from the roots construct a half. -/
theorem square_coordinates_half {x:K} (r:regular x) (hx:cls 1 x) (h1:cls 1 (x-1)) :
    ∃ u:K,bPoint u ∧ bDup u=x := by
  obtain ⟨y,hy⟩ := r.1
  obtain ⟨a,ea⟩ := hx
  obtain ⟨b,eb⟩ := h1
  rw [one_mul] at ea eb
  have a0 : a≠0 := by intro h;apply r.2;left;simp [ea,h]
  have b0 : b≠0 := by intro h;apply r.2;right;left;apply sub_eq_zero.mp;simp [eb,h]
  let c := y/(a*b)
  have ec : c^2=x+phiK := by
    dsimp [c];rw [div_pow,div_eq_iff (pow_ne_zero 2 (mul_ne_zero a0 b0)),mul_pow,←ea,←eb,hy];ring
  let u := (a+b)*(a+c)
  let v := (a+b)*(a+c)*(b+c)
  have eu : u-1=(a+b)*(b+c) := by dsimp [u]; linear_combination eb-ea
  have ep : u+phiK=(a+c)*(b+c) := by dsimp [u]; linear_combination -ec-ea
  have fp : v^2=u*(u-1)*(u+phiK) := by rw [eu,ep];dsimp [u,v];ring
  have av : a+b≠0 := by
    intro h;have hh:=mul_eq_zero_of_left h (a-b);apply (one_ne_zero (α:=K));linear_combination ea-eb+hh
  have ac : a+c≠0 := by
    intro h;apply phi0;have hh:=mul_eq_zero_of_left h (a-c);linear_combination -ea-ec-hh
  have bc : b+c≠0 := by
    intro h;apply phi1;have hh:=mul_eq_zero_of_left h (b-c);linear_combination -eb-ec-hh
  have nv : v≠0 := mul_ne_zero (mul_ne_zero av ac) bc
  have num : u^2+phiK=2*a*v := by
    have e1 : a^2-b^2=1 := by linear_combination eb-ea
    have e2 : a^2-c^2= -phiK := by linear_combination -ec-ea
    calc u^2+phiK = 2*a*v+(a^2-b^2)*(a^2-c^2)+phiK := by dsimp [u,v];ring
         _ = 2*a*v := by rw [e1,e2];ring
  refine ⟨u,⟨v,fp⟩,?_⟩
  rw [bDup,num,show 4*u*(u-1)*(u+phiK)=4*v^2 by rw [fp];ring]
  apply (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 nv))).mpr
  rw [ea];ring

def chordX (x y t s:K) := ((y-s)/(x-t))^2-(phiK-1)-x-t

private theorem chord_product {x t m k A B:K} (dif:x-t≠0)
    (e1:(m*x+k)^2=x*(x^2+A*x+B)) (e2:(m*t+k)^2=t*(t^2+A*t+B)) :
    x*t*(m^2-A-x-t)=k^2 := by
  apply mul_left_cancel₀ dif
  linear_combination t*e1-x*e2

theorem chord_square_classes {x y t s c d:K} (dif:x-t≠0)
    (p:y^2=x*(x-1)*(x+phiK)) (q:s^2=t*(t-1)*(t+phiK))
    (xx:cls c x) (tx:cls c t) (x1:cls d (x-1)) (t1:cls d (t-1))
    (x0:x≠0) (t0:t≠0) (xn:x-1≠0) (tn:t-1≠0) :
    cls 1 (chordX x y t s) ∧ cls 1 (chordX x y t s-1) := by
  let m := (y-s)/(x-t)
  let k := y-m*x
  have ex : m*x+k=y := by dsimp [k];ring
  have et : m*t+k=s := by
    have e : m*(x-t)=y-s := ((div_eq_iff dif).mp rfl).symm
    dsimp [k];linear_combination -e
  have cv : x*t*chordX x y t s=k^2 := chord_product (m:=m) (A:=phiK-1) (B:= -phiK) dif
    (by rw [ex,p];ring) (by rw [et,q];ring)
  have dm : (x-1)-(t-1)≠0 := by convert dif using 1 <;> ring
  have cv' := chord_product (x:=x-1) (t:=t-1) (m:=m) (k:=m+k) (A:=phiK+2) (B:=phiK+1) dm
    (by rw [show m*(x-1)+(m+k)=y by linear_combination ex,p];ring)
    (by rw [show m*(t-1)+(m+k)=s by linear_combination et,q];ring)
  have cv2 : (x-1)*(t-1)*(chordX x y t s-1)=(m+k)^2 := by
    change (x-1)*(t-1)*(m^2-(phiK-1)-x-t-1)=(m+k)^2
    linear_combination cv'
  have sq {X T J l C:K} (X0:X≠0) (T0:T≠0) (XI:cls C X) (TI:cls C T)
      (eq:X*T*J=l^2) : cls 1 J := by
    obtain ⟨u,hu⟩ := XI
    obtain ⟨v,hv⟩ := TI
    have dz : C*u*v≠0 := by
      intro h;apply mul_ne_zero X0 T0
      calc X*T=(C*u*v)^2 := by rw [hu,hv];ring
           _=0 := by rw [h];ring
    refine ⟨l/(C*u*v),?_⟩
    rw [one_mul,div_pow,eq_div_iff (pow_ne_zero 2 dz)]
    rw [hu,hv] at eq;linear_combination eq
  exact ⟨sq x0 t0 xx tx cv,sq xn tn x1 t1 cv2⟩

end BealLayers.Golden.Legendre

namespace BealLayers.Golden.Legendre
open BetaHeight

private theorem p_phi0 : phiK≠0 := by intro h;have e:=congrArg QuadraticAlgebra.im h;norm_num [phiK] at e
private theorem p_phi1 : 1+phiK≠0 := by intro h;have e:=congrArg QuadraticAlgebra.im h;norm_num [phiK,show (1:K).im=0 by rfl] at e
private theorem m_phi1 : 1-phiK≠0 := by intro h;have e:=congrArg QuadraticAlgebra.im h;norm_num [phiK,show (1:K).im=0 by rfl] at e

theorem listed_double {x:K} (h:bListed x) : bListed (bDup x) := by
  have q (x:K) (rt:x^2-2*x-phiK=0) (dx:4*x*(x-1)*(x+phiK)≠0) : bDup x=1 := by
    apply (div_eq_iff dx).mpr
    linear_combination (x^2-2*x-phiK)*rt
  rcases h with h|h|h|h|h <;> subst x
  · left;simp [bDup]
  · left;simp [bDup]
  · left;simp [bDup]
  · right;left;apply q _ (by linear_combination phi_square)
    have z : 1+2*phiK≠0 := by intro hh;have e:=congrArg (valK true) hh;simp only [map_add,map_one,map_mul,map_ofNat,val_phi,map_zero] at e;linarith [root_sizes.1]
    have fp : (1+phiK)*(1+phiK-1)*(1+phiK+phiK)=(1+2*phiK)^2 := by
      linear_combination (2*phiK+1)*phi_square
    rw [show 4*(1+phiK)*(1+phiK-1)*(1+phiK+phiK) = 4*((1+phiK)*(1+phiK-1)*(1+phiK+phiK)) by ring,fp]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 z)
  · right;left;apply q _ (by linear_combination phi_square)
    have e : 4*(1-phiK)*(1-phiK-1)*(1-phiK+phiK)=4 := by linear_combination 4*phi_square
    rw [e];norm_num

theorem regular_of_beta_half {u z:K} (r:regular z) (p:bPoint u) (h:bDup u=z) : regular u :=
  ⟨p,fun l => r.2 (h ▸ listed_double l)⟩

/-- After translation by one of three listed torsion points all factors are
squares. Only fourfold invariance of these translations is needed. -/
theorem golden_points_of_shift_invariance
    (shift : ∀ {x y t s:K}, regular x → y^2=x*(x-1)*(x+phiK) →
        s^2=t*(t-1)*(t+phiK) → bListed t →
        regular (chordX x y t s) ∧ bDup (bDup (chordX x y t s))=bDup (bDup x))
    {x:K} (p:bPoint x) : bListed x := by
  apply all_points_listed_of_twisted_halving _ p
  intro X reg
  obtain ⟨Y,eY⟩ := reg.1
  have n0 : X≠0 := fun h => reg.2 (Or.inl h)
  have n1 : X-1≠0 := fun h => reg.2 (Or.inr (Or.inl (sub_eq_zero.mp h)))
  have branch {c d t s:K} (xc:cls c X) (xd:cls d (X-1)) (tc:cls c t) (td:cls d (t-1))
      (pt:s^2=t*(t-1)*(t+phiK)) (listed:bListed t) (tz:t≠0) (to':t-1≠0) :
      ∃u:K,regular u ∧ bDup (bDup X)=bDup (bDup (bDup u)) := by
    have df : X-t≠0 := fun h => reg.2 ((sub_eq_zero.mp h).symm ▸ listed)
    obtain ⟨rz,dup⟩ := shift reg eY pt listed
    obtain ⟨sx,ss⟩ := chord_square_classes df eY pt xc tc xd td n0 tz n1 to'
    obtain ⟨u,pu,hu⟩ := square_coordinates_half rz sx ss
    exact ⟨u,regular_of_beta_half rz pu hu,by rw [hu,dup]⟩
  rcases legendre_classes eY n0 n1 with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · obtain ⟨u,pu,hu⟩ := square_coordinates_half reg h k
    exact ⟨u,regular_of_beta_half reg pu hu,by rw [hu]⟩
  · refine branch (t:=1+phiK) (s:=1+2*phiK) h k ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨phiK,by linear_combination -phi_square⟩
    · exact ⟨1,by ring⟩
    · linear_combination -(2*phiK+1)*phi_square
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact p_phi1
    · simpa using p_phi0
  · refine branch (t:= -phiK) (s:=0) h k ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨1,by ring⟩
    · exact ⟨phiK,by linear_combination phi_square⟩
    · ring
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact neg_ne_zero.mpr p_phi0
    · intro hh;apply p_phi1;linear_combination -hh
  · refine branch (t:=1-phiK) (s:=1) h k ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨phiK-1,by linear_combination (phiK-1)*phi_square⟩
    · exact ⟨1,by ring⟩
    · linear_combination -phi_square
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact m_phi1
    · intro hh;apply p_phi0;linear_combination -hh

end BealLayers.Golden.Legendre

namespace BealLayers.Golden.BetaHeight
open BealLayers.Golden WeierstrassCurve.Affine

def model : WeierstrassCurve K := ⟨0,phiK-1,0,-phiK,0⟩
instance : model.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide +kernel)⟩

private theorem eq_model {x y:K} : model.toAffine.Equation x y ↔ y^2=x*(x-1)*(x+phiK) := by
  rw [equation_iff]
  change y^2+0*x*y+0*y=x^3+(phiK-1)*x^2+(-phiK)*x+0 ↔ _
  constructor <;> intro e <;> linear_combination e

def xx : model.toAffine.Point → K
  | .zero => 0
  | .some x _ _ => x

private theorem bd_tors {t:K} (h:bListed t) : bDup t=0 ∨ bDup t=1 := by
  rcases h with h|h|h|h|h <;> subst t <;> decide +kernel

private theorem point_x (P:model.toAffine.Point) : bPoint (xx P) := by
  cases P with
  | zero => exact ⟨0,by simp [xx]⟩
  | some x y h => exact ⟨y,eq_model.mp h.1⟩

private theorem double_x (P:model.toAffine.Point) : xx (P+P)=bDup (xx P) := by
  cases P with
  | zero => change (0:K)=bDup 0; decide +kernel
  | some x y h =>
    have hp: y^2=x*(x-1)*(x+phiK) := (eq_model (x:=x) (y:=y)).mp h.1
    by_cases z:y=0
    · subst y
      rw [Point.add_self_of_Y_eq (by simp [model,negY])]
      change 0=bDup x
      have e : 4*x*(x-1)*(x+phiK)=0 := by linear_combination -4*hp
      simp [bDup,e]
    · have n:y≠model.toAffine.negY x y := by
        simp only [negY,model,zero_mul,sub_zero]
        intro e; apply z; linear_combination (1/2:K)*e
      rw [Point.add_self_of_Y_ne n]
      change model.toAffine.addX x x (model.toAffine.slope x x y y)=bDup x
      rw [slope_of_Y_ne rfl n]
      change ((3*x^2+2*(phiK-1)*x+(-phiK)-0*y)/(y-(-y-0*x-0)))^2+
        0*((3*x^2+2*(phiK-1)*x+(-phiK)-0*y)/(y-(-y-0*x-0)))-(phiK-1)-x-x=bDup x
      have d0 : x*(x-1)*(x+phiK)≠0 := by rw [←hp]; exact pow_ne_zero _ z
      have d4 : 4*x*(x-1)*(x+phiK)≠0 := by rw [show 4*x*(x-1)*(x+phiK)=4*(x*(x-1)*(x+phiK)) by ring]; exact mul_ne_zero (by norm_num) d0
      simp only [zero_mul,sub_zero,add_zero,sub_neg_eq_add,←two_mul]
      dsimp [bDup]
      rw [show 4*x*(x-1)*(x+phiK)=4*y^2 by linear_combination -4*hp]
      field_simp
      rw [hp];ring

private theorem double_zero (P:model.toAffine.Point) (h:xx P=0 ∨ xx P=1) : P+P=0 := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    change x=0 ∨ x=1 at h
    have e: y^2=x*(x-1)*(x+phiK) := (eq_model (x:=x) (y:=y)).mp hxy.1
    have z:y=0 := by
      rcases h with h|h <;> rw [h] at e <;> simpa using e
    subst y
    exact Point.add_self_of_Y_eq (by simp [model,negY])

private theorem four_zero (P:model.toAffine.Point) (h:bListed (xx P)) : 4 • P=0 := by
  have z:=double_zero (P+P) (by rw [double_x]; exact bd_tors h)
  rw [←z]; abel

def shiftX (x y t s:K) := ((y-s)/(x-t))^2-(phiK-1)-x-t

theorem shift_regular_eq {x y t s:K} (reg:regular x) (hp:y^2=x*(x-1)*(x+phiK))
    (ht:s^2=t*(t-1)*(t+phiK)) (lst:bListed t) :
    regular (shiftX x y t s) ∧ bDup (bDup (shiftX x y t s))=bDup (bDup x) := by
  have ne:x≠t := by rintro rfl; exact reg.2 lst
  let P:model.toAffine.Point:=Point.mk (x:=x) (y:=y) ((eq_model (x:=x) (y:=y)).mpr hp)
  let T:model.toAffine.Point:=Point.mk (x:=t) (y:=s) ((eq_model (x:=t) (y:=s)).mpr ht)
  have e:xx (P+T)=shiftX x y t s := by
    dsimp only [P,T,Point.mk]
    rw [Point.add_some (fun h => ne h.1)]
    change model.toAffine.addX x t (model.toAffine.slope x t y s)=_
    rw [slope_of_X_ne ne]
    simp [addX,model,shiftX]
  have d (Q:model.toAffine.Point) : xx (4 • Q)=bDup (bDup (xx Q)) := by
    rw [show 4 • Q=(Q+Q)+(Q+Q) by abel,double_x,double_x]
  have same:4 • (P+T)=4 • P := by rw [nsmul_add,four_zero T lst,add_zero]
  have v:=congrArg xx same
  rw [d,d,e] at v
  refine ⟨⟨e ▸ point_x _,?_⟩,v⟩
  intro bad
  have listed:bListed (bDup (bDup (shiftX x y t s))) := by
    rcases bd_tors bad with h|h <;> rw [h] <;> left <;> decide +kernel
  rw [v] at listed
  exact (regular_double (regular_double reg)).2 listed

theorem regular_of_half {u z:K} (r:regular z) (p:bPoint u) (h:bDup u=z) : regular u := by
  refine ⟨p,?_⟩
  intro hu
  rcases bd_tors hu with v|v
  · exact r.2 (Or.inl (h.symm.trans v))
  · exact r.2 (Or.inr (Or.inl (h.symm.trans v)))

end BealLayers.Golden.BetaHeight

namespace BealLayers.Golden.Legendre
open BetaHeight

/-- The five possible affine abscissae over the real quadratic field of
discriminant five for the Legendre model in the fifth-power descent. -/
theorem golden_legendre_points {x y:K} (pt:y^2=x*(x-1)*(x+phiK)) :
    x=0 ∨ x=1 ∨ x= -phiK ∨ x=1+phiK ∨ x=1-phiK :=
  golden_points_of_shift_invariance (fun r a b t => shift_regular_eq r a b t) ⟨y,pt⟩

end BealLayers.Golden.Legendre

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by intro x y h; exact BealLayers.Golden.Legendre.golden_legendre_points h
