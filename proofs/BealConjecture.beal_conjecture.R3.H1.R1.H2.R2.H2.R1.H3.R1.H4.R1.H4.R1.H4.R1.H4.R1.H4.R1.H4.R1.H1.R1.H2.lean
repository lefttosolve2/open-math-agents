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

namespace BealLayers.Golden.FourthTransfer
open BealLayers.Golden BealLayers.Golden.BetaHeight

def ram : G := phiG+2

theorem ram_norm : ram.norm=5 := by decide
theorem ram_over_five : ram∣(5:G) := ⟨3-phiG,by dsimp [ram]; linear_combination phiG_square⟩

theorem ram_prime : Prime ram := by
  apply irreducible_iff_prime.mp
  apply irreducible_iff.mpr
  refine ⟨?_,?_⟩
  · intro h
    have u := h.map QuadraticAlgebra.norm
    rw [ram_norm] at u
    exact (by decide : ¬IsUnit (5:ℤ)) u
  · intro a b e
    have f := congrArg QuadraticAlgebra.norm e
    rw [ram_norm,map_mul] at f
    have ip : Irreducible (5:ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_five).irreducible
    exact (ip.isUnit_or_isUnit f).imp QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
      QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr

theorem cd_coprime {C D t:G} {x y k:ℤ} (cp:IsCoprime x y) (five:¬(5:ℤ)∣x+y)
    (c0:C≠0) (yk:y=4*k) (prod:C*D= -ram*(k:G)^2) (diff:C-D=t)
    (power:t^2=(x:G)^2+(phiG-1)*x*y+(y:G)^2) : IsRelPrime C D := by
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors c0).mpr
  intro p pC pD pr
  have irr := pr.irreducible
  have pt : p∣t := diff ▸ dvd_sub pC pD
  have pA := (dvd_pow pt (by decide : (2:ℕ)≠0)).trans (dvd_of_eq power)
  have dvd : p∣ram*(k:G)^2 := by
    have m := prod ▸ dvd_mul_of_dvd_left pC D
    simpa only [neg_mul,dvd_neg] using m
  rcases pr.dvd_mul.mp dvd with rb|kk
  · have p5 := rb.trans ram_over_five
    have pr3 : p∣phiG-3 := by
      convert dvd_sub rb p5 using 1
      dsimp [ram]; ring
    have pq : p∣(x+y:G)^2 := by
      convert dvd_sub pA (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pr3 (x:G)) (y:G)) using 1
      ring
    have lin := pr.dvd_of_dvd_pow pq
    have ci : IsCoprime (5:ℤ) (x+y) := Int.isCoprime_iff_nat_coprime.mpr
      (Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => five (Int.natAbs_dvd_natAbs.mp h)))
    have cg := ci.map (Int.castRingHom G)
    exact irr.not_isUnit (cg.isRelPrime (by simpa using p5) (by simpa using lin))
  · have pk := pr.dvd_of_dvd_pow kk
    have py : p∣(y:G) := by rw [yk,Int.cast_mul]; exact dvd_mul_of_dvd_right pk _
    have px : p∣(x:G)^2 := by
      convert dvd_sub (dvd_sub pA (dvd_pow py (by decide : (2:ℕ)≠0))) (dvd_mul_of_dvd_right py ((phiG-1)*x)) using 1
      ring
    exact irr.not_isUnit ((cp.map (Int.castRingHom G)).isRelPrime (pr.dvd_of_dvd_pow px) py)

private theorem positive_root {C F:G} (cop:IsRelPrime C F) {k:G} (sq:C*F=k^2)
    (pos:∀s:Bool,0<valG s C) : IsSquare C := by
  letI := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨u,t,eq⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cop) sq
  have up (s:Bool) : 0<valG s (t:G) := by
    have v := pos s
    rw [←eq,map_mul,map_pow] at v
    exact pos_of_mul_pos_right v (sq_nonneg _)
  obtain ⟨w,tw⟩ := golden_positive_unit_square t.isUnit (up true) (up false)
  exact ⟨u*w,by rw [←eq,tw]; ring⟩

private theorem ram_not_square_one {C U:G} (mod4:(4:G)∣C-1) : C≠ram*U^2 := by
  rintro rfl
  obtain ⟨k,hk⟩ := mod4
  have hr := congrArg QuadraticAlgebra.re hk
  have hi := congrArg QuadraticAlgebra.im hk
  simp [ram,phiG,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat,
    show (1:G).re=1 by rfl,show (1:G).im=0 by rfl] at hr hi
  have r := congrArg (fun n:ℤ => (n:ZMod 4)) hr
  have i := congrArg (fun n:ℤ => (n:ZMod 4)) hi
  push_cast at r i
  rw [show (4:ZMod 4)=0 by decide,zero_mul] at r i
  have cert : ∀ u v:ZMod 4,
    2*(u*u+v*v)+(u*v+v*u+v*v)-1=0 →
    (u*u+v*v)+3*(u*v+v*u+v*v)=0 → False := by decide
  exact cert (U.re:ZMod 4) (U.im:ZMod 4) (by linear_combination r) (by linear_combination i)

theorem cd_square {C D:G} {k:ℤ} (cop:IsRelPrime C D) (prod:C*D= -ram*(k:G)^2)
    (mod4:(4:G)∣C-1) (pos:∀s:Bool,0<valG s C) : IsSquare C := by
  have non : ram≠0 := ram_prime.ne_zero
  have mark : ram∣C*D := ⟨-(k:G)^2,by rw [prod];ring⟩
  rcases ram_prime.dvd_mul.mp mark with m|m
  · obtain ⟨A,hA⟩ := m
    have Apos (s:Bool) : 0<valG s A := by
      have h := pos s
      rw [hA,map_mul] at h
      have base : 0<valG s ram := by
        simp only [ram,map_add,map_ofNat,valG_phi]
        cases s <;> linarith [root_sizes.1,root_sizes.2.2]
      exact pos_of_mul_pos_right h base.le
    have sq : A*(-D)=(k:G)^2 := by apply mul_left_cancel₀ non; rw [hA] at prod; linear_combination -prod
    have ac : IsRelPrime A (-D) := (cop.of_dvd_left (hA ▸ dvd_mul_left A ram)).neg_right
    obtain ⟨u,hu⟩ := positive_root ac sq Apos
    exact False.elim (ram_not_square_one (U:=u) mod4 (by rw [hA,hu,pow_two]))
  · obtain ⟨B,hB⟩ := m
    have sq : C*(-B)=(k:G)^2 := by apply mul_left_cancel₀ non; rw [hB] at prod; linear_combination -prod
    have bc : IsRelPrime C (-B) := (cop.of_dvd_right (hB ▸ dvd_mul_left B ram)).neg_right
    exact positive_root bc sq pos

end BealLayers.Golden.FourthTransfer

namespace BealLayers.Golden.FourthTransfer
open BealLayers.Golden

private theorem unramified_factor_vectors {F H:G} {x y k:ℤ} (yk:y=4*k) (kn:k≠0)
    (cop:IsRelPrime F H) (prod:F*H=(k:G)^2)
    (sum:F-ram*H=(x:G)+2*(phiG-1)*k) :
    ∃ (e:Gˣ) (U V:G), (x:G)=(e:G)*(U^2-V^2) ∧
      (y:G)=(e:G)*(2*U*V+(phiG-1)*V^2) := by
  let := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨u,e,eu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cop) prod
  have uk : u^2∣(k:G)^2 := by
    refine ⟨(e:G)*H,?_⟩
    rw [←prod,←eu]; ring
  obtain ⟨l,ul⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp uk
  let j : G := (↑e⁻¹:G)*l
  have kj : (k:G)=(e:G)*u*j := by
    rw [ul]; dsimp [j]
    calc u*l = ((e:G)*(↑e⁻¹:G))*(u*l) := by simp
         _ = _ := by ring
  have f0 : F≠0 := by
    intro z; have nk : (k:G)≠0 := by exact_mod_cast kn
    exact (pow_ne_zero 2 nk) (by simpa [z] using prod.symm)
  have hh : H=(e:G)*j^2 := by
    apply mul_left_cancel₀ f0
    rw [prod,kj,←eu];ring
  have rel : (phiG-1)^2-4= -ram := by dsimp [ram];linear_combination phiG_square
  refine ⟨e,u-(phiG-1)*j,2*j,?_,?_⟩
  · rw [←eu,hh,kj] at sum
    linear_combination -sum-(e:G)*j^2*rel
  · rw [yk,Int.cast_mul,kj];ring

/-- A primitive square-output solution with the normalized local square
class yields an integral cyclotomic square up to a golden unit. -/
theorem golden_square_associated_vectors {x y:ℤ} {t:G} (cp:IsCoprime x y)
    (five:¬(5:ℤ)∣x+y) (yn:y≠0) (xm:x%4=1) (ym:y%4=0)
    (mark:(⟨x^2+y^2-x*y,x*y⟩:G)=t^2) (tmod:(2:G)∣t-1) :
    ∃ (e:Gˣ) (U V:G), (x:G)=(e:G)*(U^2-V^2) ∧
      (y:G)=(e:G)*(2*U*V+(phiG-1)*V^2) := by
  obtain ⟨k,yk⟩ : ∃k:ℤ,y=4*k := ⟨y/4,by omega⟩
  obtain ⟨l,xl⟩ : ∃l:ℤ,x=1+4*l := ⟨x/4,by omega⟩
  obtain ⟨h,th⟩ := tmod
  have kn : k≠0 := fun z => yn (by rw [yk,z,mul_zero])
  let m : G := (x:G)+2*(phiG-1)*k
  let C : G := 1+2*(l:G)+(phiG-1)*k+h
  let D := C-t
  have plus : C+D=m := by dsimp [D,C,m];rw [xl];push_cast;linear_combination -th
  have diff : C-D=t := by dsimp [D];ring
  have power : t^2=(x:G)^2+(phiG-1)*x*y+(y:G)^2 := by
    rw [←mark]; ext <;> simp [phiG,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      show (1:G).re=1 by rfl,show (1:G).im=0 by rfl] <;> ring
  have prod : C*D= -ram*(k:G)^2 := by
    have ds : 4*(C*D)=(C+D)^2-(C-D)^2 := by ring
    rw [plus,diff,power] at ds
    dsimp [m] at ds
    rw [yk] at ds
    push_cast at ds
    apply mul_left_cancel₀ (show (4:G)≠0 by norm_num)
    dsimp [ram]; linear_combination ds+4*(k:G)^2*phiG_square
  have rn := ram_prime.ne_zero
  have nz : C*D≠0 := by
    rw [prod];exact mul_ne_zero (neg_ne_zero.mpr rn) (pow_ne_zero _ (by exact_mod_cast kn))
  have co := cd_coprime cp five (left_ne_zero_of_mul nz) yk prod diff power
  have markRam : ram∣C*D := ⟨-(k:G)^2,by rw [prod];ring⟩
  rcases ram_prime.dvd_mul.mp markRam with cm|dm
  · obtain ⟨E,cE⟩ := cm
    have p : D*(-E)=(k:G)^2 := by apply mul_left_cancel₀ rn;rw [cE] at prod;linear_combination -prod
    have co' : IsRelPrime D (-E) := (co.symm.of_dvd_right (cE ▸ dvd_mul_left E ram)).neg_right
    apply unramified_factor_vectors yk kn co' p
    linear_combination plus-cE
  · obtain ⟨E,dE⟩ := dm
    have p : C*(-E)=(k:G)^2 := by apply mul_left_cancel₀ rn;rw [dE] at prod;linear_combination -prod
    have co' : IsRelPrime C (-E) := (co.of_dvd_right (dE ▸ dvd_mul_left E ram)).neg_right
    apply unramified_factor_vectors yk kn co' p
    linear_combination plus-dE

end BealLayers.Golden.FourthTransfer

/-! Integral formulae for rational two-isogeny descent. -/

namespace BealLayers.RationalTwoDescent

theorem reduced (x : ℚ) : ∃ p q : ℤ, q≠0 ∧ IsRelPrime p q ∧ x=(p:ℚ)/q := by
  exact ⟨x.num,x.den,by exact_mod_cast x.den_ne_zero,
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)).isRelPrime,
    by exact_mod_cast x.num_div_den.symm⟩

theorem integer_square {z : ℚ} {n : ℤ} (h : z^2=(n:ℚ)) : ∃ r : ℤ, r^2=n := by
  obtain ⟨r,hr⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (n:ℚ) from ⟨z,by simpa [pow_two] using h.symm⟩)
  exact ⟨r,by simpa [pow_two] using hr.symm⟩

theorem common_divisor {A B p q d : ℤ} (co : IsRelPrime p q)
    (h1 : d∣p*q) (h2 : d∣p^2+A*p*q+B*q^2) : d∣B := by
  have dq : IsRelPrime d q := by
    intro t td tq
    have tf := td.trans h2
    have t1 : t∣A*p*q := tq.trans (dvd_mul_left q _)
    have t2 : t∣B*q^2 := tq.trans ⟨B*q,by ring⟩
    have tp : t∣p^2 := by
      have ee : (p^2+A*p*q+B*q^2)-B*q^2-A*p*q=p^2 := by ring
      exact ee ▸ dvd_sub (dvd_sub tf t2) t1
    exact co.symm.pow_right tq tp
  have dp := dq.dvd_of_dvd_mul_right h1
  have t1 : d∣p^2 := dp.trans ⟨p,by ring⟩
  have t2 : d∣A*p*q := dp.trans ⟨A*q,by ring⟩
  have db : d∣B*q^2 := by
    have ee : (p^2+A*p*q+B*q^2)-p^2-A*p*q=B*q^2 := by ring
    exact ee ▸ dvd_sub (dvd_sub h2 t1) t2
  exact dq.pow_right.dvd_of_dvd_mul_right db

theorem divisor_square_class {A B : ℤ} {x y : ℚ} (x0 : x≠0) (b0 : B≠0)
    (h : y^2=x*(x^2+A*x+B)) : ∃ d : ℤ, d∣B ∧ ∃ r : ℚ, x=d*r^2 := by
  obtain ⟨p,q,q0,co,rfl⟩ := reduced x
  have qn : (q:ℚ)≠0 := by exact_mod_cast q0
  have p0 : p≠0 := by rintro rfl; simp at x0
  let F := p^2+A*p*q+B*q^2
  have eq : (y*(q:ℚ)^2)^2=(((p*q)*F:ℤ):ℚ) := by
    dsimp [F]; push_cast
    field_simp [qn] at h
    linear_combination (q:ℚ)*h
  obtain ⟨l,s,d,lc,hl,hs⟩ := UniqueFactorizationMonoid.exists_reduced_factors (p*q) (mul_ne_zero p0 q0) F
  have db := common_divisor co (show d∣p*q from ⟨l,hl.symm⟩) ⟨s,hs.symm⟩
  have d0 : d≠0 := by intro z; exact b0 (zero_dvd_iff.mp (z ▸ db))
  have dn : (d:ℚ)≠0 := by exact_mod_cast d0
  obtain ⟨z,hz⟩ := integer_square (z:=y*(q:ℚ)^2/d) (n:=l*s) (by
    rw [div_pow,eq,div_eq_iff (pow_ne_zero _ dn)]
    exact_mod_cast (show (p*q)*F=(l*s)*d^2 by rw [←hl,←hs]; ring))
  obtain ⟨a,u,eu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr lc) hz.symm
  refine ⟨d*(u:ℤ),u.isUnit.mul_right_dvd.mpr db,(a:ℚ)/q,?_⟩
  field_simp [qn]
  rw [←eu] at hl
  exact_mod_cast (show p*q=d*(u:ℤ)*a^2 by linear_combination -hl)

theorem primitive_quartic {A B d c : ℤ} {x y r : ℚ} (x0 : x≠0)
    (h : y^2=x*(x^2+A*x+B)) (dc : d*c=B) (hx : x=d*r^2) :
    ∃ m e w : ℤ, IsRelPrime m e ∧ w^2=d*m^4+A*m^2*e^2+c*e^4 := by
  obtain ⟨m,e,e0,co,hr⟩ := reduced r
  have dn : (d:ℚ)≠0 := by intro z; rw [hx,z,zero_mul] at x0; contradiction
  have mn : (m:ℚ)≠0 := by intro z; rw [hx,hr,z,zero_div] at x0; simp at x0
  have en : (e:ℚ)≠0 := by exact_mod_cast e0
  have sq : (y*(e:ℚ)^3/((d:ℚ)*m))^2 = ((d*m^4+A*m^2*e^2+c*e^4:ℤ):ℚ) := by
    rw [hx,hr,←dc] at h
    push_cast at h ⊢; field_simp [en,mn,dn] at h ⊢
    linear_combination h
  obtain ⟨w,hw⟩ := integer_square sq
  exact ⟨m,e,w,co,hw⟩

end BealLayers.RationalTwoDescent

/-! Descent square classes for the elliptic curves attached to the fifth cyclotomic form. -/
namespace BealLayers.PhiFive
open RationalTwoDescent

def EC (A B : ℤ) (x : ℚ) : Prop := x ≠ 0 ∧ ∃ y : ℚ, y^2=x*(x^2+A*x+B)
def EndClass (x : ℚ) : Prop := (∃ r : ℚ, x=r^2) ∨ ∃ r : ℚ, x=5*r^2

private theorem divisor_bound {B d : ℤ} (db : d∣B) (bp : 0<B) : -B≤d ∧ d≤B := by
  have bd : 0<B.natAbs := Int.natAbs_pos.mpr bp.ne'
  have le := Nat.le_of_dvd bd (Int.natAbs_dvd_natAbs.mpr db)
  omega


set_option maxHeartbeats 1500000 in
private theorem split_divisor {d : ℤ} (dv : d∣125) : ∃ k : ℤ,
    d=k^2 ∨ d=5*k^2 ∨ d= -k^2 ∨ d= -5*k^2 := by
  obtain ⟨l,r⟩ := divisor_bound dv (by decide)
  interval_cases d <;> norm_num at dv
  all_goals first | (refine ⟨1,?_⟩; decide) | (refine ⟨5,?_⟩; decide)

private def odd32 (m : ZMod 32) : Prop := ZMod.castHom (by decide : 2∣32) (ZMod 2) m=1
private instance (m : ZMod 32) : Decidable (odd32 m) := inferInstanceAs (Decidable (_ = _))

private theorem odd32_of_odd {m : ℤ} (hm : Odd m) : odd32 m := by
  obtain ⟨u,hu⟩ := hm
  change ZMod.castHom _ (ZMod 2) (m:ZMod 32)=1
  rw [map_intCast,hu]; push_cast; rw [show (2:ZMod 2)=0 by decide]; ring

private theorem neg_classes {m e z : ℤ} (co : IsRelPrime m e) :
    z^2≠(-1)*m^4+50*m^2*e^2+(-125)*e^4 ∧
    z^2≠(-5)*m^4+50*m^2*e^2+(-25)*e^4 := by
  have prim : odd32 m ∨ odd32 e := by
    rcases Int.even_or_odd m with me|mo
    · rcases Int.even_or_odd e with ee|eo
      · exact False.elim ((by decide : ¬IsUnit (2:ℤ)) (co (even_iff_two_dvd.mp me) (even_iff_two_dvd.mp ee)))
      · exact Or.inr (odd32_of_odd eo)
    · exact Or.inl (odd32_of_odd mo)
  have cert : ∀ m e z : ZMod 32, odd32 m ∨ odd32 e →
      z^2≠(-1)*m^4+50*m^2*e^2+(-125)*e^4 ∧ z^2≠(-5)*m^4+50*m^2*e^2+(-25)*e^4 := by
    decide +kernel
  obtain ⟨c1,c2⟩ := cert m e z prim
  constructor <;> intro h <;> have he := congrArg (fun t : ℤ => (t:ZMod 32)) h <;>
    push_cast at he <;> first | exact c1 he | exact c2 he

theorem first_square_classes {x : ℚ} (pt : EC 50 125 x) : EndClass x := by
  obtain ⟨x0,y,hy⟩ := pt
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (125:ℤ)≠0) hy
  obtain ⟨k,hh⟩ := split_divisor db
  have kill (v c : ℤ) (fac : v*c=125) (hd : d=v*k^2)
      (localTest : ∀ {m e z : ℤ}, IsRelPrime m e → z^2≠v*m^4+50*m^2*e^2+c*e^4) : False := by
    have vx : x=v*((k:ℚ)*r)^2 := by rw [hr,hd]; push_cast; ring
    obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy fac vx
    exact localTest co eqn
  rcases hh with h|h|h|h
  · left; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · right; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · exact (kill (-1) (-125) (by decide) (by rw [h]; ring) (fun co => (neg_classes co).1)).elim
  · exact (kill (-5) (-25) (by decide) h (fun co => (neg_classes co).2)).elim

theorem second_square_classes {x : ℚ} (pt : EC (-25) 125 x) : EndClass x := by
  obtain ⟨x0,y,hy⟩ := pt
  have xp : 0<x := by
    by_contra! h
    have hh : x<0 := lt_of_le_of_ne h x0
    have quad : 0<x^2+(-25:ℤ)*x+125 := by push_cast; nlinarith [sq_nonneg x]
    have ng := mul_neg_of_neg_of_pos hh quad
    norm_num at hy ng; nlinarith [sq_nonneg y]
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (125:ℤ)≠0) hy
  obtain ⟨k,h|h|h|h⟩ := split_divisor db
  · left; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · right; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · rw [hr,h] at xp; push_cast at xp; nlinarith [mul_nonneg (sq_nonneg (k:ℚ)) (sq_nonneg r)]
  · rw [hr,h] at xp; push_cast at xp; nlinarith [mul_nonneg (sq_nonneg (k:ℚ)) (sq_nonneg r)]

theorem positive_of_classes {x : ℚ} (x0 : x≠0) (cls : EndClass x) : 0<x := by
  rcases cls with ⟨r,h⟩|⟨r,h⟩ <;> exact lt_of_le_of_ne (by rw [h]; positivity) (Ne.symm x0)

end BealLayers.PhiFive

/-! The two rational 2-isogenies e↔e′, with the second curve rescaled
by 2 to keep both the numerator and height of a reduced point small. -/

namespace BealLayers.PhiFive

def A : Bool → ℤ | true => 50 | false => -25
def B : Bool → ℤ | true => 125 | false => 125
def h : Bool → ℤ | true => 2 | false => 1

abbrev State := Bool × ℚ
def valid (P : State) := EC (A P.1) (B P.1) P.2
def mapX (i : Bool) (x : ℚ) := (x^2+A i*x+B i)/((h i:ℚ)^2*x)
def iso (P : State) : State := (!P.1,mapX P.1 P.2)
def tors (P : State) : State := (P.1,(B P.1:ℚ)/P.2)

theorem b_pos (i : Bool) : (0:ℚ)<B i := by cases i <;> norm_num [A,B,h]
private theorem h_pos (i : Bool) : (0:ℚ)<h i := by cases i <;> norm_num [A,B,h]
private theorem coeff_a (i : Bool) : (A (!i):ℚ)= -2*A i/(h i:ℚ)^2 := by cases i <;> norm_num [A,B,h]
private theorem coeff_b (i : Bool) : (B (!i):ℚ)=((A i:ℚ)^2-4*B i)/(h i:ℚ)^4 := by cases i <;> norm_num [A,B,h]
private theorem coeff_disc (i : Bool) : (A i:ℚ)^2-4*B i= (if i then 2000 else 125) := by cases i <;> norm_num [A,B,h]

theorem class_of_valid {i : Bool} {x : ℚ} (pt : valid (i,x)) : EndClass x := by
  cases i
  · exact second_square_classes pt
  · exact first_square_classes pt

theorem valid_positive {i : Bool} {x : ℚ} (pt : valid (i,x)) : 0<x :=
  positive_of_classes pt.1 (class_of_valid pt)

private theorem quad_nonzero (i : Bool) (x : ℚ) : x^2+A i*x+B i≠0 := by
  intro z
  have hs : IsSquare ((if i then 2000 else 125):ℚ) := ⟨2*x+A i,by linear_combination -4*z-coeff_disc i⟩
  cases i
  · exact (by norm_num : ¬IsSquare (125:ℕ)) ((Rat.isSquare_natCast_iff (n:=125)).mp hs)
  · exact (by norm_num : ¬IsSquare (2000:ℕ)) ((Rat.isSquare_natCast_iff (n:=2000)).mp hs)

theorem iso_preserves (P : State) (pt : valid P) : valid (iso P) := by
  obtain ⟨i,x⟩ := P
  obtain ⟨x0,y,hy⟩ := pt
  have h0 := (h_pos i).ne'
  refine ⟨div_ne_zero (quad_nonzero i x) (mul_ne_zero (pow_ne_zero 2 h0) x0),
    (x^2-B i)*y/((h i:ℚ)^3*x^2),?_⟩
  change _=mapX i x*((mapX i x)^2+A (!i)*mapX i x+B (!i))
  rw [coeff_a,coeff_b]
  simp only [mapX,div_pow,mul_pow]
  rw [hy]
  field_simp [h0,x0]; ring

theorem tors_preserves {i : Bool} {x : ℚ} (pt : valid (i,x)) : valid (tors (i,x)) := by
  obtain ⟨x0,y,hy⟩ := pt
  refine ⟨div_ne_zero (b_pos i).ne' x0,B i*y/x^2,?_⟩
  change _=(B i/x)*((B i/x)^2+A i*(B i/x)+B i)
  simp only [div_pow,mul_pow]; rw [hy]
  field_simp [x0]; ring

theorem iso_tors (P : State) (pt : valid P) : iso (tors P)=iso P := by
  obtain ⟨i,x⟩ := P
  have x0 : x≠0 := pt.1
  have b0 := (b_pos i).ne'
  have h0 := (h_pos i).ne'
  change (!i,mapX i (B i/x))=(!i,mapX i x)
  congr 1
  dsimp [mapX]; field_simp [x0,b0,h0]; ring

private theorem lift_square {i : Bool} {x q : ℚ} (pt : valid (i,x)) (sq : x=q^2) :
    ∃ R : State, valid R ∧ iso R=(i,x) := by
  obtain ⟨x0,y,hy⟩ := pt
  have q0 : q≠0 := by intro e; exact x0 (by simpa [e] using sq)
  let j := !i
  have ji : (!j)=i := by simp [j]
  have ha : (A i:ℚ)= -2*A j/(h j:ℚ)^2 := ji ▸ coeff_a j
  have hb : (B i:ℚ)=((A j:ℚ)^2-4*B j)/(h j:ℚ)^4 := ji ▸ coeff_b j
  have h0 := (h_pos j).ne'
  let d := (h j:ℚ)^2*y/q
  have dsq : d^2=((h j:ℚ)^2*x-A j)^2-4*B j := by
    dsimp [d]; rw [div_pow,mul_pow,hy,ha,hb,←sq]
    field_simp [h0,x0]; ring
  let r := ((h j:ℚ)^2*x-A j+d)/2
  have rq : r^2+((A j:ℚ)-(h j:ℚ)^2*x)*r+B j=0 := by
    dsimp [r]; linear_combination dsq/4
  have r0 : r≠0 := by intro z; rw [z] at rq; exact (b_pos j).ne' (by simpa using rq)
  refine ⟨(j,r),⟨r0,(h j:ℚ)*q*r,?_⟩,?_⟩
  · change _=r*(r^2+A j*r+B j)
    rw [mul_pow,mul_pow,←sq]; linear_combination -r*rq
  · change (!j,mapX j r)=(i,x)
    rw [ji]; congr 1
    dsimp [mapX]
    field_simp [r0,h0]
    linear_combination rq

/-- Every point has an isogeny predecessor, up to translation by the
nonzero 2-torsion point on its curve. -/
theorem iso_lift (P : State) (pt : valid P) :
    ∃ R : State, valid R ∧ (iso R=P ∨ iso R=tors P) := by
  obtain ⟨i,x⟩ := P
  rcases class_of_valid pt with ⟨q,hq⟩|⟨q,hq⟩
  · obtain ⟨R,hR,e⟩ := lift_square pt hq
    exact ⟨R,hR,Or.inl e⟩
  · have q0 : q≠0 := by intro z; exact pt.1 (by simpa [z] using hq)
    have hx : ∃ q' : ℚ, (B i:ℚ)/x=q'^2 := by
      refine ⟨5/q,?_⟩
      rw [hq]
      cases i <;> change 125/(5*q^2)=(5/q)^2 <;> field_simp <;> ring
    obtain ⟨u,hu⟩ := hx
    obtain ⟨R,hR,e⟩ := lift_square (tors_preserves pt) hu
    exact ⟨R,hR,Or.inr e⟩

end BealLayers.PhiFive

namespace BealLayers.CubicSextic

/-- Finite height sets and a backward lift, up to translation, bound every
admissible forward orbit for a degree-two map. -/
theorem height_bound_of_descent {α : Type*} (f t : α → α) (S : α → Prop)
    (H : α → ℕ) (C D : ℕ)
    (finite : ∀ B : ℕ, {x : α | S x ∧ H x ≤ B}.Finite)
    (growth : ∀ x, S x → H x ^ 2 ≤ C * H (f x))
    (translate : ∀ x, S x → H (t x) ≤ D * H x)
    (preserve : ∀ x, S x → S (f x)) (invariant : ∀ x, S x → f (t x) = f x)
    (lift : ∀ x, S x → ∃ y, S y ∧ (f y = x ∨ f y = t x))
    {w : α} (hw : S w) : H w ≤ C := by
  classical
  let B := max (H w) (max C (C*D))
  let T := (finite B).toFinset
  let U := T.image f
  have memT {x} : x ∈ T ↔ S x ∧ H x ≤ B := Set.Finite.mem_toFinset _
  have incl : U ⊆ U.image f := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hs,hb⟩ := memT.mp hx
    obtain ⟨y,hy,he⟩ := lift x hs
    have hyy := growth y hy
    have yy : H y ^ 2 ≤ B^2 := by
      rcases he with he|he
      · rw [he] at hyy
        exact hyy.trans (by simpa [sq] using (Nat.mul_le_mul ((le_max_left C (C*D)).trans (le_max_right (H w) _)) hb))
      · rw [he] at hyy
        calc H y^2 ≤ C*(D*H x) := hyy.trans (Nat.mul_le_mul_left _ (translate x hs))
             _ = (C*D)*H x := (Nat.mul_assoc _ _ _).symm
             _ ≤ B*B := Nat.mul_le_mul ((le_max_right C (C*D)).trans (le_max_right (H w) _)) hb
             _ = B^2 := (sq B).symm
    have hyT : y ∈ T := memT.mpr ⟨hy,by nlinarith⟩
    refine Finset.mem_image.mpr ⟨f y,Finset.mem_image.mpr ⟨y,hyT,rfl⟩,?_⟩
    rcases he with he|he
    · rw [he]
    · rw [he,invariant x hs]
  have stable : U=U.image f := Finset.eq_of_subset_of_card_le incl Finset.card_image_le
  have fw : f w ∈ U := Finset.mem_image.mpr ⟨w,memT.mpr ⟨hw,le_max_left _ _⟩,rfl⟩
  obtain ⟨z,hz,top⟩ := Finset.exists_max_image U H ⟨_,fw⟩
  have fz : f z ∈ U := stable ▸ Finset.mem_image.mpr ⟨z,hz,rfl⟩
  obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp hz
  have hzS : S z := ev ▸ preserve v (memT.mp hv).1
  have up := (growth z hzS).trans (Nat.mul_le_mul_left C (top _ fz))
  have cap : H z ≤ C := by
    by_contra! h
    nlinarith [Nat.mul_lt_mul_of_pos_right h (by omega : 0<H z)]
  have hww := (growth w hw).trans (Nat.mul_le_mul_left C ((top _ fw).trans cap))
  nlinarith

end BealLayers.CubicSextic

/-! A uniform height bound for the rational points on the two isogenous
curves. The choice of normalized 2-isogenies gives a bound of 3250. -/

namespace BealLayers.PhiFive

def pairH (a b : ℤ) := max a.natAbs b.natAbs
def H (x : ℚ) := max x.num.natAbs x.den
def numF (i : Bool) (a b : ℤ) := a^2+A i*a*b+B i*b^2
def denF (i : Bool) (a b : ℤ) := (h i)^2*a*b

private theorem cop_num_den (x : ℚ) : IsRelPrime x.num (x.den:ℤ) :=
  (Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)).isRelPrime

private theorem reduced_scale {x : ℚ} {p q : ℤ} (q0 : q≠0) (hv : x=(p:ℚ)/q) :
    ∃ g : ℤ, g≠0 ∧ p=g*x.num ∧ q=g*(x.den:ℤ) := by
  have dx : (x.den:ℤ)≠0 := by exact_mod_cast x.den_ne_zero
  have eq : p*(x.den:ℤ)=x.num*q := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast q0) (by exact_mod_cast x.den_ne_zero)).mp
      (hv.symm.trans x.num_div_den.symm)
  have bd : (x.den:ℤ)∣q := (cop_num_den x).symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  obtain ⟨g,hg⟩ := bd
  refine ⟨g,?_,?_,by simpa [mul_comm] using hg⟩
  · intro z; exact q0 (by simpa [z] using hg)
  · apply mul_right_cancel₀ dx
    rw [eq,hg]; ring

private theorem pair_scale (a b g : ℤ) : pairH (g*a) (g*b)=g.natAbs*pairH a b := by
  simp [pairH,Int.natAbs_mul,Nat.mul_max_mul_left]

theorem height_le_pair {x : ℚ} {p q : ℤ} (q0 : q≠0) (hx : x=(p:ℚ)/q) :
    H x ≤ pairH p q := by
  obtain ⟨g,g0,ep,eq⟩ := reduced_scale q0 hx
  rw [ep,eq,pair_scale]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr g0)

theorem height_of_reduced {x : ℚ} {p q : ℤ} (q0 : q≠0) (cop : IsRelPrime p q) (hv : x=(p:ℚ)/q) :
    H x=pairH p q := by
  obtain ⟨g,g0,ep,eq⟩ := reduced_scale q0 hv
  have gu : IsUnit g := cop (show g∣p from ⟨_,ep⟩) (show g∣q from ⟨_,eq⟩)
  rw [ep,eq,pair_scale,Int.isUnit_iff_natAbs_eq.mp gu,one_mul]; rfl

private theorem den_common {i : Bool} {p q d : ℤ} (co : IsRelPrime p q)
    (np : d∣numF i p q) (dp : d∣denF i p q) : d∣(h i)^2*B i := by
  have dv : d∣(h i)^2*(p*q) := by simpa [denF,mul_assoc] using dp
  obtain ⟨a,b,ah,bp,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  have bd : b∣d := eq ▸ dvd_mul_left _ _
  have bB := RationalTwoDescent.common_divisor co bp (bd.trans np)
  exact eq ▸ mul_dvd_mul ah bB

private theorem arch (i : Bool) (a b : ℤ) (ap : 0≤a) (bp : 0≤b) :
    (pairH a b)^2 ≤ (if i then 1 else 26)*pairH (numF i a b) (denF i a b) := by
  have f := le_max_left |numF i a b| |denF i a b|
  have g := le_max_right |numF i a b| |denF i a b|
  have fp := (le_abs_self (numF i a b)).trans f
  have gp := (le_abs_self (denF i a b)).trans g
  have hr : (max |a| |b|)^2 ≤ (if i then 1 else 26 : ℤ)*max |numF i a b| |denF i a b| := by
    generalize max |numF i a b| |denF i a b| = M at fp gp ⊢
    rw [abs_of_nonneg ap,abs_of_nonneg bp]
    rcases le_total a b with low|high
    · rw [max_eq_right low]
      cases i <;> norm_num [numF,denF,A,B,h] at fp gp ⊢ <;>
        nlinarith only [fp,gp,sq_nonneg a,sq_nonneg b,mul_nonneg ap bp]
    · rw [max_eq_left high]
      cases i <;> norm_num [numF,denF,A,B,h] at fp gp ⊢ <;>
        nlinarith only [fp,gp,sq_nonneg a,sq_nonneg b,mul_nonneg ap bp]
  apply Int.ofNat_le.mp
  cases i <;> simpa [pairH,Int.natCast_natAbs] using hr

private theorem growth (P : State) (pt : valid P) : H P.2 ^2 ≤ 3250*H (iso P).2 := by
  obtain ⟨i,x⟩ := P
  have xp := valid_positive pt
  let p := x.num
  let q : ℤ := x.den
  have pn : 0<p := Rat.num_pos.mpr xp
  have qn : 0<q := by dsimp [q]; exact_mod_cast x.den_pos
  have cop : IsRelPrime p q := cop_num_den x
  have nn : denF i p q≠0 := by
    dsimp [denF]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by cases i <;> decide : h i≠0)) pn.ne') qn.ne'
  have val : mapX i x=(numF i p q:ℚ)/(denF i p q:ℚ) := by
    have rep : x=(p:ℚ)/q := by exact_mod_cast x.num_div_den.symm
    conv_lhs => rw [rep]
    dsimp [mapX,numF,denF]
    push_cast
    have pnq : (p:ℚ)≠0 := by exact_mod_cast pn.ne'
    have qnq : (q:ℚ)≠0 := by exact_mod_cast qn.ne'
    have hnq : (h i:ℚ)≠0 := by cases i <;> norm_num [h]
    field_simp [pnq,qnq,hnq]
  obtain ⟨g,g0,eg,eh⟩ := reduced_scale nn val
  have gd := den_common cop (show g∣numF i p q from ⟨_,eg⟩) (show g∣denF i p q from ⟨_,eh⟩)
  have gcap : g.natAbs ≤ ((h i)^2*B i).natAbs := Nat.le_of_dvd
    (by cases i <;> decide) (Int.natAbs_dvd_natAbs.mpr gd)
  have raw : pairH (numF i p q) (denF i p q)=g.natAbs*H (mapX i x) := by
    rw [eg,eh,pair_scale]; rfl
  have bound := arch i p q pn.le qn.le
  rw [raw] at bound
  change (pairH p q)^2 ≤ 3250*H (mapX i x)
  calc _ ≤ (if i then 1 else 26)*(g.natAbs*H (mapX i x)) := bound
       _ = ((if i then 1 else 26)*g.natAbs)*H (mapX i x) := (Nat.mul_assoc ..).symm
       _ ≤ _ := Nat.mul_le_mul_right _ (by cases i <;> norm_num [h,B] at gcap ⊢ <;> omega)

private theorem translate_bound (P : State) (pt : valid P) : H (tors P).2 ≤ 125*H P.2 := by
  obtain ⟨i,x⟩ := P
  have pn : x.num≠0 := (Rat.num_pos.mpr (valid_positive pt)).ne'
  have val : (B i:ℚ)/x=(((B i)*(x.den:ℤ):ℤ):ℚ)/x.num := by
    conv_lhs => rw [← x.num_div_den]
    push_cast; field_simp
  refine (height_le_pair pn val).trans ?_
  dsimp [pairH,H]
  rw [Int.natAbs_mul]
  have bc : (B i).natAbs≤125 := by cases i <;> decide
  apply max_le
  · exact Nat.mul_le_mul bc (le_max_right ..)
  · exact (le_max_left ..).trans (Nat.le_mul_of_pos_left _ (by decide : 0<125))

private theorem finite_height (n : ℕ) : {P : State | valid P ∧ H P.2≤n}.Finite := by
  let den : Set ℕ := Set.Icc 0 n
  let num : Set ℤ := Set.Icc (-(n:ℤ)) n
  have dn : den.Finite := Set.finite_Icc _ _
  have nn : num.Finite := Set.finite_Icc _ _
  apply (((Set.finite_univ (α:=Bool)).prod (nn.prod dn)).image
    (fun p : Bool × (ℤ × ℕ) => (p.1,(p.2.1:ℚ)/p.2.2))).subset
  rintro ⟨i,x⟩ ⟨_,hx⟩
  change max x.num.natAbs x.den≤n at hx
  obtain ⟨le,de⟩ := max_le_iff.mp hx
  exact ⟨(i,x.num,x.den),⟨Set.mem_univ _,⟨by change -(n:ℤ)≤x.num ∧ x.num≤n; omega,
    (show x.den∈den from ⟨Nat.zero_le _,de⟩)⟩⟩,by simp [x.num_div_den]⟩

theorem uniform_height {P : State} (pt : valid P) : H P.2≤3250 :=
  CubicSextic.height_bound_of_descent iso tors valid (fun p => H p.2) 3250 125
    finite_height growth translate_bound iso_preserves iso_tors iso_lift pt

end BealLayers.PhiFive

namespace BealLayers.PhiFive

private def F (a b : ℕ) := a^4+50*a^2*b^2+125*b^4

private theorem bounded_quartic : ∀ a b : Fin 58, 0<b.val →
    (F a.val b.val).sqrt^2≠F a.val b.val := by
  decide +kernel

/-- Poonen's elliptic quartic with its point at infinity removed. -/
theorem cyclotomic_affine_quartic_empty (q v : ℚ) :
    v^2≠q^4+50*q^2+125 := by
  intro eq
  by_cases q0 : q=0
  · rw [q0] at eq
    norm_num at eq
    have sq : IsSquare (125:ℚ) := ⟨v,by rw [←pow_two,eq]⟩
    exact (by norm_num : ¬IsSquare (125:ℕ)) (Rat.isSquare_natCast_iff.mp sq)
  have valid' : valid (true,q^2) := by
    refine ⟨pow_ne_zero 2 q0,q*v,?_⟩
    change (q*v)^2=q^2*((q^2)^2+(50:ℚ)*q^2+125)
    rw [mul_pow,eq]; ring
  have height := uniform_height valid'
  change max (q^2).num.natAbs (q^2).den≤3250 at height
  rw [Rat.num_pow,Rat.den_pow,Int.natAbs_pow] at height
  obtain ⟨ncap,dcap⟩ := max_le_iff.mp height
  have cap (u : ℕ) (h : u^2≤3250) : u<58 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  let n := q.num.natAbs
  let d := q.den
  have nd : (d:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  have a2 : (n:ℚ)^2=(q.num:ℚ)^2 := by
    exact_mod_cast (show (q.num.natAbs:ℤ)^2=q.num^2 by rw [Int.natCast_natAbs,sq_abs])
  have a4 : (n:ℚ)^4=(q.num:ℚ)^4 := by linear_combination ((n:ℚ)^2+(q.num:ℚ)^2)*a2
  have base : q=(q.num:ℚ)/d := q.num_div_den.symm
  rw [base] at eq
  field_simp [nd] at eq
  have sq : IsSquare ((F n d:ℕ):ℚ) := by
    refine ⟨v*d^2,?_⟩
    unfold F
    push_cast
    rw [a2,a4]
    linear_combination -eq
  obtain ⟨w,hw⟩ := Rat.isSquare_natCast_iff.mp sq
  have hs : (F n d).sqrt^2=F n d := by rw [hw,Nat.sqrt_eq,pow_two]
  exact bounded_quartic ⟨n,cap n ncap⟩ ⟨d,cap d dcap⟩ q.den_pos hs

/-- A rational point on the homogeneous twisted fifth cyclotomic form
lies on the diagonal. See Bjorn Poonen, Acta Arithmetica 86 (1998),
p. 195, equation (5), after changing the sign of one input. -/
theorem fifth_cyclotomic_five_square {x y z : ℚ}
    (eq : x^4+x^3*y+x^2*y^2+x*y^3+y^4=5*z^2) : x=y := by
  by_contra h
  apply cyclotomic_affine_quartic_empty (5*(x+y)/(x-y)) (100*z/(x-y)^2)
  field_simp [sub_ne_zero.mpr h]
  linear_combination -2000*eq

end BealLayers.PhiFive

namespace BealLayers.QuinticContact

/-- The fifth cyclotomic cofactor at a difference of two signed fifth powers.
After dividing out 5, the cofactor is coprime to the difference, hence a square. -/
theorem fifth_difference_square_cofactor {X Y W : ℤ} (cop : IsCoprime X Y)
    (eqn : X^5-Y^5=5*W^2) :
    ∃ z : ℤ, X^4+X^3*Y+X^2*Y^2+X*Y^3+Y^4=5*z^2 := by
  have zz := congrArg (fun n : ℤ => (n:ZMod 5)) eqn
  push_cast at zz
  have dv : (5:ℤ)∣X-Y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact (by decide : ∀ x y w : ZMod 5, x^5-y^5=5*w^2 → x-y=0) _ _ _ zz
  obtain ⟨k,hk⟩ := dv
  have hx : X=Y+5*k := by linarith
  let F := X^4+X^3*Y+X^2*Y^2+X*Y^3+Y^4
  let L := 2*Y^3+10*k*Y^2+25*k^2*Y+25*k^3
  let R := Y^4+(X-Y)*L
  have factor : F=5*R := by dsimp [F,R,L]; rw [hx]; ring
  have prod : (X-Y)*R=W^2 := by
    have e : (X-Y)*F=X^5-Y^5 := by dsimp [F]; ring
    rw [factor,eqn] at e
    nlinarith only [e]
  have cr : IsCoprime (X-Y) R := by
    obtain ⟨a,b,ab⟩ := cop
    have c : IsCoprime (X-Y) Y := ⟨a,a+b,by linear_combination ab⟩
    exact (c.pow_right (n:=4)).add_mul_left_right _
  obtain ⟨z,hz⟩ := Int.sq_of_isCoprime cr.symm (by rw [mul_comm]; exact prod)
  have fp : 0≤F := by
    dsimp [F]
    nlinarith only [sq_nonneg (2*X^2+X*Y),sq_nonneg (X*Y+2*Y^2),sq_nonneg (X*Y)]
  refine ⟨z,?_⟩
  change F=5*z^2
  rcases hz with e|e
  · rw [factor,e]
  · nlinarith [sq_nonneg z]

end BealLayers.QuinticContact

namespace BealLayers.PhiFive

/-- A five-times-square gap between signed coprime fifth powers is zero. -/
theorem five_times_square_gap {x y w : ℤ} (cop : IsCoprime x y) (eqn : x^5-y^5=5*w^2) : x=y := by
  obtain ⟨z,hz⟩ := QuinticContact.fifth_difference_square_cofactor cop eqn
  exact_mod_cast (fifth_cyclotomic_five_square (x:=(x:ℚ)) (y:=(y:ℚ)) (z:=(z:ℚ)) (by exact_mod_cast hz))

/-- The ramified square-output chamber of a signed fifth-power difference. -/
theorem ramified_fifth_difference_square {X Y W : ℤ} (cop : IsCoprime X Y)
    (ram : (5:ℤ)∣X-Y) (eqn : X^5-Y^5=W^2) : X=Y := by
  obtain ⟨k,hk⟩ := ram
  have hx : X=Y+5*k := by linarith
  let F := X^4+X^3*Y+X^2*Y^2+X*Y^3+Y^4
  let L := 2*Y^3+10*k*Y^2+25*k^2*Y+25*k^3
  let R := Y^4+(X-Y)*L
  have factor : F=5*R := by dsimp [F,R,L]; rw [hx]; ring
  have prod : (5*(X-Y))*R=W^2 := by
    have e : (X-Y)*F=X^5-Y^5 := by dsimp [F]; ring
    rw [factor,eqn] at e
    linear_combination e
  have c : IsCoprime (X-Y) Y := by
    obtain ⟨a,b,ab⟩ := cop
    exact ⟨a,a+b,by linear_combination ab⟩
  have cr : IsCoprime (X-Y) R := (c.pow_right (n:=4)).add_mul_left_right _
  have c5 : IsCoprime (5:ℤ) R := cr.of_isCoprime_of_dvd_left ⟨k,hk⟩
  obtain ⟨z,hz⟩ := Int.sq_of_isCoprime (c5.mul_left cr).symm ((mul_comm ..).trans prod)
  have fp : 0≤F := by
    dsimp [F]
    nlinarith only [sq_nonneg (2*X^2+X*Y),sq_nonneg (X*Y+2*Y^2),sq_nonneg (X*Y)]
  have ee : F=5*z^2 := by rcases hz with e|e <;> nlinarith only [factor,e,fp,sq_nonneg z]
  exact_mod_cast (fifth_cyclotomic_five_square (x:=(X:ℚ)) (y:=(Y:ℚ)) (z:=(z:ℚ)) (by exact_mod_cast ee))

theorem ramified_fifth_pair_even_output {x y z : ℤ} {r : ℕ} (cp : IsCoprime x y)
    (ram : (5:ℤ)∣x+y) (even : Even r) (nz : z≠0) : x^5+y^5≠z^r := by
  intro eq
  obtain ⟨k,hk⟩ := even
  have co : IsCoprime x (-y) := by
    obtain ⟨a,b,e⟩ := cp
    exact ⟨a,-b,by linear_combination e⟩
  have h : x= -y := ramified_fifth_difference_square (W:=z^k) co
    (by simpa using ram) (by rw [hk,pow_add] at eq; linear_combination eq)
  rw [h] at eq
  have z0 : z^r=0 := by linear_combination -eq
  exact (pow_ne_zero r nz) z0

end BealLayers.PhiFive

namespace BealLayers.Golden.SquareTransfer
open BetaHeight

private def cycl (x y:ℤ) := x^4-x^3*y+x^2*y^2-x*y^3+y^4
private def gFactor (x y:ℤ) : G := ⟨x^2+y^2,-x*y⟩

private theorem data_cycl {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^5+y^5=z^2) :
    ∃ a b:ℤ, x+y=a^2 ∧ cycl x y=b^2 ∧ IsCoprime (5*(x*y)^2) (cycl x y) := by
  have un : ¬(5:ℤ)∣x+y := fun h => PhiFive.ramified_fifth_pair_even_output cp h (by decide : Even 2) nz eq
  have cf : IsCoprime (5:ℤ) (x+y) := Int.isCoprime_iff_nat_coprime.mpr (Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => un (Int.natAbs_dvd_natAbs.mp h)))
  have ly : IsCoprime (x+y) y := by obtain ⟨a,b,ab⟩ := cp; exact ⟨a,b-a,by linear_combination ab⟩
  have cxy : IsCoprime (x+y) (cycl x y) := by
    obtain ⟨a,b,ab⟩ := cf.symm.mul_right (ly.pow_right (n:=4))
    exact ⟨a-b*(x^3-2*x^2*y+3*x*y^2-4*y^3),b,by dsimp [cycl];linear_combination ab⟩
  have fc : IsCoprime (5:ℤ) (cycl x y) := by
    obtain ⟨a,b,ab⟩ := cf.pow_right (n:=4)
    exact ⟨a+b*x*y*(x^2+x*y+y^2),b,by dsimp [cycl];linear_combination ab⟩
  have cx (A B:ℤ) (c:IsCoprime A B) : IsCoprime A (cycl A B) := by
    obtain ⟨a,b,ab⟩ := c.pow_right (n:=4)
    exact ⟨a-b*(A^3-A^2*B+A*B^2-B^3),b,by dsimp [cycl];linear_combination ab⟩
  have cy : IsCoprime y (cycl x y) := by convert cx y x cp.symm using 1; dsimp [cycl];ring
  have cs := fc.mul_left (((cx x y cp).mul_left cy).pow_left (m:=2))
  have fac : (x+y)*cycl x y=z^2 := by dsimp [cycl]; linear_combination eq
  have fn : (x+y).natAbs*(cycl x y).natAbs=z.natAbs^2 := by simpa only [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs fac
  have natco := Int.isCoprime_iff_nat_coprime.mp cxy
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr natco.gcd_eq_one) fn
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr natco.symm.gcd_eq_one) ((mul_comm ..).trans fn)
  have fp : 0≤cycl x y := by dsimp [cycl];nlinarith only [sq_nonneg (2*x^2-x*y),sq_nonneg (x*y-2*y^2),sq_nonneg (x*y)]
  have lp : 0≤x+y := by
    by_contra! n
    have p := mul_nonpos_of_nonpos_of_nonneg n.le fp
    rw [fac] at p
    exact (sq_pos_of_ne_zero nz).not_ge (by linear_combination p)
  refine ⟨a,b,?_,?_,cs⟩
  · simpa only [Int.natCast_natAbs,abs_of_nonneg lp,Nat.cast_pow] using congrArg (fun v:ℕ => (v:ℤ)) ha
  · simpa only [Int.natCast_natAbs,abs_of_nonneg fp,Nat.cast_pow] using congrArg (fun v:ℕ => (v:ℤ)) hb

private theorem raw_golden_square {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^5+y^5=z^2) :
    ∃ (a b:ℤ) (w:G), x+y=a^2 ∧ cycl x y=b^2 ∧ gFactor x y=w^2 := by
  obtain ⟨a,b,lin,norm,cop⟩ := data_cycl cp nz eq
  let α := gFactor x y
  have nr : α.norm=cycl x y := by rw [golden_norm];dsimp [α,gFactor,cycl];ring
  have gc : IsRelPrime α (star α) := by
    intro d da db
    have dd := dvd_pow (dvd_sub da db) (by decide : (2:ℕ)≠0)
    have df : d∣((cycl x y:ℤ):G) := by
      have h := dvd_mul_of_dvd_left da (star α)
      rwa [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,nr,algebraMap_int_eq] at h
    have dif : (α-star α)^2=((5*(x*y)^2:ℤ):G) := by
      ext <;> simp [α,gFactor,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
        show (5:G).re=5 by rfl,show (5:G).im=0 by rfl] <;> ring
    rw [dif] at dd
    exact (cop.map (Int.castRingHom G)).isRelPrime dd df
  have pos (s:Bool) : 0<valG s α := by
    have upper : rootV true≤2 := by dsimp [rootV]; have := Real.sq_sqrt (by norm_num : (0:ℝ)≤5); nlinarith
    have bound : (rootV s)^2<4 := by rw [root_sq];cases s <;> linarith [root_sizes.2.1]
    have ne : x≠0 ∨ y≠0 := by by_contra! bad; rw [bad.1,bad.2] at eq; exact (pow_ne_zero 2 nz) (by simpa using eq.symm)
    have hh : 0<(x:ℝ)^2+(y:ℝ)^2 := by
      rcases ne with h|h
      · nlinarith [sq_pos_of_ne_zero (show (x:ℝ)≠0 by exact_mod_cast h),sq_nonneg (y:ℝ)]
      · nlinarith [sq_pos_of_ne_zero (show (y:ℝ)≠0 by exact_mod_cast h),sq_nonneg (x:ℝ)]
    have sp := mul_pos (sub_pos.mpr bound) hh
    dsimp [α,gFactor,valG,valK,embed]
    push_cast
    nlinarith only [sp,sq_nonneg (2*(x:ℝ)-rootV s*y),sq_nonneg (2*(y:ℝ)-rootV s*x)]
  have fac : α*star α=(b:G)^2 := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,nr,norm,map_pow,algebraMap_int_eq]
    rfl
  let := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨v,u,hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr gc) fac
  have upos (s:Bool) : 0<valG s (u:G) := by
    have p := pos s
    rw [←hu,map_mul,map_pow] at p
    exact pos_of_mul_pos_right p (by positivity)
  obtain ⟨r,hr⟩ := golden_positive_unit_square u.isUnit (upos true) (upos false)
  refine ⟨a,b,v*r,lin,norm,?_⟩
  change α=(v*r)^2
  rw [←hu,hr];ring

private theorem residues_square {x y a b:ℤ} (cp:IsCoprime x y)
    (h:x+y=a^2) (f:cycl x y=b^2) :
    (x%4=1 ∧ y%4=0) ∨ (y%4=1 ∧ x%4=0) := by
  have pp : ¬(4*(x:ZMod 8)=0 ∧ 4*(y:ZMod 8)=0) := by
    have even (u:ℤ) (h:4*(u:ZMod 8)=0) : (2:ℤ)∣u := by
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*u) 8).mp (by push_cast;exact h)
      exact ⟨k,by norm_num at hk;omega⟩
    exact fun p => (show ¬IsUnit (2:ℤ) by decide) (cp.isRelPrime (even x p.1) (even y p.2))
  have e1:=congrArg (fun n:ℤ => (n:ZMod 8)) h
  have e2:=congrArg (fun n:ℤ => (n:ZMod 8)) f
  dsimp [cycl] at e2
  push_cast at e1 e2
  have cert : ∀ x y a b:ZMod 8, ¬(4*x=0 ∧ 4*y=0) → x+y=a^2 →
      x^4-x^3*y+x^2*y^2-x*y^3+y^4=b^2 → (2*x=2 ∧ 2*y=0) ∨ (2*y=2 ∧ 2*x=0) := by decide +kernel
  have rem (u v:ℤ) (h:2*(u:ZMod 8)=2*(v:ZMod 8)) : u%4=v%4 := by
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*(u-v)) 8).mp (by push_cast;linear_combination h)
    norm_num at hk
    omega
  rcases cert x y a b pp e1 e2 with ⟨a,b⟩|⟨a,b⟩
  · left;exact ⟨rem x 1 (by simpa using a),rem y 0 (by simpa using b)⟩
  · right;exact ⟨rem y 1 (by simpa using a),rem x 0 (by simpa using b)⟩

theorem signed_fifths_square_golden {x y z:ℤ} (cp:IsCoprime x y) (nz:z≠0) (eq:x^5+y^5=z^2) :
    ∃ t:G, (⟨x^2+y^2-x*y,x*y⟩:G)=t^2 ∧ (2:G)∣t-1 ∧
      ((x%4=1 ∧ y%4=0) ∨ (y%4=1 ∧ x%4=0)) := by
  obtain ⟨a,b,w,hh,ff,hw⟩ := raw_golden_square cp nz eq
  have res := residues_square cp hh ff
  let t:=star w
  have h : (⟨x^2+y^2-x*y,x*y⟩:G)=t^2 := by
    dsimp [t]; rw [←star_pow,←hw];ext <;> (simp [gFactor]; try ring)
  refine ⟨t,h,?_,res⟩
  have oddreal : ((x:ZMod 2)=1 ∧ (y:ZMod 2)=0) ∨ ((y:ZMod 2)=1 ∧ (x:ZMod 2)=0) := by
    have cv (u v:ℤ) (h:u%4=v%4) : (u:ZMod 2)=(v:ZMod 2) := by
      apply sub_eq_zero.mp
      have du : (2:ℤ)∣u-v := by omega
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (u-v) 2).mpr du
    rcases res with ⟨a,b⟩|⟨a,b⟩
    · left;exact ⟨by simpa using cv x 1 a,by simpa using cv y 0 b⟩
    · right;exact ⟨by simpa using cv y 1 a,by simpa using cv x 0 b⟩
  have re:=congrArg QuadraticAlgebra.re h
  have im:=congrArg QuadraticAlgebra.im h
  simp only [pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,one_mul] at re im
  have m:=congrArg (fun z:ℤ=>(z:ZMod 2)) re
  have n:=congrArg (fun z:ℤ=>(z:ZMod 2)) im
  push_cast at m n
  have cert : ∀ a b:ZMod 2, 1=a*a+b*b → 0=a*b+b*a+b*b → a=1 ∧ b=0 := by decide
  have both : (t.re:ZMod 2)=1 ∧ (t.im:ZMod 2)=0 := by
    rcases oddreal with ⟨xx,yy⟩|⟨yy,xx⟩
    all_goals apply cert _ _ <;> first | simpa [xx,yy] using m | simpa [xx,yy] using n
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (t.re-1) 2).mp (by push_cast;rw [both.1,sub_self])
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t.im 2).mp both.2
  refine ⟨⟨j,k⟩,?_⟩
  ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    show (2:G).re=2 by rfl,show (2:G).im=0 by rfl,show (1:G).re=1 by rfl,show (1:G).im=0 by rfl] <;> omega

end BealLayers.Golden.SquareTransfer

namespace BealLayers.Golden.SquareTransfer

private abbrev H4 := QuadraticAlgebra (ZMod 4) 1 1
private abbrev ph : H4 := ⟨0,1⟩
private def red : G →+* H4 where
  toFun u := ⟨u.re,u.im⟩
  map_zero' := by ext <;> rfl
  map_one' := by ext <;> rfl
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

private theorem nonsquare_mod_four {e:H4} (cl:e= -1 ∨ e=ph ∨ e= -ph) (U V:H4)
    (re:1=e*(U^2-V^2)) (im:0=e*(2*U*V+(ph-1)*V^2)) : False := by
  obtain ⟨a,b⟩ := U
  obtain ⟨c,d⟩ := V
  have check (g:H4) (h:∀ a b c d:ZMod 4, let U:H4:=⟨a,b⟩
                                           let V:H4:=⟨c,d⟩
                                           1=g*(U^2-V^2) → 0=g*(2*U*V+(ph-1)*V^2) → False)
      (eg:e=g) : False := by subst g; exact h a b c d re im
  rcases cl with h|h|h
  · exact check (-1) (by decide +kernel) h
  · exact check ph (by decide +kernel) h
  · exact check (-ph) (by decide +kernel) h

/-- Modulo four, a cyclotomic integer square multiplied by a real unit
can agree with a scalar one only in the square unit class. -/
theorem unit_residue_square {e U V:G} {x y:ℤ} (he:IsUnit e)
    (xm:x%4=1) (ym:y%4=0) (re:(x:G)=e*(U^2-V^2)) (im:(y:G)=e*(2*U*V+(phiG-1)*V^2)) :
    ∃r:G,e=r^2 := by
  have xcast : (x:H4)=1 := by
    have xx : x=1+4*(x/4) := by omega
    rw [xx];push_cast;rw [show (4:H4)=0 by decide];ring
  have ycast : (y:H4)=0 := by
    have yy : y=4*(y/4) := by omega
    rw [yy];push_cast;rw [show (4:H4)=0 by decide];ring
  have impossible (g r:G) (gc:red g= -1 ∨ red g=ph ∨ red g= -ph) (h:e=g*r^2) : False := by
    have R : (x:G)=g*((r*U)^2-(r*V)^2) := by rw [re,h];ring
    have I : (y:G)=g*(2*(r*U)*(r*V)+(phiG-1)*(r*V)^2) := by rw [im,h];ring
    let A:=red r*red U
    let B:=red r*red V
    have s:=congrArg red R
    have t:=congrArg red I
    simp only [map_intCast,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,
      show red phiG=ph from rfl,xcast,ycast] at s t
    exact nonsquare_mod_four gc A B s t
  obtain ⟨r,h|h|h|h⟩ := golden_unit_class he
  · exact ⟨r,h⟩
  · exact (impossible (-1) r (Or.inl (by rw [map_neg,map_one])) (by rw [h];ring)).elim
  · exact (impossible phiG r (Or.inr (Or.inl rfl)) h).elim
  · exact (impossible (-phiG) r (Or.inr (Or.inr (by rw [map_neg];rfl))) h).elim

end BealLayers.Golden.SquareTransfer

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
open BealLayers.Golden BealLayers.Golden.FourthTransfer BealLayers.Golden.SquareTransfer

private theorem integral_cyclotomic_square {x y:ℤ} {t:G} (cp:IsCoprime x y)
    (five:¬(5:ℤ)∣x+y) (yn:y≠0) (xm:x%4=1) (ym:y%4=0)
    (mark:(⟨x^2+y^2-x*y,x*y⟩:G)=t^2) (t2:(2:G)∣t-1) :
    ∃ U V:G, (x:G)=U^2-V^2 ∧ (y:G)=2*U*V+(phiG-1)*V^2 := by
  obtain ⟨e,U,V,re,im⟩ := golden_square_associated_vectors cp five yn xm ym mark t2
  obtain ⟨r,er⟩ := unit_residue_square e.isUnit xm ym re im
  rw [er] at re im
  exact ⟨r*U,r*V,by linear_combination re,by linear_combination im⟩

private theorem integral_to_field {x y:ℤ} {U V:G} (re:(x:G)=U^2-V^2)
    (im:(y:G)=2*U*V+(phiG-1)*V^2) : IsSquare (scalar x+zz*scalar y) := by
  refine ⟨(⟨embed U,embed V⟩:L),?_⟩
  have e1 := congrArg embed re
  have e2 := congrArg embed im
  simp only [map_intCast,map_mul,map_pow,map_add,map_sub,map_one,map_ofNat,embed_phi] at e1 e2
  have embInt (n:ℤ) : (⟨(n:ℚ),0⟩:K)=(n:K) := by ext <;> simp
  apply QuadraticAlgebra.ext
  · simp [scalar,zz,embInt,QuadraticAlgebra.re_mul]
    linear_combination e1
  · simp [scalar,zz,embInt,QuadraticAlgebra.im_mul]
    linear_combination e2

private theorem swap_square_root {x y:ℤ} (h:IsSquare (scalar y+zz*scalar x)) :
    IsSquare (scalar x+zz*scalar y) := by
  have sz : star zz*zz=1 := by decide +kernel
  have ss (n:ℤ) : star (scalar n)=scalar n := by ext <;> simp [scalar]
  have zs : zz*star (scalar y+zz*scalar x)=scalar x+zz*scalar y := by
    rw [star_add,star_mul',ss,ss]; linear_combination (scalar x)*sz
  obtain ⟨u,hu⟩ := h
  refine ⟨zz^3*star u,?_⟩
  rw [←zs,hu,star_mul']
  calc zz*(star u*star u)=zz^5*zz*(star u*star u) := by rw [show zz^5=1 by decide +kernel,one_mul]
       _ = _ := by ring

/-- Every primitive nontrivial signed solution of x⁵+y⁵=z² gives a square
in the full fifth cyclotomic field, in either parity orientation. -/
theorem signed_fifths_square_cyclotomic_square {x y z:ℤ} (cp:IsCoprime x y)
    (xn:x≠0) (yn:y≠0) (zn:z≠0) (eq:x^5+y^5=z^2) : IsSquare (scalar x+zz*scalar y) := by
  obtain ⟨t,mark,tm,r⟩ := signed_fifths_square_golden cp zn eq
  have five : ¬(5:ℤ)∣x+y := fun h => BealLayers.PhiFive.ramified_fifth_pair_even_output cp h (by decide : Even 2) zn eq
  rcases r with ⟨rx,ry⟩|⟨ry,rx⟩
  · obtain ⟨u,v,re,im⟩ := integral_cyclotomic_square cp five yn rx ry mark tm
    exact integral_to_field re im
  · have m :(⟨y^2+x^2-y*x,y*x⟩:G)=t^2 := by simpa only [add_comm (y^2) (x^2),mul_comm y x] using mark
    obtain ⟨u,v,re,im⟩ := integral_cyclotomic_square cp.symm (by simpa [add_comm] using five) xn ry rx m tm
    exact swap_square_root (integral_to_field re im)

/-- The same cyclotomic square is forced for every even exponent on the
right-hand side. -/
theorem signed_fifths_even_cyclotomic_square {x y z:ℤ} {n:ℕ} (cp:IsCoprime x y)
    (xn:x≠0) (yn:y≠0) (zn:z≠0) (en:Even n) (eq:x^5+y^5=z^n) : IsSquare (scalar x+zz*scalar y) := by
  obtain ⟨k,hk⟩ := en
  exact signed_fifths_square_cyclotomic_square cp xn yn (pow_ne_zero k zn)
    (by rw [hk,pow_add] at eq; simpa only [sq] using eq)

end BealLayers.QuinticTransfer

namespace BealLayers.QuinticTransfer
open BealLayers.Golden

theorem scalar_int (x:ℤ) : scalar x=(x:L) := by
  apply QuadraticAlgebra.ext
  · apply QuadraticAlgebra.ext <;> simp [scalar,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast]
  · simp [scalar,QuadraticAlgebra.im_intCast]

theorem square_cover {x y z:ℤ} (xn:x≠0) (yn:y≠0) (zn:z≠0) (cp:IsCoprime x y)
    (eq:x^5+y^5=z^2) :
    (∃s:L,s^2=(x:L)+zz*(y:L)) ∨ (∃s:L,s^2=(y:L)+zz*(x:L)) := by
  obtain ⟨s,h⟩ := signed_fifths_square_cyclotomic_square cp xn yn zn eq
  exact Or.inl ⟨s,by simpa only [scalar_int,sq] using h.symm⟩

end BealLayers.QuinticTransfer

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by intro x y z xn yn zn cp eq; exact BealLayers.QuinticTransfer.square_cover xn yn zn cp eq
