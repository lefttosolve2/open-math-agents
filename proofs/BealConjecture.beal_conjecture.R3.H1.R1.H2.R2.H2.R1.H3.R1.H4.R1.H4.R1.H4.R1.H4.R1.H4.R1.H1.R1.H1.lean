import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

namespace BealLayers.SepticKlein

private theorem no_klein_root (u:ℚ) : u^3-7*u+7≠0 := by
  intro eq
  let a := u.num
  let b : ℤ := u.den
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have b0 : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast u.den_ne_zero
  have eqZ : a^3-7*a*b^2+7*b^3=0 := by
    rw [ub] at eq
    field_simp [b0] at eq
    exact_mod_cast (show (a:ℚ)^3-7*a*(b:ℚ)^2+7*(b:ℚ)^3=0 by linear_combination eq)
  have em := congrArg (fun v:ℤ => (v:ZMod 2)) eqZ
  push_cast at em
  obtain ⟨aa,bb⟩ := (by decide : ∀ a b : ZMod 2, a^3-7*a*b^2+7*b^3=0 → a=0 ∧ b=0) a b em
  have pa := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp aa)
  have pb := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp bb)
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (by simpa [a] using pa)
    (by simpa [b] using pb)) u.reduced


private theorem elliptic_from_symmetric {p q r : ℚ} (pn : p≠0) (qn : q≠0) (rn : r≠0)
    (h : q^4+r*(p^5-5*p^3*q+p*q^2+7*p^2*r)=0) :
    ∃ X Y:ℚ, X≠0 ∧ Y^2=X*(X^2+21*X+112) := by
  let U := q/p^2
  let V := r/p^3
  have un : U≠0 := div_ne_zero qn (pow_ne_zero _ pn)
  have vn : V≠0 := div_ne_zero rn (pow_ne_zero _ pn)
  have F : U^4+(U^2-5*U+1)*V+7*V^2=0 := by
    dsimp [U,V]; field_simp [pn]; linear_combination h
  let X := -4*U^2/V
  let Y := X*(5-2/U)
  have xn : X≠0 := div_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ un)) vn
  refine ⟨X,Y,xn,sub_eq_zero.mp ?_⟩
  calc Y^2-X*(X^2+21*X+112)=64*U^2*(U^4+(U^2-5*U+1)*V+7*V^2)/V^3 := by
         dsimp only [Y,X]; field_simp [vn,un]; ring
       _=0 := by rw [F]; ring

/-- Elkies' cyclic quotient of the Klein quartic, in symmetric
coordinates. The two exceptional denominators are excluded over Q. -/
theorem klein_elliptic_cover {x y z : ℚ} (hn : x*y*z≠0) (hk : x^3*y+y^3*z+z^3*x=0) :
    ∃ X Y:ℚ, X≠0 ∧ Y^2=X*(X^2+21*X+112) := by
  let p := x+y+z
  let q := x*y+y*z+z*x
  let r := x*y*z
  have e : q^4+r*(p^5-5*p^3*q+p*q^2+7*p^2*r)=0 := by
    dsimp only [p,q,r]; linear_combination (x^3*z+z^3*y+y^3*x)*hk
  have xn : x≠0 := by intro z; simp [z] at hn
  have pn : p≠0 := by
    intro zero; rw [zero] at e
    have qz : q=0 := by simp at e; exact e
    have eq : x^2+y^2+z^2=p^2-2*q := by dsimp only [p,q]; ring
    rw [zero,qz] at eq
    nlinarith only [eq,sq_pos_of_ne_zero xn,sq_nonneg y,sq_nonneg z]
  have qn : q≠0 := by
    intro zero; rw [zero] at e
    have rr : p^3+7*r=0 := by
      have eq : r*p^2*(p^3+7*r)=0 := by linear_combination e
      exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero hn (pow_ne_zero _ pn))
    have rootX : x^3-p*x^2+q*x-r=0 := by dsimp only [p,q,r]; ring
    rw [zero] at rootX
    apply no_klein_root (p/x)
    field_simp [xn]
    linear_combination rr+7*rootX
  exact elliptic_from_symmetric pn qn hn e

end BealLayers.SepticKlein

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

namespace BealLayers.SepticKlein
open RationalTwoDescent

def EC (A B : ℤ) (x : ℚ) : Prop := x≠0 ∧ ∃ y:ℚ, y^2=x*(x^2+A*x+B)

private theorem primitive16 {m e : ℤ} (cop : IsRelPrime m e) :
    8*(m:ZMod 16)≠0 ∨ 8*(e:ZMod 16)≠0 := by
  have odd (k : ℤ) (h : Odd k) : 8*(k:ZMod 16)≠0 := by
    obtain ⟨j,hj⟩ := h; rw [hj]; push_cast
    intro h
    apply (by decide : (8:ZMod 16)≠0)
    calc (8:ZMod 16)=8*(2*(j:ZMod 16)+1)-16*(j:ZMod 16) := by ring
         _=0 := by rw [h,show (16:ZMod 16)=0 by decide]; ring
  rcases Int.even_or_odd m with me|mo
  · rcases Int.even_or_odd e with ee|eo
    · exact False.elim ((by decide : ¬IsUnit (2:ℤ)) (cop (even_iff_two_dvd.mp me) (even_iff_two_dvd.mp ee)))
    · exact Or.inr (odd e eo)
  · exact Or.inl (odd m mo)

private theorem excluded {m e z : ℤ} (cop : IsRelPrime m e) :
    z^2≠2*m^4+21*m^2*e^2+56*e^4 ∧ z^2≠14*m^4+21*m^2*e^2+8*e^4 ∧
    z^2≠(-1)*m^4+(-42)*m^2*e^2+7*e^4 ∧ z^2≠7*m^4+(-42)*m^2*e^2+(-1)*e^4 := by
  have finite : ∀ m e z : ZMod 16, 8*m≠0 ∨ 8*e≠0 →
      z^2≠2*m^4+21*m^2*e^2+56*e^4 ∧ z^2≠14*m^4+21*m^2*e^2+8*e^4 ∧
      z^2≠(-1)*m^4+(-42)*m^2*e^2+7*e^4 ∧ z^2≠7*m^4+(-42)*m^2*e^2+(-1)*e^4 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := finite m e z (primitive16 cop)
  refine ⟨?_,?_,?_,?_⟩ <;> intro eqn <;>
    have red := congrArg (fun k:ℤ => (k:ZMod 16)) eqn <;> push_cast at red <;>
    first | exact a red | exact b red | exact c red | exact d red

private theorem bound {d B:ℤ} (hb:B≠0) (db:d∣B) : d.natAbs≤B.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr db)

set_option maxHeartbeats 1500000 in
private theorem divisor112 {d:ℤ} (db:d∣112) (p:0<d) :
    ∃ k:ℤ, d=k^2 ∨ d=7*k^2 ∨ d=2*k^2 ∨ d=14*k^2 := by
  have bh := bound (by decide : (112:ℤ)≠0) db
  have cap : d≤112 := by omega
  interval_cases d <;> norm_num at db
  all_goals first | (refine ⟨1,?_⟩; decide) | (refine ⟨2,?_⟩; decide) | (refine ⟨4,?_⟩; decide)

theorem klein_first_classes {x:ℚ} (pt : EC 21 112 x) :
    (∃ r:ℚ, x=r^2) ∨ ∃ r:ℚ, x=7*r^2 := by
  obtain ⟨x0,y,hy⟩ := pt
  have pos : 0<x := by
    have qpos : 0<x^2+(21:ℤ)*x+112 := by change 0<x^2+21*x+112; nlinarith only [sq_nonneg (2*x+21)]
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left (hy ▸ sq_nonneg _) qpos) (Ne.symm x0)
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (112:ℤ)≠0) hy
  have pd : 0<d := by
    have h : 0<(d:ℚ) := by
      by_contra! neg; rw [hr] at pos; exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg _))) pos
    exact_mod_cast h
  obtain ⟨k,h|h|h|h⟩ := divisor112 db pd
  · left; exact ⟨k*r,by rw [hr,h]; push_cast; ring⟩
  · right; exact ⟨k*r,by rw [hr,h]; push_cast; ring⟩
  · have hX : x=(2:ℤ)*((k:ℚ)*r)^2 := by rw [hr,h]; push_cast; ring
    obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy (by decide : (2:ℤ)*56=112) hX
    exact False.elim ((excluded co).1 eqn)
  · have hX : x=(14:ℤ)*((k:ℚ)*r)^2 := by rw [hr,h]; push_cast; ring
    obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy (by decide : (14:ℤ)*8=112) hX
    exact False.elim ((excluded co).2.1 eqn)

theorem klein_second_classes {x:ℚ} (pt : EC (-42) (-7) x) :
    (∃ r:ℚ, x=r^2) ∨ ∃ r:ℚ, x=(-7)*r^2 := by
  obtain ⟨x0,y,hy⟩ := pt
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (-7:ℤ)≠0) hy
  have b := bound (by decide : (-7:ℤ)≠0) db
  have lo : -7≤d := by omega
  have hi : d≤7 := by omega
  have divs : d=1 ∨ d= -7 ∨ d= -1 ∨ d=7 := by interval_cases d <;> first | decide | norm_num at db
  rcases divs with rfl|rfl|rfl|rfl
  · left; exact ⟨r,by simpa using hr⟩
  · right; exact ⟨r,by simpa using hr⟩
  · obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy (by decide : (-1:ℤ)*7= -7) hr
    exact False.elim ((excluded co).2.2.1 eqn)
  · obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy (by decide : (7:ℤ)*(-1)= -7) hr
    exact False.elim ((excluded co).2.2.2 eqn)

end BealLayers.SepticKlein

/-! The two rational 2-isogenies e↔e′, with the second curve rescaled
by 2 to keep both the numerator and height of a reduced point small. -/

namespace BealLayers.SepticKlein

def A : Bool → ℤ | true => 21 | false => -42
def B : Bool → ℤ | true => 112 | false => -7
def h : Bool → ℤ | true => 1 | false => 2

abbrev State := Bool × ℚ
def valid (P : State) := EC (A P.1) (B P.1) P.2
def mapX (i : Bool) (x : ℚ) := (x^2+A i*x+B i)/((h i:ℚ)^2*x)
def iso (P : State) : State := (!P.1,mapX P.1 P.2)
def tors (P : State) : State := (P.1,(B P.1:ℚ)/P.2)

theorem b_ne (i : Bool) : (B i:ℚ)≠0 := by cases i <;> norm_num [A,B,h]
private theorem h_pos (i : Bool) : (0:ℚ)<h i := by cases i <;> norm_num [A,B,h]
private theorem coeff_a (i : Bool) : (A (!i):ℚ)= -2*A i/(h i:ℚ)^2 := by cases i <;> norm_num [A,B,h]
private theorem coeff_b (i : Bool) : (B (!i):ℚ)=((A i:ℚ)^2-4*B i)/(h i:ℚ)^4 := by cases i <;> norm_num [A,B,h]
private theorem coeff_disc (i : Bool) : (A i:ℚ)^2-4*B i= (if i then -7 else 1792) := by cases i <;> norm_num [A,B,h]

theorem class_of_valid {i : Bool} {x : ℚ} (pt : valid (i,x)) :
    (∃ r:ℚ, x=r^2) ∨ ∃ r:ℚ, x=(if i then 7 else -7)*r^2 := by
  cases i
  · exact klein_second_classes pt
  · exact klein_first_classes pt

private theorem quad_nonzero (i : Bool) (x : ℚ) : x^2+A i*x+B i≠0 := by
  intro z
  have hs : IsSquare ((if i then -7 else 1792):ℚ) := ⟨2*x+A i,by linear_combination -4*z-coeff_disc i⟩
  cases i
  · exact (by norm_num : ¬IsSquare (1792:ℕ)) ((Rat.isSquare_natCast_iff (n:=1792)).mp hs)
  · obtain ⟨z,hz⟩ := hs; norm_num at hz; nlinarith only [hz,sq_nonneg z]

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
  refine ⟨div_ne_zero (b_ne i) x0,B i*y/x^2,?_⟩
  change _=(B i/x)*((B i/x)^2+A i*(B i/x)+B i)
  simp only [div_pow,mul_pow]; rw [hy]
  field_simp [x0]; ring

theorem iso_tors (P : State) (pt : valid P) : iso (tors P)=iso P := by
  obtain ⟨i,x⟩ := P
  have x0 : x≠0 := pt.1
  have b0 := b_ne i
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
  have r0 : r≠0 := by intro z; rw [z] at rq; exact (b_ne j) (by simpa using rq)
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
      cases i
      · refine ⟨1/q,?_⟩; rw [hq]; change -7/(-7*q^2)=(1/q)^2; field_simp
      · refine ⟨4/q,?_⟩; rw [hq]; change 112/(7*q^2)=(4/q)^2; field_simp; ring
    obtain ⟨u,hu⟩ := hx
    obtain ⟨R,hR,e⟩ := lift_square (tors_preserves pt) hu
    exact ⟨R,hR,Or.inr e⟩


private theorem double_identity {u:ℚ} (pt : valid (true,u)) :
    (iso (iso (true,u))).2*(4*(u*(u^2+21*u+112)))=(u^2-112)^2 := by
  have un : u≠0 := pt.1
  have nq := quad_nonzero true u
  change u^2+21*u+112≠0 at nq
  norm_num [iso,mapX,A,B,h]
  field_simp [un,nq]
  ring_nf
  field_simp [show 112+u*21+u^2≠0 by convert nq using 1; ring]; ring

theorem klein_twisted_halving (x y:ℚ) (x0 : x≠0) (pt : y^2=x*(x^2+21*x+112)) :
    ∃ u v:ℚ, u≠0 ∧ v^2=u*(u^2+21*u+112) ∧
      (x*(4*(u*(u^2+21*u+112)))=(u^2-112)^2 ∨
       (112/x)*(4*(u*(u^2+21*u+112)))=(u^2-112)^2) := by
  have px : valid (true,x) := ⟨x0,y,pt⟩
  obtain ⟨P,hP,h1⟩ := iso_lift (true,x) px
  obtain ⟨Q,hQ,h2⟩ := iso_lift P hP
  have it : iso (iso Q)=iso P := by
    rcases h2 with h|h
    · rw [h]
    · rw [h,iso_tors _ hP]
  have rep : iso (iso Q)=(true,x) ∨ iso (iso Q)=tors (true,x) := it ▸ h1
  obtain ⟨i,u⟩ := Q
  have ie : i=true := by
    rcases rep with h|h <;> simpa [iso,tors] using congrArg Prod.fst h
  subst i
  obtain ⟨v,hv⟩ := hQ.2
  refine ⟨u,v,hQ.1,hv,?_⟩
  have di := double_identity hQ
  rcases rep with h|h
  · left; rwa [h] at di
  · right; rwa [h] at di

end BealLayers.SepticKlein

namespace BealLayers.SepticHeight

private def N (a b:ℤ) := a^4+14*a^2*b^2+56*a*b^3+49*b^4
private def D (a b:ℤ) := 4*b*(a^3-7*a*b^2-7*b^3)
private def A (a b:ℤ) := 4*a^3-28*a^2*b+28*a*b^2+84*b^3
private def B (a b:ℤ) := 7*a^3-21*a^2*b+70*a*b^2+147*b^3
private def C (a b:ℤ) := -12*a^2*b+112*b^3
private def E (a b:ℤ) := 3*a^3+35*a*b^2+189*b^3

private theorem identities (a b:ℤ) :
    4*a^7=A a b*N a b+B a b*D a b ∧ 196*b^7=C a b*N a b+E a b*D a b := by
  constructor <;> dsimp [A,B,C,E,N,D] <;> ring

private theorem finite_common {a b g:ℤ} (c:IsCoprime a b) (n:g∣N a b) (d:g∣D a b) : g∣196 := by
  have pair := identities a b
  have aa : g∣4*a^7 := pair.1 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  have bb : g∣196*b^7 := pair.2 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  have aaa : g∣196*a^7 := (show (4:ℤ)*a^7 ∣ 196*a^7 by use 49; ring) |> aa.trans
  obtain ⟨s,t,st⟩ := (c.pow_left (m:=7)).pow_right (n:=7)
  have comb := dvd_add (dvd_mul_of_dvd_right aaa s) (dvd_mul_of_dvd_right bb t)
  have e : s*(196*a^7)+t*(196*b^7)=196 := by linear_combination 196*st
  rwa [e] at comb

theorem cubic_bound (a b H u v w t:ℤ) (ha:|a|≤H) (hb:|b|≤H) :
    |u*a^3+v*a^2*b+w*a*b^2+t*b^3|≤(|u|+|v|+|w|+|t|)*H^3 := by
  have bound : 0≤H := (abs_nonneg a).trans ha
  calc
    _ ≤ |u*a^3|+|v*a^2*b|+|w*a*b^2|+|t*b^3| := by
      apply (abs_add_le ..).trans
      gcongr
      apply (abs_add_le ..).trans
      gcongr
      exact abs_add_le ..
    _ ≤ |u| * H^3+|v| * H^2*H+|w| * H*H^2+|t| * H^3 := by
      simp only [abs_mul,abs_pow]
      gcongr
    _ = _ := by ring

private theorem arch_bound (a b:ℤ) (bp:0<b) :
    (max a.natAbs b.natAbs)^4≤98*max (N a b).natAbs (D a b).natAbs := by
  let H := max |a| |b|
  let M := max |N a b| |D a b|
  have ha : |a|≤H := le_max_left ..
  have hb : |b|≤H := le_max_right ..
  have hp : 0<H := (abs_pos.mpr bp.ne').trans_le hb
  have Nl : |N a b|≤M := le_max_left ..
  have Dl : |D a b|≤M := le_max_right ..
  have Mp : 0≤M := (abs_nonneg _).trans Nl
  have cA : |A a b|≤144*H^3 := by
    simpa [A,sub_eq_add_neg] using cubic_bound a b H 4 (-28) 28 84 ha hb
  have cB : |B a b|≤245*H^3 := by
    simpa [B,sub_eq_add_neg] using cubic_bound a b H 7 (-21) 70 147 ha hb
  have cC : |C a b|≤124*H^3 := by
    simpa [C] using cubic_bound a b H 0 (-12) 0 112 ha hb
  have cE : |E a b|≤227*H^3 := by
    simpa [E] using cubic_bound a b H 3 0 35 189 ha hb
  have collect {s u v w k l:ℤ} (eq:s*w^7=u*N a b+v*D a b) (sp:0 ≤ s)
      (eu:|u|≤k*H^3) (ev:|v|≤l*H^3) : s*|w|^7≤(k+l)*H^3*M := by
    calc s*|w|^7 = |s*w^7| := by rw [abs_mul,abs_pow,abs_of_nonneg sp]
         _ ≤ |u*N a b|+|v*D a b| := eq ▸ abs_add_le ..
         _ ≤ (k*H^3)*M+(l*H^3)*M := by
           simp only [abs_mul]
           exact add_le_add (mul_le_mul eu Nl (abs_nonneg _) ((abs_nonneg _).trans eu))
             (mul_le_mul ev Dl (abs_nonneg _) ((abs_nonneg _).trans ev))
         _ = _ := by ring
  have a7 := collect (identities a b).1 (by decide) cA cB
  have b7 := collect (identities a b).2 (by decide) cC cE
  have cap : H^4≤98*M := by
    apply le_of_mul_le_mul_right (a:=H^3) _ (by positivity)
    rcases le_total |a| |b| with lo|hi
    · have h : H=|b| := max_eq_right lo
      rw [←h] at b7
      nlinarith only [b7,mul_nonneg (pow_nonneg hp.le 3) Mp]
    · have h : H=|a| := max_eq_left hi
      rw [←h] at a7
      nlinarith only [a7,mul_nonneg (pow_nonneg hp.le 3) Mp]
  exact_mod_cast (show (max (a.natAbs:ℤ) (b.natAbs:ℤ))^4≤
    98*max ((N a b).natAbs:ℤ) ((D a b).natAbs:ℤ) by simpa [H,M,Int.natCast_natAbs] using cap)

private def H (x:ℚ) := max x.num.natAbs x.den

theorem reduced_scale {x : ℚ} {p q : ℤ} (q0 : q≠0) (hv : x=(p:ℚ)/q) :
    ∃ g : ℤ, g≠0 ∧ p=g*x.num ∧ q=g*(x.den:ℤ) := by
  have dx : (x.den:ℤ)≠0 := by exact_mod_cast x.den_ne_zero
  have eq : p*(x.den:ℤ)=x.num*q := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast q0) (by exact_mod_cast x.den_ne_zero)).mp
      (hv.symm.trans x.num_div_den.symm)
  have cop := (Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced) :
    IsCoprime x.num (x.den:ℤ)).isRelPrime
  have bd : (x.den:ℤ)∣q := cop.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  obtain ⟨g,hg⟩ := bd
  refine ⟨g,fun z => q0 (by simpa [z] using hg),?_,by simpa [mul_comm] using hg⟩
  apply mul_right_cancel₀ dx
  rw [eq,hg]; ring

private theorem no_rational_root (u:ℚ) : u^3-7*u-7≠0 := by
  intro eq
  let a := u.num
  let b : ℤ := u.den
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have b0 : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast u.den_ne_zero
  have eqZ : a^3-7*a*b^2-7*b^3=0 := by
    rw [ub] at eq
    field_simp [b0] at eq
    exact_mod_cast (show (a:ℚ)^3-7*a*(b:ℚ)^2-7*(b:ℚ)^3=0 by linear_combination eq)
  have em := congrArg (fun v:ℤ => (v:ZMod 2)) eqZ
  push_cast at em
  obtain ⟨aa,bb⟩ := (by decide : ∀ a b : ZMod 2, a^3-7*a*b^2-7*b^3=0 → a=0 ∧ b=0) a b em
  have pa := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp aa)
  have pb := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp bb)
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (by simpa [a] using pa)
    (by simpa [b] using pb)) u.reduced

private theorem growth {x u:ℚ} (eq:x*(4*(u^3-7*u-7))=u^4+14*u^2+56*u+49) :
    H u^4≤19208*H x := by
  let a := u.num
  let b : ℤ := u.den
  have bp : 0<b := by dsimp [b]; exact_mod_cast u.den_pos
  have b0 : (b:ℚ)≠0 := by exact_mod_cast bp.ne'
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have de : (D a b:ℚ)=4*(u^3-7*u-7)*(b:ℚ)^4 := by
    dsimp [D]; push_cast; rw [ub]; field_simp <;> ring
  have dn : D a b≠0 := by
    have h : (D a b:ℚ)≠0 := de ▸ mul_ne_zero (mul_ne_zero (by decide) (no_rational_root u)) (pow_ne_zero _ b0)
    exact_mod_cast h
  have val : x=(N a b:ℚ)/(D a b:ℚ) := by
    apply (eq_div_iff (by exact_mod_cast dn)).mpr
    rw [de,←mul_assoc,eq,ub]
    dsimp [N]; push_cast; field_simp <;> ring
  obtain ⟨g,_,ng,dg⟩ := reduced_scale dn val
  have gc := finite_common (Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using u.reduced))
    (show g∣N a b from ⟨_,ng⟩) (show g∣D a b from ⟨_,dg⟩)
  have lim : g.natAbs≤196 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr gc)
  have v := arch_bound a b bp
  have fact : max (N a b).natAbs (D a b).natAbs=g.natAbs*H x := by
    rw [ng,dg,Int.natAbs_mul,Int.natAbs_mul,Nat.mul_max_mul_left]; rfl
  rw [fact] at v
  exact v.trans (by rw [←mul_assoc]; gcongr; omega)

private def quartic (a b:ℤ) := a^3*b-7*a*b^3-7*b^4
private theorem terminal : ∀ s:Bool, ∀ a b:Fin 27, 0<b.val →
    let F := quartic (if s then (a.val:ℤ) else -(a.val:ℤ)) b.val
    ¬(0≤F ∧ F.toNat.sqrt^2=F.toNat) := by decide +kernel

/-- Everywhere rational halving on y²=x³−7x−7 forces the affine locus to be empty. -/
theorem no_points_of_halving
    (half : ∀ x y:ℚ, y^2=x^3-7*x-7 → ∃ u v:ℚ, v^2=u^3-7*u-7 ∧
      x*(4*(u^3-7*u-7))=u^4+14*u^2+56*u+49) (x y:ℚ) : y^2≠x^3-7*x-7 := by
  intro eq
  classical
  let P := fun n:ℕ => ∃ x y:ℚ, y^2=x^3-7*x-7 ∧ H x=n
  have existsP : ∃ n, P n := ⟨_,x,y,eq,rfl⟩
  obtain ⟨s,t,pt,ht⟩ := Nat.find_spec existsP
  obtain ⟨u,v,pu,du⟩ := half s t pt
  have small := Nat.find_min' existsP (show P (H u) from ⟨_,_,pu,rfl⟩)
  rw [←ht] at small
  have grow := (growth du).trans (Nat.mul_le_mul_left 19208 small)
  have cap : H u<27 := by
    by_contra! big
    have h3 := Nat.pow_le_pow_left big 3
    nlinarith only [grow,h3,Nat.mul_le_mul_right (H u) h3,big]
  let a:=u.num
  let b:=u.den
  have ca : a.natAbs<27 := (le_max_left ..).trans_lt cap
  have cb : b<27 := (le_max_right ..).trans_lt cap
  have base : u=(a:ℚ)/b := u.num_div_den.symm
  have b0 : (b:ℚ)≠0 := by exact_mod_cast u.den_ne_zero
  rw [base] at pu
  field_simp [b0] at pu
  have square : IsSquare ((quartic a b:ℤ):ℚ) := by
    refine ⟨v*b^2,?_⟩
    dsimp [quartic]; push_cast
    linear_combination -(b:ℚ)*pu
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp square
  have sq : 0≤quartic a b ∧ (quartic a b).toNat.sqrt^2=(quartic a b).toNat := by
    rw [hw]
    constructor
    · exact mul_self_nonneg _
    · have ee : w*w=(w.natAbs*w.natAbs:ℕ) := by push_cast; rw [←sq,←sq,sq_abs]
      rw [ee,Int.toNat_natCast,Nat.sqrt_eq,pow_two]
  have sign : ∃ k:Bool, (if k then (a.natAbs:ℤ) else -(a.natAbs:ℤ))=a := by
    by_cases z : 0≤a
    · exact ⟨true,by simp [Int.natCast_natAbs,abs_of_nonneg z]⟩
    · exact ⟨false,by simp [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge z)]⟩
  obtain ⟨k,hk⟩ := sign
  have fin := terminal k ⟨_,ca⟩ ⟨_,cb⟩ u.den_pos
  dsimp only at fin
  rw [hk] at fin
  exact fin sq

end BealLayers.SepticHeight

namespace BealLayers.EllipticFortyNine

private def N (a b:ℤ) := (a^2-7*b^2)^2
private def D (a b:ℤ) := a*b*(4*a^2+21*a*b+28*b^2)
private def F (x:ℚ) := x*(4*x^2+21*x+28)
private def H (x:ℚ) := max x.num.natAbs x.den

private theorem common {a b g:ℤ} (cop : IsCoprime a b) (n : g∣N a b) (d : g∣D a b) : g∣343 := by
  have e1 : a^7=(336*a*b^2+168*a^2*b+a^3)*N a b+
      (-588*b^3+147*a*b^2+140*a^2*b-42*a^3)*D a b := by dsimp [N,D]; ring
  have e2 : 343*b^7=(7*b^3+168*a*b^2+48*a^2*b)*N a b+
      (-294*b^3+140*a*b^2+21*a^2*b-12*a^3)*D a b := by dsimp [N,D]; ring
  have aa : g∣a^7 := e1 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  have bb : g∣343*b^7 := e2 ▸ dvd_add (dvd_mul_of_dvd_right n _) (dvd_mul_of_dvd_right d _)
  obtain ⟨s,t,st⟩ := (cop.pow_left (m:=7)).pow_right (n:=7)
  have e : (343*s)*(a^7)+t*(343*b^7)=343 := by linear_combination 343*st
  exact e ▸ dvd_add (dvd_mul_of_dvd_right aa _) (dvd_mul_of_dvd_right bb _)

private theorem positive {x y:ℚ} (x0 : x≠0) (pt : y^2=F x) : 0<x := by
  have sq : 0<4*x^2+21*x+28 := by nlinarith only [sq_nonneg (8*x+21)]
  have fp : 0≤x*(4*x^2+21*x+28) := show 0≤F x from pt ▸ sq_nonneg y
  exact lt_of_le_of_ne ((mul_nonneg_iff_left_nonneg_of_pos sq).mp fp) x0.symm

private theorem arch {a b:ℤ} (ap : 0<a) (bp : 0<b) :
    (max a.natAbs b.natAbs)^4≤4*max (N a b).natAbs (D a b).natAbs := by
  let M := max |N a b| |D a b|
  have hN : N a b≤M := (le_abs_self _).trans (le_max_left ..)
  have hD : D a b≤M := (le_abs_self _).trans (le_max_right ..)
  have m0 : 0≤M := (sq_nonneg _ : 0≤N a b).trans hN
  have goal : (max a b)^4≤4*M := by
    rcases le_total a b with lo|hi
    · rw [max_eq_right lo]
      have e : b^2≤7*b^2-a^2 := by nlinarith only [pow_le_pow_left₀ ap.le lo 2,sq_nonneg b]
      have q := pow_le_pow_left₀ (sq_nonneg b) e 2
      dsimp [N] at hN
      nlinarith only [q,hN,m0]
    · rw [max_eq_left hi]
      rcases le_total a (4*b) with lo|large
      · have q := mul_le_mul_of_nonneg_right lo (pow_nonneg ap.le 3)
        dsimp [D] at hD
        nlinarith only [q,hD,m0,mul_nonneg (sq_nonneg a) (sq_nonneg b),
          mul_nonneg ap.le (pow_nonneg bp.le 3)]
      · have q := pow_le_pow_left₀ (by positivity : 0≤4*b) large 2
        have e : a^2≤2*(a^2-7*b^2) := by nlinarith only [q,sq_nonneg b]
        have p := pow_le_pow_left₀ (sq_nonneg a) e 2
        dsimp [N] at hN
        nlinarith only [p,hN]
  exact_mod_cast (show (max (a.natAbs:ℤ) (b.natAbs:ℤ))^4≤
    4*max ((N a b).natAbs:ℤ) ((D a b).natAbs:ℤ) by
      simpa only [M,Int.natCast_natAbs,abs_of_pos ap,abs_of_pos bp] using goal)

private theorem growth {x u v:ℚ} (u0 : u≠0) (pt : v^2=F u) (eq : x*F u=(u^2-7)^2) :
    H u^4≤1372*H x := by
  let a := u.num
  let b : ℤ := u.den
  have up := positive u0 pt
  have ap : 0<a := Rat.num_pos.mpr up
  have bp : 0<b := by dsimp [b]; exact_mod_cast u.den_pos
  have b0 : (b:ℚ)≠0 := by exact_mod_cast bp.ne'
  have ub : u=(a:ℚ)/b := u.num_div_den.symm
  have de : (D a b:ℚ)=F u*(b:ℚ)^4 := by dsimp [D,F]; push_cast; rw [ub]; field_simp
  have dn : D a b≠0 := by dsimp [D]; positivity
  have val : x=(N a b:ℚ)/(D a b:ℚ) := by
    apply (eq_div_iff (by exact_mod_cast dn)).mpr
    rw [de,←mul_assoc,eq,ub]
    dsimp [N]; push_cast; field_simp
  obtain ⟨g,_,ng,dg⟩ := SepticHeight.reduced_scale dn val
  have gc := common (Int.isCoprime_iff_nat_coprime.mpr (by simpa [a,b] using u.reduced))
    (show g∣N a b from ⟨_,ng⟩) (show g∣D a b from ⟨_,dg⟩)
  have lim : g.natAbs≤343 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr gc)
  have bound := arch ap bp
  have fact : max (N a b).natAbs (D a b).natAbs=g.natAbs*H x := by
    rw [ng,dg,Int.natAbs_mul,Int.natAbs_mul,Nat.mul_max_mul_left]; rfl
  rw [fact] at bound
  exact bound.trans (by rw [←mul_assoc]; gcongr; omega)

private theorem translation {x : ℚ} (x0:x≠0) : H (7/x)≤7*H x := by
  have a0 : x.num≠0 := fun z => x0 (by rw [←x.num_div_den,z]; simp)
  have rep : (7:ℚ)/x=(((7:ℤ)*x.den:ℤ):ℚ)/x.num := by
    conv_lhs => rw [←x.num_div_den]
    push_cast; field_simp
  obtain ⟨g,g0,ng,dg⟩ := SepticHeight.reduced_scale a0 rep
  have gl : 1≤g.natAbs := Int.natAbs_pos.mpr g0
  have e : max (7*(x.den:ℤ)).natAbs x.num.natAbs=g.natAbs*H (7/x) := by
    rw [ng,dg,Int.natAbs_mul,Int.natAbs_mul,Nat.mul_max_mul_left]; rfl
  have le := Nat.le_mul_of_pos_left (H (7/x)) gl
  rw [←e,Int.natAbs_mul] at le
  exact le.trans (max_le (Nat.mul_le_mul_left 7 (le_max_right ..))
    ((le_max_left ..).trans (Nat.le_mul_of_pos_left _ (by decide : 0<7))))

private def qform (a b:ℕ) := a*b*(4*a^2+21*a*b+28*b^2)

private theorem terminal : ∀ a b : Fin 22, 0<a.val → 0<b.val →
    (qform a.val b.val).sqrt^2≠qform a.val b.val := by decide +kernel

private theorem normalized_no_points
    (half : ∀ x y:ℚ, x≠0 → y^2=F x → ∃ u v:ℚ, u≠0 ∧ v^2=F u ∧
      (x*F u=(u^2-7)^2 ∨ (7/x)*F u=(u^2-7)^2))
    (x y:ℚ) (x0 : x≠0) : y^2≠F x := by
  intro eq
  classical
  let P := fun n:ℕ => ∃ x y:ℚ, x≠0 ∧ y^2=F x ∧ H x=n
  have someP : ∃ n, P n := ⟨_,x,y,x0,eq,rfl⟩
  obtain ⟨s,t,s0,st,h⟩ := Nat.find_spec someP
  obtain ⟨u,v,u0,uv,d⟩ := half s t s0 st
  have min := Nat.find_min' someP (show P (H u) from ⟨_,_,u0,uv,rfl⟩)
  rw [←h] at min
  have g : H u^4≤9604*H u := by
    rcases d with d|d
    · exact (growth u0 uv d).trans (Nat.mul_le_mul (by decide) min)
    · have t := (growth u0 uv d).trans (Nat.mul_le_mul_left _ (translation s0))
      rw [←mul_assoc] at t
      exact t.trans (Nat.mul_le_mul_left _ min)
  have cap : H u<22 := by
    by_contra! hl
    have h3 := Nat.pow_le_pow_left hl 3
    nlinarith only [g,Nat.mul_le_mul_right (H u) h3,hl]
  let a := u.num.natAbs
  let b := u.den
  have ap := Rat.num_pos.mpr (positive u0 uv)
  have av : (a:ℤ)=u.num := by dsimp [a]; rw [Int.natCast_natAbs,abs_of_pos ap]
  have base : u=(a:ℚ)/b := by rw [←u.num_div_den]; congr 1; exact_mod_cast av.symm
  have b0 : (b:ℚ)≠0 := by exact_mod_cast u.den_ne_zero
  have sq : IsSquare ((qform a b:ℕ):ℚ) := by
    refine ⟨v*b^2,?_⟩
    dsimp [F] at uv
    rw [base] at uv
    field_simp [b0] at uv
    dsimp [qform]; push_cast
    linear_combination -(b:ℚ)*uv
  obtain ⟨w,hw⟩ := Rat.isSquare_natCast_iff.mp sq
  have hsq : (qform a b).sqrt^2=qform a b := by rw [hw,Nat.sqrt_eq,pow_two]
  exact terminal ⟨a,(le_max_left ..).trans_lt cap⟩ ⟨b,(le_max_right ..).trans_lt cap⟩
    (Int.natAbs_pos.mpr ap.ne') u.den_pos hsq

/-- A twisted halving for every nonzero rational point on E49 forces the
point (0,0) to exhaust the affine rational locus. -/
theorem no_nonzero_E49_of_twisted_halving
    (half : ∀ x y:ℚ, x≠0 → y^2=x*(x^2+21*x+112) → ∃ u v:ℚ,
      u≠0 ∧ v^2=u*(u^2+21*u+112) ∧
      (x*(4*(u*(u^2+21*u+112)))=(u^2-112)^2 ∨
        (112/x)*(4*(u*(u^2+21*u+112)))=(u^2-112)^2))
    (x y:ℚ) (x0:x≠0) : y^2≠x*(x^2+21*x+112) := by
  intro eq
  apply normalized_no_points _ (x/4) (y/4) (div_ne_zero x0 (by decide))
    (by dsimp [F]; linear_combination (1/16:ℚ)*eq)
  intro a b a0 ab
  dsimp [F] at ab
  obtain ⟨u,v,u0,uv,d⟩ := half (4*a) (4*b) (mul_ne_zero (by decide) a0)
    (by linear_combination 16*ab)
  refine ⟨u/4,v/4,div_ne_zero u0 (by decide),by dsimp [F]; linear_combination (1/16:ℚ)*uv,?_⟩
  rcases d with dd|dd
  · exact Or.inl (by dsimp [F]; linear_combination (1/256:ℚ)*dd)
  · right
    dsimp [F]
    field_simp [a0] at dd ⊢
    linear_combination dd

end BealLayers.EllipticFortyNine

/-! The rational Klein quartic and Fermat's seventh exponent, following
Noam D. Elkies, *The Klein Quartic in Number Theory*, §§2.1 and 3.1–3.2,
in *The Eightfold Way*, MSRI Publications 35 (1999), pp. 67–75.
The elliptic descent and the finite height certificate are included. -/

namespace BealLayers.SepticKlein

theorem klein_elliptic_points (X Y : ℚ) (pt : Y^2=X*(X^2+21*X+112)) : X=0 ∧ Y=0 := by
  by_cases h : X=0
  · simp [h] at pt; exact ⟨h,pt⟩
  · exact False.elim (BealLayers.EllipticFortyNine.no_nonzero_E49_of_twisted_halving
      klein_twisted_halving X Y h pt)

theorem klein_quartic_rational_points {x y z:ℚ} (p : x^3*y+y^3*z+z^3*x=0) :
    (x=0 ∧ y=0) ∨ (y=0 ∧ z=0) ∨ (z=0 ∧ x=0) := by
  by_cases xn : x=0
  · rw [xn] at p
    rcases (by simpa using p : y=0 ∨ z=0) with yz|zz
    · exact Or.inl ⟨xn,yz⟩
    · exact Or.inr (Or.inr ⟨zz,xn⟩)
  by_cases yn : y=0
  · rw [yn] at p
    have zz : z=0 := by simpa [xn] using p
    exact Or.inr (Or.inl ⟨yn,zz⟩)
  have zn : z≠0 := by intro zz; simp [zz,xn,yn] at p
  obtain ⟨X,Y,n,h⟩ := klein_elliptic_cover (mul_ne_zero (mul_ne_zero xn yn) zn) p
  exact False.elim (n (klein_elliptic_points X Y h).1)

theorem fermat_seven_signed {a b c:ℚ} (an:a≠0) (bn:b≠0) (cn:c≠0) : a^7+b^7≠c^7 := by
  intro h
  have e : (a^3*(-c))^3*(b^3*a)+(b^3*a)^3*((-c)^3*b)+((-c)^3*b)^3*(a^3*(-c))=0 := by
    linear_combination -a^3*b^3*c^3*h
  rcases klein_quartic_rational_points e with hh|hh|hh <;> simp [an,bn,cn] at hh

theorem fermat_last_theorem_seven : FermatLastTheoremFor 7 := by
  intro a b c an bn cn h
  exact fermat_seven_signed (a:=(a:ℚ)) (b:=(b:ℚ)) (c:=(c:ℚ))
    (by exact_mod_cast an) (by exact_mod_cast bn) (by exact_mod_cast cn) (by exact_mod_cast h)

end BealLayers.SepticKlein

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by exact BealLayers.SepticKlein.fermat_last_theorem_seven
