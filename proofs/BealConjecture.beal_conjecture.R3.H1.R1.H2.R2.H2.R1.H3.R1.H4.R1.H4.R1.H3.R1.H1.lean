import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

namespace BealLayers.QuinticCubes

abbrev E := QuadraticAlgebra ℤ (-1) (-1)

theorem eis_norm (z : E) : z.norm=z.re^2-z.re*z.im+z.im^2 := by
  rw [QuadraticAlgebra.norm_def]; ring

theorem eis_norm_nonneg (z : E) : 0≤z.norm := by
  rw [eis_norm]; nlinarith [sq_nonneg (z.re-z.im),sq_nonneg z.re,sq_nonneg z.im]

theorem eis_norm_pos {z : E} (hz : z≠0) : 0<z.norm := by
  apply lt_of_le_of_ne (eis_norm_nonneg _)
  intro e
  rw [eis_norm] at e
  apply hz
  ext <;> simp <;> nlinarith [sq_nonneg (z.re-z.im),sq_nonneg z.re,sq_nonneg z.im]

private def normNat (z : E) := z.norm.natAbs
private theorem normNat_cast (z : E) : (normNat z:ℤ)=z.norm :=
  Int.natAbs_of_nonneg (eis_norm_nonneg _)
private theorem normNat_mul (x y : E) : normNat (x*y)=normNat x*normNat y := by
  simp [normNat,map_mul,Int.natAbs_mul]

private def quo (x y : E) : E :=
  ⟨round (((x*star y).re:ℚ)/y.norm),round (((x*star y).im:ℚ)/y.norm)⟩
private def rem (x y : E) := x-y*quo x y

private theorem round_bound (a b : ℤ) (hb : 0<b) :
    4*(a-b*round ((a:ℚ)/b))^2 ≤ b^2 := by
  let q := round ((a:ℚ)/b)
  have pos : (0:ℚ)<b := by exact_mod_cast hb
  obtain ⟨lo,hi⟩ := abs_le.mp (abs_sub_round ((a:ℚ)/b))
  have hh := (div_le_iff₀ pos).mp (show (a:ℚ)/b ≤ q+1/2 by dsimp [q]; linarith)
  have hl := (le_div_iff₀ pos).mp (show (q:ℚ)-1/2 ≤ a/b by dsimp [q]; linarith)
  have sq := mul_nonneg (show (0:ℚ)≤b+2*(a-b*q) by linarith)
    (show (0:ℚ)≤b-2*(a-b*q) by linarith)
  change 4*(a-b*q)^2≤b^2
  exact_mod_cast (show (4:ℚ)*((a:ℚ)-b*q)^2≤b^2 by nlinarith)

private theorem rem_small (x y : E) (hy : y≠0) : normNat (rem x y)<normNat y := by
  have yp := eis_norm_pos hy
  let z := x*star y
  let r := z.re-y.norm*(quo x y).re
  let s := z.im-y.norm*(quo x y).im
  have rr : 4*r^2≤y.norm^2 := round_bound z.re y.norm yp
  have ss : 4*s^2≤y.norm^2 := round_bound z.im y.norm yp
  have rp : rem x y*star y=z-algebraMap ℤ E y.norm*quo x y := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    dsimp only [rem,z]; ring
  have np : (rem x y).norm*y.norm=r^2-r*s+s^2 := by
    rw [← QuadraticAlgebra.norm_star y, ←map_mul,rp,eis_norm]
    dsimp only [r,s]
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_eq]
  have strict : (rem x y).norm<y.norm := by
    by_contra! h
    have mul := mul_le_mul_of_nonneg_right h yp.le
    nlinarith [sq_nonneg (r+s),sq_pos_of_pos yp]
  exact_mod_cast (show (normNat (rem x y):ℤ)<normNat y by simpa [normNat_cast] using strict)

instance eisEuclideanDomain : EuclideanDomain E :=
  { (inferInstance : CommRing E), (inferInstance : Nontrivial E) with
    quotient := quo
    remainder := rem
    quotient_zero := by intro a; ext <;> simp [quo]
    quotient_mul_add_remainder_eq := by intro a b; dsimp [rem]; ring
    r := fun x y => normNat x < normNat y
    r_wellFounded := (measure normNat).wf
    remainder_lt := rem_small
    mul_left_not_lt := by
      intro x y hy
      change ¬ normNat (x*y)<normNat x
      rw [normNat_mul]
      apply not_lt_of_ge (Nat.le_mul_of_pos_right _ ?_)
      have h := eis_norm_pos hy
      exact_mod_cast (show (0:ℤ)<normNat y by rwa [normNat_cast]) }

theorem eis_unit_six (u : Eˣ) : (u:E)^6=1 := by
  let z : E := u
  have hn : IsUnit z.norm := u.isUnit.map QuadraticAlgebra.norm
  have e : z.norm=1 := by
    rcases Int.isUnit_iff.mp hn with h | h
    · exact h
    · have := eis_norm_nonneg z; omega
  have nn := eis_norm z
  have bz : -1≤z.im ∧ z.im≤1 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg (2*z.re-z.im)]
  have ar : -1≤z.re ∧ z.re≤1 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg (2*z.im-z.re)]
  change z^6=1
  generalize hz : z=zz at *
  obtain ⟨r,i⟩ := zz
  change (-1 ≤ i ∧ i ≤ 1) at bz
  change (-1 ≤ r ∧ r ≤ 1) at ar
  change _=r^2-r*i+i^2 at nn
  rw [e] at nn
  obtain ⟨r0,r1⟩ := ar
  obtain ⟨i0,i1⟩ := bz
  interval_cases r <;> interval_cases i <;> first | decide | norm_num at nn

theorem eis_fifth_root {A B : E} (cop : IsRelPrime A B) {v : E} (eq : A*B=v^5) :
    ∃ w : E, A=w^5 := by
  letI := UniqueFactorizationMonoid.toGCDMonoid E
  obtain ⟨w,e,he⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cop) eq
  refine ⟨w*(e:E)^5,?_⟩
  have six := eis_unit_six e
  have p25 : (e:E)^25=e := by
    rw [show (25:ℕ)=6*4+1 by decide,pow_succ,pow_mul,six,one_pow,one_mul]
  rw [mul_pow,←pow_mul,show (5*5:ℕ)=25 by decide,p25]
  exact he.symm

end BealLayers.QuinticCubes


namespace BealLayers.QuinticCubes

def quad (a d : ℕ) := 3*a^2+3*a*d+d^2

private theorem split_coprime {U V b : ℕ} (h : U.Coprime V) (eq : U*V=b^5) :
    ∃ u v : ℕ, U=u^5 ∧ V=v^5 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h.gcd_eq_one) eq
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h.symm.gcd_eq_one)
    ((mul_comm ..).trans eq)
  exact ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (5:ℕ)≠0)).mp (by rw [mul_pow,←hu,←hv,eq])⟩

theorem split_cube_fifth {a b c : ℕ} (hb : 0<b) (hac : a.Coprime c) (eqn : a^3+b^5=c^3) :
    ∃ d u v : ℕ, 0<d ∧ 0<u ∧ 0<v ∧ c=a+d ∧ a.Coprime d ∧ u.Coprime v ∧
     ((¬3∣d ∧ d=u^5 ∧ quad a d=v^5 ∧ d.Coprime (quad a d) ∧ b=u*v) ∨
      (3∣d ∧ d=81*u^5 ∧ quad a d=3*v^5 ∧ ¬3∣v ∧ b=3*u*v)) := by
  have lt : a<c := by
    by_contra! he
    have le := Nat.pow_le_pow_left he 3
    have bp : 0<b^5 := by positivity
    omega
  let d := c-a
  have hd : 0<d := Nat.sub_pos_of_lt lt
  have ca : c=a+d := by dsimp [d]; omega
  have ad : a.Coprime d := by
    by_contra h
    obtain ⟨p,hp,pa,pd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,pa,ca ▸ dvd_add pa pd⟩) hac
  have Fpos : 0<quad a d := by dsimp [quad]; positivity
  have hfac : d*quad a d=b^5 := by dsimp [quad]; rw [ca] at eqn; nlinarith
  by_cases h : 3∣d
  · obtain ⟨j,hj⟩ := h
    let F := a^2+3*a*j+3*j^2
    have F3 : quad a d=3*F := by dsimp [F,quad]; rw [hj]; ring
    have no3a : ¬3∣a := fun e =>
      (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) e ⟨j,hj⟩) ad
    have no3F : ¬3∣F := by
      intro Fd
      have rem : 3∣3*a*j+3*j^2 := ⟨a*j+j^2,by ring⟩
      exact no3a (Nat.prime_three.dvd_of_dvd_pow
        ((Nat.dvd_add_left rem).mp (by simpa [F,add_assoc] using Fd)))
    have df : (3*d).Coprime F := by
      by_contra! n
      obtain ⟨p,hp,pd,pf⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
      rcases hp.dvd_mul.mp pd with p3 | pd
      · exact no3F (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp p3) ▸ pf)
      rw [hj] at pd
      rcases hp.dvd_mul.mp pd with p3 | pj
      · exact no3F (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp p3) ▸ pf)
      have rem : p ∣ 3*a*j+3*j^2 :=
        dvd_add (dvd_mul_of_dvd_right pj _) (dvd_mul_of_dvd_right (dvd_pow pj (by decide)) _)
      have pa := hp.dvd_of_dvd_pow ((Nat.dvd_add_left rem).mp (by simpa [F,add_assoc] using pf))
      exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt pa (hj ▸ dvd_mul_of_dvd_right pj _)) ad
    have fac : (3*d)*F=b^5 := by rw [F3] at hfac; nlinarith only [hfac]
    obtain ⟨U,v,hU,hv,bv⟩ := split_coprime df fac
    have dU : 3 ∣ U := Nat.prime_three.dvd_of_dvd_pow
      (show 3 ∣ U^5 by rw [←hU]; exact dvd_mul_right _ _)
    obtain ⟨u,hu⟩ := dU
    rw [hu] at hU bv
    have dval : d=81*u^5 := by nlinarith only [hU]
    have uv : u.Coprime v := by
      by_contra hh
      obtain ⟨p,hp,pu,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      exact ((Nat.Prime.not_coprime_iff_dvd).mpr ⟨p,hp,
          hU ▸ dvd_pow (dvd_mul_of_dvd_right pu 3) (by decide),
          hv ▸ dvd_pow pv (by decide)⟩) df
    exact ⟨d,u,v,hd,Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
      ca,ad,uv,Or.inr ⟨⟨j,hj⟩,dval,F3.trans (by rw [hv]),fun e => no3F (hv ▸ dvd_pow e (by decide)),bv⟩⟩
  · have df : d.Coprime (quad a d) := by
      by_contra n
      obtain ⟨p,hp,pd,pf⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
      have rem : p∣3*a*d+d^2 := dvd_add (dvd_mul_of_dvd_right pd _) (dvd_pow pd (by decide))
      have pa := (Nat.dvd_add_left rem).mp (by simpa [quad,add_assoc] using pf)
      rcases hp.dvd_mul.mp pa with p3|pa
      · exact h (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp p3) ▸ pd)
      · exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow pa) pd) ad
    obtain ⟨u,v,hu,hv,bv⟩ := split_coprime df hfac
    have uv : u.Coprime v := by
      by_contra n
      obtain ⟨p,hp,pu,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hu ▸ dvd_pow pu (by decide),hv ▸ dvd_pow pv (by decide)⟩) df
    exact ⟨d,u,v,hd,Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
      ca,ad,uv,Or.inl ⟨h,hu,hv,df,bv⟩⟩

end BealLayers.QuinticCubes


namespace BealLayers.QuinticCubes

def tr (z : E) : ℤ := 2*z.re-z.im

theorem trace_power_five (z : E) :
    tr (z^5)=(tr z)^5-5*(tr z)^3*z.norm+5*(tr z)*z.norm^2 := by
  simp only [tr,eis_norm,pow_succ,pow_zero,one_mul,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]
  ring

/-- The symmetric quotient of the Fermat quintic and its cubic twist. -/
theorem rational_quintic_quotient {t v u q : ℚ} (hu : u≠0) (hq : q≠0)
    (e : t^5-5*t^3*v+5*t*v^2=q*u^5) :
    t≠0 ∧ 5*((2*v-t^2)/t^2)^2=1+4*q*(u/t)^5 := by
  have tn : t≠0 := by rintro rfl; simp_all
  refine ⟨tn,?_⟩
  field_simp [tn]
  linear_combination 4*e

/-- Five-fold contact with a quadratic graph on y²=5+20q x⁵ forces qx⁵=1. -/
theorem quintic_five_contact {x q a b c : ℚ} (qx : q≠0) (xn : x≠0)
    (h4 : a^2=100*q*x) (h3 : 2*a*b= -200*q*x^2)
    (h2 : b^2+2*a*c=200*q*x^3) (h0 : c^2=5+20*q*x^5) : q*x^5=1 := by
  have an : a≠0 := by rintro rfl; simp_all
  have ba : b= -a*x := by
    apply mul_left_cancel₀ an
    linear_combination (1/2)*h3+x*h4
  rw [ba] at h2
  have ca : 2*c=a*x^2 := by
    apply mul_left_cancel₀ an
    linear_combination h2-2*x^2*h4
  have final := congrArg (fun y : ℚ => y^2) ca
  linear_combination -(1/20)*final+(1/5)*h0-(x^4/20)*h4

def eisen (a d : ℕ) : E := ⟨-(a:ℤ),-(2*(a:ℤ)+d)⟩

theorem eins (a d : ℕ) :
    eisen a d+star (eisen a d)=(d:E) ∧ (eisen a d).norm=(quad a d:ℕ) ∧
      tr (eisen a d)=(d:ℤ) := by
  constructor
  · ext <;> simp [eisen,QuadraticAlgebra.re_add,QuadraticAlgebra.re_star] <;> ring
  · constructor
    · simp [eis_norm,eisen,quad]; ring
    · simp [tr,eisen]

theorem unramified_quintic_trace {a d u v : ℕ} (cop : d.Coprime (quad a d))
    (hd : d=u^5) (hf : quad a d=v^5) :
    ∃ z : E, z^5=eisen a d ∧ z.norm=(v:ℤ) ∧ tr (z^5)=(u:ℤ)^5 := by
  obtain ⟨st,norm,trace⟩ := eins a d
  let A := eisen a d
  have eq : A*star A=(v:E)^5 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    dsimp only [A]
    rw [norm,hf]
    push_cast
    rfl
  have hcop : IsRelPrime A (star A) := by
    intro g g1 g2
    have den : g∣(d:E) := st ▸ dvd_add g1 g2
    have num : g∣(quad a d:E) := by
      rw [hf]; push_cast
      exact eq ▸ dvd_mul_of_dvd_left g1 (star A)
    exact (cop.cast (R:=E)).isUnit_of_dvd' den num
  obtain ⟨z,he⟩ := eis_fifth_root hcop eq
  have hn := congrArg QuadraticAlgebra.norm he
  have zn : z.norm=(v:ℤ) := by
    dsimp only [A] at hn
    rw [norm,hf,map_pow,Nat.cast_pow] at hn
    exact (show Odd 5 by decide : Odd 5).pow_injective hn.symm
  refine ⟨z,he.symm,zn,?_⟩
  rw [←he]
  exact trace.trans (by rw [hd,Nat.cast_pow])

theorem unramified_quintic_point {a d u v : ℕ} (ha : 0<a) (hu : 0<u)
    (cop : d.Coprime (quad a d)) (hd : d=u^5) (hf : quad a d=v^5) :
    ∃ x y : ℚ, x≠0 ∧ x≠1 ∧ 5*y^2=1+4*x^5 := by
  obtain ⟨z,_,nv,tv⟩ := unramified_quintic_trace cop hd hf
  let t := tr z
  have id : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5 := by
    rw [←tv,trace_power_five,nv]
  have e : (t:ℚ)^5-5*(t:ℚ)^3*v+5*(t:ℚ)*v^2=1*(u:ℚ)^5 := by
    rw [one_mul]; exact_mod_cast id
  have hp : (u:ℚ)≠0 := by exact_mod_cast hu.ne'
  obtain ⟨tn,p⟩ := rational_quintic_quotient hp one_ne_zero e
  refine ⟨(u:ℚ)/t,(2*(v:ℚ)-(t:ℚ)^2)/(t:ℚ)^2,div_ne_zero hp tn,?_,by simpa using p⟩
  intro h1
  have he := (div_eq_one_iff_eq tn).mp h1
  have tv : (t:ℤ)=(u:ℤ) := by exact_mod_cast he.symm
  rw [tv] at id
  have vp : 0<v := by
    by_contra! zo
    have ho : v=0 := by omega
    rw [ho] at hf
    simp [quad] at hf
    nlinarith [Nat.pow_pos ha (n:=2)]
  have relation : (5:ℤ)*u*v*(v-(u:ℤ)^2)=0 := by linear_combination id
  have vi : (v:ℤ)=(u:ℤ)^2 := sub_eq_zero.mp ((mul_eq_zero.mp relation).resolve_left (by positivity))
  have v_eq : v=u^2 := by exact_mod_cast vi
  rw [v_eq,←pow_mul] at hf
  dsimp [quad] at hf
  rw [hd] at hf
  nlinarith [Nat.pow_pos ha (n:=2)]

end BealLayers.QuinticCubes


namespace BealLayers.QuinticCubes

/-- The ramified cubic difference lifts to a point on the cubic twist of
the Fermat quintic over the Eisenstein integers. The factors are proven
coprime using both their product and their squared difference. -/
theorem ramified_quintic_trace_root {a d u v:ℕ} (uv:u.Coprime v) (v3:¬3∣v)
    (hd:d=81*u^5) (hf:quad a d=3*v^5) :
    ∃ W:E, W.norm=3*(v:ℤ) ∧ tr (W^5)=3*(3*(u:ℤ))^5 := by
  let j := 27*u^5
  have dj : d=3*j := by dsimp [j]; omega
  let γ : E := ⟨-(a:ℤ)-2*(j:ℤ),-(j:ℤ)⟩
  let lam : E := ⟨1,2⟩
  have hγ : γ.norm=(v:ℤ)^5 := by
    dsimp [quad] at hf
    rw [dj] at hf
    have h : 3*(a:ℤ)^2+3*a*(3*(j:ℤ))+(3*(j:ℤ))^2=3*(v:ℤ)^5 := by exact_mod_cast hf
    rw [eis_norm]; dsimp [γ]
    linarith only [h]
  have fac : γ*star γ=(v:E)^5 := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,hγ,map_pow,map_natCast]
  have diff : (γ-star γ)^2= -(3*(j:ℕ)^2:E) := by
    ext <;> simp [γ,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.star_mk,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,
      show (3:E).re=3 by decide,show (3:E).im=0 by decide] <;> ring
  have jv : j.Coprime v := (Nat.prime_three.coprime_iff_not_dvd.mpr v3).pow_left 3 |>.mul_left (uv.pow_left 5)
  have numcop : (3*j^2).Coprime (v^5) :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr v3).mul_left (jv.pow_left 2)).pow_right 5
  have cop : IsRelPrime γ (star γ) := by
    intro h hγh hsh
    have dv : h∣(v:E)^5 := fac ▸ dvd_mul_of_dvd_left hγh _
    have dd := dvd_pow (dvd_sub hγh hsh) (by decide : (2:ℕ)≠0)
    rw [diff,dvd_neg] at dd
    have ci : IsCoprime (3*(j:E)^2) ((v:E)^5) := by exact_mod_cast numcop.cast (R:=E)
    exact ci.isRelPrime dd dv
  obtain ⟨β,hβ⟩ := eis_fifth_root cop fac
  have hβn : β.norm=(v:ℤ) := by
    rw [hβ,map_pow] at hγ
    exact (by decide : Odd 5).pow_injective hγ
  have hlam : lam.norm=3 := by rw [eis_norm]; decide
  have lam5 : lam^5=9*lam := by decide
  refine ⟨lam*β,by rw [map_mul,hlam,hβn],?_⟩
  rw [mul_pow,←hβ,lam5]
  simp [tr,γ,lam,j,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    show (9:E).re=9 by decide,show (9:E).im=0 by decide]; ring

/-- Every positive ramified candidate for the quintic gap gives a
nonzero rational point on 5Y²=1+12X⁵. -/
theorem ramified_quintic_symmetric_curve {a d u v:ℕ} (hu:0<u) (uv:u.Coprime v)
    (v3:¬3∣v) (hd:d=81*u^5) (hf:quad a d=3*v^5) :
    ∃ x y:ℚ, x≠0 ∧ 5*y^2=1+12*x^5 := by
  obtain ⟨W,wn,wt⟩ := ramified_quintic_trace_root uv v3 hd hf
  rw [trace_power_five,wn] at wt
  have lift : (tr W:ℚ)^5-5*(tr W:ℚ)^3*(3*(v:ℚ))+5*(tr W:ℚ)*(3*(v:ℚ))^2
      =3*(3*(u:ℚ))^5 := by exact_mod_cast wt
  obtain ⟨nz,eq⟩ := rational_quintic_quotient (u:=3*(u:ℚ)) (q:=3) (by positivity) (by norm_num) lift
  exact ⟨3*(u:ℚ)/tr W,(2*(3*(v:ℚ))-(tr W:ℚ)^2)/(tr W:ℚ)^2,
    div_ne_zero (by positivity) nz,by norm_num at eq ⊢; exact eq⟩

end BealLayers.QuinticCubes


namespace BealLayers.QuinticCubes

private theorem ramified_trace_ne_unit_five {A T V:ℤ}
    (h:T^5-5*T^3*V+5*T*V^2=3*A^5) : 5∣A := by
  have h25 := congrArg (fun z:ℤ => (z:ZMod 25)) h
  push_cast at h25
  have u5 : ∀ u:ZMod 25, u^5=0 ∨ u^5=1 ∨ u^5=7 ∨ u^5=18 ∨ u^5=24 := by decide
  rcases u5 A with hu|hu|hu|hu|hu
  · have h0 := (by decide : ∀ a:ZMod 25, a^5=0 → 5*a=0) _ hu
    have h25d : (25:ℤ)∣5*A := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact h0)
    omega
  all_goals
    rw [hu] at h25
    exact False.elim ((by decide : ∀ t v:ZMod 25, t^5-5*t^3*v+5*t*v^2≠_) _ _ h25)

/-- In the ramified cubic/quintic cover, five divides the normalized gap
root. This is the mod-25 obstruction on its Eisenstein trace quotient. -/
theorem ramified_quintic_five_dvd {a d u v:ℕ} (uv:u.Coprime v)
    (v3:¬3∣v) (hd:d=81*u^5) (hf:quad a d=3*v^5) : 5∣u := by
  obtain ⟨W,_,ht⟩ := ramified_quintic_trace_root uv v3 hd hf
  rw [trace_power_five] at ht
  have z := ramified_trace_ne_unit_five ht
  have n : (5:ℕ)∣3*u := by exact_mod_cast z
  exact (Nat.prime_five.dvd_mul.mp n).resolve_left (by decide)

private theorem normInt_dvd {q:ℕ} {z:ℤ} : q∣z.natAbs ↔ (q:ℤ)∣z := by
  simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a:=(q:ℤ)) (b:=z))

private theorem ramified_trace_split {u v:ℕ} {θ:ℤ} (uv:u.Coprime v) (v3:¬3∣v)
    (u5:5∣u) (he:θ*(9*θ^4-15*θ^2*(v:ℤ)+5*(v:ℤ)^2)=27*(u:ℤ)^5) :
    ∃ A B:ℕ, A.Coprime B ∧ θ.natAbs=16875*A^5 ∧ u=5*A*B ∧
      (9*θ^4-15*θ^2*(v:ℤ)+5*(v:ℤ)^2).natAbs=5*B^5 ∧ ¬3∣B ∧ ¬5∣B := by
  let K := 9*θ^4-15*θ^2*(v:ℤ)+5*(v:ℤ)^2
  have hef : θ*K=27*(u:ℤ)^5 := he
  have hp : θ.natAbs*K.natAbs=27*u^5 := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
      show (27:ℤ).natAbs=27 by decide] using congrArg Int.natAbs hef
  have cv : θ.natAbs.Coprime v := by
    apply Nat.coprime_of_dvd
    intro q hq hθ hv
    have h := hq.dvd_mul.mp (hp ▸ dvd_mul_of_dvd_left hθ K.natAbs)
    rcases h with h3|hu
    · have h3' := hq.dvd_of_dvd_pow (show q∣3^3 from h3)
      exact v3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3' ▸ hv)
    · exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt (hq.dvd_of_dvd_pow hu) hv) uv
  have v5 : ¬5∣v := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5) u5 h) uv
  have t5 : (5:ℤ)∣θ := by
    obtain ⟨g,hg⟩ := u5
    have hz := congrArg (fun n:ℤ => (n:ZMod 5)) he
    rw [hg] at hz; push_cast at hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact (by decide : ∀ θ v:ZMod 5, θ*(9*θ^4-15*θ^2*v+5*v^2)=0 → θ=0) _ (v:ZMod 5)
      (by simpa only [show (5:ZMod 5)=0 by decide,zero_mul,zero_pow (by decide : (5:ℕ)≠0),mul_zero] using hz)
  obtain ⟨t,ht⟩ := t5
  let H := 1125*t^4-75*t^2*(v:ℤ)+(v:ℤ)^2
  have K5 : K=5*H := by dsimp [K,H]; rw [ht]; ring
  have hH5 : ¬5∣H.natAbs := by
    intro hn
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (normInt_dvd.mp hn)
    have hv : (v:ZMod 5)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp v5
    dsimp [H] at hz; push_cast at hz
    exact (by decide : ∀ t v:ZMod 5, v≠0 → 1125*t^4-75*t^2*v+v^2≠0) _ _ hv hz
  have hH3 : ¬3∣H.natAbs := by
    intro hn
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (normInt_dvd.mp hn)
    have hv : (v:ZMod 3)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp v3
    dsimp [H] at hz; push_cast at hz
    exact (by decide : ∀ t v:ZMod 3, v≠0 → 1125*t^4-75*t^2*v+v^2≠0) _ _ hv hz
  have cp : θ.natAbs.Coprime H.natAbs := by
    apply Nat.coprime_of_dvd
    intro q hq hθ hh
    have nq5 : q≠5 := by rintro rfl; exact hH5 hh
    have zK : (q:ℤ)∣K := K5 ▸ dvd_mul_of_dvd_right (normInt_dvd.mp hh) 5
    have zθ := normInt_dvd.mp hθ
    have d1 : (q:ℤ)∣9*θ^4-15*θ^2*v :=
      dvd_sub (dvd_mul_of_dvd_right (dvd_pow zθ (by decide)) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow zθ (by decide)) _) _)
    have qv : (q:ℤ) ∣ 5*(v:ℤ)^2 := (dvd_add_right d1).mp zK
    have qvn : q∣5*v^2 := by exact_mod_cast qv
    have hqv := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp qvn).resolve_left (fun h =>
      nq5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h)))
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hθ hqv) cv
  obtain ⟨U,hU⟩ := u5
  have hnK : K.natAbs=5*H.natAbs := by rw [K5,Int.natAbs_mul]; rfl
  rw [hnK,hU] at hp
  have hfac : θ.natAbs*H.natAbs=16875*U^5 := by nlinarith only [hp]
  have cc : (16875:ℕ).Coprime H.natAbs :=
    ((Nat.prime_three.coprime_iff_not_dvd.mpr hH3).pow_left 3).mul_left
      ((Nat.prime_five.coprime_iff_not_dvd.mpr hH5).pow_left 4)
  have dd : 16875∣θ.natAbs := cc.dvd_of_dvd_mul_right (hfac ▸ dvd_mul_right _ _)
  obtain ⟨a,ha⟩ := dd
  have cc' := cp.coprime_dvd_left (ha ▸ dvd_mul_left a 16875)
  have pure : a*H.natAbs=U^5 := by rw [ha] at hfac; nlinarith only [hfac]
  obtain ⟨A,hA⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cc'.gcd_eq_one) pure
  obtain ⟨B,hB⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cc'.symm.gcd_eq_one)
    ((mul_comm ..).trans pure)
  have ab : U=A*B := (Nat.pow_left_inj (by decide : (5:ℕ)≠0)).mp (by rw [mul_pow,←hA,←hB,pure])
  have cAB : A.Coprime B := by
    rwa [hA,hB,Nat.coprime_pow_left_iff (by decide : 0<5),Nat.coprime_pow_right_iff (by decide : 0<5)] at cc'
  exact ⟨A,B,cAB,by rw [ha,hA],by rw [hU,ab]; ring,hnK.trans (by rw [hB]),
    fun h => hH3 (hB ▸ dvd_pow h (by decide)), fun h => hH5 (hB ▸ dvd_pow h (by decide))⟩

/-- Exact coprime factorization of the ramified trace. The normalized
gap root is 5AB, and the trace and its cofactor have disjoint remaining
prime support. The power of five in the trace is forced modulo 25. -/
theorem ramified_quintic_trace_descent {a d u v:ℕ} (uv:u.Coprime v)
    (v3:¬3∣v) (hd:d=81*u^5) (hf:quad a d=3*v^5) :
    ∃ A B:ℕ, A.Coprime B ∧ u=5*A*B ∧ ¬3∣B ∧ ¬5∣B ∧
      let M := (16875*(A:ℤ)^5)
      (9*M^4-15*M^2*(v:ℤ)+5*(v:ℤ)^2).natAbs=5*B^5 := by
  obtain ⟨W,wn,wt⟩ := ramified_quintic_trace_root uv v3 hd hf
  rw [trace_power_five,wn] at wt
  have ht : (3:ℤ)∣tr W := by
    have h := congrArg (fun t:ℤ => (t:ZMod 3)) wt
    push_cast at h
    rw [show (3:ZMod 3)=0 by decide] at h
    simp only [zero_mul,mul_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,add_zero] at h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact (by decide : ∀ z:ZMod 3, z^5=0 → z=0) _ h
  obtain ⟨θ,hθ⟩ := ht
  rw [hθ] at wt
  have eq : θ*(9*θ^4-15*θ^2*(v:ℤ)+5*(v:ℤ)^2)=27*(u:ℤ)^5 := by linarith only [wt]
  obtain ⟨A,B,AB,th,ue,co,b3,b5⟩ := ramified_trace_split uv v3
    (ramified_quintic_five_dvd uv v3 hd hf) eq
  have absθ : |θ|=16875*(A:ℤ)^5 := by
    simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
      using congrArg (fun n:ℕ => (n:ℤ)) th
  refine ⟨A,B,AB,ue,b3,b5,?_⟩
  dsimp only
  rw [←absθ,Even.pow_abs (by decide : Even 4),sq_abs]
  exact co

end BealLayers.QuinticCubes


namespace BealLayers.QuinticCubes

private theorem split_trace_mod31 (z:E) :
    ((tr (z^5):ℤ):ZMod 31)=
      ((z.re:ZMod 31)+5*z.im)^5+((z.re:ZMod 31)+25*z.im)^5 := by
  rw [trace_power_five,eis_norm,tr]
  push_cast
  exact (by decide : ∀ x y:ZMod 31,
    (2*x-y)^5-5*(2*x-y)^3*(x^2-x*y+y^2)+5*(2*x-y)*(x^2-x*y+y^2)^2 =
      (x+5*y)^5+(x+25*y)^5) _ _

/-- The split prime 31 forces a further fifth power in every ramified gap. -/
theorem ramified_quintic_31_dvd {a d u v:ℕ} (uv:u.Coprime v)
    (v3:¬3∣v) (hd:d=81*u^5) (hf:quad a d=3*v^5) : 31∣u := by
  obtain ⟨W,_,wt⟩ := ramified_quintic_trace_root uv v3 hd hf
  have h := split_trace_mod31 W
  rw [wt] at h
  push_cast at h
  by_contra hu
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  have un : (u:ZMod 31)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hu
  let t := 3*(u:ZMod 31)
  have tn : t≠0 := mul_ne_zero (by decide) un
  have bad := (by decide : ∀ x y:ZMod 31, x^5+y^5≠3)
    ((W.re+5*W.im:ZMod 31)/t) ((W.re+25*W.im:ZMod 31)/t)
  apply bad
  rw [div_pow,div_pow,←add_div,div_eq_iff (pow_ne_zero _ tn)]
  exact h.symm

/-- The fixed factors 3, 5 and 31 survive the factorization back to
the original quintic base. -/
theorem ramified_quintic_fixed_divisors {a b c:ℕ} (hb:0<b) (ac:a.Coprime c)
    (e:a^3+b^5=c^3) (ram:3∣c-a) :
    465∣b ∧ 81*155^5∣c-a := by
  obtain ⟨d,u,v,_,_,_,ca,_,uv,un|br⟩ := split_cube_fifth hb ac e
  · exact (un.1 (by simpa [ca] using ram)).elim
  · obtain ⟨_,hd,hf,v3,bv⟩ := br
    have h5 := ramified_quintic_five_dvd uv v3 hd hf
    have h31 := ramified_quintic_31_dvd uv v3 hd hf
    have h155 := (by decide : Nat.Coprime 5 31).mul_dvd_of_dvd_of_dvd h5 h31
    obtain ⟨n,hn⟩ := h155
    refine ⟨⟨n*v,?_⟩,⟨n^5,?_⟩⟩
    · rw [bv,hn]; ring
    · simp [ca,hd,hn,mul_pow]; ring

end BealLayers.QuinticCubes

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro a b c hb co he h
  exact BealLayers.QuinticCubes.ramified_quintic_fixed_divisors hb co he h
