import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Primitive differences of two cubes that are fifth powers. The unramified
branch carries two distinct prime divisors subject to different residue constraints. -/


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

def phi5 (U T : ℤ) := U^4+U^3*T+U^2*T^2+U*T^3+T^4

theorem third_order_of_quad_prime {a d q : ℕ} (hq : q.Prime) (qf : q∣quad a d)
    (df : d.Coprime (quad a d)) :
    3 ∣ q-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have qd : (d : ZMod q)≠0 := by
    intro h
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp h) qf) df
  have Fzero := (ZMod.natCast_eq_zero_iff _ _).mpr qf
  simp only [quad,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at Fzero
  let x : ZMod q := a
  let y : ZMod q := a+d
  have e : y^2+y*x+x^2=0 := by dsimp [x,y]; linear_combination Fzero
  have nx : x≠0 := by
    intro hz
    have e' : (d:ZMod q)^2=0 := by
      change (a:ZMod q)=0 at hz
      rw [hz] at Fzero
      simpa using Fzero
    exact pow_ne_zero _ qd e'
  have neq : y/x≠1 := by
    intro h
    have h' := (div_eq_one_iff_eq nx).mp h
    change x+(d:ZMod q)=x at h'
    exact qd (by linear_combination h')
  have pow3 : (y/x)^3=1 := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ nx),one_mul]
    linear_combination (y-x)*e
  have nratio : y/x≠0 := by intro h; rw [h] at pow3; norm_num at pow3
  have ord := orderOf_eq_prime pow3 neq
  exact ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nratio)

private theorem fifth_order {u v q : ℕ} {t : ℤ} (hq : q.Prime) (qu : ¬q∣u)
    (q5 : q≠5) (hp : (q:ℤ)∣phi5 u t) : 5∣q-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nu : (u:ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp qu
  have cast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp
  simp only [phi5,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at cast
  have nt : (t:ZMod q)≠0 := by
    intro h
    rw [h] at cast
    exact nu (by simpa using cast)
  have n5 : (5:ZMod q) ≠ 0 := by
    intro h
    exact q5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 q).mp h))
  have diff : (u:ZMod q)/(t:ZMod q)≠1 := by
    intro h
    have eq := (div_eq_one_iff_eq nt).mp h
    rw [←eq] at cast
    exact mul_ne_zero n5 (pow_ne_zero 4 nu) (by linear_combination cast)
  have pw : ((u:ZMod q)/(t:ZMod q))^5=1 := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ nt),one_mul]
    linear_combination ((u:ZMod q)-(t:ZMod q))*cast
  have ord := orderOf_eq_prime pw diff
  exact ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (div_ne_zero nu nt))

theorem trace_bounds {a d u v : ℕ} (ha : 0<a) (hu : 0<u)
    (df : d.Coprime (quad a d)) (hd : d=u^5) (hf : quad a d=v^5) :
    ∃ t : ℤ, t≠(u:ℤ) ∧ (u:ℤ)^2<v ∧ t^2≤4*v ∧
      t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5 := by
  obtain ⟨z,_,zn,tz⟩ := unramified_quintic_trace df hd hf
  let t := tr z
  have e : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5 := by rw [←tz,trace_power_five,zn]
  have lt : u^2<v := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 5
    rw [←pow_mul,show 2*5=5*2 by decide,pow_mul] at hle
    simp only [quad,hd] at hf
    have pos : 0<3*a^2 := by positivity
    omega
  have vi : (u:ℤ)^2<v := by exact_mod_cast lt
  have vp : 0<v := by omega
  have wrong : t≠(u:ℤ) := by
    intro h
    rw [h] at e
    have rel : (5:ℤ)*u*v*(v-(u:ℤ)^2)=0 := by linear_combination e
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr vi.ne') rel
  refine ⟨t,wrong,vi,?_,e⟩
  rw [←zn,eis_norm]
  dsimp [t,tr]
  nlinarith [sq_nonneg z.im]

private theorem minimum_norm {t : ℤ} {u v : ℕ} (hu : 0<u) (uv : (u:ℤ)^2<v)
    (st : t^2≤4*v) (e : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5) : 9≤v := by
  by_contra! low
  have vl : (v:ℤ)≤8 := by exact_mod_cast (by omega : v≤8)
  have ub : (u:ℤ)≤2 := by by_contra! h; nlinarith
  have ub' : u≤2 := by exact_mod_cast ub
  have th : t≤5 := by by_contra! h; nlinarith
  have tl : -5≤t := by by_contra! h; nlinarith
  interval_cases u <;> interval_cases v <;> interval_cases t <;> norm_num at *

/-- Every divisor of the quadratic fifth root supported outside the class
1 mod 15 divides the trace difference, and its square is strictly below 9v. -/
theorem sparse_divisor_bound {a d u v : ℕ} (ha : 0<a) (hu : 0<u) (uv : u.Coprime v)
    (df : d.Coprime (quad a d)) (hd : d=u^5) (hf : quad a d=v^5) :
    ∃ t : ℤ, t≠(u:ℤ) ∧ 9≤v ∧ ∀ w : ℕ, w∣v →
      (∀ q, q.Prime → q∣w → ¬15∣q-1) → (w:ℤ)∣(u:ℤ)-t ∧ w^2<9*v := by
  obtain ⟨t,ne,lt,up,e⟩ := trace_bounds ha hu df hd hf
  refine ⟨t,ne,minimum_norm hu lt up e,?_⟩
  intro w wv avoids
  have cop : IsCoprime (w:ℤ) (phi5 u t) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    rw [Int.natAbs_natCast]
    by_contra n
    obtain ⟨q,hq,qw,qp⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
    have qv := qw.trans wv
    have q3 := third_order_of_quad_prime hq (hf ▸ dvd_pow qv (by decide : 5≠0)) df
    have q5 : q≠5 := by rintro rfl; norm_num at q3
    have qU := fun h => (Nat.not_coprime_of_dvd_of_dvd hq.one_lt h qv) uv
    have pz : (q:ℤ)∣phi5 u t := Int.natAbs_dvd_natAbs.mp (by simpa using qp)
    have q5ord := fifth_order (v:=v) hq qU q5 pz
    exact avoids q hq qw ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd q3 q5ord)
  have vf : (v:ℤ)∣((u:ℤ)-t)*phi5 u t := by
    use 5*t*((v:ℤ)-t^2)
    dsimp [phi5]
    linear_combination -e
  have wz : (w:ℤ)∣(u:ℤ)-t := cop.dvd_of_dvd_mul_right ((by exact_mod_cast wv : (w:ℤ)∣v).trans vf)
  refine ⟨wz,?_⟩
  have nabs : 0 < ((u:ℤ)-t).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr ne.symm)
  have le := Nat.le_of_dvd nabs (Int.natAbs_dvd_natAbs.mpr wz)
  rw [Int.natAbs_natCast] at le
  have square := Nat.pow_le_pow_left le 2
  have iz : (w:ℤ)^2 ≤ ((u:ℤ)-t)^2 := by
    calc (w:ℤ)^2 ≤ (((u:ℤ)-t).natAbs:ℤ)^2 := by exact_mod_cast square
         _ = _ := by rw [Int.natCast_natAbs,sq_abs]
  have target : (w:ℤ)^2<9*v := by nlinarith [sq_nonneg (t+2*(u:ℤ))]
  exact_mod_cast target

theorem prime_fifteen_on_unramified_quintic {a b c : ℕ} (ha : 0<a) (hb : 0<b)
    (ac : a.Coprime c) (he : a^3+b^5=c^3) (unram : ¬3∣c-a) :
    ∃ q : ℕ, q.Prime ∧ q∣b ∧ 15∣q-1 := by
  obtain ⟨d,u,v,_,hu,_,ca,_,uv,raw | raw⟩ := split_cube_fifth hb ac he
  · obtain ⟨_,hd,hf,df,bv⟩ := raw
    obtain ⟨t,_,bound,sparse⟩ := sparse_divisor_bound ha hu uv df hd hf
    by_contra! noPrime
    have allBad (q:ℕ) (hq:q.Prime) (qv:q∣v) : ¬15∣q-1 := noPrime q hq
      (bv ▸ dvd_mul_of_dvd_right qv _)
    have small := (sparse v dvd_rfl allBad).2
    nlinarith [Nat.mul_le_mul_right v bound]
  · exact (unram (by simpa [ca] using raw.1)).elim

end BealLayers.QuinticCubes


namespace BealLayers.QuinticCubes

def quinticFactor (t v : ℤ) := t^4-5*t^2*v+5*v^2

private theorem one_above_square {n x : ℕ} (hn : 0<n) : n^2+1 ≠ x^2 := by
  intro h
  by_cases lo : x≤n
  · have := Nat.pow_le_pow_left lo 2
    omega
  have up := Nat.pow_le_pow_left (by omega : n+1≤x) 2
  nlinarith

private theorem at_least_one_square {A B S : ℕ} (cop : A.Coprime B) (eq : A*B=5*S^2) :
    (∃ x : ℕ, A=x^2) ∨ ∃ x : ℕ, B=x^2 := by
  have dvd5 : 5 ∣ A*B := eq ▸ dvd_mul_right _ _
  rcases (by decide : Nat.Prime 5).dvd_mul.mp dvd5 with h | h
  · obtain ⟨k,hk⟩ := h
    have kb : k.Coprime B := cop.coprime_dvd_left (hk ▸ dvd_mul_left _ _)
    have e : B*k=S^2 := by rw [hk] at eq; nlinarith only [eq]
    exact Or.inr (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr kb.symm.gcd_eq_one) e)
  · obtain ⟨k,hk⟩ := h
    have ak : A.Coprime k := cop.coprime_dvd_right (hk ▸ dvd_mul_left _ _)
    have e : A*k=S^2 := by rw [hk] at eq; nlinarith only [eq]
    exact Or.inl (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr ak.gcd_eq_one) e)

private theorem sophie_mod_two : ∀ j : ZMod 2, ((2*j+1)-1)^2+1≠0 := by decide

private theorem sophie_factors_coprime {n : ℕ} (hn : Odd n) (hp : 0<n) :
    ((n-1)^2+1).Coprime ((n+1)^2+1) := by
  by_contra h
  obtain ⟨q,hq,l,r⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  letI : Fact q.Prime := ⟨hq⟩
  have ll := (ZMod.natCast_eq_zero_iff _ _).mpr l
  have rr := (ZMod.natCast_eq_zero_iff _ _).mpr r
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at ll
  push_cast at rr
  have q2 : q≠2 := by
    rintro rfl
    obtain ⟨j,hj⟩ := hn
    rw [hj] at ll
    push_cast at ll
    revert ll
    exact sophie_mod_two _
  have n2 : (2:ZMod q)≠0 := by
    intro zero
    exact q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp zero))
  have e : 4*(n:ZMod q)=0 := by linear_combination rr-ll
  have n4 : (4:ZMod q)≠0 := by simpa only [show (4:ZMod q)=2*2 by norm_num] using mul_ne_zero n2 n2
  rw [(mul_eq_zero.mp e).resolve_left n4] at ll
  exact n2 (by linear_combination ll)

/-- For fifth-power X>1 the equation X⁴+4=5Y² has no integer solution. -/
theorem no_sophie_quintic_square {u : ℕ} (hu : 1<u) (Y : ℤ) :
    ((u:ℤ)^5)^4+4 ≠ 5*Y^2 := by
  intro e
  rcases Nat.even_or_odd u with even | odd
  · obtain ⟨k,hk⟩ := even_iff_two_dvd.mp even
    have z := congrArg (fun m:ℤ => (m:ZMod 64)) e
    rw [hk] at z
    push_cast at z
    have h : ∀ y : ZMod 64, (4:ZMod 64)≠5*y^2 := by decide
    apply h (Y:ZMod 64)
    simpa only [mul_pow,←pow_mul,show (5*4:ℕ)=20 by decide,show (2:ZMod 64)^20=0 by decide,zero_mul,zero_add] using z
  · let n := u^5
    have hp : 1<n := Nat.one_lt_pow (by decide) hu
    have pos : 0<n := by omega
    have hs : (n-1)^2+1≠0 := by omega
    have eN : n^4+4=5*Y.natAbs^2 := by
      exact_mod_cast (show (n:ℤ)^4+4=5*(Y.natAbs:ℤ)^2 by
        rw [Int.natCast_natAbs,sq_abs]
        dsimp [n]; exact_mod_cast e)
    have split : ((n-1)^2+1)*((n+1)^2+1)=5*Y.natAbs^2 := by
      rw [←eN]
      obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le (by omega : 1≤n)
      rw [rr]
      simp
      ring
    rcases at_least_one_square (sophie_factors_coprime (odd.pow (n:=5)) pos) split with ⟨x,hx⟩|⟨x,hx⟩
    · exact one_above_square (by omega : 0<n-1) hx
    · exact one_above_square (by omega : 0<n+1) hx

theorem large_quintic_factor {u v : ℕ} {t : ℤ} (hu : 0<u) (uv : (u:ℤ)^2<v)
    (eq : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5) : 1<(quinticFactor t v).natAbs := by
  let B := quinticFactor t v
  have fac : t*B=(u:ℤ)^5 := by dsimp [B,quinticFactor]; linear_combination eq
  have nz : B≠0 := by intro h; rw [h,mul_zero] at fac; exact (by positivity : (0:ℤ)<(u:ℤ)^5).ne fac
  change 1<B.natAbs
  by_contra! sm
  have one : B.natAbs=1 := by have := Int.natAbs_pos.mpr nz; omega
  have pm := Int.natAbs_eq_natAbs_iff.mp (show B.natAbs=(1:ℤ).natAbs from one)
  rcases pm with eh|eh
  · rw [eh,mul_one] at fac
    have eqS : ((u:ℤ)^5)^4+4=5*(2*(v:ℤ)-t^2)^2 := by
      rw [←fac]
      dsimp [B,quinticFactor] at eh
      linear_combination -4*eh
    by_cases un : u=1
    · simp [un] at fac eqS uv
      dsimp [B,quinticFactor] at eh
      rw [fac] at eh
      norm_num at eh
      have v1 : (1:ℤ)<v := by omega
      nlinarith [mul_pos (sub_pos.mpr v1) (by positivity : (0:ℤ)<v)]
    · exact no_sophie_quintic_square (by omega) _ eqS
  · dsimp [B,quinticFactor] at eh
    have m := congrArg (fun a : ℤ => (a:ZMod 5)) eh
    push_cast at m
    exact (by decide : ∀ z n : ZMod 5, z^4-5*z^2*n+5*n^2≠ -1) _ _ m

end BealLayers.QuinticCubes


namespace BealLayers.QuinticCubes

abbrev EMod (q : ℕ) := QuadraticAlgebra (ZMod q) (-1) (-1)

def reduceE (q : ℕ) : E →+* EMod q where
  toFun z := ⟨z.re,z.im⟩
  map_one' := by ext <;> simp [show (1:E).re=1 by rfl,show (1:E).im=0 by rfl,show (1:EMod q).re=1 by rfl,show (1:EMod q).im=0 by rfl]
  map_zero' := by ext <;> simp [show (0:E).re=0 by rfl,show (0:E).im=0 by rfl,show (0:EMod q).re=0 by rfl,show (0:EMod q).im=0 by rfl]
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

private theorem quadratic_frobenius {q : ℕ} (hq : q.Prime) (z : EMod q) :
    (q%3=1 → z^q=z) ∧ (q%3=2 → z^q=star z) := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : CharP (EMod q) q := charP_of_injective_algebraMap (fun _ _ h => QuadraticAlgebra.algebraMap_inj.mp h) q
  let w : EMod q := QuadraticAlgebra.omega
  let c := algebraMap (ZMod q) (EMod q)
  have repr : z=c z.re+c z.im*w := by
    ext <;> simp [c,w,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  have cube : w^3=1 := by
    ext <;> simp [w,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show (1:EMod q).re=1 by rfl,show (1:EMod q).im=0 by rfl]
  have sqstar : w^2=star w := by
    ext <;> simp [w,sq,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  have short : w^q=w^(q%3) := by
    calc w^q = w^(q%3+3*(q/3)) := congrArg (w^·) (Nat.mod_add_div q 3).symm
         _ = _ := by rw [pow_add,pow_mul,cube,one_pow,mul_one]
  have power : z^q=c z.re+c z.im*w^(q%3) := by
    calc z^q = (c z.re+c z.im*w)^q := congrArg (·^q) repr
         _ = _ := by rw [add_pow_char,mul_pow,←map_pow,←map_pow,ZMod.pow_card,ZMod.pow_card,short]
  constructor
  · intro h
    simpa only [power,h,pow_one] using repr.symm
  · intro h
    rw [power,h,sqstar]
    ext <;> simp [c,w,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

/-- A primitive odd pth root in the norm-one subgroup of the reduced
Eisenstein algebra has order dividing q−1 or q+1 according as q splits or is inert. -/
theorem quadratic_ratio_order {p q : ℕ} (pp : p.Prime) (po : Odd p) (hq : q.Prime)
    (q3 : q≠3) {z : EMod q} (zu : IsUnit z) (zero : z^p+(star z)^p=0)
    (diff : z+star z≠0) :
    (q%3=1 ∧ p∣q-1) ∨ (q%3=2 ∧ p∣q+1) := by
  letI : Fact p.Prime := ⟨pp⟩
  let U := zu.unit
  let W : (EMod q)ˣ := -U / star U
  have Uval : (U:EMod q)=z := zu.unit_spec
  have scale : W * star U = -U := by simp [W]
  have pw : W^p=1 := by
    apply mul_right_cancel (b:=(star U)^p)
    rw [←mul_pow,scale,one_mul,po.neg_pow]
    apply Units.ext
    change -((U:EMod q)^p)=(star (U:EMod q))^p
    rw [Uval]
    linear_combination -zero
  have ne : W≠1 := by
    intro e
    rw [e,one_mul] at scale
    apply diff
    have h := congrArg (fun V : (EMod q)ˣ => (V:EMod q)) scale
    change star (U:EMod q) = -(U:EMod q) at h
    rw [Uval] at h
    rw [h,add_neg_cancel]
  have ord := orderOf_eq_prime pw ne
  have sW : star W=W⁻¹ := by
    have sn (V : (EMod q)ˣ) : star (-V)= -star V := by
      apply Units.ext
      change star (-(V:EMod q))= -star (V:EMod q)
      rw [star_neg]
    simp only [W,star_div,sn,star_star,neg_div,inv_neg,inv_div]
  have nd : ¬3∣q := by
    intro h
    exact q3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm)
  have hmod : q%3=1 ∨ q%3=2 := by omega
  have fr := quadratic_frobenius hq (W:EMod q)
  rcases hmod with h|h
  · left
    refine ⟨h,?_⟩
    have he : W^q=W := Units.ext (fr.1 h)
    have ep : W^(q-1)=1 := by
      apply mul_right_cancel (b:=W)
      rw [one_mul,←pow_succ,Nat.sub_add_cancel (by have := hq.two_le; omega),he]
    exact ord ▸ orderOf_dvd_of_pow_eq_one ep
  · right
    refine ⟨h,?_⟩
    have he : W^q=star W := Units.ext (fr.2 h)
    have ep : W^(q+1)=1 := by rw [pow_succ,he,sW,inv_mul_cancel]
    exact ord ▸ orderOf_dvd_of_pow_eq_one ep

end BealLayers.QuinticCubes


namespace BealLayers.QuinticCubes

theorem reduced_trace (q : ℕ) (z : E) :
    reduceE q z+star (reduceE q z)=algebraMap (ZMod q) (EMod q) ((tr z:ℤ):ZMod q) := by
  ext <;> simp [reduceE,tr,QuadraticAlgebra.re_star] <;> ring

theorem reduced_norm (q : ℕ) (z : E) : (reduceE q z).norm=((z.norm:ℤ):ZMod q) := by
  simp [reduceE,QuadraticAlgebra.norm_def]

private theorem signed_fifth_prime {u v : ℕ} (uv : u.Coprime v) (unram : ¬3∣u)
    (hu : 0<u) (lt : (u:ℤ)^2<v) {z : E} (zn : z.norm=(v:ℤ)) (tz : tr (z^5)=(u:ℤ)^5) :
    ∃ r : ℕ, r.Prime ∧ r∣u ∧ (r=5 ∨ 15∣r-1 ∨ 15∣r+1) := by
  let t := tr z
  have e : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5 := by rw [←tz,trace_power_five,zn]
  let B := quinticFactor t v
  have big := large_quintic_factor hu lt e
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : B.natAbs ≠ 1)
  have rB : (r:ℤ)∣B := Int.natAbs_dvd_natAbs.mp (by simpa using rd)
  have fac : t*B=(u:ℤ)^5 := by dsimp [B,quinticFactor]; linear_combination e
  have ruZ : (r:ℤ)∣(u:ℤ)^5 := fac ▸ dvd_mul_of_dvd_right rB _
  have ru : r∣u := hr.dvd_of_dvd_pow (by exact_mod_cast ruZ : r∣u^5)
  refine ⟨r,hr,ru,?_⟩
  by_cases r5 : r=5
  · exact Or.inl r5
  right
  have r3 : r≠3 := by rintro rfl; exact unram ru
  letI : Fact r.Prime := ⟨hr⟩
  have nv : (v:ZMod r)≠0 := by
    intro h
    exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru ((ZMod.natCast_eq_zero_iff _ _).mp h)) uv
  have unit : IsUnit (reduceE r z) := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    rw [reduced_norm,zn,Int.cast_natCast]
    exact isUnit_iff_ne_zero.mpr nv
  have sum : (reduceE r z)^5+(star (reduceE r z))^5=0 := by
    have h := reduced_trace r (z^5)
    rw [map_pow,star_pow,tz,Int.cast_pow,Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).mpr ru,zero_pow (by decide),map_zero] at h
    exact h
  have nt : reduceE r z + star (reduceE r z)≠0 := by
    rw [reduced_trace]
    intro h
    have zero : (t:ZMod r)=0 := QuadraticAlgebra.algebraMap_inj.mp (h.trans (map_zero _).symm)
    have pzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr rB
    dsimp [B,quinticFactor] at pzero
    push_cast at pzero
    rw [zero] at pzero
    have five : (5:ZMod r)=0 := (mul_eq_zero.mp (by simpa using pzero :
      (5:ZMod r)*(v:ZMod r)^2=0)).resolve_right (pow_ne_zero _ nv)
    exact r5 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 r).mp five))
  rcases quadratic_ratio_order (by decide : Nat.Prime 5) (by decide) hr r3 unit sum nt with
    ⟨h,h5⟩ | ⟨h,h5⟩
  · exact Or.inl ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (by omega) h5)
  · exact Or.inr ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (by omega) h5)

/-- Two distinct primes occur in the unramified quintic base. One occurs
in the linear fifth root and the other in the quadratic fifth root. -/
theorem two_primes_on_unramified_quintic {a b c : ℕ} (ha : 0<a) (hb : 0<b)
    (ac : a.Coprime c) (he : a^3+b^5=c^3) (unram : ¬3∣c-a) :
    ∃ u v r q : ℕ, b=u*v ∧ c-a=u^5 ∧ c^2+c*a+a^2=v^5 ∧ u.Coprime v ∧
      r.Prime ∧ r∣u ∧ (r=5 ∨ 15∣r-1 ∨ 15∣r+1) ∧ q.Prime ∧ q∣v ∧ 15∣q-1 ∧ r≠q := by
  obtain ⟨d,u,v,_,hu,_,ca,_,uv,raw | raw⟩ := split_cube_fifth hb ac he
  · obtain ⟨dn,hd,hf,df,bv⟩ := raw
    obtain ⟨z,_,zn,tz⟩ := unramified_quintic_trace df hd hf
    obtain ⟨_,_,lt,_,_⟩ := trace_bounds ha hu df hd hf
    obtain ⟨r,hr,ru,rs⟩ := signed_fifth_prime uv (fun h => dn (hd ▸ dvd_pow h (by decide))) hu lt zn tz
    obtain ⟨t,_,bound,sparse⟩ := sparse_divisor_bound ha hu uv df hd hf
    have qm : ∃ q, Nat.Prime q ∧ q∣v ∧ 15∣q-1 := by
      by_contra! no
      have sm := (sparse v dvd_rfl no).2
      nlinarith [Nat.mul_le_mul_right v bound]
    obtain ⟨q,hq,qv,q15⟩ := qm
    refine ⟨u,v,r,q,bv,by simpa [ca] using hd,?_,uv,hr,ru,rs,hq,qv,q15,?_⟩
    · rw [ca,←hf,quad]; ring
    · rintro rfl
      exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru qv) uv
  · exact (unram (by simpa [ca] using raw.1)).elim

end BealLayers.QuinticCubes

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro a b c ha hb co he h
  exact BealLayers.QuinticCubes.two_primes_on_unramified_quintic ha hb co he h
