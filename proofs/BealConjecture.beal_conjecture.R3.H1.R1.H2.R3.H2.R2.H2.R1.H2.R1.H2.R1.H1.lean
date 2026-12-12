import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1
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

theorem trace_in_ring (z : E) : algebraMap ℤ E (tr z)=z+star z := by
  change (⟨tr z,0⟩:E)=z+star z
  ext <;> simp [tr] <;> ring

theorem trace_norm_bound (z : E) : (tr z)^2 ≤ 4*z.norm := by
  rw [eis_norm]
  dsimp [tr]
  nlinarith [sq_nonneg z.im]

theorem trace_recurrence (z : E) (n : ℕ) :
    tr (z^(n+2))=tr z*tr (z^(n+1))-z.norm*tr (z^n) := by
  apply (QuadraticAlgebra.algebraMap_inj (R:=ℤ) (a:=-1) (b:=-1)).mp
  simp only [map_sub,map_mul,trace_in_ring,QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    star_mul,star_pow,pow_succ]
  ring

/-- Trace expansion at the norm divisor through order one, uniformly in
the exponent, with an integral remainder divisible by the square of the norm. -/
theorem trace_second_order (z : E) (n : ℕ) : ∃ k : ℤ,
    tr (z^(n+2))=(tr z)^(n+2)-(n+2:ℤ)*(tr z)^n*z.norm+k*z.norm^2 := by
  let P (n : ℕ) := ∃ k : ℤ, tr (z^(n+2))=(tr z)^(n+2)-(n+2:ℤ)*(tr z)^n*z.norm+k*z.norm^2
  suffices ∀ k, P k ∧ P (k+1) from (this n).1
  intro m
  induction m with
  | zero =>
    have e0 : tr (1:E)=2 := rfl
    have e2 := trace_recurrence z 0
    have e3 := trace_recurrence z 1
    simp only [zero_add,pow_zero,pow_one,e0] at e2 e3
    constructor <;> refine ⟨0,?_⟩
    · change tr (z^2)=_
      norm_num at e2 ⊢
      linear_combination e2
    · change tr (z^3)=_
      norm_num at e3 ⊢
      linear_combination e3+(tr z)*e2
  | succ m ih =>
    refine ⟨ih.2,?_⟩
    obtain ⟨k,hk⟩ := ih.1
    obtain ⟨j,hj⟩ := ih.2
    refine ⟨(tr z)*j-z.norm*k+(m+2:ℤ)*(tr z)^m,?_⟩
    have hrec :=  trace_recurrence z (m+2)
    change tr (z^(m+4))=_ at hrec ⊢
    change tr (z^(m+3))=_ at hj
    rw [hrec,hj,hk]
    push_cast
    simp only [pow_succ]; ring

theorem trace_mod_norm (z : E) {h : ℕ} (hh : 0<h) : z.norm ∣ tr (z^h)-(tr z)^h := by
  rcases h with _|(_|n)
  · omega
  · simp
  obtain ⟨k,eq⟩ := trace_second_order z n
  refine ⟨-(n+2:ℤ)*(tr z)^n+k*z.norm,?_⟩
  linear_combination eq

theorem eis_root_of_coprime_six {n : ℕ} (cop6 : n.Coprime 6)
    {A B v : E} (ab : IsRelPrime A B) (eq : A*B=v^n) : ∃ z : E, z^n=A := by
  letI := UniqueFactorizationMonoid.toGCDMonoid E
  obtain ⟨z,e,he⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr ab) eq
  have ep := Nat.ModEq.pow_totient cop6
  rw [show (6:ℕ).totient=2 by decide,sq] at ep
  have adjust : (e:E)^(n*n)=(e:E) := by
    simpa using pow_eq_pow_of_modEq ep (eis_unit_six e)
  exact ⟨z*(e:E)^n,by rw [mul_pow,←pow_mul,adjust,he]⟩

theorem unramified_power_trace {n a d u v : ℕ} (cop6 : n.Coprime 6)
    (hn : Odd n) (df : d.Coprime (quad a d)) (hd : d=u^n) (hf : quad a d=v^n) :
    ∃ z : E, z.norm=(v:ℤ) ∧ tr (z^n)=(u:ℤ)^n := by
  obtain ⟨st,norm,trace⟩ := eins a d
  let A := eisen a d
  have eq : A*star A=(v:E)^n := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    dsimp only [A]; rw [norm,hf]; push_cast; rfl
  have hcop : IsRelPrime A (star A) := by
    intro g g1 g2
    have den : g∣(d:E) := st ▸ dvd_add g1 g2
    have num : g∣(quad a d:E) := by
      rw [hf]; push_cast; exact eq ▸ dvd_mul_of_dvd_left g1 (star A)
    exact (df.cast (R:=E)).isUnit_of_dvd' den num
  obtain ⟨z,he⟩ := eis_root_of_coprime_six cop6 hcop eq
  have zn : z.norm=(v:ℤ) := by
    have h := congrArg QuadraticAlgebra.norm he
    dsimp only [A] at h
    rw [norm,hf,map_pow,Nat.cast_pow] at h
    exact hn.pow_injective h
  exact ⟨z,zn,he ▸ trace.trans (by rw [hd,Nat.cast_pow])⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The positive fifth/pth roots and the Eisenstein parameter in the
unramified factorization of a signed sum of cubes. -/
structure SignedPowerLayer (x y : ℤ) (b n : ℕ) where
  u : ℕ
  v : ℕ
  z : E
  u_pos : 0<u
  v_pos : 0<v
  cop : u.Coprime v
  no_three : ¬3∣u
  base : b=u*v
  linear : x+y=(u:ℤ)^n
  quadratic : x^2-x*y+y^2=(v:ℤ)^n
  distinct : v≠u^2
  norm : z.norm=(v:ℤ)
  power_trace : tr (z^n)=(u:ℤ)^n
  split : ∀ q, q.Prime → q∣v → 3∣q-1

private theorem signed_third_order {x y : ℤ} {q : ℕ} (hq : q.Prime)
    (lin : ¬(q:ℤ)∣x+y) (quad : (q:ℤ)∣x^2-x*y+y^2) : 3∣q-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have no := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp lin
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr quad
  push_cast at no eq
  have nx : (x:ZMod q)≠0 := by
    intro e
    rw [e] at eq no
    have hy : (y:ZMod q)=0 := by simpa using eq
    simp_all
  have neq : (-(y:ZMod q))/(x:ZMod q)≠1 := by
    intro e
    exact no (by linear_combination -(div_eq_one_iff_eq nx).mp e)
  have cube : (-(y:ZMod q)/(x:ZMod q))^3=1 := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ nx),one_mul]
    linear_combination (-(y:ZMod q)-(x:ZMod q))*eq
  have nz : -(y:ZMod q)/(x:ZMod q)≠0 := by intro e; rw [e] at cube; norm_num at cube
  exact (orderOf_eq_prime cube neq) ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

theorem signed_power_layer {x y : ℤ} {b n : ℕ} (xn : x≠0) (yn : y≠0) (bb : 0<b)
    (xy : IsCoprime x y) (eq : x^3+y^3=(b:ℤ)^n) (no3 : ¬(3:ℤ)∣x+y)
    (nc : n.Coprime 6) (hn : Odd n) : Nonempty (SignedPowerLayer x y b n) := by
  let d := (x+y).natAbs
  let F := (x^2-x*y+y^2).natAbs
  let A : E := ⟨x,x-y⟩
  have fpos : 0<x^2-x*y+y^2 := by nlinarith [sq_nonneg (x-y),sq_pos_of_ne_zero xn,sq_nonneg y]
  have bp : 0<(b:ℤ)^n := by positivity
  have prod : (x+y)*(x^2-x*y+y^2)=(b:ℤ)^n := by linear_combination eq
  have dpos : 0<x+y := by
    by_contra! h
    have bad := mul_nonpos_of_nonpos_of_nonneg h fpos.le
    omega
  have di : (d:ℤ)=x+y := Int.natAbs_of_nonneg dpos.le
  have fi : (F:ℤ)=x^2-x*y+y^2 := Int.natAbs_of_nonneg fpos.le
  have df : d.Coprime F := by
    by_contra h
    obtain ⟨q,qp,qd,qf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    letI : Fact q.Prime := ⟨qp⟩
    have rd : (q:ℤ)∣x+y := di ▸ (by exact_mod_cast qd : (q:ℤ)∣(d:ℤ))
    have rf : (q:ℤ)∣x^2-x*y+y^2 := fi ▸ (by exact_mod_cast qf : (q:ℤ)∣(F:ℤ))
    have l := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr rd
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr rf
    push_cast at l h
    have e : (y:ZMod q)= -(x:ZMod q) := by linear_combination l
    rw [e] at h
    have n3 : (3:ZMod q)≠0 := by
      intro zero
      have ee := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp zero)
      exact no3 (by simpa [ee] using rd)
    have xx := (mul_eq_zero.mp (show 3*(x:ZMod q)^2=0 by linear_combination h)).resolve_left n3
    have xz : (x:ZMod q)=0 := by simpa using xx
    have hh := xy.map (Int.castRingHom (ZMod q))
    simpa [xz,e] using hh
  have fac : d*F=b^n := by
    exact_mod_cast (show (d:ℤ)*(F:ℤ)=(b:ℤ)^n by rw [di,fi,prod])
  obtain ⟨u,du⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr df.gcd_eq_one) fac
  obtain ⟨v,fv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr df.symm.gcd_eq_one)
    ((mul_comm ..).trans fac)
  have nn : n≠0 := by obtain ⟨k,hk⟩ := hn; omega
  have bv : b=u*v := (Nat.pow_left_inj nn).mp (by rw [mul_pow,←du,←fv,fac])
  have uv : u.Coprime v := by
    by_contra hh
    obtain ⟨q,qp,qu,qv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt (du ▸ dvd_pow qu nn) (fv ▸ dvd_pow qv nn)) df
  have dv : x+y=(u:ℤ)^n := di.symm.trans (by exact_mod_cast du)
  have ff : x^2-x*y+y^2=(v:ℤ)^n := fi.symm.trans (by exact_mod_cast fv)
  have normA : A.norm=F := by rw [fi,eis_norm]; dsimp [A]; ring
  have sumA : A+star A=(d:E) := by
    have h : (tr A:ℤ)=(d:ℤ) := by rw [di]; dsimp [tr,A]; ring
    rw [← trace_in_ring,h]; simp
  have ep : A*star A=(v:E)^n := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,normA,fv]; push_cast; rfl
  have copA : IsRelPrime A (star A) := by
    intro g g1 g2
    have den : g∣(d:E) := sumA ▸ dvd_add g1 g2
    have num : g∣(F:E) := by rw [fv]; push_cast; exact ep ▸ dvd_mul_of_dvd_left g1 _
    exact (df.cast (R:=E)).isUnit_of_dvd' den num
  obtain ⟨z,hz⟩ := eis_root_of_coprime_six nc copA ep
  have nz : z.norm=(v:ℤ) := by
    have h := congrArg QuadraticAlgebra.norm hz
    rw [map_pow,normA,fv,Nat.cast_pow] at h
    exact hn.pow_injective h
  refine ⟨⟨u,v,z,Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
    Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),uv,?_,bv,dv,ff,?_,nz,?_,?_⟩⟩
  · intro h
    exact no3 (dv ▸ dvd_pow (by exact_mod_cast h : (3:ℤ)∣(u:ℤ)) nn)
  · intro ev
    have ev' : (v:ℤ)=(u:ℤ)^2 := by exact_mod_cast ev
    rw [ev',←pow_mul,Nat.mul_comm,pow_mul,←dv] at ff
    exact mul_ne_zero xn yn (by nlinarith [ff])
  · rw [hz,←dv]; dsimp [tr,A]; ring
  · intro q qp qv
    have qF := fv ▸ dvd_pow qv nn
    have qd : ¬q∣d := fun h => (Nat.not_coprime_of_dvd_of_dvd qp.one_lt h qF) df
    apply signed_third_order qp (x:=x) (y:=y)
    · rw [←di]; exact_mod_cast qd
    · rw [←fi]; exact_mod_cast qF

theorem signed_power_size {x y : ℤ} {u v p : ℕ} (vp : 0<v) (pe : 3≤p)
    (linear : x+y=(u:ℤ)^p) (quad : x^2-x*y+y^2=(v:ℤ)^p) : u^2<2*v := by
  have bound : (u^2)^p≤4*v^p := by
    exact_mod_cast (show ((u:ℤ)^2)^p≤4*(v:ℤ)^p by
      rw [←pow_mul,Nat.mul_comm,pow_mul,←linear,←quad]
      nlinarith [sq_nonneg (x-y)])
  by_contra! h
  have up := Nat.pow_le_pow_left h p
  rw [mul_pow] at up
  have two := Nat.pow_le_pow_right (by decide : 0<2) pe
  have gm := Nat.mul_le_mul_right (v^p) two
  norm_num at gm
  have vn := Nat.pow_pos vp (n:=p)
  omega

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

private theorem odd_trace {z : E} {n : ℕ} (no3 : ¬3∣n) (ht : (tr z:ZMod 2)=1)
    (hn : (z.norm:ZMod 2)=1) : (tr (z^n):ZMod 2)=1 := by
  let f (i : ℕ) : ZMod 2 := tr (z^i)
  have base0 : f 0=0 := by change ((tr (z^0):ℤ):ZMod 2)=0; rw [pow_zero]; decide
  have base1 : f 1=1 := by simpa [f] using ht
  have step (i : ℕ) : f (i+2)=f (i+1)+f i := by
    have e := congrArg (fun x:ℤ => (x:ZMod 2)) (trace_recurrence z i)
    push_cast at e
    rw [ht,hn,one_mul,one_mul] at e
    change (tr (z^(i+2)):ZMod 2)=_
    rw [e]
    exact (by decide : ∀ a b : ZMod 2, a-b=a+b) _ _
  have step3 (i : ℕ) : f (i+3)=f i := by
    have a := step i
    have b := step (i+1)
    change f (i+3)=f (i+2)+f (i+1) at b
    rw [b,a]
    exact (by decide : ∀ a b : ZMod 2, a+b+a=b) _ _
  have period (i k : ℕ) : f (i+3*k)=f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,step3,ih]
  have mod := (Nat.mod_add_div n 3) ▸ period (n%3) (n/3)
  change f n=1
  rw [mod]
  have m : n%3=1 ∨ n%3=2 := by omega
  rcases m with h|h
  · rw [h,base1]
  · rw [h]
    simpa only [zero_add,base0,base1,add_zero] using step 0

private theorem no_equal_trace {z : E} {u v p : ℕ} (pp : p.Prime) (uv : u.Coprime v)
    (vp : 1<v) (pv : ¬p∣v) (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) :
    tr z≠u := by
  intro he
  obtain ⟨j,h⟩ := trace_second_order z (p-2)
  have pn := pp.two_le
  have ki : ((p-2:ℕ):ℤ)+2=p := by omega
  rw [Nat.sub_add_cancel pn,ki,he,norm,trp] at h
  have v0 : (v:ℤ)≠0 := by positivity
  have dv : (v:ℤ)∣(p:ℤ)*(u:ℤ)^(p-2) := by
    refine ⟨j,?_⟩
    apply mul_right_cancel₀ v0
    linear_combination h
  have dvc : (v:ℤ)∣(p:ℤ) := (uv.symm.cast (R:=ℤ)).pow_right.dvd_of_dvd_mul_right dv
  have vdp : v∣p := by exact_mod_cast dvc
  rcases (Nat.dvd_prime pp).mp vdp with h|h
  · omega
  · exact pv (h ▸ dvd_rfl)

theorem no_wrap_trace_of_ne {z : E} {u v p : ℕ} (pp : p.Prime) (no3 : ¬3∣p)
    (hu : 0<u) (arch : u^2<2*v) (v1 : 1<v) (u3 : ¬3∣u) (htne : tr z≠u)
    (mark : ∀ q, q.Prime → q∣v → 3∣q-1)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) : ¬(v:ℤ)∣(u:ℤ)-tr z := by
  let t := tr z
  have tneq : t≠u := htne
  have tb := trace_norm_bound z
  rw [norm] at tb
  change t^2 ≤ 4*(v:ℤ) at tb
  have ub : (u:ℤ)^2<2*v := by exact_mod_cast arch
  intro wrap
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr tneq.symm))
    (Int.natAbs_dvd_natAbs.mpr wrap)
  rw [Int.natAbs_natCast] at le
  have sq : (v:ℤ)^2 ≤ ((u:ℤ)-t)^2 := by
    calc (v:ℤ)^2 ≤ (((u:ℤ)-t).natAbs:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left le 2
         _ = _ := by rw [Int.natCast_natAbs,sq_abs]
  have small : v ≤ 11 := by
    by_contra! big
    have lo : (12:ℤ)≤v := by exact_mod_cast big
    nlinarith [sq_nonneg (t+(u:ℤ)),mul_nonneg (sub_nonneg.mpr lo) (by positivity : (0:ℤ)≤v)]
  have V : v=7 := by
    interval_cases v <;> first
      | rfl
      | omega
      | exact False.elim ((by decide : ¬3∣2-1) (mark 2 Nat.prime_two (by decide)))
      | exact False.elim ((by decide : ¬3∣3-1) (mark 3 Nat.prime_three (by decide)))
      | exact False.elim ((by decide : ¬3∣5-1) (mark 5 (by decide) (by decide)))
      | exact False.elim ((by decide : ¬3∣11-1) (mark 11 (by decide) (by decide)))
  rw [V] at ub tb wrap norm
  change (7:ℤ)∣(u:ℤ)-t at wrap
  have ui : (u:ℤ)≤3 := by by_contra! h; nlinarith
  norm_num at tb
  have tupper : t≤5 := by
    by_contra! h
    have : 6≤t := by omega
    nlinarith [sq_nonneg (t-6)]
  have tlower : -5≤t := by
    by_contra! h
    have : t≤ -6 := by omega
    nlinarith [sq_nonneg (t+6)]
  have U : u=2 := by omega
  have T : t= -5 := by omega
  have tmod : (tr z:ZMod 2)=1 := by change (t:ZMod 2)=1; rw [T]; decide
  have vmod : (z.norm:ZMod 2)=1 := by rw [norm]; decide
  have odd := odd_trace no3 tmod vmod
  rw [trp,U] at odd
  push_cast at odd
  have zero : (2:ZMod 2)=0 := by decide
  rw [zero,zero_pow pp.ne_zero] at odd
  exact zero_ne_one odd

/-- An order-p prime in the norm of the Eisenstein root, valid for all
primes away from three that do not divide the norm itself. -/
theorem norm_prime_on_trace {z : E} {u v p : ℕ} (pp : p.Prime) (no3 : ¬3∣p)
    (uv : u.Coprime v) (hu : 0<u) (arch : u^2<2*v) (v1 : 1<v) (u3 : ¬3∣u) (pv : ¬p∣v)
    (mark : ∀ q, q.Prime → q∣v → 3∣q-1)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) :
    ∃ q : ℕ, q.Prime ∧ q∣v ∧ ¬(q:ℤ)∣(u:ℤ)-tr z ∧
      (q:ℤ)∣(u:ℤ)^p-(tr z)^p ∧ p∣q-1 := by
  let t := tr z
  let D := ∑ i ∈ Finset.range p, (u:ℤ)^i*t^(p-1-i)
  have fact : D*((u:ℤ)-t)=(u:ℤ)^p-t^p := geom_sum₂_mul _ _ _
  have vp := trace_mod_norm z pp.pos
  rw [norm,trp,←fact] at vp
  have ng := no_wrap_trace_of_ne pp no3 hu arch v1 u3 (no_equal_trace pp uv v1 pv norm trp) mark norm trp
  have notCop : ¬ v.Coprime D.natAbs := by
    intro h
    have ic : IsCoprime (v:ℤ) D := Int.isCoprime_iff_nat_coprime.mpr (by simpa using h)
    exact ng (ic.dvd_of_dvd_mul_left vp)
  obtain ⟨q,hq,qv,qD⟩ := Nat.Prime.not_coprime_iff_dvd.mp notCop
  have dD : (q:ℤ)∣D := Int.natAbs_dvd_natAbs.mp (by simpa using qD)
  have qU : ¬q∣u := fun h => (Nat.not_coprime_of_dvd_of_dvd hq.one_lt h qv) uv
  have qT : ¬(q:ℤ)∣(u:ℤ)-t := by
    intro h
    dsimp [D] at dD
    exact (not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp hq) h
      (by exact_mod_cast qU) (by exact_mod_cast (show ¬q∣p from fun d =>
        pv (((Nat.prime_dvd_prime_iff_eq hq pp).mp d) ▸ qv)))) dD
  have qz : (q:ℤ)∣(u:ℤ)^p-t^p := fact ▸ dvd_mul_of_dvd_left dD _
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact p.Prime := ⟨pp⟩
  have un : (u:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp qU
  have poweq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qz
  push_cast at poweq
  have powe := sub_eq_zero.mp poweq
  have tn : (t:ZMod q)≠0 := by intro h; rw [h,zero_pow pp.ne_zero] at powe; exact pow_ne_zero _ un powe
  have neq : (u:ZMod q)≠(t:ZMod q) := by
    intro h
    apply qT
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [h,sub_self]
  have rp : ((u:ZMod q)/(t:ZMod q))^p=1 := by rw [div_pow,div_eq_iff (pow_ne_zero _ tn),one_mul,powe]
  have ord := orderOf_eq_prime rp (mt (div_eq_one_iff_eq tn).mp neq)
  exact ⟨q,hq,qv,qT,qz,ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (div_ne_zero un tn))⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The integral third-order trace expansion of a quadratic algebra element. -/
theorem trace_third_order (z : E) (n : ℕ) : ∃ k : ℤ,
    2*tr (z^(n+4))=2*(tr z)^(n+4)-2*(n+4:ℤ)*(tr z)^(n+2)*z.norm
       +(n+4:ℤ)*(n+1)*(tr z)^n*z.norm^2+k*z.norm^3 := by
  let P (n : ℕ) := ∃ k : ℤ,
    2*tr (z^(n+4))=2*(tr z)^(n+4)-2*(n+4:ℤ)*(tr z)^(n+2)*z.norm
       +(n+4:ℤ)*(n+1)*(tr z)^n*z.norm^2+k*z.norm^3
  suffices ∀ k, P k ∧ P (k+1) from (this n).1
  intro m
  induction m with
  | zero =>
    constructor <;> refine ⟨0,?_⟩
    · change 2*tr (z^4)=_
      simp only [tr,eis_norm,pow_succ,pow_zero,one_mul,QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul]
      norm_num; ring
    · change 2*tr (z^5)=_
      rw [trace_power_five]; norm_num; ring
  | succ m ih =>
    refine ⟨ih.2,?_⟩
    obtain ⟨k,hk⟩ := ih.1
    obtain ⟨j,hj⟩ := ih.2
    refine ⟨(tr z)*j-z.norm*k-(m+4:ℤ)*(m+1)*(tr z)^m,?_⟩
    have hrec := trace_recurrence z (m+4)
    change tr (z^(m+6))=_ at hrec
    change 2*tr (z^(m+6))=_
    change 2*tr (z^(m+5))=_ at hj
    calc 2*tr (z^(m+6)) = tr z*(2*tr (z^(m+5)))-z.norm*(2*tr (z^(m+4))) := by rw [hrec]; ring
         _ = _ := by rw [hj,hk]; push_cast; simp only [pow_succ]; ring

theorem unequal_at_exponent {z : E} {u v p : ℕ} (pp : p.Prime)
    (p5 : 5≤p) (uv : u.Coprime v) (v1 : 1<v) (pv : p∣v)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) : tr z≠u := by
  intro h
  let n := p-4
  have ni : n+4=p := by dsimp [n]; omega
  have ci : (n:ℤ)+4=p := by exact_mod_cast ni
  obtain ⟨k,e⟩ := trace_third_order z n
  rw [ni,ci,trp,h,norm] at e
  obtain ⟨w,hw⟩ := pv
  have vp : (v:ℤ)≠0 := by positivity
  have pi : (p:ℤ)≠0 := by exact_mod_cast pp.ne_zero
  have wv : (v:ℤ)=(p:ℤ)*w := by exact_mod_cast hw
  have d : (p:ℤ)∣2*(u:ℤ)^(n+2) := by
    refine ⟨(n+1:ℤ)*(u:ℤ)^n*w+k*(w:ℤ)^2,?_⟩
    apply mul_right_cancel₀ (mul_ne_zero pi vp)
    rw [wv] at e ⊢
    linear_combination e
  have pu : ¬p∣u := fun pu => (Nat.not_coprime_of_dvd_of_dvd pp.one_lt pu ⟨w,hw⟩) uv
  have pri := Nat.prime_iff_prime_int.mp pp
  rcases pri.dvd_mul.mp d with two|up
  · have : p∣2 := by exact_mod_cast two
    have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp this; omega
  · have nz : ¬(p:ℤ)∣(u:ℤ) := by exact_mod_cast pu
    exact nz (pri.dvd_of_dvd_pow up)

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem norm_prime_on_trace_all {z : E} {u v p : ℕ} (pp : p.Prime) (p5 : 5≤p)
    (uv : u.Coprime v) (hu : 0<u) (arch : u^2<2*v) (v1 : 1<v) (u3 : ¬3∣u)
    (mark : ∀ q, q.Prime → q∣v → 3∣q-1)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) :
    ∃ q : ℕ, q.Prime ∧ q∣v ∧ ¬(q:ℤ)∣(u:ℤ)-tr z ∧ (q:ℤ)∣(u:ℤ)^p-(tr z)^p := by
  have no3 : ¬3∣p := fun h => (by omega : p≠3)
    (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm)
  by_cases pv : p∣v
  swap
  · obtain ⟨q,hq,qv,hn,hd,-⟩ := norm_prime_on_trace pp no3 uv hu arch v1 u3 pv mark norm trp
    exact ⟨q,hq,qv,hn,hd⟩
  let t := tr z
  let D := ∑ i ∈ Finset.range p, (u:ℤ)^i*t^(p-1-i)
  have fact : D*((u:ℤ)-t)=(u:ℤ)^p-t^p := geom_sum₂_mul _ _ _
  have ng := no_wrap_trace_of_ne pp no3 hu arch v1 u3 (unequal_at_exponent pp p5 uv v1 pv norm trp)
    mark norm trp
  have pU : ¬p∣u := fun h => (Nat.not_coprime_of_dvd_of_dvd pp.one_lt h pv) uv
  have nz : ¬(p:ℤ)∣(u:ℤ) := by exact_mod_cast pU
  obtain ⟨w,hw⟩ : (p:ℤ)∣(v:ℤ) := by exact_mod_cast pv
  obtain ⟨k,e⟩ := trace_second_order z (p-2)
  have pp2 := pp.two_le
  have ci : ((p-2:ℕ):ℤ)+2=p := by omega
  rw [Nat.sub_add_cancel pp2,ci,trp,norm] at e
  have div : (p:ℤ)*v∣(u:ℤ)^p-t^p := by
    refine ⟨-t^(p-2)+k*w,?_⟩
    rw [hw] at e ⊢
    dsimp only [t]; linear_combination e
  let : Fact p.Prime := ⟨pp⟩
  have d0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((dvd_mul_right (p:ℤ) (v:ℤ)).trans div)
  push_cast at d0
  rw [ZMod.pow_card, ZMod.pow_card] at d0
  have gap : (p:ℤ)∣(u:ℤ)-t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; exact d0
  have valuation := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp pp)
    (pp.odd_of_ne_two (by omega)) gap nz
  change emultiplicity (p:ℤ) D = 1 at valuation
  rw [← Nat.cast_one] at valuation
  obtain ⟨dD,nsq⟩ := emultiplicity_eq_coe.mp valuation
  rw [pow_one] at dD
  obtain ⟨W,hW⟩ := dD
  have pW : ¬(p:ℤ)∣W := by
    intro bad
    apply nsq
    change (p:ℤ)^2∣D
    rw [hW,sq]
    exact mul_dvd_mul_left _ bad
  have product : (v:ℤ)∣W*((u:ℤ)-t) := by
    rw [←fact,hW,mul_assoc] at div
    exact (mul_dvd_mul_iff_left (by exact_mod_cast pp.ne_zero : (p:ℤ)≠0)).mp div
  have nc : ¬v.Coprime W.natAbs := by
    intro h
    have e := Int.isCoprime_iff_nat_coprime.mpr (show (v:ℤ).natAbs.Coprime W.natAbs by simpa using h)
    exact ng (e.dvd_of_dvd_mul_left product)
  obtain ⟨q,hq,qv,qW⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
  have dW : (q:ℤ)∣W := Int.natAbs_dvd_natAbs.mp (by simpa using qW)
  have dD : (q:ℤ)∣D := hW ▸ dvd_mul_of_dvd_right dW (p:ℤ)
  have qU : ¬q∣u := fun h => (Nat.not_coprime_of_dvd_of_dvd hq.one_lt h qv) uv
  refine ⟨q,hq,qv,?_,fact ▸ dvd_mul_of_dvd_left dD _⟩
  intro h
  exact (not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp hq) h
    (by exact_mod_cast qU) (by exact_mod_cast (show ¬q∣p from fun d =>
      pW (((Nat.prime_dvd_prime_iff_eq hq pp).mp d) ▸ dW)))) dD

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

theorem large_quintic_factor_general {u v : ℕ} {t : ℤ} (hu : 0<u) (vp : 0<v) (uv : v≠u^2)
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

theorem large_quintic_factor {u v : ℕ} {t : ℤ} (hu : 0<u) (uv : (u:ℤ)^2<v)
    (eq : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5) : 1<(quinticFactor t v).natAbs :=
  by
  have h : u^2<v := by exact_mod_cast uv
  exact large_quintic_factor_general hu (by omega) h.ne' eq

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

abbrev EMod (q : ℕ) := QuadraticAlgebra (ZMod q) (-1) (-1)

def reduceE (q : ℕ) : E →+* EMod q where
  toFun z := ⟨z.re,z.im⟩
  map_one' := by ext <;> simp [show (1:E).re=1 by rfl,show (1:E).im=0 by rfl,show (1:EMod q).re=1 by rfl,show (1:EMod q).im=0 by rfl]
  map_zero' := by ext <;> simp [show (0:E).re=0 by rfl,show (0:E).im=0 by rfl,show (0:EMod q).re=0 by rfl,show (0:EMod q).im=0 by rfl]
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem quadratic_frobenius {q : ℕ} (hq : q.Prime) (z : EMod q) :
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

theorem signed_fifth_prime {u v : ℕ} (uv : u.Coprime v) (unram : ¬3∣u)
    (hu : 0<u) (vp : 0<v) (neq : v≠u^2) {z : E} (zn : z.norm=(v:ℤ)) (tz : tr (z^5)=(u:ℤ)^5) :
    ∃ r : ℕ, r.Prime ∧ r∣u ∧ (r=5 ∨ 15∣r-1 ∨ 15∣r+1) := by
  let t := tr z
  have e : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5 := by rw [←tz,trace_power_five,zn]
  let B := quinticFactor t v
  have big := large_quintic_factor_general hu vp neq e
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
    have ltN : u^2<v := by exact_mod_cast lt
    obtain ⟨r,hr,ru,rs⟩ := signed_fifth_prime uv (fun h => dn (hd ▸ dvd_pow h (by decide))) hu (by omega) ltN.ne' zn tz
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

namespace BealLayers.QuinticCubes

theorem order_on_signed_prime_power_layer {x y : ℤ} {b p k : ℕ} (L : SignedPowerLayer x y b (p^(k+1)))
    (pp : p.Prime) (p5 : 5≤p) :
    ∃ q : ℕ, q.Prime ∧ q∣L.v ∧ 6*p^(k+1)∣q-1 ∧
      orderOf ((L.u:ZMod q)*(tr L.z:ZMod q)⁻¹)=p^(k+1) := by
  let m := p^k
  let U := L.u^m
  let V := L.v^m
  let Z := L.z^m
  have mp : 0 < m := Nat.pow_pos pp.pos
  have hp : p^(k+1)=m*p := pow_succ _ _
  have expZ (a : ℤ) : a^(p^(k+1))=(a^m)^p :=
    (congrArg (a^·) hp).trans (pow_mul _ _ _)
  have expE (a : E) : a^(p^(k+1))=(a^m)^p :=
    (congrArg (a^·) hp).trans (pow_mul _ _ _)
  have norm : Z.norm=(V:ℤ) := by simp [Z,V,map_pow,L.norm]
  have trp : tr (Z^p)=(U:ℤ)^p := by
    calc tr (Z^p) = tr (L.z^(p^(k+1))) := congrArg tr (expE L.z).symm
         _ = _ := L.power_trace.trans (by simpa [U] using expZ (L.u:ℤ))
  have linear : x+y=(U:ℤ)^p := L.linear.trans (by simpa [U] using expZ (L.u:ℤ))
  have quad : x^2-x*y+y^2=(V:ℤ)^p := L.quadratic.trans (by simpa [V] using expZ (L.v:ℤ))
  have vp : 0<V := Nat.pow_pos L.v_pos
  have arch : U^2<2*V := signed_power_size vp (by omega) linear quad
  have v1 : 1<V := by
    by_contra! low
    have ev : V=1 := by omega
    have vl : L.v=1 := (Nat.pow_left_inj mp.ne').mp (by simpa only [one_pow] using ev)
    have uu : U=1 := by
      have un := Nat.pow_pos (n:=m) L.u_pos
      rw [ev] at arch
      dsimp [U] at *
      nlinarith
    have ul : L.u=1 := (Nat.pow_left_inj mp.ne').mp (by simpa only [one_pow] using uu)
    exact L.distinct (by rw [vl,ul]; norm_num)
  have no3 : ¬3∣U := fun h => L.no_three (Nat.prime_three.dvd_of_dvd_pow h)
  have cop : U.Coprime V := (L.cop.pow_left m).pow_right m
  have mark (q : ℕ) (hq : q.Prime) (qV : q∣V) := L.split q hq (hq.dvd_of_dvd_pow qV)
  obtain ⟨q,hq,qV,qno,qeq⟩ := norm_prime_on_trace_all pp p5 cop
    (Nat.pow_pos L.u_pos) arch v1 no3 mark norm trp
  have qv := hq.dvd_of_dvd_pow qV
  have qui := fun h => (Nat.not_coprime_of_dvd_of_dvd hq.one_lt h qv) L.cop
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨pp⟩
  have un : (L.u:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp qui
  have dm := trace_mod_norm L.z mp
  rw [L.norm] at dm
  have dmt := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((by exact_mod_cast qv : (q:ℤ)∣(L.v:ℤ)).trans dm)
  push_cast at dmt
  have same : (tr Z:ZMod q)=(tr L.z:ZMod q)^m := sub_eq_zero.mp dmt
  have ecast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qeq
  have ncast := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp qno
  dsimp only [U] at ecast ncast
  push_cast at ecast ncast
  rw [same] at ecast ncast
  have e := sub_eq_zero.mp ecast
  have tn : (tr L.z:ZMod q)≠0 := by
    intro zero
    rw [zero,zero_pow mp.ne',zero_pow pp.ne_zero] at e
    exact pow_ne_zero _ (pow_ne_zero _ un) e
  let r := (L.u:ZMod q)/(tr L.z:ZMod q)
  have rp : r^(p^(k+1))=1 := by
    rw [hp,pow_mul,show r=(L.u:ZMod q)/(tr L.z:ZMod q) from rfl,div_pow,div_pow,
      div_eq_iff (pow_ne_zero _ (pow_ne_zero _ tn)),one_mul,e]
  have neg : r^(p^k)≠1 := by
    intro hh
    apply ncast
    apply sub_eq_zero.mpr
    change ((L.u:ZMod q)/(tr L.z:ZMod q))^m=1 at hh
    rw [div_pow,div_eq_iff (pow_ne_zero _ tn),one_mul] at hh
    exact hh
  have ord : orderOf r=p^(k+1) := orderOf_eq_prime_pow neg rp
  have full := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (div_ne_zero un tn))
  have third := L.split q hq qv
  have qo : Odd q := hq.odd_of_ne_two (by rintro rfl; norm_num at third)
  have two : 2∣q-1 := by obtain ⟨j,hj⟩ := qo; omega
  have six := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd two third
  have c6 : (6:ℕ).Coprime p := (pp.coprime_iff_not_dvd.mpr (by
    intro h
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using h) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp h; omega)).symm
  exact ⟨q,hq,qv,(c6.pow_right _).mul_dvd_of_dvd_of_dvd six full,by simpa [r,div_eq_mul_inv] using ord⟩

/-- For each prime-power mark in the exponent of an unramified signed
cubic sum, the quadratic root supplies a prime congruent to one modulo
six times that entire prime power. -/
theorem signed_cubic_all_prime_power_marks {x y : ℤ} {b N p k : ℕ}
    (xn : x≠0) (yn : y≠0) (bb : 0<b) (xy : IsCoprime x y)
    (eq : x^3+y^3=(b:ℤ)^N) (no3 : ¬(3:ℤ)∣x+y) (pp : p.Prime) (p5 : 5≤p)
    (divide : p^(k+1)∣N) :
    ∃ q : ℕ, q.Prime ∧ q∣b ∧ 6*p^(k+1)∣q-1 := by
  obtain ⟨h,hh⟩ := divide
  let B := b^h
  have eq' : x^3+y^3=(B:ℤ)^(p^(k+1)) := by
    rw [eq,hh,Nat.mul_comm,pow_mul]; dsimp [B]
  have p6 : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro d
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using d) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp h; omega)
  obtain ⟨L⟩ := signed_power_layer xn yn (Nat.pow_pos bb (n:=h)) xy eq' no3
    (p6.pow_left _) ((pp.odd_of_ne_two (by omega)).pow)
  obtain ⟨q,qp,qv,qo,_⟩ := order_on_signed_prime_power_layer L pp p5
  exact ⟨q,qp,qp.dvd_of_dvd_pow (show q∣b^h by rw [L.base]; exact dvd_mul_of_dvd_right qv _),qo⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- Projection from an exponent layer to a positive divisor of that exponent. -/
def SignedPowerLayer.project {x y : ℤ} {b n d h : ℕ}
    (L : SignedPowerLayer x y b n) (nh : n=h*d) (hp : 0<h) :
    SignedPowerLayer x y (b^h) d where
  u := L.u^h
  v := L.v^h
  z := L.z^h
  u_pos := Nat.pow_pos L.u_pos
  v_pos := Nat.pow_pos L.v_pos
  cop := (L.cop.pow_left _).pow_right _
  no_three dv := L.no_three (Nat.prime_three.dvd_of_dvd_pow dv)
  base := (congrArg (·^h) L.base).trans (mul_pow _ _ _)
  linear := by simpa only [Nat.cast_pow,←pow_mul,←nh] using L.linear
  quadratic := by simpa only [Nat.cast_pow,←pow_mul,←nh] using L.quadratic
  distinct e := L.distinct ((Nat.pow_left_inj hp.ne').mp (e.trans (pow_right_comm _ _ _)))
  norm := by rw [map_pow,L.norm,Nat.cast_pow]
  power_trace := by simpa only [Nat.cast_pow,←pow_mul,←nh] using L.power_trace
  split q hq dv := L.split q hq (hq.dvd_of_dvd_pow dv)

private theorem collect_marks {d v : ℕ} (dc : d.Coprime 6) (d1 : 1<d)
    (vp : 0<v) (marks : ∀ p k : ℕ, p.Prime → 5≤p → p^(k+1)∣d →
      ∃ q : ℕ, q.Prime ∧ q∣v ∧ 6*p^(k+1)∣q-1) :
    6*d∣v.primeFactors.lcm (fun q => q-1) ∧ 6*d < ∏ q ∈ v.primeFactors, q := by
  let c := v.primeFactors.lcm (fun q => q-1)
  have large (p : ℕ) (pp : p.Prime) (pd : p∣d) : 5≤p := by
    by_contra! hi
    have p2 := pp.two_le
    interval_cases p
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) pd (by decide)) dc
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) pd (by decide)) dc
    · norm_num at pp
  have order (p k : ℕ) (pp : p.Prime) (pd : p^(k+1)∣d) :
      ∃ q∈v.primeFactors, 6*p^(k+1)∣q-1 := by
    have dp : p∣d := (dvd_pow_self p (by omega : k+1≠0)).trans pd
    obtain ⟨q,hq,qv,qo⟩ := marks p k pp (large p pp dp) pd
    exact ⟨q,hq.mem_primeFactors qv vp.ne',qo⟩
  have dc' : d∣c := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp pd
    obtain _|k := k
    · simp
    obtain ⟨q,qv,qo⟩ := order p k pp pd
    exact ((dvd_mul_left (p^(k+1)) 6).trans qo).trans (Finset.dvd_lcm qv)
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have pd1 : p^(0+1)∣d := by simpa using pd
  obtain ⟨q,qv,qo⟩ := order p 0 pp pd1
  have sc : 6∣c := ((dvd_mul_right 6 (p^(0+1))).trans qo).trans (Finset.dvd_lcm qv)
  have full := dc.symm.mul_dvd_of_dvd_of_dvd sc dc'
  have pos (r : ℕ) (hr : r∈v.primeFactors) : 0<r-1 := by
    have := (Nat.prime_of_mem_primeFactors hr).one_lt
    omega
  refine ⟨full,?_⟩
  apply lt_of_le_of_lt (Nat.le_of_dvd (Finset.prod_pos pos)
    (full.trans (v.primeFactors.lcm_dvd_prod (fun r => r-1))))
  exact Finset.prod_lt_prod_of_nonempty pos (fun r hr => Nat.sub_lt (Nat.pos_of_mem_primeFactors hr)
    (by decide : 0<1)) ⟨q,qv⟩

/-- All prime-power exponent marks collect in the least common multiple belonging
to the single quadratic norm factor, even if one prime supplies several orders. -/
theorem signed_layer_exponent_bound {x y : ℤ} {b n d : ℕ}
    (L : SignedPowerLayer x y b n) (np : 0<n) (dc : d.Coprime 6) (d1 : 1<d) (dd : d∣n) :
    6*d∣L.v.primeFactors.lcm (fun q => q-1) ∧ 6*d < ∏ q ∈ L.v.primeFactors, q := by
  apply collect_marks dc d1 L.v_pos
  intro p k pp p5 pk
  obtain ⟨h,hh⟩ := pk.trans dd
  have hp : 0<h := Nat.pos_of_ne_zero (fun eq0 => np.ne' (by simpa [eq0] using hh))
  let S := L.project (hh.trans (Nat.mul_comm _ _)) hp
  obtain ⟨q,qp,qv,qo,-⟩ := order_on_signed_prime_power_layer S pp p5
  exact ⟨q,qp,qp.dvd_of_dvd_pow qv,qo⟩

/-- A reduced signed cubic sum of exponent coprime to six forces its quadratic
factor root to exceed six times that exponent already in its squarefree kernel. -/
theorem signed_cubic_exponent_bound {x y : ℤ} {b n : ℕ}
    (xn : x≠0) (yn : y≠0) (bb : 0<b) (xy : IsCoprime x y)
    (eq : x^3+y^3=(b:ℤ)^n) (no3 : ¬(3:ℤ)∣x+y) (nc : n.Coprime 6) (n1 : 1<n) :
    ∃ u v : ℕ, b=u*v ∧ x+y=(u:ℤ)^n ∧ x^2-x*y+y^2=(v:ℤ)^n ∧ u.Coprime v ∧
      (6*n∣v.primeFactors.lcm (fun q => q-1)) ∧ 6*n < ∏ q ∈ v.primeFactors, q ∧
      6*n<v := by
  have no2 : ¬2∣n := fun d =>
    (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) d (by decide)) nc
  obtain ⟨L⟩ := signed_power_layer xn yn bb xy eq no3 nc (by exact Nat.odd_iff.mpr (by omega))
  obtain ⟨a,c⟩ := signed_layer_exponent_bound L (by omega) nc n1 dvd_rfl
  exact ⟨L.u,L.v,L.base,L.linear,L.quadratic,L.cop,a,c,
    c.trans_le (Nat.le_of_dvd L.v_pos L.v.prod_primeFactors_dvd)⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem signed_layer_weighted_bound {x y : ℤ} {b n d : ℕ}
    (L : SignedPowerLayer x y b n) (np : 0<n) (dc : d.Coprime 6) (d1 : 1<d) (dd : d∣n) :
    d∣L.v.primeFactors.lcm (fun q => (q-1)/6) ∧
      (6^L.v.primeFactors.card*d∣∏ q ∈ L.v.primeFactors, (q-1)) ∧
      6^L.v.primeFactors.card*d < ∏ q ∈ L.v.primeFactors, q := by
  let s := L.v.primeFactors
  let c := s.lcm (fun q => (q-1)/6)
  have split (q : ℕ) (hq : q∈s) : 6∣q-1 := by
    have qp := Nat.prime_of_mem_primeFactors hq
    have third := L.split q qp (Nat.dvd_of_mem_primeFactors hq)
    have odd := qp.odd_of_ne_two (by rintro rfl; norm_num at third)
    have two : 2∣q-1 := by obtain ⟨j,hj⟩ := odd; omega
    exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd two third
  have eq (q : ℕ) (hq : q∈s) : 6*((q-1)/6)=q-1 := Nat.mul_div_cancel' (split q hq)
  obtain ⟨full,rad⟩ := signed_layer_exponent_bound L np dc d1 dd
  have big : s.lcm (fun q => q-1)∣6*c := by
    apply Finset.lcm_dvd
    intro q hq
    rw [←eq q hq]
    exact Nat.mul_dvd_mul_left 6 (Finset.dvd_lcm hq)
  have use : d∣c := (Nat.mul_dvd_mul_iff_left (by decide : 0<6)).mp (full.trans big)
  have transform : ∏ q ∈ s, (q-1) = 6^s.card*(∏ q ∈ s, (q-1)/6) := by
    calc _ = ∏ q ∈ s, 6*((q-1)/6) := Finset.prod_congr rfl (fun q hq => (eq q hq).symm)
         _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have dp : 6^s.card*d ∣ ∏ q ∈ s, (q-1) := by
    rw [transform]
    exact Nat.mul_dvd_mul_left _ (use.trans (s.lcm_dvd_prod _))
  refine ⟨use,dp,?_⟩
  have pos (q : ℕ) (hq : q∈s) : 0<q-1 := by
    have := (Nat.prime_of_mem_primeFactors hq).one_lt
    omega
  have nonempty : s.Nonempty := by
    by_contra! h
    change 6*d<∏ q ∈ s, q at rad
    rw [h,Finset.prod_empty] at rad
    omega
  apply lt_of_le_of_lt (Nat.le_of_dvd (Finset.prod_pos pos) dp)
  exact Finset.prod_lt_prod_of_nonempty pos (fun q hq =>
    Nat.sub_lt (Nat.pos_of_mem_primeFactors hq) (by decide : 0<1)) nonempty

/-- In the unramified chamber, every distinct prime in the quadratic root contributes
a factor of six to the necessary squarefree base height. -/
theorem signed_cubic_weighted_exponent_bound {x y : ℤ} {b n : ℕ}
    (xn : x≠0) (yn : y≠0) (bb : 0<b) (xy : IsCoprime x y)
    (eq : x^3+y^3=(b:ℤ)^n) (no3 : ¬(3:ℤ)∣x+y) (nc : n.Coprime 6) (n1 : 1<n) :
    ∃ u v : ℕ, b=u*v ∧ x+y=(u:ℤ)^n ∧ x^2-x*y+y^2=(v:ℤ)^n ∧ u.Coprime v ∧
      (n∣v.primeFactors.lcm (fun q => (q-1)/6)) ∧
      6^v.primeFactors.card*n < ∏ q ∈ v.primeFactors, q := by
  have no2 : ¬2∣n := fun d =>
    (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) d (by decide)) nc
  obtain ⟨L⟩ := signed_power_layer xn yn bb xy eq no3 nc (Nat.odd_iff.mpr (by omega))
  obtain ⟨a,-,c⟩ := signed_layer_weighted_bound L (by omega) nc n1 dvd_rfl
  exact ⟨L.u,L.v,L.base,L.linear,L.quadratic,L.cop,a,c⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The odd trace divided by its linear factor, expanded modulo the square
of the initial trace. -/
theorem odd_trace_factor (z : E) (n : ℕ) : ∃ j : ℤ,
    tr (z^(2*n+1))=tr z*((2*n+1:ℤ)*(-z.norm)^n+(tr z)^2*j) := by
  let P (n : ℕ) := ∃ k j : ℤ, tr (z^(2*n))=2*(-z.norm)^n+(tr z)^2*k ∧
    tr (z^(2*n+1))=tr z*((2*n+1:ℤ)*(-z.norm)^n+(tr z)^2*j)
  suffices P n by obtain ⟨-,j,-,h⟩ := this; exact ⟨j,h⟩
  induction n with
  | zero =>
    refine ⟨0,0,?_,?_⟩ <;> norm_num [show tr (1:E)=2 by rfl]
  | succ n ih =>
    obtain ⟨k,j,he,ho⟩ := ih
    let K := (2*n+1:ℤ)*(-z.norm)^n+(tr z)^2*j-z.norm*k
    refine ⟨K,K-z.norm*j,?_,?_⟩
    · have recu := trace_recurrence z (2*n)
      rw [he,ho] at recu
      change tr (z^(2*(n+1)))=_
      rw [show 2*(n+1)=2*n+2 by omega,recu]; dsimp [K]; rw [pow_succ]; ring
    · have re0 := trace_recurrence z (2*n)
      have re1 := trace_recurrence z (2*n+1)
      change tr (z^(2*n+3))=tr z*tr (z^(2*n+2))-z.norm*tr (z^(2*n+1)) at re1
      rw [re0,he,ho] at re1
      change tr (z^(2*(n+1)+1))=_
      rw [show 2*(n+1)+1=2*n+3 by omega,re1]; dsimp [K]; rw [pow_succ]; ring

private theorem trace_cofactor_large {u v p : ℕ} {z : E} (p5 : 5≤p)
    (u2 : 2≤u) (small : v<u^2) (zn : z.norm=(v:ℤ)) (R : ℤ)
    (e : (u:ℤ)^p=tr z*R) : p<R.natAbs := by
  have tb := trace_norm_bound z
  rw [zn] at tb
  have su : (v:ℤ)<(u:ℤ)^2 := by exact_mod_cast small
  have lt : (tr z).natAbs<2*u := by
    have nn : (0:ℤ)≤|(tr z)| := abs_nonneg _
    have sqA := sq_abs (tr z)
    have : |tr z|<2*(u:ℤ) := by nlinarith
    exact_mod_cast (by simpa using this : ((tr z).natAbs:ℤ)<2*(u:ℤ))
  have prod : u^p=(tr z).natAbs*R.natAbs := by
    simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs e
  have base (i : ℕ) : 2*(i+5)≤(2:ℕ)^(i+4) := by
    induction i with
    | zero => decide
    | succ i ih =>
      change 2*(i+6)≤2^(i+5)
      rw [show i+5=(i+4)+1 by omega,pow_succ]
      omega
  obtain ⟨i,hi⟩ : ∃ i : ℕ, p=i+5 := ⟨p-5,by omega⟩
  have exp : 2*p≤u^(i+4) := (hi ▸ base i).trans (Nat.pow_le_pow_left u2 _)
  by_contra! smallR
  have order : (tr z).natAbs*R.natAbs ≤ (tr z).natAbs*p := Nat.mul_le_mul_left _ smallR
  have strict := Nat.mul_lt_mul_of_pos_right lt (by omega : 0<p)
  have pw : u^p=u^(i+4)*u := by rw [hi,pow_succ]
  have bound := Nat.mul_le_mul_right u exp
  nlinarith

/-- In the positive-sum chamber the linear root contains a prime missing
from the initial trace of each prime-exponent layer. -/
theorem primitive_linear_trace_prime {u v p : ℕ} {z : E} (pp : p.Prime)
    (p5 : 5≤p) (u2 : 2≤u) (small : v<u^2) (uv : u.Coprime v)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) :
    ∃ r : ℕ, r.Prime ∧ r∣u ∧ ¬(r:ℤ)∣tr z := by
  obtain ⟨i,hi⟩ := pp.odd_of_ne_two (by omega)
  have ii : 2*i+1=p := by omega
  have ci : (2*i+1:ℤ)=p := by exact_mod_cast ii
  obtain ⟨j,eq⟩ := odd_trace_factor z i
  rw [ii,ci,trp,norm] at eq
  let R := (p:ℤ)*(-(v:ℤ))^i+(tr z)^2*j
  change (u:ℤ)^p=tr z*R at eq
  have big := trace_cofactor_large p5 u2 small norm R eq
  have factor : u^p=(tr z).natAbs*R.natAbs := by
    simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs eq
  have on_u (r : ℕ) (hr : r.Prime) (hR : r∣R.natAbs) : r∣u :=
    hr.dvd_of_dvd_pow (factor ▸ dvd_mul_of_dvd_right hR _)
  by_contra! none
  have only (r : ℕ) (hr : r.Prime) (hR : r∣R.natAbs) : r=p := by
    have ru := on_u r hr hR
    have rt := none r hr ru
    have rR : (r:ℤ)∣R := Int.natAbs_dvd_natAbs.mp (by simpa using hR)
    have rv : ¬r∣v := fun dv => (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru dv) uv
    have pri := Nat.prime_iff_prime_int.mp hr
    have dt : (r:ℤ)∣(tr z)^2*j := dvd_mul_of_dvd_left (rt.trans (dvd_pow_self _ (by decide : 2≠0))) _
    have dp : (r:ℤ)∣(p:ℤ)*(-(v:ℤ))^i := by
      dsimp only [R] at rR
      exact (dvd_add_left dt).mp rR
    rcases pri.dvd_mul.mp dp with d|d
    · exact (Nat.prime_dvd_prime_iff_eq hr pp).mp (by exact_mod_cast d)
    · exact False.elim (rv (by exact_mod_cast (dvd_neg.mp (pri.dvd_of_dvd_pow d))))
  obtain ⟨r,hr,hrR⟩ := Nat.exists_prime_and_dvd (by omega : R.natAbs≠1)
  obtain rfl := only r hr hrR
  have pt := none r hr (on_u r hr hrR)
  have pu := on_u r hr hrR
  have pv : ¬r∣v := fun dv => (Nat.not_coprime_of_dvd_of_dvd hr.one_lt pu dv) uv
  obtain ⟨h,hh⟩ := hrR
  have h1 : h≠1 := by rintro rfl; omega
  obtain ⟨s,hs,sh⟩ := Nat.exists_prime_and_dvd h1
  have sr := only s hs (hh ▸ dvd_mul_of_dvd_right sh _)
  subst s
  have sqR : r^2∣R.natAbs := by rw [hh,sq]; exact Nat.mul_dvd_mul_left _ sh
  have rR : (r:ℤ)^2∣R := Int.natAbs_dvd_natAbs.mp (by simpa using sqR)
  have tsq : (r:ℤ)^2∣(tr z)^2*j := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pt _) _
  have dp : (r:ℤ)^2∣(r:ℤ)*(-(v:ℤ))^i := (dvd_add_left tsq).mp rR
  rw [sq] at dp
  have d := (mul_dvd_mul_iff_left (by exact_mod_cast hr.ne_zero : (r:ℤ)≠0)).mp dp
  exact pv (by exact_mod_cast (dvd_neg.mp ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow d)))

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The exact order at a prime-power level in the norm-one group of a
reduced Eisenstein algebra divides the signed predecessor of the prime. -/
theorem quadratic_ratio_order_power {p k r : ℕ} (pp : p.Prime) (po : Odd p) (hr : r.Prime)
    (r3 : r≠3) {z : EMod r} (zu : IsUnit z)
    (zero : z^(p^(k+1))+(star z)^(p^(k+1))=0)
    (diff : z^(p^k)+(star z)^(p^k)≠0) :
    (r%3=1 ∧ p^(k+1)∣r-1) ∨ (r%3=2 ∧ p^(k+1)∣r+1) := by
  let : Fact p.Prime := ⟨pp⟩
  let U := zu.unit
  let W : (EMod r)ˣ := -U/star U
  have Uval : (U:EMod r)=z := zu.unit_spec
  have scale : W*star U= -U := by simp [W]
  have test (m : ℕ) (odd : Odd m) : W^m=1 ↔ z^m+(star z)^m=0 := by
    constructor
    · intro e
      have raw := congrArg (fun V : (EMod r)ˣ => V^m) scale
      simp only [mul_pow,e,one_mul,odd.neg_pow] at raw
      have s := congrArg (fun V : (EMod r)ˣ => (V:EMod r)) raw
      change (star (U:EMod r))^m= -(U:EMod r)^m at s
      rw [Uval] at s
      rw [s,add_neg_cancel]
    · intro e
      apply mul_right_cancel (b:=(star U)^m)
      rw [←mul_pow,scale,one_mul,odd.neg_pow]
      apply Units.ext
      change -((U:EMod r)^m)=(star (U:EMod r))^m
      rw [Uval]
      linear_combination -e
  have ord := orderOf_eq_prime_pow (mt (test _ po.pow).mp diff) ((test _ po.pow).mpr zero)
  have sW : star W=W⁻¹ := by
    have sn (V : (EMod r)ˣ) : star (-V)= -star V := by
      apply Units.ext
      change star (-(V:EMod r))= -star (V:EMod r)
      rw [star_neg]
    simp only [W,star_div,sn,star_star,neg_div,inv_neg,inv_div]
  have nd : ¬3∣r := fun h => r3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h).symm)
  have hmod : r%3=1 ∨ r%3=2 := by omega
  have fr := quadratic_frobenius hr (W:EMod r)
  rcases hmod with h|h
  · left
    refine ⟨h,?_⟩
    have he : W^r=W := Units.ext (fr.1 h)
    have ep : W^(r-1)=1 := by
      apply mul_right_cancel (b:=W)
      rw [one_mul,←pow_succ,Nat.sub_add_cancel (by have := hr.two_le; omega),he]
    exact ord ▸ orderOf_dvd_of_pow_eq_one ep
  · right
    refine ⟨h,?_⟩
    have he : W^r=star W := Units.ext (fr.2 h)
    have ep : W^(r+1)=1 := by rw [pow_succ,he,sW,inv_mul_cancel]
    exact ord ▸ orderOf_dvd_of_pow_eq_one ep

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem positive_chamber {x y : ℤ} {b n : ℕ} (L : SignedPowerLayer x y b n)
    (xp : 0<x) (yp : 0<y) : 2≤L.u ∧ L.v<L.u^2 := by
  constructor
  · by_contra! low
    have pos := L.u_pos
    have one : L.u=1 := by omega
    have eq := L.linear
    rw [one,Nat.cast_one,one_pow] at eq
    omega
  · have less : (L.v:ℤ)^n < ((L.u:ℤ)^2)^n := by
      rw [pow_right_comm,←L.linear,←L.quadratic]
      nlinarith [mul_pos xp yp]
    have ln : L.v^n<(L.u^2)^n := by exact_mod_cast less
    by_contra! big
    exact (Nat.pow_le_pow_left big n).not_gt ln

/-- A second, disjoint prime of full prime-power order occurs in the
linear root of a primitive positive sum of two cubes. Its sign is determined
by its splitting in the Eisenstein integers. -/
theorem positive_linear_order_on_layer {x y : ℤ} {b p k : ℕ}
    (L : SignedPowerLayer x y b (p^(k+1))) (xp : 0<x) (yp : 0<y) (pp : p.Prime) (p5 : 5≤p) :
    ∃ r : ℕ, r.Prime ∧ r∣L.u ∧
      ((r%3=1 ∧ 6*p^(k+1)∣r-1) ∨ (r%3=2 ∧ 6*p^(k+1)∣r+1)) := by
  let m := p^k
  let U := L.u^m
  let V := L.v^m
  let Z := L.z^m
  have mp : 0 < m := Nat.pow_pos pp.pos
  have pk : p^(k+1)=m*p := pow_succ _ _
  have powE (z : E) : z^(p^(k+1))=(z^m)^p := (congrArg (z^·) pk).trans (pow_mul _ _ _)
  have powZ (a : ℤ) : a^(p^(k+1))=(a^m)^p := (congrArg (a^·) pk).trans (pow_mul _ _ _)
  have norm : Z.norm=(V:ℤ) := by simp [Z,V,map_pow,L.norm]
  have trp : tr (Z^p)=(U:ℤ)^p := by
    calc tr (Z^p)=tr (L.z^(p^(k+1))) := congrArg tr (powE L.z).symm
         _ = _ := L.power_trace.trans (by simpa [U] using powZ (L.u:ℤ))
  obtain ⟨u2,vsmall⟩ := positive_chamber L xp yp
  have U2 : 2≤U := u2.trans (Nat.le_of_dvd (Nat.pow_pos L.u_pos) (dvd_pow_self _ mp.ne'))
  have sm : V<U^2 := (Nat.pow_lt_pow_left vsmall mp.ne').trans_eq (pow_right_comm _ _ _)
  have cop : U.Coprime V := (L.cop.pow_left m).pow_right m
  obtain ⟨r,hr,rU,nt⟩ := primitive_linear_trace_prime pp p5 U2 sm cop norm trp
  have ru := hr.dvd_of_dvd_pow rU
  have r3 : r≠3 := by rintro rfl; exact L.no_three ru
  let : Fact r.Prime := ⟨hr⟩
  have nv : (L.v:ZMod r)≠0 := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru ((ZMod.natCast_eq_zero_iff _ _).mp h)) L.cop
  have unit : IsUnit (reduceE r L.z) := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    rw [reduced_norm,L.norm,Int.cast_natCast]
    exact isUnit_iff_ne_zero.mpr nv
  have sum : (reduceE r L.z)^(p^(k+1))+(star (reduceE r L.z))^(p^(k+1))=0 := by
    have h := reduced_trace r (L.z^(p^(k+1)))
    rw [map_pow,star_pow,L.power_trace,Int.cast_pow,Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).mpr ru,zero_pow (pow_ne_zero _ pp.ne_zero),map_zero] at h
    exact h
  have nz : (reduceE r L.z)^m+(star (reduceE r L.z))^m≠0 := by
    have h := reduced_trace r (L.z^m)
    rw [map_pow,star_pow] at h
    rw [h]; intro e
    apply nt
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact QuadraticAlgebra.algebraMap_inj.mp (e.trans (map_zero _).symm)
  have c6 : (6:ℕ).Coprime p := (pp.coprime_iff_not_dvd.mpr (by
    intro d
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using d) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp h; omega)).symm
  have pbig : 5≤p^(k+1) := p5.trans (Nat.le_of_dvd (Nat.pow_pos pp.pos)
    (dvd_pow_self _ (by omega : k+1≠0)))
  refine ⟨r,hr,ru,?_⟩
  rcases quadratic_ratio_order_power pp (pp.odd_of_ne_two (by omega)) hr r3 unit sum nz with
    ⟨h,rd⟩ | ⟨h,rd⟩
  · left; refine ⟨h,(c6.pow_right _).mul_dvd_of_dvd_of_dvd ?_ rd⟩
    have odd := hr.odd_of_ne_two (by rintro rfl; norm_num at h)
    obtain ⟨j,hj⟩ := odd
    omega
  · right; refine ⟨h,(c6.pow_right _).mul_dvd_of_dvd_of_dvd ?_ rd⟩
    have odd := hr.odd_of_ne_two (by rintro rfl; have := Nat.le_of_dvd (by decide : 0<2+1) rd; omega)
    obtain ⟨j,hj⟩ := odd
    omega

end BealLayers.QuinticCubes

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private theorem odd_trace_dvd (z : E) {n : ℕ} (od : Odd n) : tr z ∣ tr (z^n) := by
  obtain ⟨k,hk⟩ := od
  obtain ⟨w,hw⟩ := odd_trace_factor z k
  rw [show n=2*k+1 by omega]
  exact ⟨_,hw⟩

private theorem singleton_trace_unit {u v p ℓ t : ℕ} {z : E} (pp : p.Prime)
    (pg : 5≤p) (ug : 2≤u) (small : v<u^2) (co : u.Coprime v) (lp : ℓ.Prime)
    (lf : u^p=ℓ^t) (zn : z.norm=(v:ℤ)) (trace : tr (z^p)=(u:ℤ)^p) :
    (tr z).natAbs=1 := by
  obtain ⟨s,sp,su,sz⟩ := primitive_linear_trace_prime pp pg ug small co zn trace
  have sv : s ∣ ℓ^t := lf ▸ dvd_pow su pp.ne_zero
  obtain rfl := (Nat.prime_dvd_prime_iff_eq sp lp).mp (sp.dvd_of_dvd_pow sv)
  have td := odd_trace_dvd z (pp.odd_of_ne_two (by omega))
  rw [trace] at td
  have d : (tr z).natAbs ∣ s^t := by
    rw [← lf]
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr td
  obtain ⟨a,_,aa⟩ := (Nat.dvd_prime_pow sp).mp d
  by_cases zero : a=0
  · simpa [zero] using aa
  · have bad : s ∣ (tr z).natAbs := aa ▸ dvd_pow_self s zero
    exact (sz (Int.natAbs_dvd_natAbs.mp (by simpa using bad))).elim

private theorem positive_signed_layer {U V C r n : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rp : 0<r) (eq : U^3+V^3=C^r) (no3 : ¬3∣U+V)
    (nc : n.Coprime 6) (od : Odd n) (nr : n∣r) :
    Nonempty (SignedPowerLayer (U:ℤ) (V:ℤ) (C^(r/n)) n) := by
  have cp : 0<C := by
    by_contra! h
    rw [Nat.le_zero.mp h,zero_pow rp.ne'] at eq
    have hp := pow_pos up 3
    omega
  have e : U^3+V^3=(C^(r/n))^n := by rwa [← pow_mul,Nat.div_mul_cancel nr]
  exact signed_power_layer (by exact_mod_cast up.ne') (by exact_mod_cast vp.ne')
    (pow_pos cp _) (co.cast (R:=ℤ)) (by exact_mod_cast e) (by exact_mod_cast no3) nc od

private theorem prime_coprime_six {p : ℕ} (pp : p.Prime) (pg : 5≤p) : p.Coprime 6 :=
  pp.coprime_iff_not_dvd.mpr (by
    intro h
    rw [show 6=2*3 by decide] at h
    rcases pp.dvd_mul.mp h with e | e
    · have := Nat.le_of_dvd (by decide : 0<2) e; omega
    · have := Nat.le_of_dvd (by decide : 0<3) e; omega)

private theorem unramified_three {U V ℓ t : ℕ} (lp : ℓ.Prime) (l3 : ℓ≠3)
    (lf : U+V=ℓ^t) : ¬3∣U+V := by
  intro d
  rw [lf] at d
  exact l3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three lp).mp
    (Nat.prime_three.dvd_of_dvd_pow d)).symm

private theorem trace_unit_sign {T : ℤ} (unit : T.natAbs=1) : T=1 ∨ T= -1 := by
  cases T <;> simp_all

/-- On any unramified prime-power linear factor, every prime exponent
at least five has an Eisenstein root of trace plus or minus one. The
same sign also determines the linear factor modulo the squared norm. -/
theorem unramified_prime_power_line_unit_trace {U V C r p ℓ t : ℕ} (up : 0<U)
    (vp : 0<V) (co : U.Coprime V) (rp : 0<r) (eq : U^3+V^3=C^r)
    (lp : ℓ.Prime) (l3 : ℓ≠3) (lf : U+V=ℓ^t) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    ∃ (z : E) (u v : ℕ), U+V=u^p ∧ C^(r/p)=u*v ∧ z.norm=(v:ℤ) ∧
      (U:ℤ)^2-U*V+(V:ℤ)^2=(v:ℤ)^p ∧ tr (z^p)=(ℓ:ℤ)^t ∧
      (tr z=1 ∨ tr z= -1) ∧ 4*(v:ℤ)=1+3*z.im^2 ∧
      (ℓ:ℤ)^t ≡ tr z*(1-(p:ℤ)*v) [ZMOD (v:ℤ)^2] := by
  have od := pp.odd_of_ne_two (by omega)
  obtain ⟨S⟩ := positive_signed_layer up vp co rp eq (unramified_three lp l3 lf)
    (prime_coprime_six pp pg) od pr
  obtain ⟨ug,sm⟩ := positive_chamber S (by exact_mod_cast up) (by exact_mod_cast vp)
  have lin : U+V=S.u^p := by exact_mod_cast S.linear
  have lpow := lin.symm.trans lf
  have tpow : tr (S.z^p)=(ℓ:ℤ)^t := S.power_trace.trans (by exact_mod_cast lpow)
  have unit := singleton_trace_unit pp pg ug sm S.cop lp lpow S.norm S.power_trace
  have sign := trace_unit_sign unit
  have bound : 4*(S.v:ℤ)=1+3*S.z.im^2 := by
    have no := S.norm
    have sq : (tr S.z)^2=1 := by rcases sign with h|h <;> rw [h] <;> norm_num
    rw [eis_norm] at no
    dsimp [tr] at sq
    nlinarith only [sq,no]
  refine ⟨S.z,S.u,S.v,lin,S.base,S.norm,S.quadratic,tpow,sign,bound,?_⟩
  obtain ⟨j,hj⟩ := trace_second_order S.z (p-2)
  rw [show p-2+2=p by omega,tpow,S.norm] at hj
  have c : ((p-2:ℕ):ℤ)+2=p := by omega
  rw [c] at hj
  have od2 : Odd (p-2) := by obtain ⟨k,hk⟩ := od; exact ⟨k-1,by omega⟩
  have sg (i : ℕ) (hi : Odd i) : (tr S.z)^i=tr S.z := by
    rcases sign with h | h
    · simp [h]
    · simp [h,hi.neg_one_pow]
  rw [sg p od, sg (p-2) od2] at hj
  exact Int.modEq_iff_dvd.mpr ⟨-j,by linear_combination -hj⟩

private theorem positive_trace_cannot_repeat {v p : ℕ} {z : E} (pp : p.Prime)
    (pg : 5≤p) (vg : 2<v) (norm : z.norm=(v:ℤ)) (unit : tr z=1)
    (next : (tr (z^p)).natAbs=1) : False := by
  have equal : tr (z^p)=1 := by
    rcases trace_unit_sign next with same | neg
    · exact same
    · have h := trace_mod_norm z pp.pos
      rw [norm,neg,unit,one_pow] at h
      have h2 : (v:ℤ) ∣ (2:ℤ) := dvd_neg.mp (by norm_num at h ⊢; exact h)
      have large := Nat.le_of_dvd (by decide : 0<2) (by exact_mod_cast h2 : v∣2)
      omega
  obtain ⟨j,hj⟩ := trace_second_order z (p-2)
  rw [show p-2+2=p by omega,equal,unit,one_pow,one_pow,norm,
    show ((p-2:ℕ):ℤ)+2=p by omega, mul_one] at hj
  have dv : (v:ℤ) ∣ (p:ℤ) := by
    refine ⟨j,?_⟩
    apply mul_right_cancel₀ (show (v:ℤ)≠0 by exact_mod_cast (by omega : v≠0))
    linear_combination hj
  have vp := (Nat.dvd_prime pp).mp (by exact_mod_cast dv : v∣p)
  obtain rfl := vp.resolve_left (by omega)
  apply unequal_at_exponent (u:=1) pp pg (by simp) (by omega) dvd_rfl norm
    (by simpa using equal)
  simpa using unit

/-- A prime Eisenstein power of high enough degree cannot have unit trace
if the original trace is a unit and the norm exceeds two. -/
theorem prime_eisenstein_power_no_nested_unit_trace {v p : ℕ} {z : E} (pp : p.Prime)
    (pg : 5≤p) (vg : 2<v) (norm : z.norm=(v:ℤ)) (unit : (tr z).natAbs=1) :
    (tr (z^p)).natAbs≠1 := by
  intro next
  rcases trace_unit_sign unit with pos | neg
  · exact positive_trace_cannot_repeat pp pg vg norm pos next
  · have trneg (w : E) : tr (-w)= -tr w := by
      simp [tr,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg]
      ring
    have nn : (-z).norm=(v:ℤ) := by
      rw [← norm,eis_norm,eis_norm]
      simp [QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg]
    exact positive_trace_cannot_repeat pp pg vg nn (by rw [trneg,neg]; norm_num)
      (by rwa [(pp.odd_of_ne_two (by omega : p≠2)).neg_pow,trneg,Int.natAbs_neg])

/-- A single unramified linear prime cannot support two prime exponent
steps of degree at least five, including two repetitions of one prime. -/
theorem unramified_prime_power_line_no_composite_pair {U V C r p q ℓ t : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rp : 0<r)
    (lp : ℓ.Prime) (l3 : ℓ≠3) (lf : U+V=ℓ^t)
    (pp : p.Prime) (pg : 5≤p) (qq : q.Prime) (qg : 5≤q) (pr : p*q∣r) :
    U^3+V^3≠C^r := by
  intro eq
  have po := pp.odd_of_ne_two (by omega)
  have qo := qq.odd_of_ne_two (by omega)
  obtain ⟨S⟩ := positive_signed_layer up vp co rp eq (unramified_three lp l3 lf)
    ((prime_coprime_six pp pg).mul_left (prime_coprime_six qq qg)) (po.mul qo) pr
  obtain ⟨ug,sm⟩ := positive_chamber S (by exact_mod_cast up) (by exact_mod_cast vp)
  have lin : U+V=S.u^(p*q) := by exact_mod_cast S.linear
  have lpow : (S.u^p)^q=ℓ^t := by rw [←pow_mul,←lin,lf]
  have zpow : tr ((S.z^p)^q)=((S.u^p:ℕ):ℤ)^q := by
    rw [←pow_mul,Nat.cast_pow,←pow_mul,S.power_trace]
  have norm : (S.z^p).norm=((S.v^p:ℕ):ℤ) := by rw [map_pow,S.norm,Nat.cast_pow]
  have ug2 : 2≤S.u^p := ug.trans (by
    simpa only [pow_one] using (Nat.pow_le_pow_right S.u_pos (show 1≤p by omega)))
  have sm2 : S.v^p < (S.u^p)^2 := by rw [pow_right_comm]; exact Nat.pow_lt_pow_left sm pp.ne_zero
  have next := singleton_trace_unit qq qg ug2 sm2 ((S.cop.pow_left p).pow_right p)
    lp lpow norm zpow
  have div := Int.natAbs_dvd_natAbs.mpr (odd_trace_dvd S.z po)
  rw [next] at div
  have vg : 2<S.v := by
    have pq3 : 3≤p*q := by nlinarith
    have h := signed_power_size S.v_pos pq3 S.linear S.quadratic
    nlinarith only [h,ug]
  exact prime_eisenstein_power_no_nested_unit_trace pp pg vg S.norm (Nat.dvd_one.mp div) next

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- At a place of the norm, the trace is the unique compatible p-th root
of the powered trace whenever the residue field has no nontrivial p-th
roots of unity. -/
theorem trace_unit_root_mod_prime {u v p q : ℕ} (z : E) (norm : z.norm=(v:ℤ))
    (lin : tr (z^p)=(u:ℤ)^p) (pp : 0<p) (qq : q.Prime) (qv : q∣v)
    (unit : tr z=1 ∨ tr z= -1) (uni : p.Coprime (q-1)) :
    ¬q∣u ∧ (q:ℤ)∣(u:ℤ)-tr z := by
  let : Fact q.Prime := ⟨qq⟩
  have nz : ((tr z:ℤ):ZMod q)≠0 := by rcases unit with h|h <;> simp [h]
  have div := trace_mod_norm z pp
  rw [norm,lin] at div
  have reduced := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((show (q:ℤ)∣(v:ℤ) by exact_mod_cast qv).trans div)
  push_cast at reduced
  have same := sub_eq_zero.mp reduced
  have un : (u:ZMod q)≠0 := by
    intro zero
    rw [zero,zero_pow pp.ne'] at same
    exact (pow_ne_zero _ nz) same.symm
  let w : ZMod q := (u:ZMod q)/(tr z:ℤ)
  have pw : w^p=1 := (div_pow ..).trans ((div_eq_one_iff_eq (pow_ne_zero _ nz)).mpr same)
  have qper := ZMod.pow_card_sub_one_eq_one (show w≠0 from div_ne_zero un nz)
  have one : orderOf w=1 := Nat.dvd_one.mp <| uni.gcd_eq_one ▸
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one pw) (orderOf_dvd_of_pow_eq_one qper)
  have val : (u:ZMod q)=(tr z:ℤ) := (div_eq_one_iff_eq nz).mp (orderOf_eq_one_iff.mp one)
  refine ⟨fun h => un ((ZMod.natCast_eq_zero_iff _ _).mpr h),?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  exact sub_eq_zero.mpr val

/-- Real size of the norm of the gap between the ordinary integer root
and the Eisenstein root. The bound uses the positivity of both inputs. -/
theorem trace_gap_norm_height {U V u v p : ℕ} {h : ℤ} (up : 0<U) (vp : 0<V)
    (pg : 5≤p) (line : U+V=u^p) (quad : (U:ℤ)^2-U*V+(V:ℤ)^2=(v:ℤ)^p)
    (sign : h=1 ∨ h= -1) :
    0<(u:ℤ)^2-h*u+v ∧ (u:ℤ)^2-h*u+v < 4*v := by
  have ug : 2≤u := by
    by_contra! bad
    interval_cases u <;> simp_all [zero_pow (by omega : p≠0)] <;> omega
  have nz : 0<v := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,Nat.cast_zero,zero_pow (by omega : p≠0)] at quad
    have pos : 0 < (U:ℤ)*V := mul_pos (by exact_mod_cast up) (by exact_mod_cast vp)
    nlinarith only [quad,pos,sq_nonneg ((U:ℤ)-V)]
  have bound : (u^2)^p≤4*v^p := by
    rw [pow_right_comm,←line]
    exact_mod_cast (show ((U:ℤ)+V)^2≤4*(v:ℤ)^p by
      nlinarith only [quad,sq_nonneg ((U:ℤ)-V)])
  have us : u^2<2*v := by
    by_contra! large
    have L := (Nat.pow_le_pow_left large p).trans bound
    rw [mul_pow] at L
    have lim := (Nat.mul_le_mul_right_iff (by positivity : 0<v^p)).mp L
    have grow := Nat.pow_le_pow_right (by decide : 0<2) pg
    norm_num at grow
    omega
  have uv : u<v := by nlinarith [Nat.mul_le_mul_right u ug]
  have u2 : (2:ℤ)≤u := by exact_mod_cast ug
  have ui : (u:ℤ)<v := by exact_mod_cast uv
  have usi : (u:ℤ)^2<2*v := by exact_mod_cast us
  rcases sign with rfl|rfl <;> constructor <;> nlinarith [sq_nonneg ((u:ℤ)-1)]

/-- Synchronized prime-power divisibility gives divisibility by the whole
power of D, including any repeated prime factors of D. -/
theorem join_norm_precisions {D p : ℕ} {F : ℤ} (dp : 0<D) (fp : 0<F)
    (localTest : ∀ q∈D.primeFactors, ∀ k : ℕ, q^k∣D → (q:ℤ)^(p*k)∣F) :
    (D:ℤ)^p∣F := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow,Int.natAbs_natCast]
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ dp.ne') (Int.natAbs_ne_zero.mpr fp.ne')).mp
  intro q qq
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases qD : q∣D
  · have h := localTest q (qq.mem_primeFactors qD dp.ne') (D.factorization q) (Nat.ordProj_dvd D q)
    have val := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_pow,Int.natAbs_natCast] at val
    exact (qq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr fp.ne')).mp val
  · simp [Nat.factorization_eq_zero_of_not_dvd qD]

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- The norm of the divided difference of the pth-power map at u and z. -/
def traceNormCofactor (u p : ℕ) (z : E) : ℤ :=
  (∑ i ∈ Finset.range p, (u:E)^i*z^(p-1-i)).norm

private theorem int_trace_as_sum (z : E) : ((tr z:ℤ):E)=z+star z := by
  simpa using trace_in_ring z

private theorem int_norm_as_product (z : E) : ((z.norm:ℤ):E)=z*star z := by
  simpa using QuadraticAlgebra.algebraMap_norm_eq_mul_star z

private theorem eisenstein_char_two (z : E) : z^2=(tr z:E)*z-(z.norm:E) := by
  rw [int_trace_as_sum,int_norm_as_product]
  ring

private theorem affine_norm (A B : ℤ) (z : E) :
    ((A:E)+(B:E)*z).norm=A^2+A*B*tr z+B^2*z.norm := by
  simp only [eis_norm,tr,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast,Int.cast_id]
  ring

/-- When the trace of z^p equals u^p, the norm of u-z multiplied by the
divided-difference norm is precisely v^p. -/
theorem trace_norm_factorization {u v p : ℕ} (z : E) (zn : z.norm=(v:ℤ))
    (trp : tr (z^p)=(u:ℤ)^p) :
    ((u:ℤ)^2-tr z*u+v)*traceNormCofactor u p z=(v:ℤ)^p := by
  have fac := geom_sum₂_mul (u:E) z p
  have st := int_trace_as_sum (z^p)
  rw [trp,Int.cast_pow,Int.cast_natCast] at st
  have d : (u:E)^p-z^p=star (z^p) := by linear_combination st
  rw [d] at fac
  have norms := congrArg QuadraticAlgebra.norm fac
  rw [map_mul,QuadraticAlgebra.norm_star,map_pow,zn] at norms
  have lin : ((u:E)-z).norm=(u:ℤ)^2-tr z*u+v := by
    have a := affine_norm (u:ℤ) (-1) z
    simp only [Int.cast_natCast,Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg,zn] at a
    rw [a]
    ring
  rw [lin] at norms
  exact (mul_comm ..).trans norms

private theorem geom_residues {u q : ℕ} (z : E) (m : ℕ)
    (nv : (z.norm:ZMod q)=0) (tu : (tr z:ZMod q)=(u:ZMod q)) :
    ∃ A B : ℤ, (∑ i ∈ Finset.range (m+1), (u:E)^i*z^(m-i))=(A:E)+(B:E)*z ∧
      (A:ZMod q)=(u:ZMod q)^m ∧
      (A:ZMod q)+(u:ZMod q)*(B:ZMod q)=((m:ZMod q)+1)*(u:ZMod q)^m := by
  induction m with
  | zero => exact ⟨1,0,by simp,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨A,B,hs,ha,hb⟩ := ih
    refine ⟨(u:ℤ)^(m+1)-z.norm*B,A+tr z*B,?_,?_,?_⟩
    · rw [geom_sum₂_succ_eq (u:E) z,show m+1-1=m by omega,hs]
      push_cast
      linear_combination (B:E)*eisenstein_char_two z
    · push_cast
      simp [nv]
    · push_cast
      rw [nv,tu,zero_mul,sub_zero,hb]
      ring

/-- At any divisor of v where u agrees with the original trace, the
cofactor norm has residue p times the square of u^(p-1). -/
theorem trace_norm_cofactor_residue {u v p q : ℕ} (z : E) (hp : 0<p) (zn : z.norm=(v:ℤ))
    (qv : q∣v) (qt : (q:ℤ)∣(u:ℤ)-tr z) :
    (traceNormCofactor u p z:ZMod q)=(p:ZMod q)*((u:ZMod q)^(p-1))^2 := by
  have nv : (z.norm:ZMod q)=0 := by rw [zn,Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).mpr qv
  have tu : (tr z:ZMod q)=(u:ZMod q) := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qt
    push_cast at e
    exact (sub_eq_zero.mp e).symm
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨A,B,hs,ha,hb⟩ := geom_residues z m nv tu
  change (((∑ i ∈ Finset.range (m+1), (u:E)^i*z^(m-i)).norm : ℤ):ZMod q) =
    ((m+1:ℕ):ZMod q)*((u:ZMod q)^m)^2
  rw [hs,affine_norm]
  push_cast
  rw [nv,tu]
  calc
    _ = (A:ZMod q)*((A:ZMod q)+(u:ZMod q)*(B:ZMod q)) := by ring
    _ = _ := by rw [hb,ha]; ring

/-- The divided-difference norm is a unit at every matching prime
coprime to the exponent and to the scalar base. -/
theorem trace_norm_cofactor_not_dvd {u v p q : ℕ} (z : E) (hp : 0<p) (zn : z.norm=(v:ℤ))
    (hq : q.Prime) (qv : q∣v) (qt : (q:ℤ)∣(u:ℤ)-tr z)
    (qu : ¬q∣u) (qp : ¬q∣p) : ¬(q:ℤ)∣traceNormCofactor u p z := by
  let : Fact q.Prime := ⟨hq⟩
  have rez := trace_norm_cofactor_residue z hp zn qv qt
  have np : (p:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp qp
  have nu : (u:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp qu
  intro d
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d] at rez
  exact (mul_ne_zero np (pow_ne_zero _ (pow_ne_zero _ nu))) rez.symm

/-- If q is prime to u and p and the two linear residues match at q,
the norm of u-z receives the entire p-fold valuation of v. -/
theorem trace_norm_full_prime_power {u v p q k : ℕ} (z : E) (hp : 0<p) (zn : z.norm=(v:ℤ))
    (trp : tr (z^p)=(u:ℤ)^p) (hq : q.Prime) (qv : q∣v)
    (qt : (q:ℤ)∣(u:ℤ)-tr z) (qu : ¬q∣u) (qp : ¬q∣p) (vk : q^k∣v) :
    (q:ℤ)^(p*k)∣(u:ℤ)^2-tr z*u+v := by
  have nd : ¬q∣(traceNormCofactor u p z).natAbs := fun h =>
    trace_norm_cofactor_not_dvd z hp zn hq qv qt qu qp
      (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have e := congrArg Int.natAbs (trace_norm_factorization z zn trp)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have d : q^(p*k)∣v^p := by rw [mul_comm p k,pow_mul]; exact pow_dvd_pow_of_dvd vk p
  have cop := (hq.coprime_iff_not_dvd.mpr nd).pow_left (p*k)
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow,Int.natAbs_natCast]
  exact cop.dvd_of_dvd_mul_right (e ▸ d)

/-- For nonzero norm, the full exponent of q in the first norm factor
is exactly p times the exponent in v. -/
theorem trace_norm_matching_prime_order {u v p q : ℕ} (z : E) (hp : 0<p) (vp : 0<v)
    (zn : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) (hq : q.Prime) (qv : q∣v)
    (qt : (q:ℤ)∣(u:ℤ)-tr z) (qu : ¬q∣u) (qp : ¬q∣p) :
    ((u:ℤ)^2-tr z*u+v).natAbs.factorization q=p*v.factorization q := by
  have nd : ¬q∣(traceNormCofactor u p z).natAbs := fun h =>
    trace_norm_cofactor_not_dvd z hp zn hq qv qt qu qp
      (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have e := congrArg Int.natAbs (trace_norm_factorization z zn trp)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have nn := mul_ne_zero_iff.mp (e ▸ pow_ne_zero p vp.ne')
  have h := congrArg (fun a : ℕ => a.factorization q) e
  simpa only [Nat.factorization_mul nn.1 nn.2,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd,add_zero,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul] using h

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- Distinct output places lift to the same norm of the difference
between the integer root u and its Eisenstein companion z. -/
theorem unramified_trace_gap_joint_precision {U V C r p ℓ t : ℕ} (up : 0<U)
    (vp : 0<V) (co : U.Coprime V) (rp : 0<r) (eq : U^3+V^3=C^r)
    (lp : ℓ.Prime) (l3 : ℓ≠3) (lf : U+V=ℓ^t) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    ∃ (z : E) (u v : ℕ), U+V=u^p ∧ C^(r/p)=u*v ∧ z.norm=(v:ℤ) ∧
      (U:ℤ)^2-U*V+(V:ℤ)^2=(v:ℤ)^p ∧ tr (z^p)=(ℓ:ℤ)^t ∧ (tr z=1 ∨ tr z= -1) ∧
      4*(v:ℤ)=1+3*z.im^2 ∧ (ℓ:ℤ)^t ≡ tr z*(1-(p:ℤ)*v) [ZMOD (v:ℤ)^2] ∧
      let F : ℤ := (u:ℤ)^2-tr z*u+v
      0<F ∧ F<4*v ∧ ∀ D : ℕ, D∣v →
        (∀ q∈D.primeFactors, q≠p ∧ p.Coprime (q-1)) → (D:ℤ)^p∣F := by
  obtain ⟨z,u,v,line,base,norm,quad,trace,sign,normEq,digit⟩ :=
    unramified_prime_power_line_unit_trace up vp co rp eq lp l3 lf pp pg pr
  have height := trace_gap_norm_height up vp pg line quad sign
  refine ⟨z,u,v,line,base,norm,quad,trace,sign,normEq,digit,height.1,height.2,?_⟩
  intro D div good
  have vz : v≠0 := by
    intro hz
    simp [hz] at height
    omega
  have dp := Nat.pos_of_dvd_of_pos div (Nat.pos_of_ne_zero vz)
  have same : tr (z^p)=(u:ℤ)^p := trace.trans (by exact_mod_cast (lf.symm.trans line))
  apply join_norm_precisions dp height.1
  intro q qm k powD
  have qq := Nat.prime_of_mem_primeFactors qm
  have qv := (Nat.dvd_of_mem_primeFactors qm).trans div
  obtain ⟨unit,near⟩ := trace_unit_root_mod_prime z norm same pp.pos qq qv sign (good q qm).2
  have np : ¬q∣p := fun h => (good q qm).1 ((Nat.prime_dvd_prime_iff_eq qq pp).mp h)
  exact trace_norm_full_prime_power z pp.pos norm same qq qv near unit np (powD.trans div)

/-- The full product of all norm factors D on which the residue root is
unique is bounded by the remaining complementary norm factor. -/
theorem unramified_complementary_root_height {U V C r p ℓ t : ℕ} (up : 0<U)
    (vp : 0<V) (co : U.Coprime V) (rp : 0<r) (eq : U^3+V^3=C^r)
    (lp : ℓ.Prime) (l3 : ℓ≠3) (lf : U+V=ℓ^t) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    ∃ u v : ℕ, U+V=u^p ∧ C^(r/p)=u*v ∧
      (U:ℤ)^2-U*V+(V:ℤ)^2=(v:ℤ)^p ∧ ∀ D E : ℕ, v=D*E →
        (∀ q∈D.primeFactors, q≠p ∧ p.Coprime (q-1)) → D^(p-1)<4*E := by
  obtain ⟨z,u,v,line,base,_,quad,_,_,_,_,fpos,fbound,test⟩ :=
    unramified_trace_gap_joint_precision up vp co rp eq lp l3 lf pp pg pr
  refine ⟨u,v,line,base,quad,?_⟩
  intro D E prod good
  have div : D∣v := prod ▸ dvd_mul_right D E
  have upper := Int.le_of_dvd fpos (test D div good)
  have bounds : D^p < 4*v := by exact_mod_cast upper.trans_lt fbound
  rw [prod,show D^p=D*D^(p-1) by rw [←pow_succ',Nat.sub_add_cancel pp.pos],
    show 4*(D*E)=D*(4*E) by ring] at bounds
  exact Nat.lt_of_mul_lt_mul_left bounds

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro U V C k p ℓ t up vp co kp eq lp l3 lf pp pg pk
  obtain ⟨z,u,v,line,base,norm,quad,trace,sign,form,digit,fpos,fbound,test⟩ :=
    BealLayers.LocalGlobal.unramified_trace_gap_joint_precision up vp co kp eq lp l3 lf pp pg pk
  refine ⟨z,u,v,line,base,norm,quad,trace,sign,form,digit,⟨fpos,fbound,test⟩,?_⟩
  intro D E prod good
  have div : D∣v := prod ▸ dvd_mul_right D E
  have upper := Int.le_of_dvd fpos (test D div good)
  have bounds : D^p < 4*v := by exact_mod_cast upper.trans_lt fbound
  rw [prod,show D^p=D*D^(p-1) by rw [←pow_succ',Nat.sub_add_cancel pp.pos],
    show 4*(D*E)=D*(4*E) by ring] at bounds
  exact Nat.lt_of_mul_lt_mul_left bounds
