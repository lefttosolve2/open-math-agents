import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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

theorem fourth_units_of_prime_support {b:ℕ}
    (m:∀q:ℕ,q.Prime→q∣b→25∣q^4-1) (n:ℕ) (np:0<n) (nd:n∣b) :
    (n:ZMod 25)^4=1 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => simp
  | prime p pp =>
    have pos:=Nat.pow_pos (n:=4) pp.pos
    have h:=((Nat.modEq_iff_dvd' (by omega : 1≤p^4)).mpr (m p pp nd)).symm
    simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr h
  | mul a c ha hc =>
    rw [Nat.cast_mul,mul_pow,ha (Nat.pos_of_mul_pos_right np) ((dvd_mul_right a c).trans nd),
      hc (Nat.pos_of_mul_pos_left np) ((dvd_mul_left c a).trans nd),one_mul]

theorem fifth_cube_input_multiple_125 {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5)
    (mark:∀q:ℕ,q.Prime→q∣b→25∣q^4-1) : (125:ℤ)∣x*y := by
  have u4:=fourth_units_of_prime_support mark L.u L.u_pos ⟨L.v,L.base⟩
  have v4:=fourth_units_of_prime_support mark L.v L.v_pos ⟨L.u,L.base.trans (mul_comm ..)⟩
  have tv:=L.power_trace
  rw [trace_power_five,L.norm] at tv
  have e:=congrArg (fun n:ℤ => (n:ZMod 25)) tv
  push_cast at e
  have vu := (by decide +kernel : ∀t v u:ZMod 25,v^4=1 → u^4=1 →
    t^5-5*t^3*v+5*t*v^2=u^5 → v=u^2) _ _ _ v4 u4 e
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((L.v:ℤ)-(L.u:ℤ)^2) 25).mp (by
    push_cast;exact sub_eq_zero.mpr vu)
  norm_num only [Nat.cast_ofNat] at hk
  let a:ℤ:=(L.u:ℤ)^2
  have vv:(L.v:ℤ)=a+25*k := by dsimp only [a];linarith only [hk]
  have diff:(125:ℤ)∣(L.v:ℤ)^5-a^5 := by
    refine ⟨k*a^4+50*k^2*a^3+1250*k^3*a^2+15625*k^4*a+78125*k^5,?_⟩
    rw [vv];ring
  have p:3*x*y=a^5-(L.v:ℤ)^5 := by
    calc 3*x*y=(x+y)^2-(x^2-x*y+y^2) := by ring
         _ = a^5-(L.v:ℤ)^5 := by rw [L.linear,L.quadratic];dsimp only [a];ring
  have prod:(125:ℤ)∣3*x*y := by rw [p,←neg_sub,dvd_neg];exact diff
  obtain ⟨k,kk⟩:=prod
  exact ⟨42*k-x*y,by linear_combination 42*kk⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- A coincidence of the Eisenstein trace with its fifth-power mark
occurs precisely for the conjugate sixth roots of unity. -/
theorem trace_equals_fifth_mark {u v:ℕ} {Z:E} (up:0<u) (vp:0<v) (uv:u.Coprime v)
    (zn:Z.norm=(v:ℤ)) (zt:tr (Z^5)=(u:ℤ)^5) :
    tr Z=(u:ℤ) ↔ u=1 ∧ v=1 := by
  rw [trace_power_five,zn] at zt
  constructor
  · intro et
    rw [et] at zt
    have p : (5:ℤ)*u*v*((v:ℤ)-(u:ℤ)^2)=0 := by linear_combination zt
    have z := (mul_eq_zero.mp p).resolve_left (by positivity)
    have ev : v=u^2 := by exact_mod_cast (sub_eq_zero.mp z)
    rw [ev,Nat.coprime_pow_right_iff (by decide : 0<2)] at uv
    have un : u=1 := by simpa using uv.gcd_eq_one
    exact ⟨un,by rw [ev,un,one_pow]⟩
  · rintro ⟨rfl,rfl⟩
    have bnd : (tr Z)^2≤4 := by rw [eis_norm] at zn;dsimp only [tr];norm_num at zn;nlinarith [sq_nonneg Z.im]
    generalize he : tr Z=t at *
    have hi : -2≤t ∧ t≤2 := by constructor <;> by_contra! h <;> nlinarith
    obtain ⟨_,_⟩ := hi
    interval_cases t <;> norm_num at *

private theorem signed_scalar_trace_fifth {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5)
    (nu:¬5∣L.u) : ∃a:ℤ, tr L.z=a^5 := by
  let t:=tr L.z
  let v:ℤ:=L.v
  let F:=t^4-5*t^2*v+5*v^2
  have tv : t^5-5*t^3*v+5*t*v^2=(L.u:ℤ)^5 := by simpa only [trace_power_five,L.norm,t,v] using L.power_trace
  have pf : t*F=(L.u:ℤ)^5 := by dsimp only [F];linear_combination tv
  have nn : t.natAbs*F.natAbs=L.u^5 := by simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs pf
  have dt : t.natAbs∣L.u^5 := nn ▸ dvd_mul_right _ _
  have ct : IsCoprime t v := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa only [v,Int.natAbs_natCast] using (L.cop.pow_left 5).coprime_dvd_left dt)
  have t5 : ¬5∣t.natAbs := fun h => nu (Nat.prime_five.dvd_of_dvd_pow (h.trans dt))
  have c5 : IsCoprime t 5 := Int.isCoprime_iff_nat_coprime.mpr (by simpa using (Nat.prime_five.coprime_iff_not_dvd.mpr t5).symm)
  have cp : IsCoprime t F := by
    obtain ⟨a,c,ac⟩ := c5.mul_right (ct.pow_right (n:=2))
    exact ⟨a-c*(t^3-5*t*v),c,by dsimp only [F];linear_combination ac⟩
  obtain ⟨A,e⟩ := exists_eq_pow_of_mul_eq_pow
    (Nat.isUnit_iff.mpr (Int.isCoprime_iff_nat_coprime.mp cp).gcd_eq_one) nn
  rcases Int.natAbs_eq_natAbs_iff.mp
    (show t.natAbs=((A:ℤ)^5).natAbs by simpa only [Int.natAbs_pow,Int.natAbs_natCast] using e) with h|h
  · exact ⟨A,h⟩
  · exact ⟨-A,by rw [(by decide : Odd 5).neg_pow];exact h⟩

/-- Translation by the linear fifth-power root is itself an Eisenstein
fifth power. In particular its rational norm is also a fifth power. -/
theorem translated_eisenstein_fifth {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5) :
    ∃w:E,L.z-(L.u:E)=w^5 ∧
      (L.v:ℤ)-L.u*tr L.z+(L.u:ℤ)^2=w.norm^5 ∧ 0<w.norm := by
  let u := L.u
  let z := L.z
  let t := tr z
  let H := (L.v:ℤ)-(u:ℤ)*t+(u:ℤ)^2
  let A := z-(u:E)
  let B := z^4+z^3*(u:E)+z^2*(u:E)^2+z*(u:E)^3+(u:E)^4
  have az : A.norm=H := by
    have vz := L.norm
    rw [eis_norm] at vz ⊢
    dsimp [A,H,z,t,tr]
    simp only [sub_zero]
    linear_combination vz
  have np : 0<H := by
    rw [←az];apply eis_norm_pos
    intro h
    have zu : z=(u:E) := sub_eq_zero.mp h
    apply L.distinct
    have n := L.norm
    change z.norm=(L.v:ℤ) at n
    rw [zu,eis_norm] at n
    simp only [QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,mul_zero,sub_zero,
      zero_pow (by decide : (2:ℕ)≠0),add_zero] at n
    exact_mod_cast n.symm
  have mu : (H.natAbs).Coprime u := by
    suffices h:IsCoprime H (u:ℤ) by simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp h
    obtain ⟨a,c,ac⟩ := (Int.isCoprime_iff_nat_coprime.mpr (by simpa [u] using L.cop.symm) : IsCoprime (L.v:ℤ) (u:ℤ))
    exact ⟨a,c+a*(t-u),by dsimp only [H];linear_combination ac⟩
  have ht : tr (z^5)=(u:ℤ)^5 := L.power_trace
  have tv := ht
  rw [trace_power_five,show z.norm=(L.v:ℤ) from L.norm] at tv
  have n5 : ¬5∣H.natAbs := by
    intro h
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (show (5:ℤ)∣H from Int.natAbs_dvd_natAbs.mp (by simpa using h))
    have tt := congrArg (fun n:ℤ => (n:ZMod 5)) tv
    dsimp only [H,t] at hh; push_cast at hh tt
    have nv : ¬5∣L.v := fun q => (by decide : ¬3∣5-1) (L.split 5 Nat.prime_five q)
    exact (by decide : ∀ t u v:ZMod 5, v≠0 → t^5-5*t^3*v+5*t*v^2=u^5 → v-u*t+u^2≠0)
      _ _ _ (mt (ZMod.natCast_eq_zero_iff _ _).mp nv) tt hh
  have poweq : A*B=(-star z)^5 := by
    have s : z^5+star (z^5)=(u:E)^5 := by
      have e : z^5+star (z^5)=algebraMap ℤ E (tr (z^5)) := by
        generalize z^5=q
        obtain ⟨a,c⟩ := q
        ext
        · change a+(a+(-1)*c)=2*a-c;ring
        · change c+(-c)=0;ring
      rw [e,ht,map_pow,map_natCast]
    rw [star_pow] at s
    dsimp only [A,B]; rw [(by decide : Odd 5).neg_pow]
    linear_combination s
  have cp : IsRelPrime A B := by
    intro e ea eb
    have en : e∣(H:E) := by
      have h := dvd_mul_of_dvd_left ea (star A)
      rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,az,algebraMap_int_eq] at h
      exact h
    have ef : e∣5*(u:E)^4 := by
      have ex : 5*(u:E)^4=B-A*(z^3+2*z^2*u+3*z*(u:E)^2+4*(u:E)^3) := by dsimp only [A,B];ring
      rw [ex];exact dvd_sub eb (dvd_mul_of_dvd_left ea _)
    have cs : IsCoprime (5*(u:ℤ)^4) H := Int.isCoprime_iff_nat_coprime.mpr (by
      simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,show (5:ℤ).natAbs=5 by decide] using
        (Nat.prime_five.coprime_iff_not_dvd.mpr n5).mul_left (mu.symm.pow_left 4))
    have ce : IsCoprime (5*(u:E)^4) (H:E) := by exact_mod_cast cs.map (Int.castRingHom E)
    exact ce.isRelPrime ef en
  obtain ⟨w,ew⟩ := eis_fifth_root cp poweq
  have wn : H=w.norm^5 := by rw [←az,ew,map_pow]
  refine ⟨w,ew,wn,?_⟩
  apply eis_norm_pos
  rintro rfl
  simp at wn;omega

theorem translated_quintic_marks {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5)
    (nu:¬5∣L.u) :
    ∃a J:ℤ, ∃w:E, a≠0 ∧ J≠0 ∧ 0<w.norm ∧ tr L.z=a^5 ∧
      L.z-(L.u:E)=w^5 ∧
      (L.v:ℤ)-L.u*tr L.z+(L.u:ℤ)^2=w.norm^5 ∧
      (tr L.z)^2-L.v+(L.u:ℤ)^2-L.u*tr L.z=625*J^5 ∧
      tr L.z-L.u=5*a*w.norm*J ∧
      w.norm^5+625*J^5=a^10-10*a^6*w.norm*J+50*a^2*w.norm^2*J^2 ∧
      3*L.z.im^2=4*w.norm^5-a^10+20*a^6*w.norm*J-100*a^2*w.norm^2*J^2 := by
  obtain ⟨a,at'⟩ := signed_scalar_trace_fifth L nu
  obtain ⟨w,ew,wh,wp⟩ := translated_eisenstein_fifth L
  let t:=tr L.z
  let u:ℤ:=L.u
  let v:ℤ:=L.v
  let r:=w.norm
  let k:=t^2-v+u^2-u*t
  have eq : t^5-5*t^3*v+5*t*v^2=u^5 := by
    simpa only [trace_power_five,L.norm,t,v,u] using L.power_trace
  have trp : t=a^5 := at'
  have h : v-u*t+u^2=r^5 := wh
  have up : 0<u := by dsimp only [u];exact_mod_cast L.u_pos
  have an : a≠0 := by
    rintro rfl
    have t0 : t=0 := by simpa using trp
    exact (pow_ne_zero 5 up.ne') (by simpa [t0] using eq.symm)
  have rp : 0<r := wp
  have ident : (t-u)^5=5*t*r^5*k := by
    rw [←h];dsimp only [k];linear_combination eq
  have ar : a*r≠0 := mul_ne_zero an rp.ne'
  obtain ⟨N,hN⟩ := (Int.pow_dvd_pow_iff (by decide : (5:ℕ)≠0)).mp
    (show (a*r)^5∣(t-u)^5 from ⟨5*k,by rw [ident,trp];ring⟩)
  have ns : N^5=5*k := by
    apply mul_left_cancel₀ (pow_ne_zero 5 ar)
    rw [←mul_pow,←hN,ident,trp];ring
  obtain ⟨J,jN⟩ := (show (5:ℤ)∣N from (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow
    (show (5:ℤ)∣N^5 by rw [ns];exact dvd_mul_right _ _))
  have kj : k=625*J^5 := by rw [jN] at ns;linarith only [ns]
  have diff : t-u=5*a*r*J := by rw [hN,jN];ring
  have tn : t≠u := by
    intro e
    obtain ⟨uu,vv⟩ := (trace_equals_fifth_mark L.u_pos L.v_pos L.cop L.norm L.power_trace).mp e
    exact L.distinct (by rw [uu,vv];rfl)
  have jn : J≠0 := by intro q;rw [q,mul_zero] at diff;exact tn (sub_eq_zero.mp diff)
  refine ⟨a,J,w,an,jn,wp,at',ew,wh,kj,diff,?_,?_⟩
  · change r^5+625*J^5=_
    rw [←kj,←h]
    dsimp only [k]
    rw [show u=a^5-5*a*r*J by linarith only [diff,trp],trp]
    ring
  · have zdisc : 3*L.z.im^2=4*v-t^2 := by dsimp only [v,t,tr];rw [←L.norm,eis_norm];ring
    change 3*L.z.im^2=4*r^5-a^10+20*a^6*r*J-100*a^2*r^2*J^2
    rw [zdisc,←h,trp,show u=a^5-5*a*r*J by linarith only [diff,trp]]
    ring

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

private theorem trace_sq_bound (z:E) : (tr z)^2≤4*z.norm := by
  dsimp only [tr];rw [eis_norm];nlinarith only [sq_nonneg z.im]

private theorem translated_mass {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5)
    {r:ℤ} (rh:(L.v:ℤ)-L.u*tr L.z+(L.u:ℤ)^2=r^5) : r^5<5*(L.v:ℤ) := by
  have tz := trace_sq_bound (L.z^5)
  rw [L.power_trace,map_pow,L.norm,←pow_mul] at tz
  have vpos := Nat.pow_pos (n:=5) L.v_pos
  have size : 2*L.u^2<3*L.v := by
    by_contra! h
    have p := Nat.pow_le_pow_left h 5
    have t : L.u^10≤4*L.v^5 := by exact_mod_cast tz
    nlinarith only [p,t,vpos]
  have zi : (2:ℤ)*(L.u:ℤ)^2<3*L.v := by exact_mod_cast size
  have t := trace_sq_bound L.z
  rw [L.norm] at t
  nlinarith only [rh,zi,t,sq_nonneg (tr L.z+2*(L.u:ℤ))]

/-- The translated norm is the exact gcd with the trace difference.
The complementary fifth root has only primes equal to one modulo fifteen,
and carries more than four fifths of the norm on a logarithmic scale. -/
theorem exact_regular_quintic_norm_split {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5) (nu:¬5∣L.u) :
    ∃r n:ℕ,0<r ∧ 0<n ∧ L.v=r*n ∧ r.Coprime n ∧
      (L.v.gcd (tr L.z-(L.u:ℤ)).natAbs)=r ∧
      (r:ℤ)^5=(L.v:ℤ)-L.u*tr L.z+(L.u:ℤ)^2 ∧
      L.v^4<5*n^5 ∧ ∀q:ℕ,q.Prime → q∣n → 15∣q-1 := by
  obtain ⟨a,J,w,_,_,wp,at',_,wh,kj,diff,_,_⟩ := translated_quintic_marks L nu
  let u:ℤ:=L.u
  let v:ℤ:=L.v
  let t:=tr L.z
  let r:=w.norm
  let D:=5*a*J
  let N:=r^4+u*D
  let R:=r.natAbs
  let n:=N.natAbs
  have del : t-u=r*D := by dsimp only [r,D,t,u];linear_combination diff
  have vert : v=r*N := by dsimp only [N];dsimp only [r,t,u,v] at *;linear_combination wh+(L.u:ℤ)*diff
  have vr : L.v=R*n := by simpa only [v,R,n,Int.natAbs_natCast,Int.natAbs_mul] using congrArg Int.natAbs vert
  have dd : (t-u).natAbs=R*D.natAbs := by rw [del,Int.natAbs_mul]
  have rp : 0<R := Int.natAbs_pos.mpr wp.ne'
  have np : 0<n := Nat.pos_of_mul_pos_left (vr ▸ L.v_pos)
  have rD : R.Coprime D.natAbs := by
    apply Nat.coprime_of_dvd
    intro q qq qr qd
    let := (⟨qq⟩:Fact q.Prime)
    have qv : q∣L.v := vr ▸ dvd_mul_of_dvd_left qr _
    have un : (L.u:ZMod q)≠0 := fun e => (Nat.not_coprime_of_dvd_of_dvd qq.one_lt
      ((ZMod.natCast_eq_zero_iff _ _).mp e) qv) L.cop
    have v0 : (v:ZMod q)=0 := by simpa only [v,Int.cast_natCast] using (ZMod.natCast_eq_zero_iff _ _).mpr qv
    have r0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (show (q:ℤ)∣r from Int.natAbs_dvd_natAbs.mp (by simpa only [R,Int.natAbs_natCast] using qr))
    have D0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (show (q:ℤ)∣D from Int.natAbs_dvd_natAbs.mp (by simpa using qd))
    have de := congrArg (fun z:ℤ => (z:ZMod q)) del
    push_cast at de
    rw [r0,zero_mul,sub_eq_zero] at de
    have n5 : (5:ZMod q)≠0 := fun h => (by decide : ¬3∣5-1)
      ((Nat.prime_dvd_prime_iff_eq qq Nat.prime_five).mp ((ZMod.natCast_eq_zero_iff 5 q).mp h) ▸ L.split q qq qv)
    dsimp only [D] at D0;push_cast at D0
    rcases mul_eq_zero.mp D0 with ah|jj
    · have ar := (mul_eq_zero.mp ah).resolve_left n5
      have t5 := congrArg (fun z:ℤ => (z:ZMod q)) at'
      push_cast at t5
      change (t:ZMod q)=_ at t5
      rw [de,ar,zero_pow (by decide : (5:ℕ)≠0)] at t5
      exact un (by simpa only [u,Int.cast_natCast] using t5)
    · have ke := congrArg (fun z:ℤ => (z:ZMod q)) kj
      change ((t^2-v+u^2-u*t:ℤ):ZMod q)=_ at ke
      push_cast at ke
      rw [de,v0,jj] at ke
      have un' : (u:ZMod q)≠0 := by simpa only [u,Int.cast_natCast] using un
      exact (pow_ne_zero 2 un') (by linear_combination ke)
  have rU : R.Coprime L.u := L.cop.symm.coprime_dvd_left (vr ▸ dvd_mul_right _ _)
  have cR : IsCoprime r (u*D) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [u,Int.natAbs_mul,Int.natAbs_natCast,R] using rU.mul_right rD
  have rN : IsCoprime r N := by
    obtain ⟨s,t,st⟩ := cR
    refine ⟨s-t*r^3,t,?_⟩
    dsimp only [N];linear_combination st
  have cD : IsCoprime N D := by
    obtain ⟨s,t,st⟩ := (Int.isCoprime_iff_nat_coprime.mpr rD : IsCoprime r D).pow_left (m:=4)
    refine ⟨s,t-s*u,?_⟩
    dsimp only [N];linear_combination st
  have cop : R.Coprime n := Int.isCoprime_iff_nat_coprime.mp rN
  have gd : L.v.gcd (t-u).natAbs=R := by
    rw [vr,dd,Nat.gcd_mul_left,(Int.isCoprime_iff_nat_coprime.mp cD).gcd_eq_one,mul_one]
  have Rc : (R:ℤ)=r := Int.natAbs_of_nonneg wp.le
  have short : R^5<5*L.v := by
    exact_mod_cast (show (R:ℤ)^5<5*(L.v:ℤ) by rw [Rc];exact translated_mass L wh)
  have sh : R^4<5*n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=R)
    calc R*R^4=R^5 := by ring
         _ < 5*L.v := short
         _ = R*(5*n) := by rw [vr];ring
  refine ⟨R,n,rp,np,vr,cop,gd,by rw [Rc];exact wh.symm,?_,?_⟩
  · calc L.v^4=R^4*n^4 := by rw [vr,mul_pow]
         _ < (5*n)*n^4 := Nat.mul_lt_mul_of_pos_right sh (Nat.pow_pos np)
         _ = 5*n^5 := by ring
  · intro q qq qn
    have qv := qn.trans (vr ▸ dvd_mul_left n R)
    have q3 := L.split q qq qv
    have qt : ¬q∣(t-u).natAbs := by
      intro d
      have qr := gd ▸ Nat.dvd_gcd qv d
      exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt qr qn) cop
    let := (⟨qq⟩:Fact q.Prime)
    have u0 : (L.u:ZMod q)≠0 := fun h => (Nat.not_coprime_of_dvd_of_dvd qq.one_lt
      ((ZMod.natCast_eq_zero_iff _ _).mp h) qv) L.cop
    have ne : (t:ZMod q)≠(L.u:ZMod q) := by
      intro h
      apply qt
      have zero : (((t-u:ℤ):ZMod q))=0 := by dsimp only [u];push_cast;exact sub_eq_zero.mpr h
      simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero)
    have e := L.power_trace
    rw [trace_power_five,L.norm] at e
    have f := congrArg (fun z:ℤ => (z:ZMod q)) e
    push_cast at f
    simp only [(ZMod.natCast_eq_zero_iff _ _).mpr qv,mul_zero,sub_zero,
      zero_pow (by decide : (2:ℕ)≠0),add_zero] at f
    let U := (t:ZMod q)/(L.u:ZMod q)
    have one : U^5=1 := by dsimp only [U];rw [div_pow,div_eq_iff (pow_ne_zero _ u0),one_mul];exact f
    have n1 : U≠1 := by intro e;exact ne ((div_eq_one_iff_eq u0).mp e)
    have U0 : U≠0 := by intro e;rw [e] at one;norm_num at one
    let := (⟨by decide⟩:Fact (Nat.Prime 5))
    have ord := orderOf_eq_prime (p:=5) one n1
    exact (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd q3
      (ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one U0))

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

private theorem quartic_rigidity {a b:ℤ} (k:ℕ) (hd : (5:ℤ)∣a-b)
    (bn:¬(5:ℤ)∣b) (eq:(5:ℤ)^k∣a^4-b^4) : (5:ℤ)^k∣a-b := by
  let S:=a^3+a^2*b+a*b^2+b^3
  have sa:(S:ZMod 5)≠0 := by
    have ab: (a:ZMod 5)=(b:ZMod 5) := by
      have h:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd
      push_cast at h;exact sub_eq_zero.mp h
    have n : (b:ZMod 5)≠0 := fun h => bn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h)
    dsimp only [S];push_cast;rw [ab]
    exact (by decide +kernel : ∀x:ZMod 5,x≠0 → x^3+x^2*x+x*x^2+x^3≠0) _ n
  have cp:IsCoprime (5:ℤ) S := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.prime_five.coprime_iff_not_dvd.mpr
    intro D
    apply sa
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr
      (show (5:ℤ)∣S from Int.natAbs_dvd_natAbs.mp (show (5:ℤ).natAbs∣S.natAbs from D))
  exact (cp.pow_left (m:=k)).dvd_of_dvd_mul_right (show (5:ℤ)^k∣(a-b)*S by
    rwa [show (a-b)*S=a^4-b^4 by dsimp [S];ring])

private theorem twentieth_lift {a:ℤ} (h:(a:ZMod 25)^4=1) : (a:ZMod 125)^20=1 := by
  let f:ZMod 125→+*ZMod 25:=ZMod.castHom (by decide) _
  have H:f (a:ZMod 125)^4=1 := by rwa [map_intCast]
  exact (by decide +kernel : ∀x:ZMod 125,f x^4=1 → x^20=1) _ H

private theorem quartic_int_eq {a b:ℤ} (N:ℕ) [NeZero N] (eq:(a:ZMod N)=(b:ZMod N)) :
    (N:ℤ)∣a-b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast;exact sub_eq_zero.mpr eq)

theorem regular_quintic_higher_residues_with_trace {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5)
    (nu:¬5∣L.u) (mark:∀q:ℕ,q.Prime→q∣b→25∣q^4-1) :
    (L.u:ZMod 125)^4=1 ∧ (L.v:ZMod 125)=(L.u:ZMod 125)^2 ∧ (b:ZMod 125)^4=1 ∧
      ((tr L.z:ℤ):ZMod 125)=(L.u:ZMod 125) := by
  obtain ⟨a,J,w,an,_,_,ta,_,_,kc,df,_,_⟩:=translated_quintic_marks L nu
  obtain ⟨r,n,rp,_,vr,_,_,rh,_,_⟩:=exact_regular_quintic_norm_split L nu
  let t:=tr L.z
  let u:ℤ:=L.u
  let v:ℤ:=L.v
  have h5:(5:ℤ)∣t-u:=⟨a*w.norm*J,by dsimp [t,u];linear_combination df⟩
  have un:¬(5:ℤ)∣u := by dsimp [u];exact_mod_cast nu
  have zu:L.u∣b:=⟨L.v,L.base⟩
  have zv:L.v∣b:=⟨L.u,L.base.trans (mul_comm ..)⟩
  have ad:a∣u := by
    apply (Int.pow_dvd_pow_iff (by decide : (5:ℕ)≠0)).mp
    refine ⟨t^4-5*t^2*v+5*v^2,?_⟩
    have eq:=L.power_trace
    rw [trace_power_five,L.norm] at eq
    rw [←ta];dsimp only [t,u,v];linear_combination -eq
  have ad':a.natAbs∣L.u:= by simpa only [u,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr ad
  have a4':=(fourth_units_of_prime_support mark a.natAbs (Int.natAbs_pos.mpr an) (ad'.trans zu))
  have a4:(a:ZMod 25)^4=1 := by
    have e : (a.natAbs:ℤ)^4=a^4 := by rw [Int.natCast_natAbs];exact Even.pow_abs (by decide) a
    have h:=congrArg (fun x:ℤ=>(x:ZMod 25)) e
    simp only [Int.cast_pow,Int.cast_natCast] at h;exact h ▸ a4'
  have u4:(u:ZMod 25)^4=1:=fourth_units_of_prime_support mark L.u L.u_pos zu
  have r4:((r:ℤ):ZMod 25)^4=1:=fourth_units_of_prime_support mark r rp ((vr ▸ dvd_mul_right r n).trans zv)
  have rt:((r:ℤ):ZMod 125)^20=1:=twentieth_lift r4
  have t25:(t:ZMod 25)^4=1 := by
    change ((tr L.z:ℤ):ZMod 25)^4=1
    rw [ta,Int.cast_pow,←pow_mul,show 5*4=4*5 by decide,pow_mul,a4,one_pow]
  have td25:(25:ℤ)∣t-u := quartic_rigidity 2 h5 un (quartic_int_eq 25 (by simpa using t25.trans u4.symm))
  obtain ⟨k,hk⟩:=td25
  have rd: (r:ℤ)^5=u^2+(t-u)^2-625*J^5 := by dsimp only [u,t];linear_combination rh-kc
  have r125:((r:ℤ):ZMod 125)^5=(u:ZMod 125)^2 := by
    rw [hk] at rd
    have e:=congrArg (fun x:ℤ=>(x:ZMod 125)) rd
    push_cast at e
    rw [mul_pow,show (25:ZMod 125)^2=0 by decide,show (625:ZMod 125)=0 by decide] at e
    simpa only [Int.cast_natCast,zero_mul,add_zero,sub_zero] using e
  have u8:(u:ZMod 125)^8=1 := by
    rw [show 8=2*4 by decide,pow_mul,←r125,←pow_mul];exact rt
  have u125:(u:ZMod 125)^4=1 := (by decide +kernel : ∀x:ZMod 125,x^8=1 → x^4=1) _ u8
  have t125:(t:ZMod 125)^4=1 := by
    change ((tr L.z:ℤ):ZMod 125)^4=1
    rw [ta,Int.cast_pow,←pow_mul];exact twentieth_lift a4
  have td125:(125:ℤ)∣t-u := quartic_rigidity 3 h5 un (quartic_int_eq 125 (by simpa using t125.trans u125.symm))
  have tu:(t:ZMod 125)=(u:ZMod 125) := by
    apply sub_eq_zero.mp
    simpa only [Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 125).mpr td125
  have vu:(v:ZMod 125)=(u:ZMod 125)^2 := by
    have e:=congrArg (fun x:ℤ=>(x:ZMod 125)) (show t^2-v+u^2-u*t=625*J^5 from kc)
    push_cast at e;rw [tu,show (625:ZMod 125)=0 by decide,zero_mul] at e;linear_combination -e
  refine ⟨u125,vu,?_,tu⟩
  rw [L.base,Nat.cast_mul,mul_pow,show (L.v:ZMod 125)=(L.u:ZMod 125)^2 from vu,
    ←pow_mul,show 2*4=4*2 by decide,pow_mul,show (L.u:ZMod 125)^4=1 from u125];norm_num

theorem regular_quintic_higher_residues {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5)
    (nu:¬5∣L.u) (mark:∀q:ℕ,q.Prime→q∣b→25∣q^4-1) :
    (L.u:ZMod 125)^4=1 ∧ (L.v:ZMod 125)=(L.u:ZMod 125)^2 ∧ (b:ZMod 125)^4=1 := by
  obtain ⟨u,v,z,_⟩:=regular_quintic_higher_residues_with_trace L nu mark
  exact ⟨u,v,z⟩

end BealLayers.QuinticCubes

namespace BealLayers.FifteenthCyclotomic

open NumberField IsCyclotomicExtension.Rat
open scoped NumberField Real

/-- The fifth cyclotomic extension of the Eisenstein field has trivial
ideal class group. All residue fields at the Minkowski bound are too
large to contribute a prime ideal. -/
theorem fifteen_pid (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) := by
  have pf:(15:ℕ).primeFactors={3,5} := by
    rw [show 15=3*5 by decide,Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_three.primeFactors,Nat.prime_five.primeFactors];decide
  have disc:NumberField.discr K=1265625 := (discr 15 K).trans (by
    norm_num [pf,show Nat.totient 15=8 by decide])
  have rk:Module.finrank ℚ K=8 := (IsCyclotomicExtension.finrank (n:=15) K
    (Polynomial.cyclotomic.irreducible_rat (by decide))).trans (by decide)
  have places:InfinitePlace.nrComplexPlaces K=4 := (nrComplexPlaces_eq_totient_div_two 15 K).trans (by decide)
  have bound:⌊(4/Real.pi)^InfinitePlace.nrComplexPlaces K*
      (((Module.finrank ℚ K).factorial:ℝ)/(Module.finrank ℚ K)^(Module.finrank ℚ K)*
      Real.sqrt |(NumberField.discr K:ℝ)|)⌋₊<9 := by
    apply (Nat.floor_lt' (by decide)).mpr
    rw [rk,places,disc]
    have sq : Real.sqrt 1265625=1125 := by rw [←show (1125:ℝ)^2=1265625 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num only [Nat.cast_ofNat,Int.cast_ofNat,abs_of_nonneg (by norm_num : (0:ℝ)≤1265625),sq,show Nat.factorial 8=40320 by decide]
    calc (4/Real.pi)^4*(354375/131072) ≤ (4/(3:ℝ))^4*(354375/131072) := by gcongr;exact Real.pi_gt_three.le
         _ < 9 := by norm_num
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p pm pp P hP hsmall
  have p8:p≤8 := by have:=Finset.mem_Icc.mp pm;omega
  have nor:p^P.inertiaDeg ℤ<9 := hsmall.trans_lt bound
  let := (⟨pp⟩:Fact p.Prime)
  have : P.IsPrime:=hP.1
  have : P.LiesOver (Ideal.span {(p:ℤ)}) := hP.2
  have plist:p=2 ∨ p=3 ∨ p=5 ∨ p=7 := (by decide : ∀i:Fin 9,i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7) ⟨p,by omega⟩ pp
  let := (⟨Nat.prime_two⟩:Fact (Nat.Prime 2))
  exfalso
  rcases plist with rfl|rfl|rfl|rfl
  · rw [inertiaDeg_eq_of_not_dvd (m:=15) 2 K P (by decide)] at nor
    norm_num only [Nat.cast_ofNat] at nor
    rw [show orderOf (2:ZMod 15)=4 from orderOf_eq_prime_pow (n:=1) (p:=2) (by decide) (by decide)] at nor
    norm_num at nor
  · rw [inertiaDeg_eq 15 (p:=3) (m:=5) (k:=0) K P (by decide) (by decide)] at nor
    norm_num only [Nat.cast_ofNat] at nor
    rw [show orderOf (3:ZMod 5)=4 from orderOf_eq_prime_pow (n:=1) (p:=2) (by decide) (by decide)] at nor
    norm_num at nor
  · rw [inertiaDeg_eq 15 (p:=5) (m:=3) (k:=0) K P (by decide) (by decide)] at nor
    norm_num only [Nat.cast_ofNat] at nor
    rw [show orderOf (5:ZMod 3)=2 from orderOf_eq_prime (p:=2) (by decide) (by decide)] at nor
    norm_num at nor
  · rw [inertiaDeg_eq_of_not_dvd (m:=15) 7 K P (by decide)] at nor
    norm_num only [Nat.cast_ofNat] at nor
    rw [show orderOf (7:ZMod 15)=4 from orderOf_eq_prime_pow (n:=1) (p:=2) (by decide) (by decide)] at nor
    norm_num at nor

end BealLayers.FifteenthCyclotomic

namespace BealLayers.QuinticCubes
open NumberField
open scoped NumberField

variable (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K]

noncomputable def fifteenth_root : 𝓞 K := (IsCyclotomicExtension.zeta_spec 15 ℚ K).toInteger

theorem fifteenth_root_spec : IsPrimitiveRoot (fifteenth_root K) 15 :=
  (IsCyclotomicExtension.zeta_spec 15 ℚ K).toInteger_isPrimitiveRoot

/-- The Eisenstein coordinates in the compositum with the fifth roots of unity. -/
noncomputable def eisenstein_in_fifteenth : E→ₐ[ℤ] 𝓞 K :=
  QuadraticAlgebra.lift ⟨(fifteenth_root K)^5,by
    let b:𝓞 K:=(fifteenth_root K)^5
    have b3:IsPrimitiveRoot b 3 := (fifteenth_root_spec K).pow (by decide) (by decide : 15=5*3)
    have h : b^2+b+1=0 := by
      apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (b3.ne_one (by decide)))
      linear_combination b3.pow_eq_one
    change b*b=(-1:ℤ) • (1:𝓞 K)+(-1:ℤ) • b
    simp only [neg_smul,one_smul]
    linear_combination h⟩

/-- Every cyclotomic linear factor is a unit times a fifth power in
the full ring of integers of the fifteenth cyclotomic field. -/
theorem regular_cyclotomic_linear_fifth {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5)
    {η:𝓞 K} (e5:η^5=1) : ∃w:𝓞 K,∃e:(𝓞 K)ˣ,
    eisenstein_in_fifteenth K L.z-η*(L.u:𝓞 K)=(e:𝓞 K)*w^5 := by
  let := BealLayers.FifteenthCyclotomic.fifteen_pid K
  let := UniqueFactorizationMonoid.toGCDMonoid (𝓞 K)
  let f:=eisenstein_in_fifteenth K
  let X:=f L.z
  let Y:=f (star L.z)
  let U:𝓞 K:=L.u
  let A:=X-η*U
  let B:=X^4+X^3*(η*U)+X^2*(η*U)^2+X*(η*U)^3+(η*U)^4
  have xy:X*Y=(L.v:𝓞 K) := by
    dsimp only [X,Y];rw [←map_mul,←QuadraticAlgebra.algebraMap_norm_eq_mul_star,L.norm,map_natCast,map_natCast]
  have ez : L.z^5+(star L.z)^5=(L.u:E)^5 := by
    have h (w:E) : w+star w=algebraMap ℤ E (tr w) := by
      obtain ⟨c,d⟩:=w
      ext
      · change c+(c+(-1)*d)=2*c-d;ring
      · change d+-d=0;ring
    rw [←star_pow,h,L.power_trace,map_pow,map_natCast]
  have sum:X^5+Y^5=U^5 := by simpa only [map_add,map_pow,map_natCast,X,Y,U] using congrArg f ez
  have eq:A*B=(-Y)^5 := by
    dsimp only [A,B];rw [(by decide : Odd 5).neg_pow]
    linear_combination sum-U^5*e5
  have v5 : ¬5∣L.v := fun d => (by decide : ¬3∣5-1) (L.split 5 Nat.prime_five d)
  have cop:IsRelPrime A B := by
    intro d da db
    have dY : d∣Y^5 := by
      have h := eq ▸ dvd_mul_of_dvd_left da B
      simpa only [(by decide : Odd 5).neg_pow,dvd_neg] using h
    have dV : d∣(L.v:𝓞 K)^5 := by rw [←xy,mul_pow];exact dvd_mul_of_dvd_right dY _
    have d1 : d∣5*(η*U)^4 := by
      have h : 5*(η*U)^4=B-A*(X^3+2*X^2*(η*U)+3*X*(η*U)^2+4*(η*U)^3) := by dsimp only [A,B];ring
      rw [h];exact dvd_sub db (dvd_mul_of_dvd_left da _)
    have dU : d∣5*U^4 := by
      have k : 5*(η*U)^4*η=5*U^4 := by linear_combination 5*U^4*e5
      exact k ▸ dvd_mul_of_dvd_left d1 η
    have cc : IsCoprime (5*U^4) ((L.v:𝓞 K)^5) := by
      have n := ((Nat.prime_five.coprime_iff_not_dvd.mpr v5).mul_left (L.cop.pow_left 4)).pow_right 5
      have ccZ : IsCoprime (5*(L.u:ℤ)^4) ((L.v:ℤ)^5) := Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_mul,Int.natAbs_pow] using n)
      simpa only [U,map_mul,map_ofNat,map_pow,map_natCast] using ccZ.map (Int.castRingHom (𝓞 K))
    exact cc.isRelPrime dU dV
  obtain ⟨w,e,h⟩:=exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cop) eq
  exact ⟨w,e,h.symm.trans (mul_comm ..)⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes
open NumberField NumberField.IsCMField
open scoped NumberField

variable (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K]

private theorem fifteen_cm : IsCMField K := IsCyclotomicExtension.Rat.isCMField K
  (S:={15}) ⟨15,rfl,by decide⟩

noncomputable abbrev fifteen_conj : 𝓞 K ≃+* 𝓞 K :=
  letI : IsCMField K:=fifteen_cm K
  (ringOfIntegersComplexConj K).toRingEquiv

theorem fifteen_conj_root {z:𝓞 K} {n:ℕ} (hn:n≠0) (zn:z^n=1) :
    fifteen_conj K z*z=1 := by
  let := fifteen_cm K
  let U: (𝓞 K)ˣ := (IsUnit.of_pow_eq_one zn hn).unit
  have Uv:(U:𝓞 K)=z := (IsUnit.of_pow_eq_one zn hn).unit_spec
  have ut:U∈NumberField.Units.torsion K := by
    apply (CommGroup.mem_torsion _).mpr
    refine ⟨n,Nat.pos_of_ne_zero hn,?_⟩
    rw [isPeriodicPt_mul_iff_pow_eq_one]
    apply Units.ext
    simpa [Uv] using zn
  have c:=unitsComplexConj_torsion K ⟨U,ut⟩
  change unitsComplexConj K U=U⁻¹ at c
  have c':unitsComplexConj K U*U=1 := by rw [c,inv_mul_cancel]
  have v:=congrArg (fun x:(𝓞 K)ˣ => (x:𝓞 K)) c'
  change fifteen_conj K (U:𝓞 K)*(U:𝓞 K)=1 at v
  rwa [Uv] at v

theorem fifteen_conj_eisenstein (z:E) :
    fifteen_conj K (eisenstein_in_fifteenth K z)=eisenstein_in_fifteenth K (star z) := by
  let e:𝓞 K:=(fifteenth_root K)^5
  have ep:IsPrimitiveRoot e 3 := (fifteenth_root_spec K).pow (by decide) (by decide : 15=5*3)
  have ec:=fifteen_conj_root K (by decide : (3:ℕ)≠0) ep.pow_eq_one
  have es:e^2+e+1=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr (ep.ne_one (by decide)))
    linear_combination ep.pow_eq_one
  have en:e≠0 := by intro h;rw [h] at es;simp at es
  have ce:fifteen_conj K e= -1-e := by apply mul_right_cancel₀ en;linear_combination ec+es
  obtain ⟨a,b⟩:=z
  change fifteen_conj K (a • (1:𝓞 K)+b • e)=(a+(-1)*b) • (1:𝓞 K)+(-b) • e
  simp only [zsmul_eq_mul,map_add,map_mul,map_intCast,map_one,ce,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_one]
  ring

/-- All five linear factors have a conjugate ratio that is a fifth
power up to a fifth root of unity. Both denominator witnesses are
associated to the corresponding conjugate factors. -/
theorem cyclotomic_conjugate_quintic_ratio {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5)
    {η:𝓞 K} (hp:IsPrimitiveRoot η 5) :
    let A:=eisenstein_in_fifteenth K L.z-η*(L.u:𝓞 K)
    let B:=eisenstein_in_fifteenth K (star L.z)-η^4*(L.u:𝓞 K)
    ∃j:ℕ, j<5 ∧ ∃w h:𝓞 K, Associated A (w^5) ∧ Associated B (h^5) ∧
      A*h^5=η^j*B*w^5 := by
  let := fifteen_cm K
  intro A B
  let c:=fifteen_conj K
  have ce:c η=η^4 := by
    have v:=fifteen_conj_root K (by decide : (5:ℕ)≠0) hp.pow_eq_one
    apply mul_right_cancel₀ (show η≠0 from (hp.isUnit (by decide)).ne_zero)
    calc c η*η=1 :=v
         _=η^4*η := by rw [←pow_succ];exact hp.pow_eq_one.symm
  have AB:c A=B := by
    dsimp only [A,B];rw [map_sub,map_mul,map_natCast,ce,fifteen_conj_eisenstein]
  obtain ⟨w,e,ew⟩:=regular_cyclotomic_linear_fifth K L hp.pow_eq_one
  change A=(e:𝓞 K)*w^5 at ew
  let H:=c w
  let e':=(unitsComplexConj K e)
  have cE:c (e:𝓞 K)=(e':𝓞 K) := rfl
  have eH:B=(e':𝓞 K)*H^5 := by rw [←AB,ew,map_mul,map_pow,cE]
  let τ:=unitsMulComplexConjInv K e
  let T:(𝓞 K)ˣ:=τ.val
  have Tdef:T=e/e' := rfl
  have h30:T^30=1 := by
    have h:τ^(NumberField.Units.torsionOrder K)=1 := pow_card_eq_one'
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n:=15) (K:=K),if_neg (by decide : ¬Even 15)] at h
    exact congrArg Subtype.val h
  have t5:((T:𝓞 K)^6)^5=1 := by rw [←pow_mul];exact congrArg (fun t:(𝓞 K)ˣ => (t:𝓞 K)) h30
  obtain ⟨j,j5,ej⟩:=hp.eq_pow_of_pow_eq_one t5
  have Te:T*e'=e := by rw [Tdef,div_mul_cancel]
  have te:(T:𝓞 K)*(e':𝓞 K)=(e:𝓞 K) := congrArg (fun t:(𝓞 K)ˣ => (t:𝓞 K)) Te
  refine ⟨j,j5,w,(T:𝓞 K)*H,?_,?_,?_⟩
  · exact Associated.symm ⟨e,by rw [ew,mul_comm]⟩
  · rw [eH,mul_pow]
    exact (associated_unit_mul_left _ _ e'.isUnit).trans (associated_unit_mul_left _ _ (T.isUnit.pow 5)).symm
  · rw [ew,eH,mul_pow,ej,←te]
    ring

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
open NumberField Polynomial
open scoped NumberField

variable (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K]

theorem specialize_fifteenth {S:Type*} [CommRing S] (v:S) (hv:aeval v (cyclotomic 15 ℤ)=0) :
    ∃f:𝓞 K→ₐ[ℤ] S,f (fifteenth_root K)=v := by
  let h:=IsCyclotomicExtension.zeta_spec 15 ℚ K
  let B:=h.integralPowerBasis
  have bg:B.gen=fifteenth_root K := h.integralPowerBasis_gen
  have pm : minpoly ℤ B.gen=cyclotomic 15 ℤ := by
    rw [bg,←RingOfIntegers.minpoly_coe]
    exact (cyclotomic_eq_minpoly h (by decide)).symm
  refine ⟨B.lift v (pm ▸ hv),?_⟩
  rw [←bg];exact B.lift_gen .. 

abbrev FifthResidue := EMod 5
abbrev FifthDual := QuadraticAlgebra FifthResidue 0 0

instance fifthResidueFieldFact : Fact (∀r:ZMod 5,r^2≠(-1:ZMod 5)+(-1)*r) := ⟨by decide⟩
instance fifthResidueChar : CharP FifthResidue 5 :=
  charP_of_injective_algebraMap (fun _ _ h => QuadraticAlgebra.algebraMap_inj.mp h) 5
instance fifthDualChar : CharP FifthDual 5 :=
  charP_of_injective_algebraMap (fun _ _ h => QuadraticAlgebra.algebraMap_inj.mp h) 5

def residueOmega:FifthResidue := ⟨0,1⟩
def dualXi:FifthDual := ⟨residueOmega^2,2*residueOmega^2⟩
def dualEta:FifthDual := ⟨1,1⟩

private theorem xi_minpoly : aeval dualXi (cyclotomic 15 ℤ)=0 := by
  let := (⟨Nat.prime_five⟩:Fact (Nat.Prime 5))
  rw [←eval_map_algebraMap]
  change eval dualXi (map (Int.castRingHom FifthDual) (cyclotomic 15 ℤ))=0
  rw [map_cyclotomic_int,show 15=3*5 by decide,
    cyclotomic_mul_prime_eq_pow_of_not_dvd _ (by decide),cyclotomic_three,eval_pow]
  simp only [eval_add,eval_pow,eval_X,eval_one]
  decide

theorem specialize_fifth_dual : ∃f:𝓞 K→ₐ[ℤ] FifthDual,
    f ((fifteenth_root K)^3)=dualEta ∧
    ∀z:E, f (eisenstein_in_fifteenth K z)=⟨reduceE 5 z,0⟩ := by
  obtain ⟨f,hf⟩:=specialize_fifteenth K dualXi xi_minpoly
  refine ⟨f,by rw [map_pow,hf];decide,?_⟩
  rintro ⟨a,b⟩
  change f (a • (1:𝓞 K)+b • (fifteenth_root K)^5)=_
  simp only [zsmul_eq_mul,map_add,map_mul,map_intCast,map_pow,hf,mul_one]
  have c:dualXi^5=(⟨residueOmega,0⟩:FifthDual) := by decide
  rw [c]
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast,mul_zero,add_zero]
    apply QuadraticAlgebra.ext <;> simp [reduceE,residueOmega]
  · simp

theorem dual_fifth (z:FifthDual) : z^5=⟨z.re^5,0⟩ := by
  ext1
  · simp [pow_succ,QuadraticAlgebra.re_mul]
  · simp [pow_succ,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul]
    have c : (5:FifthResidue)=0 := by decide
    linear_combination (z.re^4*z.im)*c

theorem dual_eta_power (j:ℕ) : dualEta^j=(⟨1,(j:FifthResidue)⟩:FifthDual) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ,ih];ext1 <;> simp [dualEta,add_comm]

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes
open NumberField
open scoped NumberField
local instance : NoZeroDivisors FifthResidue := by
  let := (⟨Nat.prime_five⟩:Fact (Nat.Prime 5))
  infer_instance

private theorem regular_branch_residue {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5) (unit:¬5∣L.u) :
    let X:=reduceE 5 L.z
    let Y:=reduceE 5 (star L.z)
    let U:FifthResidue:=L.u
    U≠0 ∧ X+Y=U ∧ X*Y=U^2 := by
  intro X Y U
  let t:=tr L.z
  have un:(L.u:ZMod 5)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp unit
  have nv:¬5∣L.v := fun d => (by decide : ¬3∣5-1) (L.split 5 Nat.prime_five d)
  have tv : t^5-5*t^3*L.v+5*t*L.v^2=(L.u:ℤ)^5 := by simpa only [t,trace_power_five,L.norm] using L.power_trace
  have et := congrArg (fun n:ℤ => (n:ZMod 5)) tv
  push_cast at et
  have te:(t:ZMod 5)=(L.u:ZMod 5) := by
    let := (⟨Nat.prime_five⟩:Fact (Nat.Prime 5))
    simpa only [show (5:ZMod 5)=0 by decide,zero_mul,sub_zero,add_zero,ZMod.pow_card] using et
  have nz (n:ℕ) (no:¬5∣n) : (5:ZMod 25)*(n:ZMod 25)≠0 := by
    intro z
    obtain ⟨m,hm⟩ := (ZMod.natCast_eq_zero_iff (5*n) 25).mp (by push_cast;exact z)
    exact no ⟨m,by omega⟩
  have e:=congrArg (fun n:ℤ => (n:ZMod 25)) tv
  push_cast at e
  have zz := (by decide +kernel : ∀t v u:ZMod 25, 5*u≠0 → 5*v≠0 →
    t^5-5*t^3*v+5*t*v^2=u^5 → 5*v=5*u^2) _ _ _ (nz L.u unit) (nz L.v nv) e
  have d : (25:ℤ)∣5*((L.v:ℤ)-(L.u:ℤ)^2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast;linear_combination zz
  obtain ⟨m,hm⟩:=d
  have vfive:= (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (show (5:ℤ)∣(L.v:ℤ)-(L.u:ℤ)^2 from ⟨m,by linarith⟩)
  push_cast at vfive
  have st:Y=star X := by dsimp [X,Y,reduceE];ext <;> simp
  have uv : U=algebraMap (ZMod 5) FifthResidue (L.u:ZMod 5) := (map_natCast ..).symm
  refine ⟨?_,?_,?_⟩
  · rw [uv]
    exact fun h => un (QuadraticAlgebra.algebraMap_inj.mp (h.trans (map_zero _).symm))
  · rw [st,reduced_trace,show tr L.z=t by rfl,te,uv]
  · dsimp only [X,Y];rw [←map_mul,←QuadraticAlgebra.algebraMap_norm_eq_mul_star,L.norm,map_natCast,map_natCast,uv]
    simpa only [map_natCast,map_pow] using congrArg (algebraMap (ZMod 5) FifthResidue) (sub_eq_zero.mp vfive)

private theorem resolve_exponent {X Y U W H:FifthResidue} (u:U≠0) (w:W≠0)
    (t:X+Y=U) (v:X*Y=U^2) {j:ℕ} (j5:j<5)
    (a:(X-U)*H=(Y-U)*W)
    (d: -U*H=((j:FifthResidue)*(Y-U)+U)*W) : j=1 := by
  have aa : Y*H=X*W := by rw [←t] at a;linear_combination -a
  have dd : U*H=((j:FifthResidue)*X-U)*W := by rw [←t] at d ⊢;linear_combination -d
  have k : ((j:FifthResidue)-1)*U^2*W=0 := by
    calc ((j:FifthResidue)-1)*U^2*W=((j:FifthResidue)*(X*Y)-U*(X+Y))*W := by rw [v,t];ring
         _ = Y*(((j:FifthResidue)*X-U)*W)-U*(X*W) := by ring
         _ = 0 := by rw [←dd,←aa];ring
  have m:= (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_right w)).resolve_right (pow_ne_zero _ u)
  have r:((j:FifthResidue))=1 := sub_eq_zero.mp m
  interval_cases j <;> first | rfl | contradiction

private theorem detect_ratio_class {R:Type*} [CommRing R] (f:R→+*FifthDual)
    {A B η w h:R} {X Y U:FifthResidue} {j:ℕ} (aw:Associated A (w^5))
    (eq:A*h^5=η^j*B*w^5) (ef:f η=dualEta)
    (aF:f A=(⟨X-U,-U⟩:FifthDual)) (bF:f B=(⟨Y-U,U⟩:FifthDual))
    (un:U≠0) (XY:X+Y=U) (Xv:X*Y=U^2) (zn:X-U≠0) (j5:j<5) : j=1 := by
  let W:=(f w).re^5
  let H:=(f h).re^5
  have wn:W≠0 := by
    intro zz
    obtain ⟨g,ag⟩:=aw.symm.dvd
    change A=w^5*g at ag
    change (f w).re^5=0 at zz
    have zero : (f w)^5=0 := (dual_fifth (f w)).trans (by rw [zz];rfl)
    have fAz : f A=0 := calc
      f A=f (w^5*g) := congrArg f ag
      _ = f (w^5)*f g := map_mul f _ _
      _ = (f w)^5*f g := congrArg (fun d:FifthDual=>d*f g) (map_pow f w 5)
      _ = 0 := by rw [zero,zero_mul]
    exact zn (congrArg QuadraticAlgebra.re (aF.symm.trans fAz))
  have fg : (⟨X-U,-U⟩:FifthDual)*(⟨H,0⟩:FifthDual)=
      (⟨1,(j:FifthResidue)⟩:FifthDual)*(⟨Y-U,U⟩:FifthDual)*(⟨W,0⟩:FifthDual) := by
    have e : f A*(f h)^5=(f η)^j*f B*(f w)^5 := calc
      f A*(f h)^5=f (A*h^5) := by rw [map_mul f A (h^5),map_pow f h 5]
      _ = f (η^j*B*w^5) := congrArg f eq
      _ = (f η)^j*f B*(f w)^5 := by rw [map_mul f (η^j*B) (w^5),map_mul f (η^j) B,map_pow f η j,map_pow f w 5]
    have l:=congrArg₂ (fun a b:FifthDual=>a*b) aF (dual_fifth (f h))
    have rj:=(congrArg (fun a:FifthDual=>a^j) ef).trans (dual_eta_power j)
    have r:=congrArg₂ (fun a b:FifthDual=>a*b)
      (congrArg₂ (fun a b:FifthDual=>a*b) rj bF) (dual_fifth (f w))
    change f A*(f h)^5 = (⟨X-U,-U⟩:FifthDual)*(⟨H,0⟩:FifthDual) at l
    change (f η)^j*f B*(f w)^5 = (⟨1,(j:FifthResidue)⟩:FifthDual)*(⟨Y-U,U⟩:FifthDual)*(⟨W,0⟩:FifthDual) at r
    exact Eq.trans l.symm (Eq.trans e r)
  have zer:=congrArg QuadraticAlgebra.re fg
  have der:=congrArg QuadraticAlgebra.im fg
  apply resolve_exponent (X:=X) (Y:=Y) (U:=U) (W:=W) (H:=H) un wn XY Xv j5
  · simpa [H,W,QuadraticAlgebra.re_mul] using zer
  · simpa [H,W,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul,add_comm,mul_comm] using der

set_option maxHeartbeats 1500000 in
theorem regular_cyclotomic_unit_class (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K]
    {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5) (nu:¬5∣L.u) :
    let η:=(fifteenth_root K)^3
    let A:=eisenstein_in_fifteenth K L.z-η*(L.u:𝓞 K)
    let B:=eisenstein_in_fifteenth K (star L.z)-η^4*(L.u:𝓞 K)
    ∃w h:𝓞 K, Associated A (w^5) ∧ Associated B (h^5) ∧ A*h^5=η*B*w^5 := by
  intro η A B
  have hp:IsPrimitiveRoot η 5 := (fifteenth_root_spec K).pow (by decide) (by decide : 15=3*5)
  obtain ⟨j,j5,w,h,aw,bh,eq⟩:=cyclotomic_conjugate_quintic_ratio K L hp
  change A*h^5=η^j*B*w^5 at eq
  let X:=reduceE 5 L.z
  let Y:=reduceE 5 (star L.z)
  let U:FifthResidue:=L.u
  obtain ⟨un,XY,Xv⟩:=regular_branch_residue L nu
  have zn:X-U≠0 := by
    intro z
    have t:X=U:=sub_eq_zero.mp z
    have yy:Y=0 := by change X+Y=U at XY;linear_combination XY-t
    change X*Y=U^2 at Xv;rw [yy,mul_zero] at Xv
    exact (pow_ne_zero 2 un) Xv.symm
  obtain ⟨f,ef,ez⟩:=specialize_fifth_dual K
  change f η=dualEta at ef
  have aF:f A=(⟨X-U,-U⟩:FifthDual) := by
    dsimp only [A];rw [map_sub,map_mul,map_natCast,ef,ez];ext1 <;> simp [dualEta,X,U]
  have bF:f B=(⟨Y-U,U⟩:FifthDual) := by
    dsimp only [B];rw [map_sub,map_mul,map_natCast,map_pow,ef,ez,dual_eta_power]
    ext1 <;> simp [Y,U]
    have e:(4:FifthResidue)= -1 := by decide
    rw [e];ring
  have jj:j=1:=detect_ratio_class f.toRingHom aw eq ef aF bF un XY Xv zn j5
  exact ⟨w,h,aw,bh,by simpa only [jj,pow_one] using eq⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The two opposite primitive roots force a 25-torsion element in
the residue field at either coincidence of the conjugate triple. -/
theorem inverse_pair_fifth_order {F:Type*} [Field F] {e X Y U:F}
    (ep:IsPrimitiveRoot e 5)
    (root : ∀η:F, (η=e ∨ η=e^4) → Y-η^4*U≠0 →
      ∃r:F,X-η*U=η*(Y-η^4*U)*r^5)
    (branch : (U=0 ∧ X≠0 ∧ Y≠0) ∨ (U≠0 ∧ X+Y=U ∧ X*Y=0)) :
    ∃s:F,orderOf s=25 := by
  classical
  let := (⟨Nat.prime_five⟩:Fact (Nat.Prime 5))
  have e5:=ep.pow_eq_one
  have en:e≠0:=(ep.isUnit (by decide)).ne_zero
  have e1:=ep.ne_one (by decide)
  have f1:e^4≠1:=mt (ep.pow_eq_one_iff_dvd 4).mp (by decide)
  have e16:(e^4)^4=e := by rw [←pow_mul,show 4*4=5*3+1 by decide,pow_succ,pow_mul,e5,one_pow,one_mul]
  have first := root e (by simp)
  have second := root (e^4) (by simp)
  rw [e16] at second
  have finish {s g:F} (sg:s^5=g) (gp:IsPrimitiveRoot g 5) :
      orderOf s=25 := by
    apply orderOf_eq_prime_pow (p:=5) (n:=1)
    · rw [pow_one,sg];exact gp.ne_one (by decide)
    · change s^(5*5)=1;rw [pow_mul,sg,gp.pow_eq_one]
  rcases branch with ⟨rfl,Xn,Yn⟩|⟨Un,st,xy⟩
  · simp only [mul_zero,sub_zero] at first second
    obtain ⟨s,ss⟩:=first Yn
    obtain ⟨t,tt⟩:=second Yn
    have sn:s≠0 := by intro v;rw [v,zero_pow (by decide : (5:ℕ)≠0),mul_zero] at ss;exact Xn ss
    refine ⟨t/s,finish (g:=e^2) ?_ (ep.pow_of_coprime 2 (by decide))⟩
    rw [div_pow,div_eq_iff (pow_ne_zero _ sn)]
    apply mul_left_cancel₀ Yn
    linear_combination e*(ss-tt)-Y*t^5*e5
  · rcases mul_eq_zero.mp xy with z|z
    · have yu:Y=U := by simpa only [z,zero_add] using st
      have ne {k:F} (kn:k≠1) : Y-k*U≠0 := by rw [yu,show U-k*U=(1-k)*U by ring];exact mul_ne_zero (sub_ne_zero.mpr kn.symm) Un
      obtain ⟨s,ss⟩:=first (ne f1)
      obtain ⟨t,tt⟩:=second (ne e1)
      rw [z,yu,zero_sub] at ss tt
      have s5:(e^4-1)*s^5=1 := by
        apply mul_left_cancel₀ (mul_ne_zero en Un);linear_combination ss
      have t5:(e-1)*t^5=1 := by
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 en) Un);linear_combination tt
      have tn:t≠0 := by intro h;rw [h] at t5;simp at t5
      refine ⟨-s/t,finish (g:=e) ?_ ep⟩
      rw [div_pow,(by decide : Odd 5).neg_pow,div_eq_iff (pow_ne_zero _ tn)]
      apply mul_left_cancel₀ (sub_ne_zero.mpr e1)
      linear_combination e*s5-e*t5-s^5*e5
    · have xu:X=U := by simpa only [z,add_zero] using st
      have ne {k:F} (kn:k≠0) : Y-k*U≠0 := by rw [z,zero_sub,neg_ne_zero];exact mul_ne_zero kn Un
      obtain ⟨s,ss⟩:=first (ne (pow_ne_zero _ en))
      obtain ⟨t,tt⟩:=second (ne en)
      rw [z,xu,zero_sub] at ss tt
      have s5:s^5=e-1 := by apply mul_left_cancel₀ Un;linear_combination ss-U*s^5*e5
      have t5:t^5=e^4-1 := by apply mul_left_cancel₀ Un;linear_combination tt-U*t^5*e5
      have tn:t≠0 := by intro h;rw [h,zero_pow (by decide : (5:ℕ)≠0)] at t5;exact f1 (by linear_combination -t5)
      refine ⟨-s/t,finish (g:=e) ?_ ep⟩
      rw [div_pow,(by decide : Odd 5).neg_pow,div_eq_iff (pow_ne_zero _ tn),s5,t5]
      linear_combination -e5

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes
open NumberField Polynomial
open scoped NumberField

private theorem evaluate_ratio {R F:Type*} [CommRing R] [Field F] (f:R→+*F)
    {A B η w h:R} (d:h^5∣B) (eq:A*h^5=η*B*w^5) (bn:f B≠0) :
    ∃s:F,f A=f η*f B*s^5 := by
  obtain ⟨g,eg⟩:=d
  have hn:f h≠0 := by intro z;apply bn;rw [eg,map_mul,map_pow,z,zero_pow (by decide : (5:ℕ)≠0),zero_mul]
  refine ⟨f w/f h,?_⟩
  rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero 5 hn)]
  simpa only [map_mul,map_pow] using congrArg f eq

theorem regular_quintic_field_criterion (K:Type*) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K]
    {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5)
    (cover : let η:=(fifteenth_root K)^3
             let A:=eisenstein_in_fifteenth K L.z-η*(L.u:𝓞 K)
             let B:=eisenstein_in_fifteenth K (star L.z)-η^4*(L.u:𝓞 K)
             ∃w h:𝓞 K, Associated A (w^5) ∧ Associated B (h^5) ∧ A*h^5=η*B*w^5)
    {F:Type*} [Field F] {γ:F} (γp:IsPrimitiveRoot γ 15)
    (branch : ((L.u:F)=0 ∧ (L.v:F)≠0) ∨
      ((L.u:F)≠0 ∧ (L.v:F)=0 ∧ ((tr L.z:ℤ):F)=(L.u:F))) :
    ∃s:F,orderOf s=25 := by
  let η:𝓞 K:=(fifteenth_root K)^3
  let A:=eisenstein_in_fifteenth K L.z-η*(L.u:𝓞 K)
  let B:=eisenstein_in_fifteenth K (star L.z)-η^4*(L.u:𝓞 K)
  obtain ⟨w,h,aw,bh,eq⟩:=cover
  change A*h^5=η*B*w^5 at eq
  change Associated B (h^5) at bh
  have lift {g:F} (gp:IsPrimitiveRoot g 15) : ∃f:𝓞 K→ₐ[ℤ]F,f (fifteenth_root K)=g := by
    apply specialize_fifteenth
    rw [←eval_map_algebraMap]
    change eval g (map (Int.castRingHom F) (cyclotomic 15 ℤ))=0
    rw [map_cyclotomic_int];exact gp.isRoot_cyclotomic (by decide)
  obtain ⟨f,hf⟩:=lift γp
  obtain ⟨k,hk⟩:=lift (γp.pow_of_coprime 4 (by decide))
  let e:=γ^3
  let X:=f (eisenstein_in_fifteenth K L.z)
  let Y:=f (eisenstein_in_fifteenth K (star L.z))
  have eqf (z:E) : k (eisenstein_in_fifteenth K z)=f (eisenstein_in_fifteenth K z) := by
    obtain ⟨a,b⟩:=z
    change k (a • (1:𝓞 K)+b • (fifteenth_root K)^5)=f (a • (1:𝓞 K)+b • (fifteenth_root K)^5)
    simp only [zsmul_eq_mul,mul_one,map_add,map_mul,map_intCast,map_pow,hk,hf]
    rw [←pow_mul,show 4*5=15+5 by decide,pow_add,γp.pow_eq_one,one_mul]
  have fe:f η=e := by dsimp only [η,e];rw [map_pow,hf]
  have ke:k η=e^4 := by dsimp only [η,e];rw [map_pow,hk];ring
  have prod : X*Y=(L.v:F) := by
    dsimp only [X,Y];rw [←map_mul,←map_mul,←QuadraticAlgebra.algebraMap_norm_eq_mul_star,L.norm,map_natCast,map_natCast,map_natCast]
  have st:X+Y=((tr L.z:ℤ):F) := by
    have v (z:E):z+star z=algebraMap ℤ E (tr z) := by
      obtain ⟨a,b⟩:=z
      ext
      · change a+(a+-1*b)=2*a-b;ring
      · change b+-b=0;ring
    dsimp only [X,Y];rw [←map_add,←map_add,v,algebraMap_int_eq]
    change f (eisenstein_in_fifteenth K ((tr L.z:ℤ):E))=_
    rw [map_intCast,map_intCast]
  apply inverse_pair_fifth_order (X:=X) (Y:=Y) (U:=(L.u:F))
    (show IsPrimitiveRoot e 5 from γp.pow (by decide) (by decide : 15=3*5))
  · intro θ choices nz
    rcases choices with rfl|rfl
    · have aF:f A=X-e*(L.u:F) := by dsimp only [A,X];rw [map_sub,map_mul,fe,map_natCast]
      have bF:f B=Y-e^4*(L.u:F) := by dsimp only [B,Y];rw [map_sub,map_mul,map_pow,fe,map_natCast]
      obtain ⟨s,ss⟩:=evaluate_ratio f.toRingHom bh.symm.dvd eq (bF ▸ nz)
      exact ⟨s,by simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aF,bF,fe] using ss⟩
    · have aK:k A=X-e^4*(L.u:F) := by dsimp only [A,X];rw [map_sub,map_mul,ke,map_natCast,eqf]
      have bK:k B=Y-(e^4)^4*(L.u:F) := by dsimp only [B,Y];rw [map_sub,map_mul,map_pow,ke,map_natCast,eqf]
      obtain ⟨s,ss⟩:=evaluate_ratio k.toRingHom bh.symm.dvd eq (bK ▸ nz)
      exact ⟨s,by simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aK,bK,ke] using ss⟩
  · rcases branch with ⟨zu,vn⟩|⟨un,vz,tt⟩
    · have mn:X*Y≠0 := fun h=>vn (prod.symm.trans h)
      exact Or.inl ⟨zu,(mul_ne_zero_iff.mp mn).1,(mul_ne_zero_iff.mp mn).2⟩
    · exact Or.inr ⟨un,st.trans tt,prod.trans vz⟩

theorem field_has_fifteenth_root {q:ℕ} (qp:q.Prime) (q3:q≠3) (q5:q≠5) :
    letI : Fact q.Prime:=⟨qp⟩
    ∃γ:GaloisField q 4,IsPrimitiveRoot γ 15 := by
  let := (⟨qp⟩:Fact q.Prime)
  let F:=GaloisField q 4
  let := Fintype.ofFinite F
  have cop : q.Coprime 15 := qp.coprime_iff_not_dvd.mpr (by
    intro h
    rcases qp.dvd_mul.mp (show q∣3*5 from h) with h|h
    · exact q3 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp h)
    · exact q5 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_five).mp h))
  obtain ⟨w,hw⟩ := (ZMod.isUnit_iff_coprime q 15).mpr cop
  have modh : q^4 ≡ 1 [MOD 15] := (ZMod.natCast_eq_natCast_iff ..).mp (by
    push_cast;rw [←hw];exact (congrArg (fun a:(ZMod 15)ˣ => (a:ZMod 15))
      ((by decide +kernel : ∀a:(ZMod 15)ˣ,a^4=1) w)))
  have qpos : 0<q^4:=Nat.pow_pos qp.pos
  have dv:= (Nat.modEq_iff_dvd' (by omega : 1≤q^4)).mp modh.symm
  have fc:Nat.card F=q^4:=GaloisField.card q 4 (by decide)
  have card:Nat.card Fˣ=q^4-1 := by rw [Nat.card_units,fc]
  obtain ⟨g,hg⟩:=IsCyclic.exists_ofOrder_eq_natCard (α:=Fˣ)
  have gp:IsPrimitiveRoot (g:F) (q^4-1) := IsPrimitiveRoot.coe_units_iff.mpr
    (IsPrimitiveRoot.iff_orderOf.mpr (hg.trans card))
  obtain ⟨k,hk⟩:=dv
  have ls:=Nat.pow_le_pow_left qp.two_le 4
  exact ⟨(g:F)^k,gp.pow (by omega) (hk.trans (mul_comm ..))⟩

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

/-- Translation by the scalar fifth-power root raises the order of a
nontrivial reduced trace ratio from five to twenty-five. -/
theorem fifth_trace_prime_order_twentyfive {x y:ℤ} {b q:ℕ} (L:SignedPowerLayer x y b 5)
    (qp:q.Prime) (qu:q∣L.u) (qt:¬(q:ℤ)∣tr L.z) :
    (q%3=1 ∧ 75∣q-1) ∨ (q%3=2 ∧ 75∣q+1) := by
  let := (⟨qp⟩:Fact q.Prime)
  obtain ⟨w,ew,_,_⟩ := translated_eisenstein_fifth L
  have uz := (ZMod.natCast_eq_zero_iff _ _).mpr qu
  have qv : (L.v:ZMod q)≠0 := fun h => (Nat.not_coprime_of_dvd_of_dvd qp.one_lt qu
    ((ZMod.natCast_eq_zero_iff _ _).mp h)) L.cop
  have uz' : (L.u:EMod q)=0 := by
    have h:=congrArg (algebraMap (ZMod q) (EMod q)) uz
    simpa only [map_natCast,map_zero] using h
  have wp : (reduceE q w)^5=reduceE q L.z := by
    have h:=congrArg (reduceE q) ew
    rwa [map_sub,map_natCast,uz',sub_zero,map_pow,eq_comm] at h
  have wu : IsUnit (reduceE q w) := by
    apply isUnit_of_dvd_unit (dvd_pow_self _ (by decide : (5:ℕ)≠0))
    rw [wp,QuadraticAlgebra.isUnit_iff_norm_isUnit,reduced_norm,L.norm,Int.cast_natCast]
    exact isUnit_iff_ne_zero.mpr qv
  have full : (reduceE q w)^(5^(1+1))+(star (reduceE q w))^(5^(1+1))=0 := by
    change (reduceE q w)^(5*5)+(star (reduceE q w))^(5*5)=0
    rw [pow_mul,pow_mul,←star_pow,wp]
    have h:=reduced_trace q (L.z^5)
    rwa [map_pow,star_pow,L.power_trace,Int.cast_pow,Int.cast_natCast,uz,
      zero_pow (by decide),map_zero] at h
  have prev : (reduceE q w)^(5^1)+(star (reduceE q w))^(5^1)≠0 := by
    rw [pow_one,←star_pow,wp,reduced_trace]
    intro h
    exact qt ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (QuadraticAlgebra.algebraMap_inj.mp (h.trans (map_zero _).symm)))
  rcases quadratic_ratio_order_power (k:=1) Nat.prime_five (by decide) qp
    (by rintro rfl;exact L.no_three qu) wu full prev with ⟨h,d⟩|⟨h,d⟩
  · exact Or.inl ⟨h,(by decide : Nat.Coprime 3 25).mul_dvd_of_dvd_of_dvd (by omega) d⟩
  · exact Or.inr ⟨h,(by decide : Nat.Coprime 3 25).mul_dvd_of_dvd_of_dvd (by omega) d⟩

/-- At a prime of the quadratic factor, evaluation at the vanishing
Eisenstein component turns the scalar root into an ordinary fifth power. -/
theorem fifth_marks_mod_norm_prime {x y:ℤ} {b q:ℕ} (L:SignedPowerLayer x y b 5)
    (qp:q.Prime) (qv:q∣L.v) : ∃s h:ZMod q,s^5=(L.u:ZMod q) ∧ h^5=((tr L.z:ℤ):ZMod q)-(L.u:ZMod q) := by
  let := (⟨qp⟩:Fact q.Prime)
  obtain ⟨w,ew,_,_⟩ := translated_eisenstein_fifth L
  let X:ZMod q:=L.z.re
  let Y:ZMod q:=L.z.im
  have v0:=(ZMod.natCast_eq_zero_iff _ _).mpr qv
  have un : (L.u:ZMod q)≠0 := fun h => (Nat.not_coprime_of_dvd_of_dvd qp.one_lt
    ((ZMod.natCast_eq_zero_iff _ _).mp h) qv) L.cop
  have N : X^2-X*Y+Y^2=0 := by
    have h:=congrArg (fun n:ℤ => (n:ZMod q)) L.norm
    rw [eis_norm] at h
    push_cast at h
    exact h.trans v0
  have T : ((tr L.z:ℤ):ZMod q)^5=(L.u:ZMod q)^5 := by
    have h:=L.power_trace
    rw [trace_power_five,L.norm] at h
    have j:=congrArg (fun n:ℤ => (n:ZMod q)) h
    push_cast at j
    simpa only [v0,mul_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,add_zero] using j
  have yn : Y≠0 := by
    intro e
    have xx : X=0 := by simpa [e] using N
    have tz : ((tr L.z:ℤ):ZMod q)=0 := by
      dsimp only [tr];push_cast
      change 2*X-Y=0;rw [e,xx];ring
    exact (pow_ne_zero 5 un) (by rw [←T,tz,zero_pow (by decide)])
  let c:ZMod q:= -X/Y
  have rt : c*c=(-1:ZMod q) • (1:ZMod q)+(-1:ZMod q) • c := by
    dsimp [c]
    field_simp
    linear_combination N
  let f : EMod q →ₐ[ZMod q] ZMod q := QuadraticAlgebra.lift ⟨c,rt⟩
  have z0 : f (reduceE q L.z)=0 := by
    change X*1+Y*c=0
    dsimp only [c];field_simp;ring
  have h := congrArg f (congrArg (reduceE q) ew)
  rw [map_sub,map_natCast,map_pow,map_sub,map_natCast,map_pow,z0,zero_sub] at h
  have raw := congrArg (reduceE q) ew
  rw [map_sub,map_natCast,map_pow] at raw
  have es := congrArg star raw
  rw [star_sub,star_natCast,star_pow] at es
  have zt := congrArg f (reduced_trace q L.z)
  rw [map_add,z0,zero_add,AlgHom.commutes] at zt
  have hs := congrArg f es
  rw [map_sub,map_natCast,map_pow,zt] at hs
  refine ⟨-f (reduceE q w),f (star (reduceE q w)),?_,hs.symm⟩
  rw [(by decide : Odd 5).neg_pow,←h,neg_neg]

theorem fifth_mark_mod_norm_prime {x y:ℤ} {b q:ℕ} (L:SignedPowerLayer x y b 5)
    (qp:q.Prime) (qv:q∣L.v) : ∃s:ZMod q,s^5=(L.u:ZMod q) := by
  obtain ⟨s,_,hs,_⟩:=fifth_marks_mod_norm_prime L qp qv
  exact ⟨s,hs⟩

/-- A prime in the norm away from the trace coincidence is one modulo
seventy-five even though the exponent in the original equation is only five. -/
theorem fifth_norm_prime_order_twentyfive {x y:ℤ} {b q:ℕ} (L:SignedPowerLayer x y b 5)
    (nu:¬5∣L.u) (qp:q.Prime) (qv:q∣L.v) (qt:¬(q:ℤ)∣tr L.z-(L.u:ℤ)) :
    75∣q-1 := by
  let := (⟨qp⟩:Fact q.Prime)
  let := (⟨Nat.prime_five⟩:Fact (Nat.Prime 5))
  obtain ⟨a,_,_,_,_,_,at',_⟩ := translated_quintic_marks L nu
  obtain ⟨s,sp⟩ := fifth_mark_mod_norm_prime L qp qv
  have un : (L.u:ZMod q)≠0 := fun h => (Nat.not_coprime_of_dvd_of_dvd qp.one_lt
    ((ZMod.natCast_eq_zero_iff _ _).mp h) qv) L.cop
  have trq:=congrArg (fun n:ℤ => (n:ZMod q)) at'
  push_cast at trq
  let U := (a:ZMod q)/s
  have U5 : U^5=((tr L.z:ℤ):ZMod q)/(L.u:ZMod q) := by
    dsimp only [U];rw [div_pow,←trq,sp]
  have T : ((tr L.z:ℤ):ZMod q)^5=(L.u:ZMod q)^5 := by
    have h:=L.power_trace
    rw [trace_power_five,L.norm] at h
    have j:=congrArg (fun n:ℤ => (n:ZMod q)) h
    push_cast at j
    simpa only [(ZMod.natCast_eq_zero_iff _ _).mpr qv,mul_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,add_zero] using j
  have h25 : U^(5^(1+1))=1 := by
    change U^(5*5)=1
    rw [pow_mul,U5,div_pow,div_eq_iff (pow_ne_zero _ un),one_mul,T]
  have h5 : U^(5^1)≠1 := by
    rw [pow_one,U5];intro h;apply qt
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast;exact sub_eq_zero.mpr ((div_eq_one_iff_eq un).mp h)
  have U0 : U≠0 := by intro e;rw [e] at h25;norm_num at h25
  have H := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one U0)
  rw [orderOf_eq_prime_pow h5 h25] at H
  exact (by decide : Nat.Coprime 3 25).mul_dvd_of_dvd_of_dvd (L.split q qp qv) H

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- Every base prime, including primes on the coincident trace and norm
components, is a fourth root of one modulo twenty-five. -/
theorem regular_quintic_base_prime_fourth {x y:ℤ} {b q:ℕ} (L:SignedPowerLayer x y b 5)
    (nu:¬5∣L.u) (qp:q.Prime) (qd:q∣b) : 25∣q^4-1 := by
  let := (⟨qp⟩:Fact q.Prime)
  let F:=GaloisField q 4
  let := Fintype.ofFinite F
  have either:=qp.dvd_mul.mp (show q∣L.u*L.v by simpa only [←L.base] using qd)
  have q3:q≠3 := by rintro rfl;rcases either with h|h;exact L.no_three h;exact (by decide : ¬3∣3-1) (L.split 3 qp h)
  have q5:q≠5 := by rintro rfl;rcases either with h|h;exact nu h;exact (by decide : ¬3∣5-1) (L.split 5 qp h)
  obtain ⟨γ,gp⟩:=field_has_fifteenth_root qp q3 q5
  by_cases plain : q∣L.v ∧ ¬(q:ℤ)∣tr L.z-(L.u:ℤ)
  · have d:=fifth_norm_prime_order_twentyfive L nu qp plain.1 plain.2
    have d' : q-1∣q^4-1 := by simpa using Nat.sub_dvd_pow_sub_pow q 1 4
    exact (show 25∣75 by decide).trans (d.trans d')
  have br : ((L.u:F)=0 ∧ (L.v:F)≠0) ∨
      ((L.u:F)≠0 ∧ (L.v:F)=0 ∧ ((tr L.z:ℤ):F)=(L.u:F)) := by
    rcases either with qu|qv
    · exact Or.inl ⟨(CharP.cast_eq_zero_iff F q _).mpr qu,fun d => (Nat.not_coprime_of_dvd_of_dvd qp.one_lt
        qu ((CharP.cast_eq_zero_iff F q _).mp d)) L.cop⟩
    · have rt : (q:ℤ)∣tr L.z-(L.u:ℤ) := Classical.byContradiction fun n => plain ⟨qv,n⟩
      have rz:=(CharP.intCast_eq_zero_iff F q _).mpr rt
      push_cast at rz
      exact Or.inr ⟨fun d => (Nat.not_coprime_of_dvd_of_dvd qp.one_lt ((CharP.cast_eq_zero_iff F q _).mp d) qv) L.cop,
        (CharP.cast_eq_zero_iff F q _).mpr qv,sub_eq_zero.mp rz⟩
  have crit (K:Type) [Field K] [NumberField K] [IsCyclotomicExtension {15} ℚ K] :
      ∃s:F,orderOf s=25 := regular_quintic_field_criterion K L (regular_cyclotomic_unit_class K L nu) gp br
  have ent : ∃s:F,orderOf s=25 := by
    apply @crit (CyclotomicField 15 ℚ) _ _ ?_
    convert! CyclotomicField.isCyclotomicExtension 15 ℚ using 1 <;> exact Subsingleton.elim _ _
  obtain ⟨s,ord⟩:=ent
  have sn:s≠0 := by intro h;rw [h,orderOf_zero] at ord;omega
  have pow:=FiniteField.pow_card_sub_one_eq_one s sn
  have fc:Fintype.card F=q^4 := Nat.card_eq_fintype_card.symm.trans (GaloisField.card q 4 (by decide))
  rw [fc] at pow
  exact ord ▸ orderOf_dvd_of_pow_eq_one pow

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The ramified cubic difference lifts to a point on the cubic twist of
the Fermat quintic over the Eisenstein integers. The factors are proven
coprime using both their product and their squared difference. -/
theorem ramified_quintic_trace_root_signed {a:ℤ} {d u v:ℕ} (uv:u.Coprime v) (v3:¬3∣v)
    (hd:d=81*u^5) (hf:3*a^2+3*a*d+(d:ℤ)^2=3*(v:ℤ)^5) :
    ∃ W:E, W.norm=3*(v:ℤ) ∧ tr (W^5)=3*(3*(u:ℤ))^5 := by
  let j := 27*u^5
  have dj : d=3*j := by dsimp [j]; omega
  let γ : E := ⟨-(a:ℤ)-2*(j:ℤ),-(j:ℤ)⟩
  let lam : E := ⟨1,2⟩
  have hγ : γ.norm=(v:ℤ)^5 := by
    rw [dj] at hf
    push_cast at hf
    rw [eis_norm]; dsimp [γ]
    linarith only [hf]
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

theorem ramified_quintic_trace_root {a d u v:ℕ} (uv:u.Coprime v) (v3:¬3∣v)
    (hd:d=81*u^5) (hf:quad a d=3*v^5) :
    ∃ W:E, W.norm=3*(v:ℤ) ∧ tr (W^5)=3*(3*(u:ℤ))^5 := by
  apply ramified_quintic_trace_root_signed (a:=(a:ℤ)) uv v3 hd
  dsimp only [quad] at hf
  exact_mod_cast hf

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
theorem ramified_trace_square_descent_of_root {u v:ℕ} (uv:u.Coprime v)
    (v3:¬3∣v) (root:∃W:E,W.norm=3*(v:ℤ) ∧ tr (W^5)=3*(3*(u:ℤ))^5) :
    ∃ A B:ℕ, A.Coprime B ∧ u=5*A*B ∧ ¬3∣B ∧ ¬5∣B ∧
      let M := (16875*(A:ℤ)^5)
      (9*M^4-15*M^2*(v:ℤ)+5*(v:ℤ)^2).natAbs=5*B^5 ∧ ∃I:ℤ,I^2=4*(v:ℤ)-3*M^2 := by
  obtain ⟨W,wn,wt⟩ := root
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
  have u5 : 5∣u := by
    have m := ramified_trace_ne_unit_five wt
    have dd : (5:ℕ)∣3*u := by exact_mod_cast m
    exact (Nat.prime_five.dvd_mul.mp dd).resolve_left (by decide)
  obtain ⟨A,B,AB,th,ue,co,b3,b5⟩ := ramified_trace_split uv v3 u5 eq
  have absθ : |θ|=16875*(A:ℤ)^5 := by
    simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
      using congrArg (fun n:ℕ => (n:ℤ)) th
  refine ⟨A,B,AB,ue,b3,b5,?_⟩
  dsimp only
  rw [←absθ,Even.pow_abs (by decide : Even 4),sq_abs]
  refine ⟨co,W.im,?_⟩
  rw [tr] at hθ
  rw [eis_norm] at wn
  nlinarith only [wn,congrArg (fun n:ℤ => n^2) hθ]

theorem ramified_quintic_trace_square_descent {a d u v:ℕ} (uv:u.Coprime v)
    (v3:¬3∣v) (hd:d=81*u^5) (hf:quad a d=3*v^5) :
    ∃ A B:ℕ, A.Coprime B ∧ u=5*A*B ∧ ¬3∣B ∧ ¬5∣B ∧
      let M := (16875*(A:ℤ)^5)
      (9*M^4-15*M^2*(v:ℤ)+5*(v:ℤ)^2).natAbs=5*B^5 ∧ ∃I:ℤ,I^2=4*(v:ℤ)-3*M^2 :=
  ramified_trace_square_descent_of_root uv v3 (ramified_quintic_trace_root uv v3 hd hf)

theorem ramified_quintic_trace_descent {a d u v:ℕ} (uv:u.Coprime v)
    (v3:¬3∣v) (hd:d=81*u^5) (hf:quad a d=3*v^5) :
    ∃ A B:ℕ, A.Coprime B ∧ u=5*A*B ∧ ¬3∣B ∧ ¬5∣B ∧
      let M := (16875*(A:ℤ)^5)
      (9*M^4-15*M^2*(v:ℤ)+5*(v:ℤ)^2).natAbs=5*B^5 := by
  obtain ⟨A,B,c,e,b3,b5,f,_⟩ := ramified_quintic_trace_square_descent uv v3 hd hf
  exact ⟨A,B,c,e,b3,b5,f⟩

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

def fifthFactor (w:G) := w.norm^2+5*w.norm*w.im^2+5*w.im^4

theorem golden_fifth_im (w:G) : (w^5).im=5*w.im*fifthFactor w := by
  simp only [fifthFactor,golden_norm,pow_succ w,pow_zero,one_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_mul]
  ring

/-- A primitive fifth-power conjugate product with a scalar, nonzero
residue modulo five has a genuine fifth root in the golden integer ring. -/
theorem golden_fifth_root {α:G} (cp:IsRelPrime α (star α)) {V:ℤ}
    (eq:α.norm=V^5) (im:5∣α.im) (re:¬5∣α.re) : ∃ w:G, α=w^5 := by
  have fac : α*star α=(V:G)^5 := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,eq,map_pow,algebraMap_int_eq]
    rfl
  let := UniqueFactorizationMonoid.toGCDMonoid G
  obtain ⟨w,e,he⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr cp) fac
  let z := (e:G)
  have scalar : 5∣(w^5).im := ⟨w.im*fifthFactor w,by rw [golden_fifth_im];ring⟩
  have wre : ¬5∣(w^5).re := by
    intro hd
    apply re
    rw [←he,QuadraticAlgebra.re_mul]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right scalar _) _)
  have ez : 5∣z.im := by
    rw [←he,QuadraticAlgebra.im_mul] at im
    have dv : (5:ℤ)∣(w^5).re*z.im :=
      (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right scalar _) _)).mp im |>
      (dvd_add_left (dvd_mul_of_dvd_left scalar _)).mp
    exact ((show Prime (5:ℤ) by norm_num).dvd_mul.mp dv).resolve_left wre
  have unit := e.isUnit.map QuadraticAlgebra.norm
  have absn : |z.norm|=1 := by rcases Int.isUnit_iff.mp unit with h|h <;> simp [z,h]
  obtain ⟨s,hs⟩ := golden_scalar_unit_fifth z absn ez
  refine ⟨w*s,?_⟩
  rw [mul_pow,←hs]
  exact he.symm

theorem fifth_factor_trace (w:G) :
    16*fifthFactor w=(2*w.re+w.im)^4+10*(2*w.re+w.im)^2*w.im^2+5*w.im^4 := by
  rw [fifthFactor,golden_norm];ring

end BealLayers.Golden

namespace BealLayers.QuinticCubes

open BealLayers.Golden

theorem golden_coordinate_root {H B v:ℕ} (ch:H.Coprime B) (b5:¬5∣B)
    (v5:¬5∣v) (h5:(5:ℤ)∣(H:ℤ))
    (en:((v:ℤ)^2-5*(H:ℤ)*v+5*(H:ℤ)^2).natAbs=B^5) :
    ∃w:G,w.norm.natAbs=B ∧ (w^5).re=(v:ℤ)-2*(H:ℤ) ∧ (w^5).im= -(H:ℤ) := by
  let α : G := ⟨(v:ℤ)-2*(H:ℤ),-(H:ℤ)⟩
  have ne : α.norm.natAbs=B^5 := by
    rw [←en,golden_norm];congr 1;dsimp only [α];ring
  have sign := Int.natAbs_eq_natAbs_iff.mp
    (show α.norm.natAbs=((B:ℤ)^5).natAbs by simpa only [Int.natAbs_pow,Int.natAbs_natCast] using ne)
  have fifth : ∃V:ℤ, α.norm=V^5 := by
    rcases sign with h|h
    · exact ⟨B,h⟩
    · exact ⟨-B,by rw [(by decide : Odd 5).neg_pow]; exact h⟩
  have sq : (α*star α)^2=(B:G)^10 := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    rcases sign with h|h <;> rw [h] <;> simp [map_pow,←pow_mul]
  have dif : (α-star α)^2=5*(H:G)^2 := by
    ext <;> simp [α,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      show (5:G).re=5 by decide,show (5:G).im=0 by decide] <;> ring
  have c5 : (5*H^2).Coprime (B^10) := ((Nat.prime_five.coprime_iff_not_dvd.mpr b5).mul_left
    (ch.pow_left 2)).pow_right 10
  have cp : IsRelPrime α (star α) := by
    intro p pa pb
    have pp := dvd_pow (dvd_mul_of_dvd_left pa (star α)) (by decide : (2:ℕ)≠0)
    have dd := dvd_pow (dvd_sub pa pb) (by decide : (2:ℕ)≠0)
    rw [sq] at pp
    rw [dif] at dd
    have ci : IsCoprime (5*(H:G)^2) ((B:G)^10) := by exact_mod_cast c5.cast (R:=G)
    exact ci.isRelPrime dd pp
  have im : (5:ℤ)∣α.im := dvd_neg.mpr h5
  have re : ¬(5:ℤ)∣α.re := by
    intro hr
    change (5:ℤ)∣(v:ℤ)-2*(H:ℤ) at hr
    have t := dvd_add hr (dvd_mul_of_dvd_right h5 2)
    apply v5
    exact_mod_cast (show (5:ℤ)∣(v:ℤ) by simpa only [sub_add_cancel] using t)
  obtain ⟨V,hV⟩ := fifth
  obtain ⟨w,hw⟩ := golden_fifth_root cp hV im re
  refine ⟨w,?_,by rw [←hw],by rw [←hw]⟩
  · rw [hw,map_pow,Int.natAbs_pow] at ne
    exact (Nat.pow_left_inj (by decide : (5:ℕ)≠0)).mp ne

private theorem golden_ramified_root {A B v:ℕ} (ab:A.Coprime B) (b3:¬3∣B) (b5:¬5∣B)
    (v5:¬5∣v) (e:let M:=16875*(A:ℤ)^5; (9*M^4-15*M^2*(v:ℤ)+5*(v:ℤ)^2).natAbs=5*B^5) :
    ∃w:G, w.norm.natAbs=B ∧ w.im*fifthFactor w= -(3^7*5^6*(A:ℤ)^10) ∧
      (w^5).re=(v:ℤ)-2*(15^7*(A:ℤ)^10) ∧ (w^5).im= -(15^7*(A:ℤ)^10) := by
  let H := 15^7*A^10
  have ch : H.Coprime B :=
    (((Nat.prime_three.coprime_iff_not_dvd.mpr b3).mul_left
      (Nat.prime_five.coprime_iff_not_dvd.mpr b5)).pow_left 7).mul_left (ab.pow_left 10)
  have h5 : (5:ℤ)∣(H:ℤ) := by
    refine ⟨3*15^6*(A:ℤ)^10,?_⟩
    dsimp only [H];push_cast;ring
  have kn : 9*(16875*(A:ℤ)^5)^4-15*(16875*(A:ℤ)^5)^2*v+5*(v:ℤ)^2=
      5*((v:ℤ)^2-5*(H:ℤ)*v+5*(H:ℤ)^2) := by dsimp only [H];push_cast;ring
  dsimp only at e
  rw [kn,Int.natAbs_mul] at e
  have en : ((v:ℤ)^2-5*(H:ℤ)*v+5*(H:ℤ)^2).natAbs=B^5 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0<5) e
  obtain ⟨w,n,re,im⟩ := golden_coordinate_root ch b5 v5 h5 en
  dsimp only [H] at re im;push_cast at re im
  refine ⟨w,n,?_,re,im⟩
  rw [golden_fifth_im] at im
  linarith only [im]

theorem gcd_golden_factor_general {K A B:ℕ} {w:G} (nB:w.norm.natAbs=B)
    (p:w.im*fifthFactor w= -((K:ℤ)*(A:ℤ)^10)) (ab:A.Coprime B) (kp:0<K)
    (support:∀ n:ℕ, ¬3∣n → ¬5∣n → K.Coprime n)
    (b3:¬3∣B) (b5:¬5∣B) :
    ∃ j h:ℕ, j.Coprime h ∧ A=j*h ∧ w.im.natAbs=K*j^10 ∧
      fifthFactor w=(h:ℤ)^10 ∧ ¬3∣h ∧ ¬5∣h := by
  let Y := w.im.natAbs
  let D := (fifthFactor w).natAbs
  have prod : Y*D=K*A^10 := by
    simpa only [Y,D,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs p
  have cKB : (K*A^10).Coprime B := (support _ b3 b5).mul_left (ab.pow_left 10)
  have cop : Y.Coprime D := by
    apply Nat.coprime_of_dvd
    intro q hq qy qd
    let := (⟨hq⟩ : Fact q.Prime)
    have zY : (w.im:ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natAbs_dvd_natAbs.mp (by simpa [Y] using qy))
    have zD := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (show (q:ℤ)∣fifthFactor w from Int.natAbs_dvd_natAbs.mp (by simpa [D] using qd))
    simp [fifthFactor,zY] at zD
    have hdv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zD
    have qB : q∣B := nB ▸ (by simpa using (Int.natAbs_dvd_natAbs.mpr hdv))
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt (prod ▸ dvd_mul_of_dvd_left qy D) qB) cKB
  have n3 : ¬(3:ℤ)∣w.norm := by
    intro hd
    exact b3 (nB ▸ (by simpa using (Int.natAbs_dvd_natAbs.mpr hd)))
  have n5 : ¬(5:ℤ)∣w.norm := by
    intro hd
    exact b5 (nB ▸ (by simpa using (Int.natAbs_dvd_natAbs.mpr hd)))
  have d3 : ¬3∣D := by
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (show (3:ℤ)∣fifthFactor w from Int.natAbs_dvd_natAbs.mp (by simpa [D] using h))
    simp only [fifthFactor,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] at hd
    exact (by decide : ∀ n y:ZMod 3, n≠0 → n^2+5*n*y^2+5*y^4≠0) _ _
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp n3) hd
  have d5 : ¬5∣D := by
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (show (5:ℤ)∣fifthFactor w from Int.natAbs_dvd_natAbs.mp (by simpa [D] using h))
    simp only [fifthFactor,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] at hd
    exact (by decide : ∀ n y:ZMod 5, n≠0 → n^2+5*n*y^2+5*y^4≠0) _ _
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp n5) hd
  have kd : K.Coprime D := support _ d3 d5
  obtain ⟨m,hm⟩ := kd.dvd_of_dvd_mul_right (show K∣Y*D by rw [prod]; exact dvd_mul_right _ _)
  have cp := cop.coprime_dvd_left (hm ▸ dvd_mul_left m K)
  have split : m*D=A^10 := by
    rw [hm,mul_assoc] at prod
    exact Nat.eq_of_mul_eq_mul_left kp prod
  obtain ⟨j,hj⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.gcd_eq_one) split
  obtain ⟨h,hh⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.symm.gcd_eq_one)
    ((mul_comm ..).trans split)
  have jc : j.Coprime h := by
    rwa [hj,hh,Nat.coprime_pow_left_iff (by decide : 0<10),Nat.coprime_pow_right_iff (by decide : 0<10)] at cp
  have aj : A=j*h := (Nat.pow_left_inj (by decide : (10:ℕ)≠0)).mp (by rw [mul_pow,←hj,←hh,split])
  have nn : 0≤fifthFactor w := by
    have trace := fifth_factor_trace w
    have n0 : 0≤(2*w.re+w.im)^4+10*(2*w.re+w.im)^2*w.im^2+5*w.im^4 := by positivity
    linarith only [trace,n0]
  refine ⟨j,h,jc,aj,hm.trans (by rw [hj]),?_,fun o => d3 (hh ▸ dvd_pow o (by decide)),
    fun o => d5 (hh ▸ dvd_pow o (by decide))⟩
  simpa only [D,Int.natCast_natAbs,abs_of_nonneg nn,Nat.cast_pow] using
    congrArg (fun n:ℕ => (n:ℤ)) hh

private theorem gcd_golden_factor {A B:ℕ} {w:G} (nB:w.norm.natAbs=B)
    (p:w.im*fifthFactor w= -(3^7*5^6*(A:ℤ)^10)) (ab:A.Coprime B)
    (b3:¬3∣B) (b5:¬5∣B) :
    ∃ j h:ℕ, j.Coprime h ∧ A=j*h ∧ w.im.natAbs=3^7*5^6*j^10 ∧
      fifthFactor w=(h:ℤ)^10 ∧ ¬3∣h ∧ ¬5∣h :=
  gcd_golden_factor_general (K:=3^7*5^6) nB p ab (by decide)
    (fun _ d3 d5 => ((Nat.prime_three.coprime_iff_not_dvd.mpr d3).pow_left 7).mul_left
      ((Nat.prime_five.coprime_iff_not_dvd.mpr d5).pow_left 6)) b3 b5

/-- A second quadratic descent converts the ramified cubic/quintic gap
into a quartic equation with two independent tenth-power marks. -/
theorem ramified_quintic_golden_cover {a d u v:ℕ} (uv:u.Coprime v) (v3:¬3∣v)
    (hd:d=81*u^5) (hf:quad a d=3*v^5) :
    ∃ j h B:ℕ, ∃ T:ℤ, j.Coprime h ∧ (j*h).Coprime B ∧ ¬3∣B ∧ ¬5∣B ∧
      u=5*j*h*B ∧
      let Y := 3^7*5^6*(j:ℤ)^10
      16*(h:ℤ)^10=T^4+10*T^2*Y^2+5*Y^4 := by
  obtain ⟨A,B,ab,ue,b3,b5,eq⟩ := ramified_quintic_trace_descent uv v3 hd hf
  have v5 : ¬5∣v := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5)
    (ramified_quintic_five_dvd uv v3 hd hf) h) uv
  obtain ⟨w,nB,p,_,_⟩ := golden_ramified_root ab b3 b5 v5 eq
  obtain ⟨j,h,jh,aj,y,dd,_,_⟩ := gcd_golden_factor nB p ab b3 b5
  have absY : |w.im|=3^7*5^6*(j:ℤ)^10 := by
    simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun n:ℕ => (n:ℤ)) y
  refine ⟨j,h,B,2*w.re+w.im,jh,aj ▸ ab,b3,b5,by rw [ue,aj];ring,?_⟩
  dsimp only
  rw [←dd,←absY,sq_abs,Even.pow_abs (by decide : Even 4)]
  exact fifth_factor_trace _

theorem ramified_quintic_golden_of_root {u v:ℕ} (up:0<u) (uv:u.Coprime v) (v3:¬3∣v)
    (root:∃W:E,W.norm=3*(v:ℤ) ∧ tr (W^5)=3*(3*(u:ℤ))^5) :
    ∃ j h B:ℕ, ∃ w:G, ∃ I:ℤ, 0<j ∧ 0<h ∧ j.Coprime h ∧ ¬3∣h ∧ ¬5∣h ∧
      u=5*j*h*B ∧ w.im= -(3^7*5^6*(j:ℤ)^10) ∧ fifthFactor w=(h:ℤ)^10 ∧
      I^2=4*(w^5).re-3*(w^5).im := by
  obtain ⟨A,B,ab,ue,b3,b5,eq,I,hI⟩ := ramified_trace_square_descent_of_root uv v3 root
  have v5 : ¬5∣v := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5)
    (ue ▸ dvd_mul_of_dvd_left (dvd_mul_right 5 A) B) h) uv
  obtain ⟨w,nB,p,re,im⟩ := golden_ramified_root ab b3 b5 v5 eq
  obtain ⟨j,h,jh,aj,y,dd,h3,h5⟩ := gcd_golden_factor nB p ab b3 b5
  have ap : 0<A := by by_contra! hn; simp [show A=0 by omega,ue] at up
  have jp : 0<j := by by_contra! hn; simp [show j=0 by omega,aj] at ap
  have hp : 0<h := by by_contra! hn; simp [show h=0 by omega,aj] at ap
  have dn : 0<fifthFactor w := by rw [dd];positivity
  have ni : w.im≤0 := by
    by_contra! hi
    have pn := mul_pos hi dn
    rw [p] at pn
    have pp : 0<3^7*5^6*(A:ℤ)^10 := by positivity
    omega
  refine ⟨j,h,B,w,I,jp,hp,jh,h3,h5,by rw [ue,aj];ring,?_,dd,?_⟩
  · have absY : |w.im|=3^7*5^6*(j:ℤ)^10 := by
      simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
        congrArg (fun n:ℕ => (n:ℤ)) y
    rw [abs_of_nonpos ni] at absY; linarith only [absY]
  · rw [re,im]
    linarith only [hI]

theorem ramified_quintic_golden_marked {a d u v:ℕ} (up:0<u) (uv:u.Coprime v) (v3:¬3∣v)
    (hd:d=81*u^5) (hf:quad a d=3*v^5) :
    ∃ j h B:ℕ, ∃ w:G, ∃ I:ℤ, 0<j ∧ 0<h ∧ j.Coprime h ∧ ¬3∣h ∧ ¬5∣h ∧
      u=5*j*h*B ∧ w.im= -(3^7*5^6*(j:ℤ)^10) ∧ fifthFactor w=(h:ℤ)^10 ∧
      I^2=4*(w^5).re-3*(w^5).im :=
  ramified_quintic_golden_of_root up uv v3 (ramified_quintic_trace_root uv v3 hd hf)

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes.GoldenReduction

open BealLayers.Golden

abbrev K : ℕ := 3^7*5^6

private theorem halve_product {S H y h k:ℕ} (he:S^2=H^2+20*y^4) (hp:0<y)
    (hk:H=k*h^5) (kc:k=1 ∨ k=4) (hy:h.Coprime y) (h5:¬5∣h)
    (ho:Odd y ∨ Odd H) :
    ∃ L R:ℕ,L.Coprime R ∧ L*R=5*y^4 ∧ L+R=S ∧ R=L+H := by
  have sl : H<S := by
    by_contra! hh
    have le := Nat.pow_le_pow_left hh 2
    have pos := Nat.pow_pos (n:=4) hp
    omega
  have par : S%2=H%2 := by
    have z := congrArg (fun n:ℕ => (n:ZMod 2)) he
    push_cast at z
    have sh := (by decide : ∀ a b c:ZMod 2,a^2=b^2+20*c^4 → a=b) _ _ _ z
    exact (ZMod.natCast_eq_natCast_iff ..).mp sh
  obtain ⟨L,hL⟩ := (show 2∣S-H by omega)
  let R := L+H
  have sum : L+R=S := by dsimp only [R];omega
  have prod : L*R=5*y^4 := by
    dsimp only [R] at sum ⊢
    rw [←sum] at he
    linarith only [he]
  refine ⟨L,R,?_,prod,sum,rfl⟩
  apply Nat.coprime_of_dvd
  intro q hq ql qr
  have qh : q∣H := (Nat.dvd_add_iff_right ql).mpr qr
  have q2 : q≠2 := by
    rintro rfl
    rcases ho with o|o
    · have oddprod : Odd (L*R) := prod ▸ (show Odd 5 by decide).mul (o.pow (n:=4))
      exact oddprod.not_two_dvd_nat (dvd_mul_of_dvd_left ql _)
    · exact o.not_two_dvd_nat qh
  have qk : ¬q∣k := by
    rcases kc with rfl|rfl
    · exact hq.not_dvd_one
    · intro dw
      exact q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow (show q∣2^2 from dw)))
  have dh := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp (hk ▸ qh)).resolve_left qk)
  have hits := hq.dvd_mul.mp (prod ▸ dvd_mul_of_dvd_left ql _)
  rcases hits with q5|qy
  · exact h5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp q5 ▸ dh)
  · exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt dh (hq.dvd_of_dvd_pow qy)) hy

/-- Common two-square factorization, with the power of two divided out
when the decic coordinate is even. -/
theorem marked_pairs_general {K j h:ℕ} {w:G} (kp:0<K) (ko:Odd K) (cK:K.Coprime h)
    (jp:0<j) (jh:j.Coprime h) (h5:¬5∣h)
    (im:w.im= -((K:ℤ)*(j:ℤ)^10)) (dd:fifthFactor w=(h:ℤ)^10) :
    ∃e c k s L R:ℕ, ∃t:ℤ,
      ( (Odd j ∧ e=j ∧ c=K ∧ k=4 ∧ s=1) ∨ (j=2*e ∧ c=2^9*K ∧ k=1 ∧ s=2)) ∧
      L.Coprime R ∧ L*R=5*c^4*e^40 ∧ R=L+k*h^5 ∧ 2*w.re+w.im=(s:ℤ)*t ∧
      (L:ℤ)+R=t^2+5*((c:ℤ)*e^10)^2 := by
  rcases Nat.even_or_odd j with ev|od
  · obtain ⟨e,ee⟩ := even_iff_two_dvd.mp ev
    let c := 2^9*K
    let y := c*e^10
    let t := w.re-(y:ℤ)
    have yi : w.im= -2*(y:ℤ) := by rw [im,ee];dsimp [y,c];push_cast;ring
    have hi : 2*w.re+w.im=2*t := by rw [yi];dsimp [t];ring
    have ep : 0<e := by omega
    have yp : 0<y := by dsimp [y,c];positivity
    have dec : (h:ℤ)^10=t^4+10*t^2*(y:ℤ)^2+5*(y:ℤ)^4 := by
      have tr' := fifth_factor_trace w
      rw [dd,hi,yi] at tr'
      linarith only [tr']
    let S := t.natAbs^2+5*y^2
    have poscast : (S:ℤ)=t^2+5*(y:ℤ)^2 := by simp [S,sq_abs]
    have he : S^2=(h^5)^2+20*y^4 := by
      exact_mod_cast (show (S:ℤ)^2=((h:ℤ)^5)^2+20*(y:ℤ)^4 by rw [poscast];linarith only [dec])
    have h2 : ¬2∣h := fun d => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (ee ▸ dvd_mul_right 2 _) d) jh
    have eh := jh.coprime_dvd_left (ee ▸ dvd_mul_left e 2)
    have hy : h.Coprime y := ((((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 9).mul_left cK).mul_left
      (eh.pow_left 10)).symm
    obtain ⟨L,R,lr,prod,sum,rel⟩ := halve_product (k:=1) he yp (by simp) (Or.inl rfl)
      hy h5 (Or.inr ((Nat.not_even_iff_odd.mp (fun o => h2 (even_iff_two_dvd.mp o))).pow (n:=5)))
    refine ⟨e,c,1,2,L,R,t,Or.inr ⟨ee,rfl,rfl,rfl⟩,lr,?_,by simpa using rel,by simpa using hi,?_⟩
    · rw [prod];dsimp only [y];ring
    · rw [←Nat.cast_add,sum,poscast];simp only [y,Nat.cast_mul,Nat.cast_pow]
  · let y := K*j^10
    let t := 2*w.re+w.im
    have yi : w.im= -(y:ℤ) := by simpa only [y,Nat.cast_mul,Nat.cast_pow] using im
    have dec : 16*(h:ℤ)^10=t^4+10*t^2*(y:ℤ)^2+5*(y:ℤ)^4 := by
      have tr' := fifth_factor_trace w
      change 16*fifthFactor w=t^4+10*t^2*w.im^2+5*w.im^4 at tr'
      rw [dd,yi] at tr';linear_combination tr'
    let S := t.natAbs^2+5*y^2
    have poscast : (S:ℤ)=t^2+5*(y:ℤ)^2 := by simp [S,sq_abs]
    have he : S^2=(4*h^5)^2+20*y^4 := by
      exact_mod_cast (show (S:ℤ)^2=(4*(h:ℤ)^5)^2+20*(y:ℤ)^4 by rw [poscast];linarith only [dec])
    have hy : h.Coprime y := (cK.mul_left (jh.pow_left 10)).symm
    have yp : 0<y := by dsimp [y];positivity
    obtain ⟨L,R,lr,prod,sum,rel⟩ := halve_product he yp rfl (Or.inr rfl) hy h5
      (Or.inl (ko.mul (od.pow (n:=10))))
    refine ⟨j,K,4,1,L,R,t,Or.inl ⟨od,rfl,rfl,rfl,rfl⟩,lr,?_,rel,by simp [t],?_⟩
    · rw [prod];dsimp only [y];ring
    · rw [←Nat.cast_add,sum,poscast];simp only [y,Nat.cast_mul,Nat.cast_pow]

theorem marked_pairs {j h:ℕ} {w:G} (jp:0<j) (_hp:0<h) (jh:j.Coprime h)
    (h3:¬3∣h) (h5:¬5∣h) (im:w.im= -(K*(j:ℤ)^10)) (dd:fifthFactor w=(h:ℤ)^10) :
    ∃e c k s L R:ℕ, ∃t:ℤ,
      ((Odd j ∧ e=j ∧ c=K ∧ k=4 ∧ s=1) ∨ (j=2*e ∧ c=2^9*K ∧ k=1 ∧ s=2)) ∧
      L.Coprime R ∧ L*R=5*c^4*e^40 ∧ R=L+k*h^5 ∧ 2*w.re+w.im=(s:ℤ)*t ∧
      (L:ℤ)+R=t^2+5*((c:ℤ)*e^10)^2 :=
  marked_pairs_general (K:=K) (by decide) (by decide)
    (((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 7).mul_left
      ((Nat.prime_five.coprime_iff_not_dvd.mpr h5).pow_left 6)) jp jh h5 im dd

def pick (b:Bool) (n:ℕ) : ℕ := if b then n else 1
def leftC (k:ℕ) (b c:Bool) := pick b (2^k)*pick c (3^28)
def rightC (k:ℕ) (b c:Bool) := 5^25*pick (!b) (2^k)*pick (!c) (3^28)

theorem split_atom {p k L R N:ℕ} (pp:p.Prime) (lr:L.Coprime R) (eq:L*R=p^k*N) :
    ∃ l r:ℕ, ∃ b:Bool, l.Coprime r ∧ l*r=N ∧ L=pick b (p^k)*l ∧ R=pick (!b) (p^k)*r := by
  have pk : 0<p^k := Nat.pow_pos pp.pos
  have dvd : p^k∣L*R := by rw [eq];exact dvd_mul_right _ _
  by_cases pl:p∣L
  · have pr : ¬p∣R := fun d => (Nat.not_coprime_of_dvd_of_dvd pp.one_lt pl d) lr
    obtain ⟨l,el⟩ := ((pp.coprime_iff_not_dvd.mpr pr).pow_left k).dvd_of_dvd_mul_right dvd
    refine ⟨l,R,true,lr.coprime_dvd_left (el ▸ dvd_mul_left _ _),?_,by simpa [pick] using el,by simp [pick]⟩
    rw [el,mul_assoc] at eq
    exact Nat.eq_of_mul_eq_mul_left pk eq
  · obtain ⟨r,er⟩ := ((pp.coprime_iff_not_dvd.mpr pl).pow_left k).dvd_of_dvd_mul_left dvd
    refine ⟨L,r,false,lr.coprime_dvd_right (er ▸ dvd_mul_left _ _),?_,by simp [pick],by simpa [pick] using er⟩
    rw [er,mul_left_comm] at eq
    exact Nat.eq_of_mul_eq_mul_left pk eq

private theorem split_after_five {k P Q e:ℕ} (cp:P.Coprime Q) (eq:P*Q=2^k*(3^28*e^40)) :
    ∃ x y:ℕ, ∃ b c:Bool, x.Coprime y ∧ e=x*y ∧ P=leftC k b c*x^40 ∧ 5^25*Q=rightC k b c*y^40 := by
  obtain ⟨l,r,b,lr,f,pl,qr⟩ := split_atom Nat.prime_two cp eq
  obtain ⟨u,v,c,uv,g,lu,rv⟩ := split_atom Nat.prime_three lr f
  obtain ⟨x,hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr uv.gcd_eq_one) g
  obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr uv.symm.gcd_eq_one) ((mul_comm ..).trans g)
  refine ⟨x,y,b,c,?_,?_,?_,?_⟩
  · rwa [hx,hy,Nat.coprime_pow_left_iff (by decide : 0<40),Nat.coprime_pow_right_iff (by decide : 0<40)] at uv
  · exact (Nat.pow_left_inj (by decide : (40:ℕ)≠0)).mp (by rw [mul_pow,←hx,←hy,g])
  · rw [pl,lu,hx,leftC];ring
  · rw [qr,rv,hy,rightC];ring

theorem split_forty {k L R e:ℕ} (cp:L.Coprime R) (eq:L*R=5^25*(2^k*(3^28*e^40))) :
    ∃ x y:ℕ, ∃ b c:Bool, x.Coprime y ∧ e=x*y ∧
      ((L=leftC k b c*x^40 ∧ R=rightC k b c*y^40) ∨ (R=leftC k b c*x^40 ∧ L=rightC k b c*y^40)) := by
  obtain ⟨l,r,b,lr,f,el,er⟩ := split_atom Nat.prime_five cp eq
  cases b
  · simp only [pick,Bool.false_eq_true,↓reduceIte,one_mul,Bool.not_false] at el er
    obtain ⟨x,y,b,c,xy,ex,hl,hr⟩ := split_after_five lr f
    exact ⟨x,y,b,c,xy,ex,Or.inl ⟨el.trans hl,er.trans hr⟩⟩
  · simp only [pick,Bool.false_eq_true,↓reduceIte,one_mul,Bool.not_true] at el er
    obtain ⟨x,y,b,c,xy,ex,hr,hl⟩ := split_after_five lr.symm ((mul_comm ..).trans f)
    exact ⟨x,y,b,c,xy,ex,Or.inr ⟨er.trans hr,el.trans hl⟩⟩

end BealLayers.QuinticCubes.GoldenReduction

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

namespace BealLayers.QuinticCubes.GoldenReduction

private def residue (b:Bool) (p:ℕ) : ZMod p := if b then 1 else 0
private def test (p a b k:ℕ) := ∀ i j:Bool, (i=true ∨ j=true) → ∀ t:ZMod p,
  (a:ZMod p)*residue i p-(b:ZMod p)*residue j p≠(k:ZMod p)*t^5

private theorem eq_residue {p:ℕ} (x:ℕ) (h:∀ a:ZMod p, a≠0 → a^40=1) :
    ∃ i:Bool, (i=false ↔ p∣x) ∧ (x:ZMod p)^40=residue i p := by
  by_cases e:p∣x
  · refine ⟨false,by simp [e],?_⟩
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr e];simp [residue]
  · refine ⟨true,by simp [e],?_⟩
    exact h _ (mt (ZMod.natCast_eq_zero_iff _ _).mp e)

private theorem local_obstruction {p a b k x y:ℕ} {g:ℤ} (pp:p.Prime) (xy:x.Coprime y)
    (unit:∀ a:ZMod p,a≠0 → a^40=1) (cert:test p a b k)
    (e:(a:ℤ)*x^40-(b:ℤ)*y^40=(k:ℤ)*g^5) : False := by
  obtain ⟨i,ip,iv⟩ := eq_residue x unit
  obtain ⟨j,jp,jv⟩ := eq_residue y unit
  have either : i=true ∨ j=true := by
    by_contra! hn
    exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt (ip.mp (by cases i <;> simp_all))
      (jp.mp (by cases j <;> simp_all))) xy
  have z := congrArg (fun n:ℤ => (n:ZMod p)) e
  push_cast at z
  rw [iv,jv] at z
  exact cert i j either _ z

theorem odd_allocation_impossible {b c:Bool} {x y:ℕ} {g:ℤ} (xy:x.Coprime y)
    (e:((leftC 0 b c:ℕ):ℤ)*x^40-((rightC 0 b c:ℕ):ℤ)*y^40=4*g^5) : False := by
  apply local_obstruction (p:=41) (k:=4) (by decide) xy (by decide) _ e
  unfold test
  cases b <;> cases c <;> decide

theorem even_mixed_impossible {b c:Bool} {x y:ℕ} {g:ℤ} (xy:x.Coprime y) (mix:b≠c)
    (e:((leftC 36 b c:ℕ):ℤ)*x^40-((rightC 36 b c:ℕ):ℤ)*y^40=g^5) : False := by
  apply local_obstruction (p:=11) (k:=1) (by decide) xy (by decide) _ (by
    simpa using e)
  unfold test
  cases b <;> cases c <;> first | contradiction | decide

abbrev bigC : ℕ := 2^36*3^28*5^25

/-- The remaining untwisted fortieth-power factor gives a fifth-power
difference equal to five times a square. Its cyclotomic quartic is rigid. -/
theorem even_pure_general {C W0 x y:ℕ} {g:ℤ} (co:C=5*W0^2) (wp0:0<W0)
    (yp:0<y) (cp:(x^40).Coprime (C*y^40)) (e:(x:ℤ)^40-(C:ℤ)*y^40=g^5) : False := by
  have cx : x.Coprime g.natAbs := by
    apply Nat.coprime_of_dvd
    intro p pp px pg
    have pz : (p:ℤ)∣g := Int.natAbs_dvd_natAbs.mp (by simpa using pg)
    have pxz : (p:ℤ)∣(x:ℤ)^40 := by exact_mod_cast dvd_pow px (by decide : (40:ℕ)≠0)
    have dy : (p:ℤ)∣(C:ℤ)*y^40 := by
      rw [show (C:ℤ)*y^40=(x:ℤ)^40-g^5 by linarith only [e]]
      exact dvd_sub pxz (dvd_pow pz (by decide : (5:ℕ)≠0))
    exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt (dvd_pow px (by decide))
      (by exact_mod_cast dy : p∣C*y^40)) cp
  have cig : IsCoprime ((x:ℤ)^8) g := Int.isCoprime_iff_nat_coprime.mpr (by
    simpa only [Int.natAbs_pow,Int.natAbs_natCast] using cx.pow_left 8)
  let W := (W0:ℤ)*(y:ℤ)^20
  have diff : ((x:ℤ)^8)^5-g^5=5*W^2 := by rw [co] at e;dsimp only [W];push_cast at e;linear_combination e
  obtain ⟨z,ez⟩ := BealLayers.QuinticContact.fifth_difference_square_cofactor cig diff
  have fq := BealLayers.PhiFive.fifth_cyclotomic_five_square (x:=((x:ℚ)^8)) (y:=(g:ℚ)) (z:=(z:ℚ))
    (by exact_mod_cast ez)
  have eq : (x:ℤ)^8=g := by exact_mod_cast fq
  have wp : 0<W := by dsimp only [W];positivity
  rw [eq,sub_self] at diff
  nlinarith only [sq_pos_of_pos wp,diff]

theorem even_pure_impossible {x y:ℕ} {g:ℤ} (yp:0<y) (cp:(x^40).Coprime (bigC*y^40))
    (e:(x:ℤ)^40-(bigC:ℤ)*y^40=g^5) : False :=
  even_pure_general (W0:=2^18*3^14*5^12) (by decide) (by decide) yp cp e

end BealLayers.QuinticCubes.GoldenReduction

namespace BealLayers.QuinticContact

private def contact (t z : ZMod 41) :=
  4*(t^5+50*t^3*z^2+125*t*z^4)+10*(5*t^4*z+50*t^2*z^3+25*z^5)

private def aCoef : ZMod 41 := 2^36*3^28
private def bCoef : ZMod 41 := 5^25
private def zCoef : ZMod 41 := 2^9*(3^7*5^6)

private def excludes (u v : ZMod 41) : Prop :=
    (∃ g : ZMod 41, g^5=aCoef*u-bCoef*v) →
    ∀ r : ZMod 41, r^4=u*v → ∀ t : ZMod 41, t^2=aCoef*u+bCoef*v-5*(zCoef*r)^2 →
    ∀ i : ZMod 41, i^2≠contact t (zCoef*r)

private instance (u v : ZMod 41) : Decidable (excludes u v) := by unfold excludes; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem all_masks : excludes 0 1 ∧ excludes 1 0 ∧ excludes 1 1 := by decide +kernel

theorem even_contact_41 {x y g t i : ZMod 41} (nz : x≠0 ∨ y≠0)
    (eg : g^5=aCoef*x^40-bCoef*y^40)
    (et : t^2=aCoef*x^40+bCoef*y^40-5*(zCoef*(x*y)^10)^2) :
    i^2≠contact t (zCoef*(x*y)^10) := by
  have pow40 (a : ZMod 41) (h : a≠0) : a^40=1 :=
    (by decide : ∀ a : ZMod 41, a≠0 → a^40=1) a h
  have both : ((x*y)^10)^4=x^40*y^40 := by ring
  have d : excludes (x^40) (y^40) := by
    by_cases xx : x=0
    · rw [xx,zero_pow (by decide),pow40 y (nz.resolve_left (not_not_intro xx))]
      exact all_masks.1
    · rw [pow40 x xx]
      by_cases yy : y=0
      · rw [yy,zero_pow (by decide)]
        exact all_masks.2.1
      · rw [pow40 y yy]
        exact all_masks.2.2
  exact d ⟨g,eg⟩ _ both _ et _

theorem even_quintic_contact_impossible {x y g t i z A B : ℤ} (cop : IsCoprime x y)
    (ez : z=2^9*(3^7*5^6)*(x*y)^10) (ea : A=2^36*3^28*x^40) (eb : B=5^25*y^40)
    (eg : g^5=A-B) (et : t^2=A+B-5*z^2)
    (ei : i^2=4*(t^5+50*t^3*z^2+125*t*z^4)+10*(5*t^4*z+50*t^2*z^3+25*z^5)) : False := by
  subst z A B
  have nz : (x:ZMod 41)≠0 ∨ (y:ZMod 41)≠0 := by
    by_contra! nn
    obtain ⟨u,v,h⟩ := cop
    have e := congrArg (fun n:ℤ => (n:ZMod 41)) h
    push_cast at e
    rw [nn.1,nn.2] at e
    simp only [mul_zero,zero_add] at e
    exact (by decide : (0:ZMod 41)≠1) e
  apply even_contact_41 (g:=(g:ZMod 41)) (t:=(t:ZMod 41)) (i:=(i:ZMod 41)) nz
  · simpa only [aCoef,bCoef,Int.cast_pow,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using
      congrArg (fun n:ℤ => (n:ZMod 41)) eg
  · simpa only [aCoef,bCoef,zCoef,Int.cast_pow,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using
      congrArg (fun n:ℤ => (n:ZMod 41)) et
  · simpa only [contact,zCoef,Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using
      congrArg (fun n:ℤ => (n:ZMod 41)) ei

end BealLayers.QuinticContact

namespace BealLayers.QuinticCubes.GoldenReduction

open BealLayers.Golden

private theorem oriented_split {N k L R e h:ℕ} (cp:L.Coprime R)
    (eq:L*R=5^25*(2^N*(3^28*e^40))) (rel:R=L+k*h^5) :
    ∃ x y:ℕ, ∃ b c:Bool, ∃g:ℤ, x.Coprime y ∧ e=x*y ∧
      (leftC N b c*x^40).Coprime (rightC N b c*y^40) ∧
      ((leftC N b c:ℕ):ℤ)*x^40-((rightC N b c:ℕ):ℤ)*y^40=(k:ℤ)*g^5 ∧
      L+R=leftC N b c*x^40+rightC N b c*y^40 := by
  obtain ⟨x,y,b,c,xy,ex,⟨lp,rq⟩|⟨rp,lq⟩⟩ := split_forty cp eq
  · refine ⟨x,y,b,c,-(h:ℤ),xy,ex,lp ▸ rq ▸ cp,?_,by rw [lp,rq]⟩
    rw [lp,rq] at rel
    have rr := congrArg (fun n:ℕ => (n:ℤ)) rel
    push_cast at rr; linarith only [rr]
  · refine ⟨x,y,b,c,h,xy,ex,rp ▸ lq ▸ cp.symm,?_,by rw [rp,lq,add_comm]⟩
    rw [rp,lq] at rel
    have rr := congrArg (fun n:ℕ => (n:ℤ)) rel
    push_cast at rr; linarith only [rr]

private theorem square_expansion {w:G} {t z I:ℤ} (wr:w.re=t+z) (wi:w.im= -2*z)
    (em:I^2=4*(w^5).re-3*(w^5).im) :
    I^2=4*(t^5+50*t^3*z^2+125*t*z^4)+10*(5*t^4*z+50*t^2*z^3+25*z^5) := by
  rw [em]
  simp only [pow_succ w,pow_zero,one_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul,wi,wr]
  ring

def LastEvenMark := ∀ {x y:ℕ} {g t I:ℤ}, x.Coprime y →
  let z := (2^9*(3^7*5^6):ℤ)*((x:ℤ)*y)^10
  let P := (2^36*3^28:ℤ)*(x:ℤ)^40
  let Q := (5^25:ℤ)*(y:ℤ)^40
  g^5=P-Q → t^2=P+Q-5*z^2 →
    I^2=4*(t^5+50*t^3*z^2+125*t*z^4)+10*(5*t^4*z+50*t^2*z^3+25*z^5) → False

theorem no_golden_marks (local41:LastEvenMark) {j h:ℕ} {w:G} {I:ℤ} (jp:0<j) (hp:0<h)
    (jh:j.Coprime h) (h3:¬3∣h) (h5:¬5∣h) (im:w.im= -(K*(j:ℤ)^10))
    (dd:fifthFactor w=(h:ℤ)^10) (mark:I^2=4*(w^5).re-3*(w^5).im) : False := by
  obtain ⟨e,c,k,s,L,R,t,kind,lr,prod,rel,wt,ts⟩ := marked_pairs jp hp jh h3 h5 im dd
  rcases kind with ⟨_,ee,cc,kk,ss⟩|⟨je,cc,kk,ss⟩
  · subst e c k s
    have eq : L*R=5^25*(2^0*(3^28*j^40)) := by rw [prod];dsimp only [K];ring
    obtain ⟨x,y,b,c,g,xy,_,_,diff,_⟩ := oriented_split lr eq rel
    exact odd_allocation_impossible xy diff
  · subst c k s
    have eq : L*R=5^25*(2^36*(3^28*e^40)) := by rw [prod];dsimp only [K];ring
    obtain ⟨x,y,b,c,g,xy,ex,cp,diff,sum⟩ := oriented_split lr eq rel
    simp only [Nat.cast_one,one_mul] at diff
    by_cases mix:b≠c
    · exact even_mixed_impossible xy mix diff
    push Not at mix
    subst c
    cases b
    · have yp : 0<y := by by_contra! z; simp [show y=0 by omega,ex,je] at jp
      have kp : (5^25*2^36*3^28:ℕ)=bigC := by dsimp only [bigC];ring
      apply even_pure_impossible (g:=g) yp
      · simpa only [leftC,rightC,pick,Bool.not_false,Bool.false_eq_true,↓reduceIte,one_mul,kp]
          using (show (leftC 36 false false*x^40).Coprime (rightC 36 false false*y^40) from cp)
      · simpa only [leftC,rightC,pick,Bool.not_false,Bool.false_eq_true,↓reduceIte,one_mul,Nat.cast_one,kp]
          using diff
    · let z := (2^9*(3^7*5^6):ℤ)*((x:ℤ)*y)^10
      have wi : w.im= -2*z := by
        rw [im,je,ex];dsimp only [z,K];push_cast;ring
      have wr : w.re=t+z := by rw [wi] at wt;norm_num at wt;linarith only [wt]
      have J := square_expansion wr wi mark
      apply local41 (x:=x) (y:=y) (g:=g) (t:=t) (I:=I) xy
      · exact diff.symm
      · have ss := congrArg (fun n:ℕ => (n:ℤ)) sum
        rw [ex] at ts
        simp only [leftC,rightC,pick,Bool.not_true,Bool.false_eq_true,↓reduceIte,mul_one,Nat.cast_add,
          Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ss ts
        linarith only [ss,ts]
      · exact J

theorem last_even_mark : LastEvenMark := by
  intro x y g t I xy
  dsimp only
  intro eg et ei
  exact BealLayers.QuinticContact.even_quintic_contact_impossible
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using xy)) rfl rfl rfl eg et ei

end BealLayers.QuinticCubes.GoldenReduction

namespace BealLayers.QuinticCubes

/-- The ramified branch of a primitive difference of two cubes contains
no positive fifth power. -/
theorem primitive_cube_difference_ramified_quintic_impossible {a b c:ℕ} (hb:0<b)
    (ac:a.Coprime c) (e:a^3+b^5=c^3) (ram:3∣c-a) : False := by
  obtain ⟨d,u,v,_,up,_,ca,_,uv,un|br⟩ := split_cube_fifth hb ac e
  · exact (un.1 (by simpa [ca] using ram)).elim
  · obtain ⟨_,hd,hf,v3,_⟩ := br
    obtain ⟨j,h,_,_,_,jp,hp,jh,h3,h5,_,im,dd,m⟩ := ramified_quintic_golden_marked up uv v3 hd hf
    exact GoldenReduction.no_golden_marks GoldenReduction.last_even_mark jp hp jh h3 h5 im dd m

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

private theorem ramified_signed_split {a:ℤ} {d b:ℕ} (ad:a.natAbs.Coprime d)
    (dp:0<d) (ram:3∣d) (eq:(d:ℤ)*(3*a^2+3*a*d+(d:ℤ)^2)=(b:ℤ)^5) :
    ∃u v:ℕ,0<u ∧ u.Coprime v ∧ ¬3∣v ∧ d=81*u^5 ∧ 3*a^2+3*a*d+(d:ℤ)^2=3*(v:ℤ)^5 := by
  obtain ⟨j,hj⟩ := ram
  let F := a^2+3*a*j+3*(j:ℤ)^2
  have fN : 0≤F := by dsimp only [F];nlinarith [sq_nonneg (2*a+3*(j:ℤ)),sq_nonneg (j:ℤ)]
  have fac : 3*a^2+3*a*d+(d:ℤ)^2=3*F := by rw [hj];dsimp only [F];push_cast;ring
  have prod : 3*d*F.natAbs=b^5 := by
    rw [fac] at eq
    exact_mod_cast (show 3*(d:ℤ)*(F.natAbs:ℤ)=(b:ℤ)^5 by
      rw [Int.natCast_natAbs,abs_of_nonneg fN];linarith only [eq])
  have F3 : ¬3∣F.natAbs := by
    intro dvd
    have dF : (3:ℤ)∣F := Int.natAbs_dvd_natAbs.mp (by simpa using dvd)
    have modF := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dF
    dsimp only [F] at modF;push_cast at modF
    have nz := (by decide : ∀ a j:ZMod 3, a^2+3*a*j+3*j^2=0 → a=0) _ _ modF
    have qa := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp nz
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3)
      (by simpa using Int.natAbs_dvd_natAbs.mpr qa : 3∣a.natAbs) ⟨j,hj⟩) ad
  have cop : (3*d).Coprime F.natAbs := by
    apply Nat.coprime_of_dvd
    intro q pp qd qf
    have qt : ¬q∣3 := fun hd => F3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp hd ▸ qf)
    have dj := (pp.dvd_mul.mp qd).resolve_left qt
    have jj := (pp.dvd_mul.mp (hj ▸ dj)).resolve_left qt
    let := (⟨pp⟩ : Fact q.Prime)
    have dF : (q:ℤ)∣F := Int.natAbs_dvd_natAbs.mp (by simpa using qf)
    have m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dF
    dsimp only [F] at m
    simp [((ZMod.natCast_eq_zero_iff _ _).mpr jj)] at m
    have qa := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp m
    exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt
      (by simpa using Int.natAbs_dvd_natAbs.mpr qa : q∣a.natAbs) dj) ad
  obtain ⟨U,hU⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) prod
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one) ((mul_comm ..).trans prod)
  obtain ⟨u,eu⟩ := Nat.prime_three.dvd_of_dvd_pow (show 3∣U^5 by rw [←hU];exact dvd_mul_right _ _)
  have dval : d=81*u^5 := by rw [eu] at hU;linarith only [hU]
  have cp : U.Coprime v := by
    rwa [hU,hv,Nat.coprime_pow_left_iff (by decide : 0<5),Nat.coprime_pow_right_iff (by decide : 0<5)] at cop
  have up : 0<u := by by_contra! e; simp [dval,show u=0 by omega] at dp
  refine ⟨u,v,up,cp.coprime_dvd_left (eu ▸ dvd_mul_left _ _),fun h => F3 (hv ▸ dvd_pow h (by decide)),dval,?_⟩
  rw [fac]
  have fz := congrArg (fun n:ℕ => (n:ℤ)) hv
  rw [Int.natCast_natAbs,abs_of_nonneg fN,Nat.cast_pow] at fz
  rw [fz]

theorem signed_cubic_gap_coordinates {x y z:ℤ} (cop:IsCoprime x y) (zn:z≠0)
    (eq:x^3+y^3=z^5) :
    let d:=(x+y).natAbs
    0<d ∧ ∃a:ℤ,a.natAbs.Coprime d ∧ (d:ℤ)*(3*a^2+3*a*d+(d:ℤ)^2)=(z.natAbs:ℤ)^5 := by
  let d := (x+y).natAbs
  let b := z.natAbs
  let F := x^2-x*y+y^2
  have fn : 0≤F := by dsimp only [F];nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  have prod : (x+y)*F=z^5 := by dsimp only [F];linear_combination eq
  have dp : 0<d := Int.natAbs_pos.mpr (fun e => by rw [e,zero_mul] at prod; exact (pow_ne_zero 5 zn) prod.symm)
  have cx : x.natAbs.Coprime d := by
    apply Int.isCoprime_iff_nat_coprime.mp
    obtain ⟨r,s,rs⟩ := cop
    exact ⟨r-s,s,by linear_combination rs⟩
  have natp := congrArg Int.natAbs prod
  simp only [Int.natAbs_mul,Int.natAbs_pow] at natp
  have eqF : (d:ℤ)*F=(b:ℤ)^5 := by
    have g := congrArg (fun n:ℕ => (n:ℤ)) natp
    simpa only [d,b,Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,abs_of_nonneg fn] using g
  have pick : ∃a:ℤ,a.natAbs.Coprime d ∧ 3*a^2+3*a*d+(d:ℤ)^2=F := by
    rcases le_total 0 (x+y) with pos|neg
    · refine ⟨-x,by simpa only [Int.natAbs_neg] using cx,?_⟩
      dsimp only [d,F];rw [Int.natCast_natAbs,abs_of_nonneg pos];ring
    · refine ⟨x,cx,?_⟩
      dsimp only [d,F];rw [Int.natCast_natAbs,abs_of_nonpos neg];ring
  obtain ⟨a,ad,af⟩ := pick
  rw [←af] at eqF
  exact ⟨dp,a,ad,eqF⟩

/-- In every signed ordering of two cubes and a fifth power, the
sum of the signed cubic bases cannot be divisible by three. -/
theorem signed_ramified_cubes_fifth {x y z:ℤ} (cop:IsCoprime x y) (zn:z≠0)
    (eq:x^3+y^3=z^5) (ram:(3:ℤ)∣x+y) : False := by
  obtain ⟨dp,a,ad,eqF⟩ := signed_cubic_gap_coordinates cop zn eq
  have dr : 3∣(x+y).natAbs := by
    simpa only [show (3:ℤ).natAbs=3 by decide] using Int.natAbs_dvd_natAbs.mpr ram
  obtain ⟨u,v,up,uv,v3,hd,hf⟩ := ramified_signed_split ad dp dr eqF
  obtain ⟨j,h,_,_,_,jp,hp,jh,h3,h5,_,im,dd,m⟩ := ramified_quintic_golden_of_root up uv v3
    (ramified_quintic_trace_root_signed uv v3 hd hf)
  exact GoldenReduction.no_golden_marks GoldenReduction.last_even_mark jp hp jh h3 h5 im dd m

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

open BealLayers.Golden

private theorem signed_dvd_abs {p:ℕ} {z:ℤ} : p∣z.natAbs ↔ (p:ℤ)∣z := by
  simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a:=(p:ℤ)) (b:=z))

private theorem five_trace_factors {u v:ℕ} {T:ℤ} (uv:u.Coprime v) (u3:¬3∣u) (u5:5∣u)
    (eq:T*(T^4-5*T^2*(v:ℤ)+5*(v:ℤ)^2)=(u:ℤ)^5) :
    ∃ A B:ℕ,A.Coprime B ∧ u=5*A*B ∧ ¬3∣B ∧ ¬5∣B ∧ T.natAbs=625*A^5 ∧
      let H:=5^7*(A:ℤ)^10
      ((v:ℤ)^2-5*H*v+5*H^2).natAbs=B^5 := by
  have v5 : ¬5∣v := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5) u5 h) uv
  have t5 : (5:ℤ)∣T := by
    have m := congrArg (fun n:ℤ => (n:ZMod 5)) eq
    push_cast at m
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr u5] at m
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact (by decide : ∀ t n:ZMod 5, t*(t^4-5*t^2*n+5*n^2)=0^5 → t=0) _ _ m
  obtain ⟨l,hl⟩ := t5
  let F := 125*l^4-25*l^2*(v:ℤ)+(v:ℤ)^2
  have kf : T^4-5*T^2*(v:ℤ)+5*(v:ℤ)^2=5*F := by rw [hl];dsimp only [F];ring
  rw [kf] at eq
  have ap := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,show (5:ℤ).natAbs=5 by decide] at ap
  have f5 : ¬5∣F.natAbs := by
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (signed_dvd_abs.mp h)
    dsimp only [F] at hd;push_cast at hd
    exact (by decide : ∀ l n:ZMod 5,n≠0 → 125*l^4-25*l^2*n+n^2≠0) _ _
      (mt (ZMod.natCast_eq_zero_iff _ _).mp v5) hd
  have cop : T.natAbs.Coprime F.natAbs := by
    apply Nat.coprime_of_dvd
    intro q qq qt qf
    have q5 : q≠5 := by rintro rfl;exact f5 qf
    have qu := qq.dvd_of_dvd_pow (ap ▸ dvd_mul_of_dvd_left qt (5*F.natAbs))
    let := (⟨qq⟩ : Fact q.Prime)
    have tt := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (signed_dvd_abs.mp qt)
    have ff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (signed_dvd_abs.mp qf)
    have m := congrArg (fun n:ℤ => (n:ZMod q)) kf
    push_cast at m
    rw [tt,ff] at m
    have z5 : (5:ZMod q)≠0 := by
      intro zz
      exact q5 ((Nat.prime_dvd_prime_iff_eq qq Nat.prime_five).mp ((ZMod.natCast_eq_zero_iff 5 q).mp zz))
    have zv : (v:ZMod q)=0 := by simpa [z5] using m
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt qu ((ZMod.natCast_eq_zero_iff _ _).mp zv)) uv
  obtain ⟨n,hn⟩ := u5
  have pp : T.natAbs*F.natAbs=625*n^5 := by rw [hn] at ap;linarith only [ap]
  have cc : (625:ℕ).Coprime F.natAbs := (Nat.prime_five.coprime_iff_not_dvd.mpr f5).pow_left 4
  obtain ⟨m,hm⟩ := cc.dvd_of_dvd_mul_right (show 625∣T.natAbs*F.natAbs by rw [pp];exact dvd_mul_right _ _)
  have cm := cop.coprime_dvd_left (hm ▸ dvd_mul_left m 625)
  have pure : m*F.natAbs=n^5 := by rw [hm] at pp;linarith only [pp]
  obtain ⟨A,hA⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cm.gcd_eq_one) pure
  obtain ⟨B,hB⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cm.symm.gcd_eq_one) ((mul_comm ..).trans pure)
  have ab : n=A*B := (Nat.pow_left_inj (by decide : (5:ℕ)≠0)).mp (by rw [mul_pow,←hA,←hB,pure])
  have cAB : A.Coprime B := by
    rwa [hA,hB,Nat.coprime_pow_left_iff (by decide : 0<5),Nat.coprime_pow_right_iff (by decide : 0<5)] at cm
  have tn : T.natAbs=625*A^5 := by rw [hm,hA]
  refine ⟨A,B,cAB,by rw [hn,ab];ring,fun h => u3 (hn ▸ ab ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h A) 5),
    fun h => f5 (hB ▸ dvd_pow h (by decide)),tn,?_⟩
  have at' : |T|=625*(A:ℤ)^5 := by
    simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n:ℕ => (n:ℤ)) tn
  have tsq : T^2=(625*(A:ℤ)^5)^2 := by rw [←at',sq_abs]
  have tf : T^4=(625*(A:ℤ)^5)^4 := by rw [←at',Even.pow_abs (by decide : Even 4)]
  dsimp only
  rw [tsq,tf] at kf
  have val : (v:ℤ)^2-5*(5^7*(A:ℤ)^10)*v+5*(5^7*(A:ℤ)^10)^2=F := by linarith only [kf]
  rw [val,hB]

/-- The unramified Eisenstein trace with a gap root divisible by five
has a golden-integer root and a second square coming from its discriminant. -/
theorem unramified_five_golden_marked {u v:ℕ} (up:0<u) (uv:u.Coprime v) (u3:¬3∣u)
    (u5:5∣u) (root:∃Z:E,Z.norm=(v:ℤ) ∧ tr (Z^5)=(u:ℤ)^5) :
    ∃ j h:ℕ, ∃w:G, ∃I:ℤ, 0<j ∧ 0<h ∧ j.Coprime h ∧ ¬5∣h ∧
      w.im= -(5^6*(j:ℤ)^10) ∧ fifthFactor w=(h:ℤ)^10 ∧
      3*I^2=4*(w^5).re-3*(w^5).im := by
  obtain ⟨Z,zn,zt⟩ := root
  let T:=tr Z
  rw [trace_power_five,zn] at zt
  have eq : T*(T^4-5*T^2*(v:ℤ)+5*(v:ℤ)^2)=(u:ℤ)^5 := by dsimp only [T];linear_combination zt
  obtain ⟨A,B,ab,ue,b3,b5,tn,en⟩ := five_trace_factors uv u3 u5 eq
  let H := 5^7*A^10
  have ch : H.Coprime B := ((Nat.prime_five.coprime_iff_not_dvd.mpr b5).pow_left 7).mul_left (ab.pow_left 10)
  have h5 : (5:ℤ)∣(H:ℤ) := by
    exact_mod_cast (show 5∣H from dvd_mul_of_dvd_left (dvd_pow_self 5 (by decide : (7:ℕ)≠0)) _)
  have v5 : ¬5∣v := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5) u5 h) uv
  obtain ⟨w,n,re,im⟩ := golden_coordinate_root ch b5 v5 h5 (by simpa only [H,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using en)
  have p := im
  rw [golden_fifth_im] at p
  have wim : w.im*fifthFactor w= -(5^6*(A:ℤ)^10) := by
    dsimp only [H] at p;push_cast at p;linarith only [p]
  obtain ⟨j,h,jh,aj,y,dd,_,h5'⟩ := gcd_golden_factor_general (K:=5^6) n wim ab (by decide)
    (fun _ _ d5 => (Nat.prime_five.coprime_iff_not_dvd.mpr d5).pow_left 6) b3 b5
  have ap : 0<A := by by_contra! hn; simp [ue,show A=0 by omega] at up
  have jp : 0<j := by by_contra! hn; simp [aj,show j=0 by omega] at ap
  have hp : 0<h := by by_contra! hn; simp [aj,show h=0 by omega] at ap
  have dn : 0<fifthFactor w := by rw [dd];positivity
  have ni : w.im≤0 := by
    by_contra! hi
    have pn := mul_pos hi dn
    rw [wim] at pn
    have pp : 0<5^6*(A:ℤ)^10 := by positivity
    omega
  refine ⟨j,h,w,Z.im,jp,hp,jh,h5',?_,dd,?_⟩
  · have ay := congrArg (fun n:ℕ => (n:ℤ)) y
    simp only [Int.natCast_natAbs,abs_of_nonpos ni,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ay
    linarith only [ay]
  · have at' : |T|=625*(A:ℤ)^5 := by
      simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun n:ℕ => (n:ℤ)) tn
    have tsq : T^2=(625*(A:ℤ)^5)^2 := by rw [←at',sq_abs]
    rw [eis_norm] at zn
    rw [re,im];dsimp only [H,T,tr] at tsq ⊢;push_cast
    linarith only [zn,tsq]

end BealLayers.QuinticCubes

namespace BealLayers.QuinticContact

private theorem not_both_zero (p : ℕ) [Fact p.Prime] {x y : ℤ} (co : IsCoprime x y) :
    (x:ZMod p)≠0 ∨ (y:ZMod p)≠0 := by
  by_contra! nn
  obtain ⟨a,b,h⟩ := co
  have e := congrArg (fun n:ℤ => (n:ZMod p)) h
  push_cast at e
  rw [nn.1,nn.2] at e
  simpa only [mul_zero,zero_add,zero_ne_one] using e

theorem odd_unramified_fifth_contact {x y g : ℤ} (cop : IsCoprime x y) :
    x^40-5^25*y^40≠4*g^5 := by
  intro e
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  have eq := congrArg (fun n:ℤ => (n:ZMod 41)) e
  push_cast at eq
  have power (a : ZMod 41) (h : a≠0) : a^40=1 :=
    (by decide : ∀ a : ZMod 41, a≠0 → a^40=1) a h
  have excl : ∀ a : ZMod 41,
      0-5^25*1≠4*a^5 ∧ 1-5^25*0≠4*a^5 ∧ 1-5^25*1≠4*a^5 := by decide
  have nn := not_both_zero 41 cop
  by_cases xx : (x:ZMod 41)=0
  · rw [xx,zero_pow (by decide),power _ (nn.resolve_left (not_not_intro xx))] at eq
    exact (excl _).1 eq
  · rw [power _ xx] at eq
    by_cases yy : (y:ZMod 41)=0
    · rw [yy,zero_pow (by decide)] at eq
      exact (excl _).2.1 eq
    · rw [power _ yy] at eq
      exact (excl _).2.2 eq

private def real5 (t z : ZMod 61) := t^5+50*t^3*z^2+125*t*z^4
private def imag5 (t z : ZMod 61) := 5*t^4*z+50*t^2*z^3+25*z^5

private def contact61 (u v : ZMod 61) : Prop :=
  let A := 2^36*u^4
  let B := 5^25*v^4
  let z := 2^9*5^6*(u*v)
  (∃ g : ZMod 61, g^5=A-B) → ∀ t : ZMod 61, t^2=A+B-5*z^2 →
  ∀ i : ZMod 61, 3*i^2≠4*real5 t z+10*imag5 t z

private instance (u v : ZMod 61) : Decidable (contact61 u v) := by unfold contact61; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem compressed61 : ∀ u v : ZMod 61,
    (u=0 ∨ u^6=1) → (v=0 ∨ v^6=1) → (u≠0 ∨ v≠0) → contact61 u v := by decide +kernel

theorem even_unramified_fifth_contact {x y g t i z A B : ℤ} (cop : IsCoprime x y)
    (ez : z=2^9*5^6*(x*y)^10) (ea : A=2^36*x^40) (eb : B=5^25*y^40)
    (eg : g^5=A-B) (et : t^2=A+B-5*z^2)
    (ei : 3*i^2=4*(t^5+50*t^3*z^2+125*t*z^4)+10*(5*t^4*z+50*t^2*z^3+25*z^5)) : False := by
  subst z A B
  letI : Fact (Nat.Prime 61) := ⟨by decide⟩
  have mask (u : ZMod 61) : u^10=0 ∨ (u^10)^6=1 := (by decide : ∀ u : ZMod 61,
    u^10=0 ∨ (u^10)^6=1) u
  have nn := (not_both_zero 61 cop).imp (fun h => pow_ne_zero 10 h) (fun h => pow_ne_zero 10 h)
  have d := compressed61 _ _ (mask (x:ZMod 61)) (mask (y:ZMod 61)) nn
  have rule (a : ZMod 61) : (a^10)^4=a^40 := by ring
  refine d ⟨(g:ZMod 61),?_⟩ (t:ZMod 61) ?_ (i:ZMod 61) ?_
  · simpa only [rule,Int.cast_pow,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using
      congrArg (fun n:ℤ => (n:ZMod 61)) eg
  · simpa only [rule,mul_pow,Int.cast_pow,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using
      congrArg (fun n:ℤ => (n:ZMod 61)) et
  · simpa only [real5,imag5,mul_pow,Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using
      congrArg (fun n:ℤ => (n:ZMod 61)) ei

end BealLayers.QuinticContact

namespace BealLayers.QuinticCubes.GoldenReduction

open BealLayers.Golden

private theorem split_two_last {N P Q e:ℕ} (cp:P.Coprime Q) (eq:P*Q=2^N*e^40) :
    ∃x y:ℕ, ∃b:Bool, x.Coprime y ∧ e=x*y ∧
      P=pick b (2^N)*x^40 ∧ 5^25*Q=(5^25*pick (!b) (2^N))*y^40 := by
  obtain ⟨l,r,b,lr,f,pl,qr⟩ := split_atom Nat.prime_two cp eq
  obtain ⟨x,xl⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr lr.gcd_eq_one) f
  obtain ⟨y,yr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr lr.symm.gcd_eq_one) ((mul_comm ..).trans f)
  refine ⟨x,y,b,?_,?_,by rw [pl,xl],by rw [qr,yr];ring⟩
  · rwa [xl,yr,Nat.coprime_pow_left_iff (by decide : 0<40),Nat.coprime_pow_right_iff (by decide : 0<40)] at lr
  · exact (Nat.pow_left_inj (by decide : (40:ℕ)≠0)).mp (by rw [mul_pow,←xl,←yr,f])

private theorem split_two_orient {N k L R e h:ℕ} (cp:L.Coprime R)
    (eq:L*R=5^25*(2^N*e^40)) (rel:R=L+k*h^5) :
    ∃x y:ℕ, ∃b:Bool, ∃g:ℤ,x.Coprime y ∧ e=x*y ∧
      (pick b (2^N)*x^40).Coprime (5^25*pick (!b) (2^N)*y^40) ∧
      ((pick b (2^N):ℕ):ℤ)*x^40-((5^25*pick (!b) (2^N):ℕ):ℤ)*y^40=(k:ℤ)*g^5 ∧
      L+R=pick b (2^N)*x^40+5^25*pick (!b) (2^N)*y^40 := by
  obtain ⟨l,r,c,lr,f,el,er⟩ := split_atom Nat.prime_five cp eq
  cases c
  · simp [pick] at el er
    obtain ⟨x,y,b,xy,ex,lp,rq⟩ := split_two_last lr f
    have p := el.trans lp
    have q := er.trans rq
    refine ⟨x,y,b,-(h:ℤ),xy,ex,p ▸ q ▸ cp,?_,by rw [p,q]⟩
    rw [p,q] at rel
    have eh := congrArg (fun n:ℕ => (n:ℤ)) rel
    push_cast at eh ⊢;linarith only [eh]
  · simp [pick] at el er
    obtain ⟨x,y,b,xy,ex,lp,rq⟩ := split_two_last lr.symm ((mul_comm ..).trans f)
    have p := er.trans lp
    have q := el.trans rq
    refine ⟨x,y,b,h,xy,ex,p ▸ q ▸ cp.symm,?_,by rw [p,q,add_comm]⟩
    rw [p,q] at rel
    have eh := congrArg (fun n:ℕ => (n:ℤ)) rel
    push_cast at eh ⊢;linarith only [eh]

theorem no_unramified_five_mark {j h:ℕ} {w:G} {I:ℤ} (jp:0<j) (jh:j.Coprime h) (h5:¬5∣h)
    (im:w.im= -(5^6*(j:ℤ)^10)) (dd:fifthFactor w=(h:ℤ)^10)
    (mark:3*I^2=4*(w^5).re-3*(w^5).im) : False := by
  have cK : (5^6:ℕ).Coprime h := (Nat.prime_five.coprime_iff_not_dvd.mpr h5).pow_left 6
  obtain ⟨e,c,k,s,L,R,t,kind,lr,prod,rel,wt,ts⟩ := marked_pairs_general
    (K:=5^6) (by decide) (by decide) cK jp jh h5 im dd
  rcases kind with ⟨_,ee,cc,kk,ss⟩|⟨je,cc,kk,ss⟩
  · subst e c k s
    have eq : L*R=5^25*(2^0*j^40) := by rw [prod];ring
    obtain ⟨x,y,b,g,xy,_,_,e,_⟩ := split_two_orient lr eq rel
    have cx : IsCoprime (x:ℤ) (y:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using xy)
    apply BealLayers.QuinticContact.odd_unramified_fifth_contact cx (g:=g)
    cases b <;> simpa [pick] using e
  · subst c k s
    have eq : L*R=5^25*(2^36*e^40) := by rw [prod];ring
    obtain ⟨x,y,b,g,xy,ex,cp,diff,sum⟩ := split_two_orient lr eq rel
    simp only [Nat.cast_one,one_mul] at diff
    cases b
    · have yp : 0<y := by by_contra! z; simp [show y=0 by omega,ex,je] at jp
      apply even_pure_general (C:=5^25*2^36) (W0:=5^12*2^18) (g:=g) (by decide) (by decide) yp
      · simpa [pick] using cp
      · simpa [pick] using diff
    · let z := (2^9*5^6:ℤ)*((x:ℤ)*y)^10
      have wi : w.im= -2*z := by rw [im,je,ex];dsimp only [z];push_cast;ring
      have wr : w.re=t+z := by rw [wi] at wt;norm_num at wt;linarith only [wt]
      have jt : 3*I^2=4*(t^5+50*t^3*z^2+125*t*z^4)+10*(5*t^4*z+50*t^2*z^3+25*z^5) := by
        rw [mark]
        simp only [pow_succ w,pow_zero,one_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul,wi,wr]
        ring
      have cx : IsCoprime (x:ℤ) (y:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using xy)
      apply BealLayers.QuinticContact.even_unramified_fifth_contact (g:=g) (t:=t) (i:=I) cx rfl rfl rfl
      · simpa [pick] using diff.symm
      · have eh := congrArg (fun n:ℕ => (n:ℤ)) sum
        rw [ex] at ts
        simp only [pick,Bool.not_true,Bool.false_eq_true,↓reduceIte,mul_one,Nat.cast_add,Nat.cast_mul,
          Nat.cast_pow,Nat.cast_ofNat] at eh ts
        linarith only [eh,ts]
      · exact jt

end BealLayers.QuinticCubes.GoldenReduction

namespace BealLayers.QuinticCubes

theorem unramified_trace_five_impossible {u v:ℕ} (up:0<u) (uv:u.Coprime v) (u3:¬3∣u)
    (u5:5∣u) (root:∃Z:E,Z.norm=(v:ℤ) ∧ tr (Z^5)=(u:ℤ)^5) : False := by
  obtain ⟨_,_,_,_,jp,_,jh,h5,im,dd,mark⟩ := unramified_five_golden_marked up uv u3 u5 root
  exact GoldenReduction.no_unramified_five_mark jp jh h5 im dd mark

theorem unramified_five_cube_difference_impossible {a b c:ℕ} (hb:0<b) (ac:a.Coprime c)
    (e:a^3+b^5=c^3) (un:¬3∣c-a) (gap5:5∣c-a) : False := by
  obtain ⟨d,u,v,_,up,_,ca,_,uv,raw|br⟩ := split_cube_fifth hb ac e
  · obtain ⟨d3,hd,hf,cp,_⟩ := raw
    have u3 : ¬3∣u := fun h => d3 (hd ▸ dvd_pow h (by decide))
    have u5 := Nat.prime_five.dvd_of_dvd_pow (show 5∣u^5 by rw [←hd];simpa [ca] using gap5)
    obtain ⟨Z,_,zn,zt⟩ := unramified_quintic_trace cp hd hf
    exact unramified_trace_five_impossible up uv u3 u5 ⟨Z,zn,zt⟩
  · exact (un (by simpa [ca] using br.1)).elim

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The unramified signed cubic layer lifts to a conjugate pair of
Eisenstein fifth powers. This also covers a positive sum of two cubes. -/
theorem unramified_signed_trace_lift {a:ℤ} {d b:ℕ} (ad:a.natAbs.Coprime d)
    (dp:0<d) (d3:¬3∣d) (eq:(d:ℤ)*(3*a^2+3*a*d+(d:ℤ)^2)=(b:ℤ)^5) :
    ∃u v:ℕ,0<u ∧ u.Coprime v ∧ ¬3∣u ∧ d=u^5 ∧ b=u*v ∧
      ∃Z:E,Z.norm=(v:ℤ) ∧ tr (Z^5)=(u:ℤ)^5 := by
  let F := 3*a^2+3*a*d+(d:ℤ)^2
  have fn : 0≤F := by dsimp only [F];nlinarith [sq_nonneg (2*a+(d:ℤ)),sq_nonneg (d:ℤ)]
  have prod : d*F.natAbs=b^5 := by
    simpa only [F,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using congrArg Int.natAbs eq
  have cop : d.Coprime F.natAbs := by
    apply Nat.coprime_of_dvd
    intro q qq qd qf
    let := (⟨qq⟩ : Fact q.Prime)
    have zz := (ZMod.natCast_eq_zero_iff _ _).mpr qd
    have ff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (show (q:ℤ)∣F from Int.natAbs_dvd_natAbs.mp (by simpa using qf))
    have q3 : (3:ZMod q)≠0 := by
      intro h
      exact d3 ((Nat.prime_dvd_prime_iff_eq qq Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp h) ▸ qd)
    dsimp only [F] at ff
    simp [zz,q3] at ff
    have qa := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ff
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt
      (by simpa using Int.natAbs_dvd_natAbs.mpr qa : q∣a.natAbs) qd) ad
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) prod
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one) ((mul_comm ..).trans prod)
  have uv : u.Coprime v := by
    simpa only [hu,hv,Nat.coprime_pow_left_iff (by decide : 0<5),
      Nat.coprime_pow_right_iff (by decide : 0<5)] using cop
  have up : 0<u := by by_contra! e;simp [hu,show u=0 by omega] at dp
  have bv : b=u*v := (Nat.pow_left_inj (by decide : (5:ℕ)≠0)).mp (by rw [mul_pow,←hu,←hv,prod])
  have fz : F=(v:ℤ)^5 := by
    simpa only [Int.natCast_natAbs,abs_of_nonneg fn,Nat.cast_pow] using congrArg (fun n:ℕ => (n:ℤ)) hv
  let γ:E := ⟨-a,-(2*a+(d:ℤ))⟩
  have gn : γ.norm=(v:ℤ)^5 := by rw [←fz,eis_norm];dsimp only [γ,F];ring
  have fac : γ*star γ=(v:E)^5 := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,gn,map_pow,map_natCast]
  have st : γ+star γ=(d:E) := by
    ext <;> simp [γ,QuadraticAlgebra.re_star] <;> ring
  have rel : IsRelPrime γ (star γ) := by
    intro p pa pb
    have p1 := st ▸ dvd_add pa pb
    have p2 := fac ▸ dvd_mul_of_dvd_left pa (star γ)
    have cp : IsCoprime (d:E) ((v:E)^5) := by rw [hv] at cop;exact_mod_cast cop.cast (R:=E)
    exact cp.isRelPrime p1 p2
  obtain ⟨w,hw⟩ := eis_fifth_root rel fac
  have wn : w.norm=(v:ℤ) := by
    rw [hw,map_pow] at gn
    exact (by decide : Odd 5).pow_injective gn
  refine ⟨u,v,up,uv,fun h => d3 (hu ▸ dvd_pow h (by decide)),hu,bv,w,wn,?_⟩
  rw [←hw];simp [tr,γ,hu]

/-- Both fixed primes 3 and 5 are forbidden on the linear cubic
factor and on the fifth-power base, in every signed chamber. -/
theorem signed_cubes_fifth_factors_coprime_fifteen {x y z:ℤ} (cop:IsCoprime x y) (zn:z≠0)
    (eq:x^3+y^3=z^5) : (x+y).natAbs.Coprime 15 ∧ z.natAbs.Coprime 15 := by
  have s3 : ¬(3:ℤ)∣x+y := signed_ramified_cubes_fifth cop zn eq
  have ds3 : ¬3∣(x+y).natAbs := fun h => s3 (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  obtain ⟨dp,a,ad,ef⟩ := signed_cubic_gap_coordinates cop zn eq
  obtain ⟨u,v,up,uv,u3,eu,_,root⟩ := unramified_signed_trace_lift ad dp ds3 ef
  have ds5 : ¬5∣(x+y).natAbs := by
    intro five
    rw [eu] at five
    exact unramified_trace_five_impossible up uv u3 (Nat.prime_five.dvd_of_dvd_pow five) root
  have z3 : ¬3∣z.natAbs := by
    intro d
    have zd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (show (3:ℤ)∣z from Int.natAbs_dvd_natAbs.mp (by simpa using d))
    have m := congrArg (fun n:ℤ => (n:ZMod 3)) eq
    push_cast at m
    rw [zd,zero_pow (by decide : (5:ℕ)≠0)] at m
    apply s3
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact (by decide : ∀ a b:ZMod 3,a^3+b^3=0 → a+b=0) _ _ m
  have z5 : ¬5∣z.natAbs := by
    intro d
    have zd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (show (5:ℤ)∣z from Int.natAbs_dvd_natAbs.mp (by simpa using d))
    have m := congrArg (fun n:ℤ => (n:ZMod 5)) eq
    push_cast at m
    rw [zd,zero_pow (by decide : (5:ℕ)≠0)] at m
    apply ds5
    have dv : (5:ℤ)∣x+y := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      exact (by decide : ∀ a b:ZMod 5,a^3+b^3=0 → a+b=0) _ _ m
    simpa using Int.natAbs_dvd_natAbs.mpr dv
  exact ⟨((Nat.prime_three.coprime_iff_not_dvd.mpr ds3).mul_left
    (Nat.prime_five.coprime_iff_not_dvd.mpr ds5)).symm,
    ((Nat.prime_three.coprime_iff_not_dvd.mpr z3).mul_left (Nat.prime_five.coprime_iff_not_dvd.mpr z5)).symm⟩

theorem signed_cubes_fifth_coprime_fifteen {x y z:ℤ} (cop:IsCoprime x y) (zn:z≠0)
    (eq:x^3+y^3=z^5) : z.natAbs.Coprime 15 :=
  (signed_cubes_fifth_factors_coprime_fifteen cop zn eq).2

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- In a primitive signed sum of two nonzero cubes equalling a positive
fifth power, one of the two cube bases is a multiple of 125 and every
prime dividing the fifth-power base is a fourth root of one modulo 25. -/
theorem signed_cubic_quintic_base_frobenius {x y:ℤ} {z:ℕ} (xn:x≠0) (yn:y≠0)
    (zp:0<z) (xy:IsCoprime x y) (eq:x^3+y^3=(z:ℤ)^5) :
    Odd z ∧ ((125:ℤ)∣x ∨ (125:ℤ)∣y) ∧ ∀q:ℕ,q.Prime→q∣z→25∣q^4-1 := by
  have zn : (z:ℤ)≠0 := by exact_mod_cast zp.ne'
  obtain ⟨L⟩:=signed_power_layer xn yn zp xy eq (signed_ramified_cubes_fifth xy zn eq) (by decide) (by decide)
  have zc:z.Coprime 15 := by simpa only [Int.natAbs_natCast] using signed_cubes_fifth_coprime_fifteen xy zn eq
  have zu:L.u∣z:=⟨L.v,L.base⟩
  have nu:¬5∣L.u:=fun d=>(Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5) (d.trans zu) (by decide)) zc
  have mark:=fun q (qp:q.Prime) (qd:q∣z)=>regular_quintic_base_prime_fourth L nu qp qd
  have pr:=fifth_cube_input_multiple_125 L mark
  have c5 (n:ℤ) (hn:¬5∣n.natAbs) : IsCoprime (125:ℤ) n := by
    have co:IsCoprime (5:ℤ) n := Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using Nat.prime_five.coprime_iff_not_dvd.mpr hn)
    exact co.pow_left (m:=3)
  have od : Odd z := by
    have nt : ¬2∣z := fun d => (by decide : ¬25∣2^4-1) (mark 2 Nat.prime_two d)
    exact ⟨z/2, by omega⟩
  refine ⟨od,?_,mark⟩
  by_cases dx : 5∣x.natAbs
  · have dy : ¬5∣y.natAbs := fun d => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5) dx d)
      (Int.isCoprime_iff_nat_coprime.mp xy)
    exact Or.inl ((c5 y dy).dvd_of_dvd_mul_right pr)
  · exact Or.inr ((c5 x dx).dvd_of_dvd_mul_left pr)

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

private theorem fifth_equal_lift {p q:ℤ} (eq:(p:ZMod 125)=(q:ZMod 125)) :
    (p:ZMod 625)^5=(q:ZMod 625)^5 := by
  obtain ⟨k,hk⟩: (125:ℤ)∣p-q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 125).mp
    (by push_cast;exact sub_eq_zero.mpr eq)
  have pp:p=q+125*k := by linarith
  have dvd:(625:ℤ)∣p^5-q^5 := ⟨k*q^4+250*k^2*q^3+31250*k^3*q^2+1953125*k^4*q+48828125*k^5,by rw [pp];ring⟩
  have eq':=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 625).mpr dvd
  push_cast at eq';exact sub_eq_zero.mp eq'

/-- One cube base vanishes modulo 625 and the other is a fourth root of
one there. The fifth-power base is its inverse modulo 125. -/
theorem signed_cubic_quintic_joint_residues {x y:ℤ} {z:ℕ} (xn:x≠0) (yn:y≠0)
    (zp:0<z) (xy:IsCoprime x y) (eq:x^3+y^3=(z:ℤ)^5) :
    (((625:ℤ)∣x ∧ (y:ZMod 625)^4=1) ∨ ((625:ℤ)∣y ∧ (x:ZMod 625)^4=1)) ∧
      (z:ZMod 125)^4=1 ∧ (z:ZMod 125)*((x:ZMod 125)+(y:ZMod 125))=1 := by
  have zn:(z:ℤ)≠0:=by exact_mod_cast zp.ne'
  obtain ⟨L⟩:=signed_power_layer xn yn zp xy eq (signed_ramified_cubes_fifth xy zn eq) (by decide) (by decide)
  have zc:z.Coprime 15:=by simpa only [Int.natAbs_natCast] using signed_cubes_fifth_coprime_fifteen xy zn eq
  have nu:¬5∣L.u:=fun d=>(Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5)
    (d.trans (show L.u∣z from ⟨L.v,L.base⟩)) (by decide)) zc
  obtain ⟨u4,vu,z4⟩:=regular_quintic_higher_residues L nu (fun _ qp qd => regular_quintic_base_prime_fourth L nu qp qd)
  have sum125:(x:ZMod 125)+(y:ZMod 125)=(L.u:ZMod 125)^5:=by exact_mod_cast congrArg (Int.castRingHom (ZMod 125)) L.linear
  have sum625:(x:ZMod 625)+(y:ZMod 625)=(L.u:ZMod 625)^5:=by exact_mod_cast congrArg (Int.castRingHom (ZMod 625)) L.linear
  have unit625: ((L.u:ZMod 625)^5)^4=1 := by
    have h:=fifth_equal_lift (p:=(L.u:ℤ)^4) (q:=1) (by simpa only [Int.cast_pow,Int.cast_natCast,Int.cast_one] using u4)
    simp only [Int.cast_pow,Int.cast_natCast,Int.cast_one,one_pow,←pow_mul] at h ⊢
    exact h
  have xy0:(625:ℤ)∣x*y:= by
    have h:=fifth_equal_lift (p:=(L.v:ℤ)) (q:=(L.u:ℤ)^2) (by simpa only [Int.cast_pow,Int.cast_natCast] using vu)
    simp only [Int.cast_natCast,Int.cast_pow] at h
    have quad:(x:ZMod 625)^2-x*y+y^2=(L.v:ZMod 625)^5 := by exact_mod_cast congrArg (Int.castRingHom (ZMod 625)) L.quadratic
    have prod:3*(x:ZMod 625)*(y:ZMod 625)=0 := by
      linear_combination ((x:ZMod 625)+(y:ZMod 625)+(L.u:ZMod 625)^5)*sum625-quad-h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 625).mp
    push_cast
    calc (x:ZMod 625)*y = 417*(3*x*y) := by rw [show (417:ZMod 625)*(3*x*y)=(417*3)*(x*y) by ring,show (417:ZMod 625)*3=1 by decide,one_mul]
         _=0 := by rw [prod,mul_zero]
  have c5 (n:ℤ) (hn:¬5∣n.natAbs) : IsCoprime (625:ℤ) n := by
    have co:IsCoprime (5:ℤ) n := Int.isCoprime_iff_nat_coprime.mpr
      (by simpa using Nat.prime_five.coprime_iff_not_dvd.mpr hn)
    exact co.pow_left (m:=4)
  refine ⟨?_,z4,?_⟩
  · by_cases dx : 5∣x.natAbs
    · have dy : ¬5∣y.natAbs := fun d=>(Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5) dx d)
        (Int.isCoprime_iff_nat_coprime.mp xy)
      have xd:=(c5 y dy).dvd_of_dvd_mul_right xy0
      have x0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 625).mpr xd
      exact Or.inl ⟨xd,by rw [x0,zero_add] at sum625;rw [sum625];exact unit625⟩
    · have yd:=(c5 x dx).dvd_of_dvd_mul_left xy0
      have y0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 625).mpr yd
      exact Or.inr ⟨yd,by rw [y0,add_zero] at sum625;rw [sum625];exact unit625⟩
  · rw [L.base,Nat.cast_mul,vu,sum125,show (L.u:ZMod 125)*(L.u:ZMod 125)^2*(L.u:ZMod 125)^5=((L.u:ZMod 125)^4)^2 by ring,u4,one_pow]

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem signed_cubic_quintic_mass {x y:ℤ} {z:ℕ} (xn:x≠0) (yn:y≠0)
    (zp:0<z) (xy:IsCoprime x y) (e:x^3+y^3=(z:ℤ)^5) :
    ∃u v n:ℕ, z=u*v ∧ (v:ℤ)^5=x^2-x*y+y^2 ∧ n∣v ∧ v^4<5*n^5 ∧
      ∀q:ℕ,q.Prime → q∣n → 75∣q-1 := by
  have zn : (z:ℤ)≠0 := by exact_mod_cast zp.ne'
  have no3 := signed_ramified_cubes_fifth xy zn e
  obtain ⟨L⟩ := signed_power_layer xn yn zp xy e no3 (by decide) (by decide)
  have zc : z.Coprime 15 := by simpa only [Int.natAbs_natCast] using signed_cubes_fifth_coprime_fifteen xy zn e
  have uz : L.u∣z := ⟨L.v,L.base⟩
  have nu : ¬5∣L.u := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5)
    (h.trans uz) (by decide)) zc
  obtain ⟨r,n,_,_,vn,cr,gd,_,mass,_⟩ := exact_regular_quintic_norm_split L nu
  have nv : n∣L.v := vn ▸ dvd_mul_left n r
  refine ⟨L.u,L.v,n,L.base,L.quadratic.symm,nv,mass,?_⟩
  intro q qp qn
  have qv:=qn.trans nv
  apply fifth_norm_prime_order_twentyfive L nu qp qv
  intro D
  have qd : q∣(tr L.z-(L.u:ℤ)).natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr D
  exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt (gd ▸ Nat.dvd_gcd qv qd) qn) cr

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

private theorem unit_translate_elimination {t u v i:ℤ} (up:0<u) (nv:v≠u^2)
    (e:t^5-5*t^3*v+5*t*v^2=u^5) (disc:3*i^2=4*v-t^2) :
    v-u*t+u^2≠1 := by
  intro unit
  let s:=t-2*u
  have d : 3*i^2=4-s^2 := by dsimp only [s];linear_combination disc+4*unit
  have lo : -2 ≤ s := by by_contra! h;nlinarith [sq_nonneg i]
  have hi : s ≤ 2 := by by_contra! h;nlinarith [sq_nonneg i]
  have tz : t=2*u+s := by dsimp [s];ring
  have vz : v=u^2+u*s+1 := by dsimp [s];linear_combination unit
  have C : u∣s^5-5*s^3+5*s := by
    refine ⟨-(u^4+5*s*u^3+10*(s^2-2)*u^2+10*(s^3-3*s)*u+5*(s^4-4*s^2+2)),?_⟩
    rw [tz,vz] at e
    linear_combination e
  have sz:s≠0 := by
    intro z;rw [z] at d;omega
  have ch : (s^5-5*s^3+5*s).natAbs≤2 ∧ (s^5-5*s^3+5*s).natAbs≠0 := by
    interval_cases s <;> norm_num at *
  have u2 : u≤2 := by
    have z := (Nat.le_of_dvd (Nat.pos_of_ne_zero ch.2) (Int.natAbs_dvd_natAbs.mpr C)).trans ch.1
    omega
  rw [tz,vz] at e
  rw [vz] at nv
  interval_cases u <;> interval_cases s <;> norm_num at *

theorem translated_norm_nonunit {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5) :
    (L.v:ℤ)-L.u*tr L.z+(L.u:ℤ)^2≠1 := by
  apply unit_translate_elimination (i:=L.z.im) (by exact_mod_cast L.u_pos)
    (by exact_mod_cast L.distinct)
  · simpa only [trace_power_five,L.norm] using L.power_trace
  · rw [←L.norm,eis_norm];dsimp only [tr];ring

theorem regular_quintic_horizontal_prime {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5)
    (nu:¬5∣L.u) :
    ∃q:ℕ,q.Prime ∧ q∣L.u ∧ (75∣q-1 ∨ 75∣q+1) := by
  let t:=tr L.z
  let F:=quinticFactor t L.v
  have e : t^5-5*t^3*L.v+5*t*L.v^2=(L.u:ℤ)^5 := by
    simpa only [t,trace_power_five,L.norm] using L.power_trace
  have big:=large_quintic_factor_general L.u_pos L.v_pos L.distinct e
  obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd (by omega : F.natAbs≠1)
  have qF : (q:ℤ)∣F := Int.natAbs_dvd_natAbs.mp (by simpa using qd)
  have fac : t*F=(L.u:ℤ)^5 := by dsimp only [F,quinticFactor];linear_combination e
  have d : (q:ℤ)∣(L.u:ℤ)^5 := fac ▸ dvd_mul_of_dvd_right qF _
  have qu := qp.dvd_of_dvd_pow (by exact_mod_cast d : q∣L.u^5)
  have qt : ¬(q:ℤ)∣t := by
    intro dt
    let := (⟨qp⟩:Fact q.Prime)
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qF
    dsimp only [F,quinticFactor] at h
    push_cast at h
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dt] at h
    have hh : (5:ZMod q)*(L.v:ZMod q)^2=0 := by simpa using h
    have vn : (L.v:ZMod q)≠0 := fun vv => (Nat.not_coprime_of_dvd_of_dvd qp.one_lt qu
      ((ZMod.natCast_eq_zero_iff _ _).mp vv)) L.cop
    have f0 := (mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ vn)
    have five := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_five).mp ((ZMod.natCast_eq_zero_iff _ _).mp f0)
    exact nu (five ▸ qu)
  exact ⟨q,qp,qu,(fifth_trace_prime_order_twentyfive L qp qu qt).imp And.right And.right⟩

/-- Three pairwise distinct primes divide the marked fifth-power base.
The linear marked prime splits with a signed residue. The two primes
on the quadratic factor lie on different translated components. -/
theorem signed_cubic_quintic_three_primes {x y:ℤ} {z:ℕ} (xn:x≠0) (yn:y≠0)
    (zp:0<z) (xy:IsCoprime x y) (eq:x^3+y^3=(z:ℤ)^5) :
    ∃p q s:ℕ, p.Prime ∧ q.Prime ∧ s.Prime ∧ p∣z ∧ q∣z ∧ s∣z ∧
      p≠q ∧ p≠s ∧ q≠s ∧ (75∣p-1 ∨ 75∣p+1) ∧ 75∣q-1 ∧ 3∣s-1 := by
  have zn : (z:ℤ)≠0 := by exact_mod_cast zp.ne'
  obtain ⟨L⟩ := signed_power_layer xn yn zp xy eq
    (signed_ramified_cubes_fifth xy zn eq) (by decide) (by decide)
  have zu : L.u∣z := ⟨L.v,L.base⟩
  have zv : L.v∣z := ⟨L.u,L.base.trans (mul_comm ..)⟩
  have zc : z.Coprime 15 := by simpa only [Int.natAbs_natCast] using signed_cubes_fifth_coprime_fifteen xy zn eq
  have nu : ¬5∣L.u := fun d => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5)
    (d.trans zu) (by decide)) zc
  obtain ⟨p,pp,pu,pc⟩:=regular_quintic_horizontal_prime L nu
  obtain ⟨r,n,rp,_,vr,rn,gd,rh,mass,_⟩:=exact_regular_quintic_norm_split L nu
  have r1 : r≠1 := by intro h;rw [h] at rh;exact translated_norm_nonunit L (by simpa using rh.symm)
  have n1 : n≠1 := by
    intro h
    rw [h,mul_one] at vr
    rw [vr,h] at mass
    have pow:=Nat.pow_le_pow_left (by omega : 2≤r) 4
    norm_num at mass pow;omega
  obtain ⟨q,qp,qn⟩:=Nat.exists_prime_and_dvd n1
  obtain ⟨s,sp,sr⟩:=Nat.exists_prime_and_dvd r1
  have qv:=qn.trans (show n∣L.v from ⟨r,vr.trans (mul_comm ..)⟩)
  have sv:=sr.trans (show r∣L.v from ⟨n,vr⟩)
  have qc : 75∣q-1 := by
    apply fifth_norm_prime_order_twentyfive L nu qp qv
    intro D
    have qd : q∣(tr L.z-(L.u:ℤ)).natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr D
    exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt (gd ▸ Nat.dvd_gcd qv qd) qn) rn
  refine ⟨p,q,s,pp,qp,sp,pu.trans zu,qv.trans zv,sv.trans zv,?_,?_,?_,pc,qc,L.split s sp sv⟩
  · rintro rfl;exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt pu qv) L.cop
  · rintro rfl;exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt pu sv) L.cop
  · rintro rfl;exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt sr qn) rn

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

private theorem higher_horizontal_size {x y:ℤ} {b:ℕ} (L:SignedPowerLayer x y b 5) (nu:¬5∣L.u)
    (mark:∀q:ℕ,q.Prime→q∣b→25∣q^4-1) (h:(L.u:ZMod 125)^4=1) : 751 ≤ L.u := by
  obtain ⟨p,pp,pu,pc⟩:=regular_quintic_horizontal_prime L nu
  have lp : 149≤p := by
    have p2:=pp.two_le
    obtain ⟨k,hk⟩:=pp.odd_of_ne_two (by rintro rfl;norm_num at pc)
    rcases pc with ⟨w,hw⟩|⟨w,hw⟩ <;> omega
  by_contra! small
  obtain ⟨g,pg⟩:=pu
  have gl:g<6:= by
    by_contra! he
    have big:=Nat.mul_le_mul lp he
    omega
  have gd:g∣b:= (show g∣L.u from ⟨p,pg.trans (mul_comm ..)⟩).trans ⟨L.v,L.base⟩
  have gp:0<g:=Nat.pos_of_mul_pos_left (pg ▸ L.u_pos)
  have g4:=fourth_units_of_prime_support mark g gp gd
  have one:g=1 := (by decide +kernel : ∀ i : Fin 6, (0 < i.val) → (i.val:ZMod 25)^4=1 → i.val=1) ⟨g,gl⟩ gp g4
  rw [one,mul_one] at pg
  rw [pg] at small h
  exact (by decide +kernel : ∀i:Fin 751,i.val.Prime → (75∣i.val-1 ∨ 75∣i.val+1) →
    (i.val:ZMod 125)^4≠1) ⟨p,small⟩ pp pc h

/-- The translated norm forces a lower bound on the fifth-power base
without enumerating input values in the cubic equation. -/
theorem signed_cubic_quintic_large_base {x y:ℤ} {z:ℕ} (xn:x≠0) (yn:y≠0)
    (zp:0<z) (xy:IsCoprime x y) (eq:x^3+y^3=(z:ℤ)^5) : 42427811839 ≤ z := by
  have zn:(z:ℤ)≠0:=by exact_mod_cast zp.ne'
  obtain ⟨L⟩:=signed_power_layer xn yn zp xy eq (signed_ramified_cubes_fifth xy zn eq) (by decide) (by decide)
  have zc:z.Coprime 15:=by simpa only [Int.natAbs_natCast] using signed_cubes_fifth_coprime_fifteen xy zn eq
  have nu:¬5∣L.u:=fun d=>(Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5)
    (d.trans (show L.u∣z from ⟨L.v,L.base⟩)) (by decide)) zc
  have mark:=fun q (qp:q.Prime) (qd:q∣z)=>regular_quintic_base_prime_fourth L nu qp qd
  obtain ⟨u4,vu,_,tu⟩:=regular_quintic_higher_residues_with_trace L nu mark
  have us:=higher_horizontal_size L nu mark u4
  obtain ⟨r,n,rp,np,vr,_,_,rh,mass,_⟩:=exact_regular_quintic_norm_split L nu
  have r1:r≠1:=by intro h;rw [h] at rh;exact translated_norm_nonunit L (by simpa using rh.symm)
  have r5:(r:ZMod 125)^5=(L.u:ZMod 125)^2 := by
    have e:=congrArg (fun x:ℤ=>(x:ZMod 125)) rh
    push_cast at e;rw [vu,tu] at e;linear_combination e
  have r10:(r:ZMod 125)^10=1:=by rw [show 10=5*2 by decide,pow_mul,r5,←pow_mul];exact u4
  have rd:r∣z:= (show r∣L.v from ⟨n,vr⟩).trans ⟨L.u,L.base.trans (mul_comm ..)⟩
  have r2:¬2∣r:=fun d=>(by decide : ¬25∣2^4-1) (mark 2 Nat.prime_two (d.trans rd))
  have rs:49≤r:=by
    by_contra! small
    exact (by decide +kernel : ∀i:Fin 49,i.val≠1 → ¬2∣i.val → (i.val:ZMod 125)^10≠1) ⟨r,small⟩ r1 r2 r10
  have rn:r^4<5*n := by
    by_contra! ng
    have im:=Nat.mul_le_mul_right (n^4) ng
    rw [vr,mul_pow] at mass
    nlinarith only [mass,im]
  have rb:=Nat.pow_le_pow_left rs 4
  have ns:1152961≤n := by norm_num at rb;omega
  rw [L.base,vr]
  exact Nat.mul_le_mul us (Nat.mul_le_mul rs ns)

end BealLayers.QuinticCubes

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x y z xn yn zp cp eq; exact BealLayers.QuinticCubes.signed_cubic_quintic_large_base xn yn zp cp eq
