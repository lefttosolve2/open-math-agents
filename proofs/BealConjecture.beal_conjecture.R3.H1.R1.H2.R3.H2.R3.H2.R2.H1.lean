import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3_H2_R2
import Mathlib
import Mathlib.NumberTheory.Multiplicity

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

/- Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

/-- The candidate root obtained by dividing every prime exponent by the target exponent. -/
def rootCandidate (N r : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / r)

theorem candidate_pow {N r : ℕ} (hN : 0 < N)
    (marks : ∀ p ∈ N.primeFactors, r ∣ N.factorization p) :
    N = (rootCandidate N r)^r := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
    _ = ∏ p ∈ N.primeFactors, (p ^ (N.factorization p / r))^r := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (marks p hp)]
    _ = _ := Finset.prod_pow .. 

theorem power_iff_factorization {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, r ∣ N.factorization p := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  · exact fun marks => ⟨_, candidate_pow hN marks⟩

theorem multiplicity_of_local_root {N r p : ℕ} [hp : Fact p.Prime]
    {z : ℤ_[p]} (eq : (N : ℤ_[p]) = z^r) : N.factorization p = r * z.valuation := by
  rw [Nat.factorization_def N hp.out]
  have ord : ((N : ℤ_[p])).valuation = padicValNat p N := by
    apply Int.ofNat_inj.mp
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  rw [← ord, eq, PadicInt.valuation_pow]

theorem power_iff_support_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r := by
  constructor
  · rintro ⟨c, rfl⟩ p _ _
    exact ⟨c, Nat.cast_pow ..⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨z, hz⟩ := roots p hp inferInstance
    exact ⟨z.valuation, multiplicity_of_local_root hz⟩

theorem unique_root_on_support {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r) :
    ∃! c : ℕ, N = c^r := by
  obtain ⟨c, hc⟩ := (power_iff_support_roots hN).2 roots
  exact ⟨c, hc, fun d hd => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hr.ne').mp (hd.symm.trans hc)⟩

theorem power_sum_iff_support_roots {A B i j r : ℕ} (hA : 0 < A) :
    (∃ C : ℕ, A^i+B^j = C^r) ↔ ∀ p ∈ (A^i+B^j).primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (A : ℤ_[p])^i + (B : ℤ_[p])^j = z^r := by
  simpa only [Nat.cast_add, Nat.cast_pow] using
    (power_iff_support_roots (r := r) (show 0 < A^i+B^j by positivity))

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private def geom {R : Type*} [CommRing R] (u z : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, u^i*z^(n-1-i)

private theorem geom_succ {R : Type*} [CommRing R] (u z : R) (n : ℕ) :
    geom u z (n+1)=u^n+z*geom u z n := by
  simpa only [geom,Nat.add_sub_cancel] using geom_sum₂_succ_eq (n:=n) u z

private theorem geom_mod {m : ℕ} (u a : ℤ) (n : ℕ) :
    ((geom u a n:ℤ):ZMod m)=geom (u:ZMod m) (a:ZMod m) n := by
  simp [geom]

private theorem char_identity (z : E) : z^2=(tr z:E)*z-(z.norm:E) := by
  have t : ((tr z:ℤ):E)=z+star z := by simpa using trace_in_ring z
  have v : ((z.norm:ℤ):E)=z*star z := by simpa using QuadraticAlgebra.algebraMap_norm_eq_mul_star z
  rw [t,v]
  ring

private theorem norm_affine (a b : ℤ) (z : E) :
    ((a:E)+(b:E)*z).norm=a^2+a*b*tr z+b^2*z.norm := by
  simp only [eis_norm,tr,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast,Int.cast_id]
  ring

private theorem cofactor_split_mod {m u n : ℕ} (z : E) (a b : ZMod m)
    (ht : (tr z:ZMod m)=a+b) (hv : (z.norm:ZMod m)=a*b) :
    (traceNormCofactor u n z:ZMod m)=geom (u:ZMod m) a n*geom (u:ZMod m) b n := by
  have repr (k : ℕ) : ∃ A B : ℤ, geom (u:E) z k=(A:E)+(B:E)*z ∧
      geom (u:ZMod m) a k=(A:ZMod m)+(B:ZMod m)*a ∧
      geom (u:ZMod m) b k=(A:ZMod m)+(B:ZMod m)*b := by
    induction k with
    | zero => exact ⟨0,0,by simp [geom],by simp [geom],by simp [geom]⟩
    | succ k ih =>
      obtain ⟨A,B,hz,ha,hb⟩ := ih
      refine ⟨(u:ℤ)^k-z.norm*B,A+tr z*B,?_,?_,?_⟩
      · rw [geom_succ,hz]
        push_cast
        linear_combination (B:E)*char_identity z
      · rw [geom_succ,ha]
        push_cast
        rw [ht,hv]
        ring
      · rw [geom_succ,hb]
        push_cast
        rw [ht,hv]
        ring
  obtain ⟨A,B,hz,ha,hb⟩ := repr n
  change ((geom (u:E) z n).norm:ZMod m)=_
  rw [hz,norm_affine,ha,hb]
  push_cast
  rw [ht,hv]
  ring

/-- At a matching odd exponent prime, the divided-difference norm has
first digit p*u^(2p-2) modulo p squared. -/
theorem trace_norm_exceptional_residue {u v p : ℕ} (z : E) (pp : p.Prime) (od : Odd p)
    (norm : z.norm=(v:ℤ)) (pv : p∣v) (tu : (p:ℤ)∣(u:ℤ)-tr z) (pu : ¬p∣u) :
    traceNormCofactor u p z ≡ (p:ℤ)*((u:ℤ)^(p-1))^2 [ZMOD (p:ℤ)^2] := by
  obtain ⟨w,hw⟩ : (p:ℤ)∣(v:ℤ) := by exact_mod_cast pv
  obtain ⟨h,hh⟩ := tu
  obtain ⟨i,j,bez⟩ := ((pp.coprime_iff_not_dvd.mpr pu).symm.cast (R:=ℤ))
  let b : ℤ := p*(w*i)
  let a : ℤ := tr z-b
  have sa : a+b=tr z := by dsimp only [a]; ring
  have prod : (p:ℤ)^2∣a*b-z.norm := by
    refine ⟨-w*j-h*(w*i)-(w*i)^2,?_⟩
    dsimp only [a,b]
    rw [norm,hw]
    linear_combination (p:ℤ)*w*bez - (p:ℤ)*(w*i)*hh
  have ht : (tr z:ZMod (p^2))=(a:ZMod (p^2))+b := by
    rw [←sa,Int.cast_add]
  have hv : (z.norm:ZMod (p^2))=(a:ZMod (p^2))*b := by
    have pd : ((p^2:ℕ):ℤ)∣a*b-z.norm := by exact_mod_cast prod
    have k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr pd
    push_cast at k
    exact (sub_eq_zero.mp k).symm
  have split := cofactor_split_mod (u:=u) (n:=p) z (a:ZMod (p^2)) (b:ZMod (p^2)) ht hv
  have near : a=(u:ℤ)+(p:ℤ)*(-h-w*i) := by dsimp only [a,b]; linear_combination -hh
  have first : (p:ℤ)^2∣geom (u:ℤ) a p-(p:ℤ)*(u:ℤ)^(p-1) := by
    dsimp only [geom]
    rw [geom_sum₂_comm,near]
    exact odd_sq_dvd_geom_sum₂_sub (u:ℤ) (-h-w*i) od
  obtain ⟨g,hg⟩ := first
  have second : geom (u:ℤ) b p=(u:ℤ)^(p-1)+(p:ℤ)*(w*i*geom (u:ℤ) b (p-1)) := by
    nth_rw 1 [show p=(p-1)+1 by have := pp.pos; omega]
    rw [geom_succ]
    dsimp only [b]
    ring
  let c := w*i*geom (u:ℤ) b (p-1)
  change geom (u:ℤ) b p=(u:ℤ)^(p-1)+(p:ℤ)*c at second
  have full : (p:ℤ)^2 ∣ geom (u:ℤ) a p*geom (u:ℤ) b p-(p:ℤ)*((u:ℤ)^(p-1))^2 := by
    refine ⟨(u:ℤ)^(p-1)*c+g*(u:ℤ)^(p-1)+(p:ℤ)*g*c,?_⟩
    rw [second]
    linear_combination ((u:ℤ)^(p-1)+(p:ℤ)*c)*hg
  rw [← Int.natCast_pow]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  have fm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (show ((p^2:ℕ):ℤ) ∣ geom (u:ℤ) a p*geom (u:ℤ) b p-(p:ℤ)*((u:ℤ)^(p-1))^2
      by simpa only [Nat.cast_pow] using full)
  rw [Int.cast_sub,Int.cast_mul,geom_mod,geom_mod] at fm
  rw [split]
  simpa only [Int.cast_natCast] using sub_eq_zero.mp fm

/-- The exponent prime occurs exactly once in the divided-difference
norm at a matching odd prime. -/
theorem trace_norm_exceptional_cofactor_order {u v p : ℕ} (z : E) (pp : p.Prime) (od : Odd p)
    (norm : z.norm=(v:ℤ)) (pv : p∣v) (tu : (p:ℤ)∣(u:ℤ)-tr z) (pu : ¬p∣u) :
    (traceNormCofactor u p z).natAbs.factorization p=1 := by
  have r := trace_norm_exceptional_residue z pp od norm pv tu pu
  have pn : (p:ℤ)≠0 := by exact_mod_cast pp.ne_zero
  have div : (p:ℤ)∣traceNormCofactor u p z := (r.of_dvd (dvd_pow_self _ (by decide : 2≠0))).dvd_iff.mpr
    (dvd_mul_right _ _)
  have no : ¬ (p:ℤ)^2∣traceNormCofactor u p z := by
    intro h
    have s := r.dvd_iff.mp h
    rw [pow_two (p:ℤ)] at s
    have bad := (mul_dvd_mul_iff_left pn).mp s
    have prime := Nat.prime_iff_prime_int.mp pp
    exact pu (by exact_mod_cast prime.dvd_of_dvd_pow (prime.dvd_of_dvd_pow bad))
  have nz : (traceNormCofactor u p z).natAbs≠0 := by
    intro h
    exact no ((Int.natAbs_eq_zero.mp h) ▸ dvd_zero _)
  have lo := pp.factorization_pos_of_dvd nz (by simpa using Int.natAbs_dvd_natAbs.mpr div)
  have hi : ¬2≤(traceNormCofactor u p z).natAbs.factorization p := by
    intro hs
    have h := (pp.pow_dvd_iff_le_factorization nz).mpr hs
    exact no (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  omega

/-- At the exponent prime the initial norm factor receives p times the
valuation of v, less exactly one. The trace condition forces the
matching residue whenever p divides v and p does not divide u. -/
theorem trace_norm_exceptional_factor_order {u v p : ℕ} (z : E) (pp : p.Prime) (od : Odd p)
    (vp : 0<v) (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p)
    (pv : p∣v) (pu : ¬p∣u) :
    ((u:ℤ)^2-tr z*u+v).natAbs.factorization p+1=p*v.factorization p := by
  let : Fact p.Prime := ⟨pp⟩
  have vt := trace_mod_norm z pp.pos
  rw [norm,trp] at vt
  have d : (p:ℤ) ∣ (u:ℤ)^p-(tr z)^p := (show (p:ℤ)∣(v:ℤ) by exact_mod_cast pv).trans vt
  have dm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  push_cast at dm
  rw [ZMod.pow_card,ZMod.pow_card] at dm
  have tu : (p:ℤ) ∣ (u:ℤ)-tr z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by simpa only [Int.cast_sub,Int.cast_natCast] using dm)
  have ord := trace_norm_exceptional_cofactor_order z pp od norm pv tu pu
  have e := congrArg Int.natAbs (trace_norm_factorization z norm trp)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have ns := mul_ne_zero_iff.mp (e ▸ pow_ne_zero p vp.ne')
  have h := congrArg (fun a : ℕ => a.factorization p) e
  simpa only [Nat.factorization_mul ns.1 ns.2,Finsupp.add_apply,ord,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul] using h

/-- The norm of u-z is an exact pth power off p. On the exceptional
branch it is p^(p-1) times an exact pth power. -/
theorem trace_norm_power_split {u v p : ℕ} (z : E) (pp : p.Prime) (od : Odd p)
    (vp : 0<v) (co : u.Coprime v) (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) :
    (¬p∣v → ∃ d : ℕ, (u:ℤ)^2-tr z*u+v=(d:ℤ)^p) ∧
    (p∣v → ∃ d : ℕ, (u:ℤ)^2-tr z*u+v=(p:ℤ)^(p-1)*(d:ℤ)^p) := by
  let F : ℤ := (u:ℤ)^2-tr z*u+v
  let N := F.natAbs
  have nonneg : 0≤F := by
    have bound := trace_norm_bound z
    rw [norm] at bound
    dsimp [F]
    nlinarith only [bound,sq_nonneg (2*(u:ℤ)-tr z)]
  have nf : (N:ℤ)=F := Int.natAbs_of_nonneg nonneg
  have e := congrArg Int.natAbs (trace_norm_factorization z norm trp)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  change N*(traceNormCofactor u p z).natAbs=v^p at e
  have nz := (mul_ne_zero_iff.mp (e ▸ pow_ne_zero p vp.ne')).1
  have sv {s : ℕ} (sp : s.Prime) (sd : s∣N) : s∣v :=
    sp.dvd_of_dvd_pow (e ▸ dvd_mul_of_dvd_left sd _ : s∣v^p)
  have only {s : ℕ} (sp : s.Prime) (sd : s∣N) (ne : s≠p) : p∣N.factorization s := by
    have hit := sv sp sd
    have no : ¬s∣u := fun h => (Nat.not_coprime_of_dvd_of_dvd sp.one_lt h hit) co
    have ds : (s:ℤ)∣F := Int.natAbs_dvd_natAbs.mp (by simpa using sd)
    have dv : (s:ℤ)∣(v:ℤ) := by exact_mod_cast hit
    have pr : (s:ℤ)∣(u:ℤ)*((u:ℤ)-tr z) := by
      rw [show (u:ℤ)*((u:ℤ)-tr z)=F-v by dsimp [F]; ring]
      exact dvd_sub ds dv
    have matchZ := ((Nat.prime_iff_prime_int.mp sp).dvd_mul.mp pr).resolve_left
      (show ¬(s:ℤ)∣(u:ℤ) by exact_mod_cast no)
    exact ⟨v.factorization s,trace_norm_matching_prime_order z pp.pos vp norm trp sp hit
      matchZ no (fun st => ne ((Nat.prime_dvd_prime_iff_eq sp pp).mp st))⟩
  constructor
  · intro nv
    obtain ⟨d,hd⟩ := (power_iff_factorization (Nat.pos_of_ne_zero nz) (r:=p)).mpr
      (fun s hs => only (Nat.prime_of_mem_primeFactors hs) (Nat.dvd_of_mem_primeFactors hs)
        (fun eq => nv (eq ▸ sv (Nat.prime_of_mem_primeFactors hs) (Nat.dvd_of_mem_primeFactors hs))))
    exact ⟨d,nf.symm.trans (by exact_mod_cast hd)⟩
  · intro pv
    have no : ¬p∣u := fun h => (Nat.not_coprime_of_dvd_of_dvd pp.one_lt h pv) co
    have ord := trace_norm_exceptional_factor_order z pp od vp norm trp pv no
    change N.factorization p+1=p*v.factorization p at ord
    have all (s : ℕ) (sm : s∈(p*N).primeFactors) : p ∣ (p*N).factorization s := by
      have sp := Nat.prime_of_mem_primeFactors sm
      have div := Nat.dvd_of_mem_primeFactors sm
      rw [Nat.factorization_mul pp.ne_zero nz,Finsupp.add_apply]
      by_cases eq : s=p
      · subst s
        rw [pp.factorization_self,add_comm,ord]
        exact dvd_mul_right _ _
      · have nd : ¬s∣p := fun h => eq ((Nat.prime_dvd_prime_iff_eq sp pp).mp h)
        rw [Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
        exact only sp ((sp.dvd_mul.mp div).resolve_left nd) eq
    obtain ⟨D,hD⟩ := (power_iff_factorization (Nat.mul_pos pp.pos (Nat.pos_of_ne_zero nz))).mpr all
    have pd : p∣D := pp.dvd_of_dvd_pow (hD ▸ dvd_mul_right _ _ : p∣D^p)
    obtain ⟨d,dd⟩ := pd
    have nn : N=p^(p-1)*d^p := by
      apply Nat.eq_of_mul_eq_mul_left pp.pos
      rw [hD,dd,mul_pow,←mul_assoc,←pow_succ',Nat.sub_add_cancel pp.one_le]
    exact ⟨d,nf.symm.trans (by exact_mod_cast nn)⟩

end BealLayers.LocalGlobal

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

/-- Away from the exponent prime, the Eisenstein integer u-z itself
is an exact pth power. Its trace and norm are coprime, which permits
removal of the unit ambiguity in the Eisenstein factorization. -/
theorem trace_norm_eisenstein_root {u v p : ℕ} (z : E) (pp : p.Prime) (pg : 5≤p)
    (vp : 0<v) (co : u.Coprime v) (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p)
    (nv : ¬p∣v) :
    ∃ (w : E) (d : ℕ), w^p=(u:E)-z ∧ 0<d ∧ w.norm=(d:ℤ) ∧
      (u:ℤ)^2-tr z*u+v=(d:ℤ)^p := by
  let A := (u:E)-z
  have od := pp.odd_of_ne_two (by omega)
  have nf : A.norm=(u:ℤ)^2-tr z*u+v := by
    simp only [A,eis_norm,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,tr,zero_sub]
    rw [←norm,eis_norm]
    ring
  have trA : tr A=2*(u:ℤ)-tr z := by
    simp only [A,tr,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,zero_sub]
    ring
  obtain ⟨d,hd⟩ := (trace_norm_power_split z pp od vp co norm trp).1 nv
  have f := trace_norm_factorization z norm trp
  rw [←nf] at f
  have dn : d≠0 := by
    rintro rfl
    rw [nf,hd,Nat.cast_zero,zero_pow pp.ne_zero,zero_mul] at f
    exact (pow_ne_zero _ (by exact_mod_cast vp.ne' : (v:ℤ)≠0)) f.symm
  have cn : (tr A).natAbs.Coprime A.norm.natAbs := by
    by_contra no
    obtain ⟨s,sp,st,sf⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have en := congrArg Int.natAbs f
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at en
    have sv := sp.dvd_of_dvd_pow (en ▸ dvd_mul_of_dvd_left sf _ : s∣v^p)
    have su : ¬(s:ℤ)∣(u:ℤ) := by
      intro h
      exact (Nat.not_coprime_of_dvd_of_dvd sp.one_lt (by exact_mod_cast h) sv) co
    have fis : (s:ℤ)∣A.norm := Int.natAbs_dvd_natAbs.mp (by simpa using sf)
    have tis : (s:ℤ)∣tr A := Int.natAbs_dvd_natAbs.mp (by simpa using st)
    have vi : (s:ℤ)∣(v:ℤ) := by exact_mod_cast sv
    have pr : (s:ℤ)∣(u:ℤ)*((u:ℤ)-tr z) := by
      rw [show (u:ℤ)*((u:ℤ)-tr z)=A.norm-v by rw [nf]; ring]
      exact dvd_sub fis vi
    have sm := ((Nat.prime_iff_prime_int.mp sp).dvd_mul.mp pr).resolve_left su
    apply su
    rw [show (u:ℤ)=tr A-((u:ℤ)-tr z) by rw [trA]; ring]
    exact dvd_sub tis sm
  have inE := (Int.isCoprime_iff_nat_coprime.mpr cn).map (algebraMap ℤ E)
  rw [trace_in_ring,QuadraticAlgebra.algebraMap_norm_eq_mul_star] at inE
  have rel : IsRelPrime A (star A) := by
    intro g ga gb
    exact inE.isUnit_of_dvd' (dvd_add ga gb) (dvd_mul_of_dvd_left ga _)
  have fac : A*star A=(d:E)^p := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,nf,hd,map_pow,map_natCast]
  have nc : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro h
    rw [show 6=2*3 by decide] at h
    rcases pp.dvd_mul.mp h with e | e
    · have := Nat.le_of_dvd (by decide : 0<2) e; omega
    · have := Nat.le_of_dvd (by decide : 0<3) e; omega)
  obtain ⟨w,wp⟩ := eis_root_of_coprime_six nc rel fac
  have wh := congrArg QuadraticAlgebra.norm wp
  rw [map_pow,nf,hd] at wh
  exact ⟨w,d,wp,Nat.pos_of_ne_zero dn,od.pow_injective wh,hd⟩

/-- Every positive unramified cubic layer off the exponent prime has
a second Eisenstein power root. Its norm is strictly smaller than the
initial root's norm. -/
theorem signed_layer_second_eisenstein_root {x y : ℤ} {C p : ℕ} (L : SignedPowerLayer x y C p)
    (xp : 0<x) (yp : 0<y) (pp : p.Prime) (pg : 5≤p) (nv : ¬p∣L.v) :
    ∃ w : E, w^p=(L.u:E)-L.z ∧ 0<w.norm ∧ w.norm<L.z.norm ∧ (w^p).im= -L.z.im := by
  obtain ⟨w,d,wp,dp,wn,hF⟩ :=
    trace_norm_eisenstein_root L.z pp pg L.v_pos L.cop L.norm L.power_trace nv
  have ug := (positive_chamber L xp yp).1
  have arch := signed_power_size L.v_pos (by omega : 3≤p) L.linear L.quadratic
  have vg : 2<L.v := by nlinarith only [arch,ug]
  have archZ : (L.u:ℤ)^2 < 2*(L.v:ℤ) := by exact_mod_cast arch
  have tb := trace_norm_bound L.z
  rw [L.norm] at tb
  have less : (d:ℤ)^p < 6*(L.v:ℤ) := by
    nlinarith only [hF,archZ,tb,sq_nonneg (tr L.z+(L.u:ℤ))]
  have le : 6*L.v≤L.v^p := calc
    _ ≤ L.v^2*L.v := Nat.mul_le_mul_right L.v (by nlinarith only [vg])
    _ = L.v^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right L.v_pos (by omega)
  have dl : d<L.v := (Nat.pow_lt_pow_iff_left pp.ne_zero).mp
    ((by exact_mod_cast less : d^p<6*L.v).trans_le le)
  refine ⟨w,wp,wn ▸ (by exact_mod_cast dp),?_,?_⟩
  · rw [wn,L.norm]
    exact_mod_cast dl
  · rw [wp,QuadraticAlgebra.im_sub,QuadraticAlgebra.im_natCast,zero_sub]

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- Every prime of the first nontrivial norm factor divides the total norm
and matches the scalar and trace. In particular one matching prime exists. -/
theorem prime_on_trace_norm_factor {u v p : ℕ} (z : E) (co : u.Coprime v)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p)
    (big : 1 < (u:ℤ)^2-tr z*u+v) :
    ∃ s : ℕ, s.Prime ∧ s∣v ∧ (s:ℤ)∣(u:ℤ)-tr z ∧ (s:ℤ)∣(u:ℤ)^2-tr z*u+v := by
  let F : ℤ := (u:ℤ)^2-tr z*u+v
  have pos : (F.natAbs:ℤ)=F := Int.natAbs_of_nonneg (by dsimp [F]; omega)
  have large : 1 < F.natAbs := by
    have hi : (1:ℤ)<F.natAbs := by rw [pos]; exact big
    exact_mod_cast hi
  obtain ⟨s,sp,sd⟩ := Nat.exists_prime_and_dvd (by omega : F.natAbs≠1)
  have e := congrArg Int.natAbs (trace_norm_factorization z norm trp)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have sv := sp.dvd_of_dvd_pow (e ▸ dvd_mul_of_dvd_left sd _ : s∣v^p)
  have sf : (s:ℤ)∣F := Int.natAbs_dvd_natAbs.mp (by simpa using sd)
  have vi : (s:ℤ)∣(v:ℤ) := by exact_mod_cast sv
  have no : ¬(s:ℤ)∣(u:ℤ) := by
    intro su
    exact (Nat.not_coprime_of_dvd_of_dvd sp.one_lt (by exact_mod_cast su) sv) co
  have pr : (s:ℤ)∣(u:ℤ)*((u:ℤ)-tr z) := by
    rw [show (u:ℤ)*((u:ℤ)-tr z)=F-v by dsimp [F]; ring]
    exact dvd_sub sf vi
  exact ⟨s,sp,sv,((Nat.prime_iff_prime_int.mp sp).dvd_mul.mp pr).resolve_left no,sf⟩

/-- Under the full local norm estimate, a complementary prime power
cannot fit between 1 and 4v. -/
theorem trace_norm_not_prime_power {u v p q b : ℕ} (z : E) (co : u.Coprime v)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) (pg : 3≤p)
    (qq : q.Prime) (qp : ¬q∣p) (vpow : v=q^b)
    (big : 1<(u:ℤ)^2-tr z*u+v) (small : (u:ℤ)^2-tr z*u+v<4*v) : False := by
  obtain ⟨s,sp,sv,sm,-⟩ := prime_on_trace_norm_factor z co norm trp big
  have id := (Nat.prime_dvd_prime_iff_eq sp qq).mp (sp.dvd_of_dvd_pow (vpow ▸ sv))
  subst s
  have qu : ¬q∣u := fun d => (Nat.not_coprime_of_dvd_of_dvd qq.one_lt d sv) co
  have dv := trace_norm_full_prime_power z (by omega : 0<p) norm trp qq sv sm qu qp
    (vpow ▸ dvd_rfl : q^b∣v)
  have pi : (q:ℤ)^(p*b)=(v:ℤ)^p := by rw [vpow,Nat.cast_pow,←pow_mul,mul_comm p b]
  rw [pi] at dv
  have upper := Int.le_of_dvd (by omega : 0 < (u:ℤ)^2-tr z*u+v) dv
  have vg : 2≤v := qq.two_le.trans (Nat.le_of_dvd (vpow ▸ pow_pos qq.pos b) sv)
  have vgZ : (2:ℤ)≤v := by exact_mod_cast vg
  have growth : (v:ℤ)^3 ≤ (v:ℤ)^p := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0<v) pg
  nlinarith [mul_nonneg (by omega : (0:ℤ)≤v-2) (show (0:ℤ)≤v*((v:ℤ)+2) by positivity)]

private theorem signed_layer_unit_on_single_linear_prime {x y : ℤ} {C p ℓ t : ℕ}
    (L : SignedPowerLayer x y C p) (xp : 0<x) (yp : 0<y) (pp : p.Prime)
    (pg : 5≤p) (lp : ℓ.Prime) (lf : L.u^p=ℓ^t) : (tr L.z).natAbs=1 := by
  obtain ⟨ug,sm⟩ := positive_chamber L xp yp
  obtain ⟨s,sp,su,sn⟩ := primitive_linear_trace_prime pp pg ug sm L.cop L.norm L.power_trace
  have sl : s∣ℓ := sp.dvd_of_dvd_pow (lf ▸ dvd_pow su pp.ne_zero : s∣ℓ^t)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq sp lp).mp sl
  obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega : p≠2)
  obtain ⟨j,odd⟩ := odd_trace_factor L.z k
  rw [show 2*k+1=p by omega,L.power_trace] at odd
  have td : (tr L.z).natAbs ∣ s^t := by
    rw [←lf]
    simpa using Int.natAbs_dvd_natAbs.mpr (show tr L.z ∣ (L.u:ℤ)^p from ⟨_,odd⟩)
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow sp).mp td
  by_cases iz : i=0
  · simpa [iz] using hi
  · have dv : s∣(tr L.z).natAbs := hi ▸ dvd_pow_self s iz
    exact (sn (Int.natAbs_dvd_natAbs.mp (by simpa using dv))).elim

/-- A positive cubic layer with a single linear prime has two distinct
complementary norm primes. One matches the initial trace modulo that
prime and the other has a different residue. -/
theorem signed_single_linear_prime_two_norm_primes {x y : ℤ} {C p ℓ t : ℕ}
    (L : SignedPowerLayer x y C p) (xp : 0<x) (yp : 0<y) (pp : p.Prime)
    (pg : 5≤p) (lp : ℓ.Prime) (lf : L.u^p=ℓ^t) :
    ∃ s q : ℕ, s.Prime ∧ q.Prime ∧ s∣L.v ∧ q∣L.v ∧ s≠q ∧
      (s:ℤ)∣(L.u:ℤ)-tr L.z ∧ ¬(q:ℤ)∣(L.u:ℤ)-tr L.z := by
  obtain ⟨ug,-⟩ := positive_chamber L xp yp
  have arch := signed_power_size L.v_pos (by omega : 3≤p) L.linear L.quadratic
  have vg : 2<L.v := by nlinarith only [ug,arch]
  have trace := signed_layer_unit_on_single_linear_prime L xp yp pp pg lp lf
  have sgn : tr L.z=1 ∨ tr L.z= -1 := by
    generalize tr L.z=w at trace ⊢
    cases w <;> simp_all
  have ugZ : (2:ℤ)≤L.u := by exact_mod_cast ug
  have vgZ : (2:ℤ)<L.v := by exact_mod_cast vg
  have big : 1<(L.u:ℤ)^2-tr L.z*L.u+L.v := by
    rcases sgn with h|h <;> rw [h] <;> nlinarith
  obtain ⟨s,sp,sv,sm,-⟩ := prime_on_trace_norm_factor L.z L.cop L.norm L.power_trace big
  obtain ⟨q,qq,qv,qm,-⟩ := norm_prime_on_trace_all pp pg L.cop L.u_pos arch
    (by omega) L.no_three L.split L.norm L.power_trace
  exact ⟨s,q,sp,qq,sv,qv,fun e => qm (e ▸ sm),sm,qm⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private def eisensteinResidueThree : E →+* ZMod 3 where
  toFun z := (z.re:ZMod 3)+z.im
  map_zero' := by simp
  map_one' := by decide
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    have h : (3:ZMod 3)=0 := by decide
    linear_combination -((a.im:ZMod 3)*(b.im:ZMod 3))*h

private theorem trace_residue_three (z : E) : (tr z:ZMod 3)= -eisensteinResidueThree z := by
  change ((2*z.re-z.im:ℤ):ZMod 3)= -((z.re:ZMod 3)+z.im)
  push_cast
  have h : (3:ZMod 3)=0 := by decide
  linear_combination (z.re:ZMod 3)*h

/-- Odd powers preserve the trace modulo the ramified rational prime three. -/
theorem odd_power_trace_mod_three (z : E) {n : ℕ} (od : Odd n) :
    (tr (z^n):ZMod 3)=(tr z:ZMod 3) := by
  rw [trace_residue_three,trace_residue_three,map_pow]
  congr 1
  let v := eisensteinResidueThree z
  change v^n=v
  by_cases hz : v=0
  · simp [hz,zero_pow od.pos.ne']
  obtain ⟨k,hk⟩ := od
  have sq : v^2=1 := ZMod.pow_card_sub_one_eq_one hz
  rw [hk,pow_succ,pow_mul,sq,one_pow,one_mul]

private theorem prime_on_scalar_factor {u p ℓ t : ℕ} (pp : 0<p) (lp : ℓ.Prime)
    (single : u^p=ℓ^t) (a : ℤ) (big : 1<a) (ad : a∣(u:ℤ)) : (ℓ:ℤ)∣a := by
  have ab : (a.natAbs:ℤ)=a := Int.natAbs_of_nonneg (by omega)
  have ne : a.natAbs≠1 := by omega
  obtain ⟨s,ss,sd⟩ := Nat.exists_prime_and_dvd ne
  have su := sd.trans (by simpa using Int.natAbs_dvd_natAbs.mpr ad : a.natAbs∣u)
  have sl := ss.dvd_of_dvd_pow (single ▸ su.trans (dvd_pow_self u pp.ne') : s∣ℓ^t)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq ss lp).mp sl
  exact Int.natAbs_dvd_natAbs.mp (by simpa using sd)

/-- A neighbor 2u±1 of twice a prime power has no odd-prime-power
representation with base at least five. Both geometric factors would
have to contain the unique prime, while its order in the quotient is one. -/
theorem prime_power_neighbor_no_large_odd_root {u p ℓ t h x : ℕ} {e : ℤ}
    (pp : 0<p) (lp : ℓ.Prime) (single : u^p=ℓ^t) (hh : h.Prime) (hg : 3≤h)
    (xg : 5≤x) (sign : e=1 ∨ e= -1) :
    (x:ℤ)^h≠2*u+e := by
  intro eq
  have od := hh.odd_of_ne_two (by omega)
  have ep : e^h=e := by rcases sign with rfl|rfl <;> simp [od.neg_one_pow]
  have eb : -1≤e ∧ e≤1 := by omega
  have xi : (5:ℤ)≤x := by exact_mod_cast xg
  let S := ∑ i ∈ Finset.range h, (x:ℤ)^i*e^(h-1-i)
  have fact : S*((x:ℤ)-e)=2*u := by
    dsimp only [S]
    rw [geom_sum₂_mul,eq,ep]
    ring
  have nx : ¬(2:ℤ)∣(x:ℤ) := by
    intro d
    have dp := d.trans (dvd_pow_self (x:ℤ) hh.ne_zero)
    rw [eq] at dp
    omega
  obtain ⟨a,ha⟩ : (2:ℤ)∣(x:ℤ)-e := by omega
  have ag : 1<a := by omega
  have prod : a*S=(u:ℤ) := by rw [ha] at fact; linarith only [fact]
  have bound : (x:ℤ)^3≤(x:ℤ)^h := by exact_mod_cast Nat.pow_le_pow_right (by omega : 0<x) hg
  have gap : x+1<S := by
    by_contra! low
    have bad := mul_le_mul_of_nonneg_right low (by omega : (0:ℤ)≤x-e)
    have grow : (x:ℤ)^3>((x:ℤ)+1)^2+1 := by
      nlinarith only [mul_nonneg (by omega : (0:ℤ)≤x-5) (sq_nonneg (x:ℤ)),sq_nonneg ((x:ℤ)-1),xi]
    rcases sign with rfl|rfl <;> nlinarith only [eq,bound,bad,fact,grow]
  have la := prime_on_scalar_factor pp lp single a ag (prod ▸ dvd_mul_right a S)
  have ls := prime_on_scalar_factor pp lp single S (by omega) (prod ▸ dvd_mul_left S a)
  have ld : (ℓ:ℤ)∣(x:ℤ)-e := ha ▸ dvd_mul_of_dvd_right la 2
  have nxl : ¬(ℓ:ℤ)∣(x:ℤ) := by
    intro v
    have ed : (ℓ:ℤ)∣e := by simpa using dvd_sub v ld
    have one : (ℓ:ℤ)∣1 := sign.elim (fun e => e ▸ ed) (fun e => dvd_neg.mp (e ▸ ed))
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) one
    have := lp.two_le
    omega
  have lh : ℓ=h := by
    by_contra ne
    have nd : ¬ℓ∣h := fun d => ne ((Nat.prime_dvd_prime_iff_eq lp hh).mp d)
    exact (not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp lp) ld nxl (by exact_mod_cast nd)) ls
  subst h
  have val := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp lp) od ld nxl
  change emultiplicity (ℓ:ℤ) S=1 at val
  rw [←Nat.cast_one] at val
  have ns := (emultiplicity_eq_coe.mp val).2
  change ¬(ℓ:ℤ)^2∣S at ns
  obtain ⟨b,hb⟩ := ls
  have il := Int.le_of_dvd (by omega : 0<(x:ℤ)-e) ld
  have ll : (0:ℤ)<ℓ := by exact_mod_cast lp.pos
  have bg : 1<b := by
    by_contra! low
    have small := mul_le_mul_of_nonneg_left low ll.le
    rw [mul_one,←hb] at small
    omega
  have bu : b∣(u:ℤ) := prod ▸ dvd_mul_of_dvd_right (hb ▸ dvd_mul_left b (ℓ:ℤ)) a
  have lb := prime_on_scalar_factor pp lp single b bg bu
  apply ns
  rw [hb,pow_two]
  exact mul_dvd_mul_left _ lb

end BealLayers.LocalGlobal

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

/-
The FermatTriangle namespace below is adapted from yachi/lean-playground,
LeanPlayground/PerfectCuboid/FermatTriangle.lean, commit
fa9f1abf44db835b54667120a3c545a7eb2c30e7, licensed under Apache-2.0.
https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/FermatTriangle.lean
Changes: use the pinned Mathlib imports and retain only the descent and the
square-area theorem needed for the power-mark application. The new application
in BealLayers follows the excerpt.
-/

namespace FermatTriangle

/-- A Pythagorean triangle with integer legs `x, y`, hypotenuse `z` and area `s²`: so
`x² + y² = z²` and `x y / 2 = s²`. Fermat's theorem says there is none. -/
def IsSqAreaTriangle (x y z s : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < s ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y = 2 * s ^ 2

namespace IsSqAreaTriangle

variable {x y z s : ℤ}

theorem swap (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle y x z s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hy, hx, hs, by linear_combination h1, by linear_combination h2⟩

theorem abs_hyp (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle x y |z| s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hx, hy, hs, by rw [sq_abs]; exact h1, h2⟩

theorem hyp_pos (h : IsSqAreaTriangle x y z s) (hz : 0 ≤ z) : 0 < z := by
  obtain ⟨hx, hy, -, h1, -⟩ := h
  rcases hz.lt_or_eq with hz | rfl
  · exact hz
  · nlinarith

end IsSqAreaTriangle

/- ### Coprime factors of a square are squares -/

/-- If `a b = c²` with `a, b` coprime and `a > 0`, then `a` is the square of a positive integer. -/
theorem exists_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) : ∃ r : ℤ, 0 < r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime h heq
  · refine ⟨|r|, abs_pos.mpr ?_, by rw [sq_abs, hr]⟩
    rintro rfl
    simp at hr
    omega
  · nlinarith [sq_nonneg r]

/-- If `a b = c²` with `a, b` coprime and positive, then both are squares. -/
theorem exists_sq_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) (hb : 0 < b) : ∃ r t : ℤ, 0 < r ∧ 0 < t ∧ a = r ^ 2 ∧ b = t ^ 2 := by
  obtain ⟨r, hr, hr'⟩ := exists_sq_eq_of_isCoprime h heq ha
  obtain ⟨t, ht, ht'⟩ := exists_sq_eq_of_isCoprime h.symm (by rw [mul_comm]; exact heq) hb
  exact ⟨r, t, hr, ht, hr', ht'⟩

/- ### Coprimality of `m, n, m - n, m + n` -/

theorem isCoprime_left_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v, -v, by linear_combination huv⟩

theorem isCoprime_left_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u - v, v, by linear_combination huv⟩

theorem isCoprime_right_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v + u, u, by linear_combination huv⟩

theorem isCoprime_right_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v - u, u, by linear_combination huv⟩

/-- For coprime `m, n` of opposite parity, `m - n` and `m + n` are coprime. -/
theorem isCoprime_sub_add_of_odd {m n : ℤ} (h : IsCoprime m n) (hodd : Odd (m - n)) :
    IsCoprime (m - n) (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, hk⟩ := hodd
  exact ⟨1 - k * (u - v), -(k * (u + v)), by linear_combination (-2 * k) * huv + hk⟩

/-- Coprime `u + v` and `u - v` force coprime `u` and `v`. -/
theorem isCoprime_of_isCoprime_add_sub {u v : ℤ} (h : IsCoprime (u + v) (u - v)) :
    IsCoprime u v := by
  obtain ⟨α, β, hαβ⟩ := h
  exact ⟨α + β, α - β, by linear_combination hαβ⟩

/- ### The descent step -/

/-- One step of Fermat's descent, for a primitive triangle whose odd leg is `x`. -/
theorem descent_of_odd {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z)
    (hc : IsCoprime x y) (hx : x % 2 = 1) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  obtain ⟨hx0, hy0, hs0, h1, h2⟩ := h
  have hpt : PythagoreanTriple x y z := by unfold PythagoreanTriple; linear_combination h1
  obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
    hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hx hz
  have hm : 0 < m := by
    rcases hm0.lt_or_eq with hm | rfl
    · exact hm
    · simp at hy0
  have hn : 0 < n := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith
  have hnm : n < m := by
    by_contra hnm
    rw [not_lt] at hnm
    nlinarith
  have hcop : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have hodd : Odd (m - n) := by
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hprod : m * (n * ((m - n) * (m + n))) = s ^ 2 := by
    have : 2 * (m * (n * ((m - n) * (m + n)))) = 2 * s ^ 2 := by linear_combination h2
    exact mul_left_cancel₀ two_ne_zero this
  have hsub : 0 < m - n := by omega
  have hadd : 0 < m + n := by omega
  -- the four pairwise coprime factors are squares
  have hc1 : IsCoprime m (n * ((m - n) * (m + n))) :=
    hcop.mul_right ((isCoprime_left_sub hcop).mul_right (isCoprime_left_add hcop))
  obtain ⟨a, e, ha, -, ham, hen⟩ := exists_sq_sq_eq_of_isCoprime hc1 hprod hm (by positivity)
  have hc2 : IsCoprime n ((m - n) * (m + n)) :=
    (isCoprime_right_sub hcop).mul_right (isCoprime_right_add hcop)
  obtain ⟨b, f, hb, -, hbn, hf⟩ := exists_sq_sq_eq_of_isCoprime hc2 hen hn (by positivity)
  have hc3 : IsCoprime (m - n) (m + n) := isCoprime_sub_add_of_odd hcop hodd
  obtain ⟨d, c, hd, hc, hdmn, hcmn⟩ := exists_sq_sq_eq_of_isCoprime hc3 hf hsub hadd
  -- `c` and `d` have the same parity, so `u = (c + d)/2` and `v = (c - d)/2` are integers
  have hcd : Even (c + d) := by
    have h2m : Even (c ^ 2 + d ^ 2) := ⟨m, by linear_combination -hcmn - hdmn⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2m
    exact Int.even_add.mpr h2m
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, c = u + v := ⟨c - u, by ring⟩
  obtain rfl : d = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  -- the new triangle
  have hsq : u ^ 2 + v ^ 2 = a ^ 2 := by
    have : 2 * (u ^ 2 + v ^ 2) = 2 * a ^ 2 := by linear_combination -hcmn - hdmn + 2 * ham
    exact mul_left_cancel₀ two_ne_zero this
  have h2uv : 2 * (u * v) = b ^ 2 := by
    have : 2 * (2 * (u * v)) = 2 * b ^ 2 := by linear_combination hdmn - hcmn + 2 * hbn
    exact mul_left_cancel₀ two_ne_zero this
  have hbe : Even b := by
    rw [← Int.even_pow' two_ne_zero, ← h2uv]
    exact even_two_mul _
  obtain ⟨b', rfl⟩ := hbe
  have hb' : 0 < b' := by omega
  have huv : u * v = 2 * b' ^ 2 := by
    have : 2 * (u * v) = 2 * (2 * b' ^ 2) := by linear_combination h2uv
    exact mul_left_cancel₀ two_ne_zero this
  have hcop' : IsCoprime u v := by
    apply isCoprime_of_isCoprime_add_sub
    have := hc3.symm
    rw [hcmn, hdmn] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)
  have hlt : a < m ^ 2 + n ^ 2 := by
    have h1 : a ≤ a ^ 2 := by rw [sq]; exact le_mul_of_one_le_left ha.le (by omega)
    have h2 : m ≤ m ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hm.le (by omega)
    have h3 : 1 ≤ n ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    linarith
  exact ⟨u, v, a, b', ⟨hu0, hv, hb', hsq, huv⟩, ha, hcop', hlt⟩

/-- One step of Fermat's descent: a primitive triangle with square area and hypotenuse `z`
gives one with hypotenuse `z' < z`. -/
theorem descent {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z) (hc : IsCoprime x y) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · rcases Int.emod_two_eq_zero_or_one y with hy | hy
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx) (Int.dvd_of_emod_eq_zero hy)
      rw [Int.isUnit_iff] at this
      omega
    · exact descent_of_odd h.swap hz hc.symm hy
  · exact descent_of_odd h hz hc hx

/-- No primitive triangle with square area: the descent cannot go on forever. -/
theorem not_isSqAreaTriangle_of_isCoprime :
    ∀ (k : ℕ) {x y z s : ℤ}, 0 < z → z ≤ k → IsSqAreaTriangle x y z s → IsCoprime x y → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y z s hz hzk h hc
    obtain ⟨x', y', z', s', h', hz', hc', hlt⟩ := descent h hz hc
    refine ih z'.toNat ?_ hz' (Int.self_le_toNat z') h' hc'
    omega

/- ### Removing a common factor -/

/-- Dividing a triangle with square area by `gcd (x, y)` gives a primitive one. -/
theorem IsSqAreaTriangle.exists_isCoprime {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ IsCoprime x' y' := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := by
    by_contra hx'
    rw [not_lt] at hx'
    nlinarith
  have hy' : 0 < y' := by
    by_contra hy'
    rw [not_lt] at hy'
    nlinarith
  -- `g ∣ z`
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -h1⟩
  have h1' : x' ^ 2 + y' ^ 2 = z' ^ 2 := by
    have : (g : ℤ) ^ 2 * (x' ^ 2 + y' ^ 2) = (g : ℤ) ^ 2 * z' ^ 2 := by linear_combination h1
    exact mul_left_cancel₀ hg2 this
  -- `g ∣ s`, in two steps: `g ∣ 2 s`, and the quotient is even
  obtain ⟨t, ht⟩ : (g : ℤ) ∣ 2 * s := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨2 * (x' * y'), by linear_combination -2 * h2⟩
  have ht2 : t ^ 2 = 2 * (x' * y') := by
    have : (g : ℤ) ^ 2 * t ^ 2 = (g : ℤ) ^ 2 * (2 * (x' * y')) := by
      linear_combination -(2 * s + g * t) * ht - 2 * h2
    exact mul_left_cancel₀ hg2 this
  have hte : Even t := by
    rw [← Int.even_pow' two_ne_zero, ht2]
    exact even_two_mul _
  obtain ⟨t', rfl⟩ := hte
  have hs' : s = g * t' := by
    have : 2 * s = 2 * (g * t') := by linear_combination ht
    exact mul_left_cancel₀ two_ne_zero this
  have hxy : x' * y' = 2 * t' ^ 2 := by
    have : 2 * (x' * y') = 2 * (2 * t' ^ 2) := by linear_combination -ht2
    exact mul_left_cancel₀ two_ne_zero this
  have ht' : 0 < t' := by
    by_contra ht'
    rw [not_lt] at ht'
    nlinarith
  exact ⟨x', y', z', t', ⟨hx', hy', ht', h1', hxy⟩, Int.isCoprime_iff_gcd_eq_one.mpr hcop⟩

/- ### Fermat's theorem -/

/-- **Fermat's right triangle theorem.** No Pythagorean triangle with integer sides has an area
that is a perfect square. -/
theorem not_isSqAreaTriangle (x y z s : ℤ) : ¬ IsSqAreaTriangle x y z s := by
  intro h
  obtain ⟨x', y', z', s', h', hc⟩ := h.exists_isCoprime
  have h'' := h'.abs_hyp
  exact not_isSqAreaTriangle_of_isCoprime |z'|.toNat (h''.hyp_pos (abs_nonneg _))
    (Int.self_le_toNat _) h'' hc

/-- The area `m n (m² − n²)` of the Pythagorean triangle `(m² − n², 2mn, m² + n²)` is never a
square. This is the form used in the fiber-by-fiber attacks on the perfect cuboid problem. -/
theorem not_isSquare_mul_mul_sq_sub_sq {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    ¬ IsSquare (m * n * (m ^ 2 - n ^ 2)) := by
  rintro ⟨s, hs⟩
  have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
  have hlt : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hnm two_ne_zero
  apply not_isSqAreaTriangle ((m : ℤ) ^ 2 - n ^ 2) (2 * m * n) (m ^ 2 + n ^ 2) s
  have hs' : (m : ℤ) * n * (m ^ 2 - n ^ 2) = s * s := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub hle]
    exact_mod_cast hs
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hn.trans hnm
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hsub : (0 : ℤ) < m ^ 2 - n ^ 2 := by
    have : (n : ℤ) ^ 2 < m ^ 2 := by exact_mod_cast hlt
    linarith
  have hs0 : (0 : ℤ) < s := by
    have : (0 : ℤ) < m * n * (m ^ 2 - n ^ 2) := mul_pos (mul_pos hm0 hn0) hsub
    rw [hs'] at this
    nlinarith
  exact ⟨hsub, mul_pos (mul_pos two_pos hm0) hn0, hs0, by ring, by linear_combination 2 * hs'⟩

end FermatTriangle

/- The following excerpt of Genocchi.lean and the definition from CongruentNumber.lean
are adapted from yachi/lean-playground, commit fa9f1abf44db835b54667120a3c545a7eb2c30e7,
under Apache-2.0. Only the part required for the noncongruence of 3 is included.
https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/Genocchi.lean
-/

namespace PerfectCuboid.CongruentRank
def IsCongruent (N : ℚ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * N
end PerfectCuboid.CongruentRank

namespace FermatTriangle

/- ### Splitting `p w²` among coprime factors -/

/-- If `a b = p w²` with `a, b` coprime and positive and `p > 0` prime, then one of `a, b` is
`p` times a square and the other is a square. -/
theorem sq_split {p a b w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hab : IsCoprime a b) (ha : 0 < a)
    (hb : 0 < b) (h : a * b = p * w ^ 2) :
    (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = p * A ^ 2 ∧ b = B ^ 2) ∨
      (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = A ^ 2 ∧ b = p * B ^ 2) := by
  rcases hp.dvd_or_dvd (⟨w ^ 2, h⟩ : p ∣ a * b) with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · have ha' : 0 < a' := pos_of_mul_pos_right ha hp0.le
    have h' : a' * b = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_left_right) h' ha' hb
    exact Or.inl ⟨A, B, hA, hB, rfl, rfl⟩
  · have hb' : 0 < b' := pos_of_mul_pos_right hb hp0.le
    have h' : a * b' = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_right_right) h' ha hb'
    exact Or.inr ⟨A, B, hA, hB, rfl, rfl⟩

/-- Four pairwise coprime positive factors with product `p w²`: `p` divides exactly one of them,
that one is `p` times a square, and the other three are squares. -/
theorem four_factor {p F₁ F₂ F₃ F₄ w : ℤ} (hp : Prime p) (hp0 : 0 < p)
    (h12 : IsCoprime F₁ F₂) (h13 : IsCoprime F₁ F₃) (h14 : IsCoprime F₁ F₄)
    (h23 : IsCoprime F₂ F₃) (h24 : IsCoprime F₂ F₄) (h34 : IsCoprime F₃ F₄)
    (h1 : 0 < F₁) (h2 : 0 < F₂) (h3 : 0 < F₃) (h4 : 0 < F₄)
    (h : F₁ * F₂ * F₃ * F₄ = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((F₁ = p * A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = p * B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = p * C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = p * D ^ 2)) := by
  have hc1 : IsCoprime F₁ (F₂ * (F₃ * F₄)) := h12.mul_right (h13.mul_right h14)
  have hc2 : IsCoprime F₂ (F₃ * F₄) := h23.mul_right h24
  rcases sq_split hp hp0 hc1 h1 (by positivity)
      (by rw [← h]; ring : F₁ * (F₂ * (F₃ * F₄)) = p * w ^ 2) with
    ⟨A, R, hA, -, rfl, hR⟩ | ⟨A, R, hA, -, rfl, hR⟩
  · -- `p ∣ F₁`: the rest is a square
    obtain ⟨B, S, hB, -, rfl, hS⟩ :=
      exists_sq_sq_eq_of_isCoprime hc2 hR h2 (by positivity)
    obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
    exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · rcases sq_split hp hp0 hc2 h2 (by positivity) hR with
      ⟨B, S, hB, -, rfl, hS⟩ | ⟨B, S, hB, -, rfl, hS⟩
    · obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
      exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    · rcases sq_split hp hp0 h34 h3 h4 hS with
        ⟨C, D, hC, hD, rfl, rfl⟩ | ⟨C, D, hC, hD, rfl, rfl⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩

/- ### Non-squares modulo `p` -/

/-- If `c` is not a square mod `p` and `p ∣ x² − c y²`, then `p` divides `x` and `y`. -/
theorem dvd_of_dvd_sq_sub_mul_sq {p : ℕ} [Fact p.Prime] {c x y : ℤ}
    (hc : ¬ IsSquare (c : ZMod p)) (h : (p : ℤ) ∣ x ^ 2 - c * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hy : (p : ℤ) ∣ y := by
    by_contra hy
    have hy0 : (y : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : ((x ^ 2 - c * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at h0
    apply hc
    refine ⟨(x : ZMod p) / y, ?_⟩
    field_simp
    linear_combination -h0
  refine ⟨hpr.dvd_of_dvd_pow (n := 2) ?_, hy⟩
  obtain ⟨k, hk⟩ := hy
  obtain ⟨l, hl⟩ := h
  exact ⟨l + c * p * k ^ 2, by rw [hk] at hl; linear_combination hl⟩

/- ### Triangles and the parameters `r, s` -/

/-- A primitive right triangle `(u, v, A)` is `(r² − s², 2rs, r² + s²)` up to order: so
`u v = 2 r s (r − s)(r + s)` and `A = r² + s²`, with `r > s > 0` coprime of opposite parity. -/
theorem exists_rs {u v A : ℤ} (hu : 0 < u) (hv : 0 < v) (hA : 0 < A) (h : u ^ 2 + v ^ 2 = A ^ 2)
    (hc : IsCoprime u v) :
    ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
  -- the case of an odd first leg
  have key : ∀ {u v : ℤ}, 0 < u → 0 < v → u ^ 2 + v ^ 2 = A ^ 2 → IsCoprime u v → u % 2 = 1 →
      ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
        u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
    intro u v hu hv h hc hodd
    have hpt : PythagoreanTriple u v A := by unfold PythagoreanTriple; linear_combination h
    obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
      hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hodd hA
    have hm : 0 < m := by
      rcases hm0.lt_or_eq with hm | rfl
      · exact hm
      · simp at hv
    have hn : 0 < n := by
      by_contra hn
      rw [not_lt] at hn
      nlinarith
    have hnm : n < m := by
      by_contra hnm
      rw [not_lt] at hnm
      nlinarith
    refine ⟨m, n, hn, hnm, Int.isCoprime_iff_gcd_eq_one.mpr hmn, ?_, by ring, rfl⟩
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rcases Int.emod_two_eq_zero_or_one u with hu2 | hu2
  · rcases Int.emod_two_eq_zero_or_one v with hv2 | hv2
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hu2) (Int.dvd_of_emod_eq_zero hv2)
      rw [Int.isUnit_iff] at this
      omega
    · obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ :=
        key hv hu (by linear_combination h) hc.symm hv2
      exact ⟨r, s, h1, h2, h3, h4, by rw [mul_comm]; exact h5, h6⟩
  · exact key hu hv h hc hu2

/-- Fermat's halving step. If `r = A²`, `r − s = C²` and `r + s = D²` are coprime squares, then
`u = (D + C)/2` and `v = (D − C)/2` form a primitive triangle with hypotenuse `A` and
`2 u v = s`. -/
theorem exists_half {r s A C D : ℤ} (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hr : r = A ^ 2)
    (h3 : r - s = C ^ 2) (h4 : r + s = D ^ 2) (hcop : IsCoprime (r - s) (r + s)) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u ^ 2 + v ^ 2 = A ^ 2 ∧ 2 * (u * v) = s ∧ IsCoprime u v := by
  have hcd : Even (C + D) := by
    have h2 : Even (C ^ 2 + D ^ 2) := ⟨r, by linear_combination -h3 - h4⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2
    exact Int.even_add.mpr h2
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, D = u + v := ⟨D - u, by ring⟩
  obtain rfl : C = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  refine ⟨u, v, hu0, hv, ?_, ?_, ?_⟩
  · have : 2 * (u ^ 2 + v ^ 2) = 2 * A ^ 2 := by linear_combination -h3 - h4 + 2 * hr
    exact mul_left_cancel₀ two_ne_zero this
  · have : 2 * (2 * (u * v)) = 2 * s := by linear_combination h3 - h4
    exact mul_left_cancel₀ two_ne_zero this
  · apply isCoprime_of_isCoprime_add_sub
    have := hcop.symm
    rw [h3, h4] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)

/-- The four factors `r, s, r − s, r + s` are pairwise coprime and positive. -/
theorem four_factor_rs {p r s w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hs : 0 < s) (hsr : s < r)
    (hc : IsCoprime r s) (hodd : Odd (r - s)) (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((r = p * A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = p * B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = p * C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = p * D ^ 2)) :=
  four_factor hp hp0 hc (isCoprime_left_sub hc) (isCoprime_left_add hc) (isCoprime_right_sub hc)
    (isCoprime_right_add hc) (isCoprime_sub_add_of_odd hc hodd) (by omega) hs (by omega)
    (by omega) h

/- ### The descent for `p ≡ 3 (mod 8)` -/

/-- **Genocchi's descent step for `p ≡ 3 (mod 8)`.** If `r s (r − s)(r + s) = p w²`, then the
same holds for a smaller `r`. Of the four places for `p`, three die modulo `p` and the fourth is
Fermat's halving step. -/
theorem descent_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ} (hs : 0 < s)
    (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = p * w' ^ 2 ∧ r' < r := by
  have := Fact.mk hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hcop : ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun ⟨h1, h2⟩ ↦
    hP.not_isUnit (hc.isUnit_of_dvd' h1 h2)
  have hn1 : ¬ IsSquare (((-1 : ℤ)) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hn2 : ¬ IsSquare (((2 : ℤ)) : ZMod p) := by
    rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := four_factor_rs hP hP0 hs hsr hc hodd h
  rcases H with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · -- `r = p A²`: `C² + D² = 2 p A²`, and `−1` is not a square mod `p`
    exfalso
    obtain ⟨-, k, hk⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨2 * A ^ 2, by linear_combination -h3 - h4 + 2 * h1⟩ : (p : ℤ) ∣ C ^ 2 - -1 * D ^ 2)
    exact hcop ⟨⟨A ^ 2, h1⟩, ⟨p * k ^ 2 - A ^ 2, by linear_combination h4 - h1 + (D + p * k) * hk⟩⟩
  · -- `s = p B²`: Fermat's halving step
    obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ :=
      exists_half hC hD hs h1 h3 h4 (isCoprime_sub_add_of_odd hc hodd)
    obtain ⟨r', s', hs', hsr', hc', hodd', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv
    -- `p B² = 2 u v` is even, so `B` is even
    have hBe : Even B := by
      have : Even ((p : ℤ) * B ^ 2) := ⟨u * v, by linear_combination -h2 - h2uv⟩
      rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
      refine this.resolve_left fun hpe ↦ ?_
      have : (p : ℤ) % 2 = 0 := Int.even_iff.mp hpe
      omega
    obtain ⟨B', rfl⟩ := hBe
    refine ⟨r', s', B', hs', hsr', hc', hodd', ?_, ?_⟩
    · have : 4 * (r' * s' * (r' - s') * (r' + s')) = 4 * (p * B' ^ 2) := by
        linear_combination -2 * hprod + h2uv + h2
      exact mul_left_cancel₀ four_ne_zero this
    · have h1 : A ≤ A ^ 2 := by nlinarith
      nlinarith
  · -- `r − s = p C²`: `D² + p C² = 2 A²`, and `2` is not a square mod `p`
    exfalso
    obtain ⟨hD', hA'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2
      (⟨-C ^ 2, by linear_combination -h4 - h3 + 2 * h1⟩ : (p : ℤ) ∣ D ^ 2 - 2 * A ^ 2)
    have hr : (p : ℤ) ∣ r := h1 ▸ dvd_pow hA' two_ne_zero
    have hrs : (p : ℤ) ∣ r + s := h4 ▸ dvd_pow hD' two_ne_zero
    exact hcop ⟨hr, by simpa using dvd_sub hrs hr⟩
  · -- `r + s = p D²`: `A² + B² = p D²`, and `−1` is not a square mod `p`
    exfalso
    obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨D ^ 2, by linear_combination -h1 - h2 + h4⟩ : (p : ℤ) ∣ A ^ 2 - -1 * B ^ 2)
    exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, h2 ▸ dvd_pow hB' two_ne_zero⟩

/- ### The descent for `2p`, `p ≡ 5 (mod 8)` -/

/-- The square of an odd integer is `1` modulo `8`. -/
theorem sq_emod_eight_of_odd {X : ℤ} (h : Odd X) : X ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
  have : (2 * k + 1) ^ 2 = 8 * j + 1 := by linear_combination 4 * hj
  omega

/-- A square is `0` or `1` modulo `4`. -/
theorem sq_emod_four (X : ℤ) : X ^ 2 % 4 = 0 ∨ X ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd X with ⟨k, rfl⟩ | h
  · left
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · have := sq_emod_eight_of_odd h
    omega

/-- An odd number of the form `X²` or `p X²`, `p ≡ 5 (mod 8)`, is `1` modulo `4`. -/
theorem emod_four_of_odd {p Y X : ℤ} (hp : p % 8 = 5) (hY : Odd Y) (h : Y = X ^ 2 ∨ Y = p * X ^ 2) :
    Y % 4 = 1 := by
  have hX : Odd X := by
    rcases h with rfl | rfl
    · exact (Int.odd_pow' two_ne_zero).mp hY
    · exact (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp hY).2
  have hX2 := sq_emod_eight_of_odd hX
  rcases h with rfl | rfl
  · omega
  · have : p * X ^ 2 % 8 = 5 := by rw [Int.mul_emod, hp, hX2]; rfl
    omega

/-- **Genocchi's descent step for `2p`, `p ≡ 5 (mod 8)`.** If `r s (r − s)(r + s) = 2p w²`,
then the same holds for a smaller `r`. The even one of `r, s` must be `s` (modulo `4`); then of
the four places for `p`, one dies modulo `8`, two die modulo `p` (`2` and `−2` are not squares)
and the last is Fermat's halving step. -/
theorem descent_two_mul_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5) {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = 2 * p * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = 2 * p * w' ^ 2 ∧ r' < r := by
  have := Fact.mk hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hP8 : (p : ℤ) % 8 = 5 := by exact_mod_cast h8
  have hcop : ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun ⟨h1, h2⟩ ↦
    hP.not_isUnit (hc.isUnit_of_dvd' h1 h2)
  have hn2 : ¬ IsSquare (((2 : ℤ)) : ZMod p) := by
    rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have hn2' : ¬ IsSquare (((-2 : ℤ)) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_ofNat, ZMod.exists_sq_eq_neg_two_iff (by omega)]
    omega
  have hsub := isCoprime_sub_add_of_odd hc hodd
  have hodd' : Odd (r + s) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + s, by linear_combination hk⟩
  rcases Int.even_or_odd s with ⟨s₁, hs₁⟩ | hso
  · -- `s = 2 s₁`
    have hs₁0 : 0 < s₁ := by omega
    have hdvd : s₁ ∣ s := ⟨2, by rw [hs₁]; ring⟩
    have h' : r * s₁ * (r - s) * (r + s) = p * w ^ 2 := by
      have : 2 * (r * s₁ * (r - s) * (r + s)) = 2 * (p * w ^ 2) := by
        rw [hs₁] at h ⊢; linear_combination h
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := four_factor hP hP0
      (hc.of_isCoprime_of_dvd_right hdvd) (isCoprime_left_sub hc) (isCoprime_left_add hc)
      ((isCoprime_right_sub hc).of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_right_add hc).of_isCoprime_of_dvd_left hdvd)
      hsub (by omega) hs₁0 (by omega) (by omega) h'
    rcases H with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · -- `r = p A²`: modulo `8`, `r ≡ 1` but `p A² ≡ 5`
      exfalso
      have hC8 := sq_emod_eight_of_odd ((Int.odd_pow' two_ne_zero).mp (h3 ▸ hodd))
      have hD8 := sq_emod_eight_of_odd ((Int.odd_pow' two_ne_zero).mp (h4 ▸ hodd'))
      have hro : Odd r := by
        rw [Int.odd_iff]
        obtain ⟨k, hk⟩ := hodd
        omega
      have hA8 : (p : ℤ) * A ^ 2 % 8 = 5 := by
        have hAo : Odd A := (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp (h1 ▸ hro)).2
        rw [Int.mul_emod, hP8, sq_emod_eight_of_odd hAo]; rfl
      have hB4 := sq_emod_four B
      generalize C ^ 2 = c at *
      generalize D ^ 2 = d at *
      generalize B ^ 2 = b at *
      generalize (p : ℤ) * A ^ 2 = a at *
      omega
    · -- `s = 2 p B²`: Fermat's halving step
      obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ := exists_half hC hD hs h1 h3 h4 hsub
      obtain ⟨r', s', hs', hsr', hc', hodd'', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv
      have huv' : u * v = p * B ^ 2 := by
        have : 2 * (u * v) = 2 * (p * B ^ 2) := by linear_combination h2uv + hs₁ + 2 * h2
        exact mul_left_cancel₀ two_ne_zero this
      -- `p B² = u v` is even, so `B` is even
      have hBe : Even B := by
        have : Even ((p : ℤ) * B ^ 2) :=
          ⟨r' * s' * (r' - s') * (r' + s'), by linear_combination -huv' + hprod⟩
        rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
        refine this.resolve_left fun hpe ↦ ?_
        have : (p : ℤ) % 2 = 0 := Int.even_iff.mp hpe
        omega
      obtain ⟨B', rfl⟩ := hBe
      refine ⟨r', s', B', hs', hsr', hc', hodd'', ?_, ?_⟩
      · have : 2 * (r' * s' * (r' - s') * (r' + s')) = 2 * (2 * p * B' ^ 2) := by
          linear_combination -hprod + huv'
        exact mul_left_cancel₀ two_ne_zero this
      · have h1 : A ≤ A ^ 2 := by nlinarith
        nlinarith
    · -- `r − s = p C²`: `A² − 2 B² = p C²`, and `2` is not a square mod `p`
      exfalso
      obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2
        (⟨C ^ 2, by linear_combination -h1 + h3 + hs₁ + 2 * h2⟩ : (p : ℤ) ∣ A ^ 2 - 2 * B ^ 2)
      exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, by
        rw [hs₁, h2]; exact dvd_add (dvd_pow hB' two_ne_zero) (dvd_pow hB' two_ne_zero)⟩
    · -- `r + s = p D²`: `A² + 2 B² = p D²`, and `−2` is not a square mod `p`
      exfalso
      obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2'
        (⟨D ^ 2, by linear_combination -h1 + h4 - hs₁ - 2 * h2⟩ : (p : ℤ) ∣ A ^ 2 - -2 * B ^ 2)
      exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, by
        rw [hs₁, h2]; exact dvd_add (dvd_pow hB' two_ne_zero) (dvd_pow hB' two_ne_zero)⟩
  · -- `s` odd, so `r = 2 r₁`; but `r ± s ≡ 1 (mod 4)` forces `r` odd
    exfalso
    obtain ⟨r₁, hr₁⟩ : Even r := by
      rw [Int.even_iff]
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨j, hj⟩ := hso
      omega
    have hdvd : r₁ ∣ r := ⟨2, by rw [hr₁]; ring⟩
    have h' : r₁ * s * (r - s) * (r + s) = p * w ^ 2 := by
      have : 2 * (r₁ * s * (r - s) * (r + s)) = 2 * (p * w ^ 2) := by
        rw [hr₁] at h ⊢; linear_combination h
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨A, B, C, D, -, -, -, -, H⟩ := four_factor hP hP0
      (hc.of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_left_sub hc).of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_left_add hc).of_isCoprime_of_dvd_left hdvd)
      (isCoprime_right_sub hc) (isCoprime_right_add hc) hsub (by omega) hs (by omega) (by omega) h'
    have key : (r - s = C ^ 2 ∨ r - s = p * C ^ 2) → (r + s = D ^ 2 ∨ r + s = p * D ^ 2) →
        False := fun h3 h4 ↦ by
      have := emod_four_of_odd hP8 hodd h3
      have := emod_four_of_odd hP8 hodd' h4
      omega
    rcases H with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
    exacts [key (.inl h3) (.inl h4), key (.inl h3) (.inl h4), key (.inr h3) (.inl h4),
      key (.inl h3) (.inr h4)]

/- ### Infinite descent -/

/-- If every solution of `r s (r − s)(r + s) = m w²` gives one with a smaller `r`, there is none. -/
theorem ne_mul_sq_of_descent {m : ℤ}
    (step : ∀ {r s w : ℤ}, 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) = m * w ^ 2 →
      ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
        r' * s' * (r' - s') * (r' + s') = m * w' ^ 2 ∧ r' < r)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ m * w ^ 2 := by
  suffices ∀ k : ℕ, ∀ {r s w : ℤ}, r ≤ k → 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) ≠ m * w ^ 2 from
    this r.toNat (Int.self_le_toNat r) hs hsr hc hodd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r s w hrk hs hsr hc hodd h
    obtain ⟨r', s', w', hs', hsr', hc', hodd', h', hlt⟩ := step hs hsr hc hodd h
    exact ih r'.toNat (by omega) (Int.self_le_toNat r') hs' hsr' hc' hodd' h'

/- ### From rational triangles to `r, s` -/

/-- If `R g² = m D²` with `m` squarefree and `g ≠ 0`, then `R = m w²`. -/
theorem eq_mul_sq_of_squarefree {m R g D : ℤ} (hm : Squarefree m) (hg : g ≠ 0)
    (h : R * g ^ 2 = m * D ^ 2) : ∃ w : ℤ, R = m * w ^ 2 := by
  obtain ⟨k, g₁, D₁, hk, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left D hg)
  have hk2 : ((k : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hk.ne')
  have h' : R * g₁ ^ 2 = m * D₁ ^ 2 :=
    mul_right_cancel₀ hk2 (by linear_combination h)
  have hdvd : g₁ ^ 2 ∣ m * D₁ ^ 2 := ⟨R, by linear_combination -h'⟩
  have hg₁ : g₁ * g₁ ∣ m := by
    rw [← sq]
    exact ((Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow).dvd_of_dvd_mul_right hdvd
  rcases Int.isUnit_iff.mp (hm g₁ hg₁) with rfl | rfl <;>
    exact ⟨D₁, by linear_combination h'⟩

/-- A rational right triangle of squarefree area `m` gives coprime `r > s > 0` of opposite parity
with `r s (r − s)(r + s) = m w²`. -/
theorem exists_rs_of_isCongruent {m : ℕ} (hm : Squarefree m)
    (h : PerfectCuboid.CongruentRank.IsCongruent (m : ℚ)) :
    ∃ r s w : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      r * s * (r - s) * (r + s) = m * w ^ 2 := by
  obtain ⟨x, y, z, hx, hy, h1, h2⟩ := h
  -- clear denominators
  set D : ℤ := x.den * y.den * z.den with hD
  have hDq : (D : ℚ) = x.den * y.den * z.den := by simp [hD]
  have hD0 : (0 : ℚ) < D := by rw [hDq]; positivity
  have hX : (x.num : ℚ) * y.den * z.den = x * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hY : (y.num : ℚ) * x.den * z.den = y * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hZ : (z.num : ℚ) * x.den * y.den = z * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  set X : ℤ := x.num * y.den * z.den
  set Y : ℤ := y.num * x.den * z.den
  set Z : ℤ := z.num * x.den * y.den
  have hX0 : 0 < X := by
    have : (0 : ℚ) < X := by push_cast [X]; rw [hX]; positivity
    exact_mod_cast this
  have hY0 : 0 < Y := by
    have : (0 : ℚ) < Y := by push_cast [Y]; rw [hY]; positivity
    exact_mod_cast this
  have hXYZ : X ^ 2 + Y ^ 2 = Z ^ 2 := by
    have : (X : ℚ) ^ 2 + (Y : ℚ) ^ 2 = (Z : ℚ) ^ 2 := by
      push_cast [X, Y, Z]; rw [hX, hY, hZ]; linear_combination (D : ℚ) ^ 2 * h1
    exact_mod_cast this
  have hXY : X * Y = 2 * m * D ^ 2 := by
    have : (X : ℚ) * Y = 2 * m * (D : ℚ) ^ 2 := by
      push_cast [X, Y]; rw [hX, hY]; linear_combination (D : ℚ) ^ 2 * h2
    exact_mod_cast this
  clear_value X Y Z D
  -- divide by `g = gcd (X, Y)`
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left Y hX0.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := pos_of_mul_pos_left hX0 hg.le
  have hy' : 0 < y' := pos_of_mul_pos_left hY0 hg.le
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ Z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -hXYZ⟩
  have h1' : x' ^ 2 + y' ^ 2 = |z'| ^ 2 := by
    rw [sq_abs]
    exact mul_right_cancel₀ hg2 (by linear_combination hXYZ)
  have hz' : 0 < |z'| := by
    rcases (abs_nonneg z').lt_or_eq with h | h
    · exact h
    · rw [← h] at h1'; nlinarith
  obtain ⟨r, s, hs, hsr, hc, hodd, hprod, -⟩ :=
    exists_rs hx' hy' hz' h1' (Int.isCoprime_iff_gcd_eq_one.mpr hcop)
  obtain ⟨w, hw⟩ := eq_mul_sq_of_squarefree (Int.squarefree_natCast.mpr hm) hg.ne'
    (R := r * s * (r - s) * (r + s)) (D := D)
    (mul_left_cancel₀ two_ne_zero (by linear_combination -(g : ℤ) ^ 2 * hprod + hXY))
  exact ⟨r, s, w, hs, hsr, hc, hodd, hw⟩

/- ### Genocchi's theorems -/

/-- `r s (r − s)(r + s) ≠ p w²` for a prime `p ≡ 3 (mod 8)` and coprime `r > s > 0` of opposite
parity. -/
theorem ne_prime_mul_sq_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ p * w ^ 2 :=
  ne_mul_sq_of_descent (descent_three_mod_eight hp h8) hs hsr hc hodd

/-- `r s (r − s)(r + s) ≠ 2p w²` for a prime `p ≡ 5 (mod 8)` and coprime `r > s > 0` of opposite
parity. -/
theorem ne_two_mul_prime_mul_sq_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ 2 * p * w ^ 2 :=
  ne_mul_sq_of_descent (descent_two_mul_five_mod_eight hp h8) hs hsr hc hodd

/-- **Genocchi (1855).** A prime `p ≡ 3 (mod 8)` is not a congruent number. -/
theorem not_isCongruent_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    ¬ PerfectCuboid.CongruentRank.IsCongruent (p : ℚ) := fun h ↦ by
  obtain ⟨r, s, w, hs, hsr, hc, hodd, h⟩ := exists_rs_of_isCongruent hp.prime.squarefree h
  exact ne_prime_mul_sq_three_mod_eight hp h8 hs hsr hc hodd h


end FermatTriangle

namespace BealLayers

/-- Genocchi's noncongruence of 3 excludes a fourth-power gap whenever
its squarefree part is exactly 3. All three roots are positive. -/
theorem no_three_square_between_quartics {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x^4 ≠ y^4+3*z^2 := by
  intro h
  have eqn : (x:ℚ)^4=(y:ℚ)^4+3*(z:ℚ)^2 := by exact_mod_cast h
  have gap : 0 < (x:ℚ)^4-(y:ℚ)^4 := by nlinarith [sq_pos_of_pos (by positivity : 0 < (z:ℚ))]
  let D : ℚ := (x:ℚ)*y*z
  have hd : 0 < D := by dsimp [D]; positivity
  apply FermatTriangle.not_isCongruent_prime_three_mod_eight (p:=3) (by decide) (by decide)
  refine ⟨((x:ℚ)^4-y^4)/D, (2*(x:ℚ)^2*y^2)/D, ((x:ℚ)^4+y^4)/D,
    div_pos gap hd, div_pos (by positivity) hd, ?_, ?_⟩
  · field_simp
    ring
  · change ((x:ℚ)^4-y^4)/D * (2*(x:ℚ)^2*y^2/D) = 2*3
    rw [show (x:ℚ)^4-y^4=3*(z:ℚ)^2 by linarith]
    dsimp [D]
    field_simp

/-- Eliminate the C1 split in which the factors 4 and 243 remain on
the same side. -/
theorem no_united_972_branch {m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : 0 < s) : n^8 ≠ s^4 + 972*m^8 := by
  intro h
  apply no_three_square_between_quartics (x:=n^2) (y:=s) (z:=18*m^4) (by positivity) hs (by positivity)
  linear_combination h

end BealLayers


/- A quartic descent for the positive mixed signature A³+B⁴=C³.
The fourth-power condition forces two explicit factorizations at the only
possible common prime, 3. -/

namespace BealLayers

private theorem shared_cubic_gap_prime {a s q : ℕ} (hcop : a.Coprime s)
    (hq : q.Prime) (hs : q ∣ s) (hf : q ∣ 3*a^2+3*a*s+s^2) : q = 3 := by
  have rem : q ∣ 3*a*s + s^2 := dvd_add (dvd_mul_of_dvd_right hs _) (dvd_pow hs (by decide))
  have hd := (Nat.dvd_add_left rem).mp (by simpa only [add_assoc] using hf)
  rcases hq.dvd_mul.mp hd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
  · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, hq, hq.dvd_of_dvd_pow h, hs⟩) hcop)

private theorem fourth_roots_of_product {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^4) :
    ∃ u v : ℕ, s=u^4 ∧ f=v^4 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (4:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

/-- The two quartic factorizations, with exactly one 3 in the quadratic
factor in the ramified branch. The signs in the difference of cubes make
the statement apply directly to a mixed (3,4,3) Beal signature. -/
theorem cube_gap_quartic_descent {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
      ((¬ 3 ∣ c-a ∧ c-a = u^4 ∧ c^2+c*a+a^2 = v^4 ∧ b=u*v) ∨
       (3 ∣ c-a ∧ c-a = 27*u^4 ∧ c^2+c*a+a^2 = 3*v^4 ∧ b=3*u*v ∧ ¬ 3 ∣ v)) := by
  have hac : a < c := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 3
    have pos := Nat.pow_pos hb (n := 4)
    omega
  let s := c-a
  have hs : 0 < s := Nat.sub_pos_of_lt hac
  have cform : c = a+s := by dsimp [s]; omega
  let F := 3*a^2+3*a*s+s^2
  have hf : F = c^2+c*a+a^2 := by rw [cform]; dsimp [F]; ring
  have fac : s*F=b^4 := by
    dsimp [F]
    rw [cform] at eqn
    nlinarith
  have hcop' : a.Coprime s := by
    by_contra h
    obtain ⟨q,hq,hqa,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,cform ▸ dvd_add hqa hqs⟩) hcop
  by_cases h3 : 3 ∣ s
  · obtain ⟨k,hk⟩ := h3
    have h3 : 3 ∣ s := ⟨k,hk⟩
    let G := a^2+3*a*k+3*k^2
    have hg : F=3*G := by dsimp [F,G]; rw [hk]; ring
    have h3a : ¬ 3 ∣ a := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h h3) hcop'
    have h3g : ¬ 3 ∣ G := by
      intro h
      have rem : 3 ∣ 3*a*k+3*k^2 := by use a*k+k^2; ring
      have hd := (Nat.dvd_add_left rem).mp (by simpa [G, add_assoc] using h)
      exact h3a ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
    have cg : (3*s).Coprime G := by
      by_contra h
      obtain ⟨q,hq,hq3s,hqg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply h3g
      have eq : q=3 := by
        rcases hq.dvd_mul.mp hq3s with hd | hd
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd
        · have hqF : q ∣ F := hg ▸ dvd_mul_of_dvd_right hqg 3
          exact shared_cubic_gap_prime hcop' hq hd hqF
      exact eq ▸ hqg
    have fac' : (3*s)*G=b^4 := by rw [← fac,hg]; ring
    obtain ⟨U,v,hs4,hv,hb'⟩ := fourth_roots_of_product cg fac'
    have h3U : 3 ∣ U := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hs4 ▸ dvd_mul_right 3 s)
    obtain ⟨u,hu⟩ := h3U
    have hs' : s=27*u^4 := by rw [hu] at hs4; nlinarith
    have hF' : F = 3*v^4 := hg.trans (congrArg (fun z => 3*z) hv)
    have cop : u.Coprime v := by
      by_contra h
      obtain ⟨q,hq,hqu,hqv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hqU : q ∣ U := hu ▸ dvd_mul_of_dvd_right hqu 3
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq, hs4 ▸ dvd_pow hqU (by decide),
        hv ▸ dvd_pow hqv (by decide)⟩) cg
    have hb'' : b=3*u*v := by rw [hb',hu]
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inr ⟨h3,hs',hf.symm.trans hF',hb'',
      fun h => h3g (hv ▸ dvd_pow h (by decide))⟩⟩
  · have cg : s.Coprime F := by
      by_contra h
      obtain ⟨q,hq,hqs,hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact h3 (shared_cubic_gap_prime hcop' hq hqs hqf ▸ hqs)
    obtain ⟨u,v,hu,hv,hb'⟩ := fourth_roots_of_product cg fac
    have cop : u.Coprime v := by
      rw [hu,hv] at cg
      simpa only [Nat.coprime_pow_left_iff (by decide : 0 < 4),
        Nat.coprime_pow_right_iff (by decide : 0 < 4)] using cg
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inl ⟨h3,hu,hf.symm.trans hv,hb'⟩⟩

private theorem no_even_unramified_quartic_cover {k v t : ℕ} (ht : 0 < t)
    (hcop : k.Coprime v) (hvo : Odd v) (hk3 : ¬ 3 ∣ k) :
    v^4 ≠ (8*k^4)^2 + 3*t^2 := by
  intro eqn
  let M := 8*k^4
  have lt : M < v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    dsimp [M] at h
    nlinarith
  let f := v^2-M
  let g := v^2+M
  have sub : f+M=v^2 := Nat.sub_add_cancel lt.le
  have sum : f+g=2*v^2 := by dsimp [g]; omega
  have diff : f+2*M=g := by dsimp [g]; omega
  have prod : f*g=3*t^2 := by
    change f*(v^2+M)=_
    change v^4=M^2+3*t^2 at eqn
    nlinarith [congrArg (fun x : ℕ => x*(v^2+M)) sub]
  have copfg : f.Coprime g := by
    by_contra h
    obtain ⟨q,hq,hf,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have dsum : q ∣ 2*v^2 := sum ▸ dvd_add hf hg
    have ddiff : q ∣ 2*M := (Nat.dvd_add_iff_right hf).mpr (diff ▸ hg)
    by_cases q2 : q ∣ 2
    · have qeq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp q2
      subst q
      have em : 2 ∣ M := ⟨4*k^4, by dsimp [M]; ring⟩
      exact (hvo.pow (n := 2)).not_two_dvd_nat ((Nat.dvd_add_left em).mp hg)
    · have hqv := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp dsum).resolve_left q2)
      have hqm : q ∣ M := (hq.dvd_mul.mp ddiff).resolve_left q2
      have hq8 : ¬ q ∣ 8 := fun h => q2 (hq.dvd_of_dvd_pow (n := 3) h)
      have hqk := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hqm).resolve_left hq8)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqk,hqv⟩) hcop
  have kunit : (k : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k 3).mp hk3
  have sq_unit : ∀ w : ZMod 3, w ≠ 0 → w^2=1 := by decide
  have km4 : (k : ZMod 3)^4=1 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, sq_unit _ kunit, one_pow]
  have hM : (M : ZMod 3)=2 := by dsimp [M]; push_cast; rw [km4]; decide
  have zz := congrArg (fun n : ℕ => (n : ZMod 3)) eqn
  push_cast at zz
  rw [km4] at zz
  have vv : (v : ZMod 3) ≠ 0 := by
    intro hv
    rw [hv] at zz
    norm_num at zz
    revert zz
    generalize (t : ZMod 3) = z
    decide +revert
  have hfg := congrArg (fun n : ℕ => (n : ZMod 3)) sub
  push_cast at hfg
  rw [hM, sq_unit _ vv] at hfg
  have f2 : (f : ZMod 3) = 2 :=
    (by decide : ∀ z : ZMod 3, z+2=1 → z=2) _ hfg
  have g3 : 3 ∣ g := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (((v^2+M : ℕ) : ZMod 3)) = 0
    push_cast
    rw [hM, sq_unit _ vv]
    decide
  obtain ⟨G,hG⟩ := g3
  have cop' : f.Coprime G := copfg.coprime_dvd_right (hG ▸ dvd_mul_left _ _)
  have he : f*G=t^2 := by rw [hG] at prod; nlinarith
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop'.gcd_eq_one) he
  rw [hw] at f2
  push_cast at f2
  exact (by decide : ∀ z : ZMod 3, z^2 ≠ 2) _ f2

/-- A positive primitive even unramified quartic cover is impossible. -/
theorem even_unramified_quartic_factor_impossible {k v t : ℕ} (ht : 0<t)
    (cop : k.Coprime v) (vo : Odd v) (k3 : ¬3∣k) :
    v^4 ≠ (8*k^4)^2+3*t^2 :=
  no_even_unramified_quartic_cover ht cop vo k3

/-- If the primitive endpoints have even difference, the ramified branch
is compulsory. This follows by factoring the unramified quartic cover
over the integers and using the impossible square class 2 modulo 3. -/
theorem even_cube_gap_forces_three {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) (heven : 2 ∣ c-a) : 3 ∣ c-a := by
  obtain ⟨u,v,hu,hv,hcopuv,h | h⟩ := cube_gap_quartic_descent hb hcop eqn
  · obtain ⟨hn,hs,hf,_⟩ := h
    have eu := Nat.prime_two.dvd_of_dvd_pow (hs ▸ heven : 2 ∣ u^4)
    obtain ⟨k,hk⟩ := eu
    have he' : 2 ∣ u := ⟨k,hk⟩
    have vo : Odd v := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) he' (even_iff_two_dvd.mp he)) hcopuv
    have k3 : ¬ 3 ∣ k := fun hd => hn (hs ▸ dvd_pow (hk ▸ dvd_mul_of_dvd_right hd 2) (by decide))
    have ac : a < c := by
      by_contra! hh
      have hle := Nat.pow_le_pow_left hh 3
      have pos := Nat.pow_pos hb (n := 4)
      omega
    have cf : c=a+u^4 := by omega
    have pos : 0 < a+8*k^4 := by
      have kk : 0 < k := by omega
      positivity
    apply False.elim
    apply no_even_unramified_quartic_cover pos
      (hcopuv.coprime_dvd_left (hk ▸ dvd_mul_left _ _)) vo k3
    rw [cf, hk] at hf
    nlinarith
  · exact h.1

/-- Exact descent to two binary quartic covers. The auxiliary integer
c+a must have the displayed square, so a point on a cover retains the
original scale and recovers the candidate equation in the reverse direction. -/
theorem cube_gap_quartic_covers_iff {a b c : ℕ} (hb : 0 < b) (hac : a < c)
    (hcop : a.Coprime c) : a^3+b^4=c^3 ↔
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
    ((Odd u ∧ ¬ 3 ∣ u ∧ c-a=u^4 ∧ 4*v^4=u^8+3*(c+a)^2 ∧ b=u*v) ∨
     (¬ 3 ∣ v ∧ c-a=27*u^4 ∧ 4*v^4=(c+a)^2+243*u^8 ∧ b=3*u*v)) := by
  constructor
  · intro he
    obtain ⟨u,v,hu,hv,cop,branches⟩ := cube_gap_quartic_descent hb hcop he
    refine ⟨u,v,hu,hv,cop,?_⟩
    rcases branches with ⟨h3,hs,hf,hm⟩ | ⟨_,hs,hf,hm,h3⟩
    · have hodd : Odd u := by
        apply Nat.not_even_iff_odd.mp
        intro e
        exact h3 (even_cube_gap_forces_three hb hcop he
          (hs ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide)))
      have cf : c=a+u^4 := by omega
      exact Or.inl ⟨hodd,fun h => h3 (hs ▸ dvd_pow h (by decide)),hs,by
        rw [cf] at hf ⊢; nlinarith,hm⟩
    · have cf : c=a+27*u^4 := by omega
      exact Or.inr ⟨h3,hs,by rw [cf] at hf ⊢; nlinarith,hm⟩
  · rintro ⟨u,v,_,_,_,(⟨_,_,hs,hf,hb'⟩ | ⟨_,hs,hf,hb'⟩)⟩
    · have cf : c=a+u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]
    · have cf : c=a+27*u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]

private theorem separate_coprime_octics {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^8) :
    ∃ u v : ℕ, s=u^8 ∧ f=v^8 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (8:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

lemma three_twisted_octics {x y u : ℕ} (hcop : x.Coprime y) (h3 : ¬ 3 ∣ x)
    (he : x*y = 243*u^8) :
    ∃ s t : ℕ, x=s^8 ∧ y=243*t^8 ∧ u=s*t ∧ s.Coprime t := by
  have cop3 : x.Coprime 3 := Nat.Coprime.symm ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3)
  have cop' : x.Coprime (27*y) := (cop3.pow_right 3).mul_right hcop
  have adj : x*(27*y)=(3*u)^8 := by nlinarith [congrArg (fun n : ℕ => 27*n) he]
  obtain ⟨s,T,hx,hy,hu⟩ := separate_coprime_octics cop' adj
  have dd : 3 ∣ T := (by decide : Nat.Prime 3).dvd_of_dvd_pow
    (hy ▸ show 3 ∣ 27*y from ⟨9*y,by ring⟩)
  obtain ⟨t, ht⟩ := dd
  rw [ht] at hy hu
  have hy' : y=243*t^8 := by nlinarith
  refine ⟨s,t,hx,hy',by nlinarith,?_⟩
  by_contra bad
  obtain ⟨q,hq,hqs,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hx ▸ dvd_pow hqs (by decide),
    hy' ▸ dvd_mul_of_dvd_right (dvd_pow hqt (by decide)) 243⟩) hcop

/-- On the odd ramified branch, coprime factorization of the quartic
produces a binary octic, including the square class of its scale. -/
theorem odd_ramified_cube_gap_octic {d u v : ℕ} (hu : 0<u) (huo : Odd u)
    (h3 : ¬ 3 ∣ v) (hc : u.Coprime v)
    (eqn : 4*v^4=d^2+243*u^8) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
      ((2*v^2-d=s^8 ∧ 2*v^2+d=243*t^8) ∨ (2*v^2+d=s^8 ∧ 2*v^2-d=243*t^8)) := by
  have lt : d<2*v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have pos := Nat.pow_pos hu (n := 8)
    nlinarith
  let L := 2*v^2-d
  let R := 2*v^2+d
  have sub : L+d=2*v^2 := Nat.sub_add_cancel lt.le
  have sum : L+R=4*v^2 := by dsimp [R]; omega
  have prod : L*R=243*u^8 := by
    change L*(2*v^2+d)=_
    nlinarith [congrArg (fun n : ℕ => n*(2*v^2+d)) sub]
  have copLR : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hL,hR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd := sum ▸ dvd_add hL hR
    have hd' : q ∣ 243*u^8 := prod ▸ dvd_mul_of_dvd_left hL R
    rcases hq.dvd_mul.mp hd with h4 | hv
    · have h2 : q ∣ 2 := hq.dvd_of_dvd_pow (n := 2) h4
      have qe := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
      subst q
      exact ((by decide : Odd 243).mul (huo.pow (n:=8))).not_two_dvd_nat hd'
    · have hqv := hq.dvd_of_dvd_pow hv
      rcases hq.dvd_mul.mp hd' with h243 | hqu
      · have h3' : q ∣ 3 := hq.dvd_of_dvd_pow (n:=5) h243
        exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h3' ▸ hqv)
      · exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨q,hq,hq.dvd_of_dvd_pow hqu,hqv⟩) hc
  have build {x y : ℕ} (co : x.Coprime y) (hx3 : ¬ 3 ∣ x)
      (fac : x*y=243*u^8) (su : x+y=4*v^2) :
      ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
        x=s^8 ∧ y=243*t^8 := by
    obtain ⟨s,t,hs,ht,hu',cst⟩ := three_twisted_octics co hx3 fac
    have pos : 0<s ∧ 0<t := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨s,t,pos.1,pos.2,cst,hu',by rw [← hs,← ht,su]; ring,hs,ht⟩
  by_cases hL : 3 ∣ L
  · have hR : ¬ 3 ∣ R := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) hL h) copLR
    obtain ⟨s,t,hs,ht,cst,eq,he,hR',hL'⟩ := build copLR.symm hR
      ((mul_comm ..).trans prod) ((add_comm ..).trans sum)
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inr ⟨hR',hL'⟩⟩
  · obtain ⟨s,t,hs,ht,cst,eq,he,hL',hR'⟩ := build copLR hL prod sum
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inl ⟨hL',hR'⟩⟩

/-- At the odd ramified primitive gaps the rational square X=(s/t)² lies
on the explicit genus-two quotient Y²=X⁵+243X of a binary octic. Both
coordinates are reconstructed from the integer factors. -/
theorem odd_ramified_gap_genus_two {a b c : ℕ} (hb : 0<b) (hcop : a.Coprime c)
    (he : a^3+b^4=c^3) (h3 : 3 ∣ c-a) (ho : Odd (c-a)) :
    ∃ s t v : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ c-a=27*(s*t)^4 ∧ b=3*(s*t)*v ∧
      (2*v)^2=s^8+243*t^8 ∧
      let X := ((s:ℚ)/t)^2
      let Y := ((s:ℚ)/t)*(2*(v:ℚ)/t^4)
      Y^2=X^5+243*X := by
  have ac : a<c := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 3
    have pos := Nat.pow_pos hb (n:=4)
    omega
  obtain ⟨u,v,hu,_,cop,h | ⟨hv3,hs,curve,bval⟩⟩ := (cube_gap_quartic_covers_iff hb ac hcop).mp he
  · exact False.elim (h.2.1 ((by decide : Nat.Prime 3).dvd_of_dvd_pow (h.2.2.1 ▸ h3)))
  have uodd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact ho.not_two_dvd_nat (hs ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 27)
  obtain ⟨s,t,hs0,ht0,cst,hu',octic,_⟩ := odd_ramified_cube_gap_octic hu uodd hv3 cop curve
  refine ⟨s,t,v,hs0,ht0,cst,hu' ▸ hs,hu' ▸ bval,octic,?_⟩
  have hq : (2*(v:ℚ))^2=(s:ℚ)^8+243*(t:ℚ)^8 := by exact_mod_cast octic
  have t0 : (t:ℚ) ≠ 0 := by exact_mod_cast ht0.ne'
  dsimp only
  field_simp [t0]
  linear_combination hq

end BealLayers

namespace BealLayers

private theorem even_twisted_octic_factors {E O k v : ℕ} (cop : E.Coprime O)
    (ho : Odd O) (fac : E*O=3888*k^8) (sum : E+O=v^2) :
    ∃ s t : ℕ, s.Coprime t ∧ k=s*t ∧ v^2=s^8+3888*t^8 := by
  have cop16 : (16:ℕ).Coprime O :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).pow_left 4
  have ed : 16 ∣ E := cop16.dvd_of_dvd_mul_right
    (fac ▸ show 16 ∣ 3888*k^8 from ⟨243*k^8,by ring⟩)
  obtain ⟨W,hW⟩ := ed
  have copW : W.Coprime O := cop.coprime_dvd_left (hW ▸ dvd_mul_left _ _)
  have prod : W*O=243*k^8 := by rw [hW] at fac; nlinarith
  by_cases h3 : 3 ∣ W
  · have no3 : ¬ 3 ∣ O := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h3 h) copW
    obtain ⟨s,t,hs,ht,hk,hct⟩ := three_twisted_octics copW.symm no3 ((mul_comm ..).trans prod)
    exact ⟨s,t,hct,hk,by rw [hW,hs,ht] at sum; nlinarith⟩
  · obtain ⟨s,t,hs,ht,hk,_⟩ := three_twisted_octics copW h3 prod
    have tOdd : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact ho.not_two_dvd_nat (ht ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 243)
    obtain ⟨j,hj⟩ := tOdd
    have sq := congrArg (fun n : ℕ => (n : ZMod 16)) sum
    rw [hW,hs,ht,hj] at sq
    push_cast at sq
    rw [show (16:ZMod 16)=0 by decide,zero_mul,zero_add] at sq
    exact False.elim ((by decide : ∀ j v : ZMod 16, 243*(2*j+1)^8 ≠ v^2) _ _ sq)

/-- The ramified cover with even u has a second binary octic, with a
different coefficient at 2. The other possible distribution of the factors
2 and 3 is impossible modulo 16. -/
theorem even_ramified_cube_gap_octic {d u v : ℕ} (hu : 0<u) (heven : 2 ∣ u)
    (h3 : ¬ 3 ∣ v) (hc : u.Coprime v) (eqn : 4*v^4=d^2+243*u^8) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=2*(s*t) ∧ v^2=s^8+3888*t^8 := by
  obtain ⟨k,hk⟩ := heven
  have hku : k ∣ u := hk ▸ dvd_mul_left _ _
  have hvodd : Odd v := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ⟨k,hk⟩ (even_iff_two_dvd.mp e)) hc
  have hd2 : 2 ∣ d := by
    apply Nat.prime_two.dvd_of_dvd_pow (n:=2)
    have evenU : 2 ∣ 243*u^8 := dvd_mul_of_dvd_right (dvd_pow (show 2 ∣ u from ⟨k,hk⟩) (by decide)) 243
    exact (Nat.dvd_add_left evenU).mp (eqn ▸ show 2 ∣ 4*v^4 from ⟨2*v^4,by ring⟩)
  obtain ⟨W,hW⟩ := hd2
  have hQ : v^4=W^2+15552*k^8 := by rw [hk,hW] at eqn; nlinarith
  have Wodd : Odd W := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have two : 2 ∣ W^2 := dvd_pow (even_iff_two_dvd.mp e) (by decide)
    have fac : 2 ∣ 15552*k^8 := ⟨7776*k^8,by ring⟩
    exact (hvodd.pow (n:=4)).not_two_dvd_nat (hQ ▸ dvd_add two fac)
  have le : W ≤ v^2 := by
    by_contra! lt
    have hlt := Nat.pow_lt_pow_left lt (by decide : (2:ℕ)≠0)
    rw [← pow_mul] at hlt
    change v^4<W^2 at hlt
    omega
  have odd1 := Nat.odd_iff.mp Wodd
  have odd2 := Nat.odd_iff.mp (hvodd.pow (n:=2))
  have evenGap : 2 ∣ v^2-W := by omega
  obtain ⟨L,hL⟩ := evenGap
  let R := L+W
  have sum : L+R=v^2 := by dsimp [R]; omega
  have prod : L*R=3888*k^8 := by dsimp [R]; dsimp [R] at sum; nlinarith [congrArg (fun n : ℕ => n^2) sum]
  have cop : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hqL,hqR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hqv := hq.dvd_of_dvd_pow (sum ▸ dvd_add hqL hqR : q ∣ v^2)
    have hd : q ∣ 3888*k^8 := prod ▸ dvd_mul_of_dvd_left hqL R
    rcases hq.dvd_mul.mp hd with h3888 | hqk
    · change q ∣ 2^4*3^5 at h3888
      rcases hq.dvd_mul.mp h3888 with h2 | h3'
      · have qt := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        exact hvodd.not_two_dvd_nat (qt ▸ hqv)
      · have qt := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h3')
        exact h3 (qt ▸ hqv)
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,(hq.dvd_of_dvd_pow hqk).trans hku,hqv⟩) hc
  have found : ∃ s t : ℕ, s.Coprime t ∧ k=s*t ∧ v^2=s^8+3888*t^8 := by
    by_cases hO : Odd R
    · exact even_twisted_octic_factors cop hO prod sum
    · have oddR : ¬R%2=1 := fun h => hO (Nat.odd_iff.mpr h)
      have oddL : Odd L := Nat.odd_iff.mpr (by omega)
      exact even_twisted_octic_factors cop.symm oddL ((mul_comm ..).trans prod) ((add_comm ..).trans sum)
  obtain ⟨s,t,copST,hk',octic⟩ := found
  have pos : 0<s ∧ 0<t := by
    constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
  exact ⟨s,t,pos.1,pos.2,copST,hk ▸ hk' ▸ rfl,octic⟩

end BealLayers

namespace BealLayers

private theorem unramified_quartic_conic {u v d : ℕ} (hd : 0<d) (hu : Odd u)
    (h3 : ¬ 3 ∣ u) (hc : u.Coprime v) (he : 4*v^4=u^8+3*d^2) :
    ∃ P Q : ℕ, Odd P ∧ Odd Q ∧ ¬ 3 ∣ P ∧ P.Coprime (u^2) ∧
      P^2+2*(u^2)^2=3*Q^2 ∧ P^2+(u^2)^2=2*v^2 := by
  have lt : u^4<2*v^2 := by
    by_contra! h
    have le := Nat.pow_le_pow_left h 2
    nlinarith [Nat.pow_pos hd (n:=2)]
  let L := 2*v^2-u^4
  let R := 2*v^2+u^4
  have sub : L+u^4=2*v^2 := Nat.sub_add_cancel lt.le
  have sum : L+R=4*v^2 := by dsimp [R]; omega
  have diff : L+2*u^4=R := by dsimp [R]; omega
  have prod : L*R=3*d^2 := by
    dsimp [R]
    nlinarith [congrArg (fun z : ℕ => z*(2*v^2+u^4)) sub]
  have rOdd : Odd R := by
    obtain ⟨n,hn⟩ := hu.pow (n:=4)
    exact ⟨v^2+n,by dsimp [R]; omega⟩
  have cp : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hL,hR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have d1 := sum ▸ dvd_add hL hR
    have d2 := (Nat.dvd_add_iff_right hL).mpr (diff ▸ hR)
    have q2 : ¬ q ∣ 2 := fun h => rOdd.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hR)
    have q4 : ¬ q ∣ 4 := fun h => q2 (hq.dvd_of_dvd_pow (n:=2) h)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d2).resolve_left q2),
      hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d1).resolve_left q4)⟩) hc
  have u0 : (u:ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h3
  have u4 := (by decide : ∀ z : ZMod 3, z≠0 → z^4=1) _ u0
  have v0 : (v:ZMod 3) ≠ 0 := by
    intro ez
    have e := congrArg (fun z : ℕ => (z:ZMod 3)) he
    push_cast at e
    rw [ez,show (3:ZMod 3)=0 by decide,zero_mul,add_zero] at e
    exact u0 (by simpa using e.symm)
  have v2 := (by decide : ∀ z : ZMod 3, z≠0 → z^2=1) _ v0
  have r3 : 3 ∣ R := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [R]; push_cast; rw [u4,v2]; decide
  obtain ⟨G,hG⟩ := r3
  have cop : L.Coprime G := cp.coprime_dvd_right (hG ▸ dvd_mul_left _ _)
  have fac : L*G=d^2 := by rw [hG] at prod; nlinarith
  obtain ⟨P,hP⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) fac
  obtain ⟨Q,hQ⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one)
    ((mul_comm ..).trans fac)
  have Rq : R=3*Q^2 := hG.trans (congrArg (fun z : ℕ => 3*z) hQ)
  have pOdd : Odd P := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have dL : 2 ∣ L := hP ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide)
    exact (hu.pow (n:=4)).not_two_dvd_nat ((Nat.dvd_add_iff_right dL).mpr (sub ▸ dvd_mul_right 2 _))
  have qOdd : Odd Q := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact rOdd.not_two_dvd_nat (Rq ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 3)
  have p3 : ¬ 3 ∣ P := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3)
    (hP ▸ dvd_pow h (by decide)) (Rq ▸ dvd_mul_right 3 _)) cp
  have pcu : P.Coprime u := by
    by_contra h
    obtain ⟨q,hq,hp,hh⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd := sub ▸ dvd_add (hP ▸ dvd_pow hp (by decide)) (dvd_pow hh (by decide : (4:ℕ)≠0))
    have q2 : ¬ q ∣ 2 := fun h => hu.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hh)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hh,hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hd).resolve_left q2)⟩) hc
  refine ⟨P,Q,pOdd,qOdd,p3,pcu.pow_right 2,?_,?_⟩
  · rw [← hP, ← Rq]; nlinarith
  · rw [← hP]; nlinarith

end BealLayers

namespace BealLayers

private theorem odd_fourth_mod16 {w : ℕ} (h : Odd w) : (w:ZMod 16)^4=1 := by
  obtain ⟨j,hj⟩ := h
  rw [hj]; push_cast
  exact (by decide : ∀ z : ZMod 16, (2*z+1)^4=1) _

private theorem odd_eighth_mod16 {w : ℕ} (h : Odd w) : (w:ZMod 16)^8=1 := by
  rw [show (8:ℕ)=4*2 by decide,pow_mul,odd_fourth_mod16 h,one_pow]

private theorem even_eighth_mod16 {w : ℕ} (h : Even w) : (w:ZMod 16)^8=0 := by
  obtain ⟨j,hj⟩ := even_iff_two_dvd.mp h
  rw [hj]; push_cast
  exact (by decide : ∀ z : ZMod 16, (2*z)^8=0) _

private theorem same_primes_orientation {s m n : ℕ} (so : Odd s) (no : Odd n)
    (h : 972*m^8+s^4=n^8 ∨ n^8+s^4=972*m^8) :
    s^4+972*m^8=n^8 ∧ Even m := by
  rcases h with h | h
  · refine ⟨(add_comm ..).trans h,?_⟩
    by_contra ne
    have mo := Nat.not_even_iff_odd.mp ne
    have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 mo,odd_fourth_mod16 so,odd_eighth_mod16 no] at e
    exact (by decide : ¬((972:ZMod 16)*1+1=1)) e
  · have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 no,odd_fourth_mod16 so] at e
    exact False.elim ((by decide : ∀ w : ZMod 16, 1+1≠972*w^8) _ e)

private theorem split_primes_orientation {s m n : ℕ} (so : Odd s) (no : Odd n)
    (h : 4*m^8+s^4=243*n^8 ∨ 243*n^8+s^4=4*m^8) :
    s^4+243*n^8=4*m^8 ∧ Odd m := by
  rcases h with h | h
  · have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_fourth_mod16 so,odd_eighth_mod16 no] at e
    exact False.elim ((by decide : ∀ w : ZMod 16, 4*w^8+1≠243*1) _ e)
  · refine ⟨(add_comm ..).trans h,?_⟩
    by_contra ne
    have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 no,odd_fourth_mod16 so,even_eighth_mod16 (Nat.not_odd_iff_even.mp ne)] at e
    exact (by decide : ¬((243:ZMod 16)*1+1=4*0)) e

/-- Splitting (v−s⁴)/2 and (v+s⁴)/2 gives two exclusive orientations.
Each retains t=mn, the coprime factors, the parity of both roots, and v. -/
theorem even_ramified_octic_second_split {s t v : ℕ} (ts : 0<t) (so : Odd s)
    (sv : s.Coprime v) (eqn : v^2=s^8+3888*t^8) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ t=m*n ∧ Odd n ∧
      ((Even m ∧ ¬ 3 ∣ n ∧ s^4+972*m^8=n^8 ∧ v=n^8+972*m^8) ∨
       (Odd m ∧ ¬ 3 ∣ m ∧ s^4+243*n^8=4*m^8 ∧ v=4*m^8+243*n^8)) := by
  have lt : s^4<v := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have pos := Nat.pow_pos ts (n:=8)
    nlinarith
  have vo : Odd v := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have hd := dvd_pow (even_iff_two_dvd.mp e) (by decide : (2:ℕ)≠0)
    have hd' : 2 ∣ 3888*t^8 := ⟨1944*t^8,by ring⟩
    exact (so.pow (n:=8)).not_two_dvd_nat ((Nat.dvd_add_left hd').mp (eqn ▸ hd))
  have o := Nat.odd_iff.mp vo
  have os := Nat.odd_iff.mp (so.pow (n:=4))
  obtain ⟨L,hL⟩ := (show 2 ∣ v-s^4 by omega)
  let R := L+s^4
  have sum : L+R=v := by dsimp [R]; omega
  have mul : L*R=972*t^8 := by dsimp [R] at sum ⊢; rw [←sum] at eqn; nlinarith
  have cop : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hl,hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_right hl).mpr hr),sum ▸ dvd_add hl hr⟩) sv
  obtain ⟨E,O,co,hO,prod,total,dirs⟩ : ∃ E O : ℕ, E.Coprime O ∧ Odd O ∧
      E*O=972*t^8 ∧ E+O=v ∧ (E+s^4=O ∨ O+s^4=E) := by
    by_cases oddR : Odd R
    · exact ⟨L,R,cop,oddR,mul,sum,Or.inl rfl⟩
    · have eo := mt Nat.odd_iff.mpr oddR
      exact ⟨R,L,cop.symm,Nat.odd_iff.mpr (by omega),(mul_comm ..).trans mul,
        (add_comm ..).trans sum,Or.inr rfl⟩
  have cop4 : (4:ℕ).Coprime O :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hO.not_two_dvd_nat).pow_left 2
  obtain ⟨W,hW⟩ := cop4.dvd_of_dvd_mul_right
    (prod ▸ show 4 ∣ 972*t^8 from ⟨243*t^8,by ring⟩)
  have cp := co.coprime_dvd_left (hW ▸ dvd_mul_left _ _ : W ∣ E)
  have fac : W*O=243*t^8 := by rw [hW] at prod; nlinarith
  by_cases h3 : 3 ∣ W
  · have n3 : ¬3 ∣ O := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h3 h) cp
    obtain ⟨n,m,On,Wm,tnm,nm⟩ := three_twisted_octics cp.symm n3 ((mul_comm ..).trans fac)
    have no : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact hO.not_two_dvd_nat (On ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide))
    have Em : E=972*m^8 := by rw [hW,Wm]; ring
    rw [Em,On] at dirs total
    have orien := same_primes_orientation so no dirs
    have pos : 0 < m ∧ 0 < n := by constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨m,n,pos.1,pos.2,nm.symm,tnm.trans (mul_comm ..),no,Or.inl ⟨orien.2,
      fun d => n3 (On ▸ dvd_pow d (by decide)),orien.1,by omega⟩⟩
  · obtain ⟨m,n,Wm,On,tmn,mn⟩ := three_twisted_octics cp h3 fac
    have no : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact hO.not_two_dvd_nat (On ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 243)
    have Em : E=4*m^8 := hW.trans (congrArg (fun n => 4*n) Wm)
    rw [Em,On] at dirs total
    have orien := split_primes_orientation so no dirs
    have pos : 0 < m ∧ 0 < n := by constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨m,n,pos.1,pos.2,mn,tmn,no,Or.inr ⟨orien.2,
      fun d => h3 (Wm ▸ dvd_pow d (by decide)),orien.1,total.symm⟩⟩

end BealLayers


namespace BealLayers

private theorem diagonal_split_octics {L R N:ℕ} (hc:L.Coprime R)
    (h3:¬3∣L) (he:L*R=243*N^8) :
    ∃ a b:ℕ, L=a^8 ∧ R=243*b^8 ∧ N=a*b ∧ a.Coprime b := by
  have hp := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 5
  have hd : 243 ∣ R := hp.dvd_of_dvd_mul_left (he ▸ dvd_mul_right 243 _)
  obtain ⟨t,ht⟩ := hd
  have hct := hc.coprime_dvd_right (ht ▸ dvd_mul_left t 243)
  have h : L*t=N^8 := by rw [ht] at he; nlinarith
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hct.gcd_eq_one) h
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hct.symm.gcd_eq_one)
    ((mul_comm ..).trans h)
  refine ⟨a,b,ha,by rw [ht,hb],?_,?_⟩
  · apply (Nat.pow_left_inj (by decide : (8:ℕ)≠0)).mp
    rw [mul_pow,←ha,←hb,h]
  · rwa [ha,hb,Nat.coprime_pow_left_iff (by decide : 0<8),
      Nat.coprime_pow_right_iff (by decide : 0<8)] at hct

private theorem diagonal_double_split {A M N:ℕ} (hN:0<N) (hmn:M.Coprime N)
    (ho:Odd A) (hm3:¬3∣M) (ha3:¬3∣A) (he:A^4+243*N^8=4*M^4) :
    ∃ a b:ℕ, a.Coprime b ∧ N=a*b ∧ a^8+A^2=2*M^2 ∧ 2*M^2+A^2=243*b^8 := by
  have hlt : A^2<2*M^2 := by
    by_contra! h
    have hz := Nat.pow_le_pow_left h 2
    nlinarith only [he,hz,Nat.pow_pos (n:=8) hN]
  have hac : A.Coprime M := by
    apply Nat.coprime_of_dvd
    intro q hq hA hM
    have hrr : q∣4*M^4 := dvd_mul_of_dvd_right (dvd_pow hM (by decide)) 4
    have hh := (Nat.dvd_add_right (dvd_pow hA (by decide : (4:ℕ)≠0))).mp (he ▸ hrr)
    rcases hq.dvd_mul.mp hh with hq3|hqn
    · have hd := hq.dvd_of_dvd_pow (show q∣3^5 from hq3)
      exact hm3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd ▸ hM)
    · exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hM (hq.dvd_of_dvd_pow hqn)) hmn
  let L := 2*M^2-A^2
  let R := 2*M^2+A^2
  have hL : L+A^2=2*M^2 := Nat.sub_add_cancel hlt.le
  have hR : R=2*M^2+A^2 := rfl
  have prod : L*R=243*N^8 := by
    rw [hR]; nlinarith only [he,congrArg (fun t:ℕ => t*(2*M^2+A^2)) hL]
  have oddL : ¬2∣L := by have hh := (ho.pow (n:=2)).not_two_dvd_nat; omega
  have cop : L.Coprime R := by
    apply Nat.coprime_of_dvd
    intro q hq hqL hqR
    have q2 : ¬q∣2 := fun h => oddL ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hqL)
    have d : q ∣ 2*A^2 := by
      have dif : R-L=2*A^2 := by omega
      exact dif ▸ Nat.dvd_sub hqR hqL
    have su : q ∣ 4*M^2 := by
      have sum : L+R=4*M^2 := by omega
      exact sum ▸ dvd_add hqL hqR
    have qA := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d).resolve_left q2)
    have qM := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp su).resolve_left (fun h => q2
      (hq.dvd_of_dvd_pow (show q∣2^2 from h))))
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt qA qM) hac
  have left3 : ¬3∣L := by
    intro hd
    have hZ := congrArg (fun t:ℕ => (t:ZMod 3)) hL
    push_cast at hZ
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add] at hZ
    have hAm : (A:ZMod 3)≠0 := mt (ZMod.natCast_eq_zero_iff _ 3).mp ha3
    have hMm : (M:ZMod 3)≠0 := mt (ZMod.natCast_eq_zero_iff _ 3).mp hm3
    exact (by decide : ∀ a m : ZMod 3, a≠0 → m≠0 → a^2 ≠ 2*m^2) _ _ hAm hMm hZ
  obtain ⟨a,b,ha,hb,hn,hc⟩ := diagonal_split_octics cop left3 prod
  exact ⟨a,b,hc,hn,by omega,by omega⟩

private theorem diagonal_mod_seventeen {a c d m : ℕ} (cd:c.Coprime d)
    (h1:c^8+243*d^8=4*m^2) (h2:2*a^4+c^8=243*d^8) : False := by
  have hX := congrArg (fun t:ℕ => (t:ZMod 17)) h1
  have hY := congrArg (fun t:ℕ => (t:ZMod 17)) h2
  push_cast at hX hY
  have h8 : ∀ z:ZMod 17, z^8=0 ∨ z^8=1 ∨ z^8= -1 := by decide
  have hc8 := h8 c
  have hd8 := h8 d
  rcases hc8 with hc|hc|hc <;> rcases hd8 with hd|hd|hd <;> rw [hc,hd] at hX hY
  · have zer : ∀ z:ZMod 17, z^8=0 → z=0 := by decide
    have hc' : 17∣c := (ZMod.natCast_eq_zero_iff _ _).mp (zer _ hc)
    have hd' : 17∣d := (ZMod.natCast_eq_zero_iff _ _).mp (zer _ hd)
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<17) hc' hd') cd
  all_goals first
    | exact (by decide : ∀ w:ZMod 17, _ ≠ 4*w^2) _ hX
    | exact (by decide : ∀ w:ZMod 17, 2*w^4+_ ≠ _) _ hY

/-- The ramified diagonal cover of the primitive cubic/quartic/cubic
signature is empty. Two coprime splittings produce incompatible eighth,
fourth and square residues modulo seventeen. -/
theorem ramified_diagonal_impossible {s m n : ℕ} (hn : 0<n) (hmn : m.Coprime n)
    (hs : Odd s) (hm3 : ¬ 3 ∣ m) (hs3 : ¬ 3 ∣ s) :
    s^4 + 3*(3*n^2)^4 ≠ 4*(m^2)^4 := by
  intro h
  have he : s^4+243*n^8=4*(m^2)^4 := by nlinarith only [h]
  obtain ⟨a,b,hab,hnab,hsub,hadd⟩ := diagonal_double_split hn (hmn.pow_left 2) hs
    (fun h => hm3 (Nat.prime_three.dvd_of_dvd_pow h)) hs3 he
  have hb : 0<b := by
    by_contra! hz
    have hh : b=0 := by omega
    rw [hh,mul_zero] at hnab
    omega
  have haodd : Odd a := by
    apply Nat.not_even_iff_odd.mp
    intro hv
    have hd := dvd_pow (even_iff_two_dvd.mp hv) (by decide : (8:ℕ)≠0)
    exact (hs.pow (n:=2)).not_two_dvd_nat (by omega)
  have ha3 : ¬3∣a := by
    intro ha
    have hL := congrArg (fun t:ℕ => (t:ZMod 3)) hsub
    push_cast at hL
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr ha,zero_pow (by decide),zero_add] at hL
    have m0 := mt (ZMod.natCast_eq_zero_iff m 3).mp hm3
    have s0 := mt (ZMod.natCast_eq_zero_iff s 3).mp hs3
    exact (by decide : ∀ S M:ZMod 3, S≠0 → M≠0 → S^2 ≠ 2*(M^2)^2) _ _ s0 m0 hL
  have hh : (a^2)^4+243*b^8=4*m^4 := by nlinarith only [hsub,hadd]
  obtain ⟨c,d,hcd,_,hminus,hplus⟩ := diagonal_double_split hb
    (hmn.coprime_dvd_right (hnab ▸ dvd_mul_left b a)) (haodd.pow (n:=2)) hm3
    (fun h => ha3 (Nat.prime_three.dvd_of_dvd_pow h)) hh
  exact diagonal_mod_seventeen hcd (by nlinarith only [hminus,hplus])
    (by nlinarith only [hminus,hplus])

end BealLayers


namespace BealLayers

private theorem conic_split_three {a b c:ℕ} (hc:a.Coprime b) (he:a*b=3*c^2)
    (h3:3∣b) : ∃ s t:ℕ, a=s^2 ∧ b=3*t^2 := by
  obtain ⟨b',hb⟩ := h3
  have hcop := hc.coprime_dvd_right (hb ▸ dvd_mul_left b' 3)
  have h : a*b'=c^2 := by rw [hb] at he; nlinarith
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) h
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans h)
  exact ⟨s,t,hs,by rw [hb,ht]⟩

private theorem square_conic_three_factors {P u v Q:ℕ} (hu:0<u) (hodd:Odd P)
    (hc:P.Coprime (u^2)) (h1:P^2+2*(u^2)^2=3*Q^2) (h2:P^2+(u^2)^2=2*v^2) :
    ∃ a b:ℕ, 0<b ∧ 4*v=3*a^2+b^2 ∧ (2*P+b^2=3*a^2 ∨ 2*P+3*a^2=b^2) := by
  have hlt : P<2*v := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    nlinarith only [hp,h2,Nat.pow_pos (n:=4) hu,Nat.zero_le (v^2)]
  let L := 2*v-P
  let R := 2*v+P
  have hL : L+P=2*v := Nat.sub_add_cancel hlt.le
  have hR : R=2*v+P := rfl
  have hd : R-L=2*P := by omega
  have hs : L+R=4*v := by omega
  have hpv : P.Coprime v := by
    apply Nat.coprime_of_dvd
    intro q hq hp hv
    have hrr : q∣2*v^2 := dvd_mul_of_dvd_right (dvd_pow hv (by decide)) 2
    have hU := (Nat.dvd_add_right (dvd_pow hp (by decide : (2:ℕ)≠0))).mp (h2 ▸ hrr)
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hp (hq.dvd_of_dvd_pow hU)) hc
  have cop : L.Coprime R := by
    apply Nat.coprime_of_dvd
    intro q hq hqL hqR
    have hLo : ¬2∣L := by have ho := hodd.not_two_dvd_nat; omega
    have q2 : ¬q∣2 := fun h => hLo ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hqL)
    have qP := (hq.dvd_mul.mp (hd ▸ Nat.dvd_sub hqR hqL)).resolve_left q2
    have qv := (hq.dvd_mul.mp (hs ▸ dvd_add hqL hqR)).resolve_left
      (fun h => q2 (hq.dvd_of_dvd_pow (show q∣2^2 from h)))
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt qP qv) hpv
  have prod : L*R=3*Q^2 := by
    rw [hR]; nlinarith only [h1,h2,congrArg (fun t:ℕ => t*(2*v+P)) hL]
  have h3 := Nat.prime_three.dvd_mul.mp (show 3∣L*R from prod ▸ dvd_mul_right _ _)
  rcases h3 with h3|h3
  · obtain ⟨b,a,hb,ha⟩ := conic_split_three cop.symm ((mul_comm ..).trans prod) h3
    refine ⟨a,b,?_,by omega,Or.inr (by omega)⟩
    by_contra! hb0; have : b=0 := by omega
    rw [this] at hb; norm_num at hb; omega
  · obtain ⟨b,a,hb,ha⟩ := conic_split_three cop prod h3
    refine ⟨a,b,?_,by omega,Or.inl (by omega)⟩
    by_contra! hb0; have : b=0 := by omega
    rw [this] at hb; norm_num at hb; omega

/-- On the primitive intersection of the two conics, a square in the
middle coordinate forces the diagonal. This homogenizes Meyl's
factorization and uses Fermat's theorem on two fourth powers and a square. -/
theorem unramified_square_conic_rigid {P u v Q:ℕ} (hu:0<u) (hodd:Odd P)
    (hc:P.Coprime (u^2)) (h1:P^2+2*(u^2)^2=3*Q^2) (h2:P^2+(u^2)^2=2*v^2) :
    v=u^2 := by
  obtain ⟨a,b,hb,hs,hd⟩ := square_conic_three_factors hu hodd hc h1 h2
  have hdisc : (3*(a:ℤ)^2-3*(b:ℤ)^2)^2=8*((b:ℤ)^4-(u:ℤ)^4) := by
    have norm : (P:ℤ)^2+((u:ℤ)^2)^2=2*(v:ℤ)^2 := by exact_mod_cast h2
    have sum : 4*(v:ℤ)=3*(a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast hs
    have hh := congrArg (fun t:ℤ => t^2) sum
    rcases hd with hd|hd
    · have m : 2*(P:ℤ)+(b:ℤ)^2=3*(a:ℤ)^2 := by exact_mod_cast hd
      have diff : 2*(P:ℤ)=3*(a:ℤ)^2-(b:ℤ)^2 := by linarith only [m]
      have d := congrArg (fun t:ℤ => t^2) diff
      linarith only [norm,hh,d]
    · have m : 2*(P:ℤ)+3*(a:ℤ)^2=(b:ℤ)^2 := by exact_mod_cast hd
      have diff : 2*(P:ℤ)=(b:ℤ)^2-3*(a:ℤ)^2 := by linarith only [m]
      have d := congrArg (fun t:ℤ => t^2) diff
      linarith only [norm,hh,d]
  let T := 3*(a:ℤ)^2-3*(b:ℤ)^2
  have hT : T^2=8*((b:ℤ)^4-(u:ℤ)^4) := hdisc
  have flt : T^4+(4*(b:ℤ)*u)^4=(8*((b:ℤ)^4+(u:ℤ)^4))^2 := by
    rw [show T^4=(T^2)^2 by ring,hT]; ring
  have hzero : T=0 := by by_contra hz; exact not_fermat_42 hz (by positivity) flt
  have ab : a^2=b^2 := by
    have ht : (a:ℤ)^2=(b:ℤ)^2 := by dsimp [T] at hzero; linarith only [hzero]
    exact_mod_cast ht
  have ub : b^4=u^4 := by
    rw [hzero] at hT
    have ht : (b:ℤ)^4=(u:ℤ)^4 := by linarith only [hT]
    exact_mod_cast ht
  have bu := (Nat.pow_left_inj (by decide : (4:ℕ)≠0)).mp ub
  rw [ab,bu] at hs
  omega

end BealLayers


namespace BealLayers

/-- The primitive odd unramified cover has just the diagonal possibility.
This formulation applies to either sign of the lower cube. -/
theorem unramified_quartic_cover_rigid {u v d:ℕ} (hu:0<u) (hd:0<d) (uo:Odd u)
    (u3:¬3∣u) (co:u.Coprime v) (eq:4*v^4=u^8+3*d^2) : d=u^4 := by
  obtain ⟨P,Q,Po,_,_,Cop,conic,norm⟩ := unramified_quartic_conic hd uo u3 co eq
  have vEq := unramified_square_conic_rigid hu Po Cop conic norm
  rw [vEq] at eq
  have dsq : d^2=(u^4)^2 := by nlinarith only [eq]
  exact (Nat.pow_left_inj (by decide : (2:ℕ)≠0)).mp dsq

/-- The primitive ramified octic cover is empty for every value of d. -/
theorem ramified_quartic_cover_empty {u v d:ℕ} (hu:0<u) (v3:¬3∣v)
    (co:u.Coprime v) : 4*v^4≠d^2+243*u^8 := by
  intro eqn
  rcases Nat.even_or_odd u with ue|uo
  · have ud := even_iff_two_dvd.mp ue
    obtain ⟨s,t,hs,ht,_,uk,oct⟩ := even_ramified_cube_gap_octic hu ud v3 co eqn
    have sv : s.Coprime v := co.coprime_dvd_left
      (uk ▸ dvd_mul_of_dvd_right (dvd_mul_right s t) 2)
    have vo := Nat.not_even_iff_odd.mp (fun e : Even v =>
      (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ud (even_iff_two_dvd.mp e)) co)
    have so : Odd s := by
      apply Nat.not_even_iff_odd.mp
      intro e
      have dd := dvd_pow (even_iff_two_dvd.mp e) (by decide : (8:ℕ)≠0)
      exact (vo.pow (n:=2)).not_two_dvd_nat
        (oct ▸ dvd_add dd (show 2∣3888*t^8 from ⟨1944*t^8,by ring⟩))
    have s3 : ¬3∣s := by
      intro h
      apply v3 (Nat.prime_three.dvd_of_dvd_pow (n:=2) ?_)
      exact oct ▸ dvd_add (dvd_pow h (by decide)) (show 3∣3888*t^8 from ⟨1296*t^8,by ring⟩)
    obtain ⟨m,n,mp,np,mn,_,_,left|right⟩ := even_ramified_octic_second_split ht so sv oct
    · obtain ⟨_,_,h,_⟩ := left
      exact no_three_square_between_quartics (x:=n^2) (y:=s) (z:=18*m^4)
        (by positivity) hs (by positivity) (by nlinarith only [h])
    · obtain ⟨_,m3,h,_⟩ := right
      exact ramified_diagonal_impossible np mn so m3 s3 (by nlinarith only [h])
  · obtain ⟨s,t,_,_,_,ust,oct,_⟩ := odd_ramified_cube_gap_octic hu uo v3 co eqn
    rw [ust] at uo
    obtain ⟨so,hto⟩ := Nat.odd_mul.mp uo
    obtain ⟨j,hj⟩ := so
    obtain ⟨k,hk⟩ := hto
    have h := congrArg (fun n:ℕ => (n:ZMod 32)) oct
    rw [hj,hk] at h; push_cast at h
    have odd8 : ∀ t:ZMod 32, (2*t+1)^8=1 := by decide
    rw [odd8,odd8] at h
    exact (by decide : ∀ z:ZMod 32, z^2≠1+243*1) _ h

/-- Primitive positive cubes cannot differ by a fourth power. -/
theorem primitive_cubic_quartic_difference {a b c:ℕ} (ha:0<a) (hb:0<b) (co:a.Coprime c) :
    a^3+b^4≠c^3 := by
  intro eqn
  have ac : a<c := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 3
    have hp := Nat.pow_pos (n:=4) hb
    omega
  obtain ⟨u,v,hu,_,uv,⟨uo,u3,gap,curve,_⟩|⟨v3,_,curve,_⟩⟩ :=
    (cube_gap_quartic_covers_iff hb ac co).mp eqn
  · have r := unramified_quartic_cover_rigid hu (by omega) uo u3 uv curve
    omega
  · exact ramified_quartic_cover_empty hu v3 uv curve

end BealLayers



/- Descent for the positive sum-of-two-cubes chamber. The two factors
are s=a+b and F=a²−ab+b²; using b=a+d keeps every calculation in ℕ. -/

namespace BealLayers

private theorem sum_fourth_factor {s f c : ℕ} (hc : s.Coprime f) (eq : s*f=c^4) :
    ∃ u v : ℕ, s=u^4 ∧ f=v^4 ∧ c=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) eq
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one)
    ((mul_comm ..).trans eq)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (4:ℕ)≠0)).mp ?_⟩
  rw [mul_pow,←hu,←hv,eq]

set_option maxHeartbeats 1500000 in
/-- For strictly ordered positive inputs, a primitive fourth power
equal to a sum of cubes produces the same two quartic covers as the
difference-of-cubes chamber. Here d=b−a and s=a+b. -/
theorem cube_sum_quartic_covers {a b c : ℕ} (ha : 0<a) (ab : a<b) (cop : a.Coprime b)
    (eq : a^3+b^3=c^4) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ u.Coprime v ∧
      ((Odd u ∧ ¬3∣u ∧ a+b=u^4 ∧ 4*v^4=u^8+3*(b-a)^2 ∧ c=u*v) ∨
       (¬3∣v ∧ a+b=27*u^4 ∧ 4*v^4=(b-a)^2+243*u^8 ∧ c=3*u*v)) := by
  let d := b-a
  let s := a+b
  let F := a^2+a*d+d^2
  have bd : b=a+d := by dsimp [d]; omega
  have hd : 0<d := Nat.sub_pos_of_lt ab
  have hs : 0<s := by dsimp [s]; omega
  have hc : 0<c := by
    by_contra! h
    have hh := Nat.pow_pos ha (n:=3)
    rw [show c=0 by omega] at eq; simp at eq; omega
  have sf : s*F=c^4 := by
    dsimp [s,F]; rw [bd] at eq ⊢; nlinarith
  have rel : F+3*a*s=3*a^2+s^2 := by dsimp [s,F]; rw [bd]; ring
  have cv : 4*F=s^2+3*d^2 := by dsimp [s,F]; rw [bd]; ring
  have ac : a.Coprime s := by
    by_contra h
    obtain ⟨q,hq,hqa,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,(Nat.dvd_add_iff_right hqa).mpr hqs⟩) cop
  have shared (q : ℕ) (hq : q.Prime) (hqs : q∣s) (hqf : q∣F) : q=3 := by
    have ht : q∣3*a^2+s^2 := rel ▸ dvd_add hqf (dvd_mul_of_dvd_right hqs _)
    have tmp := (Nat.dvd_add_left (dvd_pow hqs (by decide : (2:ℕ)≠0))).mp ht
    rcases hq.dvd_mul.mp tmp with q3|qa
    · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp q3
    · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hq.dvd_of_dvd_pow qa,hqs⟩) ac)
  by_cases h3 : 3∣s
  · obtain ⟨k,hk⟩ := h3
    have h3s : 3∣s := ⟨k,hk⟩
    have h3f : 3∣F := by
      have hdiv : 3∣3*a^2+s^2 := dvd_add (dvd_mul_right _ _) (dvd_pow h3s (by decide))
      rw [←rel] at hdiv
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h3s (3*a))).mp hdiv
    obtain ⟨G,hG⟩ := h3f
    have hrel : G+3*a*k=a^2+3*k^2 := by rw [hk,hG] at rel; nlinarith
    have n3 : ¬3∣G := by
      intro dd
      have hg : 3∣a^2+3*k^2 := hrel ▸ dvd_add dd (show 3∣3*a*k from ⟨a*k,by ring⟩)
      have qa := (by decide : Nat.Prime 3).dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_right _ _)).mp hg)
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) qa h3s) ac
    have cp : (3*s).Coprime G := by
      by_contra h
      obtain ⟨q,hq,hq3s,hqg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply n3
      have q3 : q=3 := by
        rcases hq.dvd_mul.mp hq3s with hqt|hqs
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqt
        · exact shared q hq hqs (hG ▸ dvd_mul_of_dvd_right hqg _)
      exact q3 ▸ hqg
    have fac : (3*s)*G=c^4 := by rw [←sf,hG]; ring
    obtain ⟨U,v,hU,hv,hc'⟩ := sum_fourth_factor cp fac
    obtain ⟨u,hu⟩ := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hU ▸ dvd_mul_right 3 s)
    have su : s=27*u^4 := by rw [hu] at hU; nlinarith
    have pos : 0<u ∧ 0<v := by
      rw [hu] at hc'
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    have co : u.Coprime v := by
      rw [hU,hv] at cp
      have cp'' : U.Coprime v := by
        simpa only [Nat.coprime_pow_left_iff (by decide : 0<4),Nat.coprime_pow_right_iff (by decide : 0<4)] using cp
      exact cp''.coprime_dvd_left (hu ▸ dvd_mul_left _ _)
    refine ⟨u,v,pos.1,pos.2,co,Or.inr ⟨fun h => n3 (hv ▸ dvd_pow h (by decide)),su,?_,?_⟩⟩
    · change 4*v^4=d^2+243*u^8
      rw [su,hG,hv] at cv; nlinarith
    · rw [hc',hu]
  · have cp : s.Coprime F := by
      by_contra h
      obtain ⟨q,hq,hqs,hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact h3 (shared q hq hqs hqf ▸ hqs)
    obtain ⟨u,v,hu,hv,hc'⟩ := sum_fourth_factor cp sf
    have n3 : ¬3∣u := fun h => h3 (hu ▸ dvd_pow h (by decide))
    have co : u.Coprime v := by
      rw [hu,hv] at cp
      simpa only [Nat.coprime_pow_left_iff (by decide : 0<4),Nat.coprime_pow_right_iff (by decide : 0<4)] using cp
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    have curve : 4*v^4=u^8+3*d^2 := by rw [hu,hv] at cv; nlinarith
    have uo : Odd u := by
      apply Nat.not_even_iff_odd.mp
      intro ev
      obtain ⟨k,hk⟩ := even_iff_two_dvd.mp ev
      have eu : 2∣u := ⟨k,hk⟩
      have vo : Odd v := Nat.not_even_iff_odd.mp (fun e =>
        (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) eu (even_iff_two_dvd.mp e)) co)
      have es : 2∣s := hu ▸ dvd_pow eu (by decide)
      have ed : 2∣d := by
        have hsd : s=2*a+d := by dsimp [s]; rw [bd]; ring
        exact (Nat.dvd_add_iff_right (dvd_mul_right 2 a)).mpr (hsd ▸ es)
      obtain ⟨t,ht⟩ := ed
      have tpos : 0<t := by omega
      apply no_even_unramified_quartic_cover tpos
        (co.coprime_dvd_left (hk ▸ dvd_mul_left _ _)) vo (fun h => n3 (hk ▸ dvd_mul_of_dvd_right h 2))
      rw [ht,hk] at curve; nlinarith
    exact ⟨u,v,pos.1,pos.2,co,Or.inl ⟨uo,n3,hu,curve,hc'⟩⟩

end BealLayers

namespace BealLayers

private theorem ordered_cube_sum_impossible {a b c : ℕ} (ha : 0<a) (ab : a<b)
    (cop : a.Coprime b) : a^3+b^3≠c^4 := by
  intro h
  obtain ⟨u,v,hu,_,uv,⟨uo,u3,s,curve,_⟩|⟨v3,_,curve,_⟩⟩ := cube_sum_quartic_covers ha ab cop h
  · have d := unramified_quartic_cover_rigid hu (Nat.sub_pos_of_lt ab) uo u3 uv curve
    omega
  · exact ramified_quartic_cover_empty hu v3 uv curve

/-- A fourth power cannot be the sum of two positive coprime cubes. -/
theorem primitive_cubic_quartic_sum {a b c : ℕ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) :
    a^3+b^3≠c^4 := by
  rcases lt_trichotomy a b with ab|rfl|ba
  · exact ordered_cube_sum_impossible ha ab cop
  · have one : a=1 := by simpa using cop
    subst a
    intro h
    norm_num at h
    by_cases hc : 2≤c
    · have cl := Nat.pow_le_pow_left hc 4; norm_num at cl; omega
    · interval_cases c <;> norm_num at h
  · rw [add_comm]; exact ordered_cube_sum_impossible hb ba cop.symm

/-- All primitive signed integer solutions of x³+y³=z⁴ have a zero coordinate. -/
theorem signed_primitive_cubic_quartic {x y z : ℤ} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (cop : x.natAbs.Coprime y.natAbs) : x^3+y^3≠z^4 := by
  intro eqn
  have pos (t : ℤ) (nz : t≠0) : 0<t.natAbs := Int.natAbs_pos.mpr nz
  have sg (t : ℤ) : t=(t.natAbs:ℤ) ∨ t= -(t.natAbs:ℤ) := by omega
  have z4 : z^4=(z.natAbs:ℤ)^4 := by
    rcases sg z with h|h
    · exact congrArg (fun t:ℤ => t^4) h
    · calc
        z^4 = (-(z.natAbs:ℤ))^4 := congrArg (fun t:ℤ => t^4) h
        _ = _ := by ring
  rw [z4] at eqn
  have ax := pos x hx
  have ay := pos y hy
  have az := pos z hz
  rcases sg x with ex|ex <;> rcases sg y with ey|ey <;> rw [ex,ey] at eqn
  · exact primitive_cubic_quartic_sum ax ay cop (by exact_mod_cast eqn)
  · apply primitive_cubic_quartic_difference ay az cop.symm
    exact_mod_cast (show (y.natAbs:ℤ)^3+(z.natAbs:ℤ)^4=(x.natAbs:ℤ)^3 by nlinarith only [eqn])
  · apply primitive_cubic_quartic_difference ax az cop
    exact_mod_cast (show (x.natAbs:ℤ)^3+(z.natAbs:ℤ)^4=(y.natAbs:ℤ)^3 by nlinarith only [eqn])
  · have p : (0:ℤ)<(z.natAbs:ℤ)^4 := by positivity
    have u : (0:ℤ)≤(x.natAbs:ℤ)^3 := by positivity
    have v : (0:ℤ)≤(y.natAbs:ℤ)^3 := by positivity
    nlinarith only [eqn,p,u,v]

end BealLayers

namespace BealLayers.LocalGlobal

/-- For a positive primitive sum of cubes whose linear factor is a power
of a single prime other than 3, every output exponent above two is a
prime at least five or twice that prime. -/
theorem unramified_prime_power_line_exponent_shape {U V C r ℓ t : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r)
    (lp : ℓ.Prime) (l3 : ℓ≠3) (lf : U+V=ℓ^t) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧ (r=p ∨ r=2*p) := by
  have cp : 0<C := by
    by_contra! h
    rw [Nat.le_zero.mp h,zero_pow (by omega : r≠0)] at eq
    have hp := pow_pos up 3
    omega
  have no3 : ¬3∣r := by
    rintro ⟨s,hs⟩
    apply fermatLastTheoremThree U V (C^s) up.ne' vp.ne' (pow_ne_zero _ cp.ne')
    rw [eq,hs,mul_comm 3 s,pow_mul]
  have no4 : ¬4∣r := by
    rintro ⟨s,hs⟩
    apply BealLayers.primitive_cubic_quartic_sum up vp co (c:=C^s)
    rw [eq,hs,mul_comm 4 s,pow_mul]
  obtain ⟨m,mg,mr,shape,m2⟩ :
      ∃ m : ℕ, (1 < m) ∧ (m ∣ r) ∧ (r=m ∨ r=2*m) ∧ ¬(2 ∣ m) := by
    by_cases ev : 2∣r
    · obtain ⟨s,hs⟩ := ev
      exact ⟨s,by omega,hs ▸ dvd_mul_left _ _,Or.inr hs,by omega⟩
    · exact ⟨r,by omega,dvd_rfl,Or.inl rfl,ev⟩
  have prime_bound (j : ℕ) (jp : j.Prime) (jd : j ∣ m) : 5≤j := by
    have two : j≠2 := fun h => m2 (h ▸ jd)
    have three : j≠3 := fun h => no3 ((h ▸ jd).trans mr)
    have := jp.two_le
    have := Nat.odd_iff.mp (jp.odd_of_ne_two two)
    omega
  obtain ⟨p,pp,pm⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have pg := prime_bound p pp pm
  obtain ⟨k,pk⟩ := pm
  have k1 : k=1 := by
    by_contra ne
    obtain ⟨q,qq,qk⟩ := Nat.exists_prime_and_dvd ne
    have qm : q∣m := pk ▸ dvd_mul_of_dvd_right qk p
    have pqm : p*q ∣ m := pk ▸ Nat.mul_dvd_mul_left p qk
    exact unramified_prime_power_line_no_composite_pair up vp co (by omega : 0<r)
      lp l3 lf pp pg qq (prime_bound q qq qm) (pqm.trans mr) eq
  rw [k1,mul_one] at pk
  exact ⟨p,pp,pg,pk ▸ shape⟩

end BealLayers.LocalGlobal

namespace BealLayers.QuinticCubes

private def ramifiedResidue (z : E) : ZMod 3 := z.re + (z.im : ZMod 3)

private theorem ramifiedResidue_mul (u v : E) :
    ramifiedResidue (u*v)=ramifiedResidue u * ramifiedResidue v := by
  simp only [ramifiedResidue,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  push_cast
  have three : (3:ZMod 3)=0 := by decide
  linear_combination (norm := (ring_nf; simp [three]))

private theorem ramifiedResidue_pow (z : E) (n : ℕ) :
    ramifiedResidue (z^n)=(ramifiedResidue z)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; decide
  | succ n ih => rw [pow_succ,pow_succ,ramifiedResidue_mul,ih]

/-- The integral quotient of the imaginary coordinate in a positive power
reduces to the formal derivative at the repeated root of the Eisenstein
polynomial in characteristic three. -/
theorem eis_im_power_residue (z : E) (n : ℕ) :
    ∃ s : ℤ, (z^(n+1)).im = z.im*s ∧
      (s:ZMod 3) = (n+1:ℕ) * ((z.re:ZMod 3)+z.im)^n := by
  induction n with
  | zero => exact ⟨1,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨s,im,modu⟩:=ih
    refine ⟨(z^(n+1)).re+(z.re-z.im)*s,?_,?_⟩
    · rw [pow_succ z (n+1),QuadraticAlgebra.im_mul,im]
      ring
    · have red := ramifiedResidue_pow z (n+1)
      unfold ramifiedResidue at red
      rw [im] at red
      push_cast at red modu ⊢
      let c : ZMod 3 := (z.re:ZMod 3)+z.im
      change (s:ZMod 3)=((n:ZMod 3)+1)*c^n at modu
      change ((z^(n+1)).re:ZMod 3)+(z.im:ZMod 3)*s=c^(n+1) at red
      change ((z^(n+1)).re:ZMod 3)+((z.re:ZMod 3)-z.im)*s=(((n:ZMod 3)+1)+1)*c^(n+1)
      rw [pow_succ c n] at red ⊢
      have three : (3:ZMod 3)=0 := by decide
      dsimp [c] at red modu ⊢
      linear_combination (norm := (ring_nf; try simp [three])) red + ((z.re:ZMod 3)+z.im)*modu

theorem eis_three_pow_dvd_im_pow_iff (z : E) {n : ℕ} (hn : ¬3∣n)
    (hz : ¬(3:ℤ)∣z.norm) (k : ℕ) : ((3:ℤ)^k∣(z^n).im) ↔ ((3:ℤ)^k∣z.im) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by rintro rfl; simp at hn)
  obtain ⟨s,im,red⟩:=eis_im_power_residue z j
  have nz : ((z.re:ZMod 3)+z.im) ≠ 0 := by
    intro e
    apply hz
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [eis_norm]
    push_cast
    have three : (3:ZMod 3)=0 := by decide
    linear_combination (norm := (ring_nf; simp [three])) ((z.re:ZMod 3)+z.im)*e
  have nr := mt (ZMod.natCast_eq_zero_iff (j+1) 3).mp hn
  have clean : ¬(3:ℤ)∣s := by
    intro dv
    have sm := (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mpr dv
    exact (mul_ne_zero nr (pow_ne_zero _ nz)) (red.symm.trans sm)
  have prime3 : Prime (3:ℤ) := by norm_num
  have cop : IsCoprime ((3:ℤ)^k) s := (prime3.coprime_iff_not_dvd.mpr clean).pow_left
  rw [im]
  exact ⟨cop.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h s⟩

/-- If the power has imaginary coordinate of absolute value three to the t,
then the root's imaginary coordinate has exactly three-adic order t. -/
theorem eis_im_three_order_of_power (z : E) {n t : ℕ} (hn : ¬3∣n)
    (hz : ¬(3:ℤ)∣z.norm) (im : (z^n).im.natAbs=3^t) :
    padicValNat 3 z.im.natAbs=t := by
  have orders (k : ℕ) : 3^k∣z.im.natAbs ↔ k≤t := by
    have trans : 3^k∣(z^n).im.natAbs ↔ 3^k∣z.im.natAbs := by
      simpa only [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,show (3:ℤ).natAbs=3 by rfl]
        using eis_three_pow_dvd_im_pow_iff z hn hz k
    rw [im,Nat.pow_dvd_pow_iff_le_right (by decide : 1<3)] at trans
    exact trans.symm
  have nn : z.im.natAbs≠0 := by
    intro e
    have := (orders (t+1)).mp (e ▸ dvd_zero _)
    omega
  apply Nat.le_antisymm
  · exact (orders _).mp ((padicValNat_dvd_iff_le nn).mpr le_rfl)
  · exact (padicValNat_dvd_iff_le nn).mp ((orders _).mpr le_rfl)

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The normalized ramified Eisenstein power underlying a positive sum of cubes. -/
structure RamifiedPowerLayer (x y b n : ℕ) where
  u : ℕ
  v : ℕ
  z : E
  u_pos : 0<u
  v_pos : 0<v
  three_u : 3∣u
  cop : u.Coprime v
  base : b=u*v
  linear : 3*(x+y)=u^n
  quadratic : (x:ℤ)^2-x*y+(y:ℤ)^2=3*(v:ℤ)^n
  small : v≤u^2
  norm : z.norm=(v:ℤ)
  imaginary : (u:ℤ)^n= -9*(z^n).im

theorem ramified_power_layer {x y b n : ℕ} (xp : 0<x) (yp : 0<y) (bp : 0<b)
    (xy : x.Coprime y) (eq : x^3+y^3=b^n) (ram : 3∣x+y) (nc : n.Coprime 6) (odd : Odd n) :
    Nonempty (RamifiedPowerLayer x y b n) := by
  obtain ⟨j,hj⟩ := ram
  let γ : E := ⟨(x:ℤ)-2*j,-(j:ℤ)⟩
  let F := γ.norm.natAbs
  have fi : (F:ℤ)=γ.norm := Int.natAbs_of_nonneg (eis_norm_nonneg _)
  have form : (F:ℤ)=(x:ℤ)^2-3*x*j+3*(j:ℤ)^2 := by rw [fi,eis_norm]; dsimp [γ]; ring
  have lin : (x:ℤ)+y=3*j := by exact_mod_cast hj
  have quad : (x:ℤ)^2-x*y+(y:ℤ)^2=3*F := by
    rw [form]
    linear_combination ((y:ℤ)-2*x+3*j)*lin
  have df : (9*j).Coprime F := by
    by_contra hh
    obtain ⟨q,qp,qd,qf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have qj : q∣3*j := by
      rw [show 9*j=3*(3*j) by ring] at qd
      rcases qp.dvd_mul.mp qd with d|d
      · exact dvd_mul_of_dvd_left d _
      · exact d
    have qji : (q:ℤ)∣3*(j:ℤ) := by exact_mod_cast qj
    have qfi : (q:ℤ)∣(F:ℤ) := by exact_mod_cast qf
    let : Fact q.Prime := ⟨qp⟩
    have jq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qji
    have fq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qfi
    have frm := congrArg (fun a:ℤ => (a:ZMod q)) form
    push_cast at jq fq frm
    have xzero : (x:ZMod q)^2=0 := by linear_combination fq-frm+((x:ZMod q)-(j:ZMod q))*jq
    have qx := (ZMod.natCast_eq_zero_iff _ _).mp (show (x:ZMod q)=0 by simpa using xzero)
    have qy := (Nat.dvd_add_right qx).mp (show q∣x+y from hj ▸ qj)
    exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt qx qy) xy
  have prod : (9*j)*F=b^n := by
    have eqi : (x:ℤ)^3+(y:ℤ)^3=(b:ℤ)^n := by exact_mod_cast eq
    exact_mod_cast (show (9*(j:ℤ))*F=(b:ℤ)^n by
      linear_combination eqi-(x+y)*quad-3*(F:ℤ)*lin)
  have nn : n≠0 := by obtain ⟨e,h⟩ := odd; omega
  obtain ⟨u,du⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr df.gcd_eq_one) prod
  obtain ⟨v,dv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr df.symm.gcd_eq_one)
    ((mul_comm ..).trans prod)
  have bv : b=u*v := (Nat.pow_left_inj nn).mp (by rw [mul_pow,←du,←dv,prod])
  have uv : u.Coprime v := by
    by_contra hh
    obtain ⟨q,qp,qu,qv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt (du ▸ dvd_pow qu nn) (dv ▸ dvd_pow qv nn)) df
  have zn : γ.norm=(v:ℤ)^n := fi.symm.trans (by exact_mod_cast dv)
  have fac : γ*star γ=(v:E)^n := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,zn,map_pow,map_natCast]
  have diff : (γ-star γ)^2= -(3*(j:ℕ)^2:E) := by
    ext <;> simp [γ,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.star_mk,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,
      show (3:E).re=3 by decide,show (3:E).im=0 by decide] <;> ring
  have cp : (3*j^2).Coprime F := (df.pow_left 2).of_dvd_left ⟨27,by ring⟩
  have cop : IsRelPrime γ (star γ) := by
    intro g g1 g2
    have A : g∣(v:E)^n := fac ▸ dvd_mul_of_dvd_left g1 _
    have D := dvd_pow (dvd_sub g1 g2) (by decide : (2:ℕ)≠0)
    rw [diff,dvd_neg] at D
    have h : IsCoprime (3*(j:E)^2) ((v:E)^n) := by
      rw [dv] at cp
      exact_mod_cast cp.cast (R:=E)
    exact h.isRelPrime D A
  obtain ⟨z,hz⟩ := eis_root_of_coprime_six nc cop fac
  have nor : z.norm=(v:ℤ) := by rw [←hz,map_pow] at zn; exact odd.pow_injective zn
  have ui : 3*(x+y)=u^n := by rw [hj,←du]; ring
  have vi : (x:ℤ)^2-x*y+(y:ℤ)^2=3*(v:ℤ)^n := quad.trans (by rw [dv,Nat.cast_pow])
  have small : v≤u^2 := by
    by_contra! neg
    have strict := Nat.pow_lt_pow_left neg nn
    rw [pow_right_comm,←ui] at strict
    have lt : (3*((x:ℤ)+y))^2 < (v:ℤ)^n := by exact_mod_cast strict
    nlinarith [sq_nonneg ((x:ℤ)+y),mul_nonneg (show 0≤(x:ℤ) by positivity) (show 0≤(y:ℤ) by positivity)]
  refine ⟨⟨u,v,z,Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
    Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
    Nat.prime_three.dvd_of_dvd_pow (show 3∣u^n by rw [←ui]; exact dvd_mul_right _ _),
    uv,bv,ui,vi,small,nor,?_⟩⟩
  rw [hz]
  change (u:ℤ)^n= -9 * -(j:ℤ)
  have eqi : 9*(j:ℤ)=(u:ℤ)^n := by exact_mod_cast du
  linarith

end BealLayers.QuinticCubes

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- For any multiple 3^t M of 3, the Eisenstein root has unit norm at 3
and its nth power has imaginary coefficient exactly -3^(t-1) M. -/
theorem cubic_ramified_eisenstein_extract_general {U V C r n t M : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (tg : 1≤t) (lf : U+V=3^t*M)
    (rp : 0<r) (eq : U^3+V^3=C^r) (np : n.Prime) (ng : 5≤n) (nr : n∣r) :
    ∃ (z : E) (v : ℕ), 0<v ∧ ¬3∣v ∧ z.norm=(v:ℤ) ∧
      (z^n).im = -((3:ℤ)^(t-1)*(M:ℤ)) ∧
      (U:ℤ)^2-(U:ℤ)*V+(V:ℤ)^2 = 3*(v:ℤ)^n := by
  have cp : 0<C := by
    by_contra! h
    have zz : C=0 := by omega
    rw [zz,zero_pow rp.ne'] at eq
    have hp := Nat.pow_pos up (n:=3)
    omega
  have eqn : U^3+V^3=(C^(r/n))^n := by
    rwa [← pow_mul, Nat.div_mul_cancel nr]
  have nc : n.Coprime 6 := np.coprime_iff_not_dvd.mpr (by
    intro div
    rw [show 6=2*3 by decide] at div
    rcases np.dvd_mul.mp div with h | h
    · have := Nat.le_of_dvd (by decide : 0<2) h
      omega
    · have := Nat.le_of_dvd (by decide : 0<3) h
      omega)
  have no := np.odd_of_ne_two (by omega)
  have dl : 3∣U+V := lf ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) M
  obtain ⟨s⟩ := ramified_power_layer up vp (pow_pos cp _) co eqn dl nc no
  have nv : ¬3∣s.v := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) s.three_u h) s.cop
  have hL : 3*(U+V)=9*3^(t-1)*M := by
    rw [lf]
    have e : (3:ℕ)^t=3*3^(t-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1≤t)]
    rw [e]
    ring
  have power : s.u^n=9*3^(t-1)*M := s.linear.symm.trans hL
  have powerZ : (s.u:ℤ)^n=9*(3:ℤ)^(t-1)*M := by exact_mod_cast power
  have im := s.imaginary
  exact ⟨s.z,s.v,s.v_pos,nv,s.norm,by linarith only [im,powerZ],s.quadratic⟩

/-- On the pure 3-power line the distinguished coefficient has absolute
value exactly 3^(t-1). -/
theorem cubic_three_power_eisenstein_extract {U V C r n t : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (tg : 2≤t) (lf : U+V=3^t)
    (rp : 0<r) (eq : U^3+V^3=C^r) (np : n.Prime) (ng : 5≤n) (nr : n∣r) :
    ∃ (z : E) (v : ℕ), 0<v ∧ ¬3∣v ∧ z.norm=(v:ℤ) ∧
      (z^n).im = -((3^(t-1) : ℕ):ℤ) ∧
      (U:ℤ)^2-(U:ℤ)*V+(V:ℤ)^2 = 3*(v:ℤ)^n := by
  simpa using cubic_ramified_eisenstein_extract_general (M:=1) up vp co (by omega : 1≤t)
    (by simpa using lf) rp eq np ng nr

end BealLayers.LocalGlobal

/- Linear factors of sums of powers with an odd common input index. -/

namespace BealLayers.LocalGlobal

private theorem odd_dyadic_lte {U V d : ℕ} (up : 0 < U) (od : Odd d)
    (sd : 2 ∣ U+V) (nu : ¬ 2 ∣ U) :
    padicValNat 2 (U^d+V^d) = padicValNat 2 (U+V) := by
  have sz : (2:ℤ) ∣ (U:ℤ)-(-(V:ℤ)) := by simpa using (Int.natCast_dvd_natCast.mpr sd)
  have uz : ¬(2:ℤ) ∣ (U:ℤ) := by exact_mod_cast nu
  have dz : ¬(2:ℤ) ∣ (d:ℤ) := by exact_mod_cast od.not_two_dvd_nat
  have e := emultiplicity_pow_sub_pow_of_prime Int.prime_two sz uz dz
  rw [od.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at e
  rw [← Nat.cast_inj (R := ℕ∞), padicValNat_eq_emultiplicity (show U^d+V^d≠0 by positivity),
    padicValNat_eq_emultiplicity (show U+V≠0 by positivity)]
  rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity (a:=2) (b:=U+V)]
  exact_mod_cast e

/-- Exact output order at all primes of the linear factor, including 2. -/
theorem odd_linear_multiplicity {U V d p : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (hp : p.Prime) (ps : p ∣ U+V) :
    (U^d+V^d).factorization p = (U+V).factorization p + d.factorization p := by
  have nu : ¬ p ∣ U := fun pu => hp.not_dvd_one <|
    co.gcd_eq_one ▸ Nat.dvd_gcd pu ((Nat.dvd_add_right pu).mp ps)
  let : Fact p.Prime := ⟨hp⟩
  simp only [Nat.factorization_def _ hp]
  rcases eq_or_ne p 2 with rfl | pn
  · rw [padicValNat.eq_zero_of_not_dvd od.not_two_dvd_nat, add_zero]
    exact odd_dyadic_lte up od ps nu
  · exact padicValNat.pow_add_pow (hp.odd_of_ne_two pn) ps nu od

/-- The part of a number on a specified finite set of primes. -/
def primePart (S : Finset ℕ) (n : ℕ) : ℕ := ∏ p ∈ S, p ^ n.factorization p

theorem primePart_dvd (S : Finset ℕ) {n : ℕ} (hn : 0 < n) : primePart S n ∣ n := by
  have eq : primePart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p := by
    unfold primePart
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro p ps pn
    have no : p ∉ n.primeFactors := fun z => pn (Finset.mem_inter.mpr ⟨ps,z⟩)
    have zer : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using no)
    simp [zer]
  rw [eq]
  calc
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset (S ∩ n.primeFactors) n.primeFactors _ Finset.inter_subset_right
    _ = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm

/-- Multiplication by exactly the part of d supported on U+V turns the
linear factor into an rth power. The recovered root divides the original C. -/
theorem odd_linear_twisted_power {U V d C r : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (cp : 0 < C) (eq : U^d+V^d=C^r) :
    (U+V) * primePart (U+V).primeFactors d = (primePart (U+V).primeFactors C)^r ∧
    primePart (U+V).primeFactors d ∣ d ∧ primePart (U+V).primeFactors C ∣ C := by
  refine ⟨?_, primePart_dvd _ od.pos, primePart_dvd _ cp⟩
  let S := (U+V).primeFactors
  have linear : U+V = ∏ p ∈ S, p ^ (U+V).factorization p :=
    Nat.prod_primeFactors_pow_factorization (by positivity)
  calc
    _ = (∏ p ∈ S, p ^ (U+V).factorization p) * (∏ p ∈ S, p ^ d.factorization p) :=
      congrArg (· * primePart S d) linear
    _ = ∏ p ∈ S, (p ^ C.factorization p)^r := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p ps
      have e := odd_linear_multiplicity up co od (Nat.prime_of_mem_primeFactors ps) (Nat.dvd_of_mem_primeFactors ps)
      rw [eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at e
      rw [← pow_add, ← pow_mul, ← e, mul_comm r]
    _ = _ := Finset.prod_pow ..

theorem mixed_odd_linear_twist {A B i j d C r : ℕ} (ap : 0 < A) (co : A.Coprime B)
    (di : d ∣ i) (dj : d ∣ j) (od : Odd d) (cp : 0 < C) (eq : A^i+B^j = C^r) :
    let L := A^(i/d)+B^(j/d)
    L * primePart L.primeFactors d = (primePart L.primeFactors C)^r ∧
    primePart L.primeFactors d ∣ d ∧ primePart L.primeFactors C ∣ C := by
  exact odd_linear_twisted_power (pow_pos ap _) ((co.pow_left _).pow_right _) od cp
    (by rwa [← pow_mul, ← pow_mul, Nat.div_mul_cancel di, Nat.div_mul_cancel dj])

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

theorem linear_order_bound {U V C r d p : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (hp : p.Prime) (pl : p ∣ U+V) (eq : U^d+V^d=C^r) :
    r ∣ (U+V).factorization p + d.factorization p ∧
    r ≤ (U+V).factorization p + d.factorization p := by
  have e := odd_linear_multiplicity up co od hp pl
  rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at e
  have div : r ∣ (U+V).factorization p + d.factorization p := ⟨_, e.symm⟩
  exact ⟨div,Nat.le_of_dvd (Nat.add_pos_left (hp.factorization_pos_of_dvd (by positivity) pl) _) div⟩

/-- The rth power of the squarefree kernel of the linear factor divides the
linear factor times the common odd index. -/
theorem linear_radical_power_dvd {U V C r d : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (cp : 0 < C) (eq : U^d+V^d=C^r) :
    (∏ p ∈ (U+V).primeFactors, p)^r ∣ (U+V)*d := by
  obtain ⟨tw,ed,_⟩ := odd_linear_twisted_power up co od cp eq
  have incl : (∏ p ∈ (U+V).primeFactors,p) ∣ primePart (U+V).primeFactors C := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p pp
    have prime := Nat.prime_of_mem_primeFactors pp
    have pl := Nat.dvd_of_mem_primeFactors pp
    have pc : p ∣ C := prime.dvd_of_dvd_pow (eq ▸ pl.trans (od.nat_add_dvd_pow_add_pow U V))
    exact dvd_pow_self _ (prime.factorization_pos_of_dvd cp.ne' pc).ne'
  have stretch := pow_dvd_pow_of_dvd incl r
  rw [← tw] at stretch
  exact stretch.trans (Nat.mul_dvd_mul_left _ ed)

theorem squarefree_linear_power_dvd_index {U V C r d : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (cp : 0 < C) (rp : 0 < r) (eq : U^d+V^d=C^r)
    (sf : Squarefree (U+V)) : (U+V)^(r-1) ∣ d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
  have h := linear_radical_power_dvd up co od cp eq
  rw [Nat.prod_primeFactors_of_squarefree sf, pow_succ'] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<U+V) h

theorem squarefree_index_forces_repeated_linear_prime {U V C r d : ℕ} (up : 0 < U)
    (vp : 0 < V) (co : U.Coprime V) (od : Odd d) (ds : Squarefree d) (rg : 3 ≤ r)
    (eq : U^d+V^d=C^r) : ¬Squarefree (U+V) := by
  intro sf
  obtain ⟨p,hp,pl⟩ := Nat.exists_prime_and_dvd (show U+V≠1 by omega)
  have b := (linear_order_bound up co od hp pl eq).2
  rw [Nat.factorization_eq_one_of_squarefree sf hp pl] at b
  have lim := ds.natFactorization_le_one p
  omega

/-- Applies to a mixed signature as soon as the two input exponents have any
odd squarefree common divisor. -/
theorem mixed_squarefree_linear_impossible {A B i j C r d : ℕ} (ap : 0 < A) (bp : 0 < B)
    (co : A.Coprime B) (di : d ∣ i) (dj : d ∣ j) (od : Odd d) (ds : Squarefree d)
    (rg : 3 ≤ r) (eq : A^i+B^j=C^r) : ¬Squarefree (A^(i/d)+B^(j/d)) := by
  exact squarefree_index_forces_repeated_linear_prime (pow_pos ap _) (pow_pos bp _)
    ((co.pow_left _).pow_right _) od ds rg
    (by rwa [← pow_mul, ← pow_mul, Nat.div_mul_cancel di, Nat.div_mul_cancel dj])

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

theorem squarefree_index_linear_orders {U V C r d : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (ds : Squarefree d) (eq : U^d+V^d=C^r) :
    (∀ p ∈ (U+V).primeFactors, p^(r-1) ∣ U+V ∧ (¬p ∣ d → p^r ∣ U+V)) ∧
    (∏ p ∈ (U+V).primeFactors, p)^(r-1) ∣ U+V := by
  have line (p : ℕ) (hp : p ∈ (U+V).primeFactors) :
      r-1 ≤ (U+V).factorization p ∧ (¬p ∣ d → r ≤ (U+V).factorization p) := by
    have hi := (linear_order_bound up co od (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) eq).2
    have lim := ds.natFactorization_le_one p
    exact ⟨by omega, fun nd => by simpa [Nat.factorization_eq_zero_of_not_dvd nd] using hi⟩
  constructor
  · intro p hp
    have iff (k : ℕ) := (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (k := k) (show U+V≠0 by positivity)
    exact ⟨(iff _).mpr (line p hp).1, fun nd => (iff _).mpr ((line p hp).2 nd)⟩
  · calc
      _ = ∏ p ∈ (U+V).primeFactors, p^(r-1) := (Finset.prod_pow ..).symm
      _ ∣ ∏ p ∈ (U+V).primeFactors, p^(U+V).factorization p :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow _ (line p hp).1
      _ = _ := (Nat.prod_primeFactors_pow_factorization (by positivity)).symm

private theorem primePart_inter (S : Finset ℕ) (n : ℕ) :
    primePart S n = ∏ p ∈ n.primeFactors ∩ S, p^n.factorization p := by
  unfold primePart
  symm
  apply Finset.prod_subset Finset.inter_subset_right
  intro p ps pn
  have no : p ∉ n.primeFactors := fun z => pn (Finset.mem_inter.mpr ⟨z,ps⟩)
  have zero : n.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using no)
  simp [zero]

private theorem primePart_squarefree {L d : ℕ} (lp : 0 < L) (ds : Squarefree d) :
    primePart L.primeFactors d = L.gcd d := by
  have gs := ds.squarefree_of_dvd (Nat.gcd_dvd_right L d)
  rw [primePart_inter, ← Nat.prod_primeFactors_of_squarefree gs, Nat.primeFactors_gcd lp.ne' ds.ne_zero,
      Finset.inter_comm L.primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  have pd := (Finset.mem_inter.mp hp).1
  rw [Nat.factorization_eq_one_of_squarefree ds (Nat.prime_of_mem_primeFactors pd) (Nat.dvd_of_mem_primeFactors pd), pow_one]

private theorem primePart_split {L C : ℕ} (lp : 0 < L) (cp : 0 < C) :
    ∃ t : ℕ, C=primePart L.primeFactors C*t ∧ L.Coprime t := by
  let S := C.primeFactors \ L.primeFactors
  refine ⟨∏ p ∈ S, p^C.factorization p,?_,?_⟩
  · rw [primePart_inter,Finset.prod_inter_mul_prod_sdiff]
    exact Nat.prod_primeFactors_pow_factorization cp.ne'
  · apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨pc,pl⟩ := Finset.mem_sdiff.mp hp
    have prime := Nat.prime_of_mem_primeFactors pc
    exact (prime.coprime_iff_not_dvd.mpr (fun dv => pl (prime.mem_primeFactors dv lp.ne'))).symm.pow_right _

/-- The full split at a squarefree odd index. Writing L=U+V and g=gcd(L,d),
the complementary quotient is g times an rth power coprime to L. -/
theorem squarefree_index_exact_split {U V d C r : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (ds : Squarefree d) (cp : 0 < C) (rp : 0 < r) (eq : U^d+V^d=C^r) :
    let L := U+V
    let g := L.gcd d
    ∃ w t : ℕ, L=g^(r-1)*w^r ∧ U^d+V^d=L*(g*t^r) ∧ C=g*w*t ∧ L.Coprime t := by
  let L := U+V
  let g := L.gcd d
  let R := primePart L.primeFactors C
  have lp : 0<L := by dsimp [L]; positivity
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ lp
  have gs : Squarefree g := ds.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  have lw : L*g=R^r := by
    simpa only [L,g,R,primePart_squarefree lp ds] using (odd_linear_twisted_power up co od cp eq).1
  obtain ⟨t,ct,sep⟩ := primePart_split lp cp
  have gr : g ∣ R := (gs.dvd_pow_iff_dvd rp.ne').mp (lw ▸ dvd_mul_left _ _)
  obtain ⟨w,hw⟩ := gr
  refine ⟨w,t,?_,?_,?_,sep⟩
  · apply Nat.eq_of_mul_eq_mul_left gp
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
    change g*L=g*(g^n*w^(n+1))
    rw [mul_comm g L, lw, hw, mul_pow, pow_succ' g, mul_assoc]
  · calc
      _ = (R*t)^r := by rw [eq,← ct]
      _ = L*(g*t^r) := by rw [mul_pow,← lw,mul_assoc]
  · change C = g*w*t
    exact ct.trans (congrArg (·*t) hw)

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- With exactly two prime divisors of the output, one supplies the linear
factor and the other supplies the cyclotomic factor, up to their common
divisor with the index. The latter prime is 1 modulo twice the index. -/
theorem two_prime_odd_layer {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d + V^d = C^r) (card : C.primeFactors.card = 2) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < a ∧ 0 < b ∧ C = p^a * q^b ∧
      (U+V) * (U+V).gcd d = p^(r*a) ∧
      (U^d+V^d)/(U+V) = (U+V).gcd d * q^(r*b) ∧ 2*d ∣ q-1 := by
  have cp : 0 < C := by
    by_contra! hz
    have z : C = 0 := by omega
    simp [z] at card
  obtain ⟨q, qq, qc, qn⟩ := OMA.R_BealConjecture_beal_conjecture_R3.exists_new_prime up vp co od dg (by omega) eq
  obtain ⟨p, pp, pl⟩ := Nat.exists_prime_and_dvd (show U+V ≠ 1 by omega)
  have lifts {s : ℕ} (sp : s.Prime) (sl : s ∣ U+V) : s ∣ C :=
    sp.dvd_of_dvd_pow (eq ▸ sl.trans (od.nat_add_dvd_pow_add_pow U V) : s ∣ C^r)
  have pc := lifts pp pl
  have pq : p ≠ q := fun h => qn (h ▸ pl)
  have pc' := pp.mem_primeFactors pc cp.ne'
  have qc' := qq.mem_primeFactors qc cp.ne'
  have sc : C.primeFactors = {p,q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      rcases Finset.mem_insert.mp hs with h | h
      · simpa [h] using pc'
      · simpa [Finset.mem_singleton.mp h] using qc'
    · simp [pq, card]
  have sl : (U+V).primeFactors = {p} := by
    ext s
    constructor
    · intro hs
      have sp := Nat.prime_of_mem_primeFactors hs
      have sd := Nat.dvd_of_mem_primeFactors hs
      have sm := sp.mem_primeFactors (lifts sp sd) cp.ne'
      rw [sc, Finset.mem_insert, Finset.mem_singleton] at sm
      rcases sm with rfl | rfl
      · simp
      · exact (qn sd).elim
    · intro hs
      obtain rfl := Finset.mem_singleton.mp hs
      exact pp.mem_primeFactors pl (by omega)
  let a := C.factorization p
  let b := C.factorization q
  have ap : 0 < a := (pp.dvd_iff_one_le_factorization cp.ne').mp pc
  have bp : 0 < b := (qq.dvd_iff_one_le_factorization cp.ne').mp qc
  have facC : C = p^a * q^b := by
    simpa [sc, pq, a, b] using Nat.prod_primeFactors_pow_factorization cp.ne'
  have mark : primePart (U+V).primeFactors d = (U+V).gcd d := by
    by_cases e : p = d
    · subst d
      simp [primePart, sl, pp.factorization_self, Nat.gcd_eq_right pl]
    · have npd : ¬ p ∣ d := fun h => e ((Nat.prime_dvd_prime_iff_eq pp dp).mp h)
      have ndl : ¬ d ∣ U+V := by
        intro h
        have hh := dp.mem_primeFactors h (show U+V ≠ 0 by omega)
        rw [sl] at hh
        exact e (Finset.mem_singleton.mp hh).symm
      have gg := (dp.coprime_iff_not_dvd.mpr ndl).symm.gcd_eq_one
      simp [primePart, sl, gg, Nat.factorization_eq_zero_of_not_dvd npd]
  have root : primePart (U+V).primeFactors C = p^a := by simp [primePart, sl, a]
  have lw := (odd_linear_twisted_power up co od cp eq).1
  rw [mark, root, ← pow_mul, mul_comm a r] at lw
  have prodEq : U^d+V^d = (U+V) * ((U+V).gcd d * q^(r*b)) := calc
    _ = C^r := eq
    _ = p^(r*a) * q^(r*b) := by
      nth_rw 1 [facC]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a r, mul_comm b r]
    _ = _ := by rw [← lw, mul_assoc]
  have qu : (U^d+V^d)/(U+V) = (U+V).gcd d * q^(r*b) := by
    rw [prodEq, Nat.mul_div_cancel_left _ (show 0 < U+V by omega)]
  have qsum : q ∣ U^d+V^d := eq.symm ▸ (dvd_pow qc (by omega : r ≠ 0))
  have qm := OMA.R_BealConjecture_beal_conjecture_R3.new_prime_congruence (k := 0) dp od qq co
    (by simpa using qsum) (by simpa using qn)
  exact ⟨p, q, a, b, pp, qq, pq, ap, bp, facC, lw, qu, by simpa using qm⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem unit_factor_of_three_power {A n : ℕ} (dv : A ∣ 3^n)
    (nd : ¬3 ∣ A) : A=1 := by
  obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dv
  by_cases kz : k=0
  · simpa [kz] using eq
  · exact (nd (eq ▸ dvd_pow_self 3 kz)).elim

private theorem cubic_ramified_ordered {U V t W : ℕ} (up : 0 < U) (uv : U ≤ V)
    (co : U.Coprime V) (tg : 2 ≤ t) (lf : U+V=3^t) :
    U^3+V^3 ≠ 3*(U+V)*W^2 := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le uv
  let K := 3^(t-1)
  have lk : U+(U+D)=3*K := by
    rw [lf, show 3*K=3^((t-1)+1) by dsimp [K]; rw [pow_succ']]
    congr 1
    omega
  have kg : 3 ≤ K := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 3)
      (by omega : 1 ≤ t-1))
  have nD : ¬3 ∣ D := by
    intro hd
    have s2 : 3 ∣ 2*U := by
      have hsum : 3 ∣ U+(U+D) := ⟨K,lk⟩
      obtain ⟨s,hs⟩ := hsum
      obtain ⟨v,hv⟩ := hd
      omega
    have du := (Nat.prime_three.dvd_mul.mp s2).resolve_left (by decide : ¬3 ∣ 2)
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) du (dvd_add du hd)) co
  intro eq
  have quad : U^2+(U+D)^2=U*(U+D)+3*W^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < U+(U+D) by omega)
    nlinarith only [eq]
  have sep : (2*W)^2=D^2+3*K^2 := by
    have sq := congrArg (fun n : ℕ => n^2) lk
    change (U+(U+D))^2=(3*K)^2 at sq
    nlinarith only [sq,quad]
  have dw : D < 2*W := by
    by_contra! le
    have bound := Nat.pow_le_pow_left le 2
    have pos : 0<K^2 := pow_pos (by omega) _
    omega
  let A := 2*W-D
  have ar : A+D=2*W := Nat.sub_add_cancel dw.le
  have fa : A*(2*W+D) = 3*K^2 := by
    have h := congrArg (fun x : ℕ => x*(2*W+D)) ar
    change (A+D)*(2*W+D)=(2*W)*(2*W+D) at h
    nlinarith only [h,sep]
  have pp : A*(2*W+D) = 3^((t-1)*2+1) := by
    rw [fa, pow_succ' 3 ((t-1)*2), pow_mul]
  have fa1 : A=1 := by
    by_cases ha : 3 ∣ A
    · have nb : ¬3 ∣ 2*W+D := by
        intro hb
        have h2 : 3 ∣ 2*D := by
          obtain ⟨x,hx⟩ := ha
          obtain ⟨y,hy⟩ := hb
          omega
        exact nD ((Nat.prime_three.dvd_mul.mp h2).resolve_left (by decide))
      have one := unit_factor_of_three_power (pp ▸ dvd_mul_left _ _) nb
      omega
    · exact unit_factor_of_three_power (pp ▸ dvd_mul_right _ _) ha
  rw [fa1, one_mul] at fa
  have gap : 2*D+1=3*K^2 := by omega
  have growth := Nat.mul_le_mul_right K kg
  nlinarith only [growth, gap, lk, up, kg]

/-- A primitive positive cubic sum with linear factor 3^t, t at least two,
has a cyclotomic quotient that cannot be three times a square. -/
theorem cubic_ramified_no_square {U V t W : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (tg : 2 ≤ t) (lf : U+V=3^t) :
    U^3+V^3 ≠ 3*(U+V)*W^2 := by
  rcases le_total U V with h | h
  · exact cubic_ramified_ordered up h co tg lf
  · simpa only [add_comm V U, add_comm (V^3) (U^3)] using
      cubic_ramified_ordered (W:=W) vp h co.symm tg (by simpa only [add_comm V U] using lf)

/-- The only positive primitive square case on the entire 3-power line is
the unordered pair 1, 2 at its first level. -/
theorem cubic_ramified_square_iff {U V t W : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (lf : U+V=3^t) :
    U^3+V^3=3*(U+V)*W^2 ↔ t=1 ∧ W=1 ∧
      ((U=1 ∧ V=2) ∨ (U=2 ∧ V=1)) := by
  constructor
  · intro eq
    have small : t < 2 := by
      by_contra! large
      exact cubic_ramified_no_square up vp co large lf eq
    have first : t=1 := by
      by_contra h
      have zero : t=0 := by omega
      simp [zero] at lf
      omega
    have three : U+V=3 := by simpa [first] using lf
    have pair : (U=1 ∧ V=2) ∨ (U=2 ∧ V=1) := by omega
    refine ⟨first,?_,pair⟩
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at eq <;> nlinarith
  · rintro ⟨rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> decide

/-- On every level t at least two the cubic sum itself is never a square.
Here the output can have any number of distinct prime divisors. -/
theorem cubic_three_power_line_not_square {U V t W : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (tg : 2 ≤ t) (lf : U+V=3^t) : U^3+V^3 ≠ W^2 := by
  intro eq
  have wp : 0 < W := by
    by_contra! h
    have h0 : W=0 := by omega
    simp [h0] at eq
    omega
  have dl : 3 ∣ U+V := lf ▸ dvd_pow_self 3 (by omega)
  obtain ⟨_,z,_,fac,_,_⟩ := squarefree_index_exact_split up co (by decide : Odd 3)
    Nat.prime_three.squarefree wp (by decide : 0 < 2) eq
  apply cubic_ramified_no_square (W:=z) up vp co tg lf
  simpa only [Nat.gcd_eq_right dl, mul_assoc, mul_left_comm, mul_comm] using fac

/-- The residual exponent in any ramified cubic factorization of this
type is odd. This also applies when the complementary base is composite. -/
theorem cubic_ramified_odd_product {U V t q r b : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (tg : 2 ≤ t) (lf : U+V=3^t)
    (eq : U^3+V^3=3*(U+V)*q^(r*b)) : Odd r ∧ Odd b := by
  apply Nat.odd_mul.mp
  by_contra ne
  obtain ⟨w,hw⟩ := Nat.not_odd_iff_even.mp ne
  apply cubic_ramified_no_square (W:=q^w) up vp co tg lf
  simpa only [hw, pow_add, pow_two] using eq

/-- If 3 divides the linear factor of a primitive cubic sum supported on
two output primes, the output exponent and complementary prime exponent
are both odd. -/
theorem two_prime_cubic_ramified_odd {U V C r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (rg : 3 ≤ r) (eq : U^3+V^3=C^r)
    (card : C.primeFactors.card=2) (dl : 3 ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ 3≠q ∧ 0<a ∧ 0<b ∧ C=3^a*q^b ∧
      U+V=3^(r*a-1) ∧ 6 ∣ q-1 ∧ Odd r ∧ Odd b := by
  obtain ⟨p,q,a,b,pp,qq,pq,ap,bp,cf,lw,qu,qm⟩ := two_prime_odd_layer
    up vp co Nat.prime_three (by decide : Odd 3) (by decide) rg eq card
  rw [Nat.gcd_eq_right dl] at lw qu
  have dd : 3 ∣ p^(r*a) := lw ▸ dvd_mul_left _ _
  have pd := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.prime_three.dvd_of_dvd_pow dd)
  subst p
  have ra : 3 ≤ r*a := rg.trans (by simpa using Nat.mul_le_mul_left r ap)
  have lf : U+V=3^(r*a-1) := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0<3)
    rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r*a)]
  have fac : U^3+V^3=3*(U+V)*q^(r*b) := by
    calc
      _ = ((U^3+V^3)/(U+V))*(U+V) :=
        (Nat.div_mul_cancel ((by decide : Odd 3).nat_add_dvd_pow_add_pow _ _)).symm
      _ = _ := by rw [qu]; ring
  exact ⟨q,a,b,qq,pq,ap,bp,cf,lf,qm,cubic_ramified_odd_product up vp co (by omega) lf fac⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private theorem im_vanishes_on_powers (z : E) (hz : z.im=0) (n : ℕ) :
    (z^n).im=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ,QuadraticAlgebra.im_mul,hz,ih]

/-- The 3-part of the linear factor forces a lower bound for the norm
of the same Eisenstein root that gives the real upper bound. -/
theorem cubic_ramified_norm_window {U V C r p t M : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (tg : 1≤t) (lf : U+V=3^t*M) (rp : 0<r)
    (eq : U^3+V^3=C^r) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    ∃ v : ℕ, 3*(3^(t-1))^2 ≤ 4*v ∧ 3*v^p < (U+V)^2 := by
  obtain ⟨z,v,_vp,nv,norm,im,quad⟩ :=
    cubic_ramified_eisenstein_extract_general up vp co tg lf rp eq pp pg pr
  let J : ℕ := 3^(t-1)
  have jp : 0<J := pow_pos (by decide : 0<3) _
  have mp : 0<M := by by_contra! h; simp [Nat.le_zero.mp h] at lf; omega
  have ndi : ¬3∣p := fun h => (show p≠3 by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm
  have nzn : ¬(3:ℤ)∣z.norm := by rw [norm]; exact_mod_cast nv
  have rim : (J:ℤ) ∣ (z^p).im := by
    rw [im]; exact ⟨-(M:ℤ), by simp [J]⟩
  have dz : (J:ℤ) ∣ z.im := by
    exact_mod_cast (eis_three_pow_dvd_im_pow_iff z ndi nzn (t-1)).mp (by exact_mod_cast rim)
  have nz : z.im≠0 := by
    intro zero
    have bad := im_vanishes_on_powers z zero p
    rw [im] at bad
    exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by decide : (3:ℤ)≠0))
      (by exact_mod_cast mp.ne'))) bad
  obtain ⟨k,hk⟩ := dz
  have kn : k≠0 := fun e => nz (by simp [hk,e])
  have k2 : (1:ℤ)≤k^2 := by have := sq_pos_of_ne_zero kn; omega
  have lim : (J:ℤ)^2≤z.im^2 := by
    rw [hk,mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg (J:ℤ)) (sub_nonneg.mpr k2)]
  rw [eis_norm] at norm
  refine ⟨v,?_,?_⟩
  · change 3*J^2≤4*v
    exact_mod_cast (show 3*(J:ℤ)^2 ≤ 4*(v:ℤ) by
      nlinarith only [norm,lim,sq_nonneg (2*z.re-z.im)])
  · exact_mod_cast (show 3*(v:ℤ)^p < ((U:ℤ)+V)^2 by
      nlinarith only [quad,mul_pos (show (0:ℤ)<U by exact_mod_cast up)
        (show (0:ℤ)<V by exact_mod_cast vp)])

/-- For any cofactor M, the size of the 3-primary layer is limited by M
and every prime p at least five dividing the output exponent. -/
theorem cubic_ramified_cofactor_growth {U V C r p t M : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (tg : 1≤t) (lf : U+V=3^t*M) (rp : 0<r)
    (eq : U^3+V^3=C^r) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    (3*(3^(t-1))^2)^(p-1) < 4^p*M^2 := by
  obtain ⟨v,lo,hi⟩ := cubic_ramified_norm_window up vp co tg lf rp eq pp pg pr
  let K : ℕ := 3*(3^(t-1))^2
  have sub : t-1+1=t := Nat.sub_add_cancel tg
  have line : (U+V)^2 = 3*K*M^2 := by
    rw [lf,show 3^t=3^(t-1)*3 by rw [←pow_succ,sub]]
    dsimp [K]
    ring
  have powlo := Nat.pow_le_pow_left lo p
  change K^p≤(4*v)^p at powlo
  rw [mul_pow 4 v] at powlo
  have all : 3*K*(K^(p-1)) < 3*K*(4^p*M^2) := calc
    _ = 3*K^p := by rw [mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤p)]
    _ ≤ 3*(4^p*v^p) := Nat.mul_le_mul_left _ powlo
    _ = 4^p*(3*v^p) := by ring
    _ < 4^p*(U+V)^2 := Nat.mul_lt_mul_of_pos_left hi (by positivity)
    _ = _ := by rw [line]; ring
  exact Nat.lt_of_mul_lt_mul_left all

/-- On the positive primitive cubic layer with linear sum 3^t and t≥2,
every output exponent at least two is excluded. -/
theorem cubic_three_power_line_no_high_power {U V t C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (tg : 2≤t) (lf : U+V=3^t) (rg : 2≤r) :
    U^3+V^3≠C^r := by
  intro eq
  have rp : 0<r := by omega
  have cp : 0<C := by
    by_contra! c
    simp [Nat.le_zero.mp c,zero_pow rp.ne'] at eq
    omega
  let p := r.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : r≠1)
  obtain ⟨k,hk⟩ := Nat.minFac_dvd r
  change r=p*k at hk
  by_cases two : p=2
  · apply cubic_three_power_line_not_square (W:=C^k) up vp co tg lf
    rw [eq,hk,two,Nat.mul_comm 2 k,pow_mul]
  by_cases three : p=3
  · apply fermatLastTheoremThree U V (C^k) up.ne' vp.ne' (pow_ne_zero _ cp.ne')
    rw [eq,hk,three,Nat.mul_comm 3 k,pow_mul]
  have pg : 5≤p := by have := pp.two_le; have := Nat.odd_iff.mp (pp.odd_of_ne_two two); omega
  have bad := cubic_ramified_cofactor_growth (M:=1) up vp co (by omega : 1≤t)
    (by simpa using lf) rp eq pp pg ⟨k,hk⟩
  simp only [one_pow,mul_one] at bad
  have j : 3≤3^(t-1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤t-1 by omega)
  have cap : 4^2≤3*(3^(t-1))^2 := by nlinarith
  have bound : 4^p≤(3*(3^(t-1))^2)^(p-1) := calc
    _ ≤ 4^(2*(p-1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left cap _
  exact bad.not_ge bound

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- For every prime of the linear factor the entire complementary valuation is
known before testing whether the output is a power. -/
theorem odd_quotient_multiplicity {U V d p : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (pp : p.Prime) (pd : p ∣ U+V) :
    ((U^d+V^d)/(U+V)).factorization p = d.factorization p := by
  have dv := od.nat_add_dvd_pow_add_pow U V
  have npos : 0 < U^d+V^d := by positivity
  have qp := Nat.div_pos (Nat.le_of_dvd npos dv) (show 0<U+V by positivity)
  have fac := congrArg (fun n : ℕ => n.factorization p) (Nat.div_mul_cancel dv)
  simp only [Nat.factorization_mul qp.ne' (show U+V≠0 by positivity), Finsupp.add_apply] at fac
  have val := odd_linear_multiplicity up co od pp pd
  omega

/-- The gcd of the two cyclotomic factors equals the gcd of the linear
factor with d, for every odd common index d. -/
theorem odd_linear_quotient_gcd {U V d : ℕ} (up : 0 < U) (co : U.Coprime V) (od : Odd d) :
    (U+V).gcd ((U^d+V^d)/(U+V)) = (U+V).gcd d := by
  have lp : 0 < U+V := by positivity
  have qp := Nat.div_pos (Nat.le_of_dvd (show 0 < U^d+V^d by positivity) (od.nat_add_dvd_pow_add_pow U V)) lp
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ lp).ne' (Nat.gcd_pos_of_pos_left _ lp).ne'
  intro p
  simp only [Nat.factorization_gcd lp.ne' qp.ne', Nat.factorization_gcd lp.ne' od.pos.ne', Finsupp.inf_apply]
  by_cases ph : p ∈ (U+V).primeFactors
  · rw [odd_quotient_multiplicity up co od (Nat.prime_of_mem_primeFactors ph) (Nat.dvd_of_mem_primeFactors ph)]
  · have h0 : (U+V).factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using ph)
    simp [h0]

end BealLayers.LocalGlobal

/- Positive primitive sums of odd powers supported on a single output prime. -/

namespace BealLayers.LocalGlobal

private theorem single_support_growth {x y n : ℕ} (hxy : x ≤ y) (hy : 3 ≤ y) (hn : 3 ≤ n) :
    (x+y)*n < x^n+y^n := by
  have grow : 2*y*n < y^n := by
    induction n, hn using Nat.le_induction with
    | base => nlinarith [Nat.pow_le_pow_left hy 2]
    | succ n h ih =>
      rw [pow_succ]
      have hle : 2*y*(n+1) ≤ 2*y*n*2 := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*y) (show n+1 ≤ n*2 by omega)
      exact hle.trans_lt ((Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2)).trans_le
        (Nat.mul_le_mul_left _ (show 2 ≤ y by omega)))
  have le := Nat.mul_le_mul_right n (show x+y ≤ 2*y by omega)
  omega

private theorem binary_growth {d : ℕ} (hd : 4 ≤ d) : 3*d < 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

/-- With only one output prime the cofactor of U+V divides the odd index d. -/
theorem single_support_cofactor_dvd {U V d p m : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (od : Odd d) (pp : p.Prime) (eq : U^d+V^d=p^m) :
    ((U^d+V^d)/(U+V)) ∣ d := by
  let Q := (U^d+V^d)/(U+V)
  have lin := od.nat_add_dvd_pow_add_pow U V
  have fac : Q*(U+V)=p^m := (Nat.div_mul_cancel lin).trans eq
  obtain ⟨q,hq,ql⟩ := Nat.exists_prime_and_dvd (show U+V≠1 by omega)
  have same : q=p := (Nat.prime_dvd_prime_iff_eq hq pp).mp <|
    hq.dvd_of_dvd_pow (eq ▸ ql.trans lin)
  have pd : p ∣ U+V := same ▸ ql
  obtain ⟨a,_,qa⟩ := (Nat.dvd_prime_pow pp).mp
    (fac ▸ dvd_mul_right Q (U+V) : Q ∣ p^m)
  have val : Q.factorization p = d.factorization p :=
    odd_quotient_multiplicity up co od pp pd
  rw [qa, pp.factorization_pow,Finsupp.single_eq_same] at val
  change Q∣d
  rw [qa,val]
  exact (pp.pow_dvd_iff_le_factorization od.pos.ne').mpr le_rfl

/-- The single-prime output possibilities are exactly 2 and 9. This
classifies all natural output exponents m, including 1 and 2. -/
theorem odd_sum_prime_power_classification {U V d p m : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (od : Odd d) (dg : 3≤d) (pp : p.Prime) :
    U^d+V^d = p^m ↔
      (U=1 ∧ V=1 ∧ p=2 ∧ m=1) ∨
      (d=3 ∧ ((U=1 ∧ V=2) ∨ (U=2 ∧ V=1)) ∧ p=3 ∧ m=2) := by
  constructor
  · intro eq
    have qd := single_support_cofactor_dvd up vp co od pp eq
    have bound : U^d+V^d ≤ (U+V)*d := by
      have l := Nat.mul_le_mul_right (U+V) (Nat.le_of_dvd od.pos qd)
      rwa [Nat.div_mul_cancel (od.nat_add_dvd_pow_add_pow U V), mul_comm d] at l
    have both : U≤2 ∧ V≤2 := by
      rcases le_total U V with uv|vu
      · have nv : ¬3≤V := fun high => (single_support_growth uv high dg).not_ge bound
        omega
      · have b : V^d+U^d ≤ (V+U)*d := by simpa [add_comm] using bound
        have nu : ¬3≤U := fun high => (single_support_growth vu high dg).not_ge b
        omega
    have finish2 (eq2 : 2=p^m) : p=2 ∧ m=1 := by
      have pd : 2∣p := Nat.prime_two.dvd_of_dvd_pow (show 2∣p^m by rw [←eq2])
      have p2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp pd
      subst p
      exact ⟨rfl, (Nat.pow_right_inj (by decide : 1<2)).mp (by simpa using eq2.symm)⟩
    have finish9 (eq9 : 9=p^m) : p=3 ∧ m=2 := by
      have pd : 3∣p := Nat.prime_three.dvd_of_dvd_pow (show 3∣p^m by rw [←eq9]; decide)
      have p3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp pd
      subst p
      exact ⟨rfl, (Nat.pow_right_inj (by decide : 1<3)).mp (by simpa using eq9.symm)⟩
    have binary (b : 1+2^d≤3*d) : d=3 := by
      by_contra! n
      have := binary_growth (d:=d) (by omega)
      omega
    obtain ⟨ul,vl⟩ := both
    rcases (show U=1 ∨ U=2 by omega) with rfl|rfl <;>
      rcases (show V=1 ∨ V=2 by omega) with rfl|rfl
    · exact Or.inl ⟨rfl,rfl,finish2 (by simpa using eq)⟩
    · have de := binary (by simpa using bound)
      subst d
      exact Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩,finish9 (by simpa using eq)⟩
    · have de := binary (by simpa [add_comm] using bound)
      subst d
      exact Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩,finish9 (by simpa using eq)⟩
    · simp at co
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),rfl,rfl⟩) <;> norm_num

theorem common_odd_prime_power_base_impossible {A B i j d p t r : ℕ}
    (ap : 0<A) (bp : 0<B) (co : A.Coprime B) (od : Odd d) (dg : 3≤d)
    (di : d∣i) (dj : d∣j) (pp : p.Prime) (rg : 3≤r) :
    A^i+B^j ≠ (p^t)^r := by
  intro eq
  have lift : (A^(i/d))^d+(B^(j/d))^d = p^(t*r) := by
    rw [← pow_mul,← pow_mul,Nat.div_mul_cancel di,Nat.div_mul_cancel dj, pow_mul p t r]
    exact eq
  have states := (odd_sum_prime_power_classification (pow_pos ap _) (pow_pos bp _)
    ((co.pow_left _).pow_right _) od dg pp).mp lift
  have tm : t*r=1 ∨ t*r=2 := states.imp (fun h => h.2.2.2) (fun h => h.2.2.2)
  by_cases tz : t=0
  · simp [tz] at tm
  · have lb : r≤t*r := Nat.le_mul_of_pos_left _ (by omega)
    omega

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem index_growth {x y n : ℕ} (hxy : x ≤ y) (hy : 3 ≤ y) (hn : 3 ≤ n) :
    (x+y)*n < x^n+y^n := by
  have grow : 2*y*n < y^n := by
    induction n, hn using Nat.le_induction with
    | base => nlinarith [Nat.pow_le_pow_left hy 2]
    | succ n h ih =>
      rw [pow_succ]
      have hle : 2*y*(n+1) ≤ 2*y*n*2 := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*y) (show n+1 ≤ n*2 by omega)
      exact hle.trans_lt ((Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2)).trans_le
        (Nat.mul_le_mul_left _ (show 2 ≤ y by omega)))
  have le := Nat.mul_le_mul_right n (show x+y ≤ 2*y by omega)
  omega

/-- When the odd-power quotient exceeds the index, it introduces a new prime. -/
theorem odd_layer_support_strict {x y b : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (ob : Odd b) (growth : (x+y)*b < x^b+y^b) :
    (x+y).primeFactors ⊂ (x^b+y^b).primeFactors := by
  let Q := (x^b+y^b)/(x+y)
  have dv := ob.nat_add_dvd_pow_add_pow x y
  have np : 0<x^b+y^b := by positivity
  have qp : 0<Q := Nat.div_pos (Nat.le_of_dvd np dv) (by omega)
  have fac : Q*(x+y)=x^b+y^b := Nat.div_mul_cancel dv
  apply lt_of_le_of_ne (Nat.primeFactors_mono dv np.ne')
  intro same
  have qd : Q∣b := (Nat.factorization_le_iff_dvd qp.ne' ob.pos.ne').mp (by
    intro p
    by_cases pd : p∈Q.primeFactors
    · have pp:=Nat.prime_of_mem_primeFactors pd
      have pn : p∣x^b+y^b := fac ▸ (Nat.dvd_of_mem_primeFactors pd).trans (dvd_mul_right Q _)
      have pl : p∣x+y := Nat.dvd_of_mem_primeFactors (same ▸ pp.mem_primeFactors pn np.ne')
      exact (odd_quotient_multiplicity xp co ob pp pl).le
    · have zero : Q.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using pd)
      simp [zero])
  have le := Nat.mul_le_mul_right (x+y) (Nat.le_of_dvd ob.pos qd)
  rw [fac,mul_comm b] at le
  exact growth.not_ge le

private theorem high_power_excludes_simple_prime {n C r p : ℕ}
    (eq : n=C^r) (rg : 3≤r) (simple : n.factorization p=1) : False := by
  have h : r ∣ n.factorization p := by
    rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right r _
  rw [simple] at h
  have := Nat.le_of_dvd (by decide : 0<1) h
  omega

private theorem two_prime_inner_index {U V C a b r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (oa : Odd a) (ob : Odd b) (ag : 3≤a) (bg : 3≤b) (rg : 3≤r)
    (eq : U^(a*b)+V^(a*b)=C^r) (small : C.primeFactors.card≤2) :
    a=3 ∧ ((U=1 ∧ V=2) ∨ (U=2 ∧ V=1)) := by
  have nontriv : 2≤U ∨ 2≤V := by
    by_contra! h
    have hu : U=1 := by omega
    have hv : V=1 := by omega
    apply high_power_excludes_simple_prime (n:=2) (p:=2) (by simpa [hu,hv] using eq) rg
    exact Nat.prime_two.factorization_self
  have lift {w : ℕ} (hw : 2≤w) : 3≤w^a := by
    calc
      3 ≤ 2^3 := by decide
      _ ≤ w^3 := Nat.pow_le_pow_left hw _
      _ ≤ w^a := Nat.pow_le_pow_right (by omega) ag
  have big := nontriv.imp (@lift U) (@lift V)
  have growth : (U^a+V^a)*b < (U^a)^b+(V^a)^b := by
    rcases le_total (U^a) (V^a) with uv|vu
    · exact index_growth uv (by omega) bg
    · simpa [add_comm] using index_growth vu (by omega) bg
  have strict := Finset.card_lt_card <| odd_layer_support_strict (pow_pos up _) (pow_pos vp _)
    ((co.pow_left _).pow_right _) ob growth
  rw [←pow_mul,←pow_mul,eq,Nat.primeFactors_pow C (by omega)] at strict
  let N := U^a+V^a
  have np : 1<N := by
    have := pow_pos up a
    have := pow_pos vp a
    dsimp [N]
    omega
  have cnt : N.primeFactors.card≤1 := by dsimp [N]; omega
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show N≠1 by omega)
  have mem := pp.mem_primeFactors pd (by omega : N≠0)
  have singleton : N.primeFactors={p} := by
    ext j
    simp only [Finset.mem_singleton]
    exact ⟨fun hj => (Finset.card_le_one.mp cnt) j hj p mem, fun e => e ▸ mem⟩
  have exp := Nat.prod_primeFactors_pow_factorization (by omega : N≠0)
  rw [singleton,Finset.prod_singleton] at exp
  rcases (odd_sum_prime_power_classification up vp co oa ag pp).mp exp with h|h
  · obtain ⟨u,v,_⟩:=h
    omega
  · exact ⟨h.1,h.2.1⟩

/-- At most two primes in the output force the common odd index to be prime. -/
theorem two_prime_output_odd_index_prime {U V C d r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (od : Odd d) (dg : 3≤d) (rg : 3≤r)
    (eq : U^d+V^d=C^r) (small : C.primeFactors.card≤2) : d.Prime := by
  by_contra h
  obtain ⟨a,b,al,bl,ab⟩:= (Nat.not_prime_iff_exists_mul_eq (by omega : 2≤d)).mp h
  have odds := Nat.odd_mul.mp (ab ▸ od : Odd (a*b))
  have sizes {z w : ℕ} (oz : Odd z) (wl : w<d) (zw : z*w=d) : 3≤z := by
    obtain ⟨k,hk⟩:=oz
    have h1 : z≠1 := by
      rintro rfl
      rw [one_mul] at zw
      omega
    omega
  have ag := sizes odds.1 bl ab
  have bg := sizes odds.2 al ((Nat.mul_comm b a).trans ab)
  have eq' : U^(a*b)+V^(a*b)=C^r := by rwa [ab]
  have s := two_prime_inner_index up vp co odds.1 odds.2 ag bg rg eq' small
  have t := two_prime_inner_index up vp co odds.2 odds.1 bg ag rg
    (by simpa [Nat.mul_comm b a] using eq') small
  obtain ⟨rfl,inputs⟩ := s
  obtain ⟨rfl,_⟩ := t
  have eq513 : 513=C^r := by
    rcases inputs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at eq' <;> exact eq'
  apply high_power_excludes_simple_prime (p:=19) eq513 rg
  rw [show 513=27*19 by decide,Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬19∣27),
    (show Nat.Prime 19 by decide).factorization_self]

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem tower_growth {x y n : ℕ} (hxy : x ≤ y) (hy : 3 ≤ y) (hn : 3 ≤ n) :
    (x+y)*n < x^n+y^n := by
  have grow : 2*y*n < y^n := by
    induction n, hn using Nat.le_induction with
    | base => nlinarith [Nat.pow_le_pow_left hy 2]
    | succ n h ih =>
      rw [pow_succ]
      have hle : 2*y*(n+1) ≤ 2*y*n*2 := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*y) (show n+1 ≤ n*2 by omega)
      exact hle.trans_lt ((Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2)).trans_le
        (Nat.mul_le_mul_left _ (show 2 ≤ y by omega)))
  have le := Nat.mul_le_mul_right n (show x+y ≤ 2*y by omega)
  omega

/-- Each successive odd index at least three adds a previously absent prime. -/
theorem odd_tower_support_lower_bound {x y : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (large : 3≤x ∨ 3≤y) (F : List ℕ)
    (indices : ∀p∈F, Odd p ∧ 3≤p) :
    (x+y).primeFactors.card + F.length ≤ (x^F.prod+y^F.prod).primeFactors.card := by
  induction F generalizing x y with
  | nil => simp
  | cons p F ih =>
    obtain ⟨op,pg⟩:=indices p (.head _)
    have growth : (x+y)*p < x^p+y^p := by
      rcases le_total x y with xy|yx
      · exact tower_growth xy (by omega) pg
      · simpa [add_comm] using tower_growth yx (by omega) pg
    have step := Finset.card_lt_card (odd_layer_support_strict xp yp co op growth)
    have lift {w : ℕ} (hw : 3≤w) : 3≤w^p := by
      calc 3 ≤ w^1 := by simpa
           _ ≤ w^p := Nat.pow_le_pow_right (by omega) (by omega)
    have rest := ih (pow_pos xp p) (pow_pos yp p) ((co.pow_left p).pow_right p)
      (large.imp (@lift x) (@lift y)) (fun q hq => indices q (.tail _ hq))
    simp only [List.prod_cons,pow_mul,List.length_cons]
    omega

/-- Ω(d) counts prime factors with multiplicity. -/
theorem odd_index_support_lower_bound {x y d : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (large : 3≤x ∨ 3≤y) (od : Odd d) :
    (x+y).primeFactors.card + d.primeFactorsList.length ≤ (x^d+y^d).primeFactors.card := by
  have indices (p : ℕ) (hp : p∈d.primeFactorsList) : Odd p ∧ 3≤p := by
    have pp:=Nat.prime_of_mem_primeFactorsList hp
    have pd:=Nat.dvd_of_mem_primeFactorsList hp
    have ne : p≠2 := by rintro rfl; exact od.not_two_dvd_nat pd
    exact ⟨pp.odd_of_ne_two ne,by have := pp.two_le; omega⟩
  simpa [Nat.prod_primeFactorsList od.pos.ne'] using
    odd_tower_support_lower_bound xp yp co large d.primeFactorsList indices

private theorem tower_power_dvd {N C r : ℕ} (eq : N=C^r) (p : ℕ) :
    r∣N.factorization p := by
  rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right r _

private theorem binary_ternary_tower_impossible {C r : ℕ} (rg : 3≤r) (k : ℕ) :
    1+2^(3^k) ≠ C^r := by
  intro eq
  have no (s : ℕ) (pos : 0<s) (small : s<r) (dv : r∣s) : False := by
    have := Nat.le_of_dvd pos dv
    omega
  cases k with
  | zero =>
    have ord := tower_power_dvd eq 3
    change r∣(3:ℕ).factorization 3 at ord
    rw [Nat.prime_three.factorization_self] at ord
    exact no 1 (by decide) (by omega) ord
  | succ k =>
    cases k with
    | zero =>
      have ord := tower_power_dvd eq 3
      change r∣((3:ℕ)^2).factorization 3 at ord
      rw [Nat.prime_three.factorization_pow,Finsupp.single_eq_same] at ord
      exact no 2 (by decide) (by omega) ord
    | succ k =>
      have p19 : Nat.Prime 19 := by decide
      have v19 : (1+512 : ℕ).factorization 19 = 1 := by
        rw [show (1+512:ℕ)=27*19 by decide,Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬19∣27),
          p19.factorization_self]
      have clean : ¬19∣3^k := fun h => (by decide : ¬19∣3) (p19.dvd_of_dvd_pow h)
      have val := odd_linear_multiplicity (U:=1) (V:=512) (by decide) (by simp)
        ((by decide : Odd 3).pow (n:=k)) p19 (by decide)
      rw [v19,Nat.factorization_eq_zero_of_not_dvd clean,add_zero,one_pow] at val
      have ex : 3^(k+1+1) = 9*3^k := by rw [pow_succ,pow_succ]; ring
      rw [ex,pow_mul] at eq
      have ord := tower_power_dvd eq 19
      change r∣(1+512^(3^k)).factorization 19 at ord
      exact no 1 (by decide) (by omega) (val ▸ ord)

private theorem binary_has_large_index {d C r : ℕ} (od : Odd d) (dg : 3≤d) (rg : 3≤r)
    (eq : 1+2^d=C^r) : ∃p, p.Prime ∧ p∣d ∧ 5≤p := by
  by_contra! h
  have unique {p : ℕ} (pp : p.Prime) (pd : p∣d) : p=3 := by
    have low := h p pp pd
    have evenFree : p≠2 := by rintro rfl; exact od.not_two_dvd_nat pd
    have four : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pp
    have := pp.two_le
    omega
  obtain ⟨p,pp,pd⟩:=Nat.exists_prime_and_dvd (by omega : d≠1)
  have p3 := unique pp pd
  have sing : d.primeFactors={3} := by
    ext q
    simp only [Finset.mem_singleton]
    exact ⟨fun m => unique (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m),
      fun e => e ▸ p3 ▸ pp.mem_primeFactors pd od.pos.ne'⟩
  have tern := Nat.prod_primeFactors_pow_factorization od.pos.ne'
  rw [sing,Finset.prod_singleton] at tern
  exact binary_ternary_tower_impossible rg (d.factorization 3) (tern ▸ eq)

private theorem binary_index_support {d C r : ℕ} (od : Odd d) (dg : 3≤d) (rg : 3≤r)
    (eq : 1+2^d=C^r) :
    (1+2:ℕ).primeFactors.card+d.primeFactorsList.length≤C.primeFactors.card := by
  obtain ⟨p,pp,⟨k,dk⟩,pl⟩:=binary_has_large_index od dg rg eq
  have odds := Nat.odd_mul.mp (dk ▸ od : Odd (p*k))
  have bg {i : ℕ} (gi : 4 ≤ i) : 3*i < 2^i := by
    induction i, gi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have growth : (1+2)*p < 1^p+2^p := by
    have := bg (i:=p) (by omega)
    simp only [one_pow]
    omega
  have step := Finset.card_lt_card <| odd_layer_support_strict (by decide : 0<1)
    (by decide : 0<2) (by simp) odds.1 growth
  have big : 3≤2^p := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤p by omega)
    omega
  have rest := odd_index_support_lower_bound (by decide : 0<1) (pow_pos (by decide : 0<2) p)
    (by simp) (Or.inr big) odds.2
  have counts := (Nat.perm_primeFactorsList_mul pp.ne_zero odds.2.pos.ne').length_eq
  rw [Nat.primeFactorsList_prime pp,List.length_append,List.length_singleton] at counts
  rw [one_pow] at step
  rw [one_pow,←pow_mul,←dk,eq,Nat.primeFactors_pow C (by omega)] at rest
  rw [dk]
  omega

/-- In a primitive perfect power, every odd common-index factor counted
with multiplicity requires its own additional distinct output prime. -/
theorem perfect_power_odd_index_support {x y C d r : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (od : Odd d) (dg : 3≤d) (rg : 3≤r) (eq : x^d+y^d=C^r) :
    (x+y).primeFactors.card + d.primeFactorsList.length ≤ C.primeFactors.card := by
  by_cases big : 3≤x ∨ 3≤y
  · have b := odd_index_support_lower_bound xp yp co big od
    rwa [eq,Nat.primeFactors_pow C (by omega)] at b
  · push Not at big
    rcases (show x=1 ∨ x=2 by omega) with rfl|rfl <;>
      rcases (show y=1 ∨ y=2 by omega) with rfl|rfl
    · have ord := tower_power_dvd (show 2=C^r by simpa using eq) 2
      rw [Nat.prime_two.factorization_self] at ord
      have := Nat.le_of_dvd (by decide : 0<1) ord
      omega
    · exact binary_index_support od dg rg (by simpa using eq)
    · exact binary_index_support od dg rg (by simpa [add_comm] using eq)
    · simp at co

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem binomial_three_terms (x y : ℤ) (n : ℕ) :
    ∃ t : ℤ, (x+y)^(n+2) = x^(n+2) + (n+2 : ℕ)*x^(n+1)*y +
      ((n+2).choose 2 : ℕ)*x^n*y^2 + y^3*t := by
  induction n with
  | zero => exact ⟨0, by norm_num; ring⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(x+y)*t + ((n+2).choose 2 : ℕ)*x^n, ?_⟩
    rw [show n+1+2 = (n+2)+1 by omega, pow_succ (x+y), ht, Nat.choose_succ_succ (n+2) 1,
      Nat.choose_one_right]
    push_cast
    ring

/-- In a ramified odd-prime cyclotomic factor the residual factor equals
the Fermat power of either summand modulo the entire linear factor. -/
theorem ramified_cofactor_residue {U V d t : ℕ} (lp : 0 < U+V) (dp : d.Prime)
    (od : Odd d) (dg : 3 ≤ d) (dl : d ∣ U+V)
    (fac : U^d+V^d = (U+V)*(d*t)) : U^(d-1) ≡ t [MOD U+V] := by
  let L : ℤ := (U:ℤ) + V
  let x : ℤ := -(U:ℤ)
  have ln : L ≠ 0 := by dsimp [L]; exact_mod_cast lp.ne'
  have dn : (d:ℤ) ≠ 0 := by exact_mod_cast dp.ne_zero
  obtain ⟨k, hk⟩ := dp.dvd_choose_self (k:=2) (by decide) (by omega)
  have ck : ((d.choose 2 : ℕ):ℤ) = (d:ℤ)*k := by exact_mod_cast hk
  obtain ⟨w, hw⟩ := dl
  have wl : L=(d:ℤ)*w := by dsimp [L]; exact_mod_cast hw
  have f : (U:ℤ)^d+(V:ℤ)^d = L*((d:ℤ)*t) := by dsimp [L]; exact_mod_cast fac
  have first : x^d = -(U:ℤ)^d := od.neg_pow _
  have ee : Even (d-1) := by obtain ⟨i,hi⟩ := od; exact ⟨i,by omega⟩
  have second : x^(d-1) = (U:ℤ)^(d-1) := ee.neg_pow _
  obtain ⟨z, hz⟩ := binomial_three_terms x L (d-2)
  rw [show d-2+2=d by omega, show d-2+1=d-1 by omega,
    show x+L=(V:ℤ) by dsimp [x,L]; ring, first, second] at hz
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  change L ∣ (t:ℤ) - (U:ℤ)^(d-1)
  refine ⟨(k:ℤ)*x^(d-2) + w*z, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ln dn)
  calc
    (L*(d:ℤ))*((t:ℤ)-(U:ℤ)^(d-1)) =
        ((d.choose 2 : ℕ):ℤ)*x^(d-2)*L^2 + L^3*z := by linear_combination hz - f
    _ = (L*(d:ℤ))*(L*((k:ℤ)*x^(d-2)+w*z)) := by
        rw [ck]
        linear_combination L^2*z*wl

/-- At the ramified prime, both summands satisfy the same Fermat congruence
up to the lesser of the linear precision and the exact order of the
complementary prime power minus one. -/
theorem two_prime_ramified_precision {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧
      U^(d-1) ≡ q^(r*b) [MOD U+V] ∧ V^(d-1) ≡ q^(r*b) [MOD U+V] ∧
      (∀ k : ℕ, k ≤ r*a-1 → k ≤ padicValNat d (q-1) + padicValNat d (r*b) →
        U^(d-1) ≡ 1 [MOD d^k] ∧ V^(d-1) ≡ 1 [MOD d^k]) ∧
      ((d ∣ r*b ∨ d^2 ∣ q-1) →
        U^(d-1) ≡ 1 [MOD d^2] ∧ V^(d-1) ≡ 1 [MOD d^2]) := by
  obtain ⟨p,q,a,b,pp,qq,pq,ap,bp,cf,lw,qu,qm⟩ :=
    two_prime_odd_layer up vp co dp od dg rg eq card
  rw [Nat.gcd_eq_right dl] at lw qu
  have dd : d ∣ p^(r*a) := lw ▸ dvd_mul_left _ _
  have pd := (Nat.prime_dvd_prime_iff_eq dp pp).mp (dp.dvd_of_dvd_pow dd)
  subst p
  have ra : 3 ≤ r*a := (by simpa using Nat.mul_le_mul_left r ap : r ≤ r*a) |> rg.trans
  have rb : 0 < r*b := Nat.mul_pos (by omega) bp
  have lf : U+V = d^(r*a-1) := by
    apply Nat.eq_of_mul_eq_mul_right dp.pos
    rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r*a)]
  have fac : U^d+V^d = (U+V)*(d*q^(r*b)) := by
    rw [← qu, mul_comm (U+V), Nat.div_mul_cancel (od.nat_add_dvd_pow_add_pow _ _)]
  have ru := ramified_cofactor_residue (by omega : 0 < U+V) dp od dg dl fac
  have rv : V^(d-1) ≡ q^(r*b) [MOD U+V] := by
    simpa only [add_comm V U] using ramified_cofactor_residue
      (by omega : 0 < V+U) dp od dg (by simpa only [add_comm V U] using dl)
      (by simpa only [add_comm V U, add_comm (V^d) (U^d)] using fac)
  have dq : d ∣ q-1 := (dvd_mul_left d 2).trans qm
  have qg := qq.one_lt
  have dne : ¬ d ∣ q := fun dv => pq ((Nat.prime_dvd_prime_iff_eq dp qq).mp dv)
  let : Fact d.Prime := ⟨dp⟩
  have lte : padicValNat d (q^(r*b)-1) = padicValNat d (q-1) + padicValNat d (r*b) := by
    simpa only [one_pow] using padicValNat.pow_sub_pow od qg dq dne rb.ne'
  have qp : 1 < q^(r*b) := one_lt_pow₀ qg rb.ne'
  have prec (k : ℕ) (kl : k ≤ r*a-1) (kv : k ≤ padicValNat d (q-1) + padicValNat d (r*b)) :
      U^(d-1) ≡ 1 [MOD d^k] ∧ V^(d-1) ≡ 1 [MOD d^k] := by
    have dv : d^k ∣ U+V := lf ▸ pow_dvd_pow d kl
    have ev : d^k ∣ q^(r*b)-1 :=
      (padicValNat_dvd_iff_le (by omega : q^(r*b)-1 ≠ 0)).mpr (lte ▸ kv)
    have mo : q^(r*b) ≡ 1 [MOD d^k] := ((Nat.modEq_iff_dvd' qp.le).mpr ev).symm
    exact ⟨(ru.of_dvd dv).trans mo,(rv.of_dvd dv).trans mo⟩
  refine ⟨q,a,b,qq,pq,ap,bp,cf,lf,qm,ru,rv,prec,?_⟩
  intro hh
  apply prec 2 (by omega)
  have nn : q-1 ≠ 0 := by omega
  have q1 : 1 ≤ padicValNat d (q-1) :=
    (padicValNat_dvd_iff_le nn).mp (by simpa using dq : d^1 ∣ q-1)
  rcases hh with dr | dd2
  · have b1 := (padicValNat_dvd_iff_le rb.ne').mp (by simpa using dr : d^1 ∣ r*b)
    omega
  · have q2 := (padicValNat_dvd_iff_le nn).mp dd2
    omega

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- A single unramified linear prime and two different primes of the
complementary norm all divide the original integer base. -/
theorem cubic_single_linear_prime_output_three {U V C r ℓ t : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r)
    (eq : U^3+V^3=C^r) (lp : ℓ.Prime) (l3 : ℓ≠3) (lf : U+V=ℓ^t) :
    3≤C.primeFactors.card := by
  obtain ⟨p,pp,pg,shape⟩ := unramified_prime_power_line_exponent_shape up vp co rg eq lp l3 lf
  have pr : p∣r := shape.elim (fun h => h ▸ dvd_rfl) (fun h => h ▸ dvd_mul_left p 2)
  have cp : 0<C := by
    by_contra! h
    rw [Nat.le_zero.mp h,zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  have eqn : U^3+V^3=(C^(r/p))^p := by rwa [←pow_mul,Nat.div_mul_cancel pr]
  have no3 : ¬3∣U+V := by
    intro d
    rw [lf] at d
    exact l3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three lp).mp (Nat.prime_three.dvd_of_dvd_pow d)).symm
  have cop6 : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro h
    rw [show 6=2*3 by decide] at h
    rcases pp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0<2) h; omega
    · have := Nat.le_of_dvd (by decide : 0<3) h; omega)
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast up.ne' : (U:ℤ)≠0)
    (by exact_mod_cast vp.ne' : (V:ℤ)≠0) (pow_pos cp (r/p)) (co.cast (R:=ℤ))
    (by exact_mod_cast eqn) (by exact_mod_cast no3) cop6 (pp.odd_of_ne_two (by omega))
  have line : U+V=L.u^p := by exact_mod_cast L.linear
  have same := line.symm.trans lf
  obtain ⟨s,q,ss,qq,sv,qv,sq,_,_⟩ := signed_single_linear_prime_two_norm_primes L
    (by exact_mod_cast up) (by exact_mod_cast vp) pp pg lp same
  have tp : t≠0 := by rintro rfl; simp at lf; omega
  have lu : ℓ∣L.u := lp.dvd_of_dvd_pow (same ▸ dvd_pow_self ℓ tp : ℓ∣L.u^p)
  have ls : ℓ≠s := by rintro rfl; exact (Nat.not_coprime_of_dvd_of_dvd lp.one_lt lu sv) L.cop
  have lq : ℓ≠q := by rintro rfl; exact (Nat.not_coprime_of_dvd_of_dvd lp.one_lt lu qv) L.cop
  have mem {a : ℕ} (aa : a.Prime) (hit : a∣L.u*L.v) : a∈C.primeFactors :=
    aa.mem_primeFactors (aa.dvd_of_dvd_pow (L.base.symm ▸ hit : a∣C^(r/p))) cp.ne'
  have sub : ({ℓ,s,q}:Finset ℕ)⊆C.primeFactors := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨mem lp (dvd_mul_of_dvd_left lu _),mem ss (dvd_mul_of_dvd_right sv _),
      mem qq (dvd_mul_of_dvd_right qv _)⟩
  simpa [ls,lq,sq] using Finset.card_le_card sub

/-- Any positive primitive sum of two cubes which is an integer power of
exponent at least three has at least three distinct primes in its base. -/
theorem cubic_output_at_least_three_primes {U V C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) : 3≤C.primeFactors.card := by
  by_contra! small
  have odd : Odd (3:ℕ) := by decide
  have sup := perfect_power_odd_index_support up vp co odd (by decide) rg eq
  rw [show (3:ℕ).primeFactorsList.length=1 by simp [Nat.primeFactorsList_prime Nat.prime_three]] at sup
  obtain ⟨m,mm,ml⟩ := Nat.exists_prime_and_dvd (by omega : U+V≠1)
  have lg := Finset.card_pos.mpr (show (U+V).primeFactors.Nonempty from
    ⟨m,mm.mem_primeFactors ml (by omega)⟩)
  have card : C.primeFactors.card=2 := by omega
  by_cases ram : 3∣U+V
  · obtain ⟨_,a,_,_,_,ap,_,_,lf,_⟩ := two_prime_ramified_precision up vp co Nat.prime_three
      odd (by decide) rg eq card ram
    have weight : r≤r*a := Nat.le_mul_of_pos_right _ ap
    exact cubic_three_power_line_no_high_power up vp co (by omega : 2≤r*a-1) lf (by omega) eq
  · obtain ⟨ℓ,_,a,_,lp,_,_,ap,_,_,lin,_,_⟩ := two_prime_odd_layer up vp co Nat.prime_three
      odd (by decide) rg eq card
    have gc := (Nat.prime_three.coprime_iff_not_dvd.mpr ram).symm.gcd_eq_one
    rw [gc,mul_one] at lin
    have l3 : ℓ≠3 := by
      rintro rfl
      exact ram (lin ▸ dvd_pow_self 3 (Nat.mul_pos (by omega : 0<r) ap).ne')
    exact small.not_ge (cubic_single_linear_prime_output_three up vp co rg eq lp l3 lin)

/-- In the original Beal exponents, this excludes every common cubic mark
whenever the other base is supported on at most two primes. -/
theorem shared_cubic_output_three {A B C i j r : ℕ} (ap : 0<A) (bp : 0<B)
    (co : A.Coprime B) (ai : 3∣i) (bj : 3∣j) (rg : 3≤r) (eq : A^i+B^j=C^r) :
    3≤C.primeFactors.card := by
  apply cubic_output_at_least_three_primes (U:=A^(i/3)) (V:=B^(j/3)) (pow_pos ap _)
    (pow_pos bp _) ((co.pow_left _).pow_right _) rg
  rwa [←pow_mul,←pow_mul,Nat.div_mul_cancel ai,Nat.div_mul_cancel bj]

end BealLayers.LocalGlobal

namespace BealLayers.QuinticCubes

/-- The Lucas sequence associated to a quadratic trace and norm. -/
def lucasU (t v : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => t*lucasU t v (n+1)-v*lucasU t v n

theorem im_power_lucas (z : E) (n : ℕ) :
    (z^n).im=z.im*lucasU (tr z) z.norm n := by
  have recur (n : ℕ) : (z^(n+2)).im=tr z*(z^(n+1)).im-z.norm*(z^n).im := by
    have ch : z^2=algebraMap ℤ E (tr z)*z-algebraMap ℤ E z.norm := by
      ext <;> simp [tr,eis_norm,sq,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show (2:E).re=2 by rfl,show (2:E).im=0 by rfl] <;> ring
    have e : z^(n+2) = algebraMap ℤ E (tr z)*z^(n+1)-algebraMap ℤ E z.norm*z^n := by
      rw [pow_add,ch,pow_succ]; ring
    have h := congrArg QuadraticAlgebra.im e
    simpa [QuadraticAlgebra.im_mul] using h
  let P (n : ℕ) := (z^n).im=z.im*lucasU (tr z) z.norm n
  suffices ∀ k, P k ∧ P (k+1) from (this n).1
  intro i
  induction i with
  | zero => constructor <;> simp [P,lucasU,show (1:E).im=0 by rfl]
  | succ i ih =>
    refine ⟨ih.2,?_⟩
    change (z^(i+2)).im=_
    rw [recur,ih.1,ih.2,lucasU]; ring

/-- After scaling by a power of two the Lucas quotient is linear in its
index modulo the discriminant. -/
theorem lucas_at_discriminant (t v : ℤ) (n : ℕ) : ∃ k : ℤ,
    2^n*lucasU t v (n+1)=(n+1:ℤ)*t^n+(t^2-4*v)*k := by
  let P (n : ℕ) := ∃ k : ℤ, 2^n*lucasU t v (n+1)=(n+1:ℤ)*t^n+(t^2-4*v)*k
  suffices ∀ i, P i ∧ P (i+1) from (this n).1
  intro i
  induction i with
  | zero => constructor <;> refine ⟨0,?_⟩ <;> simp [lucasU]
  | succ i ih =>
    obtain ⟨j,hj⟩ := ih.1
    obtain ⟨k,hk⟩ := ih.2
    refine ⟨ih.2,⟨2*t*k-t^2*j+2^i*lucasU t v (i+1),?_⟩⟩
    change 2^(i+2)*lucasU t v (i+3)=_
    change 2^(i+1)*lucasU t v (i+2)=_ at hk
    change 2^i*lucasU t v (i+1)=_ at hj
    rw [show lucasU t v (i+3)=t*lucasU t v (i+2)-v*lucasU t v (i+1) from rfl]
    push_cast at hk ⊢
    simp only [pow_succ] at hk ⊢
    linear_combination 2*t*hk-t^2*hj

theorem eis_discriminant (z : E) : (tr z)^2-4*z.norm= -3*z.im^2 := by
  rw [eis_norm]; dsimp [tr]; ring

theorem lucas_odd_two {t v : ℤ} (dt : (2:ℤ)∣t) (nv : ¬(2:ℤ)∣v)
    (n : ℕ) : (lucasU t v (2*n+1):ZMod 2)=1 := by
  have vz : (v:ZMod 2)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp nv
  have vo : (v:ZMod 2)=1 := (by decide : ∀ a : ZMod 2, a≠0 → a=1) _ vz
  have tz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dt
  induction n with
  | zero => simp [lucasU]
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,lucasU]
    push_cast
    rw [tz,vo,ih,zero_mul,one_mul]; decide

theorem derivative_large {u v p : ℕ} {z : E} (p5 : 5≤p) (u3 : 3≤u)
    (small : v≤u^2) (norm : z.norm=(v:ℤ)) (R : ℤ) (eq : (u:ℤ)^p= -9*z.im*R) :
    p<R.natAbs := by
  have disc := eis_discriminant z
  rw [norm] at disc
  have vi : (v:ℤ)≤(u:ℤ)^2 := by exact_mod_cast small
  have lt : 2*z.im.natAbs<3*u := by
    have nn := abs_nonneg z.im
    have sqA := sq_abs z.im
    have : 2*|z.im|<3*(u:ℤ) := by nlinarith [sq_nonneg (tr z),sq_nonneg (|z.im|-(u:ℤ))]
    exact_mod_cast (by simpa using this : 2*(z.im.natAbs:ℤ)<3*(u:ℤ))
  have prod : u^p=9*z.im.natAbs*R.natAbs := by
    simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg,show (9:ℤ).natAbs=9 by rfl] using congrArg Int.natAbs eq
  have base (i : ℕ) : 27*(i+5)≤2*(3:ℕ)^(i+4) := by
    induction i with
    | zero => decide
    | succ i ih =>
      change 27*(i+6)≤2*3^(i+5)
      rw [show i+5=(i+4)+1 by omega,pow_succ]
      omega
  obtain ⟨i,hi⟩ : ∃ i : ℕ, p=i+5 := ⟨p-5,by omega⟩
  have exp : 27*p≤2*u^(i+4) := (hi ▸ base i).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left u3 _))
  by_contra! smallR
  have ord := Nat.mul_le_mul_left (9*z.im.natAbs) smallR
  have strict := Nat.mul_lt_mul_of_pos_right lt (by omega : 0<9*p)
  have pw : u^p=u^(i+4)*u := by rw [hi,pow_succ]
  have bound := Nat.mul_le_mul_right u exp
  nlinarith

end BealLayers.QuinticCubes

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private theorem eisenstein_gap_norm (z : E) (u : ℕ) :
    (z-(u:E)).norm=(u:ℤ)^2-tr z*u+z.norm := by
  simp only [eis_norm,tr,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
  ring

private theorem translated_power_trace_dvd (z : E) {u p : ℕ} (pg : 0<p)
    (trace : tr (z^p)=(u:ℤ)^p) : (u:ℤ)∣tr ((z-(u:E))^p) := by
  let w := z-(u:E)
  let S := ∑ i ∈ Finset.range p, z^i*w^(p-1-i)
  have fact : S*(u:E)=z^p-w^p := by
    simpa only [S,w,sub_sub_cancel] using geom_sum₂_mul z w p
  have lin := congrArg tr fact
  have result : tr (S*(u:E))=tr S*(u:ℤ) := by
    simp [tr,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; ring
  rw [result,show tr (z^p-w^p)=tr (z^p)-tr (w^p) by simp [tr]; ring,trace] at lin
  have d : (u:ℤ)∣(u:ℤ)^p := dvd_pow_self _ pg.ne'
  exact (by rw [show tr (w^p)=(u:ℤ)^p-tr S*(u:ℤ) by omega]; exact dvd_sub d (dvd_mul_left _ _) : (u:ℤ)∣tr (w^p))

/-- The norm of the difference between the ordinary root and the Eisenstein
root exceeds one even when the trace need not be a unit. -/
theorem positive_layer_trace_gap_nonunit {x y : ℤ} {C p : ℕ}
    (L : SignedPowerLayer x y C p) (xp : 0<x) (yp : 0<y) (pg : 5≤p) :
    1<(L.u:ℤ)^2-tr L.z*L.u+L.v := by
  obtain ⟨ug,vs⟩ := positive_chamber L xp yp
  have arch := signed_power_size L.v_pos (by omega : 3≤p) L.linear L.quadratic
  have ub : 3≤L.u := by
    by_contra! small
    have two : L.u=2 := by omega
    rw [two] at vs arch
    norm_num at vs arch
    have three : L.v=3 := by omega
    have h := L.split 3 Nat.prime_three (three ▸ dvd_rfl)
    omega
  let w := L.z-(L.u:E)
  have wn : w.norm=(L.u:ℤ)^2-tr L.z*L.u+L.v := (eisenstein_gap_norm ..).trans (by rw [L.norm])
  have nz : w≠0 := by
    intro zero
    have zz := sub_eq_zero.mp zero
    have n := L.norm
    rw [zz,eis_norm] at n
    simp at n
    exact L.distinct (by exact_mod_cast n.symm)
  by_contra! low
  have one : w.norm=1 := by have := eis_norm_pos nz; omega
  have powone : (w^p).norm=1 := by rw [map_pow,one,one_pow]
  have b := trace_norm_bound (w^p)
  rw [powone] at b
  have pos : tr (w^p)≠0 := by
    intro zero
    have h := eis_discriminant (w^p)
    rw [zero,powone] at h
    have hm := congrArg (fun v:ℤ => v%3) h
    omega
  have dv := Int.natAbs_dvd_natAbs.mpr (translated_power_trace_dvd L.z (by omega : 0<p) L.power_trace)
  have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr pos) (by simpa [w] using dv : L.u∣(tr (w^p)).natAbs)
  have sq : (tr (w^p)).natAbs^2≤4 := by
    exact_mod_cast (by simpa only [Int.natCast_pow,Int.natCast_natAbs,sq_abs,mul_one] using b : (((tr (w^p)).natAbs:ℤ)^2)≤4)
  nlinarith

/-- The two primes of the quadratic factor have different trace residues
even when the linear factor has arbitrarily many distinct prime factors. -/
theorem unramified_layer_two_norm_primes {x y : ℤ} {C p : ℕ}
    (L : SignedPowerLayer x y C p) (xp : 0<x) (yp : 0<y) (pp : p.Prime) (pg : 5≤p) :
    ∃ s q : ℕ, s.Prime ∧ q.Prime ∧ s∣L.v ∧ q∣L.v ∧ s≠q ∧
      (s:ℤ)∣(L.u:ℤ)-tr L.z ∧ ¬(q:ℤ)∣(L.u:ℤ)-tr L.z ∧
      3∣s-1 ∧ 3∣q-1 := by
  have big := positive_layer_trace_gap_nonunit L xp yp pg
  obtain ⟨s,ss,sv,sm,_⟩ := prime_on_trace_norm_factor L.z L.cop L.norm L.power_trace big
  obtain ⟨ug,_⟩ := positive_chamber L xp yp
  have arch := signed_power_size L.v_pos (by omega : 3≤p) L.linear L.quadratic
  have vg : 1<L.v := by nlinarith only [ug,arch]
  obtain ⟨q,qq,qv,qm,_⟩ := norm_prime_on_trace_all pp pg L.cop L.u_pos arch vg
    L.no_three L.split L.norm L.power_trace
  exact ⟨s,q,ss,qq,sv,qv,fun e => qm (e ▸ sm),sm,qm,L.split s ss sv,L.split q qq qv⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private theorem cubic_power_prime {U V C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) :
    0<C ∧ ∃ p : ℕ, p.Prime ∧ 5≤p ∧ p∣r := by
  have cp : 0<C := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  have no3 : ¬3∣r := by
    rintro ⟨a,ra⟩
    apply fermatLastTheoremThree U V (C^a) up.ne' vp.ne' (pow_ne_zero _ cp.ne')
    rw [eq,ra,mul_comm 3 a,pow_mul]
  have no4 : ¬4∣r := by
    rintro ⟨a,ra⟩
    apply BealLayers.primitive_cubic_quartic_sum up vp co (c:=C^a)
    rw [eq,ra,mul_comm 4 a,pow_mul]
  obtain ⟨m,mg,mr,odd⟩ : ∃ m : ℕ, (1 < m) ∧ (m ∣ r) ∧ ¬(2 ∣ m) := by
    by_cases even : 2∣r
    · obtain ⟨m,h⟩ := even
      exact ⟨m,by omega,h ▸ dvd_mul_left _ _,by omega⟩
    · exact ⟨r,by omega,dvd_rfl,even⟩
  obtain ⟨p,pp,pm⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have p2 : p≠2 := fun h => odd (h ▸ pm)
  have p3 : p≠3 := fun h => no3 (h ▸ pm.trans mr)
  have := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have := pp.two_le
  exact ⟨cp,p,pp,by omega,pm.trans mr⟩

/-- A positive primitive cubic perfect power with unramified linear factor
has two different split primes off that factor. -/
theorem unramified_cubic_two_new_primes {U V C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) :
    ∃ s q : ℕ, s.Prime ∧ q.Prime ∧ s≠q ∧ s∣C ∧ q∣C ∧
      ¬s∣U+V ∧ ¬q∣U+V ∧ 3∣s-1 ∧ 3∣q-1 := by
  obtain ⟨cp,p,pp,pg,pr⟩ := cubic_power_prime up vp co rg eq
  have six : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro h
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using h) with t|t
    · have := Nat.le_of_dvd (by decide : 0<2) t; omega
    · have := Nat.le_of_dvd (by decide : 0<3) t; omega)
  have eqp : U^3+V^3=(C^(r/p))^p := by rwa [←pow_mul,Nat.div_mul_cancel pr]
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast up.ne' : (U:ℤ)≠0)
    (by exact_mod_cast vp.ne' : (V:ℤ)≠0) (pow_pos cp (r/p)) (co.cast (R:=ℤ))
    (by exact_mod_cast eqp) (by exact_mod_cast nr) six (pp.odd_of_ne_two (by omega))
  obtain ⟨s,q,ss,qq,sv,qv,sq,_,_,s3,q3⟩ := unramified_layer_two_norm_primes L
    (by exact_mod_cast up) (by exact_mod_cast vp) pp pg
  have line : U+V=L.u^p := by exact_mod_cast L.linear
  have out {t : ℕ} (tt : t.Prime) (tv : t∣L.v) : t∣C :=
    tt.dvd_of_dvd_pow (L.base ▸ dvd_mul_of_dvd_right tv _ : t∣C^(r/p))
  have fresh {t : ℕ} (tt : t.Prime) (tv : t∣L.v) (bad : t∣U+V) : False :=
    (Nat.not_coprime_of_dvd_of_dvd tt.one_lt (tt.dvd_of_dvd_pow (line ▸ bad)) tv) L.cop
  exact ⟨s,q,ss,qq,sq,out ss sv,out qq qv,fresh ss sv,fresh qq qv,s3,q3⟩

/-- Each prime of U+V survives in the output, together with two additional
primes from the quadratic factor. -/
theorem unramified_cubic_support_budget {U V C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) :
    (U+V).primeFactors.card+2≤C.primeFactors.card := by
  obtain ⟨s,q,ss,qq,sq,sc,qc,sn,qn,_,_⟩ := unramified_cubic_two_new_primes up vp co rg eq nr
  have cp := (cubic_power_prime up vp co rg eq).1
  have dl : U+V∣C^r := eq ▸ ((by decide : Odd (3:ℕ)).nat_add_dvd_pow_add_pow U V)
  have incl : (U+V).primeFactors⊆C.primeFactors := by
    intro t hit
    have tt := Nat.prime_of_mem_primeFactors hit
    exact tt.mem_primeFactors (tt.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hit).trans dl)) cp.ne'
  have qs : q∉(U+V).primeFactors := fun m => qn (Nat.dvd_of_mem_primeFactors m)
  have so : s∉insert q (U+V).primeFactors := by
    simp only [Finset.mem_insert,not_or]
    exact ⟨sq,fun h => sn (Nat.dvd_of_mem_primeFactors h)⟩
  have both : insert s (insert q (U+V).primeFactors)⊆C.primeFactors :=
    Finset.insert_subset (ss.mem_primeFactors sc cp.ne') (Finset.insert_subset (qq.mem_primeFactors qc cp.ne') incl)
  simpa only [Finset.card_insert_of_notMem qs,Finset.card_insert_of_notMem so] using Finset.card_le_card both

/-- With exactly three output primes, the unramified linear factor is
a prime power and the output exponent is a prime at least five or twice one. -/
theorem unramified_three_prime_signature {U V C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (nr : ¬3∣U+V)
    (three : C.primeFactors.card=3) :
    ∃ ℓ t p : ℕ, ℓ.Prime ∧ ℓ≠3 ∧ 0<t ∧ U+V=ℓ^t ∧ p.Prime ∧ 5≤p ∧
      (r=p ∨ r=2*p) := by
  have bound := unramified_cubic_support_budget up vp co rg eq nr
  obtain ⟨l,ll,ld⟩ := Nat.exists_prime_and_dvd (by omega : U+V≠1)
  have pos := Finset.card_pos.mpr (show (U+V).primeFactors.Nonempty from ⟨l,ll.mem_primeFactors ld (by omega)⟩)
  have isp := isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega : (U+V).primeFactors.card=1)
  obtain ⟨ℓ,t,lp,tg,h⟩ := isp
  rw [←Nat.prime_iff] at lp
  have l3 : ℓ≠3 := by
    rintro rfl
    exact nr (h ▸ dvd_pow_self 3 tg.ne')
  obtain ⟨p,pp,pg,shape⟩ := unramified_prime_power_line_exponent_shape up vp co rg eq lp l3 h.symm
  exact ⟨ℓ,t,p,lp,l3,tg,h.symm,pp,pg,shape⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- One digit beyond the order of the output determines the exact order of any
integer representative of a local power root. -/
theorem multiplicity_of_root_congruence {N p r x : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hx : x^r ≡ N [MOD p^(N.factorization p + 1)]) :
    N.factorization p = r * x.factorization p := by
  let e := N.factorization p
  have cut : ¬ p^(e+1) ∣ x^r := fun dv => Nat.pow_succ_factorization_not_dvd hN.ne' hp ((hx.dvd_iff dvd_rfl).mp dv)
  have xnz : x^r ≠ 0 := fun hz => cut (hz ▸ dvd_zero _)
  have low : e ≤ (x^r).factorization p :=
    (hp.pow_dvd_iff_le_factorization xnz).mp ((hx.dvd_iff (pow_dvd_pow p (Nat.le_succ e))).mpr
      ((hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl))
  have high : ¬ e+1 ≤ (x^r).factorization p :=
    fun h => cut ((hp.pow_dvd_iff_le_factorization xnz).mpr h)
  have eq : e = (x^r).factorization p := by omega
  simpa only [e, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using eq

theorem power_iff_precision_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors,
       ∃ x : ℕ, x^r ≡ N [MOD p^(N.factorization p + 1)] := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    exact ⟨c, Nat.ModEq.refl _⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    obtain ⟨x,hx⟩ := roots p hp
    exact ⟨x.factorization p, multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩

/-- At every lower precision the zero residue passes, even at a prime whose
order rules out an integer root. -/
theorem zero_root_below_output_order {N p r k : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hr : 0 < r) (hk : k ≤ N.factorization p) : 0^r ≡ N [MOD p^k] := by
  rw [zero_pow hr.ne']
  exact ((hp.pow_dvd_iff_le_factorization hN.ne').mpr hk).zero_modEq_nat

theorem nonpower_has_precision_witness {N r : ℕ} (hN : 0 < N) (no : ¬∃ c : ℕ, N = c^r) :
    ∃ p ∈ N.primeFactors, ¬ r ∣ N.factorization p ∧
      ∀ x : ℕ, ¬ x^r ≡ N [MOD p^(N.factorization p+1)] := by
  have hm := mt (power_iff_factorization hN).2 no
  push_neg at hm
  obtain ⟨p,hp,mark⟩ := hm
  exact ⟨p,hp,mark,fun x hx => mark ⟨x.factorization p,
    multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem odd_pow_ternary {m : ℕ} (odd : Odd m) (a : ℕ) :
    (a:ZMod 3)^m=(a:ZMod 3) := by
  by_cases zero : (a:ZMod 3)=0
  · simp [zero,zero_pow odd.pos.ne']
  obtain ⟨k,hk⟩ := odd
  have sq : (a:ZMod 3)^2=1 := ZMod.pow_card_sub_one_eq_one zero
  rw [hk,pow_succ,pow_mul,sq,one_pow,one_mul]

private theorem odd_sum_ternary {x y m : ℕ} (odd : Odd m) :
    3∣x^m+y^m ↔ 3∣x+y := by
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff]
  push_cast
  rw [odd_pow_ternary odd,odd_pow_ternary odd]

/-- Each odd prime index, counted with multiplicity before taking the
last cube, costs a separate prime in addition to the two exterior norm primes. -/
theorem unramified_odd_cubic_tower_support {x y m C r : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (odd : Odd m) (nr : ¬3∣x+y) (rg : 3≤r)
    (eq : x^(3*m)+y^(3*m)=C^r) :
    (x+y).primeFactors.card+m.primeFactorsList.length+2≤C.primeFactors.card := by
  have cube : (x^m)^3+(y^m)^3=C^r := by simpa only [←pow_mul,Nat.mul_comm m 3] using eq
  have budget := unramified_cubic_support_budget (pow_pos xp m) (pow_pos yp m)
    ((co.pow_left m).pow_right m) rg cube (fun h => nr ((odd_sum_ternary odd).mp h))
  have big : 3≤x ∨ 3≤y := by
    by_contra! small
    rcases (show x=1 ∨ x=2 by omega) with rfl|rfl <;>
      rcases (show y=1 ∨ y=2 by omega) with rfl|rfl
    · have poweq : C^r=2 := by simpa using cube.symm
      have dv : r∣(2:ℕ).factorization 2 := by
        rw [←poweq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
        exact dvd_mul_right r _
      rw [Nat.prime_two.factorization_self] at dv
      have := Nat.le_of_dvd (by decide : 0<1) dv
      omega
    · exact nr (by decide)
    · exact nr (by decide)
    · exact (by decide : ¬Nat.Coprime 2 2) co
  have step := odd_index_support_lower_bound xp yp co big odd
  omega

/-- The unramified local conditions below force an obstructing prime,
even if the value of the sum has arbitrarily many prime divisors. -/
theorem unramified_split_prime_obstruction {U V r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (nr : ¬3∣U+V)
    (bad : let N := U^3+V^3
           (N.primeFactors.filter (fun t => ¬t∣U+V ∧ 3∣t-1)).card<2 ∨
           N.primeFactors.card<(U+V).primeFactors.card+2 ∨
           (N.primeFactors.card≤3 ∧ ¬∃ p : ℕ, p.Prime ∧ 5≤p ∧ (r=p ∨ r=2*p))) :
    let N := U^3+V^3
    ∃ q ∈ N.primeFactors, ¬r∣N.factorization q ∧
      (∀ k : ℕ, k≤N.factorization q → 0^r ≡ N [MOD q^k]) ∧
      (∀ a : ℕ, ¬a^r ≡ N [MOD q^(N.factorization q+1)]) ∧
      (∀ _hq : Fact q.Prime, ¬∃ z : ℤ_[q], (N:ℤ_[q])=z^r) := by
  let N := U^3+V^3
  have pos : 0<N := by dsimp [N]; positivity
  have nopow : ¬∃ C : ℕ, N=C^r := by
    rintro ⟨C,eq⟩
    have fac : N.primeFactors=C.primeFactors := by rw [eq,Nat.primeFactors_pow C (by omega)]
    have cn : C≠0 := by rintro rfl; simp [zero_pow (by omega : r≠0)] at eq; omega
    change (N.primeFactors.filter (fun t => ¬t∣U+V ∧ 3∣t-1)).card<2 ∨ _ at bad
    rw [fac] at bad
    rcases bad with small|small|⟨small,no⟩
    · obtain ⟨s,q,ss,qq,sq,sc,qc,sn,qn,s3,q3⟩ := unramified_cubic_two_new_primes up vp co rg eq nr
      let S := C.primeFactors.filter (fun t => ¬t∣U+V ∧ 3∣t-1)
      have mems : s∈S := Finset.mem_filter.mpr ⟨ss.mem_primeFactors sc cn,sn,s3⟩
      have memq : q∈S := Finset.mem_filter.mpr ⟨qq.mem_primeFactors qc cn,qn,q3⟩
      exact (not_lt_of_ge (Finset.one_lt_card_iff.mpr ⟨s,q,mems,memq,sq⟩)) small
    · exact small.not_ge (unramified_cubic_support_budget up vp co rg eq nr)
    · have three := cubic_output_at_least_three_primes up vp co rg eq
      obtain ⟨_,_,p,_,_,_,_,pp,pg,shape⟩ := unramified_three_prime_signature up vp co rg eq nr (by omega)
      exact no ⟨p,pp,pg,shape⟩
  obtain ⟨q,qm,order,finite⟩ := nonpower_has_precision_witness pos nopow
  refine ⟨q,qm,order,fun k hk => zero_root_below_output_order pos (Nat.prime_of_mem_primeFactors qm)
    (by omega) hk,finite,?_⟩
  rintro hq ⟨z,hz⟩
  exact order ⟨z.valuation,multiplicity_of_local_root hz⟩

end BealLayers.LocalGlobal

namespace BealLayers.QuinticCubes

/-- A primitive divisor of the Lucas quotient in the ramified cubic chamber.
The discriminant calculation explicitly excludes the ramification prime three. -/
theorem ramified_imaginary_prime {u v p : ℕ} {z : E} (pp : p.Prime)
    (p5 : 5≤p) (u3 : 3≤u) (small : v≤u^2) (uv : u.Coprime v)
    (norm : z.norm=(v:ℤ)) (val : (u:ℤ)^p= -9*(z^p).im) :
    ∃ r : ℕ, r.Prime ∧ r∣u ∧ r≠3 ∧ ¬(r:ℤ)∣z.im := by
  let R := lucasU (tr z) z.norm p
  have form : (u:ℤ)^p= -9*z.im*R := by rw [val,im_power_lucas]; dsimp [R]; ring
  have large := derivative_large p5 u3 small norm R form
  have prod : u^p=9*z.im.natAbs*R.natAbs := by
    simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg,show (9:ℤ).natAbs=9 by rfl] using congrArg Int.natAbs form
  have ur (r : ℕ) (hr : r.Prime) (d : r∣R.natAbs) : r∣u :=
    hr.dvd_of_dvd_pow (prod ▸ dvd_mul_of_dvd_right d _)
  have nv (r : ℕ) (hr : r.Prime) (d : r∣R.natAbs) : ¬r∣v :=
    fun rv => (Nat.not_coprime_of_dvd_of_dvd hr.one_lt (ur r hr d) rv) uv
  let n := p-1
  have pn : n+1=p := by dsimp [n]; omega
  have ci : (n:ℤ)+1=p := by exact_mod_cast pn
  obtain ⟨k,coeff⟩ := lucas_at_discriminant (tr z) z.norm n
  rw [pn,ci,eis_discriminant] at coeff
  change 2^n*R=(p:ℤ)*(tr z)^n+-3*z.im^2*k at coeff
  have discriminant := eis_discriminant z
  rw [norm] at discriminant
  have unitT (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣R.natAbs)
      (rd : (r:ℤ)∣ -3*z.im^2) : ¬(r:ℤ)∣tr z := by
    let : Fact r.Prime := ⟨hr⟩
    intro ht
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
    have d0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr rd
    have h := congrArg (fun a : ℤ => (a:ZMod r)) discriminant
    push_cast at h d0
    rw [zero,d0] at h
    have four : (4:ZMod r)≠0 := by
      intro f
      have rf := (ZMod.natCast_eq_zero_iff 4 r).mp (by simpa using f)
      have d2 := hr.dvd_of_dvd_pow (show r∣2^2 by simpa using rf)
      exact r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d2)
    apply nv r hr d
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    exact (mul_eq_zero.mp (show (4:ZMod r)*(v:ZMod r)=0 by linear_combination -h)).resolve_left four
  have force (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣R.natAbs)
      (disc : (r:ℤ)∣-3*z.im^2) : r=p := by
    have dR : (r:ℤ)∣R := Int.natAbs_dvd_natAbs.mp (by simpa using d)
    have e := dvd_mul_of_dvd_right dR (2^n:ℤ)
    rw [coeff] at e
    have df := (dvd_add_left (dvd_mul_of_dvd_left disc k)).mp e
    rcases (Nat.prime_iff_prime_int.mp hr).dvd_mul.mp df with d|dt
    · exact (Nat.prime_dvd_prime_iff_eq hr pp).mp (by exact_mod_cast d)
    · exact False.elim (unitT r hr r2 d disc ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow dt))
  have r3free : ¬3∣R.natAbs := by
    intro d
    have eq := force 3 Nat.prime_three (by decide) d (dvd_mul_of_dvd_left (by decide : (3:ℤ)∣-3) _)
    omega
  by_contra! none
  have divim (r : ℕ) (hr : r.Prime) (d : r∣R.natAbs) : (r:ℤ)∣z.im :=
    none r hr (ur r hr d) (by rintro rfl; exact r3free d)
  have only (r : ℕ) (hr : r.Prime) (d : r∣R.natAbs) : r=p := by
    have di := divim r hr d
    by_cases rt : r=2
    · subst r
      have dt : (2:ℤ)∣tr z := dvd_sub (dvd_mul_right 2 z.re) di
      have nV : ¬(2:ℤ)∣z.norm := by rw [norm]; exact_mod_cast nv 2 hr d
      obtain ⟨i,hi⟩ := pp.odd_of_ne_two (by omega)
      have m := lucas_odd_two dt nV i
      rw [show 2*i+1=p by omega] at m
      have zz : (2:ℤ)∣R := Int.natAbs_dvd_natAbs.mp (by simpa using d)
      exact False.elim (zero_ne_one (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr zz).symm.trans m))
    · exact force r hr rt d (dvd_mul_of_dvd_right (di.trans (dvd_pow_self _ (by decide : 2≠0))) _)
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : R.natAbs≠1)
  obtain rfl := only r hr rd
  have di := divim r hr rd
  obtain ⟨j,hj⟩ := rd
  obtain ⟨s,hs,sd⟩ := Nat.exists_prime_and_dvd (by rintro rfl; omega : j≠1)
  have sr := only s hs (hj ▸ dvd_mul_of_dvd_right sd _)
  subst s
  have sqR : r^2∣R.natAbs := by rw [hj,sq]; exact Nat.mul_dvd_mul_left _ sd
  have R2 : (r:ℤ)^2∣R := Int.natAbs_dvd_natAbs.mp (by simpa using sqR)
  have d2 : (r:ℤ)^2∣-3*z.im^2*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd di _) _) _
  have D := dvd_mul_of_dvd_right R2 (2^n:ℤ)
  rw [coeff] at D
  have rt := (dvd_add_left d2).mp D
  rw [sq] at rt
  have td := (mul_dvd_mul_iff_left (by exact_mod_cast hr.ne_zero : (r:ℤ)≠0)).mp rt
  exact unitT r hr (by omega) ⟨j,hj⟩ (dvd_mul_of_dvd_right (di.trans (dvd_pow_self _ (by decide : 2≠0))) _)
    ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow td)

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

def skewE : E := ⟨1,2⟩

theorem skew_trace_odd (z : E) (a : ℕ) :
    tr ((skewE*z)^(2*a+1))=(-3:ℤ)^(a+1)*(z^(2*a+1)).im := by
  have sq : skewE^2=(-3:E) := by decide
  have first (w : E) : tr (skewE*w)= -3*w.im := by
    simp [skewE,tr,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; ring
  have scale (t : ℤ) (w : E) : tr (algebraMap ℤ E t*w)=t*tr w := by
    simp [tr,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; ring
  rw [mul_pow,pow_succ,pow_mul,sq]
  have c : (-3:E)^a=algebraMap ℤ E ((-3:ℤ)^a) := by simp
  rw [c,mul_assoc,scale,first,pow_succ]; ring

theorem skew_reduced_iff {r n : ℕ} {z : E} (hr : r.Prime) (r3 : r≠3) (odd : Odd n) :
    (reduceE r (skewE*z))^n+(star (reduceE r (skewE*z)))^n=0 ↔ (r:ℤ)∣(z^n).im := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨j,hj⟩ := odd
  have ni : n=2*j+1 := by omega
  have hz := reduced_trace r ((skewE*z)^n)
  rw [map_pow,star_pow] at hz
  rw [hz,ni,skew_trace_odd,Int.cast_mul,Int.cast_pow]
  have nonzero : ((-3:ℤ):ZMod r)≠0 := by
    rw [Int.cast_neg,neg_ne_zero]
    intro e
    have d := (ZMod.natCast_eq_zero_iff 3 r).mp (by norm_cast at e ⊢)
    exact r3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp d)
  constructor
  · intro h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact (mul_eq_zero.mp (QuadraticAlgebra.algebraMap_inj.mp (h.trans (map_zero _).symm))).resolve_left
      (pow_ne_zero _ nonzero)
  · intro h
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h,mul_zero,map_zero]

theorem ramified_linear_order_on_layer {x y b p k : ℕ}
    (L : RamifiedPowerLayer x y b (p^(k+1))) (pp : p.Prime) (p5 : 5≤p) :
    ∃ r : ℕ, r.Prime ∧ r∣L.u ∧
      ((r%3=1 ∧ 6*p^(k+1)∣r-1) ∨ (r%3=2 ∧ 6*p^(k+1)∣r+1)) := by
  let m := p^k
  let U := L.u^m
  let V := L.v^m
  let Z := L.z^m
  have mp : 0 < m := Nat.pow_pos pp.pos
  have pk : p^(k+1)=m*p := pow_succ _ _
  have expE (z : E) : z^(p^(k+1))=(z^m)^p := (congrArg (z^·) pk).trans (pow_mul _ _ _)
  have expZ (a : ℤ) : a^(p^(k+1))=(a^m)^p := (congrArg (a^·) pk).trans (pow_mul _ _ _)
  have norm : Z.norm=(V:ℤ) := by simp [Z,V,map_pow,L.norm]
  have val : (U:ℤ)^p= -9*(Z^p).im := by
    dsimp [U,Z]
    rw [←expZ,←expE,L.imaginary]
  have u3 := Nat.le_of_dvd L.u_pos L.three_u
  have U3 : 3≤U := u3.trans (Nat.le_of_dvd (Nat.pow_pos L.u_pos) (dvd_pow_self _ mp.ne'))
  have sm : V≤U^2 := (Nat.pow_le_pow_left L.small m).trans_eq (pow_right_comm _ _ _)
  have cp : U.Coprime V := (L.cop.pow_left m).pow_right m
  obtain ⟨r,hr,rU,r3,ni⟩ := ramified_imaginary_prime pp p5 U3 sm cp norm val
  have ru := hr.dvd_of_dvd_pow rU
  let : Fact r.Prime := ⟨hr⟩
  have n3 : (3:ZMod r)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (fun d => r3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp d))
  have nv : (L.v:ZMod r)≠0 := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru ((ZMod.natCast_eq_zero_iff _ _).mp h)) L.cop
  have unit : IsUnit (reduceE r (skewE*L.z)) := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    rw [reduced_norm,map_mul,L.norm,show skewE.norm=3 by decide,Int.cast_mul,Int.cast_natCast]
    apply isUnit_iff_ne_zero.mpr
    norm_num
    exact ⟨n3,nv⟩
  have dip : (r:ℤ)∣(L.z^(p^(k+1))).im := by
    have eq := congrArg (fun a:ℤ => (a:ZMod r)) L.imaginary
    push_cast at eq
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr ru,zero_pow (pow_ne_zero _ pp.ne_zero)] at eq
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have c : -9=( -(3:ZMod r)) *3 := by norm_num
    rw [c] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr n3) n3)
  have po := pp.odd_of_ne_two (by omega)
  have sum := (skew_reduced_iff hr r3 po.pow).mpr dip
  have nz := mt (skew_reduced_iff hr r3 po.pow).mp ni
  have c6 : (6:ℕ).Coprime p := (pp.coprime_iff_not_dvd.mpr (by
    intro d
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using d) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp h; omega)).symm
  have pbig : 5≤p^(k+1) := p5.trans (Nat.le_of_dvd (Nat.pow_pos pp.pos)
    (dvd_pow_self _ (by omega : k+1≠0)))
  refine ⟨r,hr,ru,?_⟩
  rcases quadratic_ratio_order_power pp po hr r3 unit sum nz with ⟨h,rd⟩ | ⟨h,rd⟩
  · left; refine ⟨h,(c6.pow_right _).mul_dvd_of_dvd_of_dvd ?_ rd⟩
    obtain ⟨j,hj⟩ := hr.odd_of_ne_two (by rintro rfl; norm_num at h)
    omega
  · right; refine ⟨h,(c6.pow_right _).mul_dvd_of_dvd_of_dvd ?_ rd⟩
    obtain ⟨j,hj⟩ := hr.odd_of_ne_two (by rintro rfl; have := Nat.le_of_dvd (by decide : 0<2+1) rd; omega)
    omega

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

def largePrimeFactors (u : ℕ) := u.primeFactors.filter (fun r => 5≤r)

theorem packed_linear_product (s : Finset ℕ) (large : ∀ r∈s, 5≤r) (ne : s.Nonempty) :
    6*(∏ r∈s, ((r+1)/6)) ≤ (∏ r∈s, r)+1 := by
  induction s using Finset.induction_on with
  | empty => simp at ne
  | insert a s fresh ih =>
    have size := large a (Finset.mem_insert_self a s)
    have frac : 6*((a+1)/6)≤a+1 := by omega
    rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
    by_cases ns : s.Nonempty
    · have bound := ih (fun r hr => large r (Finset.mem_insert_of_mem hr)) ns
      let P := ∏ r∈s, r
      let A := (a+1)/6
      have pos : 0<P := Finset.prod_pos (fun r hr => by have := large r (Finset.mem_insert_of_mem hr); omega)
      have small : A≤a := by dsimp [A]; omega
      have slope : 2*A≤a+1 := by dsimp [A]; omega
      have aa := Nat.mul_le_mul_left A bound
      have tail := Nat.mul_le_mul_left (a-A) (show 1≤P by omega)
      change 6*(A*_)≤a*P+1
      change A*(6*_)≤A*(P+1) at aa
      have e : a-A+A=a := Nat.sub_add_cancel small
      nlinarith [congrArg (·*P) e]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ns,Finset.prod_empty,Finset.prod_empty,mul_one,mul_one]
      exact frac

/-- The exponent divides an lcm built solely from primes in the linear root.
The quotient (r+1)/6 accounts for both signs on primes congruent to ±1 mod 6. -/
theorem positive_linear_exponent_bound {x y : ℤ} {b n d : ℕ}
    (L : SignedPowerLayer x y b n) (xp : 0<x) (yp : 0<y) (np : 0<n)
    (dc : d.Coprime 6) (d1 : 1<d) (dd : d∣n) :
    d∣(largePrimeFactors L.u).lcm (fun r => (r+1)/6) ∧
      6*d ≤ (∏ r∈largePrimeFactors L.u, r)+1 := by
  let s := largePrimeFactors L.u
  let f (r : ℕ) := (r+1)/6
  have marks (p k : ℕ) (pp : p.Prime) (pk : p^(k+1)∣d) : ∃ r∈s, p^(k+1)∣f r := by
    have pd := (dvd_pow_self p (by omega : k+1≠0)).trans pk
    have p5 : 5≤p := by
      by_contra! small
      have := pp.two_le
      interval_cases p
      · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) pd (by decide)) dc
      · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) pd (by decide)) dc
      · norm_num at pp
    obtain ⟨h,hh⟩ := pk.trans dd
    have hp : 0<h := Nat.pos_of_ne_zero (fun eq0 => np.ne' (by simpa [eq0] using hh))
    let S := L.project (hh.trans (Nat.mul_comm _ _)) hp
    obtain ⟨r,hr,ru,rm⟩ := positive_linear_order_on_layer S xp yp pp p5
    have rl := hr.dvd_of_dvd_pow ru
    have pl : 5≤p^(k+1) := p5.trans (Nat.le_of_dvd (Nat.pow_pos pp.pos)
      (dvd_pow_self _ (by omega : k+1≠0)))
    have rp := hr.two_le
    have mark : 5≤r ∧ p^(k+1)∣f r := by
      rcases rm with ⟨_,h⟩|⟨_,h⟩
      · have bound := Nat.le_of_dvd (by omega : 0<r-1) h
        obtain ⟨j,hj⟩ := h
        rw [Nat.mul_assoc] at hj
        exact ⟨by omega,j,by dsimp [f]; omega⟩
      · have bound := Nat.le_of_dvd (by omega : 0<r+1) h
        obtain ⟨j,hj⟩ := h
        rw [Nat.mul_assoc] at hj
        exact ⟨by omega,j,by dsimp [f]; omega⟩
    exact ⟨r,Finset.mem_filter.mpr ⟨hr.mem_primeFactors rl L.u_pos.ne',mark.1⟩,mark.2⟩
  have lcm : d∣s.lcm f := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp pd
    obtain _|k := k
    · simp
    obtain ⟨r,hr,rd⟩ := marks p k pp pd
    exact rd.trans (Finset.dvd_lcm hr)
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  obtain ⟨r,hr,_⟩ := marks p 0 pp (by simpa using pd)
  have high (r : ℕ) (hr : r∈s) : 5≤r := (Finset.mem_filter.mp hr).2
  have positive (r : ℕ) (hr : r∈s) : 0<f r := by dsimp [f]; have := high r hr; omega
  have le := Nat.le_of_dvd (Finset.prod_pos positive) (lcm.trans (s.lcm_dvd_prod _))
  exact ⟨lcm,(Nat.mul_le_mul_left 6 le).trans (packed_linear_product s high ⟨r,hr⟩)⟩

/-- Two independent prime factors of full prime-power order in the public
positive sum-of-cubes entry point. -/
theorem positive_cubic_two_prime_marks {x y b N p k : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^N) (no3 : ¬3∣x+y)
    (pp : p.Prime) (p5 : 5≤p) (pk : p^(k+1)∣N) :
    ∃ r q : ℕ, r.Prime ∧ r∣b ∧ (6*p^(k+1)∣r-1 ∨ 6*p^(k+1)∣r+1) ∧
      q.Prime ∧ q∣b ∧ 6*p^(k+1)∣q-1 ∧ r≠q := by
  obtain ⟨h,hh⟩ := pk
  let B := b^h
  have pose : x^3+y^3=B^(p^(k+1)) := by rw [eq,hh,Nat.mul_comm,pow_mul]
  have p6 : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro d
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using d) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp h; omega)
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast xp.ne') (by exact_mod_cast yp.ne')
    (Nat.pow_pos bp (n:=h)) (xy.cast (R:=ℤ)) (by exact_mod_cast pose) (by exact_mod_cast no3)
    (p6.pow_left _) ((pp.odd_of_ne_two (by omega)).pow)
  obtain ⟨r,hr,ru,rm⟩ := positive_linear_order_on_layer L (by exact_mod_cast xp) (by exact_mod_cast yp) pp p5
  obtain ⟨q,hq,qv,qm,-⟩ := order_on_signed_prime_power_layer L pp p5
  refine ⟨r,q,hr,hr.dvd_of_dvd_pow (show r∣b^h by rw [L.base]; exact dvd_mul_of_dvd_left ru _),
    rm.imp And.right And.right,hq,
    hq.dvd_of_dvd_pow (show q∣b^h by rw [L.base]; exact dvd_mul_of_dvd_right qv _),qm,?_⟩
  rintro rfl
  exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru qv) L.cop

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- Explicit simultaneous lower bounds for the squarefree base and for the
size of the perfect power in the positive unramified cubic chamber. -/
theorem positive_cubic_global_bounds {x y b n : ℕ} (xp : 0<x) (yp : 0<y) (bp : 0<b)
    (xy : x.Coprime y) (eq : x^3+y^3=b^n) (no3 : ¬3∣x+y) (dc : n.Coprime 6) (n1 : 1<n) :
    36*n^2 ≤ (∏ q∈b.primeFactors, q)+1 ∧ (6*n-1)^(3*n)≤4*b^n := by
  have no2 : ¬2∣n := fun d =>
    (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) d (by decide)) dc
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast xp.ne') (by exact_mod_cast yp.ne')
    bp (xy.cast (R:=ℤ)) (by exact_mod_cast eq) (by exact_mod_cast no3) dc
    (Nat.odd_iff.mpr (by omega))
  obtain ⟨-,lb⟩ := positive_linear_exponent_bound L (by exact_mod_cast xp)
    (by exact_mod_cast yp) (by omega) dc n1 dvd_rfl
  obtain ⟨-,vb⟩ := signed_layer_exponent_bound L (by omega) dc n1 dvd_rfl
  let Ru := ∏ r∈L.u.primeFactors, r
  let Rv := ∏ r∈L.v.primeFactors, r
  have ru_pos : 0<Ru := Finset.prod_pos (fun r hr => Nat.pos_of_mem_primeFactors hr)
  have lu := Nat.le_of_dvd ru_pos (Finset.prod_dvd_prod_of_subset (largePrimeFactors L.u)
    L.u.primeFactors id (Finset.filter_subset _ _))
  change (∏ r∈largePrimeFactors L.u, r)≤Ru at lu
  have urad : 6*n-1≤Ru := by omega
  have uu := urad.trans (Nat.le_of_dvd L.u_pos L.u.prod_primeFactors_dvd)
  have rad : (∏ r∈b.primeFactors, r)=Ru*Rv := by
    calc _ = ∏ r∈(L.u*L.v).primeFactors, r := congrArg (fun w:ℕ => ∏ r∈w.primeFactors, r) L.base
         _ = _ := by rw [Nat.primeFactors_mul L.u_pos.ne' L.v_pos.ne',Finset.prod_union L.cop.disjoint_primeFactors]
  constructor
  · rw [rad]
    change 6*n<Rv at vb
    have lower := Nat.mul_le_mul urad (show 6*n+1≤Rv by omega)
    have off : 6*n-1+1=6*n := by omega
    nlinarith [congrArg (fun t:ℕ => t*t) off]
  · have l := L.linear
    have lin : x+y=L.u^n := by exact_mod_cast l
    have geo : (x+y)^3≤4*b^n := by
      have eqZ : (x:ℤ)^3+(y:ℤ)^3=(b:ℤ)^n := by exact_mod_cast eq
      have G : ((x:ℤ)+y)^3≤4*(b:ℤ)^n := by
        nlinarith [mul_nonneg (show 0≤(x:ℤ)+y by positivity) (sq_nonneg ((x:ℤ)-y))]
      exact_mod_cast G
    rw [lin,←pow_mul,Nat.mul_comm] at geo
    exact (Nat.pow_le_pow_left uu _).trans geo

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem prime_ge_five_coprime_six {p : ℕ} (pp : p.Prime) (p5 : 5≤p) : p.Coprime 6 := by
  apply pp.coprime_iff_not_dvd.mpr
  intro div
  rcases pp.dvd_mul.mp (show p∣2*3 by simpa using div) with d|d
  · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d; omega
  · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp d; omega

/-- Every positive primitive sum of two cubes that is a power acquires a
full prime-power order mark in the common support of its base and linear
factor. This includes the ramified prime-three chamber. -/
theorem positive_cubic_global_linear_mark {x y b N p k : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^N) (pp : p.Prime) (p5 : 5≤p)
    (pk : p^(k+1)∣N) :
    ∃ r : ℕ, r.Prime ∧ r∣b ∧ r∣x+y ∧
      ((r%3=1 ∧ 6*p^(k+1)∣r-1) ∨ (r%3=2 ∧ 6*p^(k+1)∣r+1)) := by
  obtain ⟨h,hh⟩ := pk
  let B := b^h
  have pose : x^3+y^3=B^(p^(k+1)) := by rw [eq,hh,Nat.mul_comm,pow_mul]
  have cp := (prime_ge_five_coprime_six pp p5).pow_left (k+1)
  have po := (pp.odd_of_ne_two (by omega)).pow (n:=k+1)
  by_cases ram : 3∣x+y
  · obtain ⟨L⟩ := ramified_power_layer xp yp (Nat.pow_pos bp) xy pose ram cp po
    obtain ⟨r,hr,ru,rm⟩ := ramified_linear_order_on_layer L pp p5
    have rb : r∣b := hr.dvd_of_dvd_pow
      (show r∣b^h by rw [L.base]; exact dvd_mul_of_dvd_left ru _)
    have r3 : r≠3 := by rintro rfl; rcases rm with ⟨m,_⟩|⟨m,_⟩ <;> norm_num at m
    have rlin : r∣3*(x+y) := L.linear ▸ dvd_pow ru (pow_ne_zero _ pp.ne_zero)
    exact ⟨r,hr,rb,(hr.dvd_mul.mp rlin).resolve_left
      (fun d => r3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp d)),rm⟩
  · obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast xp.ne') (by exact_mod_cast yp.ne')
      (Nat.pow_pos bp (n:=h)) (xy.cast (R:=ℤ)) (by exact_mod_cast pose) (by exact_mod_cast ram) cp po
    obtain ⟨r,hr,ru,rm⟩ := positive_linear_order_on_layer L (by exact_mod_cast xp) (by exact_mod_cast yp) pp p5
    have rb : r∣b := hr.dvd_of_dvd_pow
      (show r∣b^h by rw [L.base]; exact dvd_mul_of_dvd_left ru _)
    have l : x+y=L.u^(p^(k+1)) := by exact_mod_cast L.linear
    exact ⟨r,hr,rb,l ▸ dvd_pow ru (pow_ne_zero _ pp.ne_zero),rm⟩

/-- All coprime-to-six exponent divisors simultaneously divide an explicit
least common multiple over the prime divisors of gcd(b,x+y). -/
theorem positive_cubic_global_spectrum {x y b N d : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^N) (dc : d.Coprime 6)
    (d1 : 1<d) (dd : d∣N) :
    d∣(largePrimeFactors (b.gcd (x+y))).lcm (fun r => (r+1)/6) ∧
      6*d ≤ (∏ r∈largePrimeFactors (b.gcd (x+y)), r)+1 := by
  let g := b.gcd (x+y)
  let s := largePrimeFactors g
  let f (r : ℕ) := (r+1)/6
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ bp
  have mark (p k : ℕ) (pp : p.Prime) (pk : p^(k+1)∣d) : ∃ r∈s, p^(k+1)∣f r := by
    have pd := (dvd_pow_self p (by omega : k+1≠0)).trans pk
    have p5 : 5≤p := by
      by_contra! bnd
      have := pp.two_le
      interval_cases p
      · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) pd (by decide)) dc
      · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) pd (by decide)) dc
      · norm_num at pp
    obtain ⟨r,hr,rb,rl,rm⟩ := positive_cubic_global_linear_mark xp yp bp xy eq pp p5 (pk.trans dd)
    have pl : 5≤p^(k+1) := p5.trans (Nat.le_of_dvd (Nat.pow_pos pp.pos)
      (dvd_pow_self _ (by omega : k+1≠0)))
    have rp := hr.two_le
    have result : 5≤r ∧ p^(k+1)∣f r := by
      rcases rm with ⟨_,h⟩|⟨_,h⟩
      · have := Nat.le_of_dvd (by omega : 0<r-1) h
        obtain ⟨j,hj⟩ := h
        rw [Nat.mul_assoc] at hj
        exact ⟨by omega,j,by dsimp [f]; omega⟩
      · have := Nat.le_of_dvd (by omega : 0<r+1) h
        obtain ⟨j,hj⟩ := h
        rw [Nat.mul_assoc] at hj
        exact ⟨by omega,j,by dsimp [f]; omega⟩
    exact ⟨r,Finset.mem_filter.mpr ⟨hr.mem_primeFactors (Nat.dvd_gcd rb rl) gp.ne',result.1⟩,result.2⟩
  have all : d∣s.lcm f := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp pk
    obtain _|k := k
    · simp
    obtain ⟨r,hr,rd⟩ := mark p k pp pk
    exact rd.trans (Finset.dvd_lcm hr)
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  obtain ⟨r,hr,_⟩ := mark p 0 pp (by simpa using pd)
  have high (r : ℕ) (hr : r∈s) : 5≤r := (Finset.mem_filter.mp hr).2
  have pos (r : ℕ) (hr : r∈s) : 0<f r := by dsimp [f]; have := high r hr; omega
  have le := Nat.le_of_dvd (Finset.prod_pos pos) (all.trans (s.lcm_dvd_prod _))
  exact ⟨all,(Nat.mul_le_mul_left 6 le).trans (packed_linear_product s high ⟨r,hr⟩)⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- For every exponent above two, the cubical and quartic obstructions
leave an odd index (equal to the exponent or half of it) in a concrete
finite spectrum supported on the linear factor. -/
theorem all_cubic_exponent_spectrum {x y b n : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^n) (n3 : 3≤n) :
    ∃ d : ℕ, 1<d ∧ d.Coprime 6 ∧ (n=d ∨ n=2*d) ∧
      (d∣(largePrimeFactors (b.gcd (x+y))).lcm (fun r => (r+1)/6)) ∧
      6*d≤(∏r∈largePrimeFactors (b.gcd (x+y)), r)+1 := by
  have no3 : ¬3∣n := by
    rintro ⟨i,hi⟩
    apply fermatLastTheoremThree x y (b^i) xp.ne' yp.ne' (pow_ne_zero _ bp.ne')
    rw [eq,hi,Nat.mul_comm,pow_mul]
  have no4 : ¬4∣n := by
    rintro ⟨i,hi⟩
    apply BealLayers.primitive_cubic_quartic_sum xp yp xy (c:=b^i)
    rw [eq,hi,Nat.mul_comm,pow_mul]
  obtain ⟨d,d1,dd,do2⟩ : ∃ d : ℕ, 1<d ∧ (n=d ∨ n=2*d) ∧ ¬2∣d := by
    by_cases ev : 2∣n
    · obtain ⟨i,hi⟩ := ev
      exact ⟨i,by omega,Or.inr hi,by omega⟩
    · exact ⟨n,by omega,Or.inl rfl,ev⟩
  have dn : d∣n := by rcases dd with h|h <;> rw [h] <;> simp
  have do3 : ¬3∣d := fun h => no3 (h.trans dn)
  have dc : d.Coprime 6 := by
    apply Nat.Coprime.mul_right (n:=2) (m:=3)
    · exact (Nat.prime_three.coprime_iff_not_dvd.mpr do3).symm
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr do2).symm
  obtain ⟨D,B⟩ := positive_cubic_global_spectrum xp yp bp xy eq dc d1 dn
  exact ⟨d,d1,dc,dd,D,B⟩

/-- A primitive positive sum of two cubes that is a perfect power of
exponent at least three must have a prime at least 29 in its base and
in its linear factor. -/
theorem cubic_requires_large_prime {x y b n : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^n) (n3 : 3≤n) :
    ∃ r : ℕ, r.Prime ∧ 29≤r ∧ r∣b ∧ r∣x+y := by
  obtain ⟨d,d1,dc,dd,-,-⟩ := all_cubic_exponent_spectrum xp yp bp xy eq n3
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have p5 : 5≤p := by
    by_contra! hi
    have := pp.two_le
    interval_cases p
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) pd (by decide)) dc
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) pd (by decide)) dc
    · norm_num at pp
  have pn : p∣n := by rcases dd with hi|hi <;> rw [hi]; exact pd; exact dvd_mul_of_dvd_right pd _
  obtain ⟨r,hr,rb,rl,hm⟩ := positive_cubic_global_linear_mark xp yp bp xy eq pp p5
    (k:=0) (by simpa using pn)
  have rp := hr.two_le
  rcases hm with ⟨_,h⟩|⟨_,h⟩
  · have := Nat.le_of_dvd (by omega : 0<r-1) (show 6*p∣r-1 by simpa using h)
    exact ⟨r,hr,by omega,rb,rl⟩
  · have := Nat.le_of_dvd (by omega : 0<r+1) (show 6*p∣r+1 by simpa using h)
    exact ⟨r,hr,by omega,rb,rl⟩

theorem cubic_exponent_bound_by_base {x y b n : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^n) (n3 : 3≤n) :
    3*n ≤ (∏r∈b.primeFactors, r)+1 := by
  obtain ⟨d,_,_,dd,-,bound⟩ := all_cubic_exponent_spectrum xp yp bp xy eq n3
  have sub : largePrimeFactors (b.gcd (x+y))⊆b.primeFactors := by
    intro q h
    have qg := (Finset.mem_filter.mp h).1
    exact (Nat.prime_of_mem_primeFactors qg).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors qg).trans (Nat.gcd_dvd_left _ _)) bp.ne'
  have l := Nat.le_of_dvd (Finset.prod_pos (fun q hq => Nat.pos_of_mem_primeFactors hq))
    (Finset.prod_dvd_prod_of_subset _ _ id sub)
  change (∏r∈largePrimeFactors (b.gcd (x+y)), r)≤∏r∈b.primeFactors,r at l
  rcases dd with hi|hi <;> omega

end BealLayers.QuinticCubes

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- Every large prime of the output exponent requires a different prime in
the linear factor whose split or inert period is divisible by that exponent prime. -/
theorem cubic_ramified_resonant_prime {U V C r p : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (_ram : 3∣U+V)
    (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    ∃ q : ℕ, q.Prime ∧ q∣U+V ∧ q≠3 ∧ q≠p ∧ p∣(if q%3=1 then q-1 else q+1) := by
  have cp : 0<C := by
    by_contra! h
    rw [Nat.le_zero.mp h,zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  obtain ⟨q,qq,_,ql,cases⟩:=positive_cubic_global_linear_mark up vp cp co eq pp pg
    (k:=0) (by simpa using pr)
  obtain ⟨q3,mark⟩ : q≠3 ∧ 6*p∣(if q%3=1 then q-1 else q+1) := by
    rcases cases with ⟨h,d⟩|⟨h,d⟩
    · exact ⟨by omega,by simpa [h] using d⟩
    · exact ⟨by omega,by simpa [h] using d⟩
  have pos : 0<(if q%3=1 then q-1 else q+1) := by have := qq.two_le; split_ifs <;> omega
  have high := Nat.le_of_dvd pos mark
  refine ⟨q,qq,ql,q3,?_,(dvd_mul_left p 6).trans mark⟩
  split_ifs at high <;> omega

private theorem double_prime_period {p q : ℕ} (pp : p.Prime) (pg : 5≤p) (qq : q.Prime)
    (hit : p∣(if q%3=1 then q-1 else q+1)) :
    2*p∣(if q%3=1 then q-1 else q+1) := by
  have qtwo : q≠2 := by
    rintro rfl
    have h : p∣3 := by simpa using hit
    have := Nat.le_of_dvd (by decide : 0<3) h
    omega
  have qo := qq.odd_of_ne_two qtwo
  have evenPeriod : 2∣(if q%3=1 then q-1 else q+1) := by
    obtain ⟨k,hk⟩ := qo
    split_ifs <;> omega
  have sep := Nat.prime_two.coprime_iff_not_dvd.mpr (pp.odd_of_ne_two (by omega)).not_two_dvd_nat
  exact sep.mul_dvd_of_dvd_of_dvd evenPeriod hit

/-- A three-prime ramified output has precisely two linear primes. Every
large prime of the output exponent must divide the same signed period of q;
the remaining output prime s has order condition 6 | s-1. -/
theorem cubic_ramified_three_prime_signature {U V C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (ram : 3∣U+V)
    (small : C.primeFactors.card≤3) :
    ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ q≠3 ∧ s≠3 ∧ q≠s ∧
      (U+V).primeFactors={3,q} ∧ C.primeFactors={3,q,s} ∧ ¬s∣U+V ∧ 6∣s-1 ∧
      ∀ p : ℕ, p.Prime → 5≤p → p∣r →
        2*p∣(if q%3=1 then q-1 else q+1) ∧ 2*p≤q+1 := by
  have lp : U+V≠0 := by omega
  have cp : C≠0 := by
    rintro rfl
    rw [zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  have odd : Odd 3 := by decide
  have lm := Nat.prime_three.mem_primeFactors ram lp
  have below : (U+V).primeFactors ⊆ C.primeFactors := by
    have sub := Nat.primeFactors_mono (odd.nat_add_dvd_pow_add_pow U V)
      (by positivity : U^3+V^3≠0)
    rwa [eq,Nat.primeFactors_pow C (by omega)] at sub
  obtain ⟨q,qq,qg,_,ql⟩:=cubic_requires_large_prime up vp (Nat.pos_of_ne_zero cp) co eq rg
  have qm := qq.mem_primeFactors ql lp
  have q3 : q≠3 := by omega
  obtain ⟨s,ss,sc,sl⟩:=OMA.R_BealConjecture_beal_conjecture_R3.exists_new_prime up vp co odd (by decide) (by omega) eq
  have period : 6∣s-1 := by
    simpa using OMA.R_BealConjecture_beal_conjecture_R3.new_prime_congruence (k:=0) Nat.prime_three odd ss co
      (by simpa [eq] using (dvd_pow sc (by omega : r≠0))) (by simpa using sl)
  have s3 : s≠3 := fun h => sl (h ▸ ram)
  have qs : q≠s := fun h => sl (h ▸ Nat.dvd_of_mem_primeFactors qm)
  have full : C.primeFactors={3,q,s} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact below lm
      · exact below qm
      · exact ss.mem_primeFactors sc cp
    · simpa [q3.symm,s3.symm,qs] using small
  have linear : (U+V).primeFactors={3,q} := by
    ext t
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro m
      have h := below m
      rw [full] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with e|e|e
      · exact Or.inl e
      · exact Or.inr e
      · exact (sl (e ▸ Nat.dvd_of_mem_primeFactors m)).elim
    · rintro (rfl|rfl)
      · exact lm
      · exact qm
  refine ⟨q,s,Nat.prime_of_mem_primeFactors qm,ss,q3,s3,qs,linear,full,sl,period,?_⟩
  intro p pp pg pr
  obtain ⟨t,tp,tl,t3,_,res⟩:=cubic_ramified_resonant_prime up vp co rg eq ram pp pg pr
  have tm:=tp.mem_primeFactors tl lp
  rw [linear,Finset.mem_insert,Finset.mem_singleton] at tm
  obtain rfl := tm.resolve_left t3
  have evenPeriod := double_prime_period pp pg tp res
  refine ⟨evenPeriod,?_⟩
  have two := tp.two_le
  split_ifs at evenPeriod with split
  · have := Nat.le_of_dvd (by omega : 0<t-1) evenPeriod
    omega
  · exact Nat.le_of_dvd (by omega) evenPeriod

/-- A single non-3 linear prime absorbs the entire odd part of the output
exponent, with multiplicities. The sign is fixed by this prime modulo three. -/
theorem cubic_unique_large_linear_period {U V C r q : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (qq : q.Prime)
    (only : ∀ t : ℕ, t.Prime → 5≤t → t∣U+V → t=q) :
    29≤q ∧ 3*r∣(if q%3=1 then q-1 else q+1) ∧
      (Odd r → 6*r∣(if q%3=1 then q-1 else q+1)) ∧ 3*r≤q+1 := by
  have cp : 0<C := by
    by_contra! h
    rw [Nat.le_zero.mp h,zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  obtain ⟨v,vv,vg,_,vl⟩:=cubic_requires_large_prime up vp cp co eq rg
  have qg : 29≤q := only v vv (by omega) vl ▸ vg
  obtain ⟨d,dg,_,shape,packed,_⟩:=all_cubic_exponent_spectrum up vp cp co eq rg
  have absorb : d∣(q+1)/6 := packed.trans (Finset.lcm_dvd (by
    intro t mt
    obtain ⟨m,high⟩:=Finset.mem_filter.mp mt
    have tl := (Nat.dvd_of_mem_primeFactors m).trans (Nat.gcd_dvd_right C (U+V))
    have tq := only t (Nat.prime_of_mem_primeFactors m) high tl
    rw [tq]))
  have qo := qq.odd_of_ne_two (by omega)
  have nt : ¬3∣q := fun h => (by omega : 3≠q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qq).mp h)
  have signed : (if q%3=1 then q-1 else q+1)=6*((q+1)/6) := by
    obtain ⟨k,hk⟩:=qo
    split_ifs <;> omega
  have six : 6*d∣(if q%3=1 then q-1 else q+1) := signed ▸ Nat.mul_dvd_mul_left 6 absorb
  have three : 3*r∣(if q%3=1 then q-1 else q+1) := by
    apply Dvd.dvd.trans _ six
    rcases shape with e|e
    · rw [e]
      exact Nat.mul_dvd_mul_right (by decide : 3∣6) d
    · rw [e,←Nat.mul_assoc]
  refine ⟨qg,three,?_,?_⟩
  · intro odd
    apply Dvd.dvd.trans _ six
    rcases shape with e|e
    · rw [e]
    · exact (odd.not_two_dvd_nat (e ▸ dvd_mul_right 2 d)).elim
  · split_ifs at three
    · have := Nat.le_of_dvd (by omega : 0<q-1) three
      omega
    · exact Nat.le_of_dvd (by omega) three

theorem cubic_single_linear_period {U V C r q : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (qq : q.Prime)
    (lin : (U+V).primeFactors={3,q}) :
    3*r∣(if q%3=1 then q-1 else q+1) ∧
      (Odd r → 6*r∣(if q%3=1 then q-1 else q+1)) ∧ 3*r≤q+1 := by
  apply (cubic_unique_large_linear_period up vp co rg eq qq ?_).2
  intro v vv vg vl
  have m := vv.mem_primeFactors vl (by omega : U+V≠0)
  rw [lin,Finset.mem_insert,Finset.mem_singleton] at m
  exact m.resolve_left (by omega)

theorem cubic_ramified_three_prime_synchronized {U V C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (ram : 3∣U+V)
    (small : C.primeFactors.card≤3) :
    ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ q≠3 ∧ s≠3 ∧ q≠s ∧
      (U+V).primeFactors={3,q} ∧ C.primeFactors={3,q,s} ∧ ¬s∣U+V ∧ 6∣s-1 ∧
      3*r∣(if q%3=1 then q-1 else q+1) ∧
      (Odd r → 6*r∣(if q%3=1 then q-1 else q+1)) ∧ 3*r≤q+1 := by
  obtain ⟨q,s,qq,ss,q3,s3,qs,lin,full,sl,six,_⟩ :=
    cubic_ramified_three_prime_signature up vp co rg eq ram small
  exact ⟨q,s,qq,ss,q3,s3,qs,lin,full,sl,six,cubic_single_linear_period up vp co rg eq qq lin⟩

/-- The distinct primes of the three-prime ramified branch determine the
full factor exponents, including the single extra factor three in the cofactor. -/
theorem cubic_three_prime_factor_exponents {U V C r q s : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (qq : q.Prime) (ss : s.Prime)
    (q3 : q≠3) (s3 : s≠3) (qs : q≠s) (lin : (U+V).primeFactors={3,q})
    (full : C.primeFactors={3,q,s}) :
    ∃ a b c : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ C=3^a*q^b*s^c ∧
      U+V=3^(r*a-1)*q^(r*b) ∧ (U^3+V^3)/(U+V)=3*s^(r*c) := by
  have lp : U+V≠0 := by omega
  have cp : C≠0 := by
    rintro rfl
    rw [zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  let a := C.factorization 3
  let b := C.factorization q
  let c := C.factorization s
  have m3 : 3∈C.primeFactors := by simp [full]
  have mq : q∈C.primeFactors := by simp [full]
  have ms : s∈C.primeFactors := by simp [full]
  have ap : 0<a := Nat.prime_three.factorization_pos_of_dvd cp (Nat.dvd_of_mem_primeFactors m3)
  have bp : 0<b := qq.factorization_pos_of_dvd cp (Nat.dvd_of_mem_primeFactors mq)
  have cp' : 0<c := ss.factorization_pos_of_dvd cp (Nat.dvd_of_mem_primeFactors ms)
  have cf : C=3^a*q^b*s^c := by
    simpa [full,a,b,c,q3.symm,s3.symm,qs,mul_assoc] using Nat.prod_primeFactors_pow_factorization cp
  have ram := Nat.dvd_of_mem_primeFactors (show 3∈(U+V).primeFactors by simp [lin])
  have ql := Nat.dvd_of_mem_primeFactors (show q∈(U+V).primeFactors by simp [lin])
  have val3 := odd_linear_multiplicity up co (by decide : Odd 3) Nat.prime_three ram
  have valq := odd_linear_multiplicity up co (by decide : Odd 3) qq ql
  have qd : ¬q∣3 := fun h => q3 ((Nat.prime_dvd_prime_iff_eq qq Nat.prime_three).mp h)
  rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.prime_three.factorization_self] at val3
  rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd qd,add_zero] at valq
  change r*a=(U+V).factorization 3+1 at val3
  change r*b=(U+V).factorization q at valq
  have lf : U+V=3^(r*a-1)*q^(r*b) := by
    simpa [lin,q3.symm,val3,valq] using Nat.prod_primeFactors_pow_factorization lp
  have fac : (U+V)*(3*s^(r*c))=C^r := by
    calc
      _ = (3^(r*a-1)*3)*q^(r*b)*s^(r*c) := by rw [lf]; ring
      _ = 3^(r*a)*q^(r*b)*s^(r*c) := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤r*a)]
      _ = C^r := by rw [cf,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul]; simp only [Nat.mul_comm r]
  refine ⟨a,b,c,ap,bp,cp',cf,lf,?_⟩
  rw [eq,←fac,Nat.mul_div_cancel_left _ (by omega : 0<U+V)]

/-- In the ramified branch an even output requires a fourth prime: neither
the common linear-period prime nor the complement can be two. -/
theorem cubic_ramified_even_output_four {U V C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (ram : 3∣U+V)
    (evenC : 2∣C) : 4≤C.primeFactors.card := by
  by_contra! few
  obtain ⟨q,s,_,ss,_,_,_,_,full,_,six,_,_,high⟩:=
    cubic_ramified_three_prime_synchronized up vp co rg eq ram (by omega)
  have cp : C≠0 := by
    rintro rfl
    rw [zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  have mem := Nat.prime_two.mem_primeFactors evenC cp
  rw [full,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with h|h|h
  · omega
  · omega
  · subst s
    exact (by decide : ¬6∣2-1) six

theorem shared_cubic_six_output_four {A B C i j r : ℕ} (ap : 0<A) (bp : 0<B)
    (co : A.Coprime B) (ai : 3∣i) (bj : 3∣j) (rg : 3≤r) (eq : A^i+B^j=C^r)
    (six : 6∣C) : 4≤C.primeFactors.card := by
  let U := A^(i/3)
  let V := B^(j/3)
  have cube : U^3+V^3=C^r := by
    simpa only [U,V,←pow_mul,Nat.div_mul_cancel ai,Nat.div_mul_cancel bj] using eq
  have hit : 3∣U^3+V^3 := cube ▸ dvd_pow ((by decide : 3∣6).trans six) (by omega : r≠0)
  have ram : 3∣U+V := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    rw [Nat.cast_add,Nat.cast_pow U 3,Nat.cast_pow V 3,
      ZMod.pow_card (U:ZMod 3),ZMod.pow_card (V:ZMod 3)] at h
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h)
  exact cubic_ramified_even_output_four (pow_pos ap _) (pow_pos bp _) ((co.pow_left _).pow_right _)
    rg cube ram ((by decide : 2∣6).trans six)

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- At an inert prime, the cube map has an inverse on every residue,
including zero. Thus an inert divisor of a sum of cubes divides its linear factor. -/
theorem inert_prime_on_cubic_line {U V t : ℕ} (tp : t.Prime) (inert : t%3=2)
    (total : t∣U^3+V^3) : t∣U+V := by
  let : Fact t.Prime := ⟨tp⟩
  have recover (x : ZMod t) : (x^3)^(2*(t/3)+1)=x := by
    rw [←pow_mul,show 3*(2*(t/3)+1)=t+(t-1) by omega,pow_add,ZMod.pow_card,
      ←pow_succ',Nat.sub_add_cancel tp.pos,ZMod.pow_card]
  have sum := (ZMod.natCast_eq_zero_iff _ _).mpr total
  push_cast at sum
  have power : (U:ZMod t)^3=(-(V:ZMod t))^3 := by linear_combination sum
  have same := (recover (U:ZMod t)).symm.trans ((congrArg (fun z : ZMod t => z^(2*(t/3)+1)) power).trans (recover _))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination same

/-- With only three primes in the output base, an inert prime is at least
29 and its successor must contain the full signed exponent period. -/
theorem three_prime_cubic_inert_period {U V C r t : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (small : C.primeFactors.card≤3)
    (tp : t.Prime) (inert : t%3=2) (tc : t∣C) :
    29≤t ∧ 3*r∣t+1 ∧ (Odd r → 6*r∣t+1) := by
  have tl := inert_prime_on_cubic_line tp inert (eq ▸ tc.trans (dvd_pow_self C (by omega : r≠0)))
  have only (a : ℕ) (aa : a.Prime) (big : 5≤a) (al : a∣U+V) : a=t := by
    by_cases ram : 3∣U+V
    · obtain ⟨q,s,qq,ss,_,_,_,lin,_,_⟩ := cubic_ramified_three_prime_signature up vp co rg eq ram small
      have au := aa.mem_primeFactors al (by omega : U+V≠0)
      have tu := tp.mem_primeFactors tl (by omega : U+V≠0)
      rw [lin,Finset.mem_insert,Finset.mem_singleton] at au tu
      have aq := au.resolve_left (by omega)
      have tq := tu.resolve_left (by omega)
      exact aq.trans tq.symm
    · have many := cubic_output_at_least_three_primes up vp co rg eq
      obtain ⟨ℓ,k,_,ll,_,_,line,_⟩ := unramified_three_prime_signature up vp co rg eq ram (by omega)
      rw [line] at al tl
      exact ((Nat.prime_dvd_prime_iff_eq aa ll).mp (aa.dvd_of_dvd_pow al)).trans
        ((Nat.prime_dvd_prime_iff_eq tp ll).mp (tp.dvd_of_dvd_pow tl)).symm
  obtain ⟨big,period,odd,_⟩ := cubic_unique_large_linear_period up vp co rg eq tp only
  have modone : t%3≠1 := by omega
  simpa only [if_neg modone] using (show 29≤t ∧ _ ∧ _ from ⟨big,period,odd⟩)

/-- In particular any small inert divisor, including 2, forces a fourth
distinct prime in a positive primitive cubic perfect power. -/
theorem small_inert_cubic_output_four {U V C r t : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r)
    (tp : t.Prime) (inert : t%3=2) (tc : t∣C) (little : t<29) :
    4≤C.primeFactors.card := by
  by_contra! low
  have := (three_prime_cubic_inert_period up vp co rg eq (by omega) tp inert tc).1
  omega

theorem cubic_even_output_four {U V C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (evenC : 2∣C) :
    4≤C.primeFactors.card :=
  small_inert_cubic_output_four up vp co rg eq Nat.prime_two (by decide) evenC (by decide)

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- At most one inert prime can occur in a three-prime cubic output.
This statement applies without a bound on either of the inert primes. -/
theorem three_prime_cubic_inert_unique {U V C r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (rg : 3≤r) (eq : U^3+V^3=C^r) (small : C.primeFactors.card≤3)
    {s t : ℕ} (ss : s.Prime) (tt : t.Prime) (si : s%3=2) (ti : t%3=2)
    (sc : s∣C) (tc : t∣C) : s=t := by
  have lin (a : ℕ) (aa : a.Prime) (ai : a%3=2) (ac : a∣C) :=
    inert_prime_on_cubic_line aa ai (eq ▸ ac.trans (dvd_pow_self C (by omega : r≠0)))
  have sl := lin s ss si sc
  have tl := lin t tt ti tc
  by_cases ram : 3∣U+V
  · obtain ⟨q,_,_,_,_,_,_,line,_⟩ := cubic_ramified_three_prime_signature up vp co rg eq ram small
    have su := ss.mem_primeFactors sl (by omega : U+V≠0)
    have tu := tt.mem_primeFactors tl (by omega : U+V≠0)
    rw [line,Finset.mem_insert,Finset.mem_singleton] at su tu
    exact (su.resolve_left (by omega)).trans (tu.resolve_left (by omega)).symm
  · have many := cubic_output_at_least_three_primes up vp co rg eq
    obtain ⟨ℓ,_,_,ll,_,_,line,_⟩ := unramified_three_prime_signature up vp co rg eq ram (by omega)
    rw [line] at sl tl
    exact ((Nat.prime_dvd_prime_iff_eq ss ll).mp (ss.dvd_of_dvd_pow sl)).trans
      ((Nat.prime_dvd_prime_iff_eq tt ll).mp (tt.dvd_of_dvd_pow tl)).symm

/-- A failed period, a small inert prime, or a second distinct inert prime
forces failure of a local power root at an explicitly determined depth. -/
theorem three_prime_local_root_obstruction {A B i j r N t : ℕ} (ap : 0<A) (bp : 0<B)
    (co : A.Coprime B) (ai : 3∣i) (bj : 3∣j) (rg : 3≤r) (value : A^i+B^j=N)
    (small : N.primeFactors.card≤3) (tt : t.Prime) (ti : t%3=2) (tn : t∣N)
    (bad : t<29 ∨ ¬3*r∣t+1 ∨ (Odd r ∧ ¬6*r∣t+1) ∨
      ∃ s : ℕ, s.Prime ∧ s%3=2 ∧ s∣N ∧ s≠t) :
    ∃ q ∈ N.primeFactors, ¬r∣N.factorization q ∧
      (∀ k : ℕ, k≤N.factorization q → 0^r ≡ N [MOD q^k]) ∧
      (∀ a : ℕ, ¬a^r ≡ N [MOD q^(N.factorization q+1)]) ∧
      (∀ _hq : Fact q.Prime, ¬∃ z : ℤ_[q], (N:ℤ_[q])=z^r) := by
  have pos : 0<N := value ▸ (by positivity)
  have nopow : ¬∃ C : ℕ, N=C^r := by
    rintro ⟨C,eq⟩
    let U := A^(i/3)
    let V := B^(j/3)
    have cube : U^3+V^3=C^r := by
      dsimp [U,V]
      rwa [←pow_mul,←pow_mul,Nat.div_mul_cancel ai,Nat.div_mul_cancel bj,value]
    have up := pow_pos ap (i/3)
    have vp := pow_pos bp (j/3)
    have uv := (co.pow_left (i/3)).pow_right (j/3)
    rw [eq,Nat.primeFactors_pow C (by omega : r≠0)] at small
    have tc := tt.dvd_of_dvd_pow (eq ▸ tn : t∣C^r)
    obtain ⟨large,period,odd⟩ := three_prime_cubic_inert_period up vp uv rg cube small tt ti tc
    rcases bad with b|b|⟨od,b⟩|⟨s,ss,si,sn,ne⟩
    · omega
    · exact b period
    · exact b (odd od)
    · exact ne (three_prime_cubic_inert_unique up vp uv rg cube small ss tt si ti
        (ss.dvd_of_dvd_pow (eq ▸ sn : s∣C^r)) tc)
  obtain ⟨q,qm,order,finite⟩ := nonpower_has_precision_witness pos nopow
  refine ⟨q,qm,order,fun k hk => zero_root_below_output_order pos (Nat.prime_of_mem_primeFactors qm)
    (by omega) hk,finite,?_⟩
  rintro hq ⟨z,hz⟩
  exact order ⟨z.valuation,multiplicity_of_local_root hz⟩

/-- The gcd of all positive valuation exponents of a three-prime cubic
sum obeys the same inert-prime period restrictions as a putative power. -/
theorem three_prime_maximal_order_period {U V N t : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (sum : U^3+V^3=N) (small : N.primeFactors.card≤3)
    (tt : t.Prime) (ti : t%3=2) (tn : t∣N) :
    let g := N.primeFactors.gcd (fun q => N.factorization q)
    g≤2 ∨ (29≤t ∧ 3*g∣t+1 ∧ (Odd g → 6*g∣t+1) ∧
      ∀ s ∈ N.primeFactors, s%3=2 → s=t) := by
  let g := N.primeFactors.gcd (fun q => N.factorization q)
  by_cases low : g≤2
  · exact Or.inl low
  have pos : 0<N := sum ▸ (by positivity)
  obtain ⟨C,power⟩ := (power_iff_factorization pos (r:=g)).mpr (fun _ h => Finset.gcd_dvd h)
  have rg : 3≤g := by omega
  have eq := sum.trans power
  rw [power,Nat.primeFactors_pow C (by omega : g≠0)] at small
  have tc := tt.dvd_of_dvd_pow (power ▸ tn : t∣C^g)
  obtain ⟨large,period,odd⟩ := three_prime_cubic_inert_period up vp co rg eq small tt ti tc
  refine Or.inr ⟨large,period,odd,?_⟩
  intro s sm si
  have ss := Nat.prime_of_mem_primeFactors sm
  exact three_prime_cubic_inert_unique up vp co rg eq small ss tt si ti
    (ss.dvd_of_dvd_pow (power ▸ Nat.dvd_of_mem_primeFactors sm : s∣C^g)) tc

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- The trace of a pth power reduces to the original trace at p,
including when p splits in the Eisenstein ring. -/
theorem trace_frobenius_residue (z : E) {p : ℕ} (pp : p.Prime) :
    (tr (z^p):ZMod p)=(tr z:ZMod p) := by
  let : Fact p.Prime := ⟨pp⟩
  let : CharP (EMod p) p := charP_of_injective_algebraMap (fun _ _ h => QuadraticAlgebra.algebraMap_inj.mp h) p
  apply (QuadraticAlgebra.algebraMap_inj (R:=ZMod p) (a:=-1) (b:=-1)).mp
  rw [←reduced_trace p (z^p),map_pow,star_pow,←add_pow_char, reduced_trace,
    ←map_pow,ZMod.pow_card]

private theorem odd_nat_at_three {p : ℕ} (od : Odd p) (u : ℕ) : (u:ZMod 3)^p=u := by
  by_cases zero : (u:ZMod 3)=0
  · simp [zero,zero_pow od.pos.ne']
  obtain ⟨k,h⟩ := od
  have sq : (u:ZMod 3)^2=1 := ZMod.pow_card_sub_one_eq_one zero
  rw [h,pow_succ,pow_mul,sq,one_pow,one_mul]

/-- For a one-prime linear root, the trace of u−z fails every odd
prime-power test. In particular it cannot be the next scalar pth power. -/
theorem singleton_trace_no_odd_prime_power {u p ℓ t : ℕ} (z : E)
    (ug : 2≤u) (pp : p.Prime) (pg : 5≤p) (lp : ℓ.Prime) (single : u^p=ℓ^t)
    (eq : tr (z^p)=(u:ℤ)^p) (sign : tr z=1 ∨ tr z= -1) :
    ∀ h : ℕ, h.Prime → 3≤h → ∀ x : ℕ, 2*(u:ℤ)-tr z≠(x:ℤ)^h := by
  intro h hh hg x power
  have od := pp.odd_of_ne_two (by omega)
  have trace3 := odd_power_trace_mod_three z od
  rw [eq,Int.cast_pow,Int.cast_natCast,odd_nat_at_three od] at trace3
  have nz : (tr z:ZMod 3)≠0 := by rcases sign with s|s <;> simp [s]
  have no3 : ¬(3:ℤ)∣2*(u:ℤ)-tr z := by
    intro d
    have red := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    push_cast at red
    apply nz
    linear_combination red-2*trace3
  have oddx : ¬(2:ℤ)∣(x:ℤ) := by
    intro dx
    have dp := dx.trans (dvd_pow_self (x:ℤ) hh.ne_zero)
    rw [←power] at dp
    omega
  have x3 : x≠3 := by
    rintro rfl
    exact no3 (power ▸ dvd_pow_self (3:ℤ) hh.ne_zero)
  have x1 : x≠1 := by rintro rfl; simp at power; omega
  have big : 5≤x := by omega
  exact prime_power_neighbor_no_large_odd_root pp.pos lp single hh hg big
    (e:= -tr z) (by rcases sign with s|s <;> simp [s])
    (by simpa [sub_eq_add_neg] using power.symm)

/-- The obstruction persists at any odd exponent above one, including
composite exponents over a different set of primes. -/
theorem singleton_trace_no_odd_power {u p ℓ t n x : ℕ} (z : E)
    (ug : 2≤u) (pp : p.Prime) (pg : 5≤p) (lp : ℓ.Prime) (single : u^p=ℓ^t)
    (eq : tr (z^p)=(u:ℤ)^p) (sign : tr z=1 ∨ tr z= -1) (ng : 3≤n) (odd : Odd n) :
    2*(u:ℤ)-tr z≠(x:ℤ)^n := by
  obtain ⟨h,hh,hd⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  have h2 : h≠2 := fun e => odd.not_two_dvd_nat (e ▸ hd)
  have hg : 3≤h := by have := hh.two_le; omega
  obtain ⟨k,hk⟩ := hd
  intro power
  apply singleton_trace_no_odd_prime_power z ug pp pg lp single eq sign h hh hg (x^k)
  rw [Nat.cast_pow,←pow_mul,Nat.mul_comm k h,←hk,power]

private theorem cubic_layer_singleton_trace {x y : ℤ} {C p ℓ t : ℕ}
    (L : SignedPowerLayer x y C p) (xp : 0<x) (yp : 0<y)
    (pp : p.Prime) (pg : 5≤p) (lp : ℓ.Prime) (single : L.u^p=ℓ^t) :
    tr L.z=1 ∨ tr L.z= -1 := by
  obtain ⟨ug,sm⟩ := positive_chamber L xp yp
  obtain ⟨s,ss,su,sn⟩ := primitive_linear_trace_prime pp pg ug sm L.cop L.norm L.power_trace
  have sl := ss.dvd_of_dvd_pow (single ▸ su.trans (dvd_pow_self _ pp.ne_zero) : s∣ℓ^t)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq ss lp).mp sl
  have td : tr L.z ∣ tr (L.z^p) := by
    obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega : p≠2)
    obtain ⟨_,hw⟩ := odd_trace_factor L.z k
    rw [←hk] at hw
    exact ⟨_,hw⟩
  rw [L.power_trace] at td
  have d : (tr L.z).natAbs∣s^t := single ▸ (by simpa using Int.natAbs_dvd_natAbs.mpr td)
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow ss).mp d
  have az : a=0 := by
    by_contra ne
    apply sn
    exact Int.natAbs_dvd_natAbs.mp (by simpa using (ha ▸ dvd_pow_self s ne : s∣(tr L.z).natAbs))
  rw [az,pow_zero] at ha
  generalize tr L.z=b at ha ⊢
  cases b <;> simp_all

/-- Irrespective of how the pth root w of u−z was selected, its powered
trace cannot be used as an odd scalar power in a second such layer. -/
theorem signed_singleton_successor_obstruction {x y : ℤ} {C p ℓ t : ℕ}
    (L : SignedPowerLayer x y C p) (xp : 0<x) (yp : 0<y) (pp : p.Prime) (pg : 5≤p)
    (lp : ℓ.Prime) (single : L.u^p=ℓ^t) :
    (tr L.z=1 ∨ tr L.z= -1) ∧
    ∀ n : ℕ, 3≤n → Odd n → ∀ a : ℕ, 2*(L.u:ℤ)-tr L.z≠(a:ℤ)^n := by
  have sign := cubic_layer_singleton_trace L xp yp pp pg lp single
  exact ⟨sign,fun _ ng od _ => singleton_trace_no_odd_power L.z (positive_chamber L xp yp).1 pp pg
    lp single L.power_trace sign ng od⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private theorem shifted_eisenstein_norm (z : E) (u : ℕ) :
    ((u:E)-z).norm=(u:ℤ)^2-tr z*u+z.norm := by
  simp only [eis_norm,tr,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
  ring

private theorem shifted_eisenstein_coprime {u v p : ℕ} (z : E) (co : u.Coprime v)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) :
    IsRelPrime ((u:E)-z) (star ((u:E)-z)) := by
  let A := (u:E)-z
  have nf : A.norm=(u:ℤ)^2-tr z*u+v := by rw [←norm]; exact shifted_eisenstein_norm z u
  have ta : tr A=2*(u:ℤ)-tr z := by
    simp only [A,tr,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
    ring
  have fac := trace_norm_factorization z norm trp
  rw [←nf] at fac
  have c : (tr A).natAbs.Coprime A.norm.natAbs := by
    by_contra bad
    obtain ⟨s,ss,st,sn⟩:=Nat.Prime.not_coprime_iff_dvd.mp bad
    have h:=congrArg Int.natAbs fac
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
    have sv:=ss.dvd_of_dvd_pow (h ▸ dvd_mul_of_dvd_left sn _ : s∣v^p)
    have su : ¬(s:ℤ)∣(u:ℤ) := by
      exact_mod_cast (fun d => (Nat.not_coprime_of_dvd_of_dvd ss.one_lt d sv) co : ¬s∣u)
    have f : (s:ℤ)∣A.norm := Int.natAbs_dvd_natAbs.mp (by simpa using sn)
    have t : (s:ℤ)∣tr A := Int.natAbs_dvd_natAbs.mp (by simpa using st)
    have v' : (s:ℤ)∣(v:ℤ) := by exact_mod_cast sv
    have prod : (s:ℤ)∣(u:ℤ)*((u:ℤ)-tr z) := by
      rw [show (u:ℤ)*((u:ℤ)-tr z)=A.norm-v by rw [nf]; ring]
      exact dvd_sub f v'
    have diff := ((Nat.prime_iff_prime_int.mp ss).dvd_mul.mp prod).resolve_left su
    apply su
    rw [show (u:ℤ)=tr A-((u:ℤ)-tr z) by rw [ta]; ring]
    exact dvd_sub t diff
  have ce := (Int.isCoprime_iff_nat_coprime.mpr c).map (algebraMap ℤ E)
  rw [trace_in_ring,QuadraticAlgebra.algebraMap_norm_eq_mul_star] at ce
  intro g ga gb
  exact ce.isUnit_of_dvd' (dvd_add ga gb) (dvd_mul_of_dvd_left ga _)

/-- A rational prime dividing a primitive Eisenstein norm splits with one
norm-p factor in A and the conjugate in its conjugate. -/
theorem eisenstein_prime_on_primitive_norm {A : E} {p : ℕ} (pp : p.Prime)
    (cop : IsRelPrime A (star A)) (pn : (p:ℤ)∣A.norm) :
    ∃ π : E, π.norm=(p:ℤ) ∧ π∣A ∧ IsRelPrime (π*A) (star (π*A)) := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid E
  have sd {x y : E} (h : x∣y) : star x∣star y := by
    obtain ⟨k,hk⟩:=h
    exact ⟨star k, by rw [hk,star_mul,mul_comm]⟩
  have nunit : ¬ IsUnit (p:E) := by
    intro h
    have n := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp h
    rw [QuadraticAlgebra.norm_natCast] at n
    exact (Nat.prime_iff_prime_int.mp pp).not_isUnit ((isUnit_pow_iff (by decide : 2 ≠ 0)).mp n)
  have inA : ¬(p:E)∣A := fun h => nunit (cop h (by simpa using sd h))
  have inB : ¬(p:E)∣star A := fun h => nunit (cop (by simpa using sd h) h)
  have pm : (p:E)∣A*star A := by
    have h := map_dvd (algebraMap ℤ E) pn
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,map_natCast] at h
    exact h
  obtain ⟨π,σ,piA,siB,factor⟩:=exists_dvd_and_dvd_of_dvd_mul pm
  have piNU : ¬IsUnit π := fun h => inB (factor ▸ h.mul_left_dvd.mpr siB)
  have siNU : ¬IsUnit σ := fun h => inA (factor ▸ h.mul_right_dvd.mpr piA)
  have normCast (x : E) : (x.norm.natAbs:ℤ)=x.norm := Int.natAbs_of_nonneg (eis_norm_nonneg _)
  have notOne (x : E) (nu : ¬IsUnit x) : x.norm.natAbs≠1 := by
    intro e
    have n : x.norm=1 := by rw [←normCast x,e]; rfl
    exact nu (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [n]; exact isUnit_one))
  have product : p^2=π.norm.natAbs*σ.norm.natAbs := by
    have h:=congrArg QuadraticAlgebra.norm factor
    rw [QuadraticAlgebra.norm_natCast,map_mul] at h
    exact_mod_cast (show (p:ℤ)^2=(π.norm.natAbs:ℤ)*(σ.norm.natAbs:ℤ) by simpa only [normCast] using h)
  obtain ⟨k,hk,pk⟩:=(Nat.dvd_prime_pow pp).mp (product ▸ dvd_mul_right π.norm.natAbs σ.norm.natAbs)
  have pe : π.norm.natAbs=p := by
    interval_cases k
    · exact (notOne _ piNU (by simpa using pk)).elim
    · simpa using pk
    · rw [pk] at product
      have one : σ.norm.natAbs=1 := Nat.eq_of_mul_eq_mul_left (pow_pos pp.pos 2)
        (by simpa using product.symm)
      exact (notOne _ siNU one).elim
  have sep : IsRelPrime (π*A) (star π*star A) :=
    ((cop.of_dvd_left piA).mul_left cop).of_dvd_right (sd piA) |>.mul_right
      ((cop.of_dvd_left piA).mul_left cop)
  refine ⟨π,?_,piA,?_⟩
  · exact (normCast π).symm.trans (by exact_mod_cast pe)
  · simpa only [star_mul,mul_comm] using sep

/-- A prime above the exponent corrects the exceptional norm to an exact
Eisenstein pth power. Its placement is determined by divisibility into u-z. -/
theorem trace_norm_exceptional_eisenstein_root {u v p : ℕ} (z : E) (pp : p.Prime) (pg : 5≤p)
    (vp : 0<v) (co : u.Coprime v) (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p)
    (pv : p∣v) :
    ∃ (π w : E) (d : ℕ), π.norm=(p:ℤ) ∧ π∣(u:E)-z ∧ w^p=π*((u:E)-z) ∧
      0<d ∧ w.norm=(p:ℤ)*d ∧ (u:ℤ)^2-tr z*u+v=(p:ℤ)^(p-1)*(d:ℤ)^p := by
  let A := (u:E)-z
  have od := pp.odd_of_ne_two (by omega : p≠2)
  have nf : A.norm=(u:ℤ)^2-tr z*u+v := by rw [←norm]; exact shifted_eisenstein_norm z u
  obtain ⟨d,hd⟩ := (trace_norm_power_split z pp od vp co norm trp).2 pv
  have fact := trace_norm_factorization z norm trp
  have dn : d≠0 := by
    rintro rfl
    rw [hd,Nat.cast_zero,zero_pow pp.ne_zero,mul_zero,zero_mul] at fact
    exact (pow_ne_zero p (by exact_mod_cast vp.ne' : (v:ℤ)≠0)) fact.symm
  have pn : (p:ℤ)∣A.norm := nf ▸ hd ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : p-1≠0)) _
  obtain ⟨π,piN,piA,sep⟩:=eisenstein_prime_on_primitive_norm pp (shifted_eisenstein_coprime z co norm trp) pn
  have sN : (π*A).norm=((p:ℤ)*d)^p := by
    rw [map_mul,piN,nf,hd,←mul_assoc,←pow_succ',Nat.sub_add_cancel pp.pos,mul_pow]
  have power : (π*A)*star (π*A)=((p:E)*d)^p := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,sN,map_pow,map_mul,map_natCast,map_natCast]
  have six : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0<6) h
    interval_cases p <;> norm_num at *)
  obtain ⟨w,wp⟩:=eis_root_of_coprime_six six sep power
  have wn := congrArg QuadraticAlgebra.norm wp
  rw [map_pow,sN] at wn
  exact ⟨π,w,d,piN,piA,wp,Nat.pos_of_ne_zero dn,od.pow_injective wn,hd⟩

/-- Prime norm certifies a prime factorization of the rational prime by
the two conjugate Eisenstein elements. -/
theorem eisenstein_prime_norm_certificate {π : E} {p : ℕ} (pp : p.Prime) (hn : π.norm=(p:ℤ)) :
    Prime π ∧ π∣(p:E) ∧ π*star π=(p:E) := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid E
  have pi := (Nat.prime_iff_prime_int.mp pp).irreducible
  have pr : Irreducible π := by
    constructor
    · intro e
      exact pi.not_isUnit (hn ▸ QuadraticAlgebra.isUnit_iff_norm_isUnit.mp e)
    · intro a b eq
      have f : (p:ℤ)=a.norm*b.norm := by rw [←hn,eq,map_mul]
      exact (pi.isUnit_or_isUnit f).imp QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
        QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
  have f : π*star π=(p:E) := by rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn,map_natCast]
  exact ⟨irreducible_iff_prime.mp pr, f ▸ dvd_mul_right π _, f⟩

/-- Positive cubic layers have a strictly smaller corrected root even
when the output prime divides the complementary norm. -/
theorem signed_layer_exceptional_eisenstein_root {x y : ℤ} {C p : ℕ} (L : SignedPowerLayer x y C p)
    (_xp : 0<x) (_yp : 0<y) (pp : p.Prime) (pg : 5≤p) (pv : p∣L.v) :
    ∃ (π w : E) (d : ℕ), π.norm=(p:ℤ) ∧ π∣(L.u:E)-L.z ∧ w^p=π*((L.u:E)-L.z) ∧
      0<d ∧ w.norm=(p:ℤ)*d ∧ 0<w.norm ∧ w.norm<L.z.norm ∧
      (L.u:ℤ)^2-tr L.z*L.u+L.v=(p:ℤ)^(p-1)*(d:ℤ)^p := by
  obtain ⟨π,w,d,piN,piA,wp,dp,wn,hF⟩:=
    trace_norm_exceptional_eisenstein_root L.z pp pg L.v_pos L.cop L.norm L.power_trace pv
  have arch := signed_power_size L.v_pos (by omega : 3≤p) L.linear L.quadratic
  have archZ : (L.u:ℤ)^2 < 2*(L.v:ℤ) := by exact_mod_cast arch
  have tb := trace_norm_bound L.z
  rw [L.norm] at tb
  have less : (L.u:ℤ)^2-tr L.z*L.u+L.v < 6*(L.v:ℤ) := by
    nlinarith only [archZ,tb,sq_nonneg (tr L.z+(L.u:ℤ))]
  have pw : ((p:ℤ)*d)^p = (p:ℤ)*((L.u:ℤ)^2-tr L.z*L.u+L.v) := by
    rw [hF,mul_pow,←mul_assoc,←pow_succ',Nat.sub_add_cancel pp.pos]
  have bound : (p*d)^p<p*(6*L.v) := by
    exact_mod_cast pw.trans_lt (mul_lt_mul_of_pos_left less (by exact_mod_cast pp.pos : (0:ℤ)<p))
  have vl := Nat.le_of_dvd L.v_pos pv
  have sqbound : 6≤L.v^2 := by have := Nat.pow_le_pow_left (pg.trans vl) 2; omega
  have top : p*(6*L.v)≤L.v^p := calc
    _ ≤ L.v*(6*L.v) := Nat.mul_le_mul_right _ vl
    _ ≤ L.v^4 := by nlinarith only [Nat.mul_le_mul_right (L.v^2) sqbound]
    _ ≤ _ := Nat.pow_le_pow_right L.v_pos (by omega)
  have dl := (Nat.pow_lt_pow_iff_left pp.ne_zero).mp (bound.trans_le top)
  refine ⟨π,w,d,piN,piA,wp,dp,wn,?_,?_,hF⟩
  · rw [wn]; exact_mod_cast Nat.mul_pos pp.pos dp
  · rw [wn,L.norm]; exact_mod_cast dl

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- Away from the exponent prime the second Eisenstein root divides the
conjugate of the first. Its complementary factor is a pth root of the
divided difference, and their rational norms are coprime. -/
theorem signed_layer_conjugate_root_split {x y : ℤ} {C p : ℕ} (L : SignedPowerLayer x y C p)
    (xp : 0<x) (yp : 0<y) (pp : p.Prime) (pg : 5≤p) (nv : ¬p∣L.v) :
    ∃ w h : E, w^p=(L.u:E)-L.z ∧ star L.z=w*h ∧
      h^p=∑ i ∈ Finset.range p, (L.u:E)^i*L.z^(p-1-i) ∧
      0<w.norm ∧ w.norm<L.z.norm ∧ 1<h.norm ∧ w.norm.natAbs.Coprime h.norm.natAbs ∧
      w.norm.natAbs*h.norm.natAbs=L.v ∧ IsRelPrime w h := by
  obtain ⟨w,wp,wn,less,-⟩ := signed_layer_second_eisenstein_root L xp yp pp pg nv
  let S := ∑ i ∈ Finset.range p, (L.u:E)^i*L.z^(p-1-i)
  have trE : ((tr (L.z^p):ℤ):E)=L.z^p+star (L.z^p) := by simpa using trace_in_ring (L.z^p)
  rw [L.power_trace,Int.cast_pow,Int.cast_natCast,star_pow] at trE
  have fac : S*w^p=(star L.z)^p := by
    rw [wp]
    exact (geom_sum₂_mul (L.u:E) L.z p).trans (by linear_combination trE)
  have dv : w^p ∣ (star L.z)^p := fac ▸ dvd_mul_left _ _
  obtain ⟨h,wh⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd pp.ne_zero).mp dv
  have w0 : w≠0 := by intro zz; simp [zz] at wn
  have hs : h^p=S := by
    apply mul_left_cancel₀ (pow_ne_zero p w0)
    rw [mul_comm (w^p) S,fac,wh,mul_pow]
  have pn := congrArg QuadraticAlgebra.norm wh
  rw [QuadraticAlgebra.norm_star,L.norm,map_mul] at pn
  have mult : w.norm.natAbs*h.norm.natAbs=L.v := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs pn.symm
  have lg := L.norm ▸ less
  have hg : 1<h.norm := by
    by_contra! low
    have le := mul_le_mul_of_nonneg_left low wn.le
    linarith
  have element : ((L.u:E)-L.z).norm=(L.u:ℤ)^2-tr L.z*L.u+L.v := by
    rw [←L.norm]
    simp only [eis_norm,tr,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,zero_sub]
    ring
  have first := congrArg QuadraticAlgebra.norm wp
  rw [map_pow,element] at first
  have second := congrArg QuadraticAlgebra.norm hs
  rw [map_pow] at second
  change h.norm^p=traceNormCofactor L.u p L.z at second
  have cop : w.norm.natAbs.Coprime h.norm.natAbs := by
    by_contra no
    obtain ⟨q,qq,qw,qh⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have qv : q∣L.v := mult ▸ dvd_mul_of_dvd_left qw _
    have qu : ¬q∣L.u := fun k => (Nat.not_coprime_of_dvd_of_dvd qq.one_lt k qv) L.cop
    have q0 : ¬(q:ℤ)∣(L.u:ℤ) := by exact_mod_cast qu
    have qf : (q:ℤ)∣(L.u:ℤ)^2-tr L.z*L.u+L.v :=
      first ▸ dvd_pow (Int.natAbs_dvd_natAbs.mp (by simpa using qw)) pp.ne_zero
    have vi : (q:ℤ)∣(L.v:ℤ) := by exact_mod_cast qv
    have pr : (q:ℤ)∣(L.u:ℤ)*((L.u:ℤ)-tr L.z) := by
      rw [show (L.u:ℤ)*((L.u:ℤ)-tr L.z)=((L.u:ℤ)^2-tr L.z*L.u+L.v)-L.v by ring]
      exact dvd_sub qf vi
    have hit := ((Nat.prime_iff_prime_int.mp qq).dvd_mul.mp pr).resolve_left q0
    have qp : ¬q∣p := fun k => nv (((Nat.prime_dvd_prime_iff_eq qq pp).mp k) ▸ qv)
    apply trace_norm_cofactor_not_dvd L.z pp.pos L.norm qq qv hit qu qp
    exact second ▸ dvd_pow (Int.natAbs_dvd_natAbs.mp (by simpa using qh)) pp.ne_zero
  refine ⟨w,h,wp,wh,hs,wn,less,hg,cop,mult,?_⟩
  intro g gw gh
  have gn := Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd
    (Int.natAbs_dvd_natAbs.mpr (map_dvd QuadraticAlgebra.norm gw))
    (Int.natAbs_dvd_natAbs.mpr (map_dvd QuadraticAlgebra.norm gh)))
  have one : g.norm=1 := by
    rw [← Int.natAbs_of_nonneg (eis_norm_nonneg g),gn]; rfl
  exact QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [one]; exact isUnit_one)

theorem two_prime_product_allocation {a b v : ℕ} (ag : 1<a) (bg : 1<b)
    (ab : a.Coprime b) (vab : a*b=v) (card : v.primeFactors.card=2) :
    ∃ s q : ℕ, s.Prime ∧ q.Prime ∧ s≠q ∧
      a=s^(v.factorization s) ∧ b=q^(v.factorization q) := by
  obtain ⟨s,sp,sa⟩ := Nat.exists_prime_and_dvd (by omega : a≠1)
  obtain ⟨q,qp,qb⟩ := Nat.exists_prime_and_dvd (by omega : b≠1)
  have am := sp.mem_primeFactors sa (by omega : a≠0)
  have bm := qp.mem_primeFactors qb (by omega : b≠0)
  have ac := Finset.card_pos.mpr (show a.primeFactors.Nonempty from ⟨s,am⟩)
  have bc := Finset.card_pos.mpr (show b.primeFactors.Nonempty from ⟨q,bm⟩)
  have cnt := card
  rw [←vab,Nat.primeFactors_mul (by omega) (by omega),
    Finset.card_union_of_disjoint ab.disjoint_primeFactors] at cnt
  have oneA := Finset.card_eq_one.mp (by omega : a.primeFactors.card=1)
  have oneB := Finset.card_eq_one.mp (by omega : b.primeFactors.card=1)
  obtain ⟨i,hi⟩ := oneA
  obtain ⟨j,hj⟩ := oneB
  rw [hi,Finset.mem_singleton] at am
  rw [hj,Finset.mem_singleton] at bm
  subst i
  subst j
  have sb : ¬s∣b := fun dv => (Nat.not_coprime_of_dvd_of_dvd sp.one_lt sa dv) ab
  have qa : ¬q∣a := fun dv => (Nat.not_coprime_of_dvd_of_dvd qp.one_lt dv qb) ab
  refine ⟨s,q,sp,qp,fun eq => sb (eq ▸ qb),?_,?_⟩
  · rw [←vab,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd sb,add_zero]
    simpa only [hi,Finset.prod_singleton] using Nat.prod_primeFactors_pow_factorization (by omega : a≠0)
  · rw [←vab,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd qa,zero_add]
    simpa only [hj,Finset.prod_singleton] using Nat.prod_primeFactors_pow_factorization (by omega : b≠0)

/-- With precisely two norm primes, the two Eisenstein
factors carry the full powers of different rational primes. -/
theorem signed_layer_two_prime_conjugate_split {x y : ℤ} {C p : ℕ} (L : SignedPowerLayer x y C p)
    (xp : 0<x) (yp : 0<y) (pp : p.Prime) (pg : 5≤p) (nv : ¬p∣L.v)
    (card : L.v.primeFactors.card=2) :
    ∃ (w h : E) (s q : ℕ), s.Prime ∧ q.Prime ∧ s≠q ∧
      w^p=(L.u:E)-L.z ∧ star L.z=w*h ∧
      h^p=∑ i ∈ Finset.range p,(L.u:E)^i*L.z^(p-1-i) ∧
      w.norm.natAbs=s^(L.v.factorization s) ∧ h.norm.natAbs=q^(L.v.factorization q) ∧
      IsRelPrime w h := by
  obtain ⟨w,h,wp,wh,hs,wn,-,hg,cop,mult,rel⟩ := signed_layer_conjugate_root_split L xp yp pp pg nv
  have F : 1<((L.u:E)-L.z).norm := by
    have eq : ((L.u:E)-L.z).norm=(L.u:ℤ)^2-tr L.z*L.u+L.v := by
      rw [←L.norm]
      simp only [eis_norm,tr,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,zero_sub]
      ring
    rw [eq]
    exact positive_layer_trace_gap_nonunit L xp yp pg
  have wg : 1<w.norm := by
    by_contra! low
    have w1 : w.norm=1 := by omega
    rw [←wp,map_pow,w1,one_pow] at F
    omega
  have a : 1<w.norm.natAbs := by
    exact_mod_cast (show (1:ℤ)<w.norm.natAbs by rw [Int.natAbs_of_nonneg wn.le]; exact wg)
  have b : 1<h.norm.natAbs := by
    exact_mod_cast (show (1:ℤ)<h.norm.natAbs by rw [Int.natAbs_of_nonneg (by omega)]; exact hg)
  obtain ⟨s,q,sp,qp,sq,ns,nq⟩ := two_prime_product_allocation a b cop mult card
  exact ⟨w,h,s,q,sp,qp,sq,wp,wh,hs,ns,nq,rel⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- A single choice of the cubic Eisenstein layer realizes the exceptional
root, the conjugate factorization and the obstruction to iterating the trace. -/
theorem unramified_cubic_descent_factors {U V C r p : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r)
    (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    ∃ (z : E) (u v : ℕ), U+V=u^p ∧ U^3+V^3=(u*v)^p ∧
    z.norm=(v:ℤ) ∧ tr (z^p)=(u:ℤ)^p ∧
    (let T := tr z
     let F := (u:ℤ)^2-T*u+v
     (∀ ℓ t : ℕ, ℓ.Prime → U+V=ℓ^t → (T=1 ∨ T= -1) ∧ 0<2*(u:ℤ)-T ∧
       ∀ h : ℕ, 3≤h → Odd h → ∀ a : ℕ, 2*(u:ℤ)-T≠(a:ℤ)^h) ∧
     (¬p∣v → ∃ (d : ℕ) (w h : E), F=(d:ℤ)^p ∧ w^p=u-z ∧ w.norm=(d:ℤ) ∧
       1<w.norm ∧ w.norm<z.norm ∧ (w^p).im= -z.im ∧ star z=w*h ∧
       h^p=∑ i∈Finset.range p,(u:E)^i*z^(p-1-i) ∧ 1<h.norm ∧
       w.norm.natAbs.Coprime h.norm.natAbs ∧ w.norm.natAbs*h.norm.natAbs=v ∧ IsRelPrime w h ∧
       (v.primeFactors.card=2 → ∃ s q : ℕ, s.Prime ∧ q.Prime ∧ s≠q ∧
         w.norm.natAbs=s^(v.factorization s) ∧ h.norm.natAbs=q^(v.factorization q))) ∧
     (p∣v → ∃ (d : ℕ) (π w : E), F=(p:ℤ)^(p-1)*(d:ℤ)^p ∧
       F.natAbs.factorization p+1=p*v.factorization p ∧ π.norm=(p:ℤ) ∧
       π∣u-z ∧ w^p=π*(u-z) ∧ 0<d ∧ w.norm=(p:ℤ)*d ∧ 0<w.norm ∧ w.norm<z.norm ∧
       3∣p-1 ∧ Prime π ∧ π*star π=p)) := by
  have cp : 0<C := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  have six : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro h
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using h) with t|t
    · have := Nat.le_of_dvd (by decide : 0<2) t; omega
    · have := Nat.le_of_dvd (by decide : 0<3) t; omega)
  have odd := pp.odd_of_ne_two (by omega : p≠2)
  have eqp : U^3+V^3=(C^(r/p))^p := by rwa [←pow_mul,Nat.div_mul_cancel pr]
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast up.ne' : (U:ℤ)≠0)
    (by exact_mod_cast vp.ne' : (V:ℤ)≠0) (pow_pos cp (r/p)) (co.cast (R:=ℤ))
    (by exact_mod_cast eqp) (by exact_mod_cast nr) six odd
  have line : U+V=L.u^p := by exact_mod_cast L.linear
  have ux : (0:ℤ)<U := by exact_mod_cast up
  have vy : (0:ℤ)<V := by exact_mod_cast vp
  refine ⟨L.z,L.u,L.v,line,by rwa [L.base] at eqp,L.norm,L.power_trace,?_,?_,?_⟩
  · intro ℓ t lp lin
    obtain ⟨sign,barrier⟩ := signed_singleton_successor_obstruction L ux vy pp pg lp (line.symm.trans lin)
    have ug := (positive_chamber L ux vy).1
    exact ⟨sign,by rcases sign with h|h <;> omega,barrier⟩
  · intro nv
    obtain ⟨w,h,wp,wh,hpow,wn,lower,hg,cop,mult,rel⟩ :=
      signed_layer_conjugate_root_split L ux vy pp pg nv
    have norm_eq := congrArg QuadraticAlgebra.norm wp
    rw [map_pow] at norm_eq
    have nf : ((L.u:E)-L.z).norm=(L.u:ℤ)^2-tr L.z*L.u+L.v := by
      rw [←L.norm]
      simp only [eis_norm,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,tr,zero_sub]
      ring
    have high := positive_layer_trace_gap_nonunit L ux vy pg
    have wg : 1<w.norm := by
      by_contra! low
      have one : w.norm=1 := by omega
      rw [←nf,←norm_eq,one,one_pow] at high
      omega
    have dcast : (w.norm.natAbs:ℤ)=w.norm := Int.natAbs_of_nonneg wn.le
    refine ⟨w.norm.natAbs,w,h,by rw [dcast]; exact (norm_eq.trans nf).symm,
      wp,dcast.symm,wg,lower,?_,wh,hpow,hg,cop,mult,rel,?_⟩
    · rw [wp,QuadraticAlgebra.im_sub,QuadraticAlgebra.im_natCast,zero_sub]
    · intro card
      exact two_prime_product_allocation (by exact_mod_cast (show (1:ℤ)<w.norm.natAbs by rwa [dcast]))
        (by exact_mod_cast (show (1:ℤ)<h.norm.natAbs by rw [Int.natAbs_of_nonneg (by omega)]; exact hg))
        cop mult card
  · intro pv
    obtain ⟨π,w,d,piNorm,piDiv,root,dpos,wn,wp,wd,fpow⟩ :=
      signed_layer_exceptional_eisenstein_root L ux vy pp pg pv
    have pu : ¬p∣L.u := fun h => (Nat.not_coprime_of_dvd_of_dvd pp.one_lt h pv) L.cop
    obtain ⟨ip,_,sides⟩ := eisenstein_prime_norm_certificate pp piNorm
    exact ⟨d,π,w,fpow,trace_norm_exceptional_factor_order L.z pp odd L.v_pos L.norm L.power_trace pv pu,
      piNorm,piDiv,root,dpos,wn,wp,wd,L.split p pp pv,ip,sides⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- A prime shared by the proposed successor trace and the parent norm
must see 2 as a root of unity of exact order p. -/
theorem translated_trace_overlap_period {u v p q : ℕ} (z : E)
    (pp : p.Prime) (qq : q.Prime) (norm : z.norm=(v:ℤ)) (power : tr (z^p)=(u:ℤ)^p)
    (sign : tr z=1 ∨ tr z= -1) (qv : q∣v) (qd : (q:ℤ)∣2*(u:ℤ)-tr z) :
    orderOf (2:ZMod q)=p ∧ p∣q-1 := by
  let : Fact q.Prime := ⟨qq⟩
  let : Fact p.Prime := ⟨pp⟩
  let U : ZMod q := u
  let T : ZMod q := (tr z:ℤ)
  have matchq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qd
  push_cast at matchq
  have twice : 2*U=T := sub_eq_zero.mp matchq
  have tn : T≠0 := by dsimp [T]; rcases sign with s|s <;> simp [s]
  have un : U≠0 := fun e => tn (by rw [←twice,e,mul_zero])
  have two : (2:ZMod q)≠0 := fun e => tn (by rw [←twice,e,zero_mul])
  have localv := trace_mod_norm z pp.pos
  rw [norm,power] at localv
  have congru := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((by exact_mod_cast qv : (q:ℤ)∣(v:ℤ)).trans localv)
  push_cast at congru
  have eq : U^p=T^p := sub_eq_zero.mp congru
  rw [←twice,mul_pow] at eq
  have prim : (2:ZMod q)^p=1 := mul_right_cancel₀ (pow_ne_zero _ un)
    (by simpa only [one_mul] using eq.symm : (2:ZMod q)^p*U^p=1*U^p)
  have nonone : (2:ZMod q)≠1 := by
    intro e
    apply one_ne_zero (α:=ZMod q)
    linear_combination e
  have o := orderOf_eq_prime (p:=p) prim nonone
  exact ⟨o,o ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one two)⟩

/-- Every odd proposed successor exponent fails at a definite finite
depth. The witnessing prime is away from 2,3,p and the linear root. If
it also divides the original norm then the multiplicative order of 2 is p. -/
theorem singleton_successor_precision_witness {u v p ℓ t n : ℕ} (z : E) (ug : 2≤u)
    (pp : p.Prime) (pg : 5≤p) (lp : ℓ.Prime) (single : u^p=ℓ^t)
    (norm : z.norm=(v:ℤ)) (power : tr (z^p)=(u:ℤ)^p) (sign : tr z=1 ∨ tr z= -1)
    (ng : 3≤n) (odd : Odd n) :
    let D := (2*(u:ℤ)-tr z).natAbs
    ∃ q ∈ D.primeFactors, q≠2 ∧ q≠3 ∧ q≠p ∧ ¬q∣u ∧ ¬n∣D.factorization q ∧
      (q∣v → orderOf (2:ZMod q)=p ∧ p∣q-1) ∧
      (∀ k : ℕ, k≤D.factorization q → 0^n ≡ D [MOD q^k]) ∧
      (∀ a : ℕ, ¬a^n ≡ D [MOD q^(D.factorization q+1)]) ∧
      (∀ _hq : Fact q.Prime, ¬∃ w : ℤ_[q], (D:ℤ_[q])=w^n) := by
  let D := (2*(u:ℤ)-tr z).natAbs
  have dz : (D:ℤ)=2*(u:ℤ)-tr z := Int.natAbs_of_nonneg (by omega)
  have dp : 0<D := by omega
  have nope : ¬∃ a : ℕ, D=a^n := by
    rintro ⟨a,h⟩
    exact singleton_trace_no_odd_power z ug pp pg lp single power sign ng odd
      (dz.symm.trans (by exact_mod_cast h))
  obtain ⟨q,qm,bad,hi⟩ := nonpower_has_precision_witness dp nope
  have qq := Nat.prime_of_mem_primeFactors qm
  have qd : (q:ℤ)∣2*(u:ℤ)-tr z := dz ▸ (by exact_mod_cast Nat.dvd_of_mem_primeFactors qm : (q:ℤ)∣(D:ℤ))
  have qr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qd
  push_cast at qr
  have one (t : ℕ) [Fact t.Prime] : (tr z:ZMod t)≠0 := by rcases sign with s|s <;> simp [s]
  have qu : ¬q∣u := by
    intro d
    let : Fact q.Prime := ⟨qq⟩
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr d] at qr
    exact one q (by linear_combination -qr)
  have q2 : q≠2 := by rintro rfl; change (2:ℤ)∣2*(u:ℤ)-tr z at qd; omega
  have q3 : q≠3 := by
    rintro rfl
    have od := pp.odd_of_ne_two (by omega)
    have red := odd_power_trace_mod_three z od
    rw [power,Int.cast_pow,Int.cast_natCast] at red
    have same : (u:ZMod 3)^p=u := by
      by_cases zero : (u:ZMod 3)=0
      · simp [zero,zero_pow pp.ne_zero]
      obtain ⟨k,hk⟩:=od
      have sq : (u:ZMod 3)^2=1 := ZMod.pow_card_sub_one_eq_one zero
      rw [hk,pow_succ,pow_mul,sq,one_pow,one_mul]
    rw [same] at red
    exact one 3 (by linear_combination qr-2*red)
  have qp : q≠p := by
    rintro rfl
    let : Fact q.Prime := ⟨pp⟩
    have red := trace_frobenius_residue z pp
    rw [power,Int.cast_pow,Int.cast_natCast,ZMod.pow_card] at red
    exact one q (by linear_combination qr-2*red)
  refine ⟨q,qm,q2,q3,qp,qu,bad,fun qv => translated_trace_overlap_period z pp qq norm power sign qv qd,
    fun k hk => zero_root_below_output_order dp qq (by omega) hk,hi,?_⟩
  rintro hq ⟨w,hw⟩
  exact bad ⟨w.valuation,multiplicity_of_local_root hw⟩

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3_H2_R2.H1 := by
  classical
  intro U V r up vp co rg nr
  dsimp only
  by_cases power : ∃ C : ℕ, U^3+V^3=C^r
  · obtain ⟨C,eq⟩ := power
    exact Or.inr (fun p pp pg pr => BealLayers.LocalGlobal.unramified_cubic_descent_factors up vp co rg eq nr pp pg pr)
  · left
    have pos : 0<U^3+V^3 := by positivity
    obtain ⟨q,hit,bad,fin⟩ := BealLayers.LocalGlobal.nonpower_has_precision_witness pos power
    refine ⟨q,hit,bad,fun k hk => BealLayers.LocalGlobal.zero_root_below_output_order pos
      (Nat.prime_of_mem_primeFactors hit) (by omega) hk,fin,?_⟩
    rintro hq ⟨z,hz⟩
    exact bad ⟨z.valuation,BealLayers.LocalGlobal.multiplicity_of_local_root hz⟩
