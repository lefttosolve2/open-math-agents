import OMAReductions.R_mo_262380_R1_H2_R1
-- Credit: @billylubanski
/-! The phase variable permits grouping the sums into three blocks. At m = 3d
the product starts with 1 + 2h^(2d), and the sum starts with h^(2d-1).
Their first nonconstant coefficients are independent of the phase. -/

namespace MockThree
open Polynomial Finset
abbrev R := (ZMod 3)[X]
abbrev S := R[X]
noncomputable def h : S := C (X : R)
noncomputable def term {K : Type*} [CommRing K] (x y : K) : ℕ → K
  | 0 => 1
  | n+1 => term x y n * (x*(1+y*x^(n+1))^2)
noncomputable def total {K : Type*} [CommRing K] (x y : K) (n : ℕ) : K :=
  ∑ j ∈ range n, term x y j
private theorem term_add {K : Type*} [CommRing K] (x y : K) (m n : ℕ) :
    term x y (m+n) = term x y m * term x (y*x^m) n := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [Nat.add_succ,term,term,ih,show m+n+1=m+(n+1) by omega,pow_add]
    ring
private theorem total_add {K : Type*} [CommRing K] (x y : K) (m n : ℕ) :
    total x y (m+n) = total x y m + term x y m * total x (y*x^m) n := by
  simp [total,sum_range_add,term_add,mul_sum]
noncomputable def A (m : ℕ) : S := term (1+h) (1+h*X) m
noncomputable def Q (m : ℕ) : S := total (1+h) (1+h*X) m

private theorem term_comp (n : ℕ) (x y g : S) :
    (term x y n).comp g = term (x.comp g) (y.comp g) n := by
  induction n with
  | zero => simp [term]
  | succ n ih => simp only [term,mul_comp,add_comp,pow_comp,one_comp,ih]
private theorem total_comp (n : ℕ) (x y g : S) :
    (total x y n).comp g = total (x.comp g) (y.comp g) n := by
  simp [total,term_comp]
private theorem Acomp (m : ℕ) (g : S) :
    (A m).comp g = term (1+h) (1+h*g) m := by simp [A,term_comp,h]
private theorem Qcomp (m : ℕ) (g : S) :
    (Q m).comp g = total (1+h) (1+h*g) m := by simp [Q,total_comp,h]

/-- First and second differences of a polynomial when the two shifts are
congruent to tH and 2tH modulo t squared. -/
theorem jets (p : S) (t H J : S) :
    ∃ U V : S, p.comp (X+t*H) = p+t*U ∧
      p.comp (X+2*t*H+t^2*J) = p+2*t*U+t^2*V := by
  let f : S[X] := p.map (C : R →+* S)
  have evalf (z : S) : f.eval z = p.comp z := by
    simp [f,eval_map,comp]
  obtain ⟨b1,h1⟩ := exists_mul_sq_add_linear_part_eq_eval_add f X (t*H)
  obtain ⟨b2,h2⟩ := exists_mul_sq_add_linear_part_eq_eval_add f X (2*t*H+t^2*J)
  simp only [evalf,comp_X] at h1 h2
  refine ⟨b1*t*H^2+f.derivative.eval X*H,
    b2*(2*H+t*J)^2 + f.derivative.eval X*J-2*b1*H^2, ?_, ?_⟩
  · rw [← h1]; ring
  · rw [add_assoc X, ←h2]; ring

lemma blocks (m : ℕ) (hm : 1 ≤ m) (hh : (1+h)^m = 1+h^m) :
    let t := h^(m-1)
    let H := 1+h*X
    let J := h*H
    let g := X+t*H
    let g' := X+2*t*H+t^2*J
    A (3*m) = A m * (A m).comp g * (A m).comp g' ∧
    Q (3*m) = Q m + A m * (Q m).comp g + A m * (A m).comp g * (Q m).comp g' := by
  intro t H J g g'
  have hstep : h*t = h^m := by dsimp [t]; rw [← pow_succ']; congr 1; omega
  have h1 : 1+h*g = H*(1+h)^m := by rw [hh,← hstep]; dsimp [g,H]; ring
  have h2 : 1+h*g' = H*(1+h)^(m+m) := by
    rw [pow_add,hh,←hstep]; dsimp [g',H,J]; ring
  simp only [Acomp,Qcomp,h1,h2]
  change term (1+h) H (3*m) = _ ∧ total (1+h) H (3*m) = _
  rw [show 3*m=(m+m)+m by omega]
  constructor
  · rw [term_add,term_add]; rfl
  · rw [total_add,total_add,term_add]; rfl
end MockThree
open Polynomial Finset
namespace MockThree
private theorem lift_mod (n:ℕ) (u v:S) (eq : let I := Ideal.span {h^n}
    Ideal.Quotient.mk I u=Ideal.Quotient.mk I v) : ∃ b, u=v+h^n*b := by
  have hm := Ideal.Quotient.eq.mp eq
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hm
  exact ⟨b,by linear_combination hb⟩

set_option maxHeartbeats 800000 in
theorem baseSmall : ∃ U V : S, A 3=1+h^2*(2+h*U) ∧ Q 3=h*(1+h*V) := by
  let I := Ideal.span ({h^3}:Set S)
  let f := Ideal.Quotient.mk I
  let H := f h
  let Y := f X
  have hz : H^3=0 := by
    change (f h)^3=0
    rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
  have hp (n:ℕ) (hn:3 ≤ n) : H^n=0 := by obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn; rw [pow_add,hz]; ring
  have ch : (3:S ⧸ I)=0 := by
    rw [← map_ofNat f 3]; exact (congrArg f (by exact_mod_cast (CharP.cast_eq_zero S 3) : (3:S)=0)).trans f.map_zero
  have calcA : f (A 3)=f (1+2*h^2) := by
    simp only [A,term,map_mul,map_one,map_add,map_pow,map_ofNat]
    change (1*((1+H)*(1+(1+H*Y)*(1+H)^1)^2)*((1+H)*(1+(1+H*Y)*(1+H)^2)^2)*
      ((1+H)*(1+(1+H*Y)*(1+H)^3)^2))=1+2*H^2
    linear_combination (norm := (ring_nf; simp (disch := decide) only [hp]; ring))
      (21+H*(192+64*Y)+H^2*(842+640*Y+80*Y^2))*ch
  obtain ⟨U,hU⟩ := lift_mod 3 (A 3) (1+2*h^2) calcA
  have calcQ : f (Q 3)=f (h+h^2*(185+194*X+25*X^2)) := by
    simp only [Q,total,sum_range_succ,sum_range_zero,term,map_mul,map_one,map_add,map_pow,map_ofNat,map_zero]
    change 0+1+1*((1+H)*(1+(1+H*Y)*(1+H)^1)^2)+
      1*((1+H)*(1+(1+H*Y)*(1+H)^1)^2)*((1+H)*(1+(1+H*Y)*(1+H)^2)^2)=_
    change _=H+H^2*(185+194*Y+25*Y^2)
    linear_combination (norm := (ring_nf; simp (disch := decide) only [hp]; ring))
      (7+H*(29+12*Y)+H^2*(0))*ch
  obtain ⟨V,hV⟩ := lift_mod 3 (Q 3) _ calcQ
  exact ⟨U,185+194*X+25*X^2+h*V,by rw [hU];ring,by rw [hV];ring⟩
end MockThree
open Polynomial
namespace MockThree

private theorem cub (u v : S) : (u+v)^3=u^3+v^3 := add_pow_char ..
private theorem ch : (3:S)=0 := by exact_mod_cast (CharP.cast_eq_zero S 3)
private theorem csmall : (2:S)^3=2 := by linear_combination 2*ch

theorem scale_algebra (H E U V u v u2 v2 : S) :
    let a := 1+H^2*E^2*(2+H*U)
    let q := H*E^2*(1+H*V)
    let l := H^5*E^5*u
    let j := H^4*E^5*v
    let r := H^7*E^8*u2
    let s := H^6*E^8*v2
    ∃ UA VQ : S,
      a*(a+l)*(a+2*l+r) = 1+2*(H^6*E^6)+(H^7*E^6)*UA ∧
      q+a*(q+j)+a*(a+l)*(q+2*j+s) = H^5*E^6+(H^6*E^6)*VQ := by
  intro a q l j r s
  refine ⟨H^2*U^3 + a*(2*H^3*E^4*u^2 + (a+l)*E^2*u2),
    4*U+H*U^2+(2+H*U)^2*V - a*E*(2+H*U)*v + a*E*u*(1+H*V) +
    2*a*H^3*E^4*u*v + a*(a+l)*E^2*v2, ?_, ?_⟩
  · have hA : a^3=1+2*(H^6*E^6)+(H^7*E^6)*(H^2*U^3) := by
      dsimp [a]
      rw [cub, mul_pow, cub, csmall]
      ring
    have hprod : a*(a+l)*(a+2*l+r)=a^3+a*(2*l^2+(a+l)*r) := by
      linear_combination (a^2*l)*ch
    rw [hprod,hA]
    dsimp only [l,r]
    ring
  · have hprod : q+a*(q+j)+a*(a+l)*(q+2*j+s) =
        (a-1)^2*q - a*(a-1)*j + a*l*q+2*a*l*j+a*(a+l)*s := by
      linear_combination (a*q+a^2*j)*ch
    rw [hprod]
    have hmain : (a-1)^2*q=H^5*E^6+(H^6*E^6)*(4*U+H*U^2+(2+H*U)^2*V) := by
      dsimp [a,q]
      linear_combination (H^5*E^6)*ch
    rw [hmain, show a-1=H^2*E^2*(2+H*U) by dsimp [a];ring]
    dsimp only [q,l,j,s]
    ring
end MockThree
open Polynomial
namespace MockThree
def Good (d : ℕ) : Prop :=
  let E := h^(d-1)
  ∃ U V : S, A (3*d)=1+h^2*E^2*(2+h*U) ∧ Q (3*d)=h*E^2*(1+h*V)

theorem good (i : ℕ) : Good (3^i) := by
  induction i with
  | zero => simpa [Good] using baseSmall
  | succ i ih =>
    let d := 3^i
    have hd : 0<d := by dsimp [d]; positivity
    let m := 3*d
    let E := h^(d-1)
    let t := h^(m-1)
    let H := 1+h*X
    let J := h*H
    let g := X+t*H
    let g' := X+2*t*H+t^2*J
    have tm : t=h^2*E^3 := by
      dsimp [t,E,m]; rw [←pow_mul,←pow_add]; congr 1; omega
    have mp : m=3^(i+1) := by simp [m,d,pow_succ']
    have frob : (1+h)^m = 1+h^m := by
      rw [mp]; simpa using add_pow_char_pow (1:S) h 3 (i+1)
    obtain ⟨ab,qb⟩ := blocks m (by dsimp [m];omega) frob
    change A (3*m) = A m*(A m).comp g*(A m).comp g' at ab
    change Q (3*m) = Q m+A m*(Q m).comp g+A m*(A m).comp g*(Q m).comp g' at qb
    obtain ⟨U,V,au,qv⟩ := ih
    change A m=1+h^2*E^2*(2+h*U) at au
    change Q m=h*E^2*(1+h*V) at qv
    obtain ⟨u,u2,hu1,hu2⟩ := jets U t H J
    obtain ⟨v,v2,hv1,hv2⟩ := jets V t H J
    change U.comp g=_ at hu1
    change V.comp g=_ at hv1
    change U.comp g'=_ at hu2
    change V.comp g'=_ at hv2
    have hc (z:S) : h.comp z=h := by simp [h]
    have ec (z:S) : E.comp z=E := by simp [E,hc]
    have two (z:S) : (2:S).comp z=2 := by simp
    have ac1 : (A m).comp g=A m+h^5*E^5*u := by
      rw [au]; simp only [add_comp,mul_comp,pow_comp,one_comp,hc,ec,two,hu1,tm]; ring
    have ac2 : (A m).comp g'=A m+2*(h^5*E^5*u)+h^7*E^8*u2 := by
      rw [au]; simp only [add_comp,mul_comp,pow_comp,one_comp,hc,ec,two,hu2,tm]; ring
    have qc1 : (Q m).comp g=Q m+h^4*E^5*v := by
      rw [qv]; simp only [add_comp,mul_comp,pow_comp,one_comp,hc,ec,hv1,tm]; ring
    have qc2 : (Q m).comp g'=Q m+2*(h^4*E^5*v)+h^6*E^8*v2 := by
      rw [qv]; simp only [add_comp,mul_comp,pow_comp,one_comp,hc,ec,hv2,tm]; ring
    rw [ac1,ac2] at ab
    rw [ac1,qc1,qc2] at qb
    rw [au,qv] at qb
    rw [au] at ab
    obtain ⟨B,D,ha,hq⟩ := scale_algebra h E U V u v u2 v2
    rw [←mp]
    change ∃ B D : S, A (3*m)=1+h^2*t^2*(2+h*B) ∧ Q (3*m)=h*t^2*(1+h*D)
    exact ⟨B,D,by rw [ab,ha,tm];ring,by rw [qb,hq,tm];ring⟩
end MockThree
open Polynomial Finset
namespace MockThree
private theorem map_term {B D : Type*} [CommRing B] [CommRing D]
    (f : B →+* D) (x y : B) (n : ℕ) :
    f (term x y n)=term (f x) (f y) n := by
  induction n with
  | zero => simp [term]
  | succ n ih => simp only [term,map_mul,map_pow,map_one,map_add,ih]
private theorem term_prod (x:R) (n:ℕ) :
    term x 1 n = ∏ j ∈ Icc 1 n, x*(1+x^j)^2 := by
  induction n with
  | zero => simp [term]
  | succ n ih => rw [term, prod_Icc_succ_top (by omega), ih, one_mul]
private theorem translation (m : ℕ) :
    ((∑ n ∈ range m, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2).map
      (Int.castRingHom (ZMod 3))).comp (1+X) = (Q m).eval 0 := by
  let f : S →+* R := evalRingHom 0
  have he : f h = X := by simp [f,h]
  have ze : f (X:S)=0 := by simp [f]
  change _ = f (total (1+h) (1+h*X) m)
  simp [total,map_term,he,ze,term_prod,Polynomial.map_sum,Polynomial.map_prod,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.prod_comp]
end MockThree

open MockThree in
theorem OMA.solution : OMA.R_mo_262380_R1_H2_R1.H1 := by
  intro e
  cases e with
  | zero =>
    simp [cyclotomic_one]
    intro dv
    obtain ⟨w,hw⟩ := dv
    simpa using congrArg (eval (1:ZMod 3)) hw
  | succ i =>
    let d := 3^i
    have hd : 0<d := by dsimp [d]; positivity
    have mp : 3^(i+1)=3*d := by simp [d,pow_succ']
    dsimp only
    intro div
    obtain ⟨V0,V,ha,hq⟩ := good i
    let E := h^(d-1)
    change Q (3*d)=h*E^2*(1+h*V) at hq
    have qp : (Q (3*d)).eval 0=(X:R)^(2*d-1)+X^(2*d)*V.eval 0 := by
      have exp1 : 2*d-1=1+(d-1)*2 := by omega
      have exp2 : 2*d=1+(d-1)*2+1 := by omega
      rw [hq,exp1,exp2]; simp [E,h,pow_add,pow_mul]; ring
    have cy := cyclotomic_mul_prime_pow_eq (ZMod 3) (by decide : ¬3 ∣ 1) (k:=i+1) (by omega)
    simp only [Nat.mul_one,Nat.add_sub_cancel,cyclotomic_one,mp] at cy
    change cyclotomic (3*d) (ZMod 3)=(X-1)^(3*d-d) at cy
    obtain ⟨w,hw⟩ := div
    have ht := translation (3*d)
    rw [←mp] at ht
    rw [hw,mul_comp,mp,cy,pow_comp,sub_comp,X_comp,one_comp,add_sub_cancel_left] at ht
    have ex : 3*d-d=2*d := by omega
    rw [ex,qp] at ht
    have dx : (X:R)^(2*d) ∣ X^(2*d-1) := by
      refine ⟨w.comp (1+X)-V.eval 0, ?_⟩
      linear_combination -ht
    have deg := natDegree_le_of_dvd dx (pow_ne_zero _ X_ne_zero)
    simp only [natDegree_X_pow] at deg
    omega
