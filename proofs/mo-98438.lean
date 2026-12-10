import OMAStatements.S_mo_98438

open MvPolynomial OMA.S_mo_98438
namespace Curve11
noncomputable section
abbrev Plane := MvPolynomial (Fin 3) ℂ

def S {R : Type*} [CommRing R] (r : R) := r^6+4*r^5+10*r^4+13*r^3+10*r^2+4*r+1
lemma rootsExist : ∃ r : ℂ, S r = 0 := by
  let p : Polynomial ℂ := S Polynomial.X
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (ne_of_eq_of_ne (show p.degree = 6 by unfold p S; compute_degree!) (by decide))
  exact ⟨r, by simpa [p,S] using hr⟩
lemma arith (r : ℂ) (hr : S r = 0) (n : ℕ) (hn : 0 < n) (hm : n ≤ 10) : r^n ≠ 1 := by
  unfold S at hr
  interval_cases n <;> intro h <;> grobner
structure Params where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  f : ℂ
  g : ℂ
  h : ℂ
  i : ℂ
def Jets (p : Params) (s : ℂ) : Prop :=
  p.a + p.b*s^3+p.c*s^6+p.d*s^9 = -3*s^10 ∧
  p.b + 2*p.c*s^3 + 3*p.d*s^6 = -10*s^7 ∧
  p.e + p.f*s^3+p.g*s^6+p.h*s^9+p.i*s^12 = 3*s^11 ∧
  p.f + 2*p.g*s^3+3*p.h*s^6+4*p.i*s^9 = 11*s^8 ∧
  s*(2*p.c+6*p.d*s^3)+(2*p.g+6*p.h*s^3+12*p.i*s^6) = 6*s^5
set_option maxHeartbeats 2000000 in
lemma params (r : ℂ) (hr : S r = 0) : ∃ p : Params, p.e ≠ 0 ∧ Jets p 1 ∧ Jets p r := by
  let l := r^3-1
  have hl : l ≠ 0 := sub_ne_zero.mpr (arith r hr 3 (by decide) (by decide))
  let a := (9*(1-r^10)+(20+10*r^7)*l)/l^2
  let b := (6*(r^10-1)-10*(1+r^7)*l)/l^3
  let c := 3-a
  let t := 3*(r^11-1)-11*l-c*l^2
  let e := (11*l*(r^8-1)-2*c*l^2-3*t)/l^4
  let d := (t-e*l^4)/l^3
  refine ⟨⟨7+a-b,-10-2*a+3*b,a-3*b,b,-8+c-d+e,11-2*c+3*d-4*e,c-3*d+6*e,d-4*e,e⟩, ?_, ?_, ?_⟩
  · dsimp only
    dsimp [a,b,c,d,e,t]
    intro h
    field_simp [hl] at h
    dsimp [l] at h
    unfold S at hr
    grobner
  · unfold Jets
    dsimp only [c]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> ring
  · unfold Jets
    unfold S at hr
    refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp only [a,b,c,d,e,t] <;> field_simp [hl] <;> dsimp [l] <;> ring_nf <;> linear_combination 2*(r-1)^5*(r^3-1)^2*hr

abbrev term (w : ℂ) (i j k : ℕ) : Plane := C w * X 0 ^ i * X 1 ^ j * X 2 ^ k
abbrev F (p : Params) := term 1 0 11 0 + term p.a 7 4 0 + term p.b 5 5 1 + term p.c 3 6 2 + term p.d 1 7 3 + term p.e 8 0 3 + term p.f 6 1 4 + term p.g 4 2 5 + term p.h 2 3 6 + term p.i 0 4 7 - term 1 1 0 10
lemma homT (w : ℂ) (i j k : ℕ) : (term w i j k).IsHomogeneous (i+j+k) := (((isHomogeneous_X_pow (R := ℂ) (0 : Fin 3) i).C_mul w).mul (isHomogeneous_X_pow _ _)).mul (isHomogeneous_X_pow _ _)
lemma hom (p : Params) : (F p).IsHomogeneous 11 := by
  exact ((((((((((homT 1 0 11 0).add (homT p.a 7 4 0)).add (homT p.b 5 5 1)).add (homT p.c 3 6 2)).add (homT p.d 1 7 3)).add (homT p.e 8 0 3)).add (homT p.f 6 1 4)).add (homT p.g 4 2 5)).add (homT p.h 2 3 6)).add (homT p.i 0 4 7)).sub (homT 1 1 0 10)
abbrev res (u : ℂ) : Plane →+* Polynomial ℂ := eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.X^2,Polynomial.C u]
abbrev special (s : ℂ) := Polynomial.X * (Polynomial.X^7-Polynomial.C (s^10))^3
lemma spec (p : Params) (s : ℂ) (hj : Jets p s) : res (s^3) (F p) = special s := by
  obtain ⟨ha,_,he,_,_⟩ := hj
  apply Polynomial.funext
  intro t
  simp [res,F,term,special]
  linear_combination t^15*ha + t^8*s^9*he
lemma atY (p : Params) : eval ![0,1,0] (F p) = 1 := by simp [F,term]

lemma topmul (H K : Plane) : homogeneousComponent (H.totalDegree+K.totalDegree) (H*K) = homogeneousComponent H.totalDegree H * homogeneousComponent K.totalDegree K := by
  conv_lhs => arg 2; rw [← sum_homogeneousComponent H, ← sum_homogeneousComponent K]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single K.totalDegree]
  · rw [Finset.sum_eq_single H.totalDegree]
    · exact homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous H.totalDegree H).mul (homogeneousComponent_isHomogeneous K.totalDegree K))
    · intro j hj hn
      rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous j H).mul (homogeneousComponent_isHomogeneous K.totalDegree K)), if_neg (by omega)]
    · simp
  · intro i hi hn
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_range] at hi hj
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous j H).mul (homogeneousComponent_isHomogeneous i K)), if_neg (by omega)]
  · simp

lemma rootprod (P : Polynomial ℂ) (c : ℂ) (hm : ∀ z ∈ P.roots, z^7=c) : (P.coeff 0)^7 = (-1)^P.natDegree * P.leadingCoeff^7 * c^P.natDegree := by
  have hs := IsAlgClosed.splits P
  have hc := hs.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have eq : P.roots.prod^7 = c^P.roots.card := by
    generalize P.roots = m at hm ⊢
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => rw [Multiset.prod_cons, mul_pow, Multiset.card_cons, pow_succ c, hm a (by simp), ih (fun z hz => hm z (by simp [hz])), mul_comm]
  rw [hc, mul_pow, mul_pow, eq, ← hs.natDegree_eq_card_roots]
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num
lemma resmono (u : ℂ) (d : Fin 3 →₀ ℕ) (c : ℂ) : res u (monomial d c) = Polynomial.C (c * u^(d 2)) * Polynomial.X ^(d 0+2*d 1) := by
  simp [res, eval₂Hom_monomial, Finsupp.prod_fintype, Fin.prod_univ_succ, map_mul, map_pow, pow_add, pow_mul]
  ring
lemma onmono (d : Fin 3 →₀ ℕ) (c : ℂ) : eval ![0,1,0] (monomial d c) = if d 0 = 0 ∧ d 2 = 0 then c else 0 := by
  simp [eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_succ, zero_pow_eq, ite_and]
  split_ifs <;> rfl
lemma ds {H : Plane} {m : ℕ} (hh : H.IsHomogeneous m) {d : Fin 3 →₀ ℕ} (hd : d ∈ H.support) : d 0 + d 1 + d 2 = m := by
  rw [hh.degree_eq_sum_deg_support hd]
  change _ = d.sum (fun _ n => n)
  rw [Finsupp.sum_fintype]
  simp [Fin.sum_univ_succ, add_assoc]
  simp
lemma edges (u : ℂ) {H : Plane} {m : ℕ} (hh : H.IsHomogeneous m) (hy : eval ![0,1,0] H ≠ 0) : (res u H).natDegree = 2*m ∧ (res u H).leadingCoeff = eval ![0,1,0] H := by
  have hcoeff : ∀ n ≥ 2*m, (res u H).coeff n = if n=2*m then eval ![0,1,0] H else 0 := by
    intro n hn
    conv_lhs => rw [← H.support_sum_monomial_coeff]
    conv_rhs => arg 2; rw [← H.support_sum_monomial_coeff]
    rw [map_sum, Polynomial.finsetSum_coeff, map_sum]
    by_cases h : n=2*m
    · rw [if_pos h]
      apply Finset.sum_congr rfl
      intro d hd
      rw [resmono, Polynomial.coeff_C_mul_X_pow, onmono]
      have := ds hh hd
      split_ifs <;> first | omega | simp_all
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro d hd
      rw [resmono, Polynomial.coeff_C_mul_X_pow, if_neg (by have := ds hh hd; omega)]
  have hd : (res u H).natDegree = 2*m := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by rw [hcoeff n hn.le,if_neg (ne_of_gt hn)]) (by rwa [hcoeff _ le_rfl,if_pos rfl])
  exact ⟨hd, by rw [Polynomial.leadingCoeff,hd,hcoeff _ le_rfl,if_pos rfl]⟩
lemma base (u : ℂ) {H : Plane} {m : ℕ} (hh : H.IsHomogeneous m) : (res u H).coeff 0 = u^m * eval ![0,0,1] H := by
  conv_lhs => rw [← H.support_sum_monomial_coeff]
  conv_rhs => arg 2; rw [← H.support_sum_monomial_coeff]
  rw [map_sum, Polynomial.finsetSum_coeff, map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [resmono,Polynomial.coeff_C_mul_X_pow]
  have h := ds hh hd
  by_cases hl : d 0=0 <;> by_cases hr : d 1=0
  · have he : d 2=m := by omega
    simp [hl,hr,he,eval_monomial,Finsupp.prod_fintype, Fin.prod_univ_succ,mul_comm]
  all_goals simp [hl,hr,eval_monomial,Finsupp.prod_fintype, Fin.prod_univ_succ] <;> omega
lemma condition {G H : Plane} {m : ℕ} {s : ℂ} (hs : s ≠ 0) (hres : res (s^3) G = special s) (h : H ∣ G) (hh : H.IsHomogeneous m) (hy : eval ![0,1,0] H ≠ 0) (hz : eval ![0,0,1] H ≠ 0) : (s^m) * (eval ![0,0,1] H)^7 = (eval ![0,1,0] H)^7 := by
  have h0 := base (s^3) hh
  have ⟨hdeg, hl⟩ := edges (s^3) hh hy
  have hc := rootprod (res (s^3) H) (s^10) (by
    intro z hz'
    have he := Polynomial.isRoot_of_mem_roots hz'
    have he' := Polynomial.IsRoot.dvd he (map_dvd (res (s^3)) h)
    rw [hres] at he'
    change (special s).eval z = 0 at he'
    simp only [special, Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,mul_eq_zero,pow_eq_zero_iff (by decide : 3 ≠ 0),sub_eq_zero] at he'
    rcases he' with rfl | ht
    · rw [Polynomial.zero_isRoot_iff_coeff_zero_eq_zero, h0] at he
      exact False.elim ((mul_ne_zero (pow_ne_zero _ (pow_ne_zero 3 hs)) hz) he)
    · exact ht)
  rw [h0,hdeg,hl] at hc
  rw [pow_mul,neg_one_sq,one_pow,one_mul] at hc
  apply mul_left_cancel₀ (pow_ne_zero (20*m) hs)
  convert hc using 1 <;> ring
lemma c1 (p q : Polynomial ℂ) : (p*q).coeff 1 = p.coeff 0*q.coeff 1+p.coeff 1*q.coeff 0 := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]
lemma ez {G P Q : Plane} {m n : ℕ} (hPQ : P*Q = G) (hp : P.IsHomogeneous m) (hq : Q.IsHomogeneous n) (sp1 : res (1^3) G = special 1) : eval ![0,0,1] P ≠ 0 ∨ eval ![0,0,1] Q ≠ 0 := by
  by_contra! bad
  have hR := congrArg (res (1^3)) hPQ
  rw [map_mul,sp1] at hR
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff 1) hR
  rw [c1,base _ hp, base _ hq,bad.1,bad.2] at hh
  norm_num [special,Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero] at hh
lemma irrg {G : Plane} {r : ℂ} (hr : r ≠ 0) (hrn : ∀ m : ℕ, 0 < m → m ≤ 10 → r^m ≠ 1) (hf : G.IsHomogeneous 11) (fy : eval ![0,1,0] G = 1) (sp1 : res (1^3) G = special 1) (spr : res (r^3) G = special r) : Irreducible G := by
  have fn : G ≠ 0 := by rintro rfl; simp at fy
  have deg := hf.totalDegree fn
  have hu {H : Plane} (hn : H ≠ 0) (hd : H.totalDegree=0) : IsUnit H := by
    have he : H = C (H.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hd
    rw [he]; exact IsUnit.map C (isUnit_iff_ne_zero.mpr fun h => hn (by simpa [h] using he))
  constructor
  · intro h
    have := h.map ((Polynomial.evalRingHom 0).comp (res (1^3)))
    simpa only [RingHom.comp_apply, sp1, special, Polynomial.coe_evalRingHom, Polynomial.eval_mul,Polynomial.eval_X,zero_mul,not_isUnit_zero] using this
  · intro H K he
    have hn := left_ne_zero_of_mul (he ▸ fn)
    have kn := right_ne_zero_of_mul (he ▸ fn)
    have degs : H.totalDegree+K.totalDegree=11 := by rwa [← totalDegree_mul_of_isDomain hn kn, ← he]
    by_contra! hnu
    have hm : 0 < H.totalDegree := Nat.pos_of_ne_zero (fun h => hnu.1 (hu hn h))
    have hk : 0 < K.totalDegree := Nat.pos_of_ne_zero (fun h => hnu.2 (hu kn h))
    let P := homogeneousComponent H.totalDegree H
    let Q := homogeneousComponent K.totalDegree K
    have hPQ : P*Q=G := by dsimp only [P,Q]; rw [← topmul, ← he, degs, homogeneousComponent_eq_self hf]
    have eo := congrArg (eval ![0,1,0]) hPQ
    rw [map_mul,fy] at eo
    have aux {A : Plane} {m : ℕ} (ha : A.IsHomogeneous m) (hd : A ∣ G) (hy : eval ![0,1,0] A ≠ 0) (hz : eval ![0,0,1] A ≠ 0) (hm : 0 < m) (hm' : m≤10) : False := by
      have h1 := condition one_ne_zero sp1 hd ha hy hz
      have h2 := condition hr spr hd ha hy hz
      simp only [one_pow, one_mul] at h1
      rw [← h1] at h2
      exact hrn m hm hm' (mul_right_cancel₀ (pow_ne_zero 7 hz) (h2.trans (one_mul _).symm))
    rcases ez hPQ (homogeneousComponent_isHomogeneous _ H) (homogeneousComponent_isHomogeneous _ K) sp1 with hp|hq
    · exact aux (homogeneousComponent_isHomogeneous _ H) (hPQ ▸ dvd_mul_right _ _) (left_ne_zero_of_mul (eo.trans_ne one_ne_zero)) hp hm (by omega)
    · exact aux (homogeneousComponent_isHomogeneous _ K) (hPQ ▸ dvd_mul_left _ _) (right_ne_zero_of_mul (eo.trans_ne one_ne_zero)) hq hk (by omega)

abbrev rad {σ : Type*} (v : σ → ℂ) : MvPolynomial σ ℂ →+* Polynomial ℂ := eval₂Hom Polynomial.C (fun j => Polynomial.C (v j) * Polynomial.X)
lemma hcRad {σ : Type*} (v : σ → ℂ) (g : MvPolynomial σ ℂ) (n : ℕ) : eval v (homogeneousComponent n g) = (rad v g).coeff n := by
  classical
  induction g using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add,Polynomial.coeff_add,hp,hq]
  | monomial d c =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    simp only [rad, eval₂Hom_monomial, mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_pow, ← map_prod,← mul_assoc,← map_mul,Polynomial.coeff_C_mul_X_pow]
    by_cases h : n=d.degree
    · rw [if_pos h, if_pos (by simpa [Finsupp.degree_apply] using h)]
      simp [eval_monomial,Finsupp.prod]
    · rw [if_neg h, if_neg (by simpa [Finsupp.degree_apply] using h),map_zero]
abbrev pt (y z : ℂ) := Projectivization.mk ℂ ![1,y,z] (by intro h; simpa using congrFun h 0)
lemma repPt (y z : ℂ) : (pt y z).rep 0 ≠ 0 ∧ (pt y z).rep 1 / (pt y z).rep 0 = y ∧ (pt y z).rep 2 / (pt y z).rep 0 = z := by
  obtain ⟨u, he⟩ := Projectivization.exists_smul_eq_mk_rep ℂ ![1,y,z] (show ![1,y,z] ≠ 0 by intro h; simpa using congrFun h 0)
  unfold pt
  rw [← he]
  simp [Units.smul_def, mul_div_cancel_left₀]
lemma inj : Function.Injective (fun t : ℂ => pt (t^10) (t^11)) := by
  intro t u he
  change pt (t^10) (t^11) = pt (u^10) (u^11) at he
  have a := repPt (t^10) (t^11)
  have b := repPt (u^10) (u^11)
  rw [he] at a
  have ht := a.2.1.symm.trans b.2.1
  have hu := a.2.2.symm.trans b.2.2
  by_cases h : t=0
  · subst t; grobner
  · rw [pow_succ t 10,pow_succ u 10, ← ht] at hu
    exact mul_left_cancel₀ (pow_ne_zero _ h) hu
abbrev I := {j : Fin 3 // j ≠ 0}
abbrev jY : I := ⟨1,by decide⟩
abbrev jZ : I := ⟨2,by decide⟩
abbrev loc (G : Plane) (y z : ℂ) := localEquation G (pt y z) 0
abbrev L (y z a b : ℂ) : Plane →+* Polynomial ℂ := eval₂Hom Polynomial.C ![1,Polynomial.C a*Polynomial.X+Polynomial.C y,Polynomial.C b*Polynomial.X+Polynomial.C z]
lemma locrad (G : Plane) (y z : ℂ) (v : I → ℂ) : rad v (loc G y z) = L y z (v jY) (v jZ) G := by
  let M := eval₂Hom (C : ℂ →+* MvPolynomial I ℂ) (fun j : Fin 3 => if h : j=0 then 1 else X ⟨j,h⟩ + C ((pt y z).rep j / (pt y z).rep 0))
  change ((rad v).comp M) G = _
  apply DFunLike.congr_fun _ G
  apply ringHom_ext
  · intro c; simp [M,rad,L]
  · intro j; fin_cases j <;> simp [M,rad,L,repPt,jY,jZ]
lemma tri {G : Plane} {y z a b : ℂ} (hv : ∀ a b n, n<3 → (L y z a b G).coeff n = 0) (hn : (L y z a b G).coeff 3 ≠ 0) : IsTriplePoint G (pt y z) := by
  refine ⟨0,(repPt y z).1,?_,?_⟩
  · intro n hn
    apply MvPolynomial.funext
    intro v
    change eval v (homogeneousComponent n (loc G y z)) = _
    rw [hcRad,locrad,hv _ _ n hn,map_zero]
  · intro he
    let v : I → ℂ := fun j => if j=jY then a else b
    have hh := congrArg (eval v) he
    change eval v (homogeneousComponent 3 (loc G y z)) = _ at hh
    rw [hcRad,locrad,map_zero] at hh
    apply hn
    simpa [v,jY,jZ] using hh
open Polynomial in
lemma linCoeff (a b : ℂ) (i n : ℕ) : ((Polynomial.C a*Polynomial.X + Polynomial.C b)^i).coeff n = (i.choose n : ℂ) * a^n * b^(i-n) := by
  rw [add_pow,finsetSum_coeff]
  simp only [mul_pow, ← Polynomial.C_pow,Polynomial.coeff_mul_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n ≤ i
  · rw [Finset.sum_eq_single n]
    · simp; ring
    · intro k hk hne; simp [Ne.symm hne]
    · simp [hn]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero,zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have : n ≠ k := by simp_all [Finset.mem_range]; omega
    simp [this]
lemma lterm (w y z a b : ℂ) (i j k n : ℕ) : (L y z a b (term w i j k)).coeff n = w * ∑ v ∈ Finset.range (n+1), (j.choose v:ℂ)*a^v*y^(j-v)*((k.choose (n-v):ℂ)*b^(n-v)*z^(k-(n-v))) := by
  have he : L y z a b (term w i j k) = Polynomial.C w*(Polynomial.C a*Polynomial.X+Polynomial.C y)^j*(Polynomial.C b*Polynomial.X+Polynomial.C z)^k := by simp [L,term]
  rw [he,mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [linCoeff]
set_option maxHeartbeats 2000000 in
lemma localvals (p : Params) (t : ℂ) (hj : Jets p (t^7)) :
    (∀ (a b : ℂ) (n : ℕ), n<3 → (L (t^10) (t^11) a b (F p)).coeff n = 0) ∧
    (L (t^10) (t^11) (t^10) (-(t^11)) (F p)).coeff 3 = 343*t^110 := by
  let s := t^7
  change Jets p s at hj
  obtain ⟨ha,hb,he,hf,hg⟩ := hj
  have aa : p.a = -3*s^10-p.b*s^3-p.c*s^6-p.d*s^9 := by linear_combination ha
  have bb : p.b = -10*s^7-2*p.c*s^3-3*p.d*s^6 := by linear_combination hb
  have ee : p.e = 3*s^11-p.f*s^3-p.g*s^6-p.h*s^9-p.i*s^12 := by linear_combination he
  have ff : p.f = 11*s^8-2*p.g*s^3-3*p.h*s^6-4*p.i*s^9 := by linear_combination hf
  have gg : p.g = 3*s^5-s*(p.c+3*p.d*s^3)-3*p.h*s^3-6*p.i*s^6 := by linear_combination hg/2
  constructor
  · intro a b n hn
    interval_cases n <;> simp only [F,map_sub,map_add,Polynomial.coeff_sub,Polynomial.coeff_add,lterm] <;> norm_num [Finset.sum_range_succ, Nat.choose, aa,bb,ee,ff,gg,s] <;> ring
  · simp only [F,map_sub,map_add,Polynomial.coeff_sub,Polynomial.coeff_add,lterm]
    norm_num [Finset.sum_range_succ, Nat.choose, aa,bb,ee,ff,gg,s]
    ring
lemma origin (p : Params) : (∀ (a b : ℂ) (n : ℕ), n<3 → (L 0 0 a b (F p)).coeff n = 0) ∧ (L 0 0 0 1 (F p)).coeff 3 = p.e := by
  constructor
  · intro a b n hn
    interval_cases n <;> simp only [F,map_sub,map_add,Polynomial.coeff_sub,Polynomial.coeff_add,lterm] <;> norm_num [Finset.sum_range_succ,Nat.choose]
  · simp only [F,map_sub,map_add,Polynomial.coeff_sub,Polynomial.coeff_add,lterm]
    norm_num [Finset.sum_range_succ,Nat.choose]
open Polynomial in
lemma sample (r : ℂ) (hr : r ≠ 0) (hr' : r ≠ 1) : ∃ f : Fin 15 → ℂ, Function.Injective f ∧ ∀ i, f i=0 ∨ f i^7=1 ∨ f i^7=r := by
  classical
  let A := nthRootsFinset 7 (1 : ℂ)
  let B := nthRootsFinset 7 r
  have hc (a : ℂ) (ha : a ≠ 0) : (nthRootsFinset 7 a).card = 7 := by
    have hs : (Polynomial.X^7-Polynomial.C a).Separable := Polynomial.separable_X_pow_sub_C a (by norm_num) ha
    change (Polynomial.X^7-Polynomial.C a).roots.toFinset.card = 7
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),← (IsAlgClosed.splits _).natDegree_eq_card_roots]
    compute_degree!
  have hd : Disjoint A B := Finset.disjoint_left.mpr (by intro x h1 h2; simp [A,B] at h1 h2; exact hr' (h2.symm.trans h1))
  let D := insert 0 (A ∪ B)
  have hD : D.card=15 := by simp [D,Finset.card_union_of_disjoint hd,A,B,hc,hr,Ne.symm hr]
  let e := (D.equivFinOfCardEq hD).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => ?_⟩
  simpa only [D,A,B,Finset.mem_insert,Finset.mem_union,mem_nthRootsFinset (by decide : 0<7)] using (e i).property
end
end Curve11

open Curve11 in
theorem OMA.solution : type_of% @OMA.S_mo_98438.main := by
  obtain ⟨r,hr⟩ := rootsExist
  have h0 : r ≠ 0 := by rintro rfl; norm_num [S] at hr
  have h1 : r ≠ 1 := by simpa using arith r hr 1 (by decide) (by decide)
  obtain ⟨p,he,hs1,hsr⟩ := params r hr
  obtain ⟨f,hf,hh⟩ := sample r h0 h1
  refine ⟨F p, (fun i => pt ((f i)^10) ((f i)^11)), irrg h0 (arith r hr) (hom p) (atY p) (spec p 1 hs1) (spec p r hsr), hom p, inj.comp hf, fun i => ?_⟩
  by_cases h : f i=0
  · simp only [h, zero_pow (by decide : 10 ≠ 0),zero_pow (by decide : 11 ≠ 0)]
    exact tri (origin p).1 ((origin p).2.trans_ne he)
  · have hj : Jets p (f i^7) := ((hh i).resolve_left h).elim (fun e => e ▸ hs1) (fun e => e ▸ hsr)
    obtain ⟨hv,hn⟩ := localvals p (f i) hj
    exact tri hv (hn.trans_ne (mul_ne_zero (by norm_num) (pow_ne_zero 110 h)))