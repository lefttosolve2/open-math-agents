import OMAStatements.S_mo_361586
import Mathlib

open OMA.S_mo_361586
open LaurentPolynomial
open scoped Pointwise

namespace OMA.P_mo_361586

@[simp] lemma ll : varL * varLinv = 1 := by
  rw [varL,varLinv,← map_mul,← T_add,show (1:ℤ)+(-1)=0 by decide,T_zero,map_one]
@[simp] lemma mm : varM * varMinv = 1 := by
  rw [varM,varMinv,← T_add,show (1:ℤ)+(-1)=0 by decide,T_zero]
lemma aa : C lAddInv = varL + varLinv := by simp [lAddInv,varL,varLinv]
lemma dd : deltaFactor = varL^2 * ((C lAddInv)^2 - varM^2) := by
  have h2 : (T 1 : LPoly)^2 = T 2 := by rw [T_pow]; norm_num
  have h4 : (T 1 : LPoly)^4 = T 4 := by rw [T_pow]; norm_num
  have hm : (T 1 : HomflyRing)^2 = T 2 := by rw [T_pow]; norm_num
  rw [deltaFactor, ← h2, ← h4, ← hm]
  simp only [map_add,map_mul,map_pow,map_ofNat,map_one,varL,varM,aa,varLinv]
  set x : HomflyRing := C (T 1 : LPoly)
  set y : HomflyRing := C (T (-1) : LPoly)
  have h : x*y=1 := ll
  linear_combination -(2*x^2+x*y+1)*h

lemma pa {f g : HomflyRing} {n : ℕ} (hf : HasMParity f n) (hg : HasMParity g n) :
    HasMParity (f+g) n := by
  intro k hk
  by_cases h : f.coeff k = 0
  · apply hg k
    simpa [AddMonoidAlgebra.coeff_add,h] using hk
  · exact hf k h
lemma pn {f : HomflyRing} {n : ℕ} (hf : HasMParity f n) :
    HasMParity (-f) n := by
  intro k hk
  exact hf k (by simpa [AddMonoidAlgebra.coeff_neg] using hk)
lemma ps {f g : HomflyRing} {n : ℕ} (hf : HasMParity f n) (hg : HasMParity g n) :
    HasMParity (f-g) n := by simpa [sub_eq_add_neg] using pa hf (pn hg)
lemma pm {f g : HomflyRing} {n j : ℕ} (hf : HasMParity f n) (hg : HasMParity g j) :
    HasMParity (f*g) (n+j) := by
  intro k hk
  classical
  have h := AddMonoidAlgebra.support_coeff_mul_subset f g (Finsupp.mem_support_iff.mpr hk)
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp h
  obtain ⟨u,hu⟩ := hf x (Finsupp.mem_support_iff.mp hx)
  obtain ⟨v,hv⟩ := hg y (Finsupp.mem_support_iff.mp hy)
  exact ⟨u+v, by push_cast; omega⟩
lemma pc (a : LPoly) : HasMParity (C a) 0 := by
  intro k hk
  by_cases h : k=0
  · simp [h]
  · simp [C_apply,h] at hk
lemma pt (k : ℤ) (n : ℕ) (h : Even (k-(n:ℤ))) : HasMParity (T k : HomflyRing) n := by
  intro j hj
  by_cases he : k=j
  · simpa [he] using h
  · simp [T_apply,he] at hj
lemma pp {f : HomflyRing} {n : ℕ} (hf : HasMParity f n) (k : ℕ) :
    HasMParity (f^k) (k*n) := by
  induction k with
  | zero => simpa using pc 1
  | succ k ih => simpa [pow_succ,Nat.succ_mul] using pm ih hf
lemma pchange {f : HomflyRing} {n j : ℕ} (hf : HasMParity f n)
    (h : Even ((n:ℤ)-j)) : HasMParity f j := by
  intro k hk
  obtain ⟨u,hu⟩ := hf k hk
  obtain ⟨v,hv⟩ := h
  exact ⟨u+v,by omega⟩
lemma pl : HasMParity varL 0 := pc _
lemma pli : HasMParity varLinv 0 := pc _
lemma pM : HasMParity varM 1 := pt 1 1 (by decide)
lemma pMi : HasMParity varMinv 1 := pt (-1) 1 (by decide)
lemma pbase : HasMParity (-(C lAddInv) * varMinv) 1 := by simpa using pm (pn (pc lAddInv)) pMi
lemma ph : ∀ {n : ℕ} (L : SkeinLink n), HasMParity (homfly L) n := by
  intro n L
  induction L with
  | unlink n => simpa [homfly] using pp pbase n
  | posSplit x y hx hy =>
    simp only [homfly]
    apply ps
    · simpa using pm (pn (pp pli 2)) hx
    · apply pchange (pm (pm pli pM) hy)
      exact ⟨1,by push_cast; omega⟩
  | posMerge x y hx hy =>
    simp only [homfly]
    apply ps
    · simpa using pm (pn (pp pli 2)) hx
    · simpa [Nat.add_comm] using pm (pm pli pM) hy
  | negSplit x y hx hy =>
    simp only [homfly]
    apply ps
    · simpa using pm (pn (pp pl 2)) hx
    · apply pchange (pm (pm pl pM) hy)
      exact ⟨1,by push_cast; omega⟩
  | negMerge x y hx hy =>
    simp only [homfly]
    apply ps
    · simpa using pm (pn (pp pl 2)) hx
    · simpa [Nat.add_comm] using pm (pm pl pM) hy
  | splitUnion x y hx hy => simpa [homfly,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using pm (pm pbase hx) hy
  | connSum x y hx hy => simpa [homfly] using pm hx hy

noncomputable def aunit : EvalRingˣ := (IsLocalization.Away.algebraMap_isUnit (S := EvalRing) lAddInv).unit
@[simp] lemma au : (aunit : EvalRing) = algebraMap LPoly EvalRing lAddInv := IsUnit.unit_spec _
lemma epT (k : ℤ) : evalPlus (T k) = (aunit^k : EvalRingˣ).val := by
  rw [evalPlus,T,AddMonoidAlgebra.lift_single,one_smul]
  rfl
lemma emT (k : ℤ) : evalMinus (T k) = ((-aunit)^k : EvalRingˣ).val := by
  rw [evalMinus,T,AddMonoidAlgebra.lift_single,one_smul]
  rfl
@[simp] lemma ec (e : HomflyRing →ₐ[LPoly] EvalRing) (a : LPoly) :
    e (C a) = algebraMap LPoly EvalRing a := e.commutes a
@[simp] lemma epM : evalPlus varM = algebraMap LPoly EvalRing lAddInv := by simp [varM,epT]
@[simp] lemma emM : evalMinus varM = -(algebraMap LPoly EvalRing lAddInv) := by simp [varM,emT]
lemma compareEval (f : HomflyRing) (n : ℕ) (h : HasMParity f n) :
    evalMinus f = (-1 : EvalRing)^n * evalPlus f := by
  classical
  have hs : f = ∑ k ∈ f.coeff.support, C (f.coeff k) * T k := by
    apply LaurentPolynomial.ext
    intro k
    simp_rw [← single_eq_C_mul_T,AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single]
    simp [Finset.sum_apply', Finsupp.mem_support_iff, Finsupp.single_apply]
  conv_lhs => rw [hs]
  conv_rhs => rw [hs]
  simp only [map_sum,map_mul,ec,emT,epT,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨j,hj⟩ := h k (Finsupp.mem_support_iff.mp hk)
  have hh : k = (n:ℤ) + 2*j := by omega
  have hh' : (-aunit)^k = (-1 : EvalRingˣ)^n * aunit^k := by
    rw [← neg_one_mul, mul_zpow, hh, zpow_add, zpow_mul, zpow_natCast]
    simp
  rw [hh', Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_neg_one]
  ring

lemma anon : lAddInv ≠ 0 := by
  intro h
  have h' := congrArg (fun f : LPoly => f.coeff 1) h
  simpa [lAddInv,AddMonoidAlgebra.coeff_add,T_apply] using h'
lemma inj : Function.Injective (algebraMap LPoly EvalRing) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors anon)
lemma polyEval (e : HomflyRing →ₐ[LPoly] EvalRing) (a : LPoly)
    (he : e varM = algebraMap LPoly EvalRing a) (p : Polynomial LPoly) :
    e p.toLaurent = algebraMap LPoly EvalRing (p.eval a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hT : (T (n:ℤ) : HomflyRing) = varM^n := by rw [varM,T_pow,mul_one]
    simp [hT,he]
lemma bothRoots (f : HomflyRing) (hp : evalPlus f = 0) (hm : evalMinus f = 0) :
    deltaFactor ∣ f := by
  obtain ⟨n,p,hp'⟩ := exists_T_pow f
  have h1 : p.eval lAddInv = 0 := inj (by rw [← polyEval evalPlus lAddInv epM p,hp']; simp [hp])
  have h2 : p.eval (-lAddInv) = 0 := inj (by rw [← polyEval evalMinus (-lAddInv) (by simp) p,hp']; simp [hm])
  obtain ⟨q,hq⟩ := (Polynomial.dvd_iff_isRoot.mpr h1)
  have h3 : q.eval (-lAddInv) = 0 := by
    rw [hq,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at h2
    apply (mul_eq_zero.mp h2).resolve_left
    intro h
    have hh : (2:LPoly)*lAddInv=0 := by linear_combination -h
    apply anon
    apply (mul_eq_zero.mp hh).resolve_left
    intro hz
    have hc := congrArg (fun f : LPoly => f.coeff 0) hz
    have he : (2:LPoly) = C (2:ℤ) := by simp
    rw [he] at hc
    norm_num at hc
  obtain ⟨r,hr⟩ := Polynomial.dvd_iff_isRoot.mpr h3
  rw [hq,hr] at hp'
  refine ⟨-(varLinv^2) * r.toLaurent * T (-(n:ℤ)), ?_⟩
  have h := congrArg (fun z : HomflyRing => z * T (-(n:ℤ))) hp'
  simp only [map_mul,map_sub,Polynomial.toLaurent_X,Polynomial.toLaurent_C,mul_T_assoc,add_neg_cancel,T_zero,mul_one] at h
  rw [← h, dd]
  change _ = varL^2 * (C lAddInv ^ 2 - varM^2) * (-(varLinv^2)*r.toLaurent*T (-(n:ℤ)))
  have hl : varL^2 * varLinv^2 = 1 := by rw [← mul_pow,ll,one_pow]
  rw [show C (-lAddInv) = -(C lAddInv) by simp]
  rw [← varM]
  linear_combination (C lAddInv^2-varM^2)*r.toLaurent*T (-(n:ℤ))*hl

lemma deltaEval : evalPlus deltaFactor = 0 ∧ evalMinus deltaFactor = 0 := by
  simp [dd]
lemma dvdEval (f : HomflyRing) (h : deltaFactor ∣ f) : evalPlus f = 0 ∧ evalMinus f = 0 := by
  obtain ⟨q,rfl⟩ := h
  simp [deltaEval.1,deltaEval.2]
lemma characterize (f : HomflyRing) (n : ℕ) (h : HasMParity f n) :
    deltaFactor ∣ f ↔ evalPlus f = 0 :=
  ⟨fun hf => (dvdEval f hf).1, fun hp => bothRoots f hp (by rw [compareEval f n h,hp,mul_zero])⟩

lemma ev (e : HomflyRing →ₐ[LPoly] EvalRing) (s : EvalRing)
    (hs : s*s=1) (he : e varM = s * e (C lAddInv)) :
    ∀ {n : ℕ} (L : SkeinLink n), e (homfly L) = (-s)^n := by
  have hL : e varL * e varLinv = 1 := by rw [← map_mul,ll,map_one]
  have hM : e varM * e varMinv = 1 := by rw [← map_mul,mm,map_one]
  have hb : e (-(C lAddInv)*varMinv) = -s := by
    simp only [map_mul,map_neg]
    rw [he] at hM
    linear_combination -s*hM + e (C lAddInv)*e varMinv*hs
  intro n L
  induction L with
  | unlink n => simp [homfly,map_pow,hb]
  | @posSplit n x y hx hy =>
    simp only [homfly,map_sub,map_mul,map_neg,map_pow,hx,hy,he,aa,map_add,pow_succ]
    linear_combination (-s)^n * ((e varLinv^2+1)*hs + s^2*hL)
  | @posMerge n x y hx hy =>
    simp only [homfly,map_sub,map_mul,map_neg,map_pow,hx,hy,he,aa,map_add,pow_succ]
    linear_combination -((-s)^n) * s * hL
  | @negSplit n x y hx hy =>
    simp only [homfly,map_sub,map_mul,map_neg,map_pow,hx,hy,he,aa,map_add,pow_succ]
    linear_combination (-s)^n * ((e varL^2+1)*hs + s^2*hL)
  | @negMerge n x y hx hy =>
    simp only [homfly,map_sub,map_mul,map_neg,map_pow,hx,hy,he,aa,map_add,pow_succ]
    linear_combination -((-s)^n) * s * hL
  | splitUnion x y hx hy => simp [homfly,← mul_assoc,hb,hx,hy,pow_add]; ring
  | connSum x y hx hy => simp [homfly,hx,hy,pow_add]

lemma eplus {n : ℕ} (L : SkeinLink n) : evalPlus (homfly L) = (-1 : EvalRing)^n :=
  ev evalPlus 1 (by ring) (by simp) L
lemma eminus {n : ℕ} (L : SkeinLink n) : evalMinus (homfly L) = 1 := by
  simpa using ev evalMinus (-1) (by ring) (by simp) L

end OMA.P_mo_361586

open OMA.P_mo_361586

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_361586.main := by
  refine ⟨by simp [homfly], ?_, ?_, ?_, ?_, ?_, ?_, characterize, dvdEval, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x y; simp [homfly]; linear_combination -(varLinv*homfly x+varM*homfly y)*ll
  · intro n x y; simp [homfly]; linear_combination -(varLinv*homfly x+varM*homfly y)*ll
  · intro n x y; simp [homfly]; linear_combination -(varL*homfly x+varM*homfly y)*ll
  · intro n x y; simp [homfly]; linear_combination -(varL*homfly x+varM*homfly y)*ll
  · intro n j x y; simp [homfly,aa]; linear_combination -(varL+varLinv)*homfly x*homfly y*mm
  · intro n L; exact ⟨eplus L,eminus L,ph L⟩
  · intro n x y; apply (characterize _ n (ps (ph x) (ph y))).mpr; simp [eplus]
  · have h3 : (T (-1) : LPoly)^3 = T (-3) := by rw [T_pow]; norm_num
    rw [← h3, map_pow, ← varLinv, dd]
    simp [hopfPos,homfly,aa]
    linear_combination (-varMinv*(varL+varLinv) - varLinv*((varL+varLinv)^2-varM^2)*varMinv*(varL*varLinv+1))*ll + varLinv*varM*mm
  · have h4 : (T (-1) : LPoly)^4 = T (-4) := by rw [T_pow]; norm_num
    rw [← h4, map_pow, ← varLinv, dd]
    simp [trefoilR,hopfPos,homfly,aa]
    linear_combination (varL*varLinv+1+varLinv^2+varLinv^2*((varL+varLinv)^2-varM^2)*(varL*varLinv+1))*ll - varLinv^3*(varL+varLinv)*mm
  · rw [dd]; simp [trefoilL,hopfNeg,homfly,aa]
    linear_combination (varL*varLinv+1+varL^2)*ll - varL^3*(varL+varLinv)*mm
  · have h2 : (T (-1) : LPoly)^2 = T (-2) := by rw [T_pow]; norm_num
    rw [← h2, map_pow, ← varLinv, dd]; simp [figureEight,hopfPos,homfly,aa]
    linear_combination (1-varLinv*(varL+varLinv)+varM^2+((varL+varLinv)^2-varM^2)*(varL*varLinv+1))*ll - varL*varLinv^2*(varL+varLinv)*mm
  · intro h
    have h' := (dvdEval _ h).1
    simp [eplus] at h'
    have hh : algebraMap LPoly EvalRing (2:LPoly) = 0 := by rw [map_ofNat]; linear_combination -h'
    have h2 : (2:LPoly) = 0 := inj (by simpa using hh)
    have hc := congrArg (fun f : LPoly => f.coeff 0) h2
    have hc' : (2:ℤ) = 0 := by
      have he : (2:LPoly) = C (2:ℤ) := by simp
      rw [he] at hc
      simpa using hc
    norm_num at hc' 
