import OMAStatements.S_mo_413581
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.RingQuot
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

namespace Mathoverflow413581
private abbrev VD := @Or.inr
private abbrev VC := @Or.inl
private alias VB := linearIndependent_of_top_le_span_of_card_eq_finrank
private alias Vb := Fintype.sum_eq_single
private alias Va := AlgHom.commutes
private alias V9 := mul_ne_zero
private alias V8 := map_smul
private alias V2 := Matrix.of_apply
private alias V1 := Matrix.vecMul_vecMul
private alias V0 := Matrix.cons_val_one
private alias vZ := Matrix.cons_val_zero
private alias vY := Matrix.mul_apply
private alias vO := map_zero
private alias vN := map_one
private alias vK := smul_smul
private alias vH := smul_add
private alias vF := one_smul
private alias vE := zero_smul
private alias vv := le_antisymm
private alias vu := mul_left_cancel₀
private alias vl := Fin.val_zero
private alias v8 := Matrix.cons_val_succ'
private alias v7 := Matrix.cons_val_zero'
private alias v6 := MvPolynomial.X_ne_zero
private alias v3 := AlgHom.coe_toRingHom
private alias v2 := AlgHom.toRingHom_eq_coe
private alias XZ := Fin.ext
private alias XY := LinearIndependent.of_comp
private alias XX := IsFractionRing.to_map_eq_zero_iff
private alias XW := Matrix.map_apply
private alias XV := Matrix.mul_assoc
private alias XU := ZMod.natCast_zmod_val
private alias XS := Nat.lt_of_lt_of_le
private alias XR := RingHom.mapMatrix_apply
private alias XO := Algebra.smul_def
private alias XH := RingHom.comp_apply
private alias XB := Fintype.card_fin
private alias Xi := Finset.sum_eq_zero
private alias Xe := zero_add
private alias Xd := add_zero
private alias Xc := mul_zero
private alias Xb := zero_mul
private alias Xa := mul_comm
private alias X6 := Matrix.one_apply
private alias X3 := Matrix.sub_apply
private alias X2 := Matrix.smul_apply
private alias xW := RingQuot.mkAlgHom_rel
private alias xV := RingQuot.liftAlgHom_mkAlgHom_apply
private alias xS := Units.ext
private alias xR := Units.val_mul
private alias xQ := Pi.add_apply
private alias xP := Submodule.mem_sup_right
private alias xO := Submodule.mem_sup_left
private abbrev xN := @FreeAlgebra
private abbrev xM := @MvPolynomial
private abbrev xC := @Localization.Away
private alias xJ := Matrix.add_apply
private alias xZ := Matrix.zero_apply
private alias xD := Matrix.submatrix_apply
private abbrev xE := @LinearIndependent
private alias xT := sub_zero
private alias xL := map_neg
private abbrev aM := @algebraMap
private alias vG := Fin.sum_univ_three
private alias vJ := Matrix.ext
private alias vL := Matrix.add_vecMul
private abbrev vM := @Int.castRingHom
private alias vP := ZMod.natCast_mod
private alias vQ := List.ofFn_succ
private abbrev vR := @Ideal.Quotient.mk
private noncomputable abbrev vS := @Polynomial.C
private abbrev vT := @Submodule.span
private noncomputable abbrev vU := @Module.finrank
private noncomputable abbrev vV := @Module.Basis.mk
private alias vW := Matrix.smul_vecMul
private abbrev vX := @MvPolynomial.eval₂Hom
private noncomputable abbrev uA := @AlgEquiv.ofBijective
private noncomputable abbrev uB := @Polynomial.X
private alias uC := Units.val_neg
private noncomputable abbrev uD := @Complex.I
private noncomputable abbrev uE := @Real.pi
private abbrev mF := @FreeAlgebra.lift
private noncomputable abbrev mX := @MvPolynomial.X
private alias vI := Pi.sub_apply
private abbrev uG := @RingQuot.mkAlgHom
private abbrev xx := @congrFun
private abbrev xw := @congrArg
private alias xq := one_mul
private alias xp := mul_one
private alias xo := map_pow
private alias xn := map_sub
private alias xm := map_add
private alias xl := map_mul
private alias xk := mul_add
private alias xj := add_mul
private alias xh := MvPolynomial.eval₂Hom_X'
private alias xg := MonoidAlgebra.smul_single
private alias xe := FreeAlgebra.lift_ι_apply
private alias x8 := Pi.smul_apply
private alias x7 := mul_le_mul'
private alias x6 := Units.val_pow_eq_pow_val
private alias QZ := Submodule.subset_span
private alias QY := Submodule.mul_mem_mul
private alias QX := smul_eq_mul
private alias QW := smul_mul_assoc
private alias QV := mul_smul_comm
private alias QU := Algebra.algebraMap_eq_smul_one
private alias QT := mul_assoc
/-- Total `R`-linear lift from `RingQuot r` extending `f` when `f` respects `r` (`0` else). -/
noncomputable def liftLinear {R G B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (r : FreeAlgebra R G → FreeAlgebra R G → Prop) (f : FreeAlgebra R G →ₐ[R] B) :
    RingQuot r →ₗ[R] B :=
  @dite _ (∀ ⦃x y⦄, r x y → f x = f y) (Classical.propDecidable _)
    (fun h => (RingQuot.liftAlgHom R ⟨f, h⟩).toLinearMap) (fun _ => 0)
private lemma z8 {R : Type*} [CommRing R] (u : Rˣ) {x y : R}
 (h : (u : R) * x = (u : R) * y) : x = y := by
 simpa only[←QT,u.inv_mul,xq] using xw (((u⁻¹:Rˣ):R)* ·) h
private lemma ZT {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
 {s : Set A} {p : A → Prop} {x : A} (hx : x ∈ vT R s) (e : ∀ a ∈ s, p a) (c : p 0)
 (f : ∀ a b, p a → p b → p (a + b)) (d : ∀ (r : R) a, p a → p (r • a)) : p x :=
 Submodule.span_induction (p:=fun y _=>p y) e c
  (fun a b _ _=>f a b) (fun r a _=>d r a) hx
private lemma q_x {R A B : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
 [AddCommMonoid B] [Module R B] {s : Set A} {M : Submodule R B} (f : A → B)
 (c : f 0 = 0) (ha : ∀ x y, f (x + y) = f x + f y) (hr : ∀ (r : R) x, f (r • x) = r • f x)
 {x : A} (hx : x ∈ vT R s) (hm : ∀ a ∈ s, f a ∈ M) : f x ∈ M :=
 ZT (p:=fun y=>f y∈M) hx hm (c.symm▸M.zero_mem)
  (fun a b p q=>ha a b▸M.add_mem p q) (fun r a p=>hr r a▸M.smul_mem r p)
private lemma q_q {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {s : Set A}
 {M : Submodule R A} (g : A) {x : A} (hx : x ∈ vT R s) (hm : ∀ a ∈ s, g * a ∈ M) :
 g*x∈M:=
 q_x (g* ·) (Xc g) (xk g) (fun r a=>QV r g a) hx hm
private lemma q_u {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {s : Set A}
 {M : Submodule R A} (g : A) {x : A} (hx : x ∈ vT R s) (hm : ∀ a ∈ s, a * g ∈ M) :
 x*g∈M:=
 q_x (· *g) (Xb g) (fun a b=>xj a b g) (fun r a=>QW r a g) hx hm
private lemma q_r {A : Type*} [Monoid A] {x a y : A} (h1 : x * a = 1) (h2 : a * x = 1)
 (hc : x * y = y * x) : a * y = y * a := by
 rw[←xp (a*y),←h1,←QT,QT a,←hc,←QT,h2,xq]
private lemma q_k {R G : Type*} [CommRing R] {r : xN R G → xN R G → Prop}
 (M : Submodule R (RingQuot r)) (h1 : (1 : RingQuot r) ∈ M)
 (hg : ∀ g x, x ∈ M → RingQuot.mkAlgHom R r (FreeAlgebra.ι R g) * x ∈ M) : M = ⊤ :=
 eq_top_iff.mpr fun x _=>by
  obtain⟨y,rfl⟩:=RingQuot.mkAlgHom_surjective R r x
  simpa using FreeAlgebra.induction R G
   (motive:=fun y=>∀{m},m∈M->RingQuot.mkAlgHom R r y*m∈M)
   (fun s _ hm=>by rw[AlgHom.commutes,←XO];exact M.smul_mem s hm)
   (fun g _ hm=>hg g _ hm) (fun _ _ u v _ hm=>by rw[map_mul,QT];exact u (v hm))
   (fun _ _ u v _ hm=>by rw[map_add,xj];exact M.add_mem (u hm) (v hm)) y h1
/-- Generators of the `n`-strand quartic braid-tangle algebra. -/
inductive TangleGen (n : ℕ) : Type
 | σ : Fin (n - 1) → TangleGen n
 | σInv : Fin (n - 1) → TangleGen n
 | τ : Fin (n - 1) → TangleGen n
/-- Two generator indices `i, j` are adjacent (`|i - j| = 1`). -/
def AdjIdx {n : ℕ} (i j : Fin (n - 1)) : Prop := j.1 = i.1 + 1 ∨ i.1 = j.1 + 1
/-- Two generator indices `i, j` are far apart (`|i - j| ≥ 2`). -/
def FarIdx {n : ℕ} (i j : Fin (n - 1)) : Prop := i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1
/-- Generating relation predicate for an `n`-strand quartic tangle presentation in `A`. -/
def IsQuarticTangleRelPair {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
    (a b c w : Rˣ) (mu delta : R) (s si t : Fin (n - 1) → A) (x y : A) : Prop :=
  let sc : R → A := algebraMap R A
  (∃ i, (x = s i * si i ∧ y = 1) ∨ (x = si i * s i ∧ y = 1) ∨
    (x = t i * t i ∧ y = sc delta * t i) ∨ (x = s i * t i ∧ y = sc (w : R) * t i) ∨
    (x = t i * s i ∧ y = sc (w : R) * t i) ∨
    (x = (s i - sc (a : R)) * (s i - sc (b : R)) * (s i - sc (c : R)) ∧ y = sc mu * t i)) ∨
  (∃ i j : Fin (n - 1),
    (i.1 + 2 ≤ j.1 ∧ ((x = s i * s j ∧ y = s j * s i) ∨ (x = t i * t j ∧ y = t j * t i))) ∨
    (j.1 = i.1 + 1 ∧ x = s i * s j * s i ∧ y = s j * s i * s j) ∨
    (FarIdx i j ∧ x = s i * t j ∧ y = t j * s i) ∨
    (AdjIdx i j ∧ ((x = t i * t j * t i ∧ y = t i) ∨
      (x = t i * s j * t i ∧ y = sc ((w⁻¹ : Rˣ) : R) * t i) ∨
      (x = t i * si j * t i ∧ y = sc (w : R) * t i) ∨
      (x = t i * t j * s i ∧ y = t i * si j) ∨ (x = t i * t j * si i ∧ y = t i * s j) ∨
      (x = s i * t j * t i ∧ y = si j * t i) ∨ (x = si i * t j * t i ∧ y = s j * t i) ∨
      (x = s i * s j * t i ∧ y = t j * s i * s j) ∨
      (x = si i * si j * t i ∧ y = t j * si i * si j))))
/-- Defining relations of the `n`-strand quartic braid-tangle algebra `T_n(R; a, b, c, w, μ, δ)`. -/
inductive QuarticTangleRel (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R)
    (x y : FreeAlgebra R (TangleGen n)) : Prop
 | mk : IsQuarticTangleRelPair a b c w mu delta (fun i => FreeAlgebra.ι R (.σ i))
      (fun i => FreeAlgebra.ι R (.σInv i)) (fun i => FreeAlgebra.ι R (.τ i)) x y →
      QuarticTangleRel R n a b c w mu delta x y
private abbrev VG := @QuarticTangleRel
/-- The `n`-strand quartic regular-isotopy braid-tangle algebra `T_n(R; a, b, c, w, μ, δ)`. -/
abbrev QuarticTangleAlgebra (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) :
  Type _ := RingQuot (QuarticTangleRel R n a b c w mu delta)
private abbrev VH := @QuarticTangleAlgebra
/-- First elementary symmetric polynomial `a + b + c`. -/
def sym1 {R : Type*} [CommRing R] (a b c : R) : R := a + b + c
/-- Second elementary symmetric polynomial `ab + bc + ca`. -/
def sym2 {R : Type*} [CommRing R] (a b c : R) : R := a * b + b * c + c * a
/-- Monic cubic polynomial `P_0(x) = (x - a)(x - b)(x - c)`. -/
def cubicPoly {R : Type*} [CommRing R] (a b c x : R) : R := (x - a) * (x - b) * (x - c)
private lemma q_a {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (a b c : R)
 (x : A) : (x - algebraMap R A a) * (x - algebraMap R A b) * (x - algebraMap R A c) =
 x*x*x-sym1 a b c•(x*x)+sym2 a b c•x-algebraMap R A (a*b*c):=by
 simp only[sym1,sym2,QU,sub_mul,mul_sub,QW,QV,smul_sub,xq,xp,vK,add_smul,QT]
 rw[Xa b a,Xa c a,Xa c b,show c*(a*b)=a*(b*c) by ring1];abel
/-- Canonical framing-cup coefficient `μ(a, b, c) = (abc)^4 ((abc) s_2 - s_1)`. -/
def canonicalMu {R : Type*} [CommRing R] (a b c : R) : R :=
 (a * b * c) ^ 4 * (a * b * c * sym2 a b c - sym1 a b c)
/-- Local Reidemeister self-consistency of a quartic tangle parameter tuple `(a, b, c, w, μ, δ)`. -/
def IsSelfConsistent {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) : Prop :=
 w = (a * b * c) ^ 3 ∧ mu = canonicalMu (a : R) (b : R) (c : R) ∧
  mu * delta = cubicPoly (a : R) (b : R) (c : R) (w : R)
private abbrev VO := @IsSelfConsistent
private lemma IsSelfConsistent.map {R S : Type*} [CommRing R] [CommRing S] {a b c w : Rˣ} {mu d : R}
 (h : VO a b c w mu d) (f : R →+* S) :
 VO (Units.map f a) (Units.map f b) (Units.map f c) (Units.map f w) (f mu) (f d):=
 ⟨by ext;simp[h.1,map_pow,map_mul], by simp[h.2.1,canonicalMu,sym1,sym2],
  by rw[←xl,h.2.2];simp[cubicPoly]⟩
/-- Equivalence of `IsSelfConsistent` with the unoriented cubic skein laws of Bakshi et al. -/
theorem bakshi_cubicSkein_equivalence {R : Type*} [CommRing R] (a b c : Rˣ) (delta : R) :
   let A : Rˣ := (a * b * c)⁻¹; let w : Rˣ := (a * b * c) ^ 3
   let Y : R := (A : R) * sym1 (a : R) (b : R) (c : R)
   let Z : R := ((A⁻¹ : Rˣ) : R) ^ 4 * (sym2 (a : R) (b : R) (c : R) - Y)
   let mu : R := canonicalMu (a : R) (b : R) (c : R)
   (w : R) = ((A⁻¹ : Rˣ) : R) ^ 3 ∧ mu = ((A⁻¹ : Rˣ) : R) * Z ∧
     (IsSelfConsistent a b c w mu delta ↔
       Z * delta = (((A⁻¹ : Rˣ) : R) ^ 8 - 1) -
         ((A⁻¹ : Rˣ) : R) ^ 2 * (((A⁻¹ : Rˣ) : R) ^ 4 - 1) * Y + (A : R) ^ 2 * Z) := by
 intro A w Y Z mu;have hp:((a*b*c:Rˣ):R)*(A:R)=1:=(a*b*c).mul_inv
 have hmu:mu=((A⁻¹:Rˣ):R)*Z:=by
   simp only[mu,Z,Y,A,inv_inv,canonicalMu,xR] at hp ⊢
   linear_combination ((a:R)*b*c)^4*sym1 (a:R) (b:R) (c:R)*hp
 have d:cubicPoly (a:R) (b:R) (c:R) (w:R)=((a*b*c:Rˣ):R)*
    ((((A⁻¹:Rˣ):R)^8-1)-((A⁻¹:Rˣ):R)^2*(((A⁻¹:Rˣ):R)^4-1)*Y+(A:R)^2*Z):=by
   simp only[cubicPoly,w,Z,Y,A,inv_inv,sym1,sym2,x6,xR] at hp ⊢
   set p:R:=(a:R)*b*c;set q:R:=(A:R)
   linear_combination (((a:R)+b+c)*(p^6+p^3*q*(p*q+1))-((a:R)*b+b*c+c*a)*p^3*(p*q+1))*hp
 exact⟨by simp[w,A],hmu,
   fun ⟨_,_,h⟩=>z8 (a*b*c) (by simpa[A,hmu,QT,d] using h),
   fun h=>⟨rfl,rfl,by simp only[hmu,A,inv_inv,QT,h,d]⟩⟩
/-- The spin-`3/2` quantum `U_q(sl_2)` quartic `R`-matrix parameters satisfy `IsSelfConsistent`. -/
theorem spinThreeHalf_selfConsistent {R : Type*} [CommRing R] (v : Rˣ) :
   let a : Rˣ := v ^ 9; let b : Rˣ := -(v⁻¹ ^ 3); let c : Rˣ := v⁻¹ ^ 11; let w : Rˣ := -(v⁻¹ ^ 15)
   let mu : R := canonicalMu (a : R) (b : R) (c : R)
   let delta : R := -((v : R) ^ 6 + (v : R) ^ 2 + ((v⁻¹ : Rˣ) : R) ^ 2 + ((v⁻¹ : Rˣ) : R) ^ 6)
   IsSelfConsistent a b c w mu delta := by
 intro a b c w;set x:R:=(v:R);set y:R:=((v⁻¹:Rˣ):R)
 have p:∀ m k:ℕ,x^(m+k)*y^k=x^m:=fun m k=>by
   rw[pow_add,QT,←mul_pow,v.mul_inv,one_pow,xp]
 have h1:x^9* -y^3*y^11= -y^5:=by
   trans -(x^(0+9)*y^9*y^5);· ring1
   · simp only[p,pow_zero,xq]
 refine⟨xS (by simp only[a,b,c,w,xR,uC,x6,x,y,h1];ring1),rfl,z8 (v^45) ?_⟩
 simp only[a,b,c,w,canonicalMu,cubicPoly,sym1,sym2,uC,x6,x,y,h1]
 have h2:x^19*(-y^5*(x^9* -y^3+ -y^3*y^11+y^11*x^9) -
    (x^9+ -y^3+y^11))= -x^28+x^20+x^16-x^12-x^8+1:=by
   trans x^(20+8)*y^8+x^(0+19)*y^19-x^(12+16)*y^16-x^28+x^(16+3)*y^3-x^(8+11)*y^11;· ring1
   · simp only[p,pow_zero];ring1
 have d:x^6* -(x^6+x^2+y^2+y^6)= -(x^12+x^8+x^4+1):=by
   trans -(x^12+x^8+x^(4+2)*y^2+x^(0+6)*y^6);· ring1
   · simp only[p,pow_zero]
 trans x^(0+20)*y^20*(x^19*(-y^5*(x^9* -y^3+ -y^3*y^11+
   y^11*x^9)-(x^9+ -y^3+y^11)))*(x^6* -(x^6+x^2+y^2+y^6))
 · ring1
 · rw[h2,d];symm
   trans -(x^(0+45)*y^45+x^(4+41)*y^41-x^(12+33)*y^33-x^(16+29)*
    y^29+x^(24+30)*y^30+x^(28+26)*y^26-x^(36+18)*y^18 -
    x^(40+14)*y^14);· ring1
   · simp only[p,pow_zero];ring1

namespace QuarticTangleAlgebra
section Basic
open Module (finrank Basis Finite)
open RingQuot (mkAlgHom liftAlgHom)
open MulOpposite (op unop)
open Complex (exp ofReal)
open List (ofFn finRange)
variable {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu delta : R}
/-- Positive braid crossing generator `σ_i` in `T_n`. -/
def σ (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) (i : Fin (n - 1)) :
  QuarticTangleAlgebra R n a b c w mu delta := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.σ i))
/-- Inverse braid crossing generator `σ_i⁻¹` in `T_n`. -/
def σInv (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) (i : Fin (n - 1)) :
  QuarticTangleAlgebra R n a b c w mu delta := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.σInv i))
/-- Temperley-Lieb cup-cap generator `τ_i` in `T_n`. -/
def τ (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) (i : Fin (n - 1)) :
  QuarticTangleAlgebra R n a b c w mu delta := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.τ i))
private lemma Z3 {x y : xN R (TangleGen n)} (h : VG R n a b c w mu delta x y) :
 mkAlgHom R (VG R n a b c w mu delta) x=mkAlgHom R (VG R n a b c w mu delta) y:=xW R h
private lemma zl (i : Fin (n - 1)) : σ R n a b c w mu delta i*σInv R n a b c w mu delta i=1 := by
 simpa[σ,σInv,xl] using Z3 ⟨VC ⟨i,VC ⟨rfl,rfl⟩⟩⟩
private lemma zn (i : Fin (n - 1)) : σInv R n a b c w mu delta i*σ R n a b c w mu delta i=1 := by
 simpa[σ,σInv,xl] using Z3 ⟨VC ⟨i,VD (VC ⟨rfl,rfl⟩)⟩⟩
private lemma Yc (i : Fin (n - 1)) (x : VH R n a b c w mu delta) :
 σInv R n a b c w mu delta i*(σ R n a b c w mu delta i*x)=x:=by
 rw[←QT,zn,xq]
private lemma braid_comm {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1) :
 σ R n a b c w mu delta i*σ R n a b c w mu delta j=
 σ R n a b c w mu delta j*σ R n a b c w mu delta i:=by
 simpa[σ,xl] using Z3 ⟨VD ⟨_,_,VC ⟨h,VC ⟨rfl,rfl⟩⟩⟩⟩
private lemma braid_rel {i j : Fin (n - 1)} (h : AdjIdx i j) :
 σ R n a b c w mu delta i*σ R n a b c w mu delta j*σ R n a b c w mu delta i=
 σ R n a b c w mu delta j*σ R n a b c w mu delta i*σ R n a b c w mu delta j:=by
 rcases h with h|h<;>[skip;symm]<;>simpa[σ,xl] using Z3 ⟨VD ⟨_,_,VD (VC ⟨h,rfl,rfl⟩)⟩⟩
private lemma yX (i : Fin (n - 1)) :
 τ R n a b c w mu delta i*τ R n a b c w mu delta i=delta•τ R n a b c w mu delta i:=by
 simpa[τ,xl,XO] using Z3 ⟨VC ⟨i,VD (VD (VC ⟨rfl,rfl⟩))⟩⟩
private lemma zW {i j : Fin (n - 1)} (h : FarIdx i j) :
 τ R n a b c w mu delta i*τ R n a b c w mu delta j=
 τ R n a b c w mu delta j*τ R n a b c w mu delta i:=by
 rcases h with h|h<;>[skip;symm]<;>simpa[τ,xl] using Z3 ⟨VD ⟨_,_,VC ⟨h,VD ⟨rfl,rfl⟩⟩⟩⟩
private lemma Z9 {i j : Fin (n - 1)} (h : AdjIdx i j) :
 τ R n a b c w mu delta i*τ R n a b c w mu delta j*τ R n a b c w mu delta i=
 τ R n a b c w mu delta i:=by
 simpa[τ,xl] using Z3 ⟨VD ⟨_,_,VD (VD (VD ⟨h,VC ⟨rfl,rfl⟩⟩))⟩⟩
private lemma zN {i j : Fin (n - 1)} (h : FarIdx i j) :
 σ R n a b c w mu delta i*τ R n a b c w mu delta j=
 τ R n a b c w mu delta j*σ R n a b c w mu delta i:=by
 simpa[σ,τ,xl] using Z3 ⟨VD ⟨_,_,VD (VD (VC ⟨h,rfl,rfl⟩))⟩⟩
private lemma Zi (i : Fin (n - 1)) :
 σ R n a b c w mu delta i*τ R n a b c w mu delta i=(w:R)•τ R n a b c w mu delta i:=by
 simpa[σ,τ,xl,XO] using Z3 ⟨VC ⟨i,VD (VD (VD (VC ⟨rfl,rfl⟩)))⟩⟩
private lemma Zb (i : Fin (n - 1)) :
 τ R n a b c w mu delta i*σ R n a b c w mu delta i=(w:R)•τ R n a b c w mu delta i:=by
 simpa[σ,τ,xl,XO] using Z3 ⟨VC ⟨i,VD (VD (VD (VD (VC ⟨rfl,rfl⟩))))⟩⟩
private lemma yl (i : Fin (n - 1)) : σInv R n a b c w mu delta i*τ R n a b c w mu delta i=
 ((w⁻¹:Rˣ):R)•τ R n a b c w mu delta i:=by
 nth_rw 1 [←vF R (_*_),←w.inv_mul,←vK,←QV,←Zi,Yc]
private lemma ZD (i : Fin (n - 1)) : τ R n a b c w mu delta i*σInv R n a b c w mu delta i=
 ((w⁻¹:Rˣ):R)•τ R n a b c w mu delta i:=by
 nth_rw 1 [←vF R (_*_),←w.inv_mul,←vK,←QW,←Zb,QT,zl,xp]
private lemma yy {i j : Fin (n - 1)} (h : AdjIdx i j) :
 τ R n a b c w mu delta i*σ R n a b c w mu delta j*τ R n a b c w mu delta i=
 ((w⁻¹:Rˣ):R)•τ R n a b c w mu delta i:=by
 simpa[σ,τ,xl,XO] using Z3 ⟨VD ⟨_,_,VD (VD (VD ⟨h,VD (VC ⟨rfl,rfl⟩)⟩))⟩⟩
private lemma Z8 {i j : Fin (n - 1)} (h : AdjIdx i j) :
 τ R n a b c w mu delta i*σInv R n a b c w mu delta j*τ R n a b c w mu delta i=
 (w:R)•τ R n a b c w mu delta i:=by
 simpa[σInv,τ,xl,XO] using Z3 ⟨VD ⟨_,_,VD (VD (VD ⟨h,VD (VD (VC ⟨rfl,rfl⟩))⟩))⟩⟩
private lemma ZV {i j : Fin (n - 1)} (h : AdjIdx i j) :
 τ R n a b c w mu delta i*τ R n a b c w mu delta j*σ R n a b c w mu delta i=
 τ R n a b c w mu delta i*σInv R n a b c w mu delta j:=by
 simpa[σ,σInv,τ,xl] using Z3 ⟨VD ⟨_,_,VD (VD (VD ⟨h,VD (VD (VD (VC ⟨rfl,rfl⟩)))⟩))⟩⟩
private lemma zY {i j : Fin (n - 1)} (h : AdjIdx i j) :
 τ R n a b c w mu delta i*τ R n a b c w mu delta j*σInv R n a b c w mu delta i=
 τ R n a b c w mu delta i*σ R n a b c w mu delta j:=by
 simpa[σ,σInv,τ,xl] using Z3 ⟨VD ⟨_,_,VD (VD (VD ⟨h,VD (VD (VD (VD (VC ⟨rfl,rfl⟩))))⟩))⟩⟩
private lemma Yp {i j : Fin (n - 1)} (h : AdjIdx i j) :
 σ R n a b c w mu delta i*τ R n a b c w mu delta j*τ R n a b c w mu delta i=
 σInv R n a b c w mu delta j*τ R n a b c w mu delta i:=by
 simpa[σ,σInv,τ,xl] using Z3 ⟨VD ⟨_,_,VD (VD (VD ⟨h,VD (VD (VD (VD (VD (VC ⟨rfl,rfl⟩)))))⟩))⟩⟩
private lemma ZO {i j : Fin (n - 1)} (h : AdjIdx i j) :
 σInv R n a b c w mu delta i*τ R n a b c w mu delta j*τ R n a b c w mu delta i=
 σ R n a b c w mu delta j*τ R n a b c w mu delta i:=by
 simpa[σ,σInv,τ,xl] using Z3 ⟨VD ⟨_,_,VD (VD (VD ⟨h,VD (VD (VD (VD (VD (VD (VC ⟨rfl,
  rfl⟩))))))⟩))⟩⟩
private lemma YI {i j : Fin (n - 1)} (h : AdjIdx i j) :
 σ R n a b c w mu delta i*σ R n a b c w mu delta j*τ R n a b c w mu delta i=
 τ R n a b c w mu delta j*σ R n a b c w mu delta i*σ R n a b c w mu delta j:=by
 simpa[σ,τ,xl] using Z3 ⟨VD ⟨_,_,VD (VD (VD ⟨h,VD (VD (VD (VD (VD (VD (VD (VC ⟨rfl,
  rfl⟩)))))))⟩))⟩⟩
private lemma Zh {i j : Fin (n - 1)} (h : AdjIdx i j) :
 σInv R n a b c w mu delta i*σInv R n a b c w mu delta j*τ R n a b c w mu delta i=
 τ R n a b c w mu delta j*σInv R n a b c w mu delta i*σInv R n a b c w mu delta j:=by
 simpa[σInv,τ,xl] using Z3 ⟨VD ⟨_,_,VD (VD (VD ⟨h,VD (VD (VD (VD (VD (VD (VD (VD (⟨rfl,
  rfl⟩))))))))⟩))⟩⟩
private lemma zP (i : Fin (n - 1)) : (σ R n a b c w mu delta i-algebraMap R _ (a : R))*
 (σ R n a b c w mu delta i-algebraMap R _ (b:R))*
 (σ R n a b c w mu delta i-algebraMap R _ (c:R))=mu•τ R n a b c w mu delta i:=by
 simpa[σ,τ,xl,xn,XO] using Z3 ⟨VC ⟨i,VD (VD (VD (VD (VD (⟨rfl,rfl⟩)))))⟩⟩
private lemma qt {i j : Fin (n - 1)} (h : AdjIdx i j) :
 τ R n a b c w mu delta i*σ R n a b c w mu delta j*σ R n a b c w mu delta i=
 τ R n a b c w mu delta i*τ R n a b c w mu delta j:=by
 rw[←zY h,QT,zn,xp]
private lemma qe (i : Fin (n - 1)) : σ R n a b c w mu delta i*σ R n a b c w mu delta i=
 sym1 (a:R) (b:R) (c:R)•σ R n a b c w mu delta i - algebraMap R _ (sym2 (a:R) (b:R) (c:R))+
 ((a*b*c:Rˣ):R)•σInv R n a b c w mu delta i+ (mu*((w⁻¹:Rˣ):R))•τ R n a b c w mu delta i:=by
 have hc:=xw (· *σInv R n a b c w mu delta i)
  (zP (R:=R) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta) i)
 rw[q_a] at hc;simp only[sub_mul,xj,QW,QU,xq,QT,zl,xp,ZD,vK,←xR] at hc ⊢;rw[←sub_eq_zero,←hc];abel
private lemma q_S (i : Fin (n - 1)) : ∃ r0 r1 r2 r3 : R,
 σInv R n a b c w mu delta i*σInv R n a b c w mu delta i=
 r1•σ R n a b c w mu delta i-r0•1+r2•σInv R n a b c w mu delta i+ r3•τ R n a b c w mu delta i:=by
 have h1:=xw (fun x=>((a*b*c)⁻¹:Rˣ).1•x*σInv R n a b c w mu delta i)
  (qe (R:=R) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta) i)
 simp only[QU,vH,smul_sub,xj,sub_mul,QW,
  xq,QT,zl,xp,ZD,vK,←xR,inv_mul_cancel,Units.val_one,vF] at h1
 let q:=((a*(b*c))⁻¹:Rˣ).1
 refine⟨q*sym1 (a:R) (b:R) (c:R),q,q*sym2 (a:R) (b:R) (c:R),-(q*(mu*(w⁻¹*w⁻¹:Rˣ).1)),?_⟩
 rw[←sub_eq_zero,←sub_eq_zero.mpr h1.symm,neg_smul _ (τ ..)];abel
private lemma lift_rel {A : Type*} [Ring A] [Algebra R A] (s si t : Fin (n - 1) → A)
 (h1 : ∀ i, s i * si i = 1) (h2 : ∀ i, si i * s i = 1)
 (H : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → s i * s j = s j * s i)
 (G : ∀ {i j : Fin (n - 1)}, j.1 = i.1 + 1 → s i * s j * s i = s j * s i * s j)
 (F : ∀ i, t i * t i = delta • t i)
 (E : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → t i * t j = t j * t i)
 (z : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * t j * t i = t i)
 (v : ∀ {i j : Fin (n - 1)}, FarIdx i j → s i * t j = t j * s i)
 (u : ∀ i, s i * t i = (w : R) • t i) (r : ∀ i, t i * s i = (w : R) • t i)
 (q : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * s j * t i = ((w⁻¹ : Rˣ) : R) • t i)
 (p : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * si j * t i = (w : R) • t i)
 (o : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * t j * s i = t i * si j)
 (m : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * t j * si i = t i * s j)
 (l : ∀ {i j : Fin (n - 1)}, AdjIdx i j → s i * t j * t i = si j * t i)
 (k : ∀ {i j : Fin (n - 1)}, AdjIdx i j → si i * t j * t i = s j * t i)
 (f : ∀ {i j : Fin (n - 1)}, AdjIdx i j → s i * s j * t i = t j * s i * s j)
 (e : ∀ {i j : Fin (n - 1)}, AdjIdx i j → si i * si j * t i = t j * si i * si j)
 (d : ∀ i, (s i - algebraMap R A (a : R)) * (s i - algebraMap R A (b : R)) *
 (s i - algebraMap R A (c : R)) = mu • t i)
 ⦃x y : xN R (TangleGen n)⦄ (hr : VG R n a b c w mu delta x y) :
 mF R (fun g:TangleGen n=> match g with | .σ i=>s i | .σInv i=>si i | .τ i=>t i) x=
 mF R (fun g:TangleGen n=> match g with | .σ i=>s i | .σInv i=>si i | .τ i=>t i) y:=by
 rcases hr with ⟨⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ |
   ⟨i,j,⟨h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨h,rfl,rfl⟩|⟨h,rfl,rfl⟩ |
     ⟨h,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ |
       ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩⟩⟩<;>
   simp only[xl,xn,vN,xe,Va,← XO,V8]
 exacts[h1 i,h2 i,F i,u i,r i,d i,H h,E h,G h,v h,z h,q h,p h,o h,m h,l h,k h,f h,e h]
private def lift {A : Type*} [Ring A] [Algebra R A] (s si t : Fin (n - 1) → A)
 (q : ∀ i, s i * si i = 1) (r : ∀ i, si i * s i = 1)
 (k : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → s i * s j = s j * s i)
 (u : ∀ {i j : Fin (n - 1)}, j.1 = i.1 + 1 → s i * s j * s i = s j * s i * s j)
 (y : ∀ i, t i * t i = delta • t i)
 (e : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → t i * t j = t j * t i)
 (o : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * t j * t i = t i)
 (d : ∀ {i j : Fin (n - 1)}, FarIdx i j → s i * t j = t j * s i)
 (G : ∀ i, s i * t i = (w : R) • t i) (F : ∀ i, t i * s i = (w : R) • t i)
 (x : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * s j * t i = ((w⁻¹ : Rˣ) : R) • t i)
 (m : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * si j * t i = (w : R) • t i)
 (v : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * t j * s i = t i * si j)
 (l : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * t j * si i = t i * s j)
 (z : ∀ {i j : Fin (n - 1)}, AdjIdx i j → s i * t j * t i = si j * t i)
 (p : ∀ {i j : Fin (n - 1)}, AdjIdx i j → si i * t j * t i = s j * t i)
 (E : ∀ {i j : Fin (n - 1)}, AdjIdx i j → s i * s j * t i = t j * s i * s j)
 (h : ∀ {i j : Fin (n - 1)}, AdjIdx i j → si i * si j * t i = t j * si i * si j)
 (f : ∀ i, (s i - algebraMap R A (a : R)) * (s i - algebraMap R A (b : R)) *
 (s i - algebraMap R A (c : R)) = mu • t i) : VH R n a b c w mu delta →ₐ[R] A:=
 liftAlgHom R ⟨mF R (fun g:TangleGen n=>
  match g with | .σ i=>s i | .σInv i=>si i | .τ i=>t i),lift_rel s si t q r k u y e o d G F x
   m v l z p E h f⟩
private lemma yo {A : Type*} [Ring A] [Algebra R A] (s si t : Fin (n - 1) → A)
 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 (i : Fin (n - 1)) :
 lift (R:=R) (n:=n) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta)
 s si t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
 (σ R n a b c w mu delta i)=s i:=by rw[lift,σ,xV,xe]
private lemma Zj {A : Type*} [Ring A] [Algebra R A] (s si t : Fin (n - 1) → A)
 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 (i : Fin (n - 1)) :
 lift (R:=R) (n:=n) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta)
 s si t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
 (σInv R n a b c w mu delta i)=si i:=by rw[lift,σInv,xV,xe]
private lemma yE {A : Type*} [Ring A] [Algebra R A] (s si t : Fin (n - 1) → A)
 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 (i : Fin (n - 1)) :
 lift (R:=R) (n:=n) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta)
 s si t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
 (τ R n a b c w mu delta i)=t i:=by rw[lift,τ,xV,xe]
private lemma qc (i : Fin (n - 1)) : (σ R n a b c w mu delta i-algebraMap R _ (c : R))*
 ((σ R n a b c w mu delta i-algebraMap R _ (b:R))* (σ R n a b c w mu delta i-algebraMap R _ (a:R)))=
 mu•τ R n a b c w mu delta i:=by
 rw[←QT,q_a,←zP i,q_a]
 simp only[sym1,sym2,show (c:R)+b+a=a+b+c by ring1,show (c:R)*b+b*a+a*c=a*b+b*c+c*a by ring1,
   show (c:R)*b*a=a*b*c by ring1]
open MulOpposite in
private def rev : VH R n a b c w mu delta →ₐ[R] (VH R n a b c w mu delta)ᵐᵒᵖ:=
 let u {x y:(VH R n a b c w mu delta)ᵐᵒᵖ}:= @unop_injective _ x y
 let m {x y z:VH R n a b c w mu delta}:=(QT x y z).symm
 lift (fun i=>op (σ R n a b c w mu delta i)) (fun i=>op (σInv R n a b c w mu delta i))
  (fun i=>op (τ R n a b c w mu delta i)) (fun i=>u (zn i)) (fun i=>u (zl i))
  (fun h=>u (braid_comm h).symm) (fun h=>u (m.trans ((braid_rel (VC h)).trans m.symm)))
  (fun i=>u (yX i)) (fun h=>u (zW (VC h)).symm) (fun h=>u (m.trans (Z9 h)))
  (fun h=>u (zN h).symm) (fun i=>u (Zb i)) (fun i=>u (Zi i))
  (fun h=>u (m.trans (yy h))) (fun h=>u (m.trans (Z8 h)))
  (fun h=>u (m.trans (Yp h))) (fun h=>u (m.trans (ZO h)))
  (fun h=>u (m.trans (ZV h))) (fun h=>u (m.trans (zY h)))
  (fun h=>u (m.trans ((YI h.symm).symm.trans m.symm)))
  (fun h=>u (m.trans ((Zh h.symm).symm.trans m.symm))) (fun i=>u (qc i))
private def z7 (x : VH R n a b c w mu delta) : VH R n a b c w mu delta:=unop (rev x)
/-- Word-reversal linear involution of `T_n(R)` fixing every generator `σ_i, σ_i⁻¹, τ_i`. -/
noncomputable def revElem (x : QuarticTangleAlgebra R n a b c w mu delta) :
    QuarticTangleAlgebra R n a b c w mu delta :=
  MulOpposite.unop (liftLinear (QuarticTangleRel R n a b c w mu delta)
    (FreeAlgebra.lift R fun
     | .σ i => MulOpposite.op (σ R n a b c w mu delta i)
     | .σInv i => MulOpposite.op (σInv R n a b c w mu delta i)
     | .τ i => MulOpposite.op (τ R n a b c w mu delta i)) x)
private lemma Zv (x : VH R n a b c w mu delta) : revElem x=z7 x := by
 have hr:∀ ⦃u v⦄,VG R n a b c w mu delta u v →
   (mF R fun
    | TangleGen.σ i=>op (σ R n a b c w mu delta i)
    | .σInv i=>op (σInv R n a b c w mu delta i)
    | .τ i=>op (τ R n a b c w mu delta i)) u=
   (mF R fun
    | TangleGen.σ i=>op (σ R n a b c w mu delta i)
    | .σInv i=>op (σInv R n a b c w mu delta i)
    | .τ i=>op (τ R n a b c w mu delta i)) v:=by
  intro u v h;have e:=xW R h
  have d:=xw (rev (R:=R) (n:=n) (a:=a) (b:=b) (c:=c) (w:=w)
   (mu:=mu) (delta:=delta)) e
  simpa only[rev,lift,xV] using d
 dsimp only[revElem,liftLinear]
 split_ifs with h';· rfl
 exact (h' hr).elim
private lemma zH : z7 (1 : VH R n a b c w mu delta) = 1 := by
 simp[z7]
private lemma Z4 : z7 (0 : VH R n a b c w mu delta) = 0 := by
 simp[z7]
private lemma zg (x y : VH R n a b c w mu delta) : z7 (x*y)=z7 y*z7 x := by simp[z7]
private lemma zU (x y : VH R n a b c w mu delta) : z7 (x+y)=z7 x+z7 y := by simp[z7]
private lemma zT (r : R) (x : VH R n a b c w mu delta) : z7 (r•x)=r•z7 x := by simp[z7]
private lemma Zw (i : Fin (n - 1)) :
 z7 (σ R n a b c w mu delta i)=σ R n a b c w mu delta i:=by rw[z7,rev,yo,MulOpposite.unop_op]
private lemma zS (i : Fin (n - 1)) :
 z7 (σInv R n a b c w mu delta i)=σInv R n a b c w mu delta i:=by rw[z7,rev,Zj,MulOpposite.unop_op]
private lemma zE (i : Fin (n - 1)) :
 z7 (τ R n a b c w mu delta i)=τ R n a b c w mu delta i:=by rw[z7,rev,yE,MulOpposite.unop_op]
private lemma zI (M : Submodule R (VH R n a b c w mu delta))
 (h1 : (1 : VH R n a b c w mu delta) ∈ M) (hσ : ∀ i x, x ∈ M → σ R n a b c w mu delta i * x ∈ M)
 (hσi : ∀ i x, x ∈ M → σInv R n a b c w mu delta i * x ∈ M)
 (hτ : ∀ i x, x ∈ M → τ R n a b c w mu delta i * x ∈ M) : M = ⊤ :=
 q_k M h1 fun | .σ i=>hσ i | .σInv i=>hσi i | .τ i=>hτ i
private lemma q_l {M : Type*} (f g : VH R n a b c w mu delta → M)
 (ha : ∀ u v, f u = g u → f v = g v → f (u + v) = g (u + v)) (d : f 0 = g 0)
 (hs : ∀ (r : R) u, f u = g u → f (r • u) = g (r • u)) (h1 : f 1 = g 1)
 (hσ : ∀ i u, f u = g u → f (σ R n a b c w mu delta i * u) = g (σ R n a b c w mu delta i * u))
 (hi : ∀ i u, f u = g u → f (σInv R n a b c w mu delta i * u) = g (σInv R n a b c w mu delta i * u))
 (hτ : ∀ i u, f u = g u → f (τ R n a b c w mu delta i * u) = g (τ R n a b c w mu delta i * u))
 (x : VH R n a b c w mu delta) : f x = g x :=
 let N:Submodule R (VH R n a b c w mu delta):=
  { carrier:={z | f z=g z},zero_mem':=d,add_mem':=fun {u v}=>ha u v
    smul_mem':=fun r {u}=>hs r u}
 show x∈N from zI N h1 hσ hi hτ▸Submodule.mem_top
private lemma Z7 (x : VH R n a b c w mu delta) : z7 (z7 x)=x :=
 q_l (fun z => z7 (z7 z)) id (fun _ _ p q => by simp[zU,p,q])
   (by simp[Z4]) (fun _ _ p=>by simp[zT,p]) (by simp[zH])
   (fun _ _ p=>by simp[zg,Zw,p])
   (fun _ _ p=>by simp[zg,zS,p])
   (fun _ _ p=>by simp[zg,zE,p]) x
private lemma Yr (M : Submodule R (VH R n a b c w mu delta))
 (h1 : (1 : VH R n a b c w mu delta) ∈ M) (hσ : ∀ i x, x ∈ M → x * σ R n a b c w mu delta i ∈ M)
 (hσi : ∀ i x, x ∈ M → x * σInv R n a b c w mu delta i ∈ M)
 (hτ : ∀ i x, x ∈ M → x * τ R n a b c w mu delta i ∈ M) : M = ⊤ :=
 let d:VH R n a b c w mu delta →ₗ[R] _:=⟨⟨z7,zU⟩,zT⟩
 have h : M.comap d = ⊤ := zI _ (by simpa[d,zH] using h1)
   (fun i _ p=>by simpa[d,zg,Zw] using hσ i _ p)
   (fun i _ p=>by simpa[d,zg,zS] using hσi i _ p)
   (fun i _ p=>by simpa[d,zg,zE] using hτ i _ p)
 eq_top_iff.mpr fun x _=>by
   simpa[d,Z7] using (show z7 x∈M.comap d from h▸trivial)
private def Zg {m : ℕ} (i : Fin (m - 1)) : Fin (m + 1 - 1) := ⟨i.1 + 1, Nat.succ_lt_of_lt_pred i.2⟩
private lemma zO {m : ℕ} {i j : Fin (m - 1)} (h : AdjIdx i j) :
 AdjIdx (Zg i) (Zg j):=h.imp (xw (· +1)) (xw (· +1))
private def shift {m : ℕ} : VH R m a b c w mu delta →ₐ[R] VH R (m+1) a b c w mu delta:=
 lift (fun i=>σ R (m+1) a b c w mu delta (Zg i))
  (fun i=>σInv R (m+1) a b c w mu delta (Zg i))
  (fun i=>τ R (m+1) a b c w mu delta (Zg i))
  (fun _=>zl _) (fun _=>zn _) (fun h=>braid_comm (Nat.succ_le_succ h))
  (fun h=>braid_rel (VC (xw (· +1) h))) (fun _=>yX _)
  (fun h=>zW (VC (Nat.succ_le_succ h))) (fun h=>Z9 (zO h))
  (fun h=>zN (h.imp Nat.succ_le_succ Nat.succ_le_succ))
  (fun _=>Zi _) (fun _=>Zb _)
  (fun h=>yy (zO h)) (fun h=>Z8 (zO h))
  (fun h=>ZV (zO h)) (fun h=>zY (zO h))
  (fun h=>Yp (zO h)) (fun h=>ZO (zO h))
  (fun h=>YI (zO h)) (fun h=>Zh (zO h))
  (fun _=>zP _)
private lemma yG (i : Fin (n - 1)) :
 shift (σ R n a b c w mu delta i)=σ R (n+1) a b c w mu delta (Zg i):=by rw[shift,yo]
private lemma ZI (i : Fin (n - 1)) :
 shift (σInv R n a b c w mu delta i)=σInv R (n+1) a b c w mu delta (Zg i):=by
 rw[shift,Zj]
private lemma Y2 (i : Fin (n - 1)) :
 shift (τ R n a b c w mu delta i)=τ R (n+1) a b c w mu delta (Zg i):=by rw[shift,yE]
private lemma algHom_ext {A : Type*} [Ring A] [Algebra R A] {f g : VH R n a b c w mu delta →ₐ[R] A}
 (hσ : ∀ i, f (σ R n a b c w mu delta i) = g (σ R n a b c w mu delta i))
 (hσi : ∀ i, f (σInv R n a b c w mu delta i) = g (σInv R n a b c w mu delta i))
 (hτ : ∀ i, f (τ R n a b c w mu delta i) = g (τ R n a b c w mu delta i)) : f = g := by
 apply RingQuot.ringQuot_ext';apply FreeAlgebra.hom_ext;funext x
 cases x with|σ i=>exact hσ i|σInv i=>exact hσi i|τ i=>exact hτ i
open Units (map) in
private def baseChangeFree {S : Type*} [CommRing S] (f : R →+* S) : xN R (TangleGen n) →+*
 VH S n (map f a) (map f b) (map f c) (map f w) (f mu) (f delta):=
 let a':=map f a;let b':=map f b;let c':=map f c;let w':=map f w
 let _:Algebra R (VH S n a' b' c' w' (f mu) (f delta)):=Algebra.compHom _ f
 (mF R (fun g : TangleGen n => match g with
 | .σ i=>σ S n a' b' c' w' (f mu) (f delta) i
 | .σInv i=>σInv S n a' b' c' w' (f mu) (f delta) i
 | .τ i=>τ S n a' b' c' w' (f mu) (f delta) i)).toRingHom
open Units (map) in
private def baseChange {S : Type*} [CommRing S] (f : R →+* S) : VH R n a b c w mu delta →+* VH S n
 (map f a) (map f b) (map f c) (map f w) (f mu) (f delta):=
 let a':=map f a;let b':=map f b;let c':=map f c;let w':=map f w
 let T:=VH S n a' b' c' w' (f mu) (f delta)
 let _:Algebra R T:=Algebra.compHom T f
 let d (r:R) (x:T):f r•x=r•x:=(XO (f r) x).trans
  (XO r x).symm
 (lift (σ S n a' b' c' w' (f mu) (f delta)) (σInv S n a' b' c' w' (f mu) (f delta))
  (τ S n a' b' c' w' (f mu) (f delta)) zl zn (fun h=>braid_comm h)
  (fun h=>braid_rel (VC h)) (fun i=>(yX i).trans (d _ _))
  (fun h=>zW (VC h)) (fun h=>Z9 h) (fun h=>zN h)
  (fun i=>(Zi i).trans (d _ _)) (fun i=>(Zb i).trans (d _ _))
  (fun h=>(yy h).trans (d _ _)) (fun h=>(Z8 h).trans (d _ _))
  (fun h=>ZV h) (fun h=>zY h) (fun h=>Yp h) (fun h=>ZO h)
  (fun h=>YI h) (fun h=>Zh h) (fun i=>(zP i).trans (d _ _))).toRingHom
open Units (map) in
private lemma baseChange_algebraMap {S : Type*} [CommRing S] (f : R →+* S) (r : R) :
 baseChange (n:=n) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta) f
 (algebraMap R _ r)=algebraMap S _ (f r):=
 let _:Algebra R (VH S n (map f a) (map f b) (map f c)
  (map f w) (f mu) (f delta)):=Algebra.compHom _ f
 Va _ r
private lemma baseChange_smul {S : Type*} [CommRing S] (f : R →+* S) (r : R)
 (x : VH R n a b c w mu delta) : baseChange f (r•x)=f r•baseChange f x:=by
 rw[XO,xl,baseChange_algebraMap,←XO]
open Units (map) in
private lemma Z5 {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1)) :
 baseChange (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta) f
 (σ R n a b c w mu delta i)=σ S n _ _ _ _ _ _ i:=by
 let _:Algebra R (VH S n (map f a) (map f b) (map f c)
  (map f w) (f mu) (f delta)):=Algebra.compHom _ f
 exact (xV _ _ _ _).trans (xe _ _)
open Units (map) in
private lemma zR {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1)) :
 baseChange (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta) f
 (σInv R n a b c w mu delta i)=σInv S n _ _ _ _ _ _ i:=by
 let _:Algebra R (VH S n (map f a) (map f b) (map f c)
  (map f w) (f mu) (f delta)):=Algebra.compHom _ f
 exact (xV _ _ _ _).trans (xe _ _)
open Units (map) in
private lemma zV {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1)) :
 baseChange (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta) f
 (τ R n a b c w mu delta i)=τ S n _ _ _ _ _ _ i:=by
 let _:Algebra R (VH S n (map f a) (map f b) (map f c)
  (map f w) (f mu) (f delta)):=Algebra.compHom _ f
 exact (xV _ _ _ _).trans (xe _ _)
private lemma ZW {S : Type*} [CommRing S] (f : R →+* S) (x : VH R n a b c w mu delta) :
 baseChange f (z7 x)=z7 (baseChange f x):=
 q_l (fun z=>baseChange f (z7 z)) (fun z=>z7 (baseChange f z))
  (fun _ _ p q=>by simp[zU,map_add,p,q]) (by simp[Z4])
  (fun _ _ p=>by simp[zT,baseChange_smul,p]) (by simp[zH])
  (fun _ _ p=>by simp[zg,Zw,Z5,map_mul,p])
  (fun _ _ p=>by simp[zg,zS,zR,map_mul,p])
  (fun _ _ p=>by simp[zg,zE,zV,map_mul,p]) x
end Basic
end QuarticTangleAlgebra
/-- Generators of the `n`-strand cubic Hecke algebra `H_{n,3}(R; a, b, c)`. -/
inductive BraidGen (n : ℕ) : Type
 | s : Fin (n - 1) → BraidGen n
 | sInv : Fin (n - 1) → BraidGen n
/-- Generating relation predicate for an `n`-strand cubic Hecke presentation in `A`. -/
def IsCubicHeckeRelPair {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
    (a b c : Rˣ) (s si : Fin (n - 1) → A) (x y : A) : Prop :=
  let sc : R → A := algebraMap R A
  (∃ i, x = s i * si i ∧ y = 1) ∨ (∃ i, x = si i * s i ∧ y = 1) ∨
  (∃ i j : Fin (n - 1), i.1 + 2 ≤ j.1 ∧ x = s i * s j ∧ y = s j * s i) ∨
  (∃ i j : Fin (n - 1), j.1 = i.1 + 1 ∧ x = s i * s j * s i ∧ y = s j * s i * s j) ∨
  (∃ i, x = (s i - sc (a : R)) * (s i - sc (b : R)) * (s i - sc (c : R)) ∧ y = 0)
/-- Defining relations of `H_{n,3}(R; a, b, c) = R[B_n] / ((s_i - a)(s_i - b)(s_i - c))`. -/
inductive CubicHeckeRel (R : Type*) [CommRing R] (n : ℕ) (a b c : Rˣ)
    (x y : FreeAlgebra R (BraidGen n)) : Prop
 | mk : IsCubicHeckeRelPair a b c (fun i => FreeAlgebra.ι R (.s i))
      (fun i => FreeAlgebra.ι R (.sInv i)) x y → CubicHeckeRel R n a b c x y
/-- The `n`-strand cubic Hecke algebra `H_{n,3}(R; a, b, c)`. -/
abbrev CubicHeckeAlgebra (R : Type*) [CommRing R] (n : ℕ) (a b c : Rˣ) : Type _ :=
 RingQuot (CubicHeckeRel R n a b c)
private abbrev VS := @CubicHeckeAlgebra
namespace CubicHeckeAlgebra
variable {R : Type*} [CommRing R] {n : ℕ} {a b c : Rˣ}
/-- Positive braid generator `s_i` of `H_{n,3}`. -/
def s (R : Type*) [CommRing R] (n : ℕ) (a b c : Rˣ) (i : Fin (n - 1)) :
  CubicHeckeAlgebra R n a b c := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.s i))
/-- Inverse braid generator `s_i⁻¹` of `H_{n,3}`. -/
def sInv (R : Type*) [CommRing R] (n : ℕ) (a b c : Rˣ) (i : Fin (n - 1)) :
  CubicHeckeAlgebra R n a b c := RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (.sInv i))
private lemma Y0 {x y : xN R (BraidGen n)} (h : CubicHeckeRel R n a b c x y) :
 RingQuot.mkAlgHom R (CubicHeckeRel R n a b c) x=
 RingQuot.mkAlgHom R (CubicHeckeRel R n a b c) y:=xW R h
private lemma Ze (i : Fin (n - 1)) : s R n a b c i * sInv R n a b c i = 1 := by
 simpa[s,sInv,xl] using Y0 ⟨VC ⟨i,rfl,rfl⟩⟩
private lemma Zs (i : Fin (n - 1)) : sInv R n a b c i * s R n a b c i = 1 := by
 simpa[s,sInv,xl] using Y0 ⟨VD (VC ⟨i,rfl,rfl⟩)⟩
private lemma braid_comm {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1) :
 s R n a b c i*s R n a b c j=s R n a b c j*s R n a b c i:=by
 simpa[s,xl] using Y0 ⟨VD (VD (VC ⟨_,_,h,rfl,rfl⟩))⟩
private lemma braid_rel {i j : Fin (n - 1)} (h : AdjIdx i j) :
 s R n a b c i*s R n a b c j*s R n a b c i= s R n a b c j*s R n a b c i*s R n a b c j:=by
 rcases h with h|h<;>[skip;symm] <;>
   simpa[s,xl] using Y0 ⟨VD (VD (VD (VC ⟨_,_,h,rfl,rfl⟩)))⟩
private lemma cubic (i : Fin (n - 1)) :
 (s R n a b c i-algebraMap R _ (a:R))*(s R n a b c i-algebraMap R _ (b:R))*
 (s R n a b c i-algebraMap R _ (c:R))=0:=by
 simpa[s,xl,xn] using
  Y0 ⟨VD (VD (VD (VD ⟨i,rfl,rfl⟩)))⟩
private lemma lift_rel {A : Type*} [Ring A] [Algebra R A] (d e : Fin (n - 1) → A)
 (h1 : ∀ i, d i * e i = 1) (h2 : ∀ i, e i * d i = 1)
 (l : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → d i * d j = d j * d i)
 (k : ∀ {i j : Fin (n - 1)}, j.1 = i.1 + 1 → d i * d j * d i = d j * d i * d j)
 (f : ∀ i, (d i - algebraMap R A (a : R)) * (d i - algebraMap R A (b : R)) *
 (d i - algebraMap R A (c : R)) = 0) ⦃x y : xN R (BraidGen n)⦄ (hr : CubicHeckeRel R n a b c x y) :
 mF R (fun g : BraidGen n => match g with | .s i => d i | .sInv i => e i) x =
 mF R (fun g:BraidGen n=>match g with | .s i=>d i | .sInv i=>e i) y:=by
 rcases hr with ⟨⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨_,_,h,rfl,rfl⟩|⟨_,_,h,rfl,rfl⟩ |
   ⟨i,rfl,rfl⟩⟩<;>
   simp only[xl,xn,vN,vO,xe,Va]
 exacts[h1 i,h2 i,l h,k h,f i]
private def lift {A : Type*} [Ring A] [Algebra R A] (d e : Fin (n - 1) → A)
 (f : ∀ i, d i * e i = 1) (h : ∀ i, e i * d i = 1)
 (k : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → d i * d j = d j * d i)
 (l : ∀ {i j : Fin (n - 1)}, j.1 = i.1 + 1 → d i * d j * d i = d j * d i * d j)
 (m : ∀ i, (d i - algebraMap R A (a : R)) * (d i - algebraMap R A (b : R)) *
 (d i - algebraMap R A (c : R)) = 0) : VS R n a b c →ₐ[R] A :=
 RingQuot.liftAlgHom R ⟨mF R (fun g:BraidGen n=>
  match g with | .s i=>d i | .sInv i=>e i),lift_rel d e f h k l m⟩
/-- Inverse formula for a root `x` of `(X - a)(X - b)(X - c) = 0` with `a, b, c ∈ Rˣ`. -/
def cubicInvElem {A : Type*} [Ring A] [Algebra R A] (x : A) : A :=
 (((a * b * c)⁻¹ : Rˣ) : R) •
  (x * x - sym1 (a : R) (b : R) (c : R) • x + algebraMap R A (sym2 (a : R) (b : R) (c : R)))
private lemma ZG {A : Type*} [Ring A] [Algebra R A] (x : A)
 (hx : (x - algebraMap R A (a : R)) * (x - algebraMap R A (b : R)) *
 (x - algebraMap R A (c : R)) = 0) : x*cubicInvElem (a:=a) (b:=b) (c:=c) x=1∧
 cubicInvElem (a:=a) (b:=b) (c:=c) x*x=1:=by
 have he:=sub_eq_zero.mp (q_a (a:R) (b:R) (c:R) x▸hx)
 have d:x*cubicInvElem (a:=a) (b:=b) (c:=c) x=1:=by
   simp only[cubicInvElem,QU,QV,xk,mul_sub,xp,← QT];rw[he,QU,vK,←xR,←xR,(a*b*c).inv_mul,vF]
 exact⟨d,by simpa only[cubicInvElem,QW,QV,xj,xk,sub_mul,mul_sub,QU,xq,xp,QT] using d⟩
private def y7 {A : Type*} [Ring A] [Algebra R A] (d : Fin (n - 1) → A)
 (f : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → d i * d j = d j * d i)
 (g : ∀ {i j : Fin (n - 1)}, j.1 = i.1 + 1 → d i * d j * d i = d j * d i * d j)
 (e : ∀ i, (d i - algebraMap R A (a : R)) * (d i - algebraMap R A (b : R)) *
 (d i - algebraMap R A (c : R)) = 0) : VS R n a b c →ₐ[R] A :=
 lift d (fun i=>cubicInvElem (a:=a) (b:=b) (c:=c) (d i))
  (fun i=>(ZG (d i) (e i)).1)
  (fun i=>(ZG (d i) (e i)).2) f g e
private lemma ZL {A : Type*} [Ring A] [Algebra R A] (d : Fin (n - 1) → A) hc hr hcub
 (i : Fin (n - 1)) : y7 (R := R) (n := n) (a := a) (b := b) (c := c) d hc hr hcub
 (s R n a b c i)=d i:=by rw[y7,lift,s,xV,xe]
open Units (map) in
private def baseChangeFree {S : Type*} [CommRing S] (f : R →+* S) : xN R (BraidGen n) →+*
 VS S n (map f a) (map f b) (map f c):=
 let _:Algebra R (VS S n (map f a) (map f b) (map f c)):=Algebra.compHom _ f
 (mF R (fun g : BraidGen n => match g with
 | .s i=>s S n (map f a) (map f b) (map f c) i
 | .sInv i=>sInv S n (map f a) (map f b) (map f c) i)).toRingHom
open Units (map) in
private def baseChange {S : Type*} [CommRing S] (f : R →+* S) : VS R n a b c →+*
 VS S n (map f a) (map f b) (map f c):=
 let a':=map f a;let b':=map f b;let c':=map f c
 let _:Algebra R (VS S n a' b' c'):=Algebra.compHom _ f
 (lift (R:=R) (a:=a) (b:=b) (c:=c) (s S n a' b' c') (sInv S n a' b' c')
  Ze Zs (fun h=>braid_comm h) (fun h=>braid_rel (VC h))
  (cubic (R:=S) (a:=a') (b:=b') (c:=c'))).toRingHom
private lemma Zm {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1)) :
 baseChange (a:=a) (b:=b) (c:=c) f (s R n a b c i)=s S n _ _ _ i:=by
 let _:Algebra R (VS S n (Units.map f a) (Units.map f b) (Units.map f c)):=Algebra.compHom _ f
 exact (xV _ _ _ _).trans (xe _ _)
private lemma Zr {S : Type*} [CommRing S] (f : R →+* S) (i : Fin (n - 1)) :
 baseChange (a:=a) (b:=b) (c:=c) f (sInv R n a b c i)=sInv S n _ _ _ i:=by
 let _:Algebra R (VS S n (Units.map f a) (Units.map f b) (Units.map f c)):=Algebra.compHom _ f
 exact (xV _ _ _ _).trans (xe _ _)
private lemma baseChange_algebraMap {S : Type*} [CommRing S] (f : R →+* S) (r : R) :
 baseChange (n:=n) (a:=a) (b:=b) (c:=c) f (algebraMap R _ r)=algebraMap S _ (f r):=
 let _:Algebra R (VS S n (Units.map f a) (Units.map f b) (Units.map f c)):=Algebra.compHom _ f
 Va _ r
private lemma baseChange_smul {S : Type*} [CommRing S] (f : R →+* S) (r : R)
 (x : VS R n a b c) : baseChange f (r • x) = f r • baseChange f x := by
 rw[XO,xl,baseChange_algebraMap,←XO]
private lemma algHom_ext {A : Type*} [Ring A] [Algebra R A]
 {f g : VS R n a b c →ₐ[R] A} (hs : ∀ i, f (s R n a b c i) = g (s R n a b c i))
 (d : ∀ i, f (sInv R n a b c i) = g (sInv R n a b c i)) : f = g := by
 apply RingQuot.ringQuot_ext';apply FreeAlgebra.hom_ext;funext x
 cases x with|s i=>exact hs i|sInv i=>exact d i
end CubicHeckeAlgebra
open CubicHeckeAlgebra in
private def zK {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu delta : R} :
 VH R n a b c w mu delta →ₐ[R] VS R n a b c:=
 let d (x y:VS R n a b c):0*x*y=0:=(xw (· *y) (Xb x)).trans (Xb y)
 let e (r:R) (x:VS R n a b c):x*0=r•0:=(Xc x).trans (smul_zero r).symm
 QuarticTangleAlgebra.lift (s R n a b c) (sInv R n a b c) (fun _=>0) Ze Zs
  (fun h=>braid_comm h) (fun h=>braid_rel (VC h)) (fun _=>e _ _) (fun _=>rfl)
  (fun _=>Xc _) (fun _=>(Xc _).trans (Xb _).symm) (fun _=>e _ _)
  (fun _=>(Xb _).trans (smul_zero _).symm) (fun _=>e _ _) (fun _=>e _ _)
  (fun _=>(d _ _).trans (Xb _).symm) (fun _=>(d _ _).trans (Xb _).symm)
  (fun _=>(Xc _).trans (Xc _).symm) (fun _=>(Xc _).trans (Xc _).symm)
  (fun _=>(Xc _).trans (d _ _).symm) (fun _=>(Xc _).trans (d _ _).symm)
  (fun i=>(cubic i).trans (smul_zero mu).symm)
private lemma zG {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu delta : R}
 (i : Fin (n - 1)) : zK (QuarticTangleAlgebra.σ R n a b c w mu delta i) =
 CubicHeckeAlgebra.s R n a b c i:=by rw[zK,QuarticTangleAlgebra.yo]
private lemma zv {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu delta : R}
 (i : Fin (n - 1)) : zK (QuarticTangleAlgebra.σInv R n a b c w mu delta i) =
 CubicHeckeAlgebra.sInv R n a b c i:=by rw[zK,QuarticTangleAlgebra.Zj]
private lemma ZX {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu d : R}
 (i : Fin (n - 1)) : zK (QuarticTangleAlgebra.τ R n a b c w mu d i) = 0 := by
 rw[zK,QuarticTangleAlgebra.yE]

/-- Canonical quotient map `T_n(R; a, b, c, w, μ, δ) →ₗ[R] H_{n,3}(R; a, b, c)` killing `τ_i`. -/
noncomputable def toCubicHecke {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu delta : R} :
    QuarticTangleAlgebra R n a b c w mu delta →ₗ[R] CubicHeckeAlgebra R n a b c :=
  liftLinear (QuarticTangleRel R n a b c w mu delta)
    (FreeAlgebra.lift R fun
     | .σ i => CubicHeckeAlgebra.s R n a b c i
     | .σInv i => CubicHeckeAlgebra.sInv R n a b c i
     | .τ _ => 0)
private lemma YV {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu d : R} :
 toCubicHecke (R:=R) (n:=n) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu)
 (delta:=d)=(zK (R:=R) (n:=n) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=d)).toLinearMap:=by
 let φ:=zK (R:=R) (n:=n) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu)
   (delta:=d)
 let g:xN R (TangleGen n) →ₐ[R] VS R n a b c:=
   mF R fun
    | .σ i=>CubicHeckeAlgebra.s R n a b c i
    | .σInv i=>CubicHeckeAlgebra.sInv R n a b c i | .τ _=>0
 have hg:φ.comp (uG R (VG R n a b c w mu d))=g:=
   FreeAlgebra.hom_ext (funext fun x=>by
    cases x<;>simp only[g,Function.comp_apply,AlgHom.comp_apply,xe]
    · exact zG (R:=R) (w:=w) (mu:=mu) (delta:=d) _
    · exact zv (R:=R) (w:=w) (mu:=mu) (delta:=d) _
    · exact ZX _)
 have hr:∀ ⦃u v⦄,VG R n a b c w mu d u v->g u=g v:=fun u v h=>by
   rw[←hg];exact xw φ (xW R h)
 dsimp only[toCubicHecke,liftLinear];split_ifs with h'
 · refine LinearMap.ext fun x=> ?_
   obtain⟨u,rfl⟩:=RingQuot.mkAlgHom_surjective R _ x
   exact (xV _ _ _ _).trans (AlgHom.congr_fun hg.symm u)
 · exact (h' hr).elim
section CubicSpanning
open Module (finrank Basis Finite)
open RingQuot (mkAlgHom liftAlgHom)
open MulOpposite (op unop)
open Complex (exp ofReal)
open List (ofFn finRange)
open Submodule
variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
/-- Element `1, g, g⁻¹` indexed by `Fin 3` (`0 ↦ 1`, `1 ↦ g`, `2 ↦ g⁻¹`). -/
def pow3 (g gi : A) : Fin 3 → A
 | ⟨0, _⟩ => 1 | ⟨1, _⟩ => g | ⟨2, _⟩ => gi
 | ⟨_ + 3, h⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 _) h)
/-- The `8` right coset words in `{g_1, g_2}` giving the `24 = 3 · 8` spanning set for `n = 3`. -/
def braidCoset8 (s1 s1i s2 s2i : A) : Fin 8 → A
 | 0 => 1 | 1 => s2 | 2 => s2i | 3 => s2 * s1
 | 4 => s2 * s1i | 5 => s2i * s1 | 6 => s2i * s1i | 7 => s2i * s1 * s2i
/-- The `24 = 3 · 8` braid basis words for `n = 3` (indexed by `Fin 24`). -/
def braidBasis24 (s1 s1i s2 s2i : A) (k : Fin 24) : A :=
 pow3 s1 s1i ⟨k.1 / 8, Nat.div_lt_of_lt_mul k.2⟩ *
  braidCoset8 s1 s1i s2 s2i ⟨k.1 % 8, Nat.mod_lt k.1 (Nat.succ_pos 7)⟩
/-- Marin's `27` right coset representatives of `H_{3,3}` in `H_{4,3}` (`|G_{25}| / |G_4| = 27`). -/
def braidCoset27 (s1 s1i s2 s2i s3 s3i : A) : Fin 27 → A
 | ⟨0, _⟩ => 1 | ⟨1, _⟩ => s3i * s2 * s1i * s2 * s3i | ⟨2, _⟩ => s3 * s2i * s1 * s2i * s3
 | ⟨3, _⟩ => s3 | ⟨4, _⟩ => s3 * s2 | ⟨5, _⟩ => s3 * s2 * s1 | ⟨6, _⟩ => s3 * s2 * s1i
 | ⟨7, _⟩ => s3 * s2i | ⟨8, _⟩ => s3 * s2i * s1 | ⟨9, _⟩ => s3 * s2i * s1i
 | ⟨10, _⟩ => s3 * s2i * s1 * s2i
 | ⟨11, _⟩ => s3i | ⟨12, _⟩ => s3i * s2 | ⟨13, _⟩ => s3i * s2 * s1 | ⟨14, _⟩ => s3i * s2 * s1i
 | ⟨15, _⟩ => s3i * s2i | ⟨16, _⟩ => s3i * s2i * s1 | ⟨17, _⟩ => s3i * s2i * s1i
 | ⟨18, _⟩ => s3i * s2i * s1 * s2i
 | ⟨19, _⟩ => s3 * s2i * s3 | ⟨20, _⟩ => s3 * s2i * s3 * s1 | ⟨21, _⟩ => s3 * s2i * s3 * s1i
 | ⟨22, _⟩ => s3 * s2i * s3 * s1 * s2 | ⟨23, _⟩ => s3 * s2i * s3 * s1 * s2i
 | ⟨24, _⟩ => s3 * s2i * s3 * s1i * s2 | ⟨25, _⟩ => s3 * s2i * s3 * s1i * s2i
 | ⟨26, _⟩ => s3 * s2i * s3 * s1 * s2i * s1
 | ⟨_ + 27, h⟩ => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 27 _) h)
/-- The `648 = 24 · 27` braid basis words for `n = 4` (indexed by `Fin 648`). -/
def braidBasis648 (s1 s1i s2 s2i s3 s3i : A) (k : Fin 648) : A :=
 braidBasis24 s1 s1i s2 s2i ⟨k.1 / 27, Nat.div_lt_of_lt_mul k.2⟩ *
  braidCoset27 s1 s1i s2 s2i s3 s3i ⟨k.1 % 27, Nat.mod_lt k.1 (Nat.succ_pos 26)⟩
private def z5 (R :
 Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A] (g gi : A) : Submodule R A :=
 span R (Set.range (pow3 g gi))
private def zX (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A] (g gi h hi : A) :
 Submodule R A:=span R (Set.range (braidBasis24 g gi h hi))
private lemma zL {g gi : A} (i : Fin 3) : pow3 g gi i ∈ z5 R g gi := subset_span ⟨i, rfl⟩
private lemma zr {g gi : A} : (1 : A) ∈ z5 R g gi := zL 0
private lemma z4 {g gi : A} : g ∈ z5 R g gi := zL 1
private lemma z3 {g gi : A} : gi ∈ z5 R g gi := zL 2
private lemma YL {a : A} {W : Submodule R A} (h : a ∈ W) : (R ∙ a) ≤ W := by
 rwa[span_singleton_le_iff_mem]
private lemma Zf {g gi : A} {W : Submodule R A} : z5 R g gi ≤ W ↔ ∀ i, pow3 g gi i ∈ W := by
 rw[z5,span_le,Set.range_subset_iff];rfl
private lemma q_P (g gi : A) : z5 R gi g = z5 R g gi := by
 have h (x y:A):z5 R x y≤z5 R y x:=
  Zf.mpr fun i=>by fin_cases i;exacts[zr,z3,z4]
 exact vv (h gi g) (h g gi)
private lemma yd {U V : Submodule R A} (h : (1 : A) ∈ V) : U ≤ U * V :=
 fun _ u=>by simpa using QY u h
private lemma qw {U V : Submodule R A} (h : (1 : A) ∈ U) : V ≤ U * V :=
 fun _ v=>by simpa using QY h v
private lemma Ym {U : Submodule R A} (h : (1 : A) ∈ U) (a : A) : a ∈ U * (R ∙ a) := by
 simpa only[xq] using QY h (QZ (s:={a}) rfl)
private def YX (a : A) : A →ₗ[R] A := ⟨⟨(· * a), (add_mul · · a)⟩, (smul_mul_assoc · · a)⟩
private lemma Zq {W : Submodule R A} {a x : A} : x ∈ W.comap (YX a) ↔ x * a ∈ W := Iff.rfl
private lemma q_B {U W : Submodule R A} {g gi : A} :
 U*z5 R g gi≤W↔∀ i,U≤W.comap (YX (pow3 g gi i)):=
 ⟨fun h i _ u=>h (QY u (zL i)),
  fun h=>mul_le.mpr fun u hu _ hv=>q_q u hv fun _ ⟨i,e⟩=>e▸h i hu⟩
private lemma q_I {U W : Submodule R A} {a : A} : U * (R ∙ a) ≤ W ↔ U ≤ W.comap (YX a) :=
 ⟨fun h _ u=>h (QY u (QZ rfl)),
  fun h=>mul_le.mpr fun u hu _ hv=>q_q u hv fun _ e=>e▸h hu⟩
private lemma Yx {U V W : Submodule R A} : U * V ≤ W ↔ ∀ v ∈ V, U ≤ W.comap (YX v) :=
 ⟨fun h _ v _ u=>h (QY u v),fun h=>mul_le.mpr fun _ u v hv=>h v hv u⟩
private lemma zB {U V W : Submodule R A} {x y z : A} (hx : x ∈ U) (hy : y ∈ V) (hz : z ∈ W) :
 x*y*z∈U*V*W:=QY (QY hx hy) hz
private lemma Yv {U1 U2 U3 U4 U5 : Submodule R A} {e d c b a : A}
 (h1 : e ∈ U1) (h2 : d ∈ U2) (h : c ∈ U3) (g : b ∈ U4) (f : a ∈ U5) : e*d*c*b*a∈U1*U2*U3*U4*U5:=
 QY (QY (zB h1 h2 h) g) f
private lemma q_o {g gi h hi : A} (b : g * gi = 1) (a : gi * g = 1)
 (d : h * hi = 1) (c : hi * h = 1) (hc : g * h = h * g) : (∀ x∈z5 R g gi,∀ y∈z5 R h hi,x*y=y*x)∧
 z5 R g gi*z5 R h hi=z5 R h hi*z5 R g gi:=by
 have l:=q_r b a hc;have f:=(q_r d c hc.symm).symm;have k:=q_r b a f
 have e (x) (hx:x∈z5 R g gi) (y) (hy:y∈z5 R h hi):x*y=y*x:=
  ZT (p:=fun x=>x*y=y*x) hx (fun _ ⟨i,ei⟩=>ei▸
   ZT (p:=fun y=>pow3 g gi i*y=y*pow3 g gi i) hy
    (fun _ ⟨j,ej⟩=>ej▸by fin_cases i<;>fin_cases j<;>simp[pow3,hc,l,f,k])
    (by simp) (fun _ _ p q=>by simp[xk,xj,p,q])
    (fun _ _ p=>by rw[QV,p,QW]))
   (by simp) (fun _ _ p q=>by simp[xj,xk,p,q])
   (fun _ _ p=>by rw[QW,p,QV])
 exact⟨e,vv (mul_le.mpr fun x hx y hy=>e x hx y hy▸QY hy hx)
  (mul_le.mpr fun y hy x hx=>(e x hx y hy).symm▸QY hx hy)⟩
private lemma q_v {M : Submodule R A} {x y : A} (r : R) (hd : x - r • y ∈ M) (hy : y ∈ M) :
 x∈M:=by simpa using M.add_mem hd (M.smul_mem r hy)
private lemma q_n {M : Submodule R A} {x y : A} (hd : x - y ∈ M) (hy : y ∈ M) : x ∈ M := by
 simpa using M.add_mem hd hy
private structure CubicPair (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
 (s1 s2 : R) (s3 : Rˣ) (g gi : A) : Prop where
 mul_inv:g*gi=1
 inv_mul:gi*g=1
 sq:g*g=s1•g-algebraMap R A s2+(s3:R)•gi
private structure q_e (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
 (s1 s2 : R) (s3 : Rˣ) (g gi h hi : A) : Prop where
 hg:CubicPair R s1 s2 s3 g gi
 hh:CubicPair R s1 s2 s3 h hi
 br:g*h*g=h*g*h

namespace CubicPair
variable {s1 s2 : R} {s3 : Rˣ} {g gi h hi : A}
private lemma s1_isq (hg : CubicPair R s1 s2 s3 g gi) :
 gi*gi=(s3⁻¹:Rˣ).1•g-algebraMap R A (s1*(s3⁻¹:Rˣ).1)+ (s2*(s3⁻¹:Rˣ).1)•gi:=by
 have h1:=xw (fun x=>(s3⁻¹:Rˣ).1•x*gi) hg.sq
 simp only[QU,vH,smul_sub,xj,sub_mul,QW,
  xq,QT,hg.mul_inv,xp,vK,s3.inv_mul,vF,Xa (s3⁻¹:Rˣ).1] at h1 ⊢
 rw[←sub_eq_zero,←sub_eq_zero.mpr h1.symm];abel
private lemma symm (hg : CubicPair R s1 s2 s3 g gi) :
 CubicPair R (s2*((s3⁻¹:Rˣ):R)) (s1*((s3⁻¹:Rˣ):R)) s3⁻¹ gi g:=
 ⟨hg.inv_mul,hg.mul_inv,by rw[hg.s1_isq];abel⟩
private lemma s1_op (hg : CubicPair R s1 s2 s3 g gi) : CubicPair R s1 s2 s3 (op g) (op gi) :=
 ⟨MulOpposite.unop_injective hg.inv_mul,MulOpposite.unop_injective hg.mul_inv,
  MulOpposite.unop_injective (by simpa[Algebra.algebraMap_eq_smul_one] using hg.sq)⟩
private lemma s1_geq
 (hg : CubicPair R s1 s2 s3 g gi) : g=(s3 : R)•(gi*gi)-s2•gi+algebraMap R A s1 := by
 have h1:=xw ((s3:R)• ·) hg.s1_isq
 simp only[QU,vH,smul_sub,vK,s3.mul_inv,vF,
  mul_left_comm (s3:R),xp] at h1 ⊢
 rw[h1];abel
private lemma q_T (hg : CubicPair R s1 s2 s3 g gi) : z5 R g gi*z5 R g gi=z5 R g gi := by
 refine vv ?_ (yd zr)
 set ug:=z5 R g gi;simp only[ug,q_B,Zf,Zq];intro j i
 have sq {a b c:R}:a•g-aM R A b+c•gi∈ug:=ug.add_mem (ug.sub_mem
  (ug.smul_mem a z4) (QU (A:=A) b▸ug.smul_mem b zr))
  (ug.smul_mem c z3)
 fin_cases i<;>fin_cases j<;>simp only[pow3,xq,xp,hg.mul_inv,hg.inv_mul]
 exacts[zr,z4,z3,z4,hg.sq▸sq,zr,z3,zr,hg.s1_isq▸sq]
private lemma s1_um (hg : CubicPair R s1 s2 s3 g gi) {x y : A}
 (hx : x ∈ z5 R g gi) (hy : y ∈ z5 R g gi) : x * y ∈ z5 R g gi :=
 hg.q_T.le (QY hx hy)
private lemma yc (P : q_e R s1 s2 s3 g gi h hi) : gi * hi * gi = hi * gi * hi := by
 have k {a b c d e f:A} (p:c*d=1) (q:b*e=1) (r:a*f=1):
   a*b*c*(d*e*f)=1:=by
  rw[QT (a*b),←QT c,←QT c,p,xq,←QT,QT a,q,xp,r]
 rw[←xp (gi*hi*gi),←k P.hh.mul_inv P.hg.mul_inv P.hh.mul_inv,←P.br,←QT,
  k P.hg.inv_mul P.hh.inv_mul P.hg.inv_mul,xq]
private lemma q_L (P : q_e R s1 s2 s3 g gi h hi) :
 q_e R (s2*(s3⁻¹:Rˣ).1) (s1*(s3⁻¹:Rˣ).1) s3⁻¹ gi g hi h:=
 ⟨P.hg.symm,P.hh.symm,yc P⟩
private lemma q_M (P : q_e R s1 s2 s3 g gi h hi) : q_e R s1 s2 s3 h hi g gi := ⟨P.hh,P.hg,P.br.symm⟩
private lemma qb (P : q_e R s1 s2 s3 g gi h hi) : q_e R s1 s2 s3 (op g) (op gi) (op h) (op hi) :=
 ⟨P.hg.s1_op,P.hh.s1_op,MulOpposite.unop_injective (by simpa[mul_assoc] using P.br)⟩
private lemma y9 (P : q_e R s1 s2 s3 g gi h hi) : h * g * hi = gi * h * g := by
 rw[←xq (h*g*hi),←P.hg.inv_mul,show gi*g*(h*g*hi)=gi*(g*h*g)*hi by
  simp[QT],P.br];simp[QT,P.hh.mul_inv]
private lemma Yg (P : q_e R s1 s2 s3 g gi h hi) : hi * g * h = g * h * gi := by
 rw[←xp (hi*g*h),←P.hg.mul_inv,show hi*g*h*(g*gi)=hi*(g*h*g)*gi by
  simp[QT],P.br];simp[←QT,P.hh.inv_mul]
private lemma q_N (P : q_e R s1 s2 s3 g gi h hi) : h * gi * hi = gi * hi * g := Yg (q_L P)
private lemma q_C (P : q_e R s1 s2 s3 g gi h hi) : hi * gi * h = g * hi * gi := y9 (q_L P)
private lemma qd (P : q_e R s1 s2 s3 g gi h hi) :
 hi*g*hi*gi-gi*(hi*g*hi)∈z5 R g gi*z5 R h hi*z5 R g gi:=by
 have c:=yc P
 have d:hi*(gi*gi)*hi*gi=gi*hi*(gi*gi)*hi:=by
  rw[show hi*(gi*gi)*hi*gi=hi*gi*(gi*hi*gi) by simp[QT],c,← QT,← QT,← c];simp[QT]
 have he:hi*g*hi*gi-gi*(hi*g*hi)=s2•(gi*gi*hi*gi) -
    s2•(gi*hi*(gi*gi))+s1•(1*(hi*hi)*gi)-s1•(gi*(hi*hi)*1):=by
  conv_lhs=>arg 1;arg 1;arg 1;arg 2;rw[P.hg.s1_geq]
  simp only[QU,xk,mul_sub,xj,sub_mul,QV,
    QW,xp,d,show hi*gi*hi*gi=gi*hi*(gi*gi) by
     rw[←c];simp[QT]]
  conv_lhs=>arg 1;arg 1;arg 1;rw[P.hg.s1_isq]
  simp only[QU,xk,mul_sub,xj,sub_mul,QV,
    QW,xq,xp,vH,smul_sub,vK,s3.mul_inv,vF,
    mul_left_comm (s3:R),QT,show gi*(hi*(gi*hi))=gi*(gi*(hi*gi)) by
     rw[←QT hi,←c,QT]]
  abel
 have b:=P.hg.s1_um z3 z3;have a:=P.hh.s1_um z3 z3
 exact he▸sub_mem (add_mem (sub_mem (smul_mem _ _ (zB b z3 z3))
  (smul_mem _ _ (zB z3 z3 b))) (smul_mem _ _ (zB zr a z3)))
  (smul_mem _ _ (zB z3 a zr))
private lemma qM (P : q_e R s1 s2 s3 g gi h hi) :
 h*gi*h*g-g*(h*gi*h)∈z5 R g gi*z5 R h hi*z5 R g gi:=by
 rw[←q_P g gi,←q_P h hi];exact qd (q_L P)
private lemma q_K (P : q_e R s1 s2 s3 g gi h hi) :
 hi*g*hi*g-g*(hi*g*hi)∈z5 R g gi*z5 R h hi*z5 R g gi:=by
 have hm:=zB (z4 (R:=R) (g:=g) (gi:=gi)) (qd P) (z4 (g:=g) (gi:=gi))
 rw[show z5 R g gi*(z5 R g gi*z5 R h hi*z5 R g gi)*z5 R g gi=
  z5 R g gi*z5 R g gi*z5 R h hi*(z5 R g gi*z5 R g gi) by simp[QT],P.hg.q_T] at hm
 refine neg_mem_iff.mp ?_;convert hm using 1
 simp only[mul_sub,sub_mul,QT,P.hg.inv_mul,xp];rw[←QT g gi,P.hg.mul_inv,xq,neg_sub]
private lemma q_s (P : q_e R s1 s2 s3 g gi h hi) :
 h*gi*h*gi-gi*(h*gi*h)∈z5 R g gi*z5 R h hi*z5 R g gi:=by
 rw[←q_P g gi,←q_P h hi];exact q_K (q_L P)
private lemma qO (P : q_e R s1 s2 s3 g gi h hi) :
 h*gi*h*g-(s3:R)•(hi*g*hi)∈z5 R g gi*z5 R h hi*z5 R g gi:=by
 rw[QT h,QT h,←y9 P,←QT,←QT,P.hh.sq];simp only[QU,xj,sub_mul,QW,xq,add_sub_cancel_right,y9 P]
 exact sub_mem (smul_mem _ _ (zB z3 z4 z4)) (smul_mem _ _
  (by simpa using zB (z4 (g:=g) (gi:=gi)) (z3 (g:=h) (gi:=hi)) zr))
private lemma q_G (P : q_e R s1 s2 s3 g gi h hi) :
 hi*g*hi-(s3⁻¹:Rˣ).1•(h*gi*h*g)∈z5 R g gi*z5 R h hi*z5 R g gi:=by
 simpa[smul_sub,vK,s3.inv_mul,sub_eq_add_neg,add_comm] using
  smul_mem _ (-(s3⁻¹:Rˣ).1) (qO P)
private lemma Qz (P : q_e R s1 s2 s3 g gi h hi) :
 h*gi*h-(s3:R)•(hi*g*hi*gi)∈z5 R g gi*z5 R h hi*z5 R g gi:=by
 have hm:=QY (qO P) (z3 (R:=R) (g:=g) (gi:=gi));rw[QT,P.hg.q_T] at hm
 simpa[sub_mul,QW,QT,P.hg.mul_inv] using hm
private lemma YF (P : q_e R s1 s2 s3 g gi h hi) :
 hi*g*hi-(s3⁻¹:Rˣ).1•(g*(h*gi*h))∈z5 R g gi*z5 R h hi*z5 R g gi:=by
 simpa[smul_sub] using add_mem (q_G P) (smul_mem _ (s3⁻¹:Rˣ).1 (qM P))
private lemma qY (P : q_e R s1 s2 s3 g gi h hi) :
 h*gi*h-(s3:R)•(gi*(hi*g*hi))∈z5 R g gi*z5 R h hi*z5 R g gi:=by
 rw[←q_P g gi,←q_P h hi];simpa only[inv_inv] using YF (q_L P)
private lemma yk (P : q_e R s1 s2 s3 g gi h hi) {i j k : Fin 3}
 (hb : ¬((i = 1 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 2))) :
 pow3 h hi i*pow3 g gi j*pow3 h hi k∈z5 R g gi*z5 R h hi*z5 R g gi:=by
 let W:=z5 R g gi*z5 R h hi*z5 R g gi
 have b {x y} (p:x∈z5 R g gi) (q:y∈z5 R h hi):x*y∈W:=
   by simpa using zB p q zr
 have c {y z} (p:y∈z5 R h hi) (q:z∈z5 R g gi):y*z∈W:=
   by simpa using zB zr p q
 have a {y} (p:y∈z5 R h hi):y∈W:=by simpa using b zr p
 fin_cases i<;>fin_cases j<;>fin_cases k<;>simp only[pow3,xq,xp,P.hh.mul_inv,P.hh.inv_mul]
 exacts [a zr,a z4,a z3,by simpa using b z4 zr,b z4 z4,b z4 z3,
   by simpa using b z3 zr,b z3 z4,b z3 z3,a z4,a (P.hh.s1_um z4 z4),a zr,c z4 z4,P.br▸zB z4 z4 z4,
   (y9 P).symm▸zB z3 z4 z4,c z4 z3,(hb (VC ⟨rfl,rfl,rfl⟩)).elim,
   (q_N P).symm▸zB z3 z3 z4,a z3,a zr,a (P.hh.s1_um z3 z3),
   c z3 z4,(Yg P).symm▸zB z4 z4 z3,(hb (VD ⟨rfl,rfl,rfl⟩)).elim,
   c z3 z3,(q_C P).symm▸zB z4 z3 z3,yc P▸zB z3 z3 z3]
private lemma q_R (P : q_e R s1 s2 s3 g gi h hi) : z5 R h hi*z5 R g gi*z5 R h hi≤
 z5 R g gi*z5 R h hi*z5 R g gi ⊔ z5 R g gi*(R ∙ hi*g*hi):=by
 simp only[q_B,Zf,Zq];intro k j i
 by_cases hb:(i=1∧j=2∧k=1)∨(i=2∧j=1∧k=2)
 · rcases hb with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
   exacts[q_v (s3:R) (xO (qY P))
     (xP (QY z3 (QZ (s:={hi*g*hi}) rfl))),xP (Ym zr _)]
 · exact xO (yk P hb)
private lemma Za (P : q_e R s1 s2 s3 g gi h hi) :
 let A3:=zX R g gi h hi
 A3=z5 R g gi*z5 R h hi*z5 R g gi ⊔ z5 R g gi*(R ∙ hi*g*hi)∧ (1:A)∈A3∧z5 R g gi≤A3∧z5 R h hi≤A3∧
 z5 R g gi*A3=A3∧A3*z5 R g gi=A3∧ z5 R h hi*A3=A3∧A3*z5 R h hi=A3∧A3*A3=A3:=by
 intro A3;let d:=z5 R g gi;let f:=z5 R h hi;let M:=d*f*d ⊔ d*(R ∙ hi*g*hi)
 have o {x y z} (p:x∈d) (q:y∈f) (r:z∈d):x*y*z∈M:=xO (zB p q r)
 have w {x} (p:x∈d):x*(hi*g*hi)∈M:=xP (QY p (QZ rfl))
 have L:A3=M:=vv (span_le.mpr fun _ ⟨k,e⟩=>e▸by
     rw[braidBasis24];have q:pow3 g gi ⟨k.1 / 8,by omega⟩∈d:=zL _
     generalize (⟨k.1 % 8,Nat.mod_lt k.1 (Nat.succ_pos 7)⟩:Fin 8)=r
     fin_cases r<;>simp only[braidCoset8,←QT]
     exacts [by simpa using o q zr zr,by simpa using o q z4 zr,
       by simpa using o q z3 zr,o q z4 z4,o q z4 z3,o q z3 z4,
       o q z3 z3,by simpa[QT] using w q]) (by
     have t (i:Fin 3) (j:Fin 8):pow3 g gi i*braidCoset8 g gi h hi j∈A3:=
       QZ ⟨⟨i.1*8+j.1,by omega⟩,by
         simp[braidBasis24,show (i.1*8+j.1) / 8=i.1 by omega,show (i.1*8+j.1) % 8=j.1 by omega]⟩
     refine sup_le ?_ (by simp only[d,q_I,Zf,Zq];exact (t · 7))
     simp only[d,f,q_B,Zf,Zq];intro k j i;fin_cases j
     · simpa[pow3] using (Zf.mpr fun m=>by simpa[braidCoset8] using t m 0)
         (P.hg.s1_um (zL i) (zL k))
     · fin_cases k<;>simp only[pow3,xp,QT];exacts[t i 1,t i 3,t i 4]
     · fin_cases k<;>simp only[pow3,xp,QT];exacts[t i 2,t i 5,t i 6])
 have G:(1:A)∈M:=by simpa using o zr zr zr
 have l:d*M=M:=vv (by
   rw[Submodule.mul_sup];exact sup_le
     (by simp only[←QT,d,P.hg.q_T];exact le_sup_left)
     (by rw[←QT];dsimp only[d];rw[P.hg.q_T];exact le_sup_right)) (qw zr)
 have s:M*d=M:=vv (by
   rw[Submodule.sup_mul];refine sup_le
     (by rw[QT];dsimp only[d];rw[P.hg.q_T];exact le_sup_left)
     (by rw[QT];refine (x7 le_rfl ?_).trans l.le
         simp only[d,q_B,span_singleton_le_iff_mem,Zq];intro k
         fin_cases k<;>simp only[pow3,xp];exacts [by simpa using w zr,q_n (xO (q_K P)) (w z4),
           q_n (xO (qd P)) (w z3)])) (yd zr)
 have n:f*d*f≤M:=q_R P;have u {a b c} (p:a∈f) (q:b∈d) (r:c∈f):a*b*c∈M:=n (zB p q r)
 have J {x z} (p:x∈d) (q:z∈M):x*z∈M:=l.le (QY p q)
 have E:f*M=M:=vv (by
   rw[Submodule.mul_sup];refine sup_le
     (by simp only[←QT];exact (x7 n le_rfl).trans s.le) ?_
   rw[←QT];simp only[d,f,q_I,q_B,Zf,Zq];have g2:=P.hg.s1_um z4 z4;have H:=P.hg.s1_um z3 z3
   intro j i;fin_cases i<;>fin_cases j<;>simp only[pow3,xq,xp]
   exacts [by simpa using w zr,w z4,w z3,
     by simpa[←QT,P.hh.mul_inv] using u zr z4 z3,
     by rw[← QT,← QT,y9 P]
        simpa[QT] using J z3 (u z4 g2 z3),
     by rw[← QT,← QT,q_N P]
        simpa[QT] using J z3 (u z3 g2 z3),
     by simpa[QT] using u (P.hh.s1_um z3 z3) z4 z3,by
       have he:(hi*g*hi-(s3⁻¹:Rˣ).1•(h*gi*h*g))*g*hi∈M:=by
         have :=zB (q_G P) (z4 (g:=g) (gi:=gi)) (z3 (g:=h) (gi:=hi))
         rw[show d*f*d*d*f=d*(f*(d*d)*f) by simp[QT],P.hg.q_T] at this
         exact (x7 le_rfl n).trans l.le this
       have hm:h*gi*h*(g*g)*hi∈M:=by
         rw[P.hg.sq];simp only[QU,xk,mul_sub,xj,sub_mul,QV,QW,xp]
         refine M.add_mem (M.sub_mem (M.smul_mem _ ?_) (M.smul_mem _ ?_)) (M.smul_mem _ ?_)
         · rw[QT (h*gi),QT (h*gi),y9 P]
           simpa[QT] using s.le (QY (u z4 H z4) z4)
         · simpa[QT,P.hh.mul_inv] using u z4 z3 zr
         · rw[QT (h*gi),QT (h*gi),q_N P]
           simpa[QT] using s.le (QY (u z4 H z3) z4)
       simpa[sub_mul,QW,QT] using M.add_mem he (M.smul_mem (s3⁻¹:Rˣ).1 hm),
     by rw[← QT,← QT,← yc P]
        simpa[QT,P.hg.inv_mul] using J z3 (u z3 zr z3)]) (qw zr)
 have N:M≤d*f*d*f:=sup_le (yd zr) (by
   simp only[d,q_I,Zf,Zq,←QT]
   exact fun i=>QY (zB (zL i) z3 z4) z3)
 have v:f≤M:=fun _ y=>by simpa using o zr y zr
 have F:M*M=M:=vv (by
   calc M*M≤d*(f*(d*(f*M))):=by simpa[QT] using x7 N le_rfl
     _=M:=by rw[E,l,E,l]) (yd G)
 rw[L];exact⟨rfl,G,fun _ x=>by simpa using o x zr zr,v,l,s,E,
   vv ((x7 le_rfl v).trans F.le) (yd zr),F⟩
private lemma q_g (P : q_e R s1 s2 s3 g gi h hi) :
 zX R g gi h hi≤z5 R g gi*z5 R h hi*z5 R g gi*z5 R h hi:=by
 rw[(Za P).1];refine sup_le (yd zr) ?_;simp only[q_I,Zf,Zq,←QT]
 exact fun i=>QY (zB (zL i) z3 z4) z3
private lemma q_f (P : q_e R s1 s2 s3 g gi h hi) : zX R gi g hi h=zX R g gi h hi := by
 have hf {a b:R} {c:Rˣ} {x xi y yi:A} (Q:q_e R a b c x xi y yi):
     zX R xi x yi y≤zX R x xi y yi:=by
   obtain⟨_,h1,_,_,gL,_,hL,_,_⟩:=Za Q;have d:=q_g (q_L Q);rw[q_P x xi,q_P y yi] at d
   calc _≤z5 R x xi*(z5 R y yi*(z5 R x xi*(z5 R y yi*_))):=by
         simpa only[QT] using d.trans (yd h1)
     _=_:=by rw[hL,gL,hL,gL]
 exact vv (hf P) (hf (q_L P))
open MulOpposite in
private lemma q_h (P : q_e R s1 s2 s3 g gi h hi) {x : A}
 (hx : x ∈ zX R g gi h hi) : op x ∈ zX R (op g) (op gi) (op h) (op hi) := by
 obtain⟨_,h1,up,uq,_,_,_,_,hM⟩:=Za (qb P);have m {u v} (p:u∈_) (q:v∈_):u*v∈_:=hM.le (QY p q)
 refine q_x op rfl (fun _ _=>rfl) (fun _ _=>rfl) hx fun _ ⟨k,e⟩=>e▸ ?_
 rw[braidBasis24,op_mul];refine m ?_ (up (by
  generalize (⟨k.1 / 8,by omega⟩:Fin 3)=i;fin_cases i;exacts[zr,z4,z3]))
 generalize (⟨k.1 % 8,Nat.mod_lt _ (Nat.succ_pos 7)⟩:Fin 8)=j
 fin_cases j<;>simp only[braidCoset8,op_one,op_mul]
 exacts[h1,uq z4,uq z3,m (up z4) (uq z4),m (up z3) (uq z4),
  m (up z4) (uq z3),m (up z3) (uq z3),m (uq z3) (m (up z4) (uq z3))]
open MulOpposite in
private lemma q_m (P : q_e R s1 s2 s3 g gi h hi) {x : A} :
 x∈zX R g gi h hi↔op x∈zX R (op g) (op gi) (op h) (op hi):=
 ⟨q_h P,fun hx=>q_x (fun z:Aᵐᵒᵖᵐᵒᵖ=>unop (unop z)) rfl
  (fun _ _=>rfl) (fun _ _=>rfl) (q_h (qb P) hx) fun _ ⟨k,e⟩=>e▸
   QZ ⟨k,by
    simp only[braidBasis24,unop_mul];congr 1
    · generalize (⟨k.1 / 8,by omega⟩:Fin 3)=i;fin_cases i<;>rfl
    · generalize (⟨k.1 % 8,Nat.mod_lt _ (Nat.succ_pos 7)⟩:Fin 8)=j;fin_cases j<;>rfl⟩⟩
private lemma q_p (P : q_e R s1 s2 s3 g gi h hi) :
 h*gi*h*gi-gi*h*gi*h∈z5 R g gi*z5 R h hi ⊔ z5 R h hi*z5 R g gi:=by
 have ha:h*(g*g)*h*gi=gi*h*(g*g)*h:=by
  rw[show h*(g*g)*h*gi=h*g*(g*h*gi) by simp[QT],← Yg P,← QT,← QT,y9 P];simp[QT]
 have hb:gi*(h*(g*h))=h*g:=by
  rw[←QT h,←P.br,←QT,←QT,P.hg.inv_mul,xq]
 have hc:h*g*h*gi=g*h:=by rw[←P.br,QT,P.hg.mul_inv,xp]
 set r:=(s3⁻¹:Rˣ).1
 have he:h*gi*h*gi-gi*h*gi*h=(r*s1)•(h*g)-(r*s2)•(gi*(h*h)) -
    (s1*r)•(g*h)+(s2*r)•(h*h*gi):=by
  rw[congrArg (fun z=>h*z*h*gi) P.hg.symm.s1_geq];simp only[QU,xk,mul_sub,xj,sub_mul,QV,QW,xp,ha,hc]
  simp only[P.hg.sq,QU,xk,mul_sub,xj,sub_mul,QV,QW,xp,vH,smul_sub,vK,s3.inv_mul,vF,QT,hb,r];abel
 have h2:=P.hh.s1_um z4 z4
 exact he▸add_mem (sub_mem (sub_mem (smul_mem _ _ (xP (QY z4 z4)))
  (smul_mem _ _ (xO (QY z3 h2))))
  (smul_mem _ _ (xO (QY z4 z4))))
  (smul_mem _ _ (xP (QY h2 z3)))
private lemma q_c (P : q_e R s1 s2 s3 g gi h hi) : zX R g gi h hi =
 z5 R g gi*z5 R h hi*z5 R g gi ⊔ (R ∙ hi*g*hi)*z5 R g gi:=by
 obtain⟨he,_,_,_,_,gR,_,_,_⟩:=Za P
 refine vv ?_ (sup_le (he.symm▸le_sup_left) (gR▸x7
   (YL (he▸xP (Ym zr _))) le_rfl))
 rw[he];refine sup_le le_sup_left ?_
 set W:=z5 R g gi*z5 R h hi*z5 R g gi ⊔ (R ∙ hi*g*hi)*z5 R g gi
 have a {x} (p:x∈z5 R g gi):hi*g*hi*x∈W:=xP (QY (QZ rfl) p)
 simp only[q_I,Zf,Zq];intro i;fin_cases i<;>simp only[pow3,xq]
 exacts [by simpa using a zr,by simpa using sub_mem (a z4) (xO (q_K P)),
   by simpa using sub_mem (a z3) (xO (qd P))]
end CubicPair
private def ZH (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
 (g1 g1i g2 g2i g3 g3i : A) : Submodule R A :=
 zX R g1 g1i g2 g2i*zX R g2 g2i g3 g3i*zX R g1 g1i g2 g2i
private def Yk (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
 (g1 g1i g2 g2i g3 g3i : A) : Submodule R A :=
 ZH R g1 g1i g2 g2i g3 g3i ⊔
  zX R g1 g1i g2 g2i*(R ∙ g3i*g2*g1i*g2*g3i) ⊔
  zX R g1 g1i g2 g2i*(R ∙ g3*g2i*g1*g2i*g3)
private structure q_b (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]
 (s1c s2c : R) (s3c : Rˣ) (g1 g1i g2 g2i g3 g3i : A) : Prop where
 h1:CubicPair R s1c s2c s3c g1 g1i
 h2:CubicPair R s1c s2c s3c g2 g2i
 h3:CubicPair R s1c s2c s3c g3 g3i
 b12:g1*g2*g1=g2*g1*g2
 b23:g2*g3*g2=g3*g2*g3
 c13:g1*g3=g3*g1

section Braid648
open CubicPair MulOpposite
variable {s1c s2c : R} {s3c : Rˣ} {g1 g1i g2 g2i g3 g3i : A}
private lemma yb (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) :
 q_e R s1c s2c s3c g1 g1i g2 g2i:=⟨T.h1,T.h2,T.b12⟩
private lemma yB (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) :
 q_e R s1c s2c s3c g2 g2i g3 g3i:=⟨T.h2,T.h3,T.b23⟩
private lemma q_O (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) :
 let a:=z5 R g2 g2i;let A3:=zX R g1 g1i g2 g2i
 a*z5 R g3 g3i*a*A3≤A3*z5 R g3 g3i*A3:=by
 have b:=Za (yb T);dsimp only;rw[QT,b.2.2.2.2.2.2.1];exact x7 (x7 b.2.2.2.1 le_rfl) le_rfl
private lemma q_F (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) :
 let a:=z5 R g2 g2i;let A3:=zX R g1 g1i g2 g2i
 A3*(a*z5 R g3 g3i*a)≤A3*z5 R g3 g3i*A3:=by
 have b:=Za (yb T);dsimp only;rw[←QT,←QT,b.2.2.2.2.2.2.2.1];exact x7 le_rfl b.2.2.2.1
private lemma Yn (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) :
 (∀ x∈z5 R g1 g1i,∀ y∈z5 R g3 g3i,x*y=y*x)∧z5 R g1 g1i*z5 R g3 g3i=z5 R g3 g3i*z5 R g1 g1i:=
 q_o T.h1.mul_inv T.h1.inv_mul T.h3.mul_inv T.h3.inv_mul T.c13
private lemma q_U (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) :
 q_b R (s2c*(s3c⁻¹:Rˣ).1) (s1c*(s3c⁻¹:Rˣ).1) s3c⁻¹ g1i g1 g2i g2 g3i g3:=
 ⟨T.h1.symm,T.h2.symm,T.h3.symm,yc (yb T),yc (yB T),(Yn T).1 g1i z3 g3i z3⟩
private lemma Qx (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) :
 q_b R s1c s2c s3c (op g1) (op g1i) (op g2) (op g2i) (op g3) (op g3i):=
 ⟨T.h1.s1_op,T.h2.s1_op,T.h3.s1_op,(qb (yb T)).br,(qb (yB T)).br,unop_injective T.c13.symm⟩
private lemma q_y (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) :
 z5 R g3 g3i*(z5 R g1 g1i*z5 R g2 g2i*z5 R g1 g1i)*z5 R g3 g3i≤ ZH R g1 g1i g2 g2i g3 g3i:=by
 have a:=(Za (yb T)).2.2.1
 calc _=z5 R g3 g3i*z5 R g1 g1i*z5 R g2 g2i*(z5 R g1 g1i*z5 R g3 g3i):=by
       simp[QT]
   _=z5 R g1 g1i*(z5 R g3 g3i*z5 R g2 g2i*z5 R g3 g3i)*z5 R g1 g1i:=by
       nth_rw 1 [←(Yn T).2];nth_rw 2 [(Yn T).2];simp[QT]
   _≤_:=x7 (x7 a
       ((q_R (yB T)).trans (Za (yB T)).1.symm.le)) a
private lemma qy (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) {z : A}
 (hz : z ∈ ({g1, g1i, g2, g2i} : Set A)) :
 let a:=g3i*g2*g1i*g2*g3i
 a*z∈ZH R g1 g1i g2 g2i g3 g3i ⊔ zX R g1 g1i g2 g2i*(R ∙ a):=by
 intro a;let P12:=yb T;let A3:=zX R g1 g1i g2 g2i
 let U0:=ZH R g1 g1i g2 g2i g3 g3i;let M:=U0 ⊔ A3*(R ∙ a);have e:=(Yn T).1
 obtain⟨_,h1A,hu1A,hu2A,_,_,_,_,hAA⟩:=Za P12
 have l {x} (hx:x∈z5 R g1 g1i*z5 R g2 g2i*z5 R g1 g1i):g3i*x*g3i∈U0:=q_y T (zB z3 hx z3)
 have k {p} (hp:p∈A3):p*a∈M:=xP (QY hp (QZ rfl));have n:=e g1 z4 g3i z3;have j:=e g1i z3 g3i z3
 have d:A3*U0≤U0:=by simp only[U0,ZH,A3,←QT,hAA];rfl
 have c:U0*A3≤U0:=by simp only[U0,ZH,A3,QT];rw[hAA]
 have f {x} (hx:x∈z5 R g1 g1i) (hc:x*g3i=g3i*x) (hq:g2*g1i*g2*x -
     x*(g2*g1i*g2)∈z5 R g1 g1i*z5 R g2 g2i*z5 R g1 g1i):a*x∈M:=by
   have h:=l hq
   rw[mul_sub,sub_mul,show g3i*(g2*g1i*g2*x)*g3i=a*x by simp[a,QT,hc],
     show g3i*(x*(g2*g1i*g2))*g3i=x*a by simp[a,←QT,←hc]] at h
   exact q_n (xO h) (k (hu1A hx))
 have b:a*g2i∈M:=by
   have o:=yc (yB T);have g:=hu2A z3;have i:=hAA.le (QY (hu1A z3) g);have ha:=c (QY (l (qY P12)) g)
   simp only[mul_sub,sub_mul,QV,QW,show
     g3i*(g1i*(g2i*g1*g2i))*g3i*g2i=g1i*g2i*(g3i*(g2i*g1*g2i)*g3i) by
       calc _=g1i*g3i*g2i*g1*(g2i*g3i*g2i):=by
             rw[←QT g3i g1i,←j];simp[QT]
         _=g1i*(g3i*g2i*g3i)*g1*g2i*g3i:=by
             rw[o];simp[←QT,QT (g1i*g3i*g2i) g1,n]
         _=_:=by rw[←o];simp[QT]] at ha
   have hc:=U0.smul_mem (s3c:R) (d (QY i (l (YF P12))))
   simp only[mul_sub,sub_mul,QV,QW,smul_sub,vK,s3c.mul_inv,vF,
     show g1i*g2i*(g3i*(g1*(g2*g1i*g2))*g3i)=g1i*g2i*g1*a by
       rw[←QT g3i g1,←n];simp[a,QT]] at hc
   exact q_n (xO (by simpa[a,QT] using U0.add_mem ha hc))
     (k (hAA.le (QY i (hu1A z4))))
 rcases hz with rfl|rfl|rfl|rfl
 exacts[f z4 n (qM P12),f z3 j (q_s P12),by
   have m:M*(R ∙ g2i)≤M:=by
     rw[Submodule.sup_mul];refine sup_le (q_I.mpr fun _ u=>xO (c (QY u (hu2A z3)))) ?_
     rw[QT];refine (x7 le_rfl
       (q_I.mpr (YL (W:=M.comap (YX g2i)) b))).trans ?_
     rw[Submodule.mul_sup];exact sup_le (d.trans le_sup_left)
       (by rw[←QT,hAA];exact le_sup_right)
   change a*z∈M;rw[T.h2.s1_geq];simp only[QU,xk,mul_sub,QV,xp,←QT]
   exact M.add_mem (M.sub_mem (M.smul_mem _ (m (QY b (QZ rfl))))
     (M.smul_mem _ b)) (M.smul_mem _ (by simpa using k h1A)),b]
private lemma q_j (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) :
 let a:=z5 R g3 g3i;let A3:=zX R g1 g1i g2 g2i
 let U0:=ZH R g1 g1i g2 g2i g3 g3i;let U:=Yk R g1 g1i g2 g2i g3 g3i
 A3≤U0∧A3*U=U∧U*A3=U∧A3*a*A3*a*A3≤U∧ U0=A3*a*A3 ⊔ A3*(R ∙ g3*g2i*g3)*A3:=by
 intro a A3 U0 U;let P12:=yb T;let P23:=yB T
 let l:=z5 R g1 g1i;let b:=z5 R g2 g2i;let H:=g3i*g2*g1i*g2*g3i;let G:=g3*g2i*g1*g2i*g3
 obtain⟨hxc,hu13⟩:=Yn T;obtain⟨hA3,h1A,hu1A,hu2A,_,_,u2A3,A3u2,hAA⟩:=Za P12
 obtain⟨hsh,h1sh,_,u3sh',u2sh,_,u3sh,_,_⟩:=Za P23
 have w:A3*U0≤U0:=by simp only[U0,ZH,A3,←QT,hAA];rfl
 have r:U0*A3≤U0:=by simp only[U0,ZH,A3,QT];rw[hAA]
 have k:A3≤U0:=fun _ x=>by simpa[U0,ZH] using zB x h1sh h1A
 have h:A3*a*A3≤U0:=x7 (x7 le_rfl u3sh') le_rfl
 have F:U0=A3*a*A3 ⊔ A3*(R ∙ g3*g2i*g3)*A3:=vv (by
   have E:zX R g2 g2i g3 g3i≤b*a*b ⊔ b*(R ∙ g3*g2i*g3)*b:=by
     rw[hsh];refine sup_le le_sup_left ?_;simp only[b,q_I,Zf,Zq];intro i
     have h':pow3 g2 g2i i*(g3i*g2*g3i-(s3c⁻¹:Rˣ).1•(g3*g2i*g3*g2))∈
         b*a*b:=by
       simpa only[←QT,T.h2.q_T] using
         QY (zL (g:=g2) (gi:=g2i) i) (q_G P23)
     rw[mul_sub,QV,←QT _ _ g2] at h'
     exact q_v (s3c⁻¹:Rˣ).1 (xO h')
       (xP (zB (zL i) (QZ (s:={g3*g2i*g3}) rfl) z4))
   refine (x7 (x7 le_rfl E) le_rfl).trans ?_
   simp only[Submodule.mul_sup,Submodule.sup_mul]
   rw[show A3*(b*a*b)*A3=A3*b*a*(b*A3) by simp[QT],show A3*(b*(R ∙ g3*g2i*g3)*b)*A3=
       A3*b*(R ∙ g3*g2i*g3)*(b*A3) by simp[QT],A3u2,u2A3])
   (sup_le h (x7 (x7 le_rfl (YL (by
     rw[QT];exact u3sh.le (QY z4
       (u2sh.le (QY z3 (u3sh' z4))))))) le_rfl))
 have f:A3*U=U:=vv (by
   simp only[U,Yk,Submodule.mul_sup];exact sup_le (sup_le
     (w.trans (le_sup_left.trans le_sup_left))
     (by rw[←QT,hAA];exact le_sup_right.trans le_sup_left))
     (by rw[←QT,hAA];exact le_sup_right)) (qw h1A)
 have y:U*A3=U:=by
   refine vv ?_ (yd h1A)
   have hg (z) (hz:z∈({g1,g1i,g2,g2i}:Set A)) (zA:z∈A3):U≤U.comap (YX z):=by
     have hw {v} (hv:v*z∈U):A3*(R ∙ v)*(R ∙ z)≤U:=by
       rw[QT];exact (x7 le_rfl (q_I.mpr (YL hv))).trans f.le
     rw[←q_I];simp only[U,Yk,Submodule.sup_mul];refine sup_le (sup_le
       (q_I.mpr fun _ u=>xO (xO (r (QY u zA))))
       (hw (xO (qy T hz)))) (hw ?_)
     have hs:=qy (q_U T) (z:=z) (by rcases hz with rfl|rfl|rfl|rfl<;>simp)
     simp only[ZH,q_f P12,q_f P23] at hs
     exact (sup_le (le_sup_left.trans le_sup_left) le_sup_right:_≤U) hs
   have o:U*l≤U:=q_B.mpr fun i=>by
     fin_cases i<;>simp only[pow3];exacts [fun _ u=>by change _*1∈U;simpa using u,
       hg g1 (by simp) (hu1A z4),hg g1i (by simp) (hu1A z3)]
   have n:U*b≤U:=q_B.mpr fun i=>by
     fin_cases i<;>simp only[pow3];exacts [fun _ u=>by change _*1∈U;simpa using u,
       hg g2 (by simp) (hu2A z4),hg g2i (by simp) (hu2A z3)]
   refine (x7 le_rfl (q_g P12)).trans ?_;simp only[←QT]
   exact (x7 ((x7 ((x7 o le_rfl).trans n) le_rfl).trans o)
     le_rfl).trans n
 have e {z} (hz:z∈U0):z∈U:=xO (xO hz)
 suffices hu3A:a*A3*a≤U from ⟨k,f,y,by
   calc A3*a*A3*a*A3=A3*(a*A3*a)*A3:=by simp[QT]
     _≤U:=(x7 (x7 le_rfl hu3A) le_rfl).trans (by rw[f,y]),F⟩
 change a*zX R _ _ _ _*a≤U;rw[hA3,Submodule.mul_sup,Submodule.sup_mul]
 refine sup_le ((q_y T).trans (le_sup_left.trans le_sup_left)) ?_
 rw[←QT a l,←hu13,QT l,QT l];refine (x7 hu1A ?_).trans f.le
 have m:g2i*g1*g2i∈A3:=hA3.symm.le (xP (Ym zr _));have L:=yc P23;have c:=hxc g1 z4 g3i z3
 have J {p q x} (hp:p∈A3) (hx:x∈l*b*l) (hq:q∈A3):
     p*(g3i*x*g3i)*q∈U:=
   e (r (QY (w (QY hp (q_y T (zB z3 hx z3)))) hq))
 have d {p t q} (hp:p∈A3) (ht:t∈a) (hq:q∈A3):p*t*q∈U:=e (h (zB hp ht hq))
 simp only[a,q_B,q_I,Zf,Zq];intro j i
 fin_cases i<;>fin_cases j<;>simp only[pow3,xq,xp]
 exacts [e (k m),by simpa using d m z4 h1A,by simpa using d m z3 h1A,
   by simpa using d h1A z4 m,xP (by simpa only[G,QT] using Ym h1A G),
   by
     rw[show g3*(g2i*g1*g2i)*g3i=g3*g2i*g1*(g2i*g3i*g2i)*g2 by
         simp[QT,T.h2.inv_mul],L,show g3*g2i*g1*(g3i*g2i*g3i)*g2=g3*g2i*g3i*g1*g2i*g3i*g2 by
         simp only[←QT];rw[QT (g3*g2i) g1,c,←QT],q_N P23,show g2i*g3i*g2*g1*g2i*g3i*g2=
         g2i*(g3i*(g2*g1*g2i)*g3i)*g2 by simp[QT],y9 P12]
     exact J (hu2A z3) (zB z3 z4 z4) (hu2A z4),
   by simpa using d h1A z3 m,by
     rw[show g3i*(g2i*g1*g2i)*g3=g2*(g2i*g3i*g2i)*g1*g2i*g3 by
         simp[←QT,T.h2.mul_inv],L,
       show g2*(g3i*g2i*g3i)*g1*g2i*g3=g2*g3i*g2i*g1*(g3i*g2i*g3) by
         simp only[QT];rw[←QT g3i g1,←c,QT],q_C P23,show g2*g3i*g2i*g1*(g2*g3i*g2i)=
         g2*(g3i*(g2i*g1*g2)*g3i)*g2i by simp[QT],Yg P12]
     exact J (hu2A z4) (zB z4 z4 z3) (hu2A z3),by
     have h':=e (q_y T (zB z3 (q_G P12) z3))
     rw[mul_sub,sub_mul,QV,QW,show g3i*(g2*g1i*g2*g1)*g3i=H*g1 by simp[H,QT,c]] at h'
     exact q_v (s3c⁻¹:Rˣ).1 h' (xO (qy T (VC rfl)))]
private lemma q_d (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) :
 let a:=z5 R g3 g3i
 a*(z5 R g1 g1i*z5 R g2 g2i*z5 R g1 g1i)*a*zX R g1 g1i g2 g2i*a≤ Yk R g1 g1i g2 g2i g3 g3i:=by
 intro a;let P12:=yb T;let P23:=yB T
 let d:=z5 R g1 g1i;let b:=z5 R g2 g2i;let A3:=zX R g1 g1i g2 g2i
 let U:=Yk R g1 g1i g2 g2i g3 g3i;obtain⟨hxc,hu13⟩:=Yn T;obtain⟨_,hAU,hUA,hW,_⟩:=q_j T
 obtain⟨_,h1A,hu1A,hu2A,u1A3,_,_,_,hAA⟩:=Za P12;obtain⟨hsh,_,_,_,_,shu2,_,_,_⟩:=Za P23
 have n {x y} (p:x∈A3) (q:y∈A3):x*y∈A3:=hAA.le (QY p q)
 have s {z p t q} (hz:z∈b*a*b) (hp:p∈A3) (ht:t∈a) (hq:q∈A3):
     z*p*t*q∈U:=hW (QY (QY (q_O T (QY hz hp)) ht) hq)
 have o {t p z} (ht:t∈a) (hp:p∈A3) (hz:z∈b*a*b):t*p*z∈U:=hW (by
   have h1:=QY (QY h1A ht) (q_F T (QY hp hz))
   rw[←QT (A3*a),←QT (A3*a)] at h1;simpa[QT] using h1)
 have h:a*b*a*d*b*a≤U:=by
   rw[QT (a*b) a d,←hu13,←QT (a*b)];simp only[b,a,q_B,Zf,Zq];intro m l k r j i
   set x:=pow3 g1 g1i r;have hx:x∈d:=zL r
   have f {t ti y yi} (c:R) (ht:t∈a) (hti:ti∈a) (hy:y∈b) (hyi:yi∈b)
       (hs:t*yi*t-c•(ti*y*ti*yi)∈b*a*b)
       (h3':t*yi*ti∈b*a*b):t*yi*x*t*yi*t∈U:=by
     have h':=o ht (n (hu2A hyi) (hu1A hx)) hs
     rw[mul_sub,QV,show t*(yi*x)*(ti*y*ti*yi)=
       t*yi*ti*(x*y)*ti*yi by
         simp only[QT];rw[←QT x ti,hxc x hx ti hti,QT]] at h'
     simpa[QT] using q_v c h' (s h3' (n (hu1A hx) (hu2A hy)) hti (hu2A hyi))
   by_cases b2:(k=1∧l=2∧m=1)∨(k=2∧l=1∧m=2)
   · by_cases b1:(i=1∧j=2∧k=1)∨(i=2∧j=1∧k=2)
     · rcases b1 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
         rcases b2 with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩<;>[skip;cases e;cases e;skip]
       exacts[f (s3c:R) z4 z3 z4 z3 (Qz P23)
           (yk P23 (i:=1) (j:=2) (k:=2) (by decide)),f (s3c⁻¹:Rˣ).1 z3 z4 z3 z4 (q_G P23)
           (yk P23 (i:=2) (j:=1) (k:=1) (by decide))]
     · convert s (yk P23 b1) (n (hu1A hx) (hu2A (zL l))) (zL m) h1A using 1
       simp only[xp,QT];rw[←QT x,hxc x hx _ (zL k),QT]
   · simpa[QT] using o (zL i) (n (hu2A (zL j)) (hu1A hx)) (yk P23 b2)
 rw[show a*(d*b*d)*a*A3*a=a*d*b*(d*a)*A3*a by
   simp[QT]]
 nth_rw 1 [←hu13];nth_rw 2 [hu13]
 rw[show d*a*b*(a*d)*A3*a=d*(a*b*a*(d*A3)*a) by
   simp[QT],u1A3]
 refine (x7 hu1A ?_).trans hAU.le
 rw[q_c P12,Submodule.mul_sup,Submodule.sup_mul];refine sup_le ?_ ?_
 · rw[show a*b*a*(d*b*d)*a=a*b*a*d*b*(d*a) by
     simp[QT],hu13,←QT]
   exact (x7 h hu1A).trans hUA.le
 · have g:a*b*a*b≤b*a*b*a:=
     (x7 ((q_R P23).trans hsh.symm.le) le_rfl).trans (shu2.le.trans (q_g P23))
   have h4':b*a*b*a*d*b*a≤U:=by
     convert (x7 hu2A h).trans hAU.le using 1;simp only[b,QT]
   refine ((x7 (x7 le_rfl (x7
     (YL (zB (U:=b) (V:=d) (W:=b) z3 z4 z3)) le_rfl)) le_rfl).trans
     ?_).trans ((x7 h4' hu1A).trans hUA.le)
   rw[show a*b*a*(b*d*b*d)*a=a*b*a*b*d*b*(d*a) by
     simp[QT],hu13,←QT]
   exact x7 (x7 (x7 (x7 g le_rfl) le_rfl) le_rfl) le_rfl
private lemma q_i (T : q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i) :
 let d:=z5 R g3 g3i;let A3:=zX R g1 g1i g2 g2i
 d*A3*d*A3*d≤Yk R g1 g1i g2 g2i g3 g3i:=by
 intro d A3;let P12:=yb T;let P23:=yB T
 let h:=z5 R g1 g1i;let E:=z5 R g2 g2i;let U:=Yk R g1 g1i g2 g2i g3 g3i
 obtain⟨hxc,hu13⟩:=Yn T;obtain⟨_,hAU,hUA,hW,_⟩:=q_j T;obtain⟨hA3,h1A,hu1A,hu2A,_,_,_,_,hAA⟩:=Za P12
 have u {x y} (p:x∈A3) (q:y∈A3):x*y∈A3:=hAA.le (QY p q);have f:=q_d T
 have r:d*A3*d*(h*E*h)*d≤U:=by
   have G {x xi:A} {w} (hw:w∈z5 R x xi):op w∈z5 R (op x) (op xi):=
     q_x op rfl (fun _ _=>rfl) (fun _ _=>rfl) hw fun _ ⟨i,e⟩=>e▸by
       fin_cases i;exacts[zr,z4,z3]
   let O:Aᵐᵒᵖ →ₗ[R] A:=⟨⟨unop,fun _ _=>rfl⟩,fun _ _=>rfl⟩
   let P:A →ₗ[R] Aᵐᵒᵖ:=⟨⟨op,fun _ _=>rfl⟩,fun _ _=>rfl⟩
   have L:_≤U.comap O:=(q_d (Qx T)).trans (sup_le (sup_le (by
       rw[ZH,Yx];intro c hc;rw[mul_le];intro a ha b hb
       refine xO (xO ?_);dsimp only[ZH];change unop c*(unop b*unop a)∈_;rw[←QT]
       exact zB ((q_m P12).mpr hc) ((q_m P23).mpr hb) ((q_m P12).mpr ha))
     (q_I.mpr fun _ a=>hUA.le (QY (xO (xP
       (by simpa[QT] using Ym h1A (g3i*g2*g1i*g2*g3i))))
       ((q_m P12).mpr a))))
     (q_I.mpr fun _ a=>hUA.le (QY (xP
       (by simpa[QT] using Ym h1A (g3*g2i*g1*g2i*g3)))
       ((q_m P12).mpr a))))
   let W3:=z5 R (op g1) (op g1i)*z5 R (op g2) (op g2i)*z5 R (op g1) (op g1i)
   have Q:h*E*h≤W3.comap P:=by
     simp only[h,E,q_B,Zf,Zq];intro k j i;change op _*(op _*op _)∈W3;rw[←QT]
     exact zB (G (zL k)) (G (zL j)) (G (zL i))
   rw[q_B];intro m;rw[Yx];intro q hq;rw[q_B];intro k;rw[Yx];intro p hp;rw[Zf];intro i;refine L ?_
   have V:=Yv (G (zL (g:=g3) (gi:=g3i) m)) (show op q∈W3 from Q hq)
     (G (zL (g:=g3) (gi:=g3i) k)) ((q_m P12).mp hp)
     (G (zL (g:=g3) (gi:=g3i) i))
   have he:op (pow3 g3 g3i m)*op q*op (pow3 g3 g3i k)*op p*op (pow3 g3 g3i i)=
       op (pow3 g3 g3i i*p*pow3 g3 g3i k*q*pow3 g3 g3i m):=by simp[QT]
   change op (pow3 g3 g3i i*p*pow3 g3 g3i k*q*pow3 g3 g3i m)∈_;rwa[←he]
 have o:E*d*E*A3*(E*d*E)≤U:=((x7 (q_O T) le_rfl).trans
   (by simpa only[QT] using x7 (le_rfl:A3*d≤_) (q_F T))).trans hW
 have hR:=q_c P12
 conv_lhs=>arg 1;arg 1;arg 1;arg 2;rw[show A3=_ from hA3]
 conv_lhs=>arg 1;arg 2;rw[show A3=_ from hR]
 simp only[Submodule.mul_sup,Submodule.sup_mul];refine sup_le (sup_le
   ((x7 (x7 le_rfl (le_sup_left.trans hA3.symm.le)) le_rfl).trans f)
   ((x7 (x7 (x7 (x7 le_rfl (le_sup_right.trans hA3.symm.le))
     le_rfl) le_rfl) le_rfl).trans r)) (sup_le
   ((x7 (x7 le_rfl (le_sup_right.trans hR.symm.le)) le_rfl).trans f) ?_)
 let n:=R ∙ g2i*g1*g2i
 suffices d*n*d*n*d≤U by
   rw[show d*(h*n)*d*(n*h)*d=d*h*n*d*n*(h*d) by
     simp[QT]]
   dsimp only[h,d];nth_rw 1 [←hu13];nth_rw 2 [hu13]
   rw[show h*d*n*d*n*(d*h)=h*(d*n*d*n*d)*h by
     simp[QT]]
   exact (x7 ((x7 hu1A this).trans hAU.le) hu1A).trans hUA.le
 have l:=hu1A z4;have t:=hu1A z3;have F:=hu2A z4;have s:=hu2A z3
 have J:=u (u s l) s;simp only[n,d,q_B,q_I,Zf,Zq];intro m k i
 set t1:=pow3 g3 g3i i;set t3:=pow3 g3 g3i m
 have z:t1∈d:=zL i;have v:t3∈d:=zL m;fin_cases k
 · exact hW (by convert Yv h1A z (u J J) v h1A using 1;simp[pow3,QT])
 · change t1*(g2i*g1*g2i)*g3*(g2i*g1*g2i)*t3∈U
   have hL':=f (Yv z (YF P12) z4 J v)
   have hR':=r (Yv z (u l (u (u F t) F)) z4 (q_G P12) v);simp only[mul_sub,sub_mul,QV,QW] at hL' hR'
   refine q_v (s3c⁻¹:Rˣ).1 hL' (q_v (s3c⁻¹:Rˣ).1 hR' ?_)
   have H:=hxc g1i z3 g3 z4
   rw[show t1*(g1*(g2*g1i*g2))*g3*(g2*g1i*g2*g1)*t3=
       g1*(t1*g2*g3*(g1i*g2*g1i)*(g3*g2*t3))*g1 by
     calc _=(t1*g1)*g2*g1i*(g2*g3*g2)*g1i*g2*(g1*t3):=by simp[QT]
       _=g1*t1*g2*(g1i*g3)*g2*(g3*g1i)*g2*t3*g1:=by
           rw[←hxc g1 z4 _ z,hxc g1 z4 _ v,T.b23];simp[QT]
       _=_:=by nth_rw 1 [H];nth_rw 2 [←H];simp[QT]]
   exact hUA.le (QY (hAU.le (QY l (o (zB
     (yk P23 (i:=i) (j:=1) (k:=1) (by simp)) (u (u t F) t)
     (yk P23 (i:=1) (j:=1) (k:=m) (by simp)))))) l)
 · change t1*(g2i*g1*g2i)*g3i*(g2i*g1*g2i)*t3∈U
   have N:=hxc g1 z4 g3i z3
   rw[show t1*(g2i*g1*g2i)*g3i*(g2i*g1*g2i)*t3=
       t1*g2i*g3i*(g1*g2i*g1)*(g3i*g2i*t3) by
     rw[show t1*(g2i*g1*g2i)*g3i*(g2i*g1*g2i)*t3=
       t1*g2i*g1*(g2i*g3i*g2i)*g1*g2i*t3 by simp[QT],yc P23]
     simp only[←QT];rw[QT (t1*g2i) g1,N,←QT,QT (t1*g2i*g3i*g1*g2i) g3i,←N,←QT]]
   exact o (zB (yk P23 (i:=i) (j:=2) (k:=2) (by simp)) (u (u l s) l)
     (yk P23 (i:=2) (j:=2) (k:=m) (by simp)))
private lemma q_D (h1 : CubicPair R s1c s2c s3c g1 g1i) (h2 : CubicPair R s1c s2c s3c g2 g2i)
 (h : CubicPair R s1c s2c s3c g3 g3i) (g : g1 * g2 * g1 = g2 * g1 * g2)
 (f : g2 * g3 * g2 = g3 * g2 * g3) (l : g1 * g3 = g3 * g1) :
 let L:=span R (Set.range (braidBasis648 g1 g1i g2 g2i g3 g3i))
 (1:A)∈L∧∀ x∈L,g1*x∈L∧g1i*x∈L∧g2*x∈L∧g2i*x∈L∧ g3*x∈L∧g3i*x∈L:=by
 intro L;let T:q_b R s1c s2c s3c g1 g1i g2 g2i g3 g3i:=⟨h1,h2,h,g,f,l⟩
 let P12:=yb T;let P23:q_e R s1c s2c s3c g2 g2i g3 g3i:=⟨h2,h,f⟩
 let P21:=q_M P12;let u1:=z5 R g1 g1i;let Z:=z5 R g2 g2i;let N:=z5 R g3 g3i
 let A3:=zX R g1 g1i g2 g2i;let U:=Yk R g1 g1i g2 g2i g3 g3i;let u:=g3*g2i*g3
 have uc:=(Yn T).1;obtain⟨hAle,hAU,hUA,_,hU0⟩:=q_j T;obtain⟨_,h1A,hu1A,hu2A,_,_,u2A3,_,hAA⟩:=Za P12
 have E {x y} (p:x∈A3) (q:y∈A3):x*y∈A3:=hAA.le (QY p q)
 have o:=hu1A z4;have n:=hu1A z3;have v:=hu2A z4;have m:=hu2A z3
 have O {p z} (hp:p∈A3) (hz:z∈U):p*z∈U:=hAU.le (QY hp hz)
 have V:N*U≤U:=(x7 le_rfl (show U≤A3*N*A3*N*A3 from
   sup_le (sup_le (hU0.le.trans (sup_le ((yd zr).trans (yd h1A)) (by
     rw[Yx];intro c hc;rw[q_I];intro a ha;rw[Zq,Zq]
     have t:g3∈N:=z4;convert Yv ha t m t hc using 1;simp[QT])))
     (by rw[q_I];intro a ha;rw[Zq];have t:g3i∈N:=z3
         convert Yv ha t (E (E v n) v) t h1A using 1;simp[QT]))
     (by rw[q_I];intro a ha;rw[Zq];have t:g3∈N:=z4
         convert Yv ha t (E (E m o) m) t h1A using 1;simp[QT]))).trans (by
   simpa only[←QT] using (x7 (q_i T) le_rfl).trans hUA.le)
 suffices L=U by
   rw[this];exact⟨xO (xO (hAle h1A)),fun _ x=>⟨O o x,O n x,O v x,O m x,V (QY z4 x),V (QY z3 x)⟩⟩
 have G {p} (hp:p∈A3) (r:Fin 27):p*braidCoset27 g1 g1i g2 g2i g3 g3i r∈L:=
   q_u _ hp fun _ ⟨q,e⟩=>e ▸ QZ ⟨⟨q.1*27+r.1,by omega⟩,by
     simp[braidBasis648,show (q.1*27+r.1) / 27=q.1 by omega,show (q.1*27+r.1) % 27=r.1 by omega]⟩
 have w (r:Fin 27):braidCoset27 g1 g1i g2 g2i g3 g3i r∈L:=by simpa using G h1A r
 have F {p z} (hp:p∈A3) (hz:z∈L):p*z∈L:=q_q _ hz fun _ ⟨k,e⟩=>
   e▸by rw[braidBasis648,←QT];exact G (E hp (QZ ⟨_,rfl⟩)) _
 refine vv (span_le.mpr fun _ ⟨k,e⟩=>e▸O (QZ ⟨_,rfl⟩) (by
   have n3 {t p} (ht:t∈N) (hp:p∈A3):t*p∈U:=
     xO (xO (hU0.symm.le (xO (by simpa using zB h1A ht hp))))
   have n3' {t x y} (ht:t∈N) (hx:x∈A3) (hy:y∈A3):t*x*y∈U:=(QT t x y).symm▸n3 ht (E hx hy)
   have nW {p} (hp:p∈A3):u*p∈U:=xO (xO (hU0.symm.le
     (xP (by simpa using zB h1A (QZ (s:={u}) rfl) hp))))
   have nW' {x y} (hx:x∈A3) (hy:y∈A3):u*x*y∈U:=(QT u x y).symm▸nW (E hx hy)
   generalize (⟨k.1 % 27,Nat.mod_lt k.1 (Nat.succ_pos 26)⟩:Fin 27)=r
   fin_cases r<;>dsimp only[braidCoset27]
   exacts [by simpa using n3 zr h1A,xO (xP (Ym h1A _)),
     xP (Ym h1A _),by simpa using n3 z4 h1A,n3 z4 v,n3' z4 v o,
     n3' z4 v n,n3 z4 m,n3' z4 m o,n3' z4 m n,
     by simpa[QT] using n3' z4 (E m o) m,by simpa using n3 z3 h1A,
     n3 z3 v,n3' z3 v o,n3' z3 v n,n3 z3 m,n3' z3 m o,
     n3' z3 m n,by simpa[QT] using n3' z3 (E m o) m,
     by simpa using nW h1A,nW o,nW n,nW' o v,nW' o m,nW' n v,nW' n m,
     by simpa[u,QT] using nW' (E o m) o])) ?_
 have P:A3*N*A3≤L:=by
   rw[Yx];intro q hq;refine q_B.mpr fun i p hp=> ?_
   change p*_*q∈L;rw[QT];refine F hp (q_q _ hq fun _ ⟨k,e⟩=>e▸ ?_)
   rw[braidBasis24,←QT,←uc _ (zL _) _ (zL i),QT];refine F (hu1A (zL _)) ?_
   generalize (⟨k.1 % 8,Nat.mod_lt _ (Nat.succ_pos 7)⟩:Fin 8)=j;fin_cases i
   · simpa[pow3,braidCoset27] using G (QZ ⟨⟨j.1,by omega⟩,by
       simp[braidBasis24,pow3,Nat.div_eq_of_lt j.2,Nat.mod_eq_of_lt j.2]⟩) 0
   · fin_cases j<;>simp only[pow3,braidCoset8,xp,←QT]
     exacts[w 3,w 4,w 7,w 5,w 6,w 8,w 9,w 10]
   · fin_cases j<;>simp only[pow3,braidCoset8,xp,←QT]
     exacts[w 11,w 12,w 15,w 13,w 14,w 16,w 17,w 18]
 have Q {t q} (ht:t∈N) (hq:q∈A3):t*q∈L:=P (by simpa using zB h1A ht hq)
 have J {q} (hq:q∈A3) (hL:u*q∈L):u*(g2i*q)∈L:=by
   have he:(Z*N ⊔ N*Z)*(R ∙ q)≤L:=by
     rw[Submodule.sup_mul];refine sup_le ?_ ?_<;>rw[q_I,mul_le]
     · intro _ y _ t;change _*q∈L;rw[QT];exact F (hu2A y) (Q t hq)
     · intro _ t _ y;change _*q∈L;rw[QT];exact Q t (E (hu2A y) hq)
   simpa[u,sub_mul,QT] using L.add_mem
     (he (QY (q_p P23) (QZ rfl))) (F m hL)
 have H {q} (hq:q∈A3) (hL:u*q∈L):u*(g2*q)∈L:=by
   rw[show u*(g2*q)=g3*(g2i*g3*g2)*q by simp[u,QT],Yg (q_M P23),← QT,← QT,h.sq]
   simp only[QU,xj,sub_mul,QW,xq]
   refine L.add_mem (L.sub_mem (L.smul_mem _ ?_) (L.smul_mem _ ?_)) (L.smul_mem _ ?_)
   · rw[y9 P23,QT,QT];exact F m (Q z4 (E v hq))
   · rw[QT];exact F v (Q z3 hq)
   · have hr:=P (q_O T (QY (YF P23) hq))
     rw[sub_mul,QW,QT g2] at hr;exact q_v (s3c⁻¹:Rˣ).1 hr (F v hL)
 have u1' (a:Fin 3):u*pow3 g1 g1i a∈L:=by
   fin_cases a<;>simp only[pow3,xp];exacts[w 19,w 20,w 21]
 have u8:u*1∈L:=by simpa[u,braidCoset27] using w 19
 have Y:u*(g1*g2)∈L:=QT u g1 g2▸w 22;have u7:u*(g1*g2i)∈L:=QT u g1 g2i▸w 23
 have u6:u*(g1i*g2)∈L:=QT u g1i g2▸w 24;have W:u*(g1i*g2i)∈L:=QT u g1i g2i▸w 25
 have u5:u*(g1*g2i*g1)∈L:=by simpa[u,braidCoset27,QT] using w 26
 have u12' (a b:Fin 3):u*(pow3 g1 g1i a*pow3 g2 g2i b)∈L:=by
   fin_cases b
   · simpa[pow3] using u1' a
   · fin_cases a;exacts[by simpa[pow3] using H h1A u8,Y,u6]
   · fin_cases a;exacts[by simpa[pow3] using J h1A u8,u7,W]
 have mp {x y z} (e:x=g2*y*z) (hA:y*z∈A3) (hL:u*(y*z)∈L):u*x∈L:=by
   rw[e,QT g2];exact H hA hL
 have mi {x y z} (e:x=g2i*y*z) (hA:y*z∈A3) (hL:u*(y*z)∈L):u*x∈L:=by
   rw[e,QT g2i];exact J hA hL
 have u121' (a b c:Fin 3):u*(pow3 g1 g1i a*pow3 g2 g2i b*pow3 g1 g1i c)∈L:=by
   fin_cases c
   · simpa[pow3] using u12' a b
   · fin_cases b
     · simpa[pow3] using q_q _ (h1.s1_um (zL a) z4) fun _ ⟨d,e⟩=>e▸u1' d
     · fin_cases a<;>dsimp only[pow3];exacts[(xq g2).symm▸H o (w 20),
         mp g (E o v) Y,mp (Yg P21) (E o m) u7]
     · fin_cases a<;>dsimp only[pow3];exacts[(xq g2i).symm▸J o (w 20),u5,mp (q_C P21) (E n m) W]
   · fin_cases b
     · simpa[pow3] using q_q _ (h1.s1_um (zL a) z3) fun _ ⟨d,e⟩=>e▸u1' d
     · fin_cases a<;>dsimp only[pow3];exacts[(xq g2).symm▸H n (w 21),mi (y9 P21) (E o v) Y,by
         let fL:A →ₗ[R] A:=⟨⟨(u* ·),xk u⟩,fun r x=>QV r u x⟩
         have hr:u*_∈L:=(show Z*u1*Z≤L.comap fL by
          simp only[u1,Z,q_B,Zf,Zq];intro k j i;have jk:=E (hu1A (zL j)) (hu2A (zL k));change u*_∈L
          fin_cases i<;>simp only[pow3,xq,QT]
          exacts[u12' j k,H jk (u12' j k),J jk (u12' j k)]) (YF P21)
         rw[mul_sub,QV] at hr
         exact q_v (s3c⁻¹:Rˣ).1 hr (H (E (E o m) o) u5)]
     · fin_cases a<;>dsimp only[pow3];exacts[(xq g2i).symm▸J n (w 21),
         mi (q_N P21) (E n v) u6,mi (yc P12) (E n m) W]
 refine sup_le (sup_le (hU0.le.trans (sup_le P ?_)) (q_I.mpr fun _ p=>G p 1))
   (q_I.mpr fun _ p=>G p 2)
 conv_lhs=>arg 2;rw[q_c P12]
 rw[Submodule.mul_sup];refine sup_le ?_ ?_<;>simp only[←QT,q_B,q_I]
 · intro k j i p hp;simp only[Zq,QT]
   exact F hp (by simpa[u,QT] using u121' i j k)
 · intro k p hp;simp only[Zq,QT];exact F hp
     (by simpa[u,QT] using J (E (E o m) (hu1A (zL k))) (u121' 1 2 k))
end Braid648
end CubicSpanning

section TangleSpanning
open Module (finrank Basis Finite)
open RingQuot (mkAlgHom liftAlgHom)
open MulOpposite (op unop)
open Complex (exp ofReal)
open List (ofFn finRange)
open Submodule
variable (R : Type*) [CommRing R] (a b c w : Rˣ) (mu delta : R)
/-- Explicit `1`-element spanning family of `H_{1,3}(R; a, b, c)`. -/
def cubicBasis1 : Fin 1 → CubicHeckeAlgebra R 1 a b c := fun _ => 1
open CubicHeckeAlgebra in
/-- Explicit `3`-element basis of `H_{2,3}`. -/
def cubicBasis3 : Fin 3 → CubicHeckeAlgebra R 2 a b c := pow3 (s R 2 a b c 0) (sInv R 2 a b c 0)
open CubicHeckeAlgebra in
/-- Explicit `24`-element basis of `H_{3,3}`. -/
def cubicBasis24 : Fin 24 → CubicHeckeAlgebra R 3 a b c :=
 braidBasis24 (s R 3 a b c 0) (sInv R 3 a b c 0) (s R 3 a b c 1) (sInv R 3 a b c 1)
open CubicHeckeAlgebra in
/-- Explicit `648`-element basis of `H_{4,3}`. -/
def cubicBasis648 : Fin 648 → CubicHeckeAlgebra R 4 a b c :=
 braidBasis648 (s R 4 a b c 0) (sInv R 4 a b c 0) (s R 4 a b c 1) (sInv R 4 a b c 1)
  (s R 4 a b c 2) (sInv R 4 a b c 2)
open CubicHeckeAlgebra in
private lemma q_w {n : ℕ} (i : Fin (n - 1)) :
 CubicPair R (sym1 (a:R) (b:R) (c:R)) (sym2 (a:R) (b:R) (c:R)) (a*b*c)
 (s R n a b c i) (sInv R n a b c i):=by
 refine⟨Ze i,Zs i,?_⟩
 have hc:=xw (· *sInv R n a b c i) (cubic (R:=R) (a:=a) (b:=b) (c:=c) i)
 rw[q_a,Xb] at hc;simp only[sub_mul,xj,QW,QU,xq,QT,Ze,xp,←xR] at hc ⊢;rw[←sub_eq_zero,←hc];abel
open CubicHeckeAlgebra in
/-- Universal spanning of `H_{1,3}, H_{2,3}, H_{3,3}, H_{4,3}` by `1, 3, 24, 648` elements. -/
theorem cubicHecke_span_le_four :
   Submodule.span R (Set.range (cubicBasis1 R a b c)) = ⊤ ∧
     Submodule.span R (Set.range (cubicBasis3 R a b c)) = ⊤ ∧
     Submodule.span R (Set.range (cubicBasis24 R a b c)) = ⊤ ∧
     Submodule.span R (Set.range (cubicBasis648 R a b c)) = ⊤ := by
 refine⟨q_k _ (QZ ⟨0,rfl⟩) fun | .s i | .sInv i=>i.elim0,?_,?_,?_⟩
 · have hp:=q_w R a b c (n:=2) 0
   exact q_k _ zr fun
    | .s i=>fun _=>by fin_cases i;exact hp.s1_um z4
    | .sInv i=>fun _=>by fin_cases i;exact hp.s1_um z3
 · obtain⟨_,h1,_,_,u_,_,v_,_,_⟩:=CubicPair.Za
    ⟨q_w R a b c (n:=3) 0,q_w R a b c (n:=3) 1,braid_rel (VC rfl)⟩
   exact q_k _ h1 fun
    | .s i=>fun _ h=>by
     fin_cases i;exacts[u_.le (QY z4 h),v_.le (QY z4 h)]
    | .sInv i=>fun _ h=>by
     fin_cases i;exacts[u_.le (QY z3 h),v_.le (QY z3 h)]
 · obtain⟨h1,hc⟩:=q_D (q_w R a b c (n:=4) 0) (q_w R a b c (n:=4) 1)
    (q_w R a b c (n:=4) 2) (braid_rel (VC rfl)) (braid_rel (VC rfl))
    (braid_comm (by decide))
   exact q_k _ h1 fun
    | .s i=>fun x h=>by fin_cases i;exacts[(hc x h).1,(hc x h).2.2.1,(hc x h).2.2.2.2.1]
    | .sInv i=>fun x h=>by
     fin_cases i;exacts[(hc x h).2.1,(hc x h).2.2.2.1,(hc x h).2.2.2.2.2]
/-- The `4` generator words `{1, g, g⁻¹, t}` of a single strand-pair tangle algebra. -/
def cupWord4 {A : Type*} [Ring A] (g gi t : A) : Fin 4 → A
 | 0 => 1 | 1 => g | 2 => gi | 3 => t
open QuarticTangleAlgebra in
/-- The `12` right cell-module basis words `B_{12}` in `{σ_1, σ_2, τ_1, τ_2}` of `T_4`. -/
def cellWord12 (R : Type*) [CommRing R] (a b c w : Rˣ) (mu delta : R) :
   Fin 12 → QuarticTangleAlgebra R 4 a b c w mu delta
 | 0 => 1 | 1 => σ R 4 a b c w mu delta 1 | 2 => σInv R 4 a b c w mu delta 1
 | 3 => σ R 4 a b c w mu delta 1 * σ R 4 a b c w mu delta 2
 | 4 => σ R 4 a b c w mu delta 1 * σInv R 4 a b c w mu delta 2
 | 5 => σInv R 4 a b c w mu delta 1 * σ R 4 a b c w mu delta 2
 | 6 => σInv R 4 a b c w mu delta 1 * σInv R 4 a b c w mu delta 2
 | 7 => σ R 4 a b c w mu delta 1 * σInv R 4 a b c w mu delta 2 * σ R 4 a b c w mu delta 1
 | 8 => τ R 4 a b c w mu delta 1
 | 9 => τ R 4 a b c w mu delta 1 * σ R 4 a b c w mu delta 2
 | 10 => τ R 4 a b c w mu delta 1 * σInv R 4 a b c w mu delta 2
 | 11 => τ R 4 a b c w mu delta 1 * τ R 4 a b c w mu delta 2
/-- Explicit `1`-element basis of `T_1`. -/
def tangleBasis1 : Fin 1 → QuarticTangleAlgebra R 1 a b c w mu delta := fun _ => 1
open QuarticTangleAlgebra in
/-- Explicit `4`-element basis `{1, σ_0, σ_0⁻¹, τ_0}` of `T_2`. -/
def tangleBasis4 : Fin 4 → QuarticTangleAlgebra R 2 a b c w mu delta :=
 cupWord4 (σ R 2 a b c w mu delta 0) (σInv R 2 a b c w mu delta 0) (τ R 2 a b c w mu delta 0)
open QuarticTangleAlgebra in
/-- Explicit `4`-element basis `{τ_0, τ_0 σ_1, τ_0 σ_1⁻¹, τ_0 τ_1}` of `τ_0 T_3`. -/
def cupRight3Basis : Fin 4 → QuarticTangleAlgebra R 3 a b c w mu delta := fun i =>
 τ R 3 a b c w mu delta 0 * cupWord4 (σ R 3 a b c w mu delta 1) (σInv R 3 a b c w mu delta 1)
  (τ R 3 a b c w mu delta 1) i
open QuarticTangleAlgebra in
/-- Explicit `16 = 4 · 4`-element basis `{u_i τ_0 u_j}` of the cup ideal `I_1(T_3)`. -/
def cupIdeal3Basis : Fin 16 → QuarticTangleAlgebra R 3 a b c w mu delta := fun k =>
 let u := cupWord4 (σ R 3 a b c w mu delta 1) (σInv R 3 a b c w mu delta 1)
  (τ R 3 a b c w mu delta 1)
 u ⟨k.1 / 4, Nat.div_lt_of_lt_mul k.2⟩ * τ R 3 a b c w mu delta 0 *
  u ⟨k.1 % 4, Nat.mod_lt k.1 (Nat.succ_pos 3)⟩
open QuarticTangleAlgebra in
/-- Explicit `40 = 24 + 16`-element basis of `T_3`. -/
def tangleBasis40 : Fin 40 → QuarticTangleAlgebra R 3 a b c w mu delta := fun k =>
 if h : k.1 < 24 then braidBasis24 (σ R 3 a b c w mu delta 0) (σInv R 3 a b c w mu delta 0)
  (σ R 3 a b c w mu delta 1) (σInv R 3 a b c w mu delta 1) ⟨k.1, h⟩
 else cupIdeal3Basis R a b c w mu delta
  ⟨k.1 - 24, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.2⟩
open QuarticTangleAlgebra in
/-- Explicit `16 = 4 · 4`-element basis `{u_i τ_0 τ_2 u_j}` of the double-cup ideal `I_0 ⊂ T_4`. -/
def doubleCup4Basis : Fin 16 → QuarticTangleAlgebra R 4 a b c w mu delta := fun k =>
 let u := cupWord4 (σ R 4 a b c w mu delta 1) (σInv R 4 a b c w mu delta 1)
  (τ R 4 a b c w mu delta 1)
 u ⟨k.1 / 4, Nat.div_lt_of_lt_mul k.2⟩ * (τ R 4 a b c w mu delta 0 * τ R 4 a b c w mu delta 2) *
  u ⟨k.1 % 4, Nat.mod_lt k.1 (Nat.succ_pos 3)⟩
open QuarticTangleAlgebra in
/-- Explicit `432 = 12 · 3 · 12`-element single-cup cellular family spanning `I_1 / I_0 ⊂ T_4`. -/
noncomputable def singleCup4Basis : Fin 432 → QuarticTangleAlgebra R 4 a b c w mu delta :=
  fun k => revElem (cellWord12 R a b c w mu delta ⟨k.1 / 36, Nat.div_lt_of_lt_mul k.2⟩) *
  τ R 4 a b c w mu delta 0 * pow3 (σ R 4 a b c w mu delta 2) (σInv R 4 a b c w mu delta 2)
   ⟨(k.1 % 36) / 12, Nat.div_lt_of_lt_mul (Nat.mod_lt k.1 (Nat.succ_pos 35))⟩ *
  cellWord12 R a b c w mu delta ⟨k.1 % 12, Nat.mod_lt k.1 (Nat.succ_pos 11)⟩
/-- Explicit `448 = 432 + 16`-element basis of the full cup ideal `I_1(T_4)`. -/
noncomputable def cupIdeal4Basis : Fin 448 → QuarticTangleAlgebra R 4 a b c w mu delta := fun k =>
 if h : k.1 < 432 then singleCup4Basis R a b c w mu delta ⟨k.1, h⟩
 else doubleCup4Basis R a b c w mu delta
  ⟨k.1 - 432, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.2⟩
open QuarticTangleAlgebra in
/-- Explicit `1096 = 648 + 432 + 16`-element cellular basis of `T_4(R; a, b, c, w, μ, δ)`. -/
noncomputable def tangleBasis1096 : Fin 1096 → QuarticTangleAlgebra R 4 a b c w mu delta := fun k =>
 if h : k.1 < 648 then braidBasis648 (σ R 4 a b c w mu delta 0) (σInv R 4 a b c w mu delta 0)
  (σ R 4 a b c w mu delta 1) (σInv R 4 a b c w mu delta 1)
  (σ R 4 a b c w mu delta 2) (σInv R 4 a b c w mu delta 2) ⟨k.1, h⟩
 else cupIdeal4Basis R a b c w mu delta
  ⟨k.1 - 648, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.2⟩
private def ZA : Submodule R (VH R 3 a b c w mu delta) :=
 span R (Set.range fun x=>QuarticTangleAlgebra.τ R 3 a b c w mu delta 0*x)
private lemma q_J {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {M : Submodule R A}
 {e r1 r2 r3 : R} {d c b a : A} (h1 : c ∈ M) (g : d ∈ M) (h2 : b ∈ M) (f : a ∈ M) :
 r1•c-e•d+r2•b+r3•a∈M:=
 M.add_mem (M.add_mem (M.sub_mem (M.smul_mem r1 h1) (M.smul_mem e g)) (M.smul_mem r2 h2))
  (M.smul_mem r3 f)
open QuarticTangleAlgebra in
private lemma q_z {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} {n : ℕ}
 {i j : Fin (n - 1)} (h : AdjIdx i j) {f : VH R n a b c w mu d → VH R n a b c w mu d}
 {M : Submodule R (VH R n a b c w mu d)}
 (hf : ∀ u v, f (u + v) = f u + f v) (hr : ∀ (r : R) u, f (r • u) = r • f u)
 (l : f (τ R n a b c w mu d i) ∈ M) (k : f (τ R n a b c w mu d i * σ R n a b c w mu d j) ∈ M)
 (g : f (τ R n a b c w mu d i * σInv R n a b c w mu d j) ∈ M)
 (e : f (τ R n a b c w mu d i * τ R n a b c w mu d j) ∈ M) :
 f (τ R n a b c w mu d i*σInv R n a b c w mu d j*σ R n a b c w mu d i)∈M∧
 f (τ R n a b c w mu d i*σ R n a b c w mu d j*σInv R n a b c w mu d i)∈M:=
 have hs (p q):f (p-q)=f p-f q:=by
  rw[sub_eq_add_neg,←neg_one_smul R q,hf,hr,neg_one_smul R (f q),←sub_eq_add_neg]
 ⟨by
    rw[←ZV h,QT (_*_),qe];simp only[QU,xk,
     mul_sub,QV,xp,ZV h,zY h,Z9 h,hf,hs,hr]
    exact q_J g e k l,
 by
   obtain⟨_,_,_,_,hq⟩:=q_S (R:=R) (a:=a) (b:=b) (c:=c) (w:=w)
    (mu:=mu) (delta:=d) i
   rw[←zY h,QT (_*_),hq];simp only[xk,mul_sub,QV,xp,ZV h,zY h,Z9 h,hf,hs,hr];exact q_J g e k l⟩
open QuarticTangleAlgebra in
private lemma qv {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} {n : ℕ}
 {M : Submodule R (VH R n a b c w mu d)} (hs : ∀ i m, m ∈ M → m * σ R n a b c w mu d i ∈ M)
 (e : ∀ i m, m ∈ M → m * σInv R n a b c w mu d i ∈ M)
 (ht : ∀ i m, m ∈ M → m * τ R n a b c w mu d i ∈ M) {m : VH R n a b c w mu d} (hm : m ∈ M)
 (x : VH R n a b c w mu d) : m * x ∈ M :=
 let N:Submodule R (VH R n a b c w mu d):=
  { carrier:={y | ∀ z∈M,z*y∈M},zero_mem':=fun z _=>(Xc z).symm▸M.zero_mem
    add_mem':=fun {u v} p q z hz=>xk z u v▸M.add_mem (p z hz) (q z hz)
    smul_mem':=fun r {u} p z hz=>QV r z u▸M.smul_mem r (p z hz)}
 (show x∈N from Yr N (fun z hz=>(xp z).symm▸hz)
  (fun i _ p z hz=>QT z _ _▸hs i _ (p z hz))
  (fun i _ p z hz=>QT z _ _▸e i _ (p z hz))
  (fun i _ p z hz=>QT z _ _▸ht i _ (p z hz))▸mem_top) m hm
open QuarticTangleAlgebra in
private lemma q_E {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} {n : ℕ}
 {M : Submodule R (VH R n a b c w mu d)}
 (q : VH R n a b c w mu d) {p m : Fin (n - 1)} (e : AdjIdx p m)
 (he : ∀ j, q * (τ R n a b c w mu d p * cupWord4 (σ R n a b c w mu d m)
 (σInv R n a b c w mu d m) (τ R n a b c w mu d m) j) ∈ M) (j : Fin 4) :
 let k:=q*(τ R n a b c w mu d p*cupWord4 (σ R n a b c w mu d m)
 (σInv R n a b c w mu d m) (τ R n a b c w mu d m) j)
 k*σ R n a b c w mu d p∈M∧k*σInv R n a b c w mu d p∈M∧
 k*τ R n a b c w mu d p∈M∧k*σ R n a b c w mu d m∈M∧
 k*σInv R n a b c w mu d m∈M∧k*τ R n a b c w mu d m∈M:=by
 let h:=τ R n a b c w mu d p;have g:q*h∈M:=by simpa[cupWord4] using he 0
 have l:=q_z e (f:=(q* ·)) (xk q) (fun r u=>QV r q u)
   g (he 1) (he 2) (he 3)
 have i (r:R) {z} (hz:z∈M):r•z∈M:=M.smul_mem r hz
 refine⟨?_,?_,?_,?_,?_,?_⟩<;>fin_cases j<;>simp only[cupWord4,xp,QT]
 exacts [by rw[Zb,QV];exact i _ g,
   by rw[←QT h,qt e];exact he 3,by rw[←QT h];exact l.1,
   by rw[←QT h,ZV e];exact he 2,by rw[ZD,QV];exact i _ g,
   by rw[←QT h];exact l.2,
   by rw[←QT h,←ZV e,QT,zl,xp];exact he 3,
   by rw[←QT h,zY e];exact he 1,by rw[yX,QV];exact i _ g,
   by rw[←QT h,yy e,QV];exact i _ g,
   by rw[←QT h,Z8 e,QV];exact i _ g,
   by rw[←QT h,Z9 e];exact g,he 1,
   by rw[qe];simp only[QU,xk,mul_sub,QV,
        xp];exact q_J (he 1) g (he 2) (he 3),
   by rw[zn,xp];exact g,
   by rw[Zb,QV,QV];exact i _ (he 3),he 2,
   by rw[zl,xp];exact g,
   by obtain⟨_,_,_,_,hq⟩:=q_S (R:=R) (a:=a) (b:=b) (c:=c) (w:=w)
        (mu:=mu) (delta:=d) m
      rw[hq];simp only[xk,mul_sub,QV,xp]
      exact q_J (he 1) g (he 2) (he 3),
   by rw[ZD,QV,QV];exact i _ (he 3),he 3,
   by rw[Zi,QV,QV];exact i _ (he 3),
   by rw[yl,QV,QV];exact i _ (he 3),
   by rw[yX,QV,QV];exact i _ (he 3)]
private lemma zJ : ZA R a b c w mu delta =
 vT R (Set.range (cupRight3Basis R a b c w mu delta)):=by
 let M:=span R (Set.range (cupRight3Basis R a b c w mu delta))
 have hc:=q_E (M:=M) 1 (VC rfl)
  fun j=>by simpa[cupRight3Basis] using (QZ ⟨j,rfl⟩:_∈M)
 simp only[xq] at hc
 refine vv (span_le.mpr fun _ ⟨x,e⟩=>e▸qv (M:=M)
  (fun i _ m=>q_u _ m fun _ ⟨j,e⟩=>e▸by
   fin_cases i;exacts[(hc j).1,(hc j).2.2.2.1])
  (fun i _ m=>q_u _ m fun _ ⟨j,e⟩=>e▸by
   fin_cases i;exacts[(hc j).2.1,(hc j).2.2.2.2.1])
  (fun i _ m=>q_u _ m fun _ ⟨j,e⟩=>e▸by
   fin_cases i;exacts[(hc j).2.2.1,(hc j).2.2.2.2.2])
  (by simpa[cupRight3Basis,cupWord4] using (QZ ⟨0,rfl⟩:_∈M)) x)
  (span_le.mpr fun _ ⟨_,e⟩=>e▸QZ ⟨_,rfl⟩)
open QuarticTangleAlgebra in
private lemma q_Q :
 let I:=span R (Set.range (cupIdeal3Basis R a b c w mu delta))
 (∀ i:Fin 2,τ R 3 a b c w mu delta i∈I)∧∀ x y,y∈I->x*y∈I∧y*x∈I:=by
 intro I
 let u:=cupWord4 (σ R 3 a b c w mu delta 1) (σInv R 3 a b c w mu delta 1)
   (τ R 3 a b c w mu delta 1)
 have hm:∀ i j:Fin 4,u i*τ R 3 a b c w mu delta 0*u j∈I:=fun i j=>
   QZ ⟨⟨i.1*4+j.1,by omega⟩,by
     simp[cupIdeal3Basis,u,show (i.1*4+j.1) / 4=i.1 by omega,show (i.1*4+j.1) % 4=j.1 by omega]⟩
 have g:∀ i,z7 (u i)=u i:=fun i=>by fin_cases i<;>simp[u,cupWord4,zH,Zw,zS,zE]
 have d:∀ z∈I,z7 z∈I:=fun _ hz=>q_x z7 Z4 zU
   zT hz fun _ ⟨k,e⟩=>e▸by
     simpa[cupIdeal3Basis,u,g,zg,zE,QT] using hm ⟨k.1 % 4,
      by omega⟩ ⟨k.1 / 4,by omega⟩
 have l:∀ y∈I,∀ x,y*x∈I:=fun _ hy x=>q_u x hy fun _ ⟨k,e⟩=>e▸by
   simp only[cupIdeal3Basis,QT]
   have h : τ R 3 a b c w mu delta 0*(u ⟨k.1 % 4,by omega⟩*x) ∈
       span R (Set.range (cupRight3Basis R a b c w mu delta)):=
     (zJ R a b c w mu delta).le (QZ ⟨u ⟨k.1 % 4,by omega⟩*x,rfl⟩)
   exact q_q _ h fun _ ⟨j,ej⟩=>ej▸by
     simpa[cupRight3Basis,u,QT] using hm ⟨k.1 / 4,by omega⟩ j
 have m:∀ y∈I,∀ x,x*y∈I:=fun y hy x=>by
   simpa[zg,Z7] using d _ (l _ (d y hy) (z7 x))
 have f:τ R 3 a b c w mu delta 0∈I:=by simpa[u,cupWord4] using hm 0 0
 exact⟨fun i=>by
     fin_cases i;exacts[f,by
      change τ R 3 a b c w mu delta 1∈I
      rw[←Z9 (j:=0) (Or.inr rfl)];exact l _ (m _ f _) _],
   fun x y hy=>⟨m y hy x,l y hy x⟩⟩
open QuarticTangleAlgebra in
private lemma ZR :
 let I0:=vT R (Set.range (doubleCup4Basis R a b c w mu delta))
 QuarticTangleAlgebra.τ R 4 a b c w mu delta 0* QuarticTangleAlgebra.τ R 4 a b c w mu delta 2∈I0∧
 (∀ x y,y∈I0->x*y∈I0∧y*x∈I0):=by
 intro I0;let g:=τ R 4 a b c w mu delta 0;let f:=τ R 4 a b c w mu delta 2
 let u:=cupWord4 (σ R 4 a b c w mu delta 1) (σInv R 4 a b c w mu delta 1)
   (τ R 4 a b c w mu delta 1)
 have hm:∀ i j:Fin 4,u i*(g*f)*u j∈I0:=fun i j=>
   QZ ⟨⟨i.1*4+j.1,by omega⟩,by
     simp[doubleCup4Basis,u,g,f,show (i.1*4+j.1) / 4=i.1 by omega,
       show (i.1*4+j.1) % 4=j.1 by omega]⟩
 have h:g*f=f*g:=zW (VC (by decide))
 let M0:=span R (Set.range fun j=>g*f*u j)
 have d:=q_E (M:=M0) g (p:=2) (m:=1) (VD rfl)
   fun j=>by simpa[←QT] using (QZ ⟨j,rfl⟩:g*f*u j∈M0)
 have l:=q_E (M:=M0) f (p:=0) (m:=1) (VC rfl)
   fun j=>by rw[←QT];exact h▸(QZ ⟨j,rfl⟩:g*f*u j∈M0)
 simp only[←QT] at l d;simp only[show f*τ R 4 a b c w mu delta 0=g*f from
   h.symm] at l
 have r:∀ y∈I0,∀ x,y*x∈I0:=fun _ hy x=>q_u x hy fun _ ⟨k,ek⟩=>ek▸by
   rw[doubleCup4Basis,QT,QT,←QT (g*f)]
   have q:g*f*u ⟨k.1 % 4,by omega⟩*x∈M0:=qv (M:=M0)
     (fun i _ hz=>q_u _ hz fun _ ⟨j,e⟩=>e▸by
       fin_cases i;exacts[(l j).1,(d j).2.2.2.1,(d j).1])
     (fun i _ hz=>q_u _ hz fun _ ⟨j,e⟩=>e▸by
       fin_cases i;exacts[(l j).2.1,(d j).2.2.2.2.1,(d j).2.1])
     (fun i _ hz=>q_u _ hz fun _ ⟨j,e⟩=>e▸by
       fin_cases i;exacts[(l j).2.2.1,(d j).2.2.2.2.2,(d j).2.2.1])
     (QZ ⟨⟨k.1 % 4,by omega⟩,rfl⟩) x
   exact q_q _ q fun _ ⟨j,ej⟩=>by
     rw[←ej];simpa[QT] using hm ⟨k.1 / 4,by omega⟩ j
 have o:∀ i,z7 (u i)=u i:=fun i=>by fin_cases i<;>simp[u,cupWord4,zH,Zw,zS,zE]
 have n:∀ z∈I0,z7 z∈I0:=fun _ hz=>q_x z7 Z4 zU
   zT hz fun _ ⟨k,ek⟩=>ek▸by
     change z7 (u _*(g*f)*u _)∈I0
     simpa[g,f,o,zg,zE,← h,QT] using hm ⟨k.1 % 4,by omega⟩ ⟨k.1 / 4,
      by omega⟩
 exact⟨by simpa[u,cupWord4] using hm 0 0,fun x y hy=>
   ⟨by simpa[zg,Z7] using n _ (r _ (n y hy) (z7 x)),r y hy x⟩⟩
private lemma q_A {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
 (f : A →ₐ[R] B) (c a d b : A) (k : Fin 24) :
 f (braidBasis24 c a d b k)=braidBasis24 (f c) (f a) (f d) (f b) k:=by
 simp only[braidBasis24,xl,show ∀ p,f (pow3 c a p)=pow3 (f c) (f a) p from
  fun p=>by fin_cases p<;>simp[pow3],show ∀ p,f (braidCoset8 c a d b p) =
    braidCoset8 (f c) (f a) (f d) (f b) p from
    fun p=>by fin_cases p<;>simp[braidCoset8]]
open QuarticTangleAlgebra in
private lemma q_t.{u} {R : Type u} [CommRing R] {a b c w : Rˣ} {mu d : R} {n : ℕ}
 {ι : Type*} {I : Submodule R (VH R n a b c w mu d)}
 (hτ : ∀ i, τ R n a b c w mu d i ∈ I) (h : ∀ x y, y ∈ I → x * y ∈ I ∧ y * x ∈ I)
 (B : ι → VH R n a b c w mu d) (g : ∀ (Q : Type u) [Ring Q] [Algebra R Q]
 (f : VH R n a b c w mu d →ₐ[R] Q),
 (∀ i, CubicPair R (sym1 (a : R) (b : R) (c : R)) (sym2 (a : R) (b : R) (c : R)) (a * b * c)
 (f (σ R n a b c w mu d i)) (f (σInv R n a b c w mu d i))) →
 let Mq := span R (Set.range fun k => f (B k))
 (1 : Q) ∈ Mq ∧ ∀ i y, y ∈ Mq → f (σ R n a b c w mu d i) * y ∈ Mq ∧
 f (σInv R n a b c w mu d i) * y ∈ Mq) : span R (Set.range B) ⊔ I = ⊤ := by
 let J:TwoSidedIdeal (VH R n a b c w mu d):=
   TwoSidedIdeal.mk' (I:Set _) I.zero_mem (fun {_ _}=>I.add_mem) (fun {_}=>I.neg_mem)
     (fun {x _} hy=>(h x _ hy).1) (fun {_ y} hx=>(h y _ hx).2)
 let o:Algebra R J.ringCon.Quotient:=(J.ringCon.mk'.comp (aM R _)).toAlgebra'
   fun r=>Quotient.ind fun u=>xw J.ringCon.mk' (Algebra.commutes r u)
 let f:VH R n a b c w mu d →ₐ[R] J.ringCon.Quotient:=
   {J.ringCon.mk' with commutes':=fun _=>rfl}
 have m:∀ x∈I,f x=0:=fun x hx=>
   Quotient.sound ((TwoSidedIdeal.rel_iff J x 0).mpr (by simpa[J] using hx))
 have j:∀(r:R) x,f (r•x)= @HSMul.hSMul R _ _ (@instHSMul _ _ o.toSMul) r (f x):=
   fun r x=>by rw[XO,xl,f.commutes];rfl
 obtain⟨h1q,hsq⟩:=g J.ringCon.Quotient f fun i=>
   ⟨by rw[← xl,zl,vN],by rw[← xl,zn,vN],by
     have q: @HSMul.hSMul R _ _ (@instHSMul _ _ o.toSMul) (mu*(w⁻¹:Rˣ).1) 0=0:=by
       rw[←vO f,←j,smul_zero,vO]
     rw[←xl,qe]
     simp only[xm,xn,j,f.commutes,m _ (hτ i),q,Xd]⟩
 let Mq:=span R (Set.range fun k=>f (B k))
 have l:Mq.comap f.toLinearMap=⊤:=zI _ (by simpa using h1q)
   (fun i y hy=>by change f (_*y)∈Mq;rw[xl];exact (hsq i _ hy).1)
   (fun i y hy=>by change f (_*y)∈Mq;rw[xl];exact (hsq i _ hy).2)
   (fun i y _=>by change f (_*y)∈Mq;rw[xl,m _ (hτ i),Xb];exact Mq.zero_mem)
 refine eq_top_iff.mpr fun x _=> ?_
 obtain⟨b0,hb0,heb⟩:∃ b0∈span R (Set.range B),f b0=f x:=
   ZT (p:=fun y=>∃ b0∈span R (Set.range B),f b0=y)
     (show f x∈Mq from (mem_comap (f:=f.toLinearMap)).mp (l.symm▸mem_top))
     (fun _ ⟨k,e⟩=>⟨B k,QZ ⟨k,rfl⟩,e⟩) ⟨0,zero_mem _,vO f⟩
     (fun _ _ ⟨b1,h1,e1⟩ ⟨b2,h2,e2⟩=>⟨b1+b2,add_mem h1 h2,by rw[xm,e1,e2]⟩)
     (fun r _ ⟨b1,h1,e1⟩=>⟨r•b1,smul_mem _ r h1,(j r b1).trans (xw _ e1)⟩)
 have hd:x-b0∈I:=by
   simpa[J] using (TwoSidedIdeal.rel_iff J x b0).mp (Quotient.exact heb.symm)
 simpa using add_mem (xO hb0) (xP hd)
open QuarticTangleAlgebra CubicPair in
private lemma q_H :
 let I1:=span R (Set.range (cupIdeal4Basis R a b c w mu delta))
 (∀ i:Fin 3,τ R 4 a b c w mu delta i∈I1)∧∀ x y,y∈I1->x*y∈I1∧y*x∈I1:=by
 intro I1;let E:=σ R 4 a b c w mu delta 0;let ud:=σInv R 4 a b c w mu delta 0
 let h:=τ R 4 a b c w mu delta 0;let s1:=σ R 4 a b c w mu delta 1
 let O:=σInv R 4 a b c w mu delta 1;let s:=τ R 4 a b c w mu delta 1
 let s2:=σ R 4 a b c w mu delta 2;let d:=σInv R 4 a b c w mu delta 2
 let N:=τ R 4 a b c w mu delta 2;let v:=cellWord12 R a b c w mu delta
 let T:VH R 3 a b c w mu delta →ₐ[R]
     VH R 4 a b c w mu delta:=shift
 let S3:=span R (Set.range T);have U9:(1:VH R 4 a b c w mu delta)∈S3:=QZ ⟨1,vN T⟩
 have uz:∀{x y},x∈S3->y∈S3->x*y∈S3:=fun hx hy=>q_u _ hx
   fun _ ⟨u,eu⟩=>eu▸q_q _ hy fun _ ⟨u',e⟩=>e▸QZ ⟨u*u',xl T u u'⟩
 have uv:s1∈S3:=QZ ⟨σ R 3 a b c w mu delta 0,yG 0⟩
 have U:O∈S3:=QZ ⟨σInv R 3 a b c w mu delta 0,ZI 0⟩;have ur:s∈S3:=QZ ⟨τ R 3 a b c w mu delta 0,Y2 0⟩
 have J:s2∈S3:=QZ ⟨σ R 3 a b c w mu delta 1,yG 1⟩;have o:d∈S3:=QZ ⟨σInv R 3 a b c w mu delta 1,ZI 1⟩
 have un:N∈S3:=QZ ⟨τ R 3 a b c w mu delta 1,Y2 1⟩;let P:=span R {x|∃ r j,x=pow3 s2 d r*v j}
 let Q:=span R {x|∃ y,x=N*y}
 have Ue:S3≤P ⊔ Q:=by
   have hP:∀ r j,pow3 s2 d r*v j∈P ⊔ Q:=fun r j=>xO (QZ ⟨r,j,rfl⟩)
   obtain⟨ht3,hI3⟩:=q_Q R a b c w mu delta
   have Ud:=q_t ht3 hI3 (braidBasis24 (σInv R 3 a b c w mu delta 1)
       (σ R 3 a b c w mu delta 1) (σInv R 3 a b c w mu delta 0) (σ R 3 a b c w mu delta 0))
     fun _ _ _ f hp=>by
       obtain⟨_,h1q,_,_,v_,_,u_,_,_⟩:=Za (q_L ⟨hp 1,hp 0,
         by simpa[xl] using xw f (braid_rel (VD rfl))⟩)
       simpa only[funext (q_A f _ _ _ _)] using ⟨h1q,fun i _ hy=>by
         fin_cases i
         exacts[⟨u_.le (QY z3 hy),u_.le (QY z4 hy)⟩,⟨v_.le (QY z3 hy),v_.le (QY z4 hy)⟩]⟩
   refine span_le.mpr ?_;rintro _ ⟨u,rfl⟩
   rcases mem_sup.mp (show u∈_ from Ud▸mem_top) with ⟨b1,hb1,i1,hi1,rfl⟩;rw[xm];refine add_mem ?_ ?_
   · refine q_x T (vO T) (xm T) (V8 T) hb1 ?_;rintro _ ⟨k,rfl⟩
     rw[q_A T,yG 0,ZI 0,yG 1,ZI 1];change pow3 d s2 _*braidCoset8 d s2 O s1 _∈P ⊔ Q
     generalize (⟨k.1 / 8,by omega⟩:Fin 3)=q
     generalize (⟨k.1 % 8,Nat.mod_lt _ (Nat.succ_pos 7)⟩:Fin 8)=j
     rw[show pow3 d s2 q=pow3 s2 d (![0,2,1] q) by fin_cases q<;>rfl]
     fin_cases j<;>simp only[braidCoset8]
     exacts[hP _ 0,hP _ 2,hP _ 1,hP _ 6,hP _ 5,hP _ 4,hP _ 3,
       by simpa[v,cellWord12,QT] using hP _ 7]
   · refine q_x T (vO T) (xm T) (V8 T) hi1 ?_;rintro _ ⟨k,rfl⟩
     simp only[cupIdeal3Basis,xl];have uw:T (τ R 3 a b c w mu delta 0)=s:=Y2 0
     have hu:∀ m,T (cupWord4 (σ R 3 a b c w mu delta 1) (σInv R 3 a b c w mu delta 1)
         (τ R 3 a b c w mu delta 1) m)=cupWord4 s2 d N m:=
       fun m=>by fin_cases m<;>simp[T,cupWord4,s2,d,N,Zg,yG,ZI,Y2]
     rw[uw,hu,hu]
     generalize (⟨k.1 / 4,by omega⟩:Fin 4)=i
     generalize (⟨k.1 % 4,Nat.mod_lt _ (Nat.succ_pos 3)⟩:Fin 4)=j
     have hs:∀ r,pow3 s2 d r*(s*cupWord4 s2 d N j)∈P ⊔ Q:=fun r=>by
       fin_cases j<;>simp only[cupWord4]
       exacts[by simpa[v,cellWord12] using hP r 8,hP r 9,hP r 10,hP r 11]
     fin_cases i<;>simp only[cupWord4,xq,QT]
     exacts[by rw[←xq (s*_)];exact hs 0,hs 1,hs 2,xP (QZ ⟨_,rfl⟩)]
 let M1:=span R {z|∃ y∈S3,z=h*y};have L:∀{y},y∈S3->h*y∈M1:=fun hy=>QZ ⟨_,hy,rfl⟩
 have u5:h∈M1:=by simpa using L U9
 have ut:∀{z y},z∈M1->y∈S3->z*y∈M1:=fun hz hy=>
   q_u _ hz fun _ ⟨_,hy',e⟩=>e▸by rw[QT];exact L (uz hy' hy)
 obtain⟨ht02,hI0⟩:=ZR R a b c w mu delta
 let I0:=span R (Set.range (doubleCup4Basis R a b c w mu delta))
 have ul:I0≤I1:=span_le.mpr fun _ ⟨k,e⟩=>e▸QZ
   ⟨⟨432+k.1,by omega⟩,by simp[cupIdeal4Basis,show ¬432+k.1 < 432 by omega]⟩
 have W:FarIdx (n:=4) 0 2:=VC (by decide)
 have l:AdjIdx (n:=4) 0 1:=VC rfl;have t:AdjIdx (n:=4) 1 2:=VC rfl
 have uc:s2*E=E*s2:=(braid_comm (by decide)).symm;have G:d*E=E*d:=q_r (zl 2) (zn 2) uc
 have Ua:N*E=E*N:=(zN W).symm;have H:s2*h=h*s2:=zN W.symm;have F:d*h=h*d:=q_r (zl 2) (zn 2) H
 have V:∀ r,pow3 s2 d r*h=h*pow3 s2 d r:=fun r=>by
   fin_cases r;exacts[by simp[pow3],H,F]
 have u8 (r) {z} (hz:z∈M1):pow3 s2 d r*z∈M1:=q_q _ hz fun _ ⟨_,hy,e⟩=>
   e ▸ by rw[← QT,V,QT]
          exact L (uz (by fin_cases r;exacts[U9,J,o]) hy)
 let TP:=span R {z|∃ r j,z=h*(pow3 s2 d r*v j)}
 have u7:∀ y,h*(N*y)∈M1 ⊔ I0:=
   fun y=>xP (by rw[←QT];exact (hI0 y _ ht02).2)
 have U7:M1 ⊔ I0≤TP ⊔ I0:=sup_le (span_le.mpr fun _ ⟨y,hy,e⟩=>e▸by
   rcases mem_sup.mp (Ue hy) with ⟨p,hp,q,hq,rfl⟩;rw[xk]
   exact add_mem (q_q h hp fun _ ⟨r,j,ep⟩=>ep▸xO (QZ ⟨r,j,rfl⟩))
     (q_q h hq fun _ ⟨_,eq⟩=>eq▸xP (by
       rw[←QT];exact (hI0 _ _ ht02).2))) le_sup_right
 have uj:∀ g,(∀ j,h*v j*g∈M1 ⊔ I0)->∀ z∈M1 ⊔ I0,z*g∈M1 ⊔ I0:=
   fun g hg z hz=>by
     rcases mem_sup.mp (U7 hz) with ⟨p,hp,i,hi,rfl⟩
     rw[xj];refine add_mem (q_u g hp fun _ ⟨r,j,e⟩=>e▸ ?_)
       (xP (hI0 g i hi).2)
     rw[←QT,←V,QT (pow3 s2 d r),QT (pow3 s2 d r)];rcases mem_sup.mp (hg j) with ⟨m',hm',i',hi',he⟩
     rw[←he,xk];exact add_mem (xO (u8 r hm')) (xP (hI0 _ i' hi').1)
 have Y:∀ z∈M1 ⊔ I0,z*E∈M1 ⊔ I0:=uj E fun j=>xO (by
   have h1:h*s1*E∈M1:=by
     rw[show h*s1*E=h*s from qt l];exact L ur
   have h2:h*O*E∈M1:=(q_z l (f:=id) (fun _ _=>rfl) (fun _ _=>rfl)
     u5 (L uv) (L U) (L ur)).1
   have h8:h*s*E∈M1:=by
     rw[show h*s*E=h*O from ZV l];exact L U
   have sr:∀{x y},h*x*E∈M1->y∈S3->y*E=E*y->h*(x*y)*E∈M1:=
     fun {_ y} hx hy hc=>by rw[←QT,QT _ y,hc,←QT];exact ut hx hy
   fin_cases j<;>simp only[v,cellWord12]
   exacts [by rw[xp,Zb];exact M1.smul_mem _ u5,h1,h2,sr h1 J uc,sr h1 o G,
     sr h2 J uc,sr h2 o G,by
       have he:h*(s1*d*s1)*E=h*(s*d*s1)*E*O:=by
         calc _=h*s1*d*(s1*E*s1)*O:=by simp[s1,O,QT,zl]
           _=(h*s1*E)*d*s1*E*O:=by
               rw[braid_rel (Or.inr rfl)];simp only[QT];rw[←QT d E,G,QT]
           _=_:=by rw[qt l];simp[h,s,QT]
       rw[he];refine ut (q_z t (f:=fun z=>h*z*E)
         (fun p q=>by simp[xk,xj]) (fun r p=>by simp) h8
         (by simpa[QT] using sr h8 J uc) (by simpa[QT] using sr h8 o G)
         (by simpa[QT] using sr h8 un Ua)).1 U,h8,sr h8 J uc,sr h8 o G,sr h8 un Ua])
 have uk:∀ z∈M1 ⊔ I0,z*h∈M1 ⊔ I0:=uj h fun j=>by
   have e0:h∈M1 ⊔ I0:=xO u5
   have sr:∀{x y} {r:R},h*x*h=r•h->y∈S3->y*h=h*y →
       h*(x*y)*h∈M1 ⊔ I0:=fun {_ y _} hx hy hc=>by
     rw[←QT,QT _ y,hc,←QT,hx,QW];exact smul_mem _ _ (xO (L hy))
   have ha':h*s*h=(1:R)•h:=(Z9 l).trans (vF R h).symm
   fin_cases j<;>simp only[v,cellWord12]
   exacts [by rw[xp,yX];exact smul_mem _ _ e0,by rw[yy l];exact smul_mem _ _ e0,
     by rw[Z8 l];exact smul_mem _ _ e0,sr (yy l) J H,sr (yy l) o F,sr (Z8 l) J H,sr (Z8 l) o F,by
       have uy:h*d*s*h∈M1 ⊔ I0:=by
         rw[←F,QT d,QT d,Z9 l];exact xO (u8 2 u5)
       have he:h*(s1*d*s1)*h=(h*s1*ud)*(d*s*h):=by
         rw[show h*(s1*d*s1)*h=h*(s1*d)*(s1*h) by simp[s1,QT],← ZO l];simp only[QT]
         rw[←QT d ud,(q_r (zl 0) (zn 0) G.symm).symm,QT]
       have k3 (x y):h*x*(y*s*h)=h*(x*y*s)*h:=by simp[QT]
       have k3' (x y):h*x*(y*(s*h))=h*(x*y*s)*h:=by simp[QT]
       rw[he];refine (q_z l (f:=(· *(d*s*h))) (fun p q=>xj p q _)
         (fun r p=>QW r p _) (by simpa[QT] using uy) ?_ ?_ ?_).2
       · rw[show h*(σ R 4 a b c w mu delta 1)*(d*s*h)=
             h*(s1*s1)*(N*(s*h)) by
           dsimp only[d,s,h,s1,N];rw[←Yp t];simp[QT],qe]
         simp only[QU,xk,mul_sub,xj,sub_mul,QV,QW,xp,k3'];refine q_J ?_ (u7 (s*h)) ?_ ?_
         · rw[Yp t];simpa[d,s,QT] using uy
         · rw[ZO t,←QT,←H,QT s2,QT s2,Z9 l]
           exact xO (u8 1 u5)
         · rw[Z9 t,Z9 l];exact e0
       · rw[k3,Zh t];simpa[QT] using u7 _
       · rw[k3,Z8 t,QV,QW,Z9 l]
         exact smul_mem _ _ e0,
     by rw[Z9 l];exact e0,sr ha' J H,sr ha' o F,by
       rw[←QT,QT _ N,zW W.symm,←QT,Z9 l]
       simpa using u7 1]
 have us:∀ z∈M1 ⊔ I0,z*ud∈M1 ⊔ I0:=fun z hz=>by
   have ux:=xw (((a*b*c)⁻¹:Rˣ).1• ·)
     (qe (R:=R) (n:=4) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta) 0)
   simp only[QU,vH,smul_sub,vK,←xR,
     inv_mul_cancel,Units.val_one,vF] at ux
   have h1:=xw (z* ·) ux;simp only[xk,mul_sub,QV,xp,←QT] at h1
   rw[show z*ud=_ from eq_sub_of_add_eq' (eq_sub_of_add_eq h1.symm)]
   exact sub_mem (sub_mem (smul_mem _ _ (Y _ (Y z hz))) (smul_mem _ _ (uk z hz)))
     (sub_mem (smul_mem _ _ (Y z hz)) (smul_mem _ _ hz))
 have Z:∀{g},g∈S3->∀ z∈M1 ⊔ I0,z*g∈M1 ⊔ I0:=fun hg _ hz=>by
   rcases mem_sup.mp hz with ⟨_,hm,_,hi,rfl⟩
   rw[xj];exact add_mem (xO (ut hm hg)) (xP (hI0 _ _ hi).2)
 have U6:∀ x,h*x∈TP ⊔ I0:=fun x=>U7 (qv
   (fun i=>by fin_cases i;exacts[Y,Z uv,Z J])
   (fun i=>by fin_cases i;exacts[us,Z U,Z o])
   (fun i=>by fin_cases i;exacts[uk,Z ur,Z un]) (xO u5) x)
 have Ub:∀ i r j,z7 (v i)*h*pow3 s2 d r*v j∈I1:=fun i r j=>
   QZ ⟨⟨i.1*36+r.1*12+j.1,by omega⟩,by
     simp[cupIdeal4Basis,singleCup4Basis,Zv,v,h,s2,d,show i.1*36+r.1*12+j.1 < 432 by omega,
       show (i.1*36+r.1*12+j.1) / 36=i.1 by omega,show (i.1*36+r.1*12+j.1) % 36 / 12=r.1 by omega,
       show (i.1*36+r.1*12+j.1) % 12=j.1 by omega]⟩
 have U8:I1=span R {z|∃ x y,z=x*h*y}:=by
   apply vv
   · refine span_le.mpr ?_;rintro _ ⟨k,rfl⟩;simp only[cupIdeal4Basis];split_ifs
     · exact QZ ⟨z7 (v ⟨k.1 / 36,_⟩)*pow3 s2 d ⟨k.1 % 36 / 12,_⟩,v ⟨k.1 % 12,_⟩,
         by
          simp only[singleCup4Basis,Zv,v,h,s2,d,QT];rw[←QT h,←V,QT]⟩
     · exact QZ ⟨_,_,by simp only[doubleCup4Basis,QT];rfl⟩
   · refine span_le.mpr ?_;rintro _ ⟨x,y,rfl⟩
     rcases mem_sup.mp (U6 (z7 x)) with ⟨p,hp,i,hi,he⟩
     rw[show x*h=z7 p+z7 i by simpa[h,zU,zg,zE,Z7] using (xw z7 he).symm,xj]
     refine I1.add_mem ?_ (ul (q_x (fun z=>z7 z*y) (by simp[Z4])
       (fun a b=>by simp[zU,xj]) (fun r a=>by simp[zT]) hi fun _ ⟨k,ek⟩=>ek ▸
         (hI0 y _ (by rw[doubleCup4Basis,zg,zg,zg,zE,zE,zW W.symm]
                      exact (hI0 _ _ (hI0 _ _ ht02).2).1)).2))
     refine q_x (fun z=>z7 z*y) (by simp[Z4]) (fun a b=>by simp[zU,xj])
       (fun r a=>by simp[zT]) hp fun _ ⟨r,j,ep⟩=>ep▸ ?_
     have Uc:z7 (pow3 s2 d r)=pow3 s2 d r:=by fin_cases r<;>simp[pow3,s2,d,zH,Zw,zS]
     rcases mem_sup.mp (U6 (pow3 s2 d r*y)) with ⟨pr,hpr',ir,hir,heR⟩
     rw[show z7 (h*(pow3 s2 d r*v j))*y=
         z7 (v j)*(h*(pow3 s2 d r*y)) by
       simp only[zg,Uc,zE,h,QT];rw[←QT (pow3 s2 d r) h,V,QT],←heR,xk]
     exact I1.add_mem (q_q _ hpr' fun _ ⟨r',j',e'⟩=>e'▸by
       simpa[QT] using Ub j r' j') (ul (hI0 _ ir hir).1)
 have u9:∀ x y,y∈I1->x*y∈I1∧y*x∈I1:=fun x y hy=>by
   rw[U8] at hy ⊢
   exact⟨q_q x hy fun _ ⟨p,q,e⟩=>e ▸ QZ ⟨x*p,q,by simp[QT]⟩,
     q_u x hy fun _ ⟨p,q,e⟩=>e▸QZ ⟨p,q*x,by simp[QT]⟩⟩
 have uf:h∈I1:=U8.symm▸QZ ⟨1,1,by simp⟩
 have ue:s∈I1:=by
   dsimp only[s];rw[←Z9 l.symm];exact (u9 s _ (u9 s _ uf).1).2
 have ht2':N∈I1:=by
   rw[show N=N*s*N from (Z9 t.symm).symm];exact (u9 N _ (u9 N _ ue).1).2
 exact⟨fun i=>by fin_cases i;exacts[uf,ue,ht2'],u9⟩
open QuarticTangleAlgebra in
/-- Universal spanning of `T_1, T_2, T_3, T_4` by `1, 4, 40, 1096` explicit tangle words. -/
theorem quarticTangle_span_le_four :
   Submodule.span R (Set.range (tangleBasis1 R a b c w mu delta)) = ⊤ ∧
     Submodule.span R (Set.range (tangleBasis4 R a b c w mu delta)) = ⊤ ∧
     Submodule.span R (Set.range (tangleBasis40 R a b c w mu delta)) = ⊤ ∧
     Submodule.span R (Set.range (tangleBasis1096 R a b c w mu delta)) = ⊤ := by
 refine⟨q_k _ (QZ ⟨0,rfl⟩) fun | .σ i | .σInv i | .τ i=>i.elim0,?_,?_,?_⟩
 · let M:=span R (Set.range (tangleBasis4 R a b c w mu delta))
   have e (i):tangleBasis4 R a b c w mu delta i∈M:=QZ ⟨i,rfl⟩
   have cl (g:Fin 1->_) (h:∀ j,g 0*tangleBasis4 R a b c w mu delta j∈M) (i:Fin 1) (x)
      (hx:x∈M):g i*x∈M:=Fin.eq_zero i▸q_q _ hx fun _ ⟨j,ej⟩=>ej▸h j
   refine zI M (e 0)
    (cl _ fun j=>by
      fin_cases j<;>simp only[tangleBasis4,cupWord4,xp]
      exacts[e 1,by
       rw[qe,QU]
       exact q_J (e 1) (e 0) (e 2) (e 3),by rw[zl];exact e 0,
        by rw[Zi];exact M.smul_mem _ (e 3)])
    (cl _ fun j=>by
      fin_cases j<;>simp only[tangleBasis4,cupWord4,xp]
      exacts [e 2,by rw[zn];exact e 0,by
        obtain⟨_,_,_,_,hq⟩:=q_S (R:=R) (n:=2) (a:=a) (b:=b) (c:=c) (w:=w)
          (mu:=mu) (delta:=delta) 0
        exact hq▸q_J (e 1) (e 0) (e 2) (e 3),by rw[yl];exact M.smul_mem _ (e 3)])
    (cl _ fun j=>by
      fin_cases j<;>simp only[tangleBasis4,cupWord4,xp]
      exacts [e 3,by rw[Zb];exact M.smul_mem _ (e 3),
        by rw[ZD];exact M.smul_mem _ (e 3),by rw[yX];exact M.smul_mem _ (e 3)])
 · obtain⟨ht,hI⟩:=q_Q R a b c w mu delta
   refine top_unique (q_t ht hI (braidBasis24 (σ R 3 a b c w mu delta 0)
      (σInv R 3 a b c w mu delta 0) (σ R 3 a b c w mu delta 1) (σInv R 3 a b c w mu delta 1))
    (fun _ _ _ f hp=>by
      obtain⟨_,h1q,_,_,u_,_,v_,_,_⟩:=CubicPair.Za
        ⟨hp 0,hp 1,by simpa[xl] using xw f (braid_rel (VC rfl))⟩
      simpa only[funext (q_A f _ _ _ _)] using ⟨h1q,fun i _ h=>by fin_cases i;exacts [
        ⟨u_.le (QY z4 h),u_.le (QY z3 h)⟩,⟨v_.le (QY z4 h),v_.le (QY z3 h)⟩]⟩)▸
    sup_le (span_le.mpr fun _ ⟨k,e⟩=>e ▸ QZ ⟨⟨k.1,by omega⟩,by simp[tangleBasis40,k.2]⟩)
      (span_le.mpr fun _ ⟨k,e⟩=>e ▸ QZ ⟨⟨24+k.1,by omega⟩,
        by simp[tangleBasis40,show ¬24+k.1 < 24 by omega]⟩))
 · obtain⟨ht,hI⟩:=q_H R a b c w mu delta
   let s:=σ R 4 a b c w mu delta 0;let m:=σInv R 4 a b c w mu delta 0
   let r:=σ R 4 a b c w mu delta 1;let l:=σInv R 4 a b c w mu delta 1
   let q:=σ R 4 a b c w mu delta 2;let d:=σInv R 4 a b c w mu delta 2
   refine top_unique (q_t ht hI (braidBasis648 s m r l q d) (fun _ _ _ f hp=>by
    obtain⟨h1q,hc⟩:=q_D (hp 0) (hp 1) (hp 2)
      (by simpa[xl] using xw f (braid_rel (VC rfl)))
      (by simpa[xl] using xw f (braid_rel (VC rfl)))
      (by simpa[xl] using xw f (braid_comm (by decide)))
    have o (p):f (braidCoset27 s m r l q d p)=
        braidCoset27 (f s) (f m) (f r) (f l) (f q) (f d) p:=by
      fin_cases p<;>simp only[braidCoset27,vN,xl]
    dsimp only
    rw[show (fun k=>f (braidBasis648 s m r l q d k))=
      braidBasis648 (f s) (f m) (f r) (f l) (f q) (f d) from
        funext fun k=>by simp only[braidBasis648,xl,q_A f,o]]
    exact⟨h1q,fun i y h=>by fin_cases i;exacts [⟨(hc y h).1,(hc y h).2.1⟩,
      ⟨(hc y h).2.2.1,(hc y h).2.2.2.1⟩,⟨(hc y h).2.2.2.2.1,(hc y h).2.2.2.2.2⟩]⟩)▸
    sup_le (span_le.mpr fun _ ⟨k,e⟩=>e ▸ QZ ⟨⟨k.1,by omega⟩,
        by simp[tangleBasis1096,k.2];rfl⟩)
      (span_le.mpr fun _ ⟨k,e⟩=>e ▸ QZ ⟨⟨648+k.1,by omega⟩,
        by simp[tangleBasis1096,show ¬648+k.1 < 648 by omega]⟩))
private alias VM := quarticTangle_span_le_four
/-- Universal module-finiteness of the four-strand quartic tangle algebra `T_4`. -/
theorem quarticTangle4_module_finite :
    Module.Finite R (QuarticTangleAlgebra R 4 a b c w mu delta) :=
  Module.Finite.of_fg_top (fg_def.mpr ⟨Set.range (tangleBasis1096 R a b c w mu delta),
  Set.finite_range _, (quarticTangle_span_le_four R a b c w mu delta).2.2.2⟩)
private lemma y3 (K : Type*) [Field K] (a b c w : Kˣ) (mu d : K) :
 finrank K (VH K 3 a b c w mu d)≤40:=by
 rw[←finrank_top,←(VM K a b c w mu d).2.2.1]
 exact (finrank_range_le_card (tangleBasis40 K a b c w mu d)).trans (by simp)
private lemma Zp (K : Type*) [Field K] (a b c w : Kˣ) (mu d : K) :
 finrank K (VH K 4 a b c w mu d)≤1096:=by
 rw[←finrank_top,←(VM K a b c w mu d).2.2.2]
 exact (finrank_range_le_card (tangleBasis1096 K a b c w mu d)).trans (by simp)
end TangleSpanning
private lemma YB {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (a b c : R) (x : A) :
 (x-algebraMap R A a)*(x-algebraMap R A b)*(x-algebraMap R A c)=x*
 (x*x-sym1 a b c•x+algebraMap R A (sym2 a b c))-algebraMap R A (a*b*c):=by
 simp only[sym1,sym2,QU,sub_mul,mul_sub,xk,QW,QV,xq,xp,vK,add_smul,smul_sub,QT,Xa b a,
  Xa c a,Xa c b];rw[show c*(a*b)=a*(b*c) by ring1];abel
private def qK {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ} (a b c w : Rˣ)
 (mu d : R) (s t : Fin (n - 1) → A) : Prop :=
 (∀{i j},i.1+2≤j.1->s i*s j=s j*s i)∧
  (∀{i j},j.1=i.1+1->s i*s j*s i=s j*s i*s j)∧
  (∀ i,t i*t i=d•t i)∧(∀{i j},i.1+2≤j.1->t i*t j=t j*t i)∧
  (∀{i j},AdjIdx i j->t i*t j*t i=t i)∧
  (∀{i j},FarIdx i j->s i*t j=t j*s i)∧
  (∀ i,s i*t i=(w:R)•t i)∧(∀ i,t i*s i=(w:R)•t i)∧
  (∀{i j},AdjIdx i j->t i*s j*t i=((w⁻¹:Rˣ):R)•t i)∧
  (∀{i j},AdjIdx i j->s i*s j*t i=t j*s i*s j)∧
  ∀ i,(s i-algebraMap R A a)*(s i-algebraMap R A b)*(s i-algebraMap R A c)=mu•t i
namespace QuarticTangleAlgebra
/-- Cubic-skein crossing inverse. -/
def skeinInv {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (a b c w : Rˣ) (mu : R) (s t : A) :
  A :=
 (((a*b*c)⁻¹:Rˣ):R)•(s*s-sym1 (a:R) b c•s +
  algebraMap R A (sym2 (a:R) b c)-(mu*((w⁻¹:Rˣ):R))•t)
private lemma Qf {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ} {w : Rˣ}
 {s g t : Fin (n - 1) → A} (c : ∀ i, s i * g i = 1) (d : ∀ i, g i * s i = 1)
 (h1 : ∀ i, s i * t i = (w : R) • t i) (h2 : ∀ i, t i * s i = (w : R) • t i)
 (b : ∀ {i j}, AdjIdx i j → t i * s j * t i = ((w⁻¹ : Rˣ) : R) • t i)
 (a : ∀ {i j}, AdjIdx i j → s i * s j * t i = t j * s i * s j) {i j} (h : AdjIdx i j) : t i * t
 j*s i=t i*g j∧s i*t j*t i=g j*t i:=
 ⟨by calc t i*t j*s i=t i*(t j*s i*s j)*g j:=by
            simp only[QT,c j,xp]
     _=t i*s i*s j*t i*g j:=by rw[←a h];simp only[QT]
     _=t i*g j:=by rw[h2 i,QW,QW,b h,vK,w.mul_inv,vF],
  by calc s i*t j*t i=g j*(s j*s i*t j)*t i:=by
            rw[←xq (s i*t j*t i),←d j];simp only[QT]
     _=g j*(t i*s j*(s i*t i)):=by rw[a h.symm];simp only[QT]
     _=g j*t i:=by rw[h1 i,QV,b h,QV,QV,vK,w.mul_inv,vF]⟩
private lemma YO {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ} {a b c w : Rˣ}
 {mu : R} (s t : Fin (n - 1) → A) (ha : ∀ {i j}, AdjIdx i j → t i * t j * t i = t i)
 (h1 : ∀ i, s i * t i = (w : R) • t i) (h2 : ∀ i, t i * s i = (w : R) • t i)
 (f : ∀ {i j}, AdjIdx i j → t i * s j * t i = ((w⁻¹ : Rˣ) : R) • t i)
 (d : ∀ {i j}, AdjIdx i j → s i * s j * t i = t j * s i * s j)
 (e : ∀ i, (s i - algebraMap R A a) * (s i - algebraMap R A b) * (s i - algebraMap R A c) =
 mu • t i) :
 let g:=fun i=>skeinInv a b c w mu (s i) (t i)
 (∀ i,s i*g i=1)∧(∀ i,g i*s i=1)∧ (∀{i j},AdjIdx i j->t i*g j*t i=(w:R)•t i)∧
 (∀{i j},AdjIdx i j->t i*t j*s i=t i*g j)∧ (∀{i j},AdjIdx i j->t i*t j*g i=t i*s j)∧
 (∀{i j},AdjIdx i j->s i*t j*t i=g j*t i)∧ (∀{i j},AdjIdx i j->g i*t j*t i=s j*t i)∧
 ∀{i j},AdjIdx i j->g i*g j*t i=t j*g i*g j:=by
 intro g
 have hq (i):s i*(s i*s i-sym1 (a:R) b c•s i+aM R A (sym2 (a:R) b c))=
   mu•t i+aM R A ((a*b*c:Rˣ):R):=eq_add_of_sub_eq<|by
  rw[show ((a*b*c:Rˣ):R)=a*b*c by simp,←YB];exact e i
 have k (i):s i*g i=1:=by
  dsimp only[g,skeinInv];rw[QV,mul_sub,hq i,QV,h1 i,vK,
   QT mu,w.inv_mul,xp,add_sub_cancel_left,QU,vK,(a*b*c).inv_mul,vF]
 have l (i):g i*s i=1:=by
  rw[←k i];simp only[g,skeinInv,QW,QV,sub_mul,mul_sub,xj,xk,h1 i,h2 i,Algebra.commutes,QT]
 have hk {i j}:=Qf k l h1 h2 f d (i:=i) (j:=j)
 have g3 {i j} (h:AdjIdx i j):t i*g j*t i=(w:R)•t i:=by
  rw[←(hk h).1,QT,h1 i,QV,ha h]
 have o {i j} (h:AdjIdx i j):g i*g j*t i=t j*g i*g j:=by
  rw[show g i*g j*t i=g i*g j*(t i*s j*s i)*g i*g j by
   simp only[QT,k i,xp,k j],←d h.symm,
   show g i*g j*(s j*s i*t j)=g i*(g j*s j)*s i*t j by simp only[QT],l j,xp,l i,xq]
 have m {i j}:=Qf (w:=w⁻¹) l k
   (fun i=>by rw[←vF R (g i*t i),←w.inv_mul,←vK,←QV,←h1 i,←QT,l i,xq])
   (fun i=>by rw[←vF R (t i*g i),←w.inv_mul,←vK,←QW,←h2 i,
     QT,k i,xp]) (fun h=>(inv_inv w).symm▸g3 h) o (i:=i) (j:=j)
 exact⟨k,l,g3,fun h=>(hk h).1,fun h=>(m h).1,fun h=>(hk h).2,fun h=>(m h).2,o⟩
private def zz {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ} {a b c w : Rˣ}
 {mu delta : R} (s t : Fin (n - 1) → A)
 (l : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → s i * s j = s j * s i)
 (m : ∀ {i j : Fin (n - 1)}, j.1 = i.1 + 1 → s i * s j * s i = s j * s i * s j)
 (q : ∀ i, t i * t i = delta • t i)
 (h : ∀ {i j : Fin (n - 1)}, i.1 + 2 ≤ j.1 → t i * t j = t j * t i)
 (e : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * t j * t i = t i)
 (f : ∀ {i j : Fin (n - 1)}, FarIdx i j → s i * t j = t j * s i)
 (p : ∀ i, s i * t i = (w : R) • t i) (o : ∀ i, t i * s i = (w : R) • t i)
 (g : ∀ {i j : Fin (n - 1)}, AdjIdx i j → t i * s j * t i = ((w⁻¹ : Rˣ) : R) • t i)
 (k : ∀ {i j : Fin (n - 1)}, AdjIdx i j → s i * s j * t i = t j * s i * s j)
 (d : ∀ i, (s i - algebraMap R A (a : R)) * (s i - algebraMap R A (b : R)) *
 (s i - algebraMap R A (c : R)) = mu • t i) : VH R n a b c w mu delta →ₐ[R] A:=
 let r:=YO s t e p o g k d
 lift s (fun i=>skeinInv a b c w mu (s i) (t i)) t r.1 r.2.1 l m q h
  e f p o g r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
  k r.2.2.2.2.2.2.2 d
private lemma zF {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ} {a b c w : Rˣ}
 {mu d : R} (s t : Fin (n - 1) → A) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (i : Fin (n - 1)) :
 zz (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=d) s t h1 h2 h3 h4 h5
 h6 h7 h8 h9 h10 h11 (σ R n a b c w mu d i)=s i:=by
 rw[zz,yo]
private lemma Zk {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ}
 {a b c w : Rˣ} {mu d : R} (s t : Fin (n - 1) → A) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
 (i : Fin (n - 1)) : zz (a := a) (b := b) (c := c) (w := w) (mu := mu) (delta := d)
 s t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (σInv R n a b c w mu d i)=skeinInv a b c w mu (s i)
 (t i):=by
 rw[zz,Zj]
private lemma zp {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n : ℕ} {a b c w : Rˣ}
 {mu d : R} (s t : Fin (n - 1) → A) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (i : Fin (n - 1)) :
 zz (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=d) s t h1 h2 h3 h4 h5
 h6 h7 h8 h9 h10 h11 (τ R n a b c w mu d i)=t i:=by
 rw[zz,yE]
end QuarticTangleAlgebra
/-- Total `R`-linear lift from `T_n(R)` extending generator assignments `(s, t)`. -/
noncomputable def tangleLiftLinear {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {n : ℕ}
    (a b c w : Rˣ) (mu delta : R) (s t : Fin (n - 1) → B) :
    QuarticTangleAlgebra R n a b c w mu delta →ₗ[R] B :=
  liftLinear (QuarticTangleRel R n a b c w mu delta)
    (FreeAlgebra.lift R fun
     | .σ i => s i
     | .σInv i => QuarticTangleAlgebra.skeinInv a b c w mu (s i) (t i)
     | .τ i => t i)
private lemma qp {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {n : ℕ}
 {a b c w : Rˣ} {mu d : R} {s t : Fin (n - 1) → B} (φ : VH R n a b c w mu d →ₐ[R] B)
 (hs : ∀ i, φ (QuarticTangleAlgebra.σ R n a b c w mu d i) = s i)
 (e : ∀ i, φ (QuarticTangleAlgebra.σInv R n a b c w mu d i) =
 QuarticTangleAlgebra.skeinInv a b c w mu (s i) (t i))
 (ht : ∀ i, φ (QuarticTangleAlgebra.τ R n a b c w mu d i) = t i) :
 tangleLiftLinear a b c w mu d s t=φ.toLinearMap:=by
 let g:xN R (TangleGen n) →ₐ[R] B:=mF R fun
  | .σ i=>s i | .σInv i=>QuarticTangleAlgebra.skeinInv a b c w mu (s i) (t i) | .τ i=>t i
 have hg:φ.comp (uG R (VG R n a b c w mu d))=g:=
   FreeAlgebra.hom_ext (funext fun x=>by
    cases x<;>simp only[g,Function.comp_apply,AlgHom.comp_apply,xe]
    exacts[hs _,e _,ht _])
 have hr:∀ ⦃u v⦄,VG R n a b c w mu d u v->g u=g v:=fun u v h=>by
   rw[←hg];exact xw φ (xW R h)
 dsimp only[tangleLiftLinear,liftLinear];split_ifs with h'
 · refine LinearMap.ext fun x=> ?_
   obtain⟨u,rfl⟩:=RingQuot.mkAlgHom_surjective R _ x
   exact (xV _ _ _ _).trans (AlgHom.congr_fun hg.symm u)
 · exact (h' hr).elim
open Matrix in
private lemma waa {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d : ℕ} [NeZero d]
 (ρ : A →ₐ[R] Matrix (Fin d) (Fin d) R) (t : A) (u v : Fin d → A)
 (ht : ∀ k q, q ≠ 0 → ρ t k q = 0) (hv : ∀ i q, ρ (v i) 0 q = if q = i then 1 else 0)
 (a : IsUnit (of fun k j => ρ (u j * t) k 0).det) : Function.Surjective ρ := by
 obtain⟨U,hU⟩:=(isUnit_iff_isUnit_det _).mpr a
 have b (j i k q):ρ (u j*t*v i) k q=if q=i then ρ (u j*t) k 0 else 0:=by
   rw[xl,vY,Vb 0 fun r hr=>by rw[xl,vY,Xi fun s _=>by rw[ht s r hr,Xc],Xb],hv];simp
 refine fun M=>⟨∑ r,∑ i,M r i•∑ j,(↑U⁻¹:Matrix _ _ R) j r•(u j*t*v i),ext fun k q=> ?_⟩
 have hs (r):∑ j,(↑U⁻¹:Matrix _ _ R) j r*ρ (u j*t) k 0=if k=r then 1 else 0:=by
  simpa[vY,X6,Xa] using
   xx (xx (hU▸U.mul_inv:of (fun k j=>ρ (u j*t) k 0)* ↑U⁻¹=1) k) r
 simp only[map_sum,V8,Matrix.sum_apply,X2,QX,b,mul_ite,Xc,
  Finset.sum_ite_irrel,Finset.sum_const_zero,hs,xp];simp
private lemma Zc {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) : ((w⁻¹ : Rˣ) : R) = (((a * b * c)⁻¹ : Rˣ) : R) ^ 3 :=
  by
 rcases hSC with ⟨rfl,_,_⟩;exact z8 ((a*b*c)^3) (by
  rw[((a*b*c)^3).mul_inv,x6,←mul_pow,(a*b*c).mul_inv,one_pow])
private lemma Yy {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) :
 let p:=((a*b*c:Rˣ):R);let q:=(((a*b*c)⁻¹:Rˣ):R)
 p*q=1∧(w:R)=p^3∧((w⁻¹:Rˣ):R)=q^3∧ mu=p^4*(p*sym2 (a:R) b c-sym1 (a:R) b c)∧
 mu*d=p^9-sym1 (a:R) b c*p^6+sym2 (a:R) b c*p^3-p:=by
 have e:(a:R)*b*c=((a*b*c:Rˣ):R):=by simp
 have hw:(w:R)=((a*b*c:Rˣ):R)^3:=by rw[hSC.1,x6]
 exact⟨(a*b*c).mul_inv,hw,Zc hSC,by rw[hSC.2.1,canonicalMu,e],
   by rw[hSC.2.2,hw,←e];dsimp only[cubicPoly,sym1,sym2];ring1⟩
private lemma y4 {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) : mu * ((w⁻¹ : Rˣ) : R) = ((a * b * c : Rˣ) : R) *
 (((a*b*c:Rˣ):R)*sym2 (a:R) (b:R) (c:R)-sym1 (a:R) (b:R) (c:R)):=by
 obtain⟨hp,_,w',hg,_⟩:=Yy hSC;let p:=((a*b*c:Rˣ):R);let q:=(((a*b*c)⁻¹:Rˣ):R);rw[hg,w']
 linear_combination p*(p*sym2 (a:R) b c-sym1 (a:R) b c)*(p^2*q^2+p*q+1)*hp
private lemma Zt {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) : mu * ((w⁻¹ : Rˣ) : R) * d =
 ((a*b*c:Rˣ):R)^6-sym1 (a:R) (b:R) (c:R)*((a*b*c:Rˣ):R)^3+sym2
 (a:R) (b:R) (c:R)-(((a*b*c)⁻¹:Rˣ):R)^2:=by
 obtain⟨hp,_,w',_,hmd⟩:=Yy hSC;rw[mul_right_comm,hmd,w']
 let p:=((a*b*c:Rˣ):R);let q:=(((a*b*c)⁻¹:Rˣ):R)
 linear_combination ((p^6-sym1 (a:R) b c*p^3+sym2 (a:R) b c)*(p^2*q^2+p*q+1)-q^2)*hp
private def Y5 {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {f : ι → ι}
 (hf : Function.Involutive f) : Matrix ι ι R ≃ₐ[R] Matrix ι ι R :=
 Matrix.reindexAlgEquiv R R ⟨f,f,hf,hf⟩
private lemma wae {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {f : ι → ι}
 (hf : Function.Involutive f) (A : Matrix ι ι R) : Y5 hf (Y5 hf A) = A :=
 vJ fun i j=>by change A (f (f i)) (f (f j))=_;rw[hf i,hf j]
private lemma vA {R : Type*} [CommRing R] {d : ℕ} {a b c w : Rˣ} {mu e : R}
 {f : Fin d → Fin d} (hf : Function.Involutive f) {s t : Fin 3 → Matrix (Fin d) (Fin d) R}
 (hs : s 2 = Y5 hf (s 0) ∧ Y5 hf (s 1) = s 1) (ht : t 2 = Y5 hf (t 0) ∧ Y5 hf (t 1) = t 1)
 (v : s 0 * s 2 = s 2 * s 0) (u : s 0 * s 1 * s 0 = s 1 * s 0 * s 1)
 (p : t 0 * t 0 = e • t 0 ∧ t 1 * t 1 = e • t 1) (r : t 0 * t 2 = t 2 * t 0)
 (o : t 0 * t 1 * t 0 = t 0 ∧ t 1 * t 0 * t 1 = t 1) (q : s 0 * t 2 = t 2 * s 0)
 (m : (s 0 * t 0 = (w : R) • t 0 ∧ s 1 * t 1 = (w : R) • t 1) ∧
 t 0 * s 0 = (w : R) • t 0 ∧ t 1 * s 1 = (w : R) • t 1)
 (k : t 0 * s 1 * t 0 = ((w⁻¹ : Rˣ) : R) • t 0 ∧ t 1 * s 0 * t 1 = ((w⁻¹ : Rˣ) : R) • t 1)
 (g : s 0 * s 1 * t 0 = t 1 * s 0 * s 1 ∧ s 1 * s 0 * t 1 = t 0 * s 1 * s 0)
 (l : (s 0 - algebraMap R _ a) * (s 0 - algebraMap R _ b) * (s 0 - algebraMap R _ c) =
 mu • t 0 ∧ (s 1 - algebraMap R _ a) * (s 1 - algebraMap R _ b) * (s 1 - algebraMap R _ c) =
 mu • t 1) : qK (n := 4) a b c w mu e s t := by
 let F:=Y5 (R:=R) hf
 have z (P:Fin 3->Fin 3->Prop) (u1:P 0 1) (u2:P 1 0) (u3:P 1 2) (u4:P 2 1) {i j}
   (h:AdjIdx (n:=4) i j):P i j:=by
  fin_cases i<;>fin_cases j<;>dsimp[AdjIdx] at h⊢<;>first|exact u1|exact u2|exact u3|exact u4|omega
 have y (P:Fin 3->Fin 3->Prop) (u1:P 0 2) (u2:P 2 0) {i j} (h:FarIdx (n:=4) i j):
   P i j:=by
  fin_cases i<;>fin_cases j<;>dsimp[FarIdx] at h⊢<;>first|exact u1|exact u2|omega
 have x (P:Fin 3->Prop) (u0:P 0) (u1:P 1) (u2:P 2) (i):P i:=by
  fin_cases i;exacts[u0,u1,u2]
 exact⟨fun h=>y (fun i j=>s i*s j=s j*s i) v v.symm (VC h),
   fun {i j} h=>by fin_cases i<;>fin_cases j<;>dsimp at h⊢<;>
     first|exact u|(simpa only[F,xl,←hs.1,hs.2] using xw F u.symm)|omega,
   x (fun i=>t i*t i=e•t i) p.1 p.2 (by simpa[F,←ht.1] using xw F p.1),
   fun h=>y (fun i j=>t i*t j=t j*t i) r r.symm (VC h),z (fun i j=>t i*t j*t i=t i) o.1 o.2
     (by simpa[F,←ht.1,ht.2] using xw F o.2)
     (by simpa[F,←ht.1,ht.2] using xw F o.1),y (fun i j=>s i*t j=t j*s i) q
     (by simpa only[F,xl,←hs.1,ht.1,wae] using xw F q),x (fun i=>s i*t i=(w:R)•t i) m.1.1 m.1.2
     (by simpa[F,←hs.1,←ht.1] using xw F m.1.1),x (fun i=>t i*s i=(w:R)•t i) m.2.1 m.2.2
     (by simpa[F,←hs.1,←ht.1] using xw F m.2.1),z (fun i j=>t i*s j*t i=_•t i) k.1 k.2
     (by simpa[F,←hs.1,ht.2] using xw F k.2)
     (by simpa[F,←ht.1,hs.2] using xw F k.1),z (fun i j=>s i*s j*t i=t j*s i*s j) g.1 g.2
     (by simpa only[F,xl,←hs.1,←ht.1,hs.2,ht.2] using xw F g.2)
     (by simpa only[F,xl,←hs.1,←ht.1,hs.2,ht.2] using xw F g.1),
   x (fun i=>(s i-_)*(s i-_)*(s i-_)=mu•t i) l.1 l.2
     (by simpa[F,←hs.1,←ht.1] using xw F l.1)⟩
/-- Flip of `Fin 4`. -/
def m0Flip : Fin 4 → Fin 4 := ![3,2,1,0]
/-- `σ_0` on `M_0`. -/
def matM0_s0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) : Matrix (Fin 4) (Fin 4) R :=
 ![![(w:R),0,0,0],![0,0,0,1],![mu*((w⁻¹:Rˣ):R),((a*b*c:Rˣ):R),sym1 (a:R) b c,-sym2 (a:R) b c],![0,
 0,1,0]]
/-- `τ_0` on `M_0`. -/
def matM0_t0 {R : Type*} [CommRing R] (w : Rˣ) (delta : R) : Matrix (Fin 4) (Fin 4) R :=
 ![![delta,0,0,0],![((w⁻¹:Rˣ):R),0,0,0],![(w:R),0,0,0],![1,0,0,0]]
/-- `σ_1` on `M_0`. -/
def matM0_s1 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) : Matrix (Fin 4) (Fin 4) R :=
 (matM0_s0 a b c w mu).submatrix m0Flip m0Flip
/-- `τ_1` on `M_0`. -/
def matM0_t1 {R : Type*} [CommRing R] (w : Rˣ) (delta : R) : Matrix (Fin 4) (Fin 4) R :=
 (matM0_t0 w delta).submatrix m0Flip m0Flip
/-- `M_0` crossings. -/
def matM0_s {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) : Fin 3 → Matrix (Fin 4) (Fin 4) R
 | 0 | 2=>matM0_s0 a b c w mu | 1=>matM0_s1 a b c w mu
/-- `M_0` cup-caps. -/
def matM0_t {R : Type*} [CommRing R] (w : Rˣ) (delta : R) : Fin 3 → Matrix (Fin 4) (Fin 4) R
 | 0 | 2=>matM0_t0 w delta | 1=>matM0_t1 w delta
open Matrix in
private lemma qg {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) :
 let s:=matM0_s a b c w mu;let t:=matM0_t w d
 (∀{i j},i.1+2≤j.1->s i*s j=s j*s i)∧ (∀{i j},j.1=i.1+1->s i*s j*s i=s j*s i*s j)∧
 (∀ i,t i*t i=d•t i)∧(∀{i j},i.1+2≤j.1->t i*t j=t j*t i)∧
 (∀{i j},AdjIdx (n:=4) i j->t i*t j*t i=t i)∧ (∀{i j},FarIdx (n:=4) i j->s i*t j=t j*s i)∧
 (∀ i,s i*t i=(w:R)•t i)∧(∀ i,t i*s i=(w:R)•t i)∧
 (∀{i j},AdjIdx (n:=4) i j->t i*s j*t i=((w⁻¹:Rˣ):R)•t i)∧
 (∀{i j},AdjIdx (n:=4) i j->s i*s j*t i=t j*s i*s j)∧
 ∀ i,(s i-algebraMap R _ a)*(s i-algebraMap R _ b)*(s i-algebraMap R _ c)= mu•t i:=by
 let F:=Y5 (R:=R) (f:=m0Flip) fun k=>by fin_cases k<;>rfl
 obtain⟨hp,hw,w',_,hmd⟩:=Yy hSC;have g:=y4 hSC;have e:=Zt hSC
 let p:=((a*b*c:Rˣ):R);let q:=(((a*b*c)⁻¹:Rˣ):R)
 let S0:=matM0_s0 a b c w mu;let S1:=matM0_s1 a b c w mu;let T0:=matM0_t0 w d;let T1:=matM0_t1 w d
 have o:F S0=matM0_s a b c w mu 1:=ext fun _ _=>rfl
 have h:F T0=matM0_t w d 1:=ext fun _ _=>rfl
 have m:F S1=matM0_s a b c w mu 0:=ext fun i j=>by fin_cases i<;>fin_cases j<;>rfl
 have l:F T1=matM0_t w d 0:=ext fun i j=>by fin_cases i<;>fin_cases j<;>rfl
 have ⟨hbr,c3,c6,c9,c10,c13,c15,c17⟩:S0*S1*S0=S1*S0*S1∧
     T0*T0=d•T0∧T0*T1*T0=T0∧S0*T0=(w:R)•T0∧
     T0*S0=(w:R)•T0∧T0*S1*T0=((w⁻¹:Rˣ):R)•T0∧
     S0*S1*T0=T1*S0*S1∧
     (S0-aM R _ a)*(S0-aM R _ b)*(S0-aM R _ c)=mu•T0:=by
   rw[YB,show (a:R)*b*c=p by simp[p]]
   have y4 {P:Fin 4->Prop} (a:P 0) (b:P 1) (c:P 2) (d:P 3):∀ i,P i
    | ⟨0,_⟩=>a | ⟨1,_⟩=>b | ⟨2,_⟩=>c | ⟨3,_⟩=>d
   refine⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
   all_goals (ext i j;revert i j;apply y4<;>apply y4;all_goals (
     simp only[QU,X3,xJ,X2,
       QX,X6,vY,Fin.sum_univ_four,S0,S1,T0,T1]
     first|simp only[matM0_s1,matM0_t1,xD]|skip
     simp only[matM0_s0,matM0_t0,m0Flip,cons_val,Fin.isValue]
     first|simp only[Fin.ext_iff,vl,Fin.val_one,Fin.val_two,
       (show (3:Fin 4).1=3 from rfl),Nat.reduceEqDiff,↓reduceIte]|skip
     simp only[Xc,Xb,Xd,Xe,xT,xq,xp]
     all_goals (first
     |rfl|ring1|exact w.mul_inv|exact w.mul_inv.symm|exact w.inv_mul.symm
     |(rw[hw];ring1)|(rw[g];ring1)|(rw[g,hw];ring1)
     |(rw[hmd,hw];dsimp only[p];ring1)|(linear_combination -(Yy hSC).2.2.2.1)
     |(linear_combination mu*w.mul_inv)|(linear_combination mu*w.inv_mul)
     |(linear_combination mu*(w:R)*w.inv_mul)
     |(rw[e,hw,w'];linear_combination q^2*hp)
     |(rw[g,hw,w'];rw[g] at e;linear_combination -q*e+((p*sym2 (a:R) b c-sym1 (a:R) b c)*d-
        p^5+sym1 (a:R) b c*p^2+sym2 (a:R) b c*q*(p*q+1))*hp))))
 exact vA (f:=id) (s:=matM0_s a b c w mu) (t:=matM0_t w d) (fun _=>rfl) ⟨ext fun _
   _=>rfl,ext fun _ _=>rfl⟩ ⟨ext fun _ _=>rfl,ext fun _ _=>rfl⟩ rfl hbr
  ⟨c3,by simpa only[xl,V8,h] using xw F c3⟩ rfl
  ⟨c6,by simpa only[xl,h,l] using xw F c6⟩ (c9.trans c10.symm)
  ⟨⟨c9,by simpa only[xl,V8,o,h] using xw F c9⟩,
   c10,by simpa only[xl,V8,o,h] using xw F c10⟩
  ⟨c13,by simpa only[xl,V8,h,m] using xw F c13⟩
  ⟨c15,by simpa only[xl,o,h,m,l] using xw F c15⟩
  ⟨c17,by simpa only[xl,xn,V8,AlgEquiv.commutes,o,h] using xw F c17⟩
private def Zx {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) : VH R 4 a b c w mu d →ₐ[R] Matrix (Fin 4) (Fin 4) R:=
 let p:=qg hSC
 QuarticTangleAlgebra.zz (matM0_s a b c w mu) (matM0_t w d) p.1 p.2.1 p.2.2.1
  p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
  p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2
private def ye {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) : Matrix (Fin 4) (Fin 4) R :=
 let u:=cupWord4 (QuarticTangleAlgebra.σ R 4 a b c w mu d 1)
  (QuarticTangleAlgebra.σInv R 4 a b c w mu d 1)
  (QuarticTangleAlgebra.τ R 4 a b c w mu d 1)
 Matrix.of fun k j=>Zx hSC (u j*QuarticTangleAlgebra.τ R 4 a b c w mu d 0) k 0
/-- Double-cup `4`-dimensional cell representation `M_0` of `T_4(R)`. -/
noncomputable def repM0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) :
    QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R] Matrix (Fin 4) (Fin 4) R :=
  tangleLiftLinear a b c w mu delta (matM0_s a b c w mu) (matM0_t w delta)
/-- Invariant bilinear Gram matrix of the `4`-dimensional cell module `M_0`. -/
noncomputable def gramM0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) :
    Matrix (Fin 4) (Fin 4) R :=
  let u := cupWord4 (QuarticTangleAlgebra.σ R 4 a b c w mu delta 1)
    (QuarticTangleAlgebra.σInv R 4 a b c w mu delta 1)
    (QuarticTangleAlgebra.τ R 4 a b c w mu delta 1)
  Matrix.of fun k j => repM0 a b c w mu delta
    (u j * QuarticTangleAlgebra.τ R 4 a b c w mu delta 0) k 0
private lemma qn {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) :
 repM0 a b c w mu d=(Zx hSC).toLinearMap:=
 qp (Zx hSC) (fun _ => by unfold Zx;exact QuarticTangleAlgebra.zF ..)
   (fun _=>by unfold Zx;exact QuarticTangleAlgebra.Zk ..)
   (fun _=>by unfold Zx;exact QuarticTangleAlgebra.zp ..)
private lemma YD {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) :
 gramM0 a b c w mu d=ye hSC:=by
 ext k j;simp only[gramM0,ye,qn hSC];rfl
open QuarticTangleAlgebra in
private lemma vC {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) (g : Fin 3) : Zx hSC (σ R 4 a b c w mu d g) =
 matM0_s a b c w mu g∧Zx hSC (σInv R 4 a b c w mu d g)=skeinInv a b c w mu
 (matM0_s a b c w mu g) (matM0_t w d g)∧Zx hSC (τ R 4 a b c w mu d g)=matM0_t w d g:=
 ⟨by unfold Zx;exact zF ..,by unfold Zx;exact Zk ..,
  by unfold Zx;exact zp ..⟩
open QuarticTangleAlgebra Matrix in
private lemma vB {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) :
 let q:=(((a*b*c)⁻¹:Rˣ):R);let r:=((w⁻¹:Rˣ):R)
 Zx hSC (σInv R 4 a b c w mu d 1)=![![0,0,1,0],![1,0,0,0],
 ![-sym1 (a:R) b c*q,q,sym2 (a:R) b c*q,-mu*r^2*q],![0,0,0,r]]:=by
 obtain⟨hp,hw,w',_,_⟩:=Yy hSC;have e:=Zt hSC
 rw[(vC hSC 1).2.1];ext i j;rcases i with ⟨_|_|_|_|_,_⟩<;>rcases j with ⟨_|_|_|_|_,
   _⟩<;>first|omega|(
  simp only[Fin.isValue,skeinInv,QU,X2,xJ,
    X3,vY,X6,Fin.sum_univ_four,QX,Fin.ext_iff,Nat.reduceEqDiff,
    ↓reduceIte,matM0_s,matM0_t,matM0_s1,matM0_t1,xD]
  simp only[matM0_s0,matM0_t0,m0Flip,cons_val,v7,v8,Fin.isValue]
  all_goals (first
  |ring1|(linear_combination hp)|(linear_combination (a*b*c).inv_mul)
  |(simp only[hw,w'] at e ⊢;linear_combination -(((a*b*c)⁻¹:Rˣ):R)*e)))
open QuarticTangleAlgebra Matrix in
private lemma zw {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) :
 let s1:=sym1 (a:R) (b:R) (c:R);let s2:=sym2 (a:R) (b:R) (c:R)
 let p:=((a*b*c:Rˣ):R);let pi:=(((a*b*c)⁻¹:Rˣ):R)
 let wi:=((w⁻¹:Rˣ):R);let mw:=mu*wi;let e:= -mu*wi^2*pi
 ye hSC=![![d,wi,(w:R),1],![wi,s1*wi-s2*d+p*(w:R)+mw,d,
 (w:R)],![(w:R),d,pi*wi-s1*pi*d+s2*pi*(w:R)+e,wi],![1,(w:R),wi,d]]:=by
 have f:=vC hSC;ext k j;change Zx hSC (cupWord4 _ _ _ j*τ R 4 a b c w mu d 0) k 0=_
 rcases j with ⟨_|_|_|_|_,_⟩<;>rcases k with ⟨_|_|_|_|_,_⟩<;>first|omega|(
  simp only[cupWord4,xl,xq,vY,Fin.sum_univ_four]
  simp only[vB hSC,(f 1).1,(f 1).2.2,(f 0).2.2,matM0_s,matM0_t,matM0_s1,matM0_t1,
    xD,Fin.isValue]
  simp only[matM0_s0,matM0_t0,m0Flip,cons_val,v7,v8,Fin.isValue]
  all_goals ring1)
open QuarticTangleAlgebra Matrix in
private lemma ZK {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) (e : IsUnit (ye hSC).det) : Function.Surjective (Zx hSC):=by
 have f:=vC hSC;let u:=cupWord4 (σ R 4 a b c w mu d 1)
  (σInv R 4 a b c w mu d 1) (τ R 4 a b c w mu d 1)
 exact waa (Zx hSC) (τ R 4 a b c w mu d 0) u u
  (fun k q h=>by
   rw[(f 0).2.2];fin_cases k<;>fin_cases q<;>first|exact (h rfl).elim|rfl)
  (fun i q=>by
   rcases i with ⟨_|_|_|_|_,_⟩<;>rcases q with ⟨_|_|_|_|_,_⟩<;>first|omega|(
    simp only[u,cupWord4,vN,(f 1).1,vB hSC,(f 1).2.2,matM0_s,matM0_t,matM0_s1,
      matM0_t1,X6,xD,Fin.ext_iff,vl,Nat.reduceEqDiff,↓reduceIte,Fin.isValue]
    first|simp only[matM0_s0,matM0_t0,m0Flip,cons_val,v7,v8,Fin.isValue]|skip)) e
/-- Flip of `Fin 12`. -/
def w12Flip : Fin 12 → Fin 12 := ![11,10,9,6,4,5,3,7,8,2,1,0]
private lemma zx (i : Fin 12) : w12Flip (w12Flip i) = i := by fin_cases i <;> rfl
/-- Basis vector on `Fin 12`. -/
def e12 {R : Type*} [CommRing R] (k : Fin 12) (r : R) : Fin 12 → R :=
 fun j=>if j=k then r else 0
/-- `σ_0` on `W_λ`. -/
def matW12_s0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) (lam : Rˣ) : Matrix (Fin 12) (Fin 12)
    R :=
  let s1:=sym1 (a:R) b c; let s2:=sym2 (a:R) b c; let p:=((a*b*c:Rˣ):R)
  let pi:=(((a*b*c)⁻¹:Rˣ):R); let mw:=mu*((w⁻¹:Rˣ):R)
  let l:=(lam:R); let li:=((lam⁻¹:Rˣ):R)
  fun
 | 0=>e12 0 (w:R) | 1=>e12 8 1 | 2=>e12 0 mw+e12 1 p+e12 2 s1+e12 8 (-s2)
 | 3=>e12 9 1 | 4=>e12 10 1 | 5=>e12 0 (mw*l)+e12 3 p+e12 5 s1+e12 9 (-s2)
 | 6=>e12 0 (mw*li)+e12 4 p+e12 6 s1+e12 10 (-s2)
 | 7=>e12 0 (-mw*s1*pi)+e12 1 (mw*pi)+e12 2 (mw*s2*pi)+e12 4 (-s1*l)+e12 5 s2+e12 6 (s1*li)+
      e12 7 l+e12 8 (-mw*pi*(li+s2*l))+e12 9 (-s2*l)
 | 8=>e12 2 1 | 9=>e12 5 1 | 10=>e12 6 1 | 11=>e12 11 l
/-- `τ_0` column on `W_λ`. -/
def vecW12_t0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Fin 12 → R :=
 let s1:=sym1 (a:R) b c; let s2:=sym2 (a:R) b c; let p:=((a*b*c:Rˣ):R)
 let pi:=(((a*b*c)⁻¹:Rˣ):R); let wi:=((w⁻¹:Rˣ):R)
 let l:=(lam:R); let li:=((lam⁻¹:Rˣ):R)
 ![delta,wi,(w:R),wi*l,wi*li,(w:R)*l,(w:R)*li,
  -pi*s1*(w:R)+pi*s2*(s1*li+p*l+mu*wi)+ -mu*wi^2*pi*li,1,l,li,0]
/-- `τ_0` on `W_λ`. -/
def matW12_t0 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Matrix (Fin 12)
  (Fin 12) R := fun i => e12 0 (vecW12_t0 a b c w mu delta lam i)
/-- `σ_1` on `W_λ`. -/
def matW12_s1 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) (lam : Rˣ) : Matrix (Fin 12) (Fin 12)
  R :=
 let s1:=sym1 (a:R) b c; let s2:=sym2 (a:R) b c; let p:=((a*b*c:Rˣ):R)
 let mw:=mu*((w⁻¹:Rˣ):R); let l:=(lam:R); let li:=((lam⁻¹:Rˣ):R)
 fun
 | 0=>e12 1 1 | 1=>e12 0 (-s2)+e12 1 s1+e12 2 p+e12 8 mw | 2=>e12 0 1
 | 3=>e12 3 l | 4=>e12 7 1 | 5=>e12 4 l | 6=>e12 6 l
 | 7=>e12 4 (-s2)+e12 5 (p*li)+e12 7 s1+e12 8 (mw*(s1*li+p*l+mw))
 | 8=>e12 8 (w:R) | 9=>e12 11 1 | 10=>e12 8 mw+e12 9 p+e12 10 s1+e12 11 (-s2)
 | 11=>e12 10 1
/-- `τ_1` column on `W_λ`. -/
def vecW12_t1 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Fin 12 → R :=
 let s1:=sym1 (a:R) b c; let s2:=sym2 (a:R) b c; let p:=((a*b*c:Rˣ):R)
 let pi:=(((a*b*c)⁻¹:Rˣ):R); let wi:=((w⁻¹:Rˣ):R)
 let l:=(lam:R); let li:=((lam⁻¹:Rˣ):R); let k4:=s1*li+p*l+mu*wi
 ![1,(w:R),wi,0,k4,pi*li+pi*s2*l+ -mu*wi^2*pi,0,(w:R)*k4,delta,wi,(w:R),1]
/-- `τ_1` on `W_λ`. -/
def matW12_t1 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Matrix (Fin 12)
  (Fin 12) R := fun i => e12 8 (vecW12_t1 a b c w mu delta lam i)
/-- `σ_2` on `W_λ`. -/
def matW12_s2 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) (lam : Rˣ) : Matrix (Fin 12) (Fin 12)
  R := (matW12_s0 a b c w mu lam).submatrix w12Flip w12Flip
/-- `τ_2` on `W_λ`. -/
def matW12_t2 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Matrix (Fin 12)
  (Fin 12) R := (matW12_t0 a b c w mu delta lam).submatrix w12Flip w12Flip
/-- Crossings on `W_λ`. -/
def matW12_s {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) (lam : Rˣ) : Fin 3 → Matrix (Fin 12)
  (Fin 12) R
 | 0=>matW12_s0 a b c w mu lam | 1=>matW12_s1 a b c w mu lam | 2=>matW12_s2 a b c w mu lam
/-- Cup-caps on `W_λ`. -/
def matW12_t {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) : Fin 3 → Matrix
  (Fin 12) (Fin 12) R
 | 0=>matW12_t0 a b c w mu delta lam | 1=>matW12_t1 a b c w mu delta lam
 | 2=>matW12_t2 a b c w mu delta lam
private lemma zs {R : Type*} [CommRing R] (k : Fin 12) (r : R)
 (M : Matrix (Fin 12) (Fin 12) R) : Matrix.vecMul (e12 k r) M = r • M k := by
 ext;simp[Matrix.vecMul,dotProduct,e12]
open Matrix in
private lemma wac {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) (d : Rˣ) :
 let u:=sym1 (a:R) b c;let v:=sym2 (a:R) b c;let p:=((a*b*c:Rˣ):R)
 let q:=(((a*b*c)⁻¹:Rˣ):R);let m:=mu*((w⁻¹:Rˣ):R)
 let l:=(d:R);let r:=((d⁻¹:Rˣ):R)
 matW12_s2 a b c w mu d=![e12 0 l,e12 3 1,e12 5 1,
 e12 1 (-v)+e12 3 u+e12 4 p+e12 11 (m*r),e12 1 1,e12 2 (-v)+e12 5 u+e12 6 p+e12 11 (m*l),
 e12 2 1,e12 2 (-v*l)+e12 3 (u*r)+e12 4 (-u*l)+e12 5 v+e12 7 l+e12 8 (-m*q*(r+v*l))+
 e12 9 (m*v*q)+e12 10 (m*q)+e12 11 (-m*u*q),
 e12 9 1,e12 8 (-v)+e12 9 u+e12 10 p+e12 11 m,e12 8 1,e12 11 (w:R)]:=by
 have he (k j) (x:R):e12 k x (w12Flip j)=e12 (w12Flip k) x j:=if_congr
  ⟨fun h=>by rw[←h,zx],fun h=>by rw[h,zx]⟩ rfl rfl
 let g:=w12Flip;ext i j;change matW12_s0 a b c w mu d (w12Flip i) (g j)=_
 rcases i with ⟨_|_|_|_|_|_|_|_|_|_|_|_|_,_⟩<;>first|omega|(
  simp only[w12Flip,v7,v8];unfold matW12_s0;simp only[g,xQ,he]
  simp only[w12Flip,cons_val,Fin.isValue];all_goals abel)
private lemma yg {p : Fin 12 → Prop} (j : p 0) (h1 : p 1) (h2 : p 2) (i : p 3)
 (h : p 4) (g : p 5) (f : p 6) (e : p 7) (d : p 8) (c : p 9) (b : p 10) (a : p 11) :
 ∀ k,p k:=fun ⟨k,hk⟩=>by
 rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_;exacts[j,h1,h2,i,h,g,f,e,d,c,b,a,by omega]
private lemma YS {R : Type*} [CommRing R] (r : R) (k : Fin 12) (x : R) :
 r•e12 k x=e12 k (r*x):=funext fun j=>by change r*e12 k x j=_;dsimp only[e12];split_ifs<;>simp
private def Z6 {R : Type*} [CommRing R] (u v p l : R) : Matrix (Fin 12) (Fin 12) R :=
 let m:=p*v-u;let z:=l*l-u*l+v;let a:=p*m
 fun
 | 0=>e12 0 (p^4) | 1=>e12 8 p | 2=>e12 0 (p*a)+e12 1 (p^2)+e12 2 (p*u)+e12 8 (-(p*v))
 | 3=>e12 9 p | 4=>e12 10 p | 5=>e12 0 (p*a*l)+e12 3 (p^2)+e12 5 (p*u)+e12 9 (-(p*v))
 | 6=>e12 0 (a*z)+e12 4 (p^2)+e12 6 (p*u)+e12 10 (-(p*v))
 | 7=>e12 0 (-(a*u))+e12 1 a+e12 2 (a*v)+e12 4 (-(p*u*l))+e12 5 (p*v)+e12 6 (u*z)+
  e12 7 (p*l)+e12 8 (-(m*(z+p*v*l)))+e12 9 (-(p*v*l))
 | 8=>e12 2 p | 9=>e12 5 p | 10=>e12 6 p | 11=>e12 11 (p*l)
private def yj {R : Type*} [CommRing R] (u v p l : R) : Matrix (Fin 12) (Fin 12) R :=
 let m:=p*v-u;let z:=l*l-u*l+v;let a:=p*m
 fun
 | 0=>e12 1 p | 1=>e12 0 (-(p*v))+e12 1 (p*u)+e12 2 (p^2)+e12 8 (p*a) | 2=>e12 0 p
 | 3=>e12 3 (p*l) | 4=>e12 7 p | 5=>e12 4 (p*l) | 6=>e12 6 (p*l)
 | 7=>e12 4 (-(p*v))+e12 5 (p*z)+e12 7 (p*u)+e12 8 (a*(u*z+p^2*l+p*a))
 | 8=>e12 8 (p^4) | 9=>e12 11 p | 10=>e12 8 (p*a)+e12 9 (p^2)+e12 10 (p*u)+e12 11 (-(p*v))
 | 11=>e12 10 p
private def Yi {R : Type*} [CommRing R] (u v p l d : R) : Fin 12 → R :=
 let m:=p*v-u;let z:=l*l-u*l+v
 ![p^4*d,p,p^7,p*l,z,p^7*l,p^6*z,-(p^6*u)+p^2*v*(u*z+p^2*l+p^2*m)-m*z,p^4,p^4*l,p^3*z,0]
private def Yw {R : Type*} [CommRing R] (u v p l d : R) : Fin 12 → R :=
 let m:=p*v-u;let z:=l*l-u*l+v;let k:=u*z+p^2*l+p^2*m
 ![p^4,p^7,p,0,p^3*k,p^2*z+p^3*v*l-p*m,0,p^6*k,p^4*d,p,p^7,p^4]
open Matrix in
private lemma QQ {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) (e : Rˣ)
 (n : ((e : R) - a) * ((e : R) - b) * ((e : R) - c) = 0) :
 let u:=sym1 (a:R) b c;let v:=sym2 (a:R) b c
 let p:=((a*b*c:Rˣ):R);let l:=(e:R)
 l^3-u*l^2+v*l-p=0∧ p^3*(p*v-u)*d-(p^8-u*p^5+v*p^2-1)=0∧ p•matW12_s0 a b c w mu e=Z6 u v p l∧
 p•matW12_s1 a b c w mu e=yj u v p l∧ (p^4)•vecW12_t0 a b c w mu d e=Yi u v p l d∧
 (p^4)•vecW12_t1 a b c w mu d e=Yw u v p l d:=by
 obtain⟨hp,hw,w',hg,hmd⟩:=Yy hSC;have s:=y4 hSC
 let u:=sym1 (a:R) b c;let v:=sym2 (a:R) b c;let l:=(e:R)
 let p:=((a*b*c:Rˣ):R);let q:=(((a*b*c)⁻¹:Rˣ):R);let m:=p*v-u;let z:=l*l-u*l+v
 let t:=p*q;have r:(a:R)*b*c=p:=by simp[p]
 have hc:l^3-u*l^2+v*l-p=0:=by dsimp only[u,v,l,sym1,sym2];linear_combination n+r
 have E:p*((e⁻¹:Rˣ):R)=z:=z8 e (by linear_combination p*e.mul_inv-hc)
 have hm:((e⁻¹:Rˣ):R)=q*z:=z8 (a*b*c) (by linear_combination E-z*hp)
 have hd:p^3*m*d-(p^8-u*p^5+v*p^2-1)=0:=
  z8 (a*b*c) (by linear_combination hmd-d*hg)
 have o:mu*((w⁻¹:Rˣ):R)=p*m:=s
 have F {X Y:Matrix (Fin 12) (Fin 12) R} (h:∀ i,X i=Y i):X=Y:=ext fun i j=>xx (h i) j
 have G {k:Fin 12} {x y:R} (h:x=y):e12 k x=e12 k y:=xw (e12 k) h
 have H {f g f' g':Fin 12->R} (h1:f=f') (h2:g=g'):f+g=f'+g':=congrArg₂ (·+·) h1 h2
 refine⟨hc,hd,F (by
   apply yg;all_goals (
    change p•matW12_s0 a b c w mu e _=_;simp only[Z6,matW12_s0,o,hw,hm,vH,YS]
    repeat' first|apply H|apply G
    all_goals first|ring1|skip)
   · linear_combination p*m*z*hp
   · linear_combination -(p*m*u)*hp
   · linear_combination p*m*hp
   · linear_combination p*m*v*hp
   · linear_combination u*z*hp
   · linear_combination -(m*(z*(t+1)+p*v*l))*hp),F (by
   apply yg;all_goals (
    change p•matW12_s1 a b c w mu e _=_;simp only[yj,matW12_s1,o,hw,hm,vH,YS]
    repeat' first|apply H|apply G
    all_goals first|ring1|skip)
   · linear_combination p*z*hp
   · linear_combination p*m*u*z*hp),funext (by
   apply yg;all_goals (
    change p^4*vecW12_t0 a b c w mu d e _=Yi u v p l d _
    simp only[Yi,vecW12_t0,cons_val,Fin.isValue,hw,w',hm,hg];first|ring1|skip)
   · linear_combination p*(t^2+t+1)*hp
   · linear_combination p*l*(t^2+t+1)*hp
   · linear_combination z*(t^3+t^2+t+1)*hp
   · linear_combination p^6*z*hp
   · linear_combination
      (p^2*v*(u*z*(t+1)+p^2*l+p^2*m*(t^3+t^2+t+1))-m*z*(t^4+1)*(t^3+t^2+t+1)-p^6*u)*hp
   · linear_combination p^3*z*hp),funext (by
   apply yg;all_goals (
    change p^4*vecW12_t1 a b c w mu d e _=Yw u v p l d _
    simp only[Yw,vecW12_t1,cons_val,Fin.isValue,hw,w',hm,hg];first|ring1|skip)
   · linear_combination p*(t^2+t+1)*hp
   · linear_combination p^3*(u*z+p^2*m*(t^2+t+1))*hp
   · linear_combination (p^2*z*(t+1)+p^3*v*l-p*m*(t^6+t^5+t^4+t^3+t^2+t+1))*hp
   · linear_combination p^6*(u*z+p^2*m*(t^2+t+1))*hp
   · linear_combination p*(t^2+t+1)*hp)⟩
open Matrix in
private lemma qR {R : Type*} [CommRing R] (a b c : Rˣ) (Q X : Matrix (Fin 12) (Fin 12) R)
 (d : ((a * b * c : Rˣ) : R) • X = Q) (i j : Fin 12) : ((a*b*c:Rˣ):R)^4*
 (((X-algebraMap R _ a)*(X-algebraMap R _ b)*(X-algebraMap R _ c)) i j)= ((a*b*c:Rˣ):R)*
 ((vecMul (vecMul (Q i) Q-(((a*b*c:Rˣ):R)*sym1 (a:R) b c)•Q i+
 e12 i (((a*b*c:Rˣ):R)^2*sym2 (a:R) b c)) Q - e12 i (((a*b*c:Rˣ):R)^4)) j):=by
 let u:=sym1 (a:R) b c;let v:=sym2 (a:R) b c;let p:=((a*b*c:Rˣ):R)
 have g:(p^3)•((X-aM R _ a)*(X-aM R _ b)*(X-aM R _ c))=
  Q*(Q*Q)-(p*u)•(Q*Q)+(p^2*v)•Q-aM R _ (p^4):=by
  rw[YB,show (a:R)*b*c=p by simp[p],←d]
  simp only[QU,mul_sub,xk,QV,QW,Matrix.mul_one]
  ext r s;simp only[X3,xJ,X2,QX];dsimp only[p,u,v];ring1
 have e:=xx (xx g i) j;rw[X2,QX] at e
 have f (x:R):p^4*x=p*(p^3*x):=by ring1
 rw[f,e];congr 1
 change vecMul (Q i) (Q*Q) j-p*u*vecMul (Q i) Q j+p^2*v*Q i j-
  (aM R _ (p^4):Matrix (Fin 12) (Fin 12) R) i j=_
 by_cases h:i=j<;>simp[p,u,v,←vecMul_vecMul,sub_vecMul,add_vecMul,vW,zs,QU,e12,h,eq_comm]
open Matrix in
private lemma Qk {R : Type*} [CommRing R] {u v p l : R} (hc : l ^ 3 - u * l ^ 2 + v * l - p = 0) :
 let Q2:=(Z6 u v p l).submatrix w12Flip w12Flip
 Z6 u v p l*Q2=Q2*Z6 u v p l:=by
 have c (k) (r:R) (M:Fin 12->Fin 12->R):vecMul (e12 k r) M=r•M k:=zs k r M
 have d (f g) (M:Fin 12->Fin 12->R):vecMul (f+g) M=vecMul f M+vecMul g M:=vL M f g
 have e (k) (x:R):e12 k x∘w12Flip=e12 (w12Flip k) x:=funext fun j=>if_congr
  ⟨fun h=>by rw[←h,zx],fun h=>by rw[h,zx]⟩ rfl rfl
 have m (f g:Fin 12->R):(f+g)∘w12Flip=f∘w12Flip+g∘w12Flip:=rfl
 intro Q2;have h2 (k) (j):Q2 k j=Z6 u v p l (w12Flip k) (w12Flip j):=rfl
 have a (k) (r:R):vecMul (e12 k r) Q2=r•Q2 k:=zs k r Q2
 have b (f g):vecMul (f+g) Q2=vecMul f Q2+vecMul g Q2:=vL Q2 f g
 have hl (i j):(Z6 u v p l*Q2) i j=vecMul (Z6 u v p l i) Q2 j:=rfl
 have hr (i j):(Q2*Z6 u v p l) i j=vecMul (Z6 u v p l (w12Flip i)∘w12Flip) (Z6 u v p l) j:=rfl
 refine ext (yg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_);all_goals (
  intro j;rw[hl,hr]
  simp only[show ∀ k,w12Flip k=![11,10,9,6,4,5,3,7,8,2,1,0] k from fun _=>rfl,
   cons_val,Fin.isValue,Z6,m,e,b,a,d,c]
  simp only[xQ,x8,QX,h2,Z6,w12Flip,cons_val,Fin.isValue]
  revert j;apply yg;all_goals (
   simp only[e12,cons_val,Fin.isValue,Fin.reduceEq,↓reduceIte,Xc,Xd]
   first|rfl|ring1|skip))
 · linear_combination -(p^2*(p*v-u))*hc
 · linear_combination p^2*(p*v-u)*hc
 · linear_combination u*p*hc
 · linear_combination -(u*p)*hc
open Matrix in
private lemma Ql {R : Type*} [CommRing R] {u v p l : R} (hc : l ^ 3 - u * l ^ 2 + v * l - p = 0) :
 Z6 u v p l*yj u v p l*Z6 u v p l= yj u v p l*Z6 u v p l*yj u v p l:=by
 obtain⟨A,hA⟩:∃ A,A=Z6 u v p l:=⟨_,rfl⟩;obtain⟨B,hB⟩:∃ B,B=yj u v p l:=⟨_,rfl⟩
 have d0 (f g):vecMul (f+g) A=vecMul f A+vecMul g A:=vL A f g
 have d1 (f g):vecMul (f+g) B=vecMul f B+vecMul g B:=vL B f g
 have c0 (k) (r:R):vecMul (e12 k r) A=r•Z6 u v p l k:=hA.symm▸zs k r _
 have c1 (k) (r:R):vecMul (e12 k r) B=r•yj u v p l k:=hB.symm▸zs k r _
 have b0 (k):A k=Z6 u v p l k:=by rw[hA]
 have b1 (k):B k=yj u v p l k:=by rw[hB]
 rw[←hA,←hB];refine ext (yg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_);all_goals (
  intro j;change vecMul (vecMul (A _) B) A j=vecMul (vecMul (B _) A) B j;revert j;rw[b0,b1]
  first|(simp only[Z6,yj,Fin.isValue,c0,c1,YS];intro j;dsimp only[e12];split_ifs<;>ring1)|
   (simp only[Z6,yj,Fin.isValue,d0,d1,c0,c1,YS,vH];apply yg;all_goals (
     simp only[e12,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe];first|done|ring1|skip)))
 · linear_combination -(p^3)*hc
 · linear_combination -(u*p^2)*hc
 · linear_combination -(u*p^3*(p*v-u))*hc
 · linear_combination u*p^3*(p*v-u)*hc
 · linear_combination -(p^3*(p*v-u))*hc
 · linear_combination p^2*(p*v-u)*(p^2*l+u*l^2+u*v-u^2*l)*hc
 · linear_combination -(p^4*(p*v-u))*hc
 · linear_combination u*p^3*(p*v-u)*hc
 · linear_combination -(u^2*p^3*(p*v-u))*hc
 · linear_combination -(v*p^3)*hc
 · linear_combination -(u*v*p^2)*hc
 · linear_combination p^3*(p*v-u)*hc
open Matrix in
private lemma Q3 {R : Type*} [CommRing R] {u v p l d : R} (hc : l ^ 3 - u * l ^ 2 + v * l - p = 0)
 (hd : p ^ 3 * (p * v - u) * d - (p ^ 8 - u * p ^ 5 + v * p ^ 2 - 1) = 0) (i j : Fin 12) :
 let Q:=Z6 u v p l
 p*((vecMul (vecMul (Q i) Q-(p*u)•Q i+e12 i (p^2*v)) Q-e12 i (p^4)) j)=
 p^4*(p*v-u)*e12 0 (Yi u v p l d i) j:=by
 obtain⟨A,hA⟩:∃ A,A=Z6 u v p l:=⟨_,rfl⟩;intro Q;rw[show Q=A from hA.symm]
 have a (k) (r:R):vecMul (e12 k r) A=r•Z6 u v p l k:=hA.symm▸zs k r _
 have da (f g):vecMul (f+g) A=vecMul f A+vecMul g A:=vL A f g
 have ds (f g):vecMul (f-g) A=vecMul f A-vecMul g A:=sub_vecMul A f g
 have b0 (k):A k=Z6 u v p l k:=by rw[hA]
 revert i j;apply yg;all_goals (
  rw[b0];simp only[Z6,Yi,cons_val,Fin.isValue,ds,da,a,YS,vH]
  apply yg;all_goals (
   simp only[e12,xQ,vI,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe,xT,Xc]
   first|done|ring1|skip))
 · linear_combination -(p^5)*hd
 · linear_combination u*p^3*(p*v-u)*(l^2+p^3*l+v-u*l-u*p^3)*hc
 · linear_combination -(p^3*(p*v-u))*hc
 · linear_combination u*p^3*l*hc
 · linear_combination p^4*hc
 · linear_combination p^3*(p*v-u)*(-l-v*p+u)*hc
 · linear_combination -(v*p^4)*hc
 · linear_combination -(u*v*p^3)*hc
 · linear_combination p^4*hc
open Matrix in
private lemma Q6 {R : Type*} [CommRing R] {u v p l d : R} (hc : l ^ 3 - u * l ^ 2 + v * l - p = 0)
 (hd : p ^ 3 * (p * v - u) * d - (p ^ 8 - u * p ^ 5 + v * p ^ 2 - 1) = 0) (i j : Fin 12) :
 let Q:=yj u v p l
 p*((vecMul (vecMul (Q i) Q-(p*u)•Q i+e12 i (p^2*v)) Q-e12 i (p^4)) j)=
 p^4*(p*v-u)*e12 8 (Yw u v p l d i) j:=by
 obtain⟨A,hA⟩:∃ A,A=yj u v p l:=⟨_,rfl⟩;intro Q;rw[show Q=A from hA.symm]
 have a (k) (r:R):vecMul (e12 k r) A=r•yj u v p l k:=hA.symm▸zs k r _
 have da (f g):vecMul (f+g) A=vecMul f A+vecMul g A:=vL A f g
 have ds (f g):vecMul (f-g) A=vecMul f A-vecMul g A:=sub_vecMul A f g
 have b0 (k):A k=yj u v p l k:=by rw[hA]
 revert i j;apply yg;all_goals (
  rw[b0];simp only[yj,Yw,cons_val,Fin.isValue,ds,da,a,YS,vH]
  apply yg;all_goals (
   simp only[e12,xQ,vI,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe,xT,Xc]
   first|done|ring1|skip))
 · linear_combination p^4*hc
 · linear_combination p^4*hc
 · linear_combination p^4*hc
 · linear_combination u*p^4*(p*v-u)*hc
 · linear_combination p^4*hc
 · linear_combination p^4*hc
 · linear_combination -(p^5)*hd
open Matrix in
private lemma YM {R : Type*} [CommRing R] {a b c w : Rˣ} {mu o : R} (hSC : VO a b c w mu o) (q : Rˣ)
 (z : ((q : R) - a) * ((q : R) - b) * ((q : R) - c) = 0) :
 let s:=matW12_s a b c w mu q;let t:=matW12_t a b c w mu o q
 (∀{i j},i.1+2≤j.1->s i*s j=s j*s i)∧ (∀{i j},j.1=i.1+1->s i*s j*s i=s j*s i*s j)∧
 (∀ i,t i*t i=o•t i)∧(∀{i j},i.1+2≤j.1->t i*t j=t j*t i)∧
 (∀{i j},AdjIdx (n:=4) i j->t i*t j*t i=t i)∧ (∀{i j},FarIdx (n:=4) i j->s i*t j=t j*s i)∧
 (∀ i,s i*t i=(w:R)•t i)∧(∀ i,t i*s i=(w:R)•t i)∧
 (∀{i j},AdjIdx (n:=4) i j->t i*s j*t i=((w⁻¹:Rˣ):R)•t i)∧
 (∀{i j},AdjIdx (n:=4) i j->s i*s j*t i=t j*s i*s j)∧
 ∀ i,(s i-algebraMap R _ a)*(s i-algebraMap R _ b)*(s i-algebraMap R _ c)= mu•t i:=by
 obtain⟨_,hw,_,hg,_⟩:=Yy hSC;obtain⟨hc,hd,p_,q_,u_,v_⟩:=QQ hSC q z
 let S0:=matW12_s0 a b c w mu q;let S1:=matW12_s1 a b c w mu q
 let F:=vecW12_t0 a b c w mu o q;let G:=vecW12_t1 a b c w mu o q
 have T (k:ℕ) {x y:R} (h:((a*b*c:Rˣ):R)^k*x=((a*b*c:Rˣ):R)^k*y):x=y:=
  z8 ((a*b*c)^k) (by rw[x6];exact h)
 have cm (k:ℕ) {X Y:Matrix (Fin 12) (Fin 12) R}
  (h:(((a*b*c:Rˣ):R)^k)•X=(((a*b*c:Rˣ):R)^k)•Y):X=Y:=
  ext fun i j=>T k (by
    have e:=xx (xx h i) j;simpa only[X2,QX] using e)
 let E (k:Fin 12) (f:Fin 12->R):Matrix (Fin 12) (Fin 12) R:=fun i=>e12 k (f i)
 have he (k j) (x:R):e12 k x (w12Flip j)=e12 (w12Flip k) x j:=if_congr
  ⟨fun h=>by rw[←h,zx],fun h=>by rw[h,zx]⟩ rfl rfl
 have ed (k) (r:R) (f:Fin 12->R):dotProduct (e12 k r) f=r*f k:=by simp[dotProduct,e12]
 have O (A:Matrix (Fin 12) (Fin 12) R) (k f):A*E k f=E k (fun i=>dotProduct (A i) f):=
  ext fun i j=>by rw[vY];by_cases h:j=k<;>simp[E,dotProduct,e12,h]
 have N (k f) (B:Matrix (Fin 12) (Fin 12) R) (m g) (h:B k=e12 m g):
  E k f*B=E m (fun i=>f i*g):=ext fun i _=>by
  change vecMul (e12 k (f i)) B _=_;rw[zs,h];simp[E,e12,mul_ite]
 have H (k f m g):E k f*E m g=E m (fun i=>f i*g k):=N k f _ m (g k) rfl
 have J {k} {f g:Fin 12->R} (h:∀ i,f i=g i):E k f=E k g:=ext fun i _=>by simp[E,h i]
 have L {r:R} {k} {f:Fin 12->R}:E k (fun i=>f i*r)=r•E k f:=ext fun i j=>by
  change e12 k (f i*r) j=r*e12 k (f i) j;dsimp only[e12];rw[Xa r,ite_mul,Xb]
 have P:matW12_t2 a b c w mu o q=E 11 (F∘w12Flip):=ext fun _ j=>if_congr
  ⟨fun h=>by rw[←zx j,h];rfl,fun h=>by rw[h];rfl⟩ rfl rfl
 have V {A Q:Matrix (Fin 12) (Fin 12) R} {f g:Fin 12->R} (hA:((a*b*c:Rˣ):R)•A=Q)
  (hf:(((a*b*c:Rˣ):R)^4)•f=g) (i):((a*b*c:Rˣ):R)^5*dotProduct (A i) f=dotProduct (Q i) g:=by
  have a':((a*b*c:Rˣ):R)•A i=Q i:=by rw[←hA];rfl
  rw[←a',←hf,dotProduct_smul,smul_dotProduct,QX,QX];ring1
 have Z {A B QA QB:Matrix (Fin 12) (Fin 12) R} {f g:Fin 12->R} (hA:((a*b*c:Rˣ):R)•A=QA)
  (hB:((a*b*c:Rˣ):R)•B=QB) (hf:(((a*b*c:Rˣ):R)^4)•f=g) (i):
  ((a*b*c:Rˣ):R)^6*dotProduct ((A*B) i) f=dotProduct (vecMul (QA i) QB) g:=by
  have a':(((a*b*c:Rˣ):R)^2)•(A*B) i=vecMul (QA i) QB:=by
    change ((((a*b*c:Rˣ):R)^2)•(A*B)) i=(QA*QB) i;rw[←hA,←hB,smul_mul_smul_comm,sq]
  rw[←a',←hf,dotProduct_smul,smul_dotProduct,QX,QX];ring1
 have U:(((a*b*c:Rˣ):R)^4)•(F∘w12Flip)=
  Yi (sym1 (a:R) b c) (sym2 (a:R) b c) ((a*b*c:Rˣ):R) q o∘w12Flip:=
  funext fun j=>xx u_ (w12Flip j)
 have W:let u:=sym1 (a:R) b c;let v:=sym2 (a:R) b c;let p:=((a*b*c:Rˣ):R)
  let l:=(q:R);let Q0:=Z6 u v p l;let Q1:=yj u v p l;let U0:=Yi u v p l o;let U1:=Yw u v p l o
  (∀ i,dotProduct (Q0 i) (U0∘w12Flip)=p*l*(U0∘w12Flip) i)∧
    (∀ i,dotProduct (Q0 i) U0=p*p^3*U0 i)∧(∀ i,dotProduct (Q1 i) U1=p*p^3*U1 i)∧
    (∀ i,dotProduct (vecMul (Q0 i) Q1) U0=p^2*U1 i)∧
    (∀ i,dotProduct (vecMul (Q1 i) Q0) U1=p^2*U0 i):=by
  clear S0 S1 F G P p_ q_ u_ v_ U
  generalize sym1 (a:R) b c=u,sym2 (a:R) b c=v,((a*b*c:Rˣ):R)=p,(q:R)=l,o=d at hc hd ⊢
  intro u v p l Q0 Q1 U0 U1
  have a0 (f g h:Fin 12->R):dotProduct (f+g) h=dotProduct f h+dotProduct g h:=add_dotProduct f g h
  let m:=p*v-u;let z:=l*l-u*l+v;let a:=p*m;let k:=u*z+p^2*l+p^2*m
  let u7:= -(p^6*u)+p^2*v*k-m*z;let w5:=p^2*z+p^3*v*l-p*m
  let V0:Fin 12->R:=![p^2,-(p^5*v*d)+p^2*u+p^9+p^5*a,p^5*d,p^2*l^2,p*u7,p*l*z,p^7*l*z,
   -(p*v*z)+p^8*l*z+p*u*u7+p^4*a*k,p^8,0,p^5*a+p^6*l+p^4*u*z,p^4*z]
  let V1:Fin 12->R:=![p^8,p^5*d,p^5*a+p^9+p^2*u-p^5*v*d,p^2,p^8,p^5*a*l+p*u*w5-p^2*v,
   p^4*a*z+p^5*k-p^8*v,-(p^4*a*u)+p^7*a+p*a*v-p^4*u*l*k+p*v*w5+p^7*l*k-
   p^4*m*(z+p*v*l)*d-p^2*v*l,p^2,p*w5,0,p^5*l]
  have hV0:mulVec Q1 U0=V0:=funext (by apply yg;all_goals (
   change dotProduct _ U0=V0 _;dsimp only[Q1,yj,Fin.isValue]
   simp only[a0,ed];dsimp only[U0,Yi,V0,m,z,a,k,u7,cons_val,Fin.isValue]
   first|done|ring1))
  have hV1:mulVec Q0 U1=V1:=funext (by apply yg;all_goals (
   change dotProduct _ U1=V1 _;dsimp only[Q0,Z6,Fin.isValue]
   simp only[a0,ed];dsimp only[U1,Yw,V1,m,z,a,k,w5,cons_val,Fin.isValue]
   first|done|ring1))
  simp only[←dotProduct_mulVec,hV0,hV1]
  refine⟨yg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,yg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
   yg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,yg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
   yg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals (
   dsimp only[Q0,Q1,Z6,yj,Fin.isValue];first|done|(
    simp only[a0,ed];first|done|(dsimp only[U0,U1,Yi,Yw,V0,V1,m,z,a,k,u7,w5,w12Flip,
     Function.comp_apply,cons_val,Fin.isValue];first|done|ring1|skip)))
  · linear_combination -(p^4)*hc
  · linear_combination -(p^7)*hc
  · linear_combination -(p)*hc
  · linear_combination p^3*hd
  · linear_combination p^3*l*hd
  · linear_combination p^2*(l^2+v-u*l)*hd
  · linear_combination -(u*p^2)*hd+p^2*(-v+u*p^4*l+u*v*p-u^2*p^4)*hc
  · linear_combination p^3*hd
  · linear_combination u*p^4*hc
  · linear_combination p^2*(p^2*l+v*p^3+u*l^2-u*p^2+u*v-u^2*l)*hd+p^3*(l+v*p-u)*hc
  · linear_combination p^3*hd
  · linear_combination -(p^3)*hd
  · linear_combination u*p^2*hc
  · linear_combination u*p^8*hc
  · linear_combination p^6*(p^3*l+u*p*l^2+2*u*v*p-u^2-u^2*p*l)*hc
  · linear_combination p^2*hc
  · linear_combination p^8*hc
  · linear_combination p^5*hc
  · linear_combination -(p^3)*hd
  · linear_combination p^2*(-l^2-v-v*p*l+u*l)*hd+u*p^5*(p^3-u)*hc
  · linear_combination v*p^7*hc
  · linear_combination u*p^2*(-l^2-v-v*p*l+u*l)*hd+p^4*(v*p^4+u*l-u*p^3+u*v*p-u^2+u^2*p^4
      -u^3*p)*hc
 refine vA (f:=w12Flip) (s:=matW12_s a b c w mu q) (t:=matW12_t a b c w mu o q) zx
  ⟨ext fun _ _=>rfl,ext fun i j=>by
    obtain⟨g,hg⟩:∃ g,g=w12Flip:=⟨_,rfl⟩;change S1 (w12Flip i) (w12Flip j)=S1 i j;nth_rw 2[←hg]
    revert i;apply yg;all_goals (
      dsimp only[S1,matW12_s1,w12Flip,cons_val,Fin.isValue];rw[hg]
      first|(rw[he];rfl)|(
       simp only[xQ,he];simp only[w12Flip,cons_val,Fin.isValue];first|done|abel_nf))⟩
  ⟨ext fun _ _=>rfl,ext fun i j=>by
    change E 8 G (w12Flip i) (w12Flip j)=E 8 G i j;revert i;apply yg;all_goals (
      dsimp only[E];rw[he];dsimp only[G,vecW12_t1,w12Flip,cons_val,Fin.isValue])⟩
  (cm 2 (by
    change ((a*b*c:Rˣ):R)^2•(S0*S0.submatrix w12Flip w12Flip)=
      ((a*b*c:Rˣ):R)^2•(S0.submatrix w12Flip w12Flip*S0)
    have h2:((a*b*c:Rˣ):R)•S0.submatrix w12Flip w12Flip=
      (Z6 (sym1 (a:R) b c) (sym2 (a:R) b c) ((a*b*c:Rˣ):R) q).submatrix w12Flip w12Flip:=
      by rw[←p_];rfl
    rw[sq,←smul_mul_smul_comm,←smul_mul_smul_comm,p_,h2];exact Qk hc))
  (cm 3 (by
    change ((a*b*c:Rˣ):R)^3•(S0*S1*S0)=((a*b*c:Rˣ):R)^3•(S1*S0*S1)
    have e (A B C:Matrix (Fin 12) (Fin 12) R):
      ((a*b*c:Rˣ):R)^3•(A*B*C)=(((a*b*c:Rˣ):R)•A)*(((a*b*c:Rˣ):R)•B)*(((a*b*c:Rˣ):R)•C):=by
      simp only[QW,QV,vK];congr 1;ring1
    rw[e,e,p_,q_];exact Ql hc))
  ⟨(H 0 F 0 F).trans L,(H 8 G 8 G).trans L⟩
  (by change E 0 F*matW12_t2 a b c w mu o q=matW12_t2 a b c w mu o q*E 0 F
      rw[P,H,O];ext i j
      simp only[E,e12,ed,Function.comp_apply,F,vecW12_t0,w12Flip,cons_val,Fin.isValue,Xc,ite_self])
  ⟨by change E 0 F*E 8 G*E 0 F=E 0 F;rw[H,H];exact J fun _=>by
        simp only[F,G,vecW12_t0,vecW12_t1,cons_val,Fin.isValue,xp],
   by change E 8 G*E 0 F*E 8 G=E 8 G;rw[H,H];exact J fun _=>by
        simp only[F,G,vecW12_t0,vecW12_t1,cons_val,Fin.isValue,xp]⟩
  ((xw (S0*·) P).trans ((O S0 11 _).trans ((J fun i=>T 5 (by
    rw[V p_ U,show ((a*b*c:Rˣ):R)^5*((F∘w12Flip) i*(q:R))=
      ((a*b*c:Rˣ):R)*(q:R)*((((a*b*c:Rˣ):R)^4•(F∘w12Flip)) i) by
      simp only[x8,QX];ring1,U];exact W.1 i)).trans
    ((N 11 _ S0 11 q rfl).symm.trans (xw (·*S0) P.symm)))))
  ⟨⟨(O S0 0 F).trans ((J fun i=>T 5 (by
      rw[V p_ u_,show ((a*b*c:Rˣ):R)^5*(F i*(w:R))=
        ((a*b*c:Rˣ):R)*(w:R)*((((a*b*c:Rˣ):R)^4•F) i) by
        simp only[x8,QX];ring1,u_,hw];exact W.2.1 i)).trans L),
    (O S1 8 G).trans ((J fun i=>T 5 (by
      rw[V q_ v_,show ((a*b*c:Rˣ):R)^5*(G i*(w:R))=
        ((a*b*c:Rˣ):R)*(w:R)*((((a*b*c:Rˣ):R)^4•G) i) by
        simp only[x8,QX];ring1,v_,hw];exact W.2.2.1 i)).trans L)⟩,
   (N 0 F S0 0 w rfl).trans L,(N 8 G S1 8 w rfl).trans L⟩
  ⟨by change E 0 F*S1*E 0 F=((w⁻¹:Rˣ):R)•E 0 F;rw[N 0 _ S1 1 1 rfl,H,←L]
      exact J fun _=>by simp only[F,vecW12_t0,cons_val,Fin.isValue,xp],
   by change E 8 G*S0*E 8 G=((w⁻¹:Rˣ):R)•E 8 G;rw[N 8 _ S0 2 1 rfl,H,←L]
      exact J fun _=>by simp only[G,vecW12_t1,cons_val,Fin.isValue,xp]⟩
  ⟨(O (S0*S1) 0 F).trans ((J fun i=>T 6 (by
      rw[Z p_ q_ u_,show ((a*b*c:Rˣ):R)^6*(G i*1)=
        ((a*b*c:Rˣ):R)^2*((((a*b*c:Rˣ):R)^4•G) i) by
        simp only[x8,QX];ring1,v_];exact W.2.2.2.1 i)).trans
      ((N 8 G (S0*S1) 0 1 (by
        change vecMul (S0 8) S1=_;dsimp only[S0,matW12_s0,Fin.isValue]
        rw[zs,vF];rfl)).symm.trans (XV (E 8 G) S0 S1).symm)),
   (O (S1*S0) 8 G).trans ((J fun i=>T 6 (by
      rw[Z q_ p_ v_,show ((a*b*c:Rˣ):R)^6*(F i*1)=
        ((a*b*c:Rˣ):R)^2*((((a*b*c:Rˣ):R)^4•F) i) by
        simp only[x8,QX];ring1,u_];exact W.2.2.2.2 i)).trans
      ((N 0 F (S1*S0) 8 1 (by
        change vecMul (S1 0) S0=_;dsimp only[S1,matW12_s1,Fin.isValue]
        rw[zs,vF];rfl)).symm.trans (XV (E 0 F) S1 S0).symm))⟩
  ⟨ext fun i j=>T 4 ((qR a b c _ S0 p_ i j).trans ((Q3 hc hd i j).trans (by
      change _=((a*b*c:Rˣ):R)^4*(mu*e12 0 (F i) j);rw[←hg,←u_]
      by_cases h:j=0<;>simp[e12,h];ring1))),
   ext fun i j=>T 4 ((qR a b c _ S1 q_ i j).trans ((Q6 hc hd i j).trans (by
      change _=((a*b*c:Rˣ):R)^4*(mu*e12 8 (G i) j);rw[←hg,←v_]
      by_cases h:j=8<;>simp[e12,h];ring1)))⟩
private def ze {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) (e : Rˣ)
 (f : ((e : R) - a) * ((e : R) - b) * ((e : R) - c) = 0) : VH R 4 a b
 c w mu d →ₐ[R] Matrix (Fin 12) (Fin 12) R:=
 let p:=YM hSC e f
 QuarticTangleAlgebra.zz (matW12_s a b c w mu e) (matW12_t a b c w mu d e)
  p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1
  p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2
private def zj {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) (e : Rˣ)
 (f : ((e : R) - a) * ((e : R) - b) * ((e : R) - c) = 0) : Matrix (Fin 12) (Fin 12) R :=
 Matrix.of fun k j=>ze hSC e f
  (QuarticTangleAlgebra.z7 (cellWord12 R a b c w mu d j)*
   QuarticTangleAlgebra.τ R 4 a b c w mu d 0) k 0
/-- Single-cup `12`-dimensional cell representation `W_λ` of `T_4(R)`. -/
noncomputable def repW12 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) :
    QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R] Matrix (Fin 12) (Fin 12) R :=
  tangleLiftLinear a b c w mu delta (matW12_s a b c w mu lam) (matW12_t a b c w mu delta lam)
/-- Invariant bilinear Gram matrix of the `12`-dimensional cell module `W_λ`. -/
noncomputable def gramW12 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta : R) (lam : Rˣ) :
    Matrix (Fin 12) (Fin 12) R :=
  Matrix.of fun k j => repW12 a b c w mu delta lam
    (QuarticTangleAlgebra.revElem (cellWord12 R a b c w mu delta j) *
      QuarticTangleAlgebra.τ R 4 a b c w mu delta 0) k 0
private lemma yJ {R : Type*} [CommRing R] {a b c w : Rˣ} {mu e : R} (hSC : VO a b c w mu e) (d : Rˣ)
 (f : ((d : R) - a) * ((d : R) - b) * ((d : R) - c) = 0) :
 repW12 a b c w mu e d=(ze hSC d f).toLinearMap:=
 qp (ze hSC d f)
  (fun _=>by unfold ze;exact QuarticTangleAlgebra.zF ..)
  (fun _=>by unfold ze;exact QuarticTangleAlgebra.Zk ..)
  (fun _=>by unfold ze;exact QuarticTangleAlgebra.zp ..)
private lemma zZ {R : Type*} [CommRing R] {a b c w : Rˣ} {mu e : R} (hSC : VO a b c w mu e) (d : Rˣ)
 (f : ((d : R) - a) * ((d : R) - b) * ((d : R) - c) = 0) : gramW12 a b c w mu e d=zj hSC d f:=by
 ext k j;simp only[gramW12,zj,yJ hSC d f,QuarticTangleAlgebra.Zv];rfl
private def yn {R : Type*} [Semiring R] (A B : Matrix (Fin 12) (Fin 12) R) : Matrix (Fin 12)
 (Fin 12) R:=fun i k=>
 A i 0*B 0 k+A i 1*B 1 k+A i 2*B 2 k+A i 3*B 3 k+A i 4*B 4 k+A i 5*B 5 k+A i 6*B 6 k+A i 7*B 7 k+
 A i 8*B 8 k+A i 9*B 9 k+A i 10*B 10 k+A i 11*B 11 k
private lemma yp {R : Type*} [Semiring R] (A B : Matrix (Fin 12) (Fin 12) R) : yn A B = A *
 B:=by ext;simp[yn,vY,Fin.sum_univ_succ,add_assoc]
private def qJ {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R)
 (s t : Matrix (Fin 12) (Fin 12) R) : Matrix (Fin 12) (Fin 12) R :=
 (((a*b*c)⁻¹:Rˣ):R)•(yn s s-sym1 (a:R) b c•s+algebraMap R _ (sym2 (a:R) b c)-(mu*((w⁻¹:Rˣ):R))•t)
private def ZB {R : Type*} [CommRing R] (a b c w : Rˣ) (mu d : R) (e : Rˣ) : Fin
 12->Matrix (Fin 12) (Fin 12) R:=
 let s1:=matW12_s1 a b c w mu e;let s2:=matW12_s2 a b c w mu e
 let f:=matW12_t1 a b c w mu d e;let g:=matW12_t2 a b c w mu d e
 let g1:=qJ a b c w mu s1 f;let g2:=qJ a b c w mu s2 g
 ![1,s1,g1,yn s2 s1,yn g2 s1,yn s2 g1,yn g2 g1,yn (yn s1 g2) s1,f,yn s2 f,yn g2 f,yn g f]
private def yD {R : Type*} [CommRing R] (a b c w : Rˣ) (mu d : R) (e : Rˣ) : Matrix
 (Fin 12) (Fin 12) R:=
 fun i j=>yn (ZB a b c w mu d e j) (matW12_t0 a b c w mu d e) i 0
open QuarticTangleAlgebra in
private lemma wad {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) (e : Rˣ)
 (f : ((e : R) - a) * ((e : R) - b) * ((e : R) - c) = 0) (g : Fin 3) : ze hSC e
 f (σ R 4 a b c w mu d g)=matW12_s a b c w mu e g∧ze hSC e f
 (σInv R 4 a b c w mu d g)=skeinInv a b c w mu (matW12_s a b c w mu e g)
 (matW12_t a b c w mu d e g)∧ze hSC e f (τ R 4 a b c w mu d g)=matW12_t a b c w mu d e g:=
 ⟨by unfold ze;exact zF ..,by unfold ze;exact Zk ..,
  by unfold ze;exact zp ..⟩
open QuarticTangleAlgebra Matrix in
private lemma ym {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) (e : Rˣ)
 (f : cubicPoly (a : R) (b : R) (c : R) (e : R) = 0) : zj hSC e f = yD a b c w mu d e:=by
 have h:=wad hSC e f
 have hw (ρ:VH R 4 a b c w mu d →ₐ[R] Matrix (Fin 12) (Fin 12) R)
   (hs:∀ g,ρ (σ R 4 a b c w mu d g)=matW12_s a b c w mu e g)
   (hi:∀ g,ρ (σInv R 4 a b c w mu d g)=
    qJ a b c w mu (matW12_s a b c w mu e g) (matW12_t a b c w mu d e g))
   (ht:∀ g,ρ (τ R 4 a b c w mu d g)=matW12_t a b c w mu d e g) (j):
   ρ (z7 (cellWord12 R a b c w mu d j))=ZB a b c w mu d e j:=by
  revert j;rintro⟨_|_|_|_|_|_|_|_|_|_|_|_|_,_⟩<;>first|omega|(
   simp only[cellWord12,ZB,v7,v8,zH,zg,Zw,zS,zE,vN,xl,hs,hi,ht,yp,QT,Fin.isValue]
   all_goals (first|(unfold matW12_s;rfl)|(unfold matW12_t;rfl)))
 ext i j;simp only[zj,V2,xl,hw _ (fun g=>(h g).1)
  (fun g=>by rw[(h g).2.1];simp only[qJ,skeinInv,yp]) (fun g=>(h g).2.2),(h 0).2.2,matW12_t,yD,yp]
open QuarticTangleAlgebra Matrix in
private lemma Zy {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) (e : Rˣ)
 (f : ((e : R) - a) * ((e : R) - b) * ((e : R) - c) = 0) (i : Fin 12) : ze hSC e
 f (cellWord12 R a b c w mu d i) 0=e12 i 1:=by
 let ρ:=ze hSC e f;have k:=wad hSC e f;have s2:matW12_s a b c w mu e 2=_:=wac a b c w mu e
 have hm {x y} {u} (hx:ρ x 0=e12 u 1):ρ (x*y) 0=ρ y u:=by
  rw[xl];change vecMul (ρ x 0) (ρ y)=_;rw[hx,zs,vF]
 have hi {x} {u v} (hx:ρ x 0=e12 u 1) (g) (hr:matW12_s a b c w mu e g v=e12 u 1):
   ρ (x*σInv R 4 a b c w mu d g) 0=e12 v 1:=funext fun q=>by
  have h:=xx (xx (show ρ (σ R 4 a b c w mu d g)*
   ρ (σInv R 4 a b c w mu d g)=1 by rw[←xl,zl,vN]) v) q
  simp only[ρ,(k g).1,vY,hr,X6,e12,ite_mul,xq,Xb,Finset.sum_ite_eq',
   Finset.mem_univ,↓reduceIte] at h
  rw[hm hx];dsimp only[ρ];rw[h];simp[e12,eq_comm]
 have m:ρ 1 0=e12 0 1:=funext fun _=>by simp[ρ,e12,X6,eq_comm]
 have o:ρ (σ R 4 a b c w mu d 1) 0=e12 1 1:=by
  rw[←xq (σ ..),hm m,(k 1).1];rfl
 have n:ρ (σInv R 4 a b c w mu d 1) 0=e12 2 1:=xq (σInv R 4 a b c w mu d 1)▸hi m
   1 rfl
 have p:=hi o 2 (v:=4) (by rw[s2];rfl)
 have l:ρ (τ R 4 a b c w mu d 1) 0=e12 8 1:=by
  rw[←xq (τ ..),hm m,(k 1).2.2];rfl
 fin_cases i
 exacts [m,o,n,by dsimp only[cellWord12];rw[hm o,(k 2).1,s2];rfl,p,
   by dsimp only[cellWord12];rw[hm n,(k 2).1,s2];rfl,hi n 2 (by rw[s2];rfl),
   by dsimp only[cellWord12];rw[hm p,(k 1).1];rfl,l,
   by dsimp only[cellWord12];rw[hm l,(k 2).1,s2];rfl,hi l 2 (by rw[s2];rfl),
   by dsimp only[cellWord12];rw[hm l,(k 2).2.2];exact funext fun j=>if_congr
        ⟨fun h=>by rw[←zx j,h];rfl,fun h=>by rw[h];rfl⟩ rfl rfl]
open QuarticTangleAlgebra in
private lemma ZC {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) (e : Rˣ)
 (f : ((e : R) - a) * ((e : R) - b) * ((e : R) - c) = 0)
 (g : IsUnit (zj hSC e f).det) : Function.Surjective (ze hSC e f) :=
 waa (ze hSC e f) (τ R 4 a b c w mu d 0)
  (fun j=>z7 (cellWord12 R a b c w mu d j)) (cellWord12 R a b c w mu d)
  (fun _ _ h=>by rw[(wad hSC e f 0).2.2];exact if_neg h)
  (fun i _=>by rw[Zy hSC e f i];rfl) g
open Matrix in
private lemma ZP {R : Type*} [CommRing R] {a b c w : Rˣ} {mu e : R} (hSC : VO a b c w mu e) (d : Rˣ)
 (f : ((d : R) - a) * ((d : R) - b) * ((d : R) - c) = 0) :
 let ρ:=ze hSC d f
 let g:=QuarticTangleAlgebra.τ R 4 a b c w mu e 0
 let s2:=QuarticTangleAlgebra.σ R 4 a b c w mu e 2
 ρ (g*s2*g)=(d:R)•ρ (g*g)∧ρ g 0 0=e:=by
 have h:=wad hSC d f;refine⟨ext fun i q=> ?_,by rw[(h 0).2.2];rfl⟩
 simp only[xl,(h 0).2.2,(h 2).1,X2,QX]
 change vecMul (vecMul (e12 0 _) _) _ q=(d:R)*vecMul (e12 0 _) _ q
 have j:matW12_s a b c w mu d 2 0=e12 0 (d:R):=xx (wac ..) 0;rw[zs,vW,j,zs,zs]
 simp only[x8,QX];ring1
/-- Kauffman spin-singlet. -/
def tlSinglet {R : Type*} [CommRing R] (a : Rˣ) : Bool → Bool → R
 | false,true=>((a⁻¹:Rˣ):R) | true,false=> -(a:R) | _,_=>0
/-- TL cup-cap matrix. -/
def tlMat {R : Type*} [CommRing R] {n : ℕ} (a : Rˣ) (i : Fin (n - 1)) : Matrix (Fin n → Bool)
  (Fin n → Bool) R :=
 let i0:Fin n:=⟨i.1,Nat.lt_of_lt_pred i.2⟩
 let i1:Fin n:=⟨i.1+1,Nat.add_lt_of_lt_sub i.2⟩
 Matrix.of fun f g=>if ∀ k,k≠i0→k≠i1→f k=g k then
  -(tlSinglet a (f i0) (f i1)*tlSinglet a (g i0) (g i1)) else 0
/-- TL crossing matrix. -/
def tlCross {R : Type*} [CommRing R] {n : ℕ} (a : Rˣ) (i : Fin (n - 1)) : Matrix (Fin n → Bool)
  (Fin n → Bool) R := (a : R) • 1 + ((a⁻¹ : Rˣ) : R) • tlMat a i
private def zy {n : ℕ} (f : Fin n → Bool) (p q : Fin n) (x y : Bool) (k : Fin n) : Bool :=
 if k=p then x else if k=q then y else f k
open Matrix in
private lemma waf {R : Type*} [CommRing R] {n : ℕ} (a : Rˣ) (i : Fin (n - 1))
 (v : (Fin n → Bool) → R) (f : Fin n → Bool) :
 let i0:Fin n:=⟨i.1,Nat.lt_of_lt_pred i.2⟩
 let i1:Fin n:=⟨i.1+1,Nat.add_lt_of_lt_sub i.2⟩
 (tlMat a i).mulVec v f= -tlSinglet a (f i0) (f i1)*(((a⁻¹:Rˣ):R)*
 v (zy f i0 i1 false true)-(a:R)*v (zy f i0 i1 true false)):=by
 intro i0 i1;have c:i0≠i1:=Fin.ne_of_val_ne (Nat.lt_succ_self i.1).ne
 let g1:=zy f i0 i1 false true;let g2:=zy f i0 i1 true false
 have b:g2≠g1:=fun h=>by simpa[g1,g2,zy] using xx h i0
 rw[mulVec,dotProduct,←Finset.add_sum_erase _ _ (Finset.mem_univ g1),
  ←Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨b,Finset.mem_univ g2⟩),Xi (fun g hg=>by
   rcases Finset.mem_erase.mp hg with ⟨h2,hg⟩;rcases Finset.mem_erase.mp hg with ⟨h1,_⟩
   rw[tlMat,V2];split_ifs with ho;swap;· exact Xb _
   have hu (x y) (e0:g i0=x) (e1:g i1=y):g=zy f i0 i1 x y:=funext fun k=>by
    by_cases c0:k=i0;· simp[zy,c0,e0]
    by_cases c1:k=i1;· simp[zy,c1,e1,show i1≠i0 from fun z=>c0 (c1.trans z)]
    simp only[zy,if_neg c0,if_neg c1];exact (ho k c0 c1).symm
   rw[show (⟨i.1,_⟩:Fin n)=i0 from rfl,show (⟨i.1+1,_⟩:Fin n)=i1 from rfl]
   cases e0:g i0<;>cases e1:g i1<;>first
  |exact (h1 (hu _ _ e0 e1)).elim
  |exact (h2 (hu _ _ e0 e1)).elim
  |simp[tlSinglet]),Xd]
 have d (x y):tlMat a i f (zy f i0 i1 x y)= -(tlSinglet a (f i0) (f i1)*tlSinglet a x y)
  :=by rw[tlMat,V2,if_pos fun k c0 c1=>by simp[zy,i0,i1,c0,c1]]
       simp[(show (⟨i.1,_⟩:Fin n)=i0 from rfl),(show (⟨i.1+1,_⟩:Fin n)=i1 from rfl),zy,c.symm]
 rw[d,d];simp only[tlSinglet,g1,g2];ring1
open Matrix in
private lemma yr {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu delta : R}
 (hw : w = -(a⁻¹ ^ 3)) (hmu : mu = ((a⁻¹ : Rˣ) : R) * ((w : R) - b) * ((w : R) - c))
 (hd : delta = -((a : R) ^ 2) - ((a⁻¹ : Rˣ) : R) ^ 2) :
 let s:=tlCross (n:=n) a;let t:=tlMat (n:=n) a
 (∀{i j},i.1+2≤j.1->s i*s j=s j*s i)∧ (∀{i j},j.1=i.1+1->s i*s j*s i=s j*s i*s j)∧
 (∀ i,t i*t i=delta•t i)∧(∀{i j},i.1+2≤j.1->t i*t j=t j*t i)∧ (∀{i j},AdjIdx i j->t i*t j*t i=t i)∧
 (∀{i j},FarIdx i j->s i*t j=t j*s i)∧ (∀ i,s i*t i=(w:R)•t i)∧(∀ i,t i*s i=(w:R)•t i)∧
 (∀{i j},AdjIdx i j->t i*s j*t i=((w⁻¹:Rˣ):R)•t i)∧ (∀{i j},AdjIdx i j->s i*s j*t i=t j*s i*s j)∧
 ∀ i,(s i-algebraMap R _ a)*(s i-algebraMap R _ b)*(s i-algebraMap R _ c)= mu•t i:=by
 let α:R:=a;let β:R:=((a⁻¹:Rˣ):R);have ha:α*β=1:=a.mul_inv
 have u (i):tlCross (n:=n) a i=α•1+β•tlMat a i:=rfl
 have Q (i):(tlMat (n:=n) a i)ᵀ=tlMat a i:=ext fun _ _=>by
  dsimp[tlMat];exact if_congr (by simp[eq_comm]) (by ring1) rfl
 have cp (i):(tlCross (n:=n) a i)ᵀ=tlCross a i:=by simp[u,Q]
 have V {A B:Matrix (Fin n->Bool) (Fin n->Bool) R} (h:∀ v f,A.mulVec v f=B.mulVec v f):
   A=B:=ext_of_mulVec_single fun _=>funext (h _)
 have e (i:Fin (n-1)):tlMat a i*tlMat a i=(-(α^2) - β^2)•tlMat a i:=
  V fun v f=>by
   have ui (p q x y z t):zy (zy f p q x y) p q z t=zy f p q z t:=
    funext fun _=>by simp only[zy];split_ifs<;>rfl
   have U:(⟨i.1+1,Nat.add_lt_of_lt_sub i.2⟩:Fin n)≠⟨i.1,Nat.lt_of_lt_pred i.2⟩:=
    Fin.ne_of_val_ne (Nat.succ_ne_self i.1)
   simp only[←mulVec_mulVec,smul_mulVec,x8,QX,waf,ui,zy,U,↓reduceIte,tlSinglet,α,β];ring1
 have o {i j:Fin (n-1)} (hij:i.1+2≤j.1):
     tlMat a i*tlMat a j=tlMat a j*tlMat a i:=V fun v f=>by
   have P {p q r:Fin n} (x y) (h0:r.1≠p.1) (h1:r.1≠q.1):zy f p q x y r=f r:=
     by simp[zy,Fin.ne_of_val_ne h0,Fin.ne_of_val_ne h1]
   have sw (p q r s:Fin n) (h:p.1+1 < r.1∧q.1 < r.1∧q.1 < s.1∧p.1 < s.1) (x y z t):
       zy (zy f p q x y) r s z t=zy (zy f r s z t) p q x y:=funext fun k=>by
     dsimp only[zy];split_ifs<;>first
    |rfl
    |(exfalso;simp only[Fin.ext_iff] at*;omega)
   let p:Fin n:=⟨i.1,Nat.lt_of_lt_pred i.2⟩;let q:Fin n:=⟨i.1+1,Nat.add_lt_of_lt_sub i.2⟩
   let r:Fin n:=⟨j.1,Nat.lt_of_lt_pred j.2⟩;let s:Fin n:=⟨j.1+1,Nat.add_lt_of_lt_sub j.2⟩
   have m:r.1≠p.1∧r.1≠q.1∧s.1≠p.1∧s.1≠q.1∧p.1≠r.1∧p.1≠s.1∧q.1≠r.1∧q.1≠s.1∧
     (p.1+1<r.1∧q.1<r.1∧q.1<s.1∧p.1<s.1):=by dsimp only[p,q,r,s];omega
   simp only[←mulVec_mulVec,waf,(show (⟨i.1,_⟩:Fin n)=p from rfl),(show (⟨i.1+1,
     _⟩:Fin n)=q from rfl),(show (⟨j.1,_⟩:Fin n)=r from rfl),(show (⟨j.1+1,_⟩:Fin n)=s from rfl)]
   simp only[P _ _ m.1 m.2.1,P _ _ m.2.2.1 m.2.2.2.1,P _ _ m.2.2.2.2.1 m.2.2.2.2.2.1,
     P _ _ m.2.2.2.2.2.2.1 m.2.2.2.2.2.2.2.1,sw p q r s m.2.2.2.2.2.2.2.2];ring1
 have E {i j:Fin (n-1)} (hij:j.1=i.1+1):
     tlMat a i*tlMat a j*tlMat a i=tlMat a i:=V fun v f=>by
   let p:Fin n:=⟨i.1,by omega⟩;let q:Fin n:=⟨i.1+1,by omega⟩;let r:Fin n:=⟨j.1+1,by omega⟩
   have u3 (a1 b1 c1 d1 a2 b2) (h:f r=d1):
       zy (zy (zy f p q a1 b1) q r c1 d1) p q a2 b2=zy f p q a2 b2:=funext fun k=>
     by by_cases h1:k=p;· simp only[zy,if_pos h1]
        by_cases h2:k=q;· simp only[zy,if_neg h1,if_pos h2]
        by_cases h3:k=r
        · subst h3;simp only[zy,if_neg h1,if_neg h2,↓reduceIte,h]
        · simp only[zy,if_neg h1,if_neg h2,if_neg h3]
   have L:p≠q:=Fin.ne_of_val_ne (by dsimp[p,q];omega)
   have J:p≠r:=Fin.ne_of_val_ne (by dsimp[p,r];omega)
   have T:q≠r:=Fin.ne_of_val_ne (by dsimp[q,r];omega)
   simp only[XV,←mulVec_mulVec,waf,(show (⟨i.1,_⟩:Fin n)=p from rfl),
     (show (⟨i.1+1,_⟩:Fin n)=q from rfl),(show (⟨j.1,_⟩:Fin n)=q from XZ hij),
     (show (⟨j.1+1,_⟩:Fin n)=r from rfl)]
   simp only[zy,L,L.symm,J,J.symm,T.symm,↓reduceIte]
   change _=_*(β*v (zy f p q false true) - α*v (zy f p q true false))
   generalize tlSinglet a (f p) (f q)=sg
   cases hf:f r<;>simp only[tlSinglet,u3 _ _ _ _ _ _ hf]<;>dsimp only[α,
     β] at ha ⊢<;>linear_combination sg*((a:R)*v (zy f p q true false)-((a⁻¹:Rˣ):R)*v (zy f
     p q false true))*((a:R)*((a⁻¹:Rˣ):R)+1)*ha
 have d {i j:Fin (n-1)} (h:AdjIdx i j):tlMat a i*tlMat a j*tlMat a i=tlMat a i:=
   h.elim E fun _=>by
     let H (f:Fin n->Bool) (k:Fin n):=!(f k.rev)
     let F:=Y5 (R:=R) (f:=H) fun _=>funext fun _=>by simp[H]
     let l (p:Fin (n-1)):Fin (n-1):=⟨n-2-p.1,by omega⟩
     have O (p):F (tlMat a (l p))=tlMat a p:=ext fun f g=>by
       have hs (x y):tlSinglet a (!y) (!x)=tlSinglet a x y:=by cases x<;>cases y<;>rfl
       have Y:(⟨(l p).1,Nat.lt_of_lt_pred (l p).2⟩:Fin n).rev=⟨p.1+1,
         Nat.add_lt_of_lt_sub p.2⟩:=XZ (by dsimp[Fin.rev,l];omega)
       have W:(⟨(l p).1+1,Nat.add_lt_of_lt_sub (l p).2⟩:Fin n).rev=⟨p.1,
         Nat.lt_of_lt_pred p.2⟩:=XZ (by dsimp[Fin.rev,l];omega)
       change tlMat a (l p) (H f) (H g)=tlMat a p f g;simp only[tlMat,V2,H];rw[Y,W,hs,hs]
       exact if_congr ⟨fun h k c0 c1=>Bool.not_inj (by
         have z:=h k.rev (fun t=>c1 (by rw[←Y,←t,Fin.rev_rev])) (fun t=>c0 (by rw[←W,←t,
           Fin.rev_rev]))
         rwa[Fin.rev_rev] at z),
           fun h k c0 c1=>xw (!·) (h k.rev (fun z=>c1 (Fin.rev_injective (z.trans W.symm)))
           (fun z=>c0 (Fin.rev_injective (z.trans Y.symm))))⟩ rfl rfl
     rw[←O i,←O j,←xl,←xl,E (by dsimp[l];omega)]
 have N:(w:R)= -(β^3):=by simp[hw,β]
 have G (i):tlMat (n:=n) a i*tlCross a i=(w:R)•tlMat a i:=by
  simp only[u,xk,QV,xp,e i,vK,N,←add_smul];exact xw (·•_) (by linear_combination -α*ha)
 have br {p q} (h:AdjIdx p q):tlCross (n:=n) a p*tlCross a q*tlCross a p=
   (α^3)•1+α•tlMat a p+α•tlMat a q+β•(tlMat a p*tlMat a q)+
    β•(tlMat a q*tlMat a p):=by
  simp only[u,xj,xk,QW,QV,xq,xp,vH,vK,e p,d h]
  match_scalars;exacts [by ring1,by linear_combination -(α^2*β-α+β^3)*ha,
   by linear_combination α*ha,by linear_combination β*ha,by linear_combination β*ha]
 have Z {p q} (h:AdjIdx p q):tlCross (n:=n) a p*tlCross a q*tlMat a p=
   tlMat a q*tlMat a p:=by
  simp only[u,xj,xk,QW,QV,xq,xp,vH,vK,e p,d h];rw[←vF R (tlMat a q*tlMat a p)];match_scalars
  exacts[by linear_combination -(α^2+β^2)*ha,by linear_combination ha]
 refine⟨fun h=>by simp only[u,xj,xk,QW,QV,xq,xp,vH,vK,o h,Xa β α];abel,
   fun h=>by rw[br (Or.inl h),br (Or.inr h)];abel,fun i=>hd▸e i,o,d,
   fun hf=>by simp[u,xj,xk,hf.elim o fun h=>(o h).symm],
   fun i=>by simpa[Q,cp] using xw transpose (G i),G,
   fun h=>by simp only[u,xk,xj,QV,QW,xp,e,d h,vK,←add_smul];exact xw (·•_) (z8 w<|by
       rw[w.mul_inv,N];linear_combination (α^2*β^2+α*β+1+β^4)*ha),
   fun h=>(Z h).trans (by simpa[XV,Q,cp] using
     (xw transpose (Z h.symm)).symm),fun i=> ?_⟩
 have h2 (r:R):tlMat (n:=n) a i*(tlCross a i-aM R _ r)=
   ((w:R)-r)•tlMat a i:=by
  simp[QU,mul_sub,G i,sub_smul]
 rw[show tlCross (n:=n) a i-aM R _ a=β•tlMat a i by
  simp[u,α,QU],QW,h2 b,QW,QW,h2 c,vK,vK,hmu,QT]
private def Qe {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu delta : R} (hw : w = -(a⁻¹ ^ 3))
 (hmu : mu = ((a⁻¹ : Rˣ) : R) * ((w : R) - b) * ((w : R) - c))
 (hd : delta = -((a : R) ^ 2) - ((a⁻¹ : Rˣ) : R) ^ 2) : VH R n a b c w mu delta
 →ₐ[R] Matrix (Fin n->Bool) (Fin n->Bool) R:=
 let p:=yr (n:=n) (b:=b) (c:=c) hw hmu hd
 QuarticTangleAlgebra.zz (tlCross a) (tlMat a) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
  p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
  p.2.2.2.2.2.2.2.2.2.2
/-- Kauffman-bracket Temperley-Lieb representation `T_n(R) →ₗ[R] Mat_{2^n}(R)`. -/
noncomputable def repTL {R : Type*} [CommRing R] {n : ℕ} (a b c w : Rˣ) (mu delta : R) :
    QuarticTangleAlgebra R n a b c w mu delta →ₗ[R] Matrix (Fin n → Bool) (Fin n → Bool) R :=
  tangleLiftLinear a b c w mu delta (tlCross a) (tlMat a)
private lemma YN {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu d : R}
 (hw : w = 1) (hmu : mu = (1 - (a : R)) * (1 - b) * (1 - c)) (hd : d = 1) :
 let s:Fin (n-1)->R:=fun _=>1;let t:Fin (n-1)->R:=fun _=>1
 (∀{i j},i.1+2≤j.1->s i*s j=s j*s i)∧ (∀{i j},j.1=i.1+1->s i*s j*s i=s j*s i*s j)∧
 (∀ i,t i*t i=d•t i)∧(∀{i j},i.1+2≤j.1->t i*t j=t j*t i)∧ (∀{i j},AdjIdx i j->t i*t j*t i=t i)∧
 (∀{i j},FarIdx i j->s i*t j=t j*s i)∧ (∀ i,s i*t i=(w:R)•t i)∧(∀ i,t i*s i=(w:R)•t i)∧
 (∀{i j},AdjIdx i j->t i*s j*t i=((w⁻¹:Rˣ):R)•t i)∧ (∀{i j},AdjIdx i j->s i*s j*t i=t j*s i*s j)∧
 ∀ i,(s i-algebraMap R R a)*(s i-algebraMap R R b)*(s i-algebraMap R R c)=
 mu•t i:=by subst hw hmu hd;simp
private def qQ {R : Type*} [CommRing R] {n : ℕ} {a b c w : Rˣ} {mu delta : R} (hw : w = 1)
 (hmu : mu = (1 - (a : R)) * (1 - b) * (1 - c)) (hd : delta = 1) : VH R n a b c w mu delta →ₐ[R] R:=
 let p:=YN (n:=n) (a:=a) (b:=b) (c:=c) hw hmu hd
 QuarticTangleAlgebra.zz (fun _=>(1:R)) (fun _=>(1:R)) p.1 p.2.1 p.2.2.1
  p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
  p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2
/-- One-dimensional scalar augmentation `T_n(R) →ₗ[R] R` sending `σ_i, τ_i ↦ 1`. -/
noncomputable def repAug {R : Type*} [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu delta : R) :
    QuarticTangleAlgebra R n a b c w mu delta →ₗ[R] R :=
  tangleLiftLinear a b c w mu delta (fun _ => (1 : R)) (fun _ => (1 : R))
private def Yu : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ
 | 0=>![![3,0,-(3 / 2)],![0,0,1],![0,1,3 / 2]]
 | 1=>![![0,1,0],![1,3 / 2,0],![0,-(9 / 2),3]]
private def yY : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ
 | 0=>![![-(7 / 9),1 / 3,1],![0,0,0],![0,0,0]]
 | 1=>![![0,0,0],![0,0,0],![1,3,-(7 / 9)]]
open QuarticTangleAlgebra in
private lemma wal {R : Type*} [CommRing R] (a b c w : Rˣ) (mu d : R) :
 let e:=cupRight3Basis R a b c w mu d;let p:=((a*b*c:Rˣ):R)
 let g0:=σ R 3 a b c w mu d 0;let g1:=σ R 3 a b c w mu d 1
 let u:=sym1 (a:R) b c;let v:=sym2 (a:R) b c;let m:=mu*((w⁻¹:Rˣ):R)
 let f:=τ R 3 a b c w mu d 0
 (e 0*g0=(w:R)•e 0∧e 1*g0=e 3∧e 2*g0=m•e 0+p•e 1+u•e 2-v•e 3∧e 3*g0=e 2)∧
 (e 0*g1=e 1∧e 1*g1= -(v•e 0)+u•e 1+p•e 2+m•e 3∧e 2*g1=e 0∧e 3*g1=(w:R)•e 3)∧
 e 0*f=d•e 0∧e 1*f=((w⁻¹:Rˣ):R)•e 0∧e 2*f=(w:R)•e 0∧ e 3*f=e 0:=by
 intro e p g0 g1 u v m f;have h:AdjIdx (n:=3) 0 1:=VC rfl;have g:e 0=f:=xp f
 have i:=qe (R:=R) (n:=3) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=d)
 refine⟨⟨g.symm▸Zb 0,?_,?_,ZV h⟩,⟨g.symm▸rfl,?_,?_,?_⟩,
  g.symm▸yX 0,g.symm▸yy h,g.symm▸Z8 h,g.symm▸Z9 h⟩
 · dsimp[e,cupRight3Basis,cupWord4];rw[←zY h,QT,zn,xp]
 · dsimp[e,cupRight3Basis,cupWord4,u,v,p,m];rw[←ZV h,QT,i]
   simp only[QU,xk,mul_sub,QV,xp,ZV h,zY h,Z9 h];module
 · dsimp[e,cupRight3Basis,cupWord4,u,v,p,m];rw[QT,i]
   simp only[QU,xk,mul_sub,QV,xp];module
 · dsimp[e,cupRight3Basis,cupWord4];rw[QT,zn,xp]
 · dsimp[e,cupRight3Basis,cupWord4];rw[QT,Zb,QV]
/-- Universal braid-defect relation in `τ_0 T_3`. -/
theorem cupRight3_braid_defect (R : Type*) [CommRing R] (a b c w : Rˣ) (mu delta : R) :
  let e := cupRight3Basis R a b c w mu delta
  let s1:=sym1 (a:R) (b:R) (c:R); let s2:=sym2 (a:R) (b:R) (c:R)
  let p:=((a*b*c:Rˣ):R); let mw:=mu*((w⁻¹:Rˣ):R)
  (s2*p^2-p*s1-mw)•e 0+(s2*(w:R)-p*mw-s1*p^2)•e 1 +
   ((w:R)-p^3)•e 2+(-(p^2*mw+(s1-p*s2)*(w:R))) • e 3 = 0 := by
 intro e s1 s2 p mw;obtain⟨⟨a0,a1,a2,a3⟩,⟨b0,b1,b2,b3⟩,_⟩:=wal a b c w mu delta
 have hz:=xw (e 1* ·)<|sub_eq_zero.mpr <|
  QuarticTangleAlgebra.braid_rel (n:=3) (i:=0) (j:=1) (VC rfl)
 have nm (x y:VH R 3 a b c w mu delta): -x*y=-(x*y):=neg_mul x y
 simp only[Xc,mul_sub,←QT,e,a1,b3,QW,a3,b1,xj,sub_mul,nm,a0,a2,
  b0,b2] at hz;rw[←hz];dsimp only[s1,s2,p,mw];module
/-- Linear independence of `cupRight3Basis` implies `IsSelfConsistent`. -/
theorem reidemeister_selfConsistency_of_linearIndependent {R : Type*} [CommRing R] [Nontrivial R]
  {a b c w : Rˣ} {mu delta : R}
  (hli : LinearIndependent R (cupRight3Basis R a b c w mu delta)) :
  IsSelfConsistent a b c w mu delta := by
 have f {r0 r1 r2 r3:R} (h:r0•cupRight3Basis R a b c w mu delta 0+
   r1•cupRight3Basis R a b c w mu delta 1+r2•cupRight3Basis R a b c w mu delta 2+
   r3•cupRight3Basis R a b c w mu delta 3=0) (i):![r0,r1,r2,r3] i=0:=
  Fintype.linearIndependent_iff.mp hli _ (by simp[Fin.sum_univ_four,←h,add_assoc]) i
 have hd:=cupRight3_braid_defect R a b c w mu delta
 have hw:w=(a*b*c)^3:=xS<|by
  simpa[sub_eq_zero] using f hd 2
 have h0:sym2 (a:R) b c*((a*b*c:Rˣ):R)^2 -
   ((a*b*c:Rˣ):R)*sym1 (a:R) b c-mu*((w⁻¹:Rˣ):R)=0:=f hd 0
 refine⟨hw,?_,(sub_eq_zero.mp<|f (r1:=0) (r2:=0) (r3:=0) (by
  let e:=QuarticTangleAlgebra.σ R 3 a b c w mu delta 0
  let d:=QuarticTangleAlgebra.τ R 3 a b c w mu delta 0
  have h1 (r:R):(e-aM R _ r)*d=((w:R)-r)•d:=by
   rw[sub_mul,QuarticTangleAlgebra.Zi,QU,QW,xq,sub_smul (w:R) r d]
  have h0:cubicPoly (a:R) b c w•d=(mu*delta)•d:=calc
   cubicPoly (a:R) b c w•d=(e-aM R _ a)*(e-aM R _ b)*(e-aM R _ c)*d:=by
    rw[QT ((e-_)*(e-_)),h1,QV,QT,h1,QV,h1,vK,vK,cubicPoly];congr 1;ring1
   _=(mu*delta)•d:=by rw[QuarticTangleAlgebra.zP,QW,QuarticTangleAlgebra.yX,vK]
  rw[←sub_eq_zero,←sub_smul _ _ d] at h0;simpa[d,cupRight3Basis,cupWord4] using h0) 0).symm⟩
 rw[show mu=(w:R)*(sym2 (a:R) b c*((a*b*c:Rˣ):R)^2 -
  ((a*b*c:Rˣ):R)*sym1 (a:R) b c) by linear_combination -(w:R)*h0-mu*
  w.mul_inv,hw,canonicalMu];simp only[x6,xR];ring1
private alias VN := reidemeister_selfConsistency_of_linearIndependent
/-- Submodule `τ_0 T_3`. -/
abbrev cupRight3Submodule (R : Type*) [CommRing R] (a b c w : Rˣ) (mu delta : R) :
    Submodule R (QuarticTangleAlgebra R 3 a b c w mu delta) :=
  Submodule.span R (Set.range fun x => QuarticTangleAlgebra.τ R 3 a b c w mu delta 0 * x)
open QuarticTangleAlgebra Matrix in
/-- Five-stratum classification of `τ_0 T_3`. -/
theorem cupRight3_five_strata :
    (∀ (K : Type) [Field K] (a b c w : Kˣ) (mu delta : K),
      Module.finrank K (cupRight3Submodule K a b c w mu delta) ≤ 4) ∧
    (∃ (a b c w : ℚˣ) (mu delta : ℚ),
      IsSelfConsistent a b c w mu delta ∧
        Module.finrank ℚ (cupRight3Submodule ℚ a b c w mu delta) = 4) ∧
    (∃ (a b c w : ℚˣ) (mu delta : ℚ),
      Module.finrank ℚ (cupRight3Submodule ℚ a b c w mu delta) = 3) ∧
    (∃ (a b c w : ℚˣ) (mu delta : ℚ),
      Module.finrank ℚ (cupRight3Submodule ℚ a b c w mu delta) = 2) ∧
    (∃ (a b c w : ℚˣ) (mu delta : ℚ),
      Module.finrank ℚ (cupRight3Submodule ℚ a b c w mu delta) = 1) ∧
    (∃ (a b c w : ℚˣ) (mu delta : ℚ),
      mu ≠ 0 ∧ mu * delta = cubicPoly (a : ℚ) (b : ℚ) (c : ℚ) (w : ℚ) ∧
        (∀ i : Fin 2, QuarticTangleAlgebra.τ ℚ 3 a b c w mu delta i = 0) ∧
        Module.finrank ℚ (cupRight3Submodule ℚ a b c w mu delta) = 0 ∧
        Nonempty (QuarticTangleAlgebra ℚ 3 a b c w mu delta ≃ₐ[ℚ]
          CubicHeckeAlgebra ℚ 3 a b c)) := by
 have h4 (K) [Field K] (a b c w:Kˣ) (mu delta:K):
   vU K (cupRight3Submodule K a b c w mu delta)≤4:=by
  rw[show cupRight3Submodule _ a b c w mu delta=ZA _ a b c w mu delta from rfl,
   zJ];exact (finrank_range_le_card _).trans (by decide)
 have V {a b c w:ℚˣ} {mu delta:ℚ} {k} (v:Fin k->VH ℚ 3 a b c w mu delta)
   (hv:∀ i,cupRight3Basis ℚ a b c w mu delta i∈vT ℚ (Set.range v)):
   vU ℚ (cupRight3Submodule ℚ a b c w mu delta)≤k:=by
  have :=Module.Finite.span_of_finite ℚ (Set.finite_range v)
  refine (Submodule.finrank_mono ?_).trans ((finrank_range_le_card v).trans (by simp))
  rw[show cupRight3Submodule _ a b c w mu delta=ZA _ a b c w mu delta from rfl,zJ,
   Submodule.span_le];rintro _ ⟨i,rfl⟩;exact hv i
 have J {a b c w:ℚˣ} {mu delta:ℚ} {k}
   (f:VH ℚ 3 a b c w mu delta->Fin k→ℚ)
   (ha:∀ x y,f (x+y)=f x+f y) (hs:∀(r:ℚ) x,f (r•x)=r•f x)
   (idx:Fin k->Fin 4) (hg:∀ g:Fin k→ℚ,
    ∑ j,g j•f (cupRight3Basis ℚ a b c w mu delta (idx j))=0->∀ j,g j=0):
   k≤vU ℚ (cupRight3Submodule ℚ a b c w mu delta):=by
  have :Module.Finite ℚ (cupRight3Submodule ℚ a b c w mu delta):=by
   rw[show cupRight3Submodule _ a b c w mu delta=ZA _ a b c w mu delta from rfl,zJ]
   exact Module.Finite.span_of_finite ℚ (Set.finite_range _)
  let L:cupRight3Submodule ℚ a b c w mu delta →ₗ[ℚ] Fin k→ℚ:=
   ⟨⟨fun x=>f x.1,fun x y=>ha x.1 y.1⟩,fun r x=>hs r x.1⟩
  have hm (j):cupRight3Basis ℚ a b c w mu delta (idx j)∈
    cupRight3Submodule ℚ a b c w mu delta:=by
   rw[show cupRight3Submodule _ a b c w mu delta=ZA _ a b c w mu delta from rfl,
    zJ];exact QZ ⟨idx j,rfl⟩
  exact (XB k)▸(XY L (v:=fun j=>⟨_,hm j⟩)
   (Fintype.linearIndependent_iff.mpr hg)).fintype_card_le_finrank
 let d:=Units.mk0 (2:ℚ) (by norm_num);have h2:(d:ℚ)=2:=rfl
 let F:=Units.mk0 (3:ℚ) (by norm_num);have hw:(F:ℚ)=3:=rfl
 have O (a b c w:ℚˣ) (mu delta r0 r1 r2 r3:ℚ) (hr:
   let u:=sym1 (a:ℚ) b c;let v:=sym2 (a:ℚ) b c;let p:=((a*b*c:ℚˣ):ℚ);let m:=mu*((w⁻¹:ℚˣ):ℚ)
   ![r0,r1,r2,r3]=![v*p^2-p*u-m,v*w-p*m-u*p^2,(w:ℚ)-p^3,-(p^2*m+(u-p*v)*w)]:=by
    ext k;fin_cases k<;>(push_cast [sym1,sym2,h2];norm_num)):
   let e:=cupRight3Basis ℚ a b c w mu delta
   r0•e 0+r1•e 1+r2•e 2+r3•e 3=0:=by
  rw[show r0=_ from congrFun hr 0,show r1=_ from congrFun hr 1,
   show r2=_ from xx hr 2,show r3=_ from xx hr 3]
  exact cupRight3_braid_defect ℚ a b c w mu delta
 refine⟨h4,?_,?_,?_,?_,?_⟩
 · have hSC:VO (1:ℚˣ) 1 1 1 0 2:=
     ⟨xS (by norm_num),by norm_num [canonicalMu,sym1,sym2],by norm_num [cubicPoly]⟩
   refine⟨1,1,1,1,0,2,hSC,vv (h4 ..) ?_⟩;have P:=vC hSC
   refine J (fun x=>Zx hSC (shift x) 3) (fun x y=>by ext;simp[xm]) (fun r x=>by
     ext;simp) id fun g hg j=> ?_
   have he (q):=xx hg q
   simp only[Fin.sum_univ_four,Fin.isValue,id,xQ,x8,Pi.zero_apply,
     QX,cupRight3Basis,cupWord4,xl,vN,Y2,yG,ZI,
       (show Zg (m:=3) 0=1 from rfl),(show Zg (m:=3) 1=2 from rfl),(P 1).2.2,(P 2).1,
     (P 2).2.1,(P 2).2.2,skeinInv,vY,QU,X2,xJ,X3,X6,sym1,sym2] at he
   simp only[matM0_s,matM0_t,matM0_t1,xD,Fin.isValue] at he
   simp only[matM0_s0,matM0_t0,m0Flip,cons_val,Fin.isValue] at he
   have q0:=he 0;have q1:=he 1;have q2:=he 2;have W:=he 3
   simp only[sym1,sym2,cons_val,Fin.isValue,Fin.reduceEq,↓reduceIte] at q0 q1 q2 W
   norm_num at q0 q1 q2 W;fin_cases j;exacts[W,q2,q1,q0]
 · refine⟨d,-d⁻¹,1,F,-9,-(7 / 9),vv ?_ ?_⟩
   · have d0:=O d (-d⁻¹) 1 F (-9) (-(7 / 9)) 6 (-4) 4 (-6)
       (by ext k;fin_cases k<;>(push_cast [sym1,sym2,h2,hw];norm_num))
     let e:=cupRight3Basis ℚ d (-d⁻¹) 1 F (-9) (-(7 / 9));let v:=![e 0,e 1,e 3]
     have m (j):v j∈vT ℚ (Set.range v):=QZ ⟨j,rfl⟩
     have e_:e 2= -(3 / 2:ℚ)•v 0+v 1+(3 / 2:ℚ)•v 2:=eq_of_sub_eq_zero <|
       by rw[show e 2-(-(3/2:ℚ)•v 0+v 1+(3/2:ℚ)•v 2)=(4⁻¹:ℚ)•((6:ℚ)•e 0+(-4:ℚ)•e 1+(4:ℚ)•e
         2+(-6:ℚ)•e 3) by simp only[v,cons_val,Fin.isValue];module,d0,smul_zero]
     exact V v fun i=>by
       fin_cases i;exacts[m 0,m 1,
         (show e 2∈_ from e_▸add_mem (add_mem (Submodule.smul_mem _ _ (m 0)) (m 1))
         (Submodule.smul_mem _ _ (m 2))),m 2]
   · have p:qK (n:=3) d (-d⁻¹) 1 F (-9) (-(7 / 9)) Yu yY:=by
       have f3 {P:Fin 3->Prop} (a:P 0) (b:P 1) (c:P 2):∀ i,P i | ⟨0,_⟩=>a | ⟨1,_⟩=>b | ⟨2,_⟩=>c
       refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
       all_goals (intro i;first|(intro j h)|skip)
       all_goals (fin_cases i<;>first|(fin_cases j)|skip)
       all_goals first|omega|(rcases h with h|h<;>omega) |
         (ext r q;revert r q;apply f3<;>apply f3;all_goals (
            simp only[vY,vG]
            first|simp only[QU,X3,X2,
              X6,QX,uC,Units.val_inv_eq_inv_val,Units.val_one]|skip
            first|simp only[Fin.ext_iff,vl,Fin.val_one,Fin.val_two,Nat.reduceEqDiff,↓reduceIte]|skip
            simp only[Yu,yY,cons_val,Fin.isValue,h2,hw];norm_num))
     let ρ:=zz (n:=3) (a:=d) (b:= -d⁻¹) (c:=1) (w:=F) (mu:= -9) (delta:= -(7/9))
       Yu yY p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
       p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
       p.2.2.2.2.2.2.2.2.2.2
     refine J (fun x=>ρ x 0) (fun _ _=>by ext;simp[xm]) (fun _ _=>by ext;simp)
      ![0,1,3] fun g hg j=> ?_
     have he (q):=xx hg q
     simp only[ρ,vG,Fin.isValue,xQ,x8,Pi.zero_apply,
       QX,vZ,V0,cons_val,cupRight3Basis,cupWord4,xl,vN,zF,zp,vY,vG] at he
     simp only[(show Yu 1=![![0,1,0],![1,3/2,0],![0,-(9/2),3]] from rfl),
       (show yY 0=![![-(7/9),1/3,1],![0,0,0],![0,0,0]] from rfl),(show yY 1=![![0,0,0],
       ![0,0,0],![1,3,-(7/9)]] from rfl),cons_val,Fin.isValue] at he
     have q0:=he 0;have q1:=he 1;have q2:=he 2
     simp only[cons_val,X6,Fin.isValue,Fin.reduceEq,
       ↓reduceIte] at q0 q1 q2;norm_num at q0 q1 q2
     have U:g 0=0:=by linarith
     have T:g 1=0:=by linarith
     have Q:g 2=0:=by linarith
     fin_cases j;exacts[U,T,Q]
 · refine⟨1,-d,d,-1,-3,-2,vv ?_ ?_⟩
   · have d0:=O 1 (-d) d (-1) (-3) (-2) (-63) 0 63 (-63)
     obtain⟨_,⟨b0,_,b2,b3⟩,_⟩:=wal 1 (-d) d (-1) (-3) (-2)
     let e:=cupRight3Basis ℚ 1 (-d) d (-1) (-3) (-2);let v:=![e 2,e 3]
     have m (j):v j∈vT ℚ (Set.range v):=QZ ⟨j,rfl⟩
     have N:e 0=e 2-e 3:=eq_of_sub_eq_zero <|
       by rw[show e 0-(e 2-e 3)=(-63⁻¹:ℚ)•((-63:ℚ)•e 0+(0:ℚ)•e 1+(63:ℚ)•e 2+(-63:ℚ)•e 3) by
         module,d0,smul_zero]
     have e1:e 1=e 2:=by
       have h:=xw (· *σ ℚ 3 1 (-d) d (-1) (-3) (-2) 1) N
       dsimp only[e] at b0 b2 b3 N h;rw[sub_mul,b0,b2,b3,N,uC,Units.val_one] at h
       exact eq_of_sub_eq_zero (by rw[←sub_eq_zero.mpr h];module)
     exact V v fun i=>by fin_cases i;exacts [(show e 0∈_ from N.symm▸sub_mem (m 0) (m 1)),
       (show e 1∈_ from e1.symm▸m 0),m 0,m 1]
   · let ρ:=Qe (R:=ℚ) (n:=3) (a:=1) (b:= -d) (c:=d) (w:= -1) (mu:= -3)
       (delta:= -2) (xS (by norm_num)) (by push_cast [h2];norm_num) (by norm_num)
     have ht (g):ρ (τ ℚ 3 1 (-d) d (-1) (-3) (-2) g)=tlMat 1 g:=by
       dsimp only[ρ];unfold Qe;exact zp ..
     let gs:Fin 2->Fin 3->Bool:=![![true,false,false],![false,false,true]]
     refine J (fun x b=>ρ x ![false,true,false] (gs b)) (fun _ _=>by ext;simp)
       (fun _ _=>by ext;simp) ![0,3] fun g hg j=> ?_
     have mv (f q:Fin 3->Bool):(tlMat (n:=3) (1:ℚˣ) 0*tlMat (n:=3) (1:ℚˣ) 1) f q=mulVec (tlMat
       (n:=3) (1:ℚˣ) 0) (fun k=>tlMat (n:=3) (1:ℚˣ) 1 k q) f:=rfl
     have q0:=xx hg 0;have q1:=xx hg 1
     simp only[Fin.sum_univ_two,Fin.isValue,xQ,x8,Pi.zero_apply,QX,
       cons_val,cupRight3Basis,cupWord4,xl,vN,xp,ht,mv,waf] at q0 q1
     simp only[zy,tlMat,tlSinglet,V2,gs,Fin.forall_fin_succ,cons_val,Fin.ext_iff,
       vl,Fin.val_one,Nat.reduceEqDiff,↓reduceIte,Fin.isValue] at q0 q1
     norm_num at q0 q1;fin_cases j;exacts[q0 fun _ _=>rfl,q1 fun _ h=>(h rfl).elim]
 · refine⟨-d,1,1,1,0,1,vv ?_ ?_⟩
   · have d0:=O (-d) 1 1 1 0 1 (-12) (-3) 9 6
     obtain⟨⟨a0,a1,a2,a3⟩,⟨b0,b1,b2,b3⟩,_⟩:=wal (-d) 1 1 1 0 1
     have d1:=xw (· *σ ℚ 3 (-d) 1 1 1 0 1 1) d0;have d2:=xw (· *σ ℚ 3 (-d) 1 1 1 0 1 0) d0
     simp only[Xb,xj,QW,a0,a1,a2,a3,b0,b1,b2,b3] at d1 d2;let e:=cupRight3Basis ℚ (-d) 1 1 1 0 1
     have cl {l0 l1 l2} (U:l0=0) (T:l1=0) (Q:l2=0) (u v t:ℚ) {x} (hx:x-e 0=u•l0+v•l1+t•l2):x=e
       0:=
       eq_of_sub_eq_zero (by rw[hx,U,T,Q];simp)
     have Z:e 1=e 0:=cl d0 d1 d2 (1/14) (-(5/42)) (1/84) (by
       dsimp only[e] at d0 d1 d2 ⊢;push_cast [sym1,sym2,h2];module)
     have e_:e 2=e 0:=cl d0 d1 d2 (5/42) (1/42) (-(1/28)) (by
       dsimp only[e] at d0 d1 d2 ⊢;push_cast [sym1,sym2,h2];module)
     have Y:e 3=e 0:=cl d0 d1 d2 (1/42) (-(2/21)) (5/84) (by
       dsimp only[e] at d0 d1 d2 ⊢;push_cast [sym1,sym2,h2];module)
     have H:e 0∈vT ℚ (Set.range ![e 0]):=QZ ⟨0,rfl⟩
     exact V ![e 0] fun i=>by
       fin_cases i;exacts[H,Z.symm▸H,(show e 2∈_ from e_.symm▸H),(show e 3∈_ from Y.symm▸H)]
   · let ρ:=qQ (R:=ℚ) (n:=3) (a:= -d) (b:=1) (c:=1) (w:=1) (mu:=0)
       (delta:=1) rfl (by norm_num) rfl
     refine J (fun x _=>ρ x) (fun x y=>by ext;simp) (fun r x=>by ext;simp) ![0]
       fun g hg j=> ?_
     fin_cases j;simpa[ρ,qQ,zp,cupRight3Basis,cupWord4] using xx hg 0
 · have d0:=xw (· *τ ℚ 3 1 1 1 d 1 1 0)<|O 1 1 1 d 1 1 (-(1 / 2)) (5 / 2) 1
     (-(1 / 2))
   obtain⟨_,_,c0,c1,c2,c3⟩:=wal 1 1 1 d 1 1;simp only[Xb,xj,QW,c0,c1,c2,c3,vK,←add_smul] at d0
   have E:τ ℚ 3 1 1 1 d 1 1 0=0:=by
     have z:=(smul_eq_zero.mp d0).resolve_left (by push_cast [h2];norm_num)
     simpa[cupRight3Basis,cupWord4] using z
   have o (i:Fin 2):τ ℚ 3 1 1 1 d 1 1 i=0:=by
     fin_cases i
     · exact E
     · change τ ℚ 3 1 1 1 d 1 1 1=0
       rw[←Z9 (show AdjIdx (n:=3) 1 0 from Or.inr rfl),E,Xc,Xb]
   let l:=CubicHeckeAlgebra.y7 (R:=ℚ) (n:=3) (a:=1) (b:=1) (c:=1) (σ ℚ 3 1 1 1 d 1 1)
     (fun h=>braid_comm h) (fun h=>braid_rel (VC h)) fun i=>by
     rw[zP i,o i,smul_zero]
   have G (i):l (CubicHeckeAlgebra.sInv ℚ 3 1 1 1 i)=σInv ℚ 3 1 1 1 d 1 1 i:=
     (left_inv_eq_right_inv (zn i) (by
       rw[←(show l (CubicHeckeAlgebra.s ℚ 3 1 1 1 i)=σ ℚ 3 1 1 1 d 1 1 i from
         CubicHeckeAlgebra.ZL ..),←xl,CubicHeckeAlgebra.Ze,vN])).symm
   exact⟨1,1,1,d,1,1,one_ne_zero,by norm_num [h2,cubicPoly],o,
     by rw[show cupRight3Submodule ℚ 1 1 1 d 1 1=⊥ from Submodule.span_eq_bot.mpr
       fun _ ⟨_,hx⟩=>by simp[←hx,E],finrank_bot],⟨AlgEquiv.ofAlgHom zK l
       (CubicHeckeAlgebra.algHom_ext (fun _=>by simp[l,CubicHeckeAlgebra.ZL,
         zG]) fun i=>by change zK (l _)=_;rw[G,zv];rfl)
       (algHom_ext (fun _=>by change l (zK _)=_;rw[zG];unfold l;exact CubicHeckeAlgebra.ZL ..)
         (fun i=>by
           change l (zK _)=_;rw[zv,G];rfl)
         fun i=>by simp[o i])⟩⟩
namespace CubicHeckeAlgebra
private lemma yL {A : Type*} [Ring A] (s : Fin 3 → A) (b : s 0 * s 2 = s 2 * s 0)
 (c : s 0 * s 1 * s 0 = s 1 * s 0 * s 1) (a : s 1 * s 2 * s 1 = s 2 * s 1 * s 2) :
 (∀{i j:Fin 3},i.1+2≤j.1->s i*s j=s j*s i)∧∀{i j:Fin 3},j.1=i.1+1->s i *s j*s i=s j*s i*s j:=
 ⟨fun {i j} h=>by fin_cases i<;>fin_cases j<;>dsimp at h⊢<;> first|exact b|omega,
  fun {i j} h=>by
    fin_cases i<;>fin_cases j<;>dsimp at h⊢<;>first|exact c|exact a|omega⟩
private def ys {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {a b c : Rˣ}
 (s : Fin 3 → A) (f : s 0 * s 2 = s 2 * s 0) (g : s 0 * s 1 * s 0 = s 1 * s 0 * s 1)
 (e : s 1 * s 2 * s 1 = s 2 * s 1 * s 2)
 (d : ∀ i : Fin 3, (s i - algebraMap R A (a : R)) * (s i - algebraMap R A (b : R)) *
 (s i - algebraMap R A (c : R)) = 0) : VS R 4 a b c →ₐ[R] A :=
 let p:=yL s f g e
 y7 s p.1 p.2 d
private lemma y2 {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {a b c : Rˣ}
 (s : Fin 3 → A) h02 h01 h12 hcub (i : Fin 3) : ys (a := a) (b := b) (c := c) s h02 h01
 h12 hcub (CubicHeckeAlgebra.s R 4 a b c i)=s i:=by rw[ys,ZL]
end CubicHeckeAlgebra
/-- BMM block dimensions. -/
def bmmDim24 : Fin 24 → ℕ := ![1,1,1,2,2,2,3,3,3,3,3,3,3,6,6,6,6,6,6,8,8,8,9,9]
/-- Dimensions of all `28` blocks of `T_4` (`∑ d² = 1096`). -/
def wedDim28 (t : Fin 28) : ℕ :=
 if h:t.1 < 24 then bmmDim24 ⟨t.1,h⟩ else if t.1 < 27 then 12 else 4
private lemma Yq : ∑ t : Fin 24, bmmDim24 t ^ 2 = 648 := by decide
private lemma Ys : ∑ t : Fin 28, wedDim28 t ^ 2 = 1096 := by decide
/-- `1 × 1` BMM family `S(x)`. -/
def bmmMatS1 {R : Type*} [CommRing R] (x : R) : Fin 3 → Matrix (Fin 1) (Fin 1) R := fun _ => ![![x]]
/-- `2 × 2` BMM family `T(y, z)`. -/
def bmmMatT2 {R : Type*} [CommRing R] (y z : R) : Fin 3 → Matrix (Fin 2) (Fin 2) R
 | 0 | 2=>![![y,0],![y*z,z]] | 1=>![![z,-1],![0,y]]
/-- `3 × 3` BMM family `V(a, b, c)`. -/
def bmmMatV3 {R : Type*} [CommRing R] (a b c : R) : Fin 3 → Matrix (Fin 3) (Fin 3) R
 | 0 | 2=>![![c,0,0],![a*c+b^2,b,0],![b,1,a]] | 1=>![![a,-1,b],![0,b,-(a*c+b^2)],![0,0,c]]
/-- `3 × 3` BMM family `U(x, y)`. -/
def bmmMatU3 {R : Type*} [CommRing R] (x y : R) : Fin 3 → Matrix (Fin 3) (Fin 3) R
 | 0=>![![y,0,0],![0,x,0],![x,0,x]] | 1=>![![x,-x+y,-y],![0,y,-y],![0,0,x]]
 | 2=>![![x,0,0],![0,x,0],![-x,2*x,y]]
/-- `6 × 6` BMM family `V_6(x, y, z)`. -/
def bmmMatV6 {R : Type*} [CommRing R] (x y z : R) : Fin 3 → Matrix (Fin 6) (Fin 6) R
 | 0=>let q:=x*z+y^2;![![x,0,0,0,0,0],![q,y,0,0,0,0],![y,1,z,0,0,0],![0,0,0,x,0,0],![0,
    0,0,0,x,0],![0,0,0,1,0,y]]
 | 1=>let q:=x*z+y^2;![![z,-1,y,-1,-y,x],![0,y,-q,0,0,-(x*y)],![0,0,x,0,0,0],![0,0,0,
    y,q,-(x*y)],![0,0,0,0,x,0],![0,0,0,0,0,x]]
 | 2=>let q:=x*z+y^2;![![x,0,0,0,0,0],![0,x,0,0,0,0],![0,0,x,0,0,0],![q,0,0,y,0,0],
    ![-y,0,0,-1,z,0],![0,1,0,0,0,y]]
/-- `8 × 8` BMM family `W_8(x, y, z)`. -/
def bmmMatW8 {R : Type*} [CommRing R] (x y z : R) : Fin 3 → Matrix (Fin 8) (Fin 8) R
 | 0=>let q:=x*y+z^2;![![y,0,0,0,0,0,0,0],![1,z,0,0,0,0,0,0],![z,q,x,0,0,0,0,0],![0,0,0,
    y,0,0,0,0],![-1,-z,0,y,x,0,0,0],![0,0,0,0,0,z,0,0],![0,0,0,y,0,-1,x,0],![0,0,0,0,0,y-z,0,x]]
 | 1=>let q:=x*y+z^2;![![x,-q,z,0,0,0,0,0],![0,z,-1,0,0,0,0,0],![0,0,y,0,0,0,0,0],![0,
    -x,0,x,-x,0,0,0],![0,0,0,0,y,0,0,0],![0,0,-x,0,-(x*z),x,x*z,0],![0,0,-1,0,y-z,0,z,0],![0,0,-z,0,
    y*z-z^2,0,q,x]]
 | 2=>![![x,0,0,y*z-z^2,0,0,0,0],![0,x,0,z,0,-1,0,0],![0,0,x,0,0,y-z,x*z+z^2,-z],![0,0,0,z,0,0,0,
  0],![0,0,0,0,x,1,-x,0],![0,0,0,0,0,y,0,0],![0,0,0,0,0,0,z,-1],![0,0,0,0,0,0,0,y]]
/-- `9 × 9` BMM family `X_9(a, b, c, j)`. -/
def bmmMatX9 {R : Type*} [CommRing R] (a b c j : R) : Fin 3 → Matrix (Fin 9) (Fin 9) R
 | 0=>let q:=a*c+b^2; let j2:= -j-1;![![c,0,0,0,0,0,0,0,0],![q,b,0,0,0,0,-(j2*b*c),0,
    0],![b,1,a,0,0,0,c,0,0],![0,0,0,a,0,0,-c,j*c,a+j2*b],![j2*a-b,0,0,0,b,0,0,0,0],![j2*a,0,0,0,
    b,a,0,0,0],![0,0,0,0,0,0,c,0,0],![0,0,0,0,0,0,0,c,0],![0,0,0,0,0,0,0,j2*c,b]]
 | 1=>let q:=a*c+b^2;![![a,-1,b,-(j*b),0,0,0,0,b],![0,b,-q,-(a*c)+j*b^2,0,0,0,0,-q],![0,
    0,c,0,0,0,0,0,0],![0,0,0,c,0,0,0,0,0],![0,0,a,a,a,-a,0,0,0],![0,0,j*b,0,0,b,0,0,0],![0,0,0,a,0,
    0,a,a,a],![0,0,0,0,0,0,0,b,-(j*b)],![0,0,0,0,0,0,0,0,c]]
 | 2=>let q:=a*c+b^2; let j2:= -j-1;![![c,0,0,0,0,0,0,0,0],![q,b,0,0,-(j2*b*c),0,0,0,
    0],![0,0,b,0,0,-(j2*c),0,0,0],![0,0,a+j2*b,a,-c,-(j*c),0,0,0],![0,0,0,0,c,0,0,0,0],![0,0,0,0,0,
    c,0,0,0],![j2*a-b,0,0,0,0,0,b,0,0],![-(j2*a),0,0,0,0,0,-b,a,0],![b,1,0,0,c,0,0,0,a]]
/-- Generator matrices for the `24` BMM blocks. -/
def bmmGen24 {R : Type*} [CommRing R] (a b c j : R) : (t : Fin 24) → Fin 3 → Matrix
  (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) R
 | ⟨0,_⟩=>bmmMatS1 a | ⟨1,_⟩=>bmmMatS1 b | ⟨2,_⟩=>bmmMatS1 c
 | ⟨3,_⟩=>bmmMatT2 b c | ⟨4,_⟩=>bmmMatT2 c a | ⟨5,_⟩=>bmmMatT2 a b | ⟨6,_⟩=>bmmMatV3 a b c
 | ⟨7,_⟩=>bmmMatU3 a b | ⟨8,_⟩=>bmmMatU3 a c | ⟨9,_⟩=>bmmMatU3 b a | ⟨10,_⟩=>bmmMatU3 b c
 | ⟨11,_⟩=>bmmMatU3 c a | ⟨12,_⟩=>bmmMatU3 c b | ⟨13,_⟩=>bmmMatV6 a b c
 | ⟨14,_⟩=>bmmMatV6 a c b | ⟨15,_⟩=>bmmMatV6 b a c | ⟨16,_⟩=>bmmMatV6 b c a
 | ⟨17,_⟩=>bmmMatV6 c a b | ⟨18,_⟩=>bmmMatV6 c b a | ⟨19,_⟩=>bmmMatW8 a b c
 | ⟨20,_⟩=>bmmMatW8 b c a | ⟨21,_⟩=>bmmMatW8 c a b | ⟨22,_⟩=>bmmMatX9 a b c j
 | ⟨23,_⟩=>bmmMatX9 a b c (-j-1)
 | ⟨_+24,h⟩=>False.elim (Nat.not_lt_of_ge (Nat.le_add_left 24 _) h)
private def zf {R : Type*} [CommRing R] {d : ℕ} (a b c : R)
 (s : Fin 3 → Matrix (Fin d) (Fin d) R) : Prop :=
 s 0*s 2=s 2*s 0∧s 0*s 1*s 0=s 1*s 0*s 1∧s 1*s 2*s 1=s 2*s 1*s 2∧
  ∀ i:Fin 3,(s i-algebraMap R _ a)*(s i-algebraMap R _ b)*(s i-algebraMap R _ c)=0
open Matrix in
private lemma Yd {R : Type*} [CommRing R] {d : ℕ} (M : Matrix (Fin d) (Fin d) R) (u : Fin 3 → R)
 (c : Fin d → Fin 3) (hd : ∀ p, M p p = u (c p))
 (a : ∀ p q, p ≠ q → (c p).1 ≤ (c q).1 → M p q = 0) : (M - algebraMap R _ (u 2)) *
 (M-algebraMap R _ (u 1))*(M-algebraMap R _ (u 0))=0:=by
 have b (k:Fin 3) (B:Matrix (Fin d) (Fin d) R) (hB:∀ r q,(c r).1 < k.1->B r q=0)
     (p q) (hp:(c p).1≤k.1):((M-aM R _ (u k))*B) p q=0:=by
   rw[vY];refine Xi fun r _=> ?_
   by_cases e:p=r
   · subst e;exact (lt_or_eq_of_le hp).elim (fun h=>by rw[hB p q h,Xc]) fun h=>by
       simp[QU,hd p,show c p=k from XZ h]
   · exact (lt_or_ge (c r).1 (c p).1).elim (fun h=>by rw[hB r q (h.trans_le hp),Xc])
       fun h=>by simp[QU,e,a p r e h]
 rw[QT];exact ext fun p q=>b 2 _ (fun r q _=>b 1 _ (fun s q _=>by
  simpa using b 0 1 (fun _ _ h=>(Nat.not_lt_zero _ h).elim) s q (by omega)) r q (by omega))
  p q (by omega)
private def eN {R : Type*} [Zero R] {d : ℕ} (k : Fin d) (r : R) : Fin d → R :=
 fun m=>if m=k then r else 0
open Matrix in
private lemma wQ {R : Type*} [CommRing R] {d : ℕ} {M N : Matrix (Fin d) (Fin d) R}
 (h : ∀ p, M p = N p) (k : Fin d) (r : R) : vecMul (eN k r) M = r • N k := by
 rw[←h k];ext;rw[vecMul,dotProduct,Vb k (fun _ e=>by simp[eN,e])];simp[eN]
private lemma wR {R : Type*} [CommRing R] {d : ℕ} (r : R) (k : Fin d) (x : R) :
 r•eN k x=eN k (r*x):=funext fun m=>by
 change r*eN k x m=_;dsimp only[eN];split_ifs;exacts[rfl,Xc r]
private lemma wS {p : Fin 3 → Prop} (a : p 0) (b : p 1) (c : p 2) : ∀ k, p k :=
 fun ⟨k,_⟩=>by rcases k with _|_|_|_;exacts[a,b,c,by omega]
private lemma wT {p : Fin 6 → Prop} (a : p 0) (b : p 1) (c : p 2) (d : p 3) (e : p 4)
 (f : p 5) : ∀ k, p k :=
 fun ⟨k,_⟩=>by rcases k with _|_|_|_|_|_|_;exacts[a,b,c,d,e,f,by omega]
private lemma wV {p : Fin 8 → Prop} (a : p 0) (b : p 1) (c : p 2) (d : p 3) (e : p 4)
 (f : p 5) (g : p 6) (h : p 7) : ∀ k, p k :=
 fun ⟨k,_⟩=>by rcases k with _|_|_|_|_|_|_|_|_;exacts[a,b,c,d,e,f,g,h,by omega]
private lemma wW {p : Fin 9 → Prop} (a : p 0) (b : p 1) (c : p 2) (d : p 3) (e : p 4)
 (f : p 5) (g : p 6) (h : p 7) (i : p 8) : ∀ k, p k :=
 fun ⟨k,_⟩=>by rcases k with _|_|_|_|_|_|_|_|_|_;exacts[a,b,c,d,e,f,g,h,i,by omega]
open Matrix in
private lemma wX {R : Type*} [CommRing R] {d : ℕ} {A B C : Matrix (Fin d) (Fin d) R}
 (f : Fin d → Fin d) (g : Fin d → R) (hf : Function.Involutive f) (hg : ∀ k, g k * g k = 1)
 (hA : ∀ p q, g p * g q * A (f p) (f q) = C p q)
 (hB : ∀ p q, g p * g q * B (f p) (f q) = B p q)
 (h01 : A * B * A = B * A * B) : B * C * B = C * B * C := by
 let F (M:Matrix (Fin d) (Fin d) R):Matrix (Fin d) (Fin d) R:=fun p q=>g p*g q*M (f p) (f q)
 have hm (X Y):F X*F Y=F (X*Y):=ext fun p q=>by
  change ∑ k,g p*g k*X (f p) (f k)*(g k*g q*Y (f k) (f q))=g p*g q*∑ k,X (f p) k*Y k (f q)
  rw[Finset.mul_sum];exact Fintype.sum_equiv ⟨f,f,hf,hf⟩ _ _ fun k=>by
   change _=g p*g q*(X (f p) (f k)*Y (f k) (f q));rw[←xp (g p*g q*_),←hg k];ring1
 simpa only[←hm,show F A=C from ext hA,show F B=B from ext hB] using (xw F h01).symm
private lemma wY {R : Type*} [CommRing R] {d : ℕ} {M r : Fin 3 → Matrix (Fin d) (Fin d) R}
 (u : Fin 3 → R) (c : Fin 3 → Fin d → Fin 3) (hr : ∀ i p, M i p = r i p)
 (hd : ∀ i p, r i p p = u (c i p))
 (ha : ∀ i p q, p ≠ q → (c i p).1 ≤ (c i q).1 → r i p q = 0) (i : Fin 3) :
 (M i-algebraMap R _ (u 2))*(M i-algebraMap R _ (u 1))*(M i-algebraMap R _ (u 0))=0:=
 Yd (M i) u (c i) (fun p=>(xx (hr i p) p).trans (hd i p))
  fun p q e h=>(xx (hr i p) q).trans (ha i p q e h)
private def wM {R : Type*} [CommRing R] (x y z j : R) : Fin 3 → Matrix (Fin 9) (Fin 9) R :=
 let q:=x*z+y^2;let d:= -j-1;fun
 | 0,0=>eN 0 z | 0,1=>eN 0 q+eN 1 y+eN 6 (-(d*y*z)) | 0,2=>eN 0 y+eN 1 1+eN 2 x+eN 6 z
 | 0,3=>eN 3 x+eN 6 (-z)+eN 7 (j*z)+eN 8 (x+d*y) | 0,4=>eN 0 (d*x-y)+eN 4 y
 | 0,5=>eN 0 (d*x)+eN 4 y+eN 5 x | 0,6=>eN 6 z | 0,7=>eN 7 z | 0,8=>eN 7 (d*z)+eN 8 y
 | 1,0=>eN 0 x+eN 1 (-1)+eN 2 y+eN 3 (-(j*y))+eN 8 y
 | 1,1=>eN 1 y+eN 2 (-q)+eN 3 (-(x*z)+j*y^2)+eN 8 (-q) | 1,2=>eN 2 z | 1,3=>eN 3 z
 | 1,4=>eN 2 x+eN 3 x+eN 4 x+eN 5 (-x) | 1,5=>eN 2 (j*y)+eN 5 y | 1,6=>eN 3 x+eN 6 x+eN 7 x+eN 8 x
 | 1,7=>eN 7 y+eN 8 (-(j*y)) | 1,8=>eN 8 z
 | 2,0=>eN 0 z | 2,1=>eN 0 q+eN 1 y+eN 4 (-(d*y*z)) | 2,2=>eN 2 y+eN 5 (-(d*z))
 | 2,3=>eN 2 (x+d*y)+eN 3 x+eN 4 (-z)+eN 5 (-(j*z)) | 2,4=>eN 4 z | 2,5=>eN 5 z
 | 2,6=>eN 0 (d*x-y)+eN 6 y | 2,7=>eN 0 (-(d*x))+eN 6 (-y)+eN 7 x | 2,8=>eN 0 y+eN 1 1+eN 4 z+eN 8 x
open Matrix in
private lemma uF {R : Type*} [CommRing R] (x y z j : R) (i : Fin 3) (p : Fin 9) :
 bmmMatX9 x y z j i p=wM x y z j i p:=by
 revert i p;apply wS<;>apply wW<;>all_goals (ext q;revert q;apply wW;all_goals (
  dsimp only[bmmMatX9,wM,Fin.isValue]
  simp only[cons_val,eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe]))
section
open Matrix
private lemma QS_a {R : Type*} [CommRing R] (j : R) (hj : j ^ 2 + j + 1 = 0) (x y z : R) :
 bmmMatX9 x y z j 0*bmmMatX9 x y z j 2=bmmMatX9 x y z j 2*bmmMatX9 x y z j 0:=by
 obtain⟨A,hA⟩:∃ M,M=bmmMatX9 x y z j 0:=⟨_,rfl⟩;obtain⟨C,hC⟩:∃ M,M=bmmMatX9 x y z j 2:=⟨_,rfl⟩
 have dA:=vL A;have dC:=vL C;have bA p:=(xx hA p).trans (uF x y z j 0 p)
 have bC p:=(xx hC p).trans (uF x y z j 2 p);have cA:=wQ bA;have cC:=wQ bC
 rw[←hA,←hC];refine ext (wW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_);all_goals (
  intro q;change vecMul (A _) C q=vecMul (C _) A q;rw[bA,bC]
  dsimp only[wM];simp only[dA,dC,cA,cC];dsimp only[wM];first|simp only[wR,vH]|skip
  first|done|(revert q;apply wW;all_goals (
   simp only[eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe]
   first|done|ring1|(linear_combination x*z*hj)|(linear_combination -(x*z)*hj))))
private lemma QS_b {R : Type*} [CommRing R] (j : R) (hj : j ^ 2 + j + 1 = 0) (x y z : R) :
 bmmMatX9 x y z j 0*bmmMatX9 x y z j 1*bmmMatX9 x y z j 0=
  bmmMatX9 x y z j 1*bmmMatX9 x y z j 0*bmmMatX9 x y z j 1:=by
 obtain⟨A,hA⟩:∃ M,M=bmmMatX9 x y z j 0:=⟨_,rfl⟩;obtain⟨B,hB⟩:∃ M,M=bmmMatX9 x y z j 1:=⟨_,rfl⟩
 have dA:=vL A;have dB:=vL B;have bA p:=(xx hA p).trans (uF x y z j 0 p)
 have bB p:=(xx hB p).trans (uF x y z j 1 p);have cA:=wQ bA;have cB:=wQ bB
 rw[←hA,←hB];refine ext (wW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_);all_goals (
  intro q;change vecMul (vecMul (A _) B) A q=vecMul (vecMul (B _) A) B q;rw[bA,bB]
  dsimp only[wM];simp only[dA,dB,cA,cB];dsimp only[wM]
  simp only[dA,dB,cA,cB,wR,vH];dsimp only[wM];simp only[wR,vH]
  first|done|(revert q;apply wW;all_goals (
   simp only[eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe];first|done|ring1|skip)))
 · linear_combination (y^2*z-y*z^2)*hj
 · linear_combination -(y^2*z*j)*hj
 · linear_combination -(y^3*z+x*y*z^2)*hj
 · linear_combination y^3*z*(1+j)*hj
 · linear_combination y*z^2*(1+j)*hj
 · linear_combination (y*z^2-y^2*z)*hj
 · linear_combination x^2*y*hj
 · linear_combination (y^2*z+x*y*z*(1+j))*hj
 · linear_combination (x^2*y+x*y*z-y^3-x*y^2*(1+j))*hj
 · linear_combination (x^2*y-x*y^2)*hj
 · linear_combination x*y*z*(1+j)*hj
 · linear_combination (x^2*y-x*y^2*(1+j))*hj
 · linear_combination (y*z^2-y^2*z)*hj
 · linear_combination y^2*z*j*hj
 · linear_combination -(y*z^2*(1+j))*hj
 · linear_combination (y^2*z-y*z^2)*hj
private lemma QS {R : Type*} [CommRing R] (j : R) (hj : j ^ 2 + j + 1 = 0) (x y z : R) :
 zf x y z (bmmMatX9 x y z j):=by have hr:=uF x y z j;exact
 ⟨QS_a j hj x y z,QS_b j hj x y z,wX ![0,1,8,3,6,7,4,5,2] ![1,1,1,1,1,-1,1,-1,1]
  (wW rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by apply wW<;>simp only[cons_val,Fin.isValue]<;>ring1)
  (by apply wW<;>intro q<;>rw[hr 0,hr 2]<;>revert q<;>apply wW<;>all_goals (
    simp only[cons_val,Fin.isValue];dsimp only[wM]
    simp only[eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe,Xc,xp,xq];first|done|ring1))
  (by apply wW<;>intro q<;>rw[hr 1,hr 1]<;>revert q<;>apply wW<;>all_goals (
    simp only[cons_val,Fin.isValue];dsimp only[wM]
    simp only[eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe,Xc,xp,xq];first|done|ring1))
  (QS_b j hj x y z),wY ![z,y,x] ![![0,1,2,2,1,2,0,0,1],![2,1,0,0,2,1,2,1,0],![0,1,1,2,0,0,1,2,2]] hr
   (by apply wS<;>apply wW<;>all_goals (dsimp only[wM];simp[eN])) (by apply wS<;>apply wW;all_goals(
    intro q e h;dsimp only[wM];simp only[eN,xQ];split_ifs<;>first|done|(simp only[Xd];done)|
     (subst q;first|exact(e rfl).elim|exact absurd h (by simp only[cons_val,Fin.isValue];decide))))⟩
end
private def wN {R : Type*} [CommRing R] (x y z : R) : Fin 3 → Matrix (Fin 6) (Fin 6) R :=
 let q:=x*z+y^2;fun
 | 0,0=>eN 0 x | 0,1=>eN 0 q+eN 1 y | 0,2=>eN 0 y+eN 1 1+eN 2 z | 0,3=>eN 3 x | 0,4=>eN 4 x
 | 0,5=>eN 3 1+eN 5 y
 | 1,0=>eN 0 z+eN 1 (-1)+eN 2 y+eN 3 (-1)+eN 4 (-y)+eN 5 x
 | 1,1=>eN 1 y+eN 2 (-q)+eN 5 (-(x*y)) | 1,2=>eN 2 x | 1,3=>eN 3 y+eN 4 q+eN 5 (-(x*y))
 | 1,4=>eN 4 x
 | 1,5=>eN 5 x
 | 2,0=>eN 0 x | 2,1=>eN 1 x | 2,2=>eN 2 x | 2,3=>eN 0 q+eN 3 y | 2,4=>eN 0 (-y)+eN 3 (-1)+eN 4 z
 | 2,5=>eN 1 1+eN 5 y
open Matrix in
private lemma QJ {R : Type*} [CommRing R] (x y z : R) : zf z y x (bmmMatV6 x y z) := by
 have hr:∀ i p,bmmMatV6 x y z i p=wN x y z i p:=by
  apply wS<;>apply wT<;>all_goals (ext q;revert q;apply wT;all_goals (
   dsimp only[bmmMatV6,wN,Fin.isValue]
   simp only[cons_val,eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe]))
 obtain⟨A,hA⟩:∃ M,M=bmmMatV6 x y z 0:=⟨_,rfl⟩;obtain⟨B,hB⟩:∃ M,M=bmmMatV6 x y z 1:=⟨_,rfl⟩
 obtain⟨C,hC⟩:∃ M,M=bmmMatV6 x y z 2:=⟨_,rfl⟩
 have dA:=vL A;have dB:=vL B;have dC:=vL C
 have bA p:=(xx hA p).trans (hr 0 p);have bB p:=(xx hB p).trans (hr 1 p)
 have bC p:=(xx hC p).trans (hr 2 p);have cA:=wQ bA;have cB:=wQ bB;have cC:=wQ bC
 have h02:A*C=C*A:=by
  refine ext (wT ?_ ?_ ?_ ?_ ?_ ?_);all_goals (
   intro q;change vecMul (A _) C q=vecMul (C _) A q;rw[bA,bC]
   dsimp only[wN];simp only[dA,dC,cA,cC];dsimp only[wN];first|simp only[wR,vH]|skip
   first|done|(revert q;apply wT;all_goals (
    simp only[eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe]
    first|done|ring1)))
 have h01:A*B*A=B*A*B:=by
  refine ext (wT ?_ ?_ ?_ ?_ ?_ ?_);all_goals (
   intro q;change vecMul (vecMul (A _) B) A q=vecMul (vecMul (B _) A) B q;rw[bA,bB]
   dsimp only[wN];simp only[dA,dB,cA,cB];dsimp only[wN]
   simp only[dA,dB,cA,cB,wR,vH];dsimp only[wN];first|simp only[wR,vH]|skip
   first|done|(revert q;apply wT;all_goals (
    simp only[eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe]
    first|done|ring1)))
 rw[hA] at h02 h01;rw[hB] at h01;rw[hC] at h02
 exact⟨h02,h01,wX ![0,3,4,1,2,5] ![1,1,-1,1,-1,1] (wT rfl rfl rfl rfl rfl rfl)
  (by apply wT;all_goals (simp only[cons_val,Fin.isValue];ring1))
  (by apply wT<;>intro q<;>rw[hr 0,hr 2]<;>revert q<;>apply wT<;>all_goals (
    simp only[cons_val,Fin.isValue];dsimp only[wN]
    simp only[eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe,Xc,xp,xq];first|done|ring1))
  (by apply wT<;>intro q<;>rw[hr 1,hr 1]<;>revert q<;>apply wT<;>all_goals (
    simp only[cons_val,Fin.isValue];dsimp only[wN]
    simp only[eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe,Xc,xp,xq];first|done|ring1)) h01,
  wY ![x,y,z] ![![0,1,2,0,0,1],![2,1,0,1,0,0],![0,0,0,1,2,1]] hr
   (by apply wS<;>apply wT<;>all_goals (dsimp only[wN];simp[eN]))
   (by apply wS<;>apply wT<;>all_goals (
     intro q e h;dsimp only[wN];simp only[eN,xQ];split_ifs<;>
      first|done|(simp only[Xd];done)|(subst q;first|exact (e rfl).elim|
       exact absurd h (by simp only[cons_val,Fin.isValue];decide))))⟩
private def wP {R : Type*} [CommRing R] (x y z : R) : Fin 3 → Matrix (Fin 8) (Fin 8) R :=
 let q:=x*y+z^2;fun
 | 0,0=>eN 0 y | 0,1=>eN 0 1+eN 1 z | 0,2=>eN 0 z+eN 1 q+eN 2 x | 0,3=>eN 3 y
 | 0,4=>eN 0 (-1)+eN 1 (-z)+eN 3 y+eN 4 x | 0,5=>eN 5 z | 0,6=>eN 3 y+eN 5 (-1)+eN 6 x
 | 0,7=>eN 5 (y-z)+eN 7 x
 | 1,0=>eN 0 x+eN 1 (-q)+eN 2 z | 1,1=>eN 1 z+eN 2 (-1) | 1,2=>eN 2 y
 | 1,3=>eN 1 (-x)+eN 3 x+eN 4 (-x) | 1,4=>eN 4 y | 1,5=>eN 2 (-x)+eN 4 (-(x*z))+eN 5 x+eN 6 (x*z)
 | 1,6=>eN 2 (-1)+eN 4 (y-z)+eN 6 z | 1,7=>eN 2 (-z)+eN 4 (y*z-z^2)+eN 6 q+eN 7 x
 | 2,0=>eN 0 x+eN 3 (y*z-z^2) | 2,1=>eN 1 x+eN 3 z+eN 5 (-1)
 | 2,2=>eN 2 x+eN 5 (y-z)+eN 6 (x*z+z^2)+eN 7 (-z) | 2,3=>eN 3 z | 2,4=>eN 4 x+eN 5 1+eN 6 (-x)
 | 2,5=>eN 5 y | 2,6=>eN 6 z+eN 7 (-1) | 2,7=>eN 7 y
open Matrix in
private lemma wK {R : Type*} [CommRing R] (x y z : R) (i : Fin 3) (p : Fin 8) :
 bmmMatW8 x y z i p=wP x y z i p:=by
 revert i p;apply wS<;>apply wV<;>all_goals (ext q;revert q;apply wV;all_goals (
  dsimp only[bmmMatW8,wP,Fin.isValue]
  simp only[cons_val,eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe]))
open Matrix in
private lemma QI {R : Type*} [CommRing R] (x y z : R) : zf x z y (bmmMatW8 x y z) := by
 have hr:=wK x y z
 obtain⟨A,hA⟩:∃ M,M=bmmMatW8 x y z 0:=⟨_,rfl⟩;obtain⟨B,hB⟩:∃ M,M=bmmMatW8 x y z 1:=⟨_,rfl⟩
 obtain⟨C,hC⟩:∃ M,M=bmmMatW8 x y z 2:=⟨_,rfl⟩
 have dA:=vL A;have dB:=vL B;have dC:=vL C
 have bA p:=(xx hA p).trans (hr 0 p);have bB p:=(xx hB p).trans (hr 1 p)
 have bC p:=(xx hC p).trans (hr 2 p);have cA:=wQ bA;have cB:=wQ bB;have cC:=wQ bC
 have h02:A*C=C*A:=by
  refine ext (wV ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_);all_goals (
   intro q;change vecMul (A _) C q=vecMul (C _) A q;rw[bA,bC]
   dsimp only[wP];simp only[dA,dC,cA,cC];dsimp only[wP];simp only[wR,vH]
   first|done|(revert q;apply wV;all_goals (
    simp only[eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe]
    first|done|ring1)))
 have h01:A*B*A=B*A*B:=by
  refine ext (wV ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_);all_goals (
   intro q;change vecMul (vecMul (A _) B) A q=vecMul (vecMul (B _) A) B q;rw[bA,bB]
   dsimp only[wP];simp only[dA,dB,cA,cB];dsimp only[wP]
   simp only[dA,dB,cA,cB,wR,vH];dsimp only[wP];simp only[wR,vH]
   first|done|(revert q;apply wV;all_goals (
    simp only[eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe]
    first|done|ring1)))
 have h12:B*C*B=C*B*C:=by
  refine ext (wV ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_);all_goals (
   intro q;change vecMul (vecMul (B _) C) B q=vecMul (vecMul (C _) B) C q;rw[bB,bC]
   dsimp only[wP];simp only[dB,dC,cB,cC];dsimp only[wP]
   simp only[dB,dC,cB,cC,wR,vH];dsimp only[wP];simp only[wR,vH]
   first|done|(revert q;apply wV;all_goals (
    simp only[eN,xQ,Fin.isValue,Fin.reduceEq,↓reduceIte,Xd,Xe]
    first|done|ring1)))
 rw[hA] at h02 h01;rw[hB] at h01 h12;rw[hC] at h02 h12
 exact⟨h02,h01,h12,wY ![y,z,x] ![![0,1,2,0,2,1,2,2],![2,1,0,2,0,2,1,2],![2,2,2,1,2,0,1,0]] hr
  (by apply wS<;>apply wV<;>all_goals (dsimp only[wP];simp[eN]))
  (by apply wS<;>apply wV<;>all_goals (
    intro q e h;dsimp only[wP];simp only[eN,xQ];split_ifs<;>
     first|done|(simp only[Xd];done)|(subst q;first|exact (e rfl).elim|
      exact absurd h (by simp only[cons_val,Fin.isValue];decide))))⟩
open Matrix in
private lemma vD {R : Type*} [CommRing R] (j : R) (hj : j ^ 2 + j + 1 = 0) :
 (∀ x y z:R,zf x z y (bmmMatT2 y z))∧(∀ x y z:R,zf x y z (bmmMatV3 x y z))∧
 (∀ x y z:R,zf z y x (bmmMatV6 x y z))∧(∀ x y z:R,zf x z y (bmmMatW8 x y z))∧
 ∀ x y z:R,zf x y z (bmmMatX9 x y z j):=by
 refine⟨fun x y z=>by
  have h:bmmMatT2 y z 0*bmmMatT2 y z 1*bmmMatT2 y z 0=
   bmmMatT2 y z 1*bmmMatT2 y z 0*bmmMatT2 y z 1:=by
   ext p q;simp only[vY,Fin.sum_univ_two]
   fin_cases p<;>fin_cases q<;>
    simp only[Fin.zero_eta,Fin.mk_one,bmmMatT2,cons_val,Fin.isValue]<;>ring1
  exact⟨rfl,h,h.symm,fun i=>Yd _ ![y,z,x] (![![0,1],![1,0],![0,1]] i)
   (by revert i;apply wS<;>intro p<;>fin_cases p<;>rfl)
   (by revert i;apply wS<;>intro p q e h<;>fin_cases p<;>fin_cases q<;>
     first|rfl|exact (e rfl).elim|exact absurd h (by decide))⟩,
  fun x y z=>by
  have h:bmmMatV3 x y z 0*bmmMatV3 x y z 1*bmmMatV3 x y z 0=
   bmmMatV3 x y z 1*bmmMatV3 x y z 0*bmmMatV3 x y z 1:=by
   ext p q;simp only[vY,vG]
   revert p q;apply wS<;>apply wS;all_goals (simp only[bmmMatV3,cons_val,Fin.isValue];ring1)
  exact⟨rfl,h,h.symm,fun i=>Yd _ ![z,y,x] (![![0,1,2],![2,1,0],![0,1,2]] i)
   (by revert i;apply wS<;>apply wS<;>all_goals rfl)
   (by revert i;apply wS<;>apply wS<;>apply wS<;>intro e h<;>
     first|rfl|exact (e rfl).elim|exact absurd h (by decide))⟩,QJ,QI,QS j hj⟩
open Matrix in
private lemma yA {R : Type*} [CommRing R] (a b c j : R) (hj : j ^ 2 + j + 1 = 0) (t : Fin 24) :
 zf a b c (bmmGen24 a b c j t):=by
 have cm {d} (A:Matrix (Fin d) (Fin d) R) (u v:R):
  (A-aM R _ u)*(A-aM R _ v)=(A-aM R _ v)*(A-aM R _ u):=by
  simp only[sub_mul,mul_sub,Algebra.commutes u A,Algebra.commutes v A,←map_mul,Xa u v];abel
 have p1 {d} {M:Fin 3->Matrix (Fin d) (Fin d) R} {x y z} (h:zf x y z M):zf x z y M:=
  ⟨h.1,h.2.1,h.2.2.1,fun i=>by rw[QT,cm,←QT];exact h.2.2.2 i⟩
 have p0 {d} {M:Fin 3->Matrix (Fin d) (Fin d) R} {x y z} (h:zf x y z M):zf y x z M:=
  ⟨h.1,h.2.1,h.2.2.1,fun i=>by rw[cm (M i) y x];exact h.2.2.2 i⟩
 have k (x y z:R):zf x y z (bmmMatS1 x):=
  ⟨rfl,rfl,rfl,fun _=>Yd _ ![z,y,x] ![2] (fun p=>by fin_cases p;rfl) fun p q e _=>
   (e (Subsingleton.elim p q)).elim⟩
 have g (x y z:R):zf x y z (bmmMatU3 x y):=by
  have hq:∀ i,(bmmMatU3 x y i-aM R _ x)*(bmmMatU3 x y i-aM R _ y)=0:=by
   apply wS;all_goals (
    ext p q;simp only[vY,vG,X3,X2,X6,xZ,QU,QX];revert p q;apply wS<;>apply wS;all_goals (
     simp only[bmmMatU3,cons_val,Fin.isValue,Fin.reduceEq,↓reduceIte];ring1))
  refine⟨?_,?_,?_,fun i=>by rw[hq i,Xb]⟩;all_goals (
   ext p q;simp only[vY,vG]
   revert p q;apply wS<;>apply wS;all_goals (simp only[bmmMatU3,cons_val,Fin.isValue];ring1))
 obtain⟨hT,hV,h6,h8,h9⟩:=vD j hj;fin_cases t<;>dsimp only[bmmGen24,Fin.isValue]
 exacts[k a b c,p0 (k b a c),p1 (p0 (k c a b)),p1 (hT a b c),p0 (hT b c a),
  p0 (p1 (p0 (hT c a b))),hV a b c,g a b c,p1 (g a c b),p0 (g b a c),p0 (p1 (g b c a)),
  p1 (p0 (g c a b)),p0 (p1 (p0 (g c b a))),p0 (p1 (p0 (h6 a b c))),p0 (p1 (h6 a c b)),
  p1 (p0 (h6 b a c)),p1 (h6 b c a),p0 (h6 c a b),h6 c b a,p1 (h8 a b c),p0 (h8 b c a),
  p0 (p1 (p0 (h8 c a b))),h9 a b c,(vD (-j-1) (by linear_combination hj)).2.2.2.2 ..]
private def zh {R : Type*} [CommRing R] (a b c : Rˣ) (j : R) (hj : j ^ 2 + j + 1 = 0) (t : Fin 24) :
 VS R 4 a b c →ₐ[R] Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) R:=
 let h:=yA (a:R) (b:R) (c:R) j hj t
 CubicHeckeAlgebra.ys (bmmGen24 (a:R) (b:R) (c:R) j t) h.1 h.2.1 h.2.2.1 h.2.2.2
private def yU {R : Type*} [CommRing R] (a b c : Rˣ) (j : R) (hj : j ^ 2 + j + 1 = 0) :
 VS R 4 a b c →ₐ[R] ∀ t:Fin 24,Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) R:=
 AlgHom.pi (zh a b c j hj)
private lemma zd {R : Type*} [CommRing R] (a b c : R) : (a - a) * (a - b) * (a - c) = 0 := by ring1
private lemma zk {R : Type*} [CommRing R] (a b c : R) : (b - a) * (b - b) * (b - c) = 0 := by ring1
private lemma zc {R : Type*} [CommRing R] (a b c : R) : (c - a) * (c - b) * (c - c) = 0 := by ring1
private lemma yP {t : Fin 28} (h : t.1 < 24) : bmmDim24 ⟨t.1, h⟩ = wedDim28 t := (dif_pos h).symm
private lemma Y6 {t : Fin 28} (h1 : ¬ t.1 < 24) (h2 : t.1 < 27) : 12 = wedDim28 t := by
 simp[wedDim28,h1,h2]
private lemma yQ {t : Fin 28} (h1 : ¬ t.1 < 24) (h2 : ¬ t.1 < 27) : 4 = wedDim28 t := by
 simp[wedDim28,h1,h2]
private noncomputable def ZY {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) (j : R) (hj : j ^ 2 + j + 1 = 0) (t : Fin 28) :
 VH R 4 a b c w mu d →ₐ[R] Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) R:=
 if h24:t.1 < 24 then
  (Matrix.reindexAlgEquiv R R (finCongr (yP h24))).toAlgHom.comp
   ((zh a b c j hj ⟨t.1,h24⟩).comp zK)
 else if h27:t.1 < 27 then
   (Matrix.reindexAlgEquiv R R (finCongr (Y6 h24 h27))).toAlgHom.comp
    (if t.1=24 then ze hSC a (zd (a:R) b c)
     else if t.1=25 then ze hSC b (zk (a:R) b c)
     else ze hSC c (zc (a:R) b c))
 else (Matrix.reindexAlgEquiv R R (finCongr (yQ h24 h27))).toAlgHom.comp (Zx hSC)
private noncomputable def yt {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) (j : R) (hj : j ^ 2 + j + 1 = 0) :
 VH R 4 a b c w mu d →ₐ[R] ∀ t:Fin 28,Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) R:=
 AlgHom.pi (ZY hSC j hj)
/-- Block `t` (`0 ≤ t < 24`) of the Broue-Malle-Michel matrix representation of `H_{4,3}(R)`. -/
noncomputable def bmmRep24 {R : Type*} [CommRing R] (a b c : Rˣ) (j : R) (t : Fin 24) :
    CubicHeckeAlgebra R 4 a b c →ₗ[R] Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) R :=
  liftLinear (CubicHeckeRel R 4 a b c)
    (FreeAlgebra.lift R fun
     | .s i => bmmGen24 (a : R) (b : R) (c : R) j t i
     | .sInv i => CubicHeckeAlgebra.cubicInvElem (a := a) (b := b) (c := c)
          (bmmGen24 (a : R) (b : R) (c : R) j t i))
/-- Total `24`-block Broue-Malle-Michel Wedderburn map for `H_{4,3}(R)`. -/
noncomputable def bmmMap24 {R : Type*} [CommRing R] (a b c : Rˣ) (j : R) :
    CubicHeckeAlgebra R 4 a b c →ₗ[R]
      ∀ t : Fin 24, Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) R :=
  LinearMap.pi fun t => bmmRep24 a b c j t
/-- Block `t` (`0 ≤ t < 28`) of the `28`-block Wedderburn map for `T_4(R)`. -/
noncomputable def wedRep28 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta j : R)
    (t : Fin 28) :
    QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R]
      Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) R :=
  let castL {d1 d2 : ℕ} (h : d2 = d1)
      (f : QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R] Matrix (Fin d1) (Fin d1) R) :
      QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R] Matrix (Fin d2) (Fin d2) R :=
    Eq.ndrec (motive := fun d => QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R]
      Matrix (Fin d) (Fin d) R) f h.symm
  if h1 : t.1 < 24 then
    castL (dif_pos h1) ((bmmRep24 a b c j ⟨t.1, h1⟩).comp toCubicHecke)
  else if h2 : t.1 < 27 then
    castL ((dif_neg h1).trans (if_pos h2))
      (repW12 a b c w mu delta (if t.1 = 24 then a else if t.1 = 25 then b else c))
  else
    castL ((dif_neg h1).trans (if_neg h2)) (repM0 a b c w mu delta)
/-- Total `28`-block Wedderburn map for `T_4(R)` (`24` BMM blocks + `W_a, W_b, W_c` + `M_0`). -/
noncomputable def wedderburnMap28 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu delta j : R) :
    QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R]
      ∀ t : Fin 28, Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) R :=
  LinearMap.pi fun t => wedRep28 a b c w mu delta j t
private lemma YQ {R : Type*} [CommRing R] (a b c : Rˣ) (j : R)
 (hj : j ^ 2 + j + 1 = 0) (t : Fin 24) : bmmRep24 a b c j t=(zh a b c j hj t).toLinearMap:=by
 let φ:=zh a b c j hj t;let g:xN R (BraidGen 4) →ₐ[R] _:=mF R fun
  | .s i=>bmmGen24 (a:R) (b:R) (c:R) j t i
  | .sInv i=>CubicHeckeAlgebra.cubicInvElem (a:=a) (b:=b) (c:=c)
      (bmmGen24 (a:R) (b:R) (c:R) j t i)
 have hs (i:Fin 3):φ (CubicHeckeAlgebra.s R 4 a b c i)=
    bmmGen24 (a:R) (b:R) (c:R) j t i:=by
   unfold φ zh;exact CubicHeckeAlgebra.y2 ..
 have hg:φ.comp (uG R (CubicHeckeRel R 4 a b c))=g:=
   FreeAlgebra.hom_ext (funext fun x=>by
    cases x<;>simp only[g,Function.comp_apply,AlgHom.comp_apply,xe]
    · exact hs _
    · refine left_inv_eq_right_inv ?_ (CubicHeckeAlgebra.ZG _
       ((yA (a:R) (b:R) (c:R) j hj t).2.2.2 _)).1
      change φ (CubicHeckeAlgebra.sInv R 4 a b c _)*_=1
      rw[←hs,←xl,CubicHeckeAlgebra.Zs,vN])
 have hr:∀ ⦃u v⦄,CubicHeckeRel R 4 a b c u v->g u=g v:=fun u v h=>by
   rw[←hg];exact xw φ (xW R h)
 dsimp only[bmmRep24,liftLinear];split_ifs with h'
 · refine LinearMap.ext fun x=> ?_
   obtain⟨u,rfl⟩:=RingQuot.mkAlgHom_surjective R _ x
   exact (xV _ _ _ _).trans (AlgHom.congr_fun hg.symm u)
 · exact (h' hr).elim
private lemma qI {R : Type*} [CommRing R] (a b c : Rˣ) (j : R)
 (hj : j ^ 2 + j + 1 = 0) (x : VS R 4 a b c) : bmmMap24 a b c j x=yU a b c j hj x:=
 funext fun t=>by simp only[bmmMap24,LinearMap.pi_apply,YQ a b c j hj t];rfl
private lemma Yf {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d1 d2 : ℕ}
 (h1 : d2 = d1) (h2 : d1 = d2) (f : A →ₗ[R] Matrix (Fin d1) (Fin d1) R)
 (g : A →ₐ[R] Matrix (Fin d1) (Fin d1) R) (x : A) (he : f x = g x) :
 (Eq.ndrec (motive:=fun d=>A →ₗ[R] Matrix (Fin d) (Fin d) R) f h1.symm) x=
 ((Matrix.reindexAlgEquiv R R (finCongr h2)).toAlgHom.comp g) x:=by
 cases h1;cases Subsingleton.elim h2 rfl;ext i k
 exact xx (xx he i) k
private lemma qG {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) (j : R) (hj : j ^ 2 + j + 1 = 0) (x : VH R 4 a b c w mu d) :
 wedderburnMap28 a b c w mu d j x=yt hSC j hj x:=by
 funext t;change wedRep28 a b c w mu d j t x=ZY hSC j hj t x;unfold wedRep28 ZY
 by_cases h1:t.1 < 24
 · rw[dif_pos h1,dif_pos h1]
   refine Yf (dif_pos h1) (yP h1) _ _ x ?_
   exact (LinearMap.congr_fun (YQ a b c j hj ⟨t.1,h1⟩) (toCubicHecke x)).trans
     (xw (zh a b c j hj ⟨t.1,h1⟩) (LinearMap.congr_fun YV x))
 · rw[dif_neg h1,dif_neg h1];by_cases h2:t.1 < 27
   · rw[dif_pos h2,dif_pos h2]
     refine Yf ((dif_neg h1).trans (if_pos h2)) (Y6 h1 h2) _ _ x ?_
     split_ifs
     · exact xw (· x) (yJ hSC a (zd _ _ _))
     · exact xw (· x) (yJ hSC b (zk _ _ _))
     · exact xw (· x) (yJ hSC c (zc _ _ _))
   · rw[dif_neg h2,dif_neg h2]
     exact Yf ((dif_neg h1).trans (if_neg h2)) (yQ h1 h2) _ _ x
      (xw (· x) (qn hSC))
open Matrix in
private lemma wah {K : Type*} [Field K] {d : ℕ} (I : Matrix (Fin d) (Fin d) K → Prop)
 (ha : ∀ {x y}, I x → I y → I (x + y)) (c : I 0) (hm : ∀ a b {x}, I x → I (a * x * b)) {M}
 (e : I M) (hn : M ≠ 0) (X) : I X := by
 obtain⟨p,q,hpq⟩:∃ p q,M p q≠0:=by by_contra h;exact hn (ext fun p q=>not_not.mp fun k=>h ⟨p,q,k⟩)
 rw[matrix_eq_sum_single X];refine Finset.sum_induction _ I (fun _ _=>ha) c fun i _=>
  Finset.sum_induction _ I (fun _ _=>ha) c fun k _=> ?_
 convert hm (single i p (X i k*(M p q)⁻¹)) (single q k 1) e using 1
 ext u v;rw[vY,Vb q fun _ w=>by simp[w.symm],vY,Vb p fun _ w=>by simp[w.symm]]
 by_cases h1:i=u<;>by_cases h2:k=v<;>simp[h1,h2,QT,inv_mul_cancel₀ hpq]
open Matrix in
private lemma wag {K : Type*} [Field K] {d : ℕ}
 (φ : Matrix (Fin d) (Fin d) K ≃ₐ[K] Matrix (Fin d) (Fin d) K) (M) : (φ M).trace = M.trace := by
 rcases Nat.eq_zero_or_pos d with rfl|hd;· simp[trace]
 have :NeZero d:=⟨hd.ne'⟩;let E (i k:Fin d):=single i k (1:K)
 obtain⟨p,q,hpq⟩:∃ p q,φ (E 0 0) p q≠0:=by
  by_contra h;have h:∀ p q,φ (E 0 0) p q=0:=fun p q=>not_not.mp fun k=>h ⟨p,q,
    k⟩;exact (one_ne_zero:(1:K)≠0)
   (by simpa[E] using xx (xx (φ.injective ((ext h).trans φ.map_zero.symm)) 0) 0)
 let P:Matrix (Fin d) (Fin d) K:=fun r k=>φ (E k 0) r q
 let Q:Matrix (Fin d) (Fin d) K:=fun k r=>(φ (E 0 0) p q)⁻¹*φ (E 0 k) p r
 have a:Q*P=1:=ext fun k m=>by
  rw[vY,X6];simp only[Q,P,QT,←Finset.mul_sum,←vY,←xl]
  by_cases h:k=m;· subst h;simp[E,inv_mul_cancel₀ hpq]
  · simp[E,h]
 have b (i k):φ (E i k)*P=P*E i k:=ext fun u v=>by
  change (φ _*φ _) u q=_;rw[←xl,vY];by_cases h:k=v
  · subst h;rw[Vb i fun _ z=>by simp[E,z.symm]];simp[E,P]
  · simp[E,h]
 have hi:φ M*P=P*M:=by
  conv_lhs=>rw[matrix_eq_sum_single M]
  conv_rhs=>rw[matrix_eq_sum_single M]
  simp only[show ∀ i k (r:K),single i k r=r•E i k from fun _ _ _=>ext fun _ _=>by
   simp[E,single_apply],map_sum,V8,Finset.sum_mul,Finset.mul_sum,QW,QV,b]
 rw[show φ M=P*M*Q by
  rw[←xp (φ M),←mul_eq_one_comm.mp a,←XV,hi,XV],trace_mul_cycle,a,xq]
private lemma ZN {K A : Type*} [Field K] [Ring A] [Algebra K A]
 {m : ℕ} {d : Fin m → ℕ} (hd : ∀ t, 0 < d t)
 (ρ : (t : Fin m) → A →ₐ[K] Matrix (Fin (d t)) (Fin (d t)) K) (j : ∀ t, Function.Surjective (ρ t))
 (l : ∀ s t : Fin m, s ≠ t → d s = d t →
 (∃ x : A, (ρ s x = 0 ∧ ρ t x ≠ 0) ∨ (ρ s x).trace ≠ (ρ t x).trace)) :
 Function.Surjective (AlgHom.pi ρ):=by
 induction m with
|zero=>exact fun _=>⟨0,funext fun x=>x.elim0⟩
|succ m ih=>
  let ρ' (t:Fin m):=ρ t.castSucc;let L:=Fin.last m
  have o:=ih (fun t=>hd t.castSucc) ρ' (fun t=>j t.castSucc) fun s t h=>
    l s.castSucc t.castSucc (h∘Fin.castSucc_inj.mp)
  have ⟨M0,hM0,n_⟩:∃ M,(∃ a,AlgHom.pi ρ' a=0∧ρ L a=M)∧M≠0:=by
    by_contra h;have h:∀ M,(∃ a,AlgHom.pi ρ' a=0∧ρ L a=M)->M=0:=fun M m=>not_not.mp fun k=>h ⟨M,
      m,k⟩;choose f hf using o
    have g (a):ρ L (f (AlgHom.pi ρ' a))=ρ L a:=
      sub_eq_zero.mp (by rw[←xn];exact h _ ⟨_,by simp[xn,hf],rfl⟩)
    let F (r:Fin m):=Matrix (Fin (d r.castSucc)) (Fin (d r.castSucc)) K
    let ψ0 (y:∀ r,F r):=ρ L (f y)
    let ψ:(∀ r,F r) →ₐ[K] Matrix (Fin (d L)) (Fin (d L)) K:=
      ⟨⟨⟨⟨ψ0,by dsimp[ψ0];rw[←vN (AlgHom.pi ρ'),g,vN]⟩,fun x y=>by
        dsimp[ψ0];rw[←hf (x*y),←hf x,←hf y,←xl,g,g,xl,hf,hf]⟩,by
        dsimp[ψ0];rw[←vO (AlgHom.pi ρ'),g,vO],fun x y=>by
        dsimp[ψ0];rw[←hf (x+y),←hf x,←hf y,←xm,g,g,xm,hf,hf]⟩,
        fun c=>by dsimp[ψ0];rw[←Va (AlgHom.pi ρ'),g,Va]⟩
    have h1:(1:Matrix (Fin (d L)) (Fin (d L)) K)≠0:=fun e=>
      (one_ne_zero:(1:K)≠0) (by simpa using xx (xx e ⟨0,hd L⟩) ⟨0,hd L⟩)
    let n (t:Fin m):F t->∀ r,F r:=Pi.single (M:=F) t
    obtain⟨s,hs⟩:∃ s,ψ (n s 1)≠0:=by
      by_contra e;have e:∀ s,ψ (n s 1)=0:=fun s=>not_not.mp fun k=>e ⟨s,k⟩
      have hz:∑ r:Fin m,ψ (n r 1)=0:=Xi fun r _=>e r
      exact h1 (by simpa[←vN ψ,←Finset.univ_sum_single (1:∀ r,F r),map_sum] using hz)
    have z (u v:A) (X):n s (ρ' s u*X*ρ' s v)=AlgHom.pi ρ' u*n s X*
        AlgHom.pi ρ' v:=funext fun r=>by
      by_cases hr:r=s;· subst hr;simp[n]
      · simp[n,hr]
    have w:Function.Surjective fun X=>ψ (n s X):=wah (fun M=>∃ X,ψ (n s X)=M)
      (by rintro _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩;exact⟨X+Y,by dsimp only[n];rw[Pi.single_add,xm]⟩)
      ⟨0,by simp[n]⟩
      (by rintro u v _ ⟨X,rfl⟩;obtain⟨ua,rfl⟩:=j L u;obtain⟨va,rfl⟩:=j L v
          exact⟨_,by
            dsimp only[n];rw[show Pi.single (M:=F) s _=_ from z ua va X]
            simp only[xl];rw[show ψ _=_ from g ua,show ψ _=_ from g va]⟩) ⟨1,rfl⟩ hs
    have p:ψ (n s 1)=1:=by
      obtain⟨X,hX⟩:=w 1;dsimp only[n] at hX ⊢;rw[←xp (ψ _),←hX,←xl,←Pi.single_mul,xq,hX]
    let φ:F s →ₐ[K] _:=⟨⟨⟨⟨fun X=>ψ (n s X),p⟩,fun _ _=>by
      dsimp only[n];rw[←xl,Pi.single_mul]⟩,by simp[n],fun _ _=>by
      dsimp only[n];rw[Pi.single_add,xm]⟩,fun c=>by
      change ψ (n s (aM K (F s) c))=_
      rw[QU,show n s (c•1)=c•n s 1 from funext fun r=>by
        by_cases hr:r=s;· subst hr;simp[n]
        · simp[n,hr],V8,p,QU]⟩
    let e:=uA φ ⟨(injective_iff_map_eq_zero φ).mpr fun X hX=>by
      by_contra hn;exact h1<|p▸wah (φ ·=0) (fun u v=>by simp[u,v]) φ.map_zero
        (fun _ _ _ v=>by simp[v]) hX hn 1,w⟩
    have hc (a):e (ρ s.castSucc a)=ρ L a:=by
      rw[←g a,show ρ L (f _)=ψ (AlgHom.pi ρ' a) from rfl,show AlgHom.pi ρ' a=
        n s (ρ s.castSucc a)+(1-n s 1)*AlgHom.pi ρ' a from funext fun r=>by
        by_cases hr:r=s;· subst hr;simp[n,ρ']
        · simp[n,hr,ρ'],xm,xl,xn,vN,p,sub_self,Xb,Xd];rfl
    have q:d s.castSucc=d L:=Nat.mul_self_inj.mp
      (by simpa[F,Module.finrank_matrix] using e.toLinearEquiv.finrank_eq)
    obtain⟨x,hx|r_⟩:=l s.castSucc L (Fin.castSucc_lt_last s).ne q
    · exact hx.2 (by rw[←hc x,hx.1,vO])
    · let re:=Matrix.reindexAlgEquiv K K (finCongr q)
      exact r_<|(Fintype.sum_equiv (finCongr q) _ _ fun _=>rfl).trans <|
        (wag (re.symm.trans e) (re (ρ s.castSucc x))).symm.trans (by rw
          [AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,hc x])
  intro y;obtain⟨a1,j1⟩:=o fun t=>y t.castSucc
  obtain⟨a2,j2,hL⟩:=wah (fun M=>∃ a,AlgHom.pi ρ' a=0∧ρ L a=M) (by
      rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩;exact
      ⟨a+b,by simp[ha,hb],xm _ a b⟩) ⟨0,vO _,vO _⟩
    (by rintro u v _ ⟨a,ha,rfl⟩;obtain⟨ua,rfl⟩:=j L u;obtain⟨va,rfl⟩:=j L v
        exact⟨ua*a*va,by simp[ha],by simp⟩) hM0 n_ (y L - ρ L a1)
  exact⟨a1+a2,funext<|Fin.lastCases (by change ρ L _=_;rw[xm,hL,add_sub_cancel])
    fun i=>by
      change ρ i.castSucc (a1+a2)=_;rw[xm,show ρ i.castSucc a1=y i.castSucc from xx j1 i,
        show ρ i.castSucc a2=0 from xx j2 i,Xd]⟩
open Matrix in
private lemma yh {D K AD AK : Type*} [CommRing D] [Field K] [Ring AD] [Ring AK]
 [Algebra K AK] {p d : ℕ} [Nontrivial (ZMod p)] (f : D →+* ZMod p) (ι : D →+* K)
 (hι : Function.Injective ι) (ρD : AD →+* Matrix (Fin d) (Fin d) D)
 (ρK : AK →ₐ[K] Matrix (Fin d) (Fin d) K) (bc : AD →+* AK)
 (c : ∀ x, ρK (bc x) = ι.mapMatrix (ρD x)) (e : AD) (L R : Fin d → AD) (a b : Fin d)
 (Linv Rinv : Matrix (Fin d) (Fin d) (ZMod p)) (j : IsUnit (f (ρD e a b)))
 (g : ∀ i k, f (ρD e i k) * f (ρD e a b) = f (ρD e i b) * f (ρD e a k))
 (o : Matrix.of (fun i m => f (ρD (L m * e) i b)) * Linv = 1)
 (l : Rinv * Matrix.of (fun n k => f (ρD (e * R n) a k)) = 1) : Function.Surjective ρK := by
 let _:=j
 let MD:=of fun x y:Fin d × Fin d=>ρD (L y.1*e*R y.2) x.1 x.2
 have hp:f.mapMatrix MD*of (fun y x:Fin d × Fin d=>
   f (ρD e a b)*Linv y.1 x.1*Rinv x.2 y.2)=1:=ext fun ⟨i,k⟩ ⟨i',k'⟩=>by
  have hf (m n):f (ρD (L m*e*R n) i k)*f (ρD e a b)=
    f (ρD (L m*e) i b)*f (ρD (e*R n) a k):=by
   simp only[xl,vY,map_sum,Finset.sum_mul,Finset.mul_sum]
   exact Finset.sum_congr rfl fun v _=>Finset.sum_congr rfl fun u _=>by
    linear_combination f (ρD (L m) i u)*f (ρD (R n) v k)*g u v
  have r:=xx (xx o i) i';have q:=xx (xx l k') k;simp only[vY,V2,X6] at r q ⊢
  simp only[Fintype.sum_prod_type,XR,XW,MD,V2,
   (show ∀ m n,f (ρD (L m*e*R n) i k)*(f (ρD e a b)*Linv m i'*Rinv k' n)=
    f (ρD (L m*e) i b)*Linv m i'*(Rinv k' n*f (ρD (e*R n) a k)) from fun m n=>by
    linear_combination Linv m i'*Rinv k' n*hf m n),
   ←Finset.mul_sum,←Finset.sum_mul,r,q,Prod.mk.injEq]
  by_cases c1:i=i'<;>by_cases c2:k=k'<;>simp[c1,c2,eq_comm]
 have s:f MD.det=0->False:=fun z=>(zero_ne_one:(0:ZMod p)≠1)<|by
  have hd:=xw det hp;rwa[det_mul,←RingHom.map_det,z,Xb,det_one] at hd
 obtain⟨U,hU⟩:=(isUnit_iff_isUnit_det (ι.mapMatrix MD)).mpr<|isUnit_iff_ne_zero.mpr fun h=>
  s<|by rw[show MD.det=0 from hι (by rw[RingHom.map_det,h,vO]),vO]
 refine fun X=>⟨∑ x:Fin d×Fin d,X x.1 x.2•∑ y:Fin d×Fin d,
   (↑U⁻¹:Matrix _ _ K) y x•bc (L y.1*e*R y.2),ext fun i k=> ?_⟩
 have hi (x:Fin d×Fin d):∑ y:Fin d×Fin d,(↑U⁻¹:Matrix _ _ K) y x*ι (ρD (L y.1*e*R y.2) i k)=
   if (i,k)=x then 1 else 0:=by
  simpa[MD,vY,X6,Xa] using
   xx (xx (hU▸U.mul_inv:ι.mapMatrix MD* ↑U⁻¹=1) (i,k)) x
 simp only[map_sum,V8,c,Matrix.sum_apply,X2,QX,XR,XW,hi];simp
private def zq {R : Type*} [CommRing R] (a b c : Rˣ) : List (Fin 3) → VS R 4 a b c
 | []=>1 | g :: gs=>CubicHeckeAlgebra.s R 4 a b c g*zq a b c gs
open CubicHeckeAlgebra (s) in
private def ZJ {R : Type*} [CommRing R] (a b c : Rˣ) (t : Fin 24) : VS R 4 a b c :=
 let d:=s R 4 a b c 0;let s2:=s R 4 a b c 2
 let f:=fun (g:VS R 4 a b c) (r:Rˣ)=>g-algebraMap R _ (r:R)
 match t.1 with
 | 3=>f d c | 4=>f d a | 5=>f d b | 6 | 13=>f d a*f d b
 | 7 | 8=>f d a | 9 | 10=>f d b | 11 | 12=>f d c | 14=>f d a*f d c
 | 15=>f d b*f d a | 16=>f d b*f d c | 17=>f d c*f d a | 18=>f d c*f d b
 | 19=>f d a*f d b*(f s2 a*f s2 c) | 20=>f d b*f d c*(f s2 b*f s2 a)
 | 21=>f d c*f d a*(f s2 c*f s2 b) | 22 | 23=>f d a*f d b*(f s2 a*f s2 b)
 | _=>1
private def zt : (t : Fin 24) → Fin (bmmDim24 t) × Fin (bmmDim24 t)
 | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ | ⟨16,_⟩ | ⟨17,_⟩ | ⟨18,_⟩=>(⟨2,by decide+revert⟩,⟨0,by decide+revert⟩)
 | ⟨19,_⟩ | ⟨20,_⟩ | ⟨21,_⟩=>(⟨1,by decide+revert⟩,⟨5,by decide+revert⟩)
 |⟨0,_⟩|⟨1,_⟩|⟨2,_⟩|⟨3,_⟩|⟨4,_⟩|⟨5,_⟩|⟨6,_⟩|⟨7,_⟩|⟨8,_⟩|⟨9,_⟩|⟨10,_⟩|⟨11,_⟩|⟨12,_⟩|⟨22,_⟩
 | ⟨23,_⟩=>(⟨0,Nat.zero_lt_succ _⟩,⟨0,Nat.zero_lt_succ _⟩)
 | ⟨_+24,h⟩=>False.elim (Nat.not_lt_of_ge (Nat.le_add_left 24 _) h)
private def zM : (t : Fin 24) → Fin (bmmDim24 t) → List (Fin 3)
 | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩=>![[]] | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩=>![[],[1]] | ⟨6,_⟩=>![[],[1],[0,1]]
 | ⟨7,_⟩ | ⟨8,_⟩ | ⟨9,_⟩ | ⟨10,_⟩ | ⟨11,_⟩ | ⟨12,_⟩=>![[],[1],[2,1]]
 | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ | ⟨16,_⟩ | ⟨17,_⟩ | ⟨18,_⟩=>![[],[1],[0,1],[2,1],[0,2,1],[2,2,1]]
 | ⟨19,_⟩ | ⟨20,_⟩ | ⟨21,_⟩=>![[],[1],[0,1],[1,1],[2,1],[0,0,1],[0,2,1],[2,1,1]]
 | ⟨22,_⟩ | ⟨23,_⟩=>![[],[1],[0,1],[1,1],[2,1],[0,0,1],[0,1,1],[2,1,1],[2,2,1]]
 | ⟨_+24,h⟩=>False.elim (Nat.not_lt_of_ge (Nat.le_add_left 24 _) h)
private def zQ : (t : Fin 24) → Fin (bmmDim24 t) → List (Fin 3)
 | ⟨13,_⟩ | ⟨14,_⟩ | ⟨15,_⟩ | ⟨16,_⟩ | ⟨17,_⟩ | ⟨18,_⟩=>![[],[1],[1,0],[1,2],[1,0,2],[1,2,2]]
 | ⟨19,_⟩ | ⟨20,_⟩ | ⟨21,_⟩=>![[],[1],[1,0],[1,1],[1,2],[1,0,0],[1,0,2],[1,1,2]]
 | t=>fun i=>(zM t i).reverse
private def zb (p : ℕ) {d : ℕ} (L : List (List ℕ)) : Matrix (Fin d) (Fin d) (ZMod p) :=
 fun i=>let r:=L.getD i.1 [];fun k=>(r.getD k.1 0:ZMod p)
private def Ye : (t : Fin 24) → List (List ℕ)
 | ⟨3,_⟩=>[[9,22],[26,45]] | ⟨4,_⟩=>[[44,32],[26,3]] | ⟨5,_⟩=>[[41,21],[20,10]]
 | ⟨6,_⟩=>[[46,4,4],[38,19,23],[6,0,19]] | ⟨7,_⟩=>[[1,30,0],[30,0,31],[31,30,30]]
 | ⟨8,_⟩=>[[31,10,0],[10,10,41],[51,10,20]] | ⟨9,_⟩=>[[60,2,0],[1,29,31],[30,31,15]]
 | ⟨10,_⟩=>[[1,40,0],[20,51,51],[51,10,5]] | ⟨11,_⟩=>[[30,32,0],[31,50,41],[10,51,27]]
 | ⟨12,_⟩=>[[60,32,0],[31,40,51],[10,51,44]]
 | ⟨13,_⟩=>[[0,31,34,0,0,0],[0,30,0,27,3,31],[17,31,0,15,0,30],[0,0,0,51,26,30],[0,0,0,46,0,
 31],[0,0,0,44,32,0]]
 | ⟨14,_⟩=>[[0,52,23,0,0,0],[0,9,0,11,20,52],[28,52,0,3,0,9],[0,0,0,26,14,9],[0,0,0,58,0,52],
 [0,0,0,24,27,0]]
 | ⟨15,_⟩=>[[0,1,34,0,0,0],[0,30,0,27,6,1],[17,46,0,30,0,30],[0,0,0,51,52,30],[0,0,0,46,0,
 46],[0,0,0,44,3,0]]
 | ⟨16,_⟩=>[[0,20,49,0,0,0],[0,51,0,49,17,20],[59,5,0,17,0,51],[0,0,0,10,57,51],[0,0,0,22,0,
 5],[0,0,0,59,13,0]]
 | ⟨17,_⟩=>[[0,36,23,0,0,0],[0,49,0,26,60,36],[28,4,0,49,0,49],[0,0,0,6,42,49],[0,0,0,4,0,4],
 [0,0,0,29,20,0]]
 | ⟨18,_⟩=>[[0,21,49,0,0,0],[0,54,0,16,56,21],[59,43,0,27,0,54],[0,0,0,7,55,54],[0,0,0,52,0,
 43],[0,0,0,23,50,0]]
 | ⟨19,_⟩=>[[56,31,24,19,3,38,19,46],[34,41,52,38,43,60,21,1],[18,48,23,58,23,48,20,40],[13,
 50,14,30,44,9,2,16],[3,23,44,13,14,43,11,14],[21,14,25,41,44,56,55,8],[34,31,8,54,50,50,44,56],
 [38,59,56,5,21,44,7,20]]
 | ⟨20,_⟩=>[[27,7,9,12,40,43,55,34],[7,49,57,22,39,47,10,1],[6,15,30,38,17,60,60,27],[35,56,
 55,0,24,32,37,4],[19,59,30,26,29,47,43,45],[47,31,9,3,31,43,26,35],[3,13,47,44,11,30,56,43],
 [52,52,26,36,8,59,41,50]]
 | ⟨21,_⟩=>[[9,54,55,15,54,15,58,38],[19,59,21,47,26,44,4,31],[51,57,52,31,25,19,36,43],[48,
 30,27,18,49,25,48,49],[6,38,51,14,7,37,3,21],[16,50,52,7,29,55,6,6],[34,24,53,55,21,33,34,55],
 [52,9,21,18,8,20,28,13]]
 | ⟨22,_⟩=>[[48,26,32,59,24,0,24,0,32],[55,37,15,51,9,13,9,48,15],[35,53,40,6,0,10,31,23,40],
 [52,31,52,37,20,40,20,21,52],[35,53,40,6,31,38,0,51,40],[28,23,25,57,53,20,45,25,58],[22,44,
 34,3,46,57,31,27,48],[22,44,48,3,31,34,46,4,34],[28,23,58,57,45,36,53,41,25]]
 | ⟨23,_⟩=>[[58,52,1,13,22,3,22,58,1],[43,23,10,24,14,5,14,56,10],[14,28,43,45,31,37,27,26,
  20],[25,51,57,32,18,46,18,15,57],[14,28,20,45,27,35,31,24,43],[19,59,9,27,43,0,27,12,27],[28,35,
 52,57,12,6,43,5,57],[28,35,57,57,43,56,12,55,52],[19,59,27,27,27,49,43,0,9]] | _=>[[1]]
private def Ya : (t : Fin 24) → List (List ℕ)
 | ⟨3,_⟩=>[[60,0],[58,1]] | ⟨4,_⟩=>[[31,0],[31,30]] | ⟨5,_⟩=>[[60,0],[59,1]]
 | ⟨6,_⟩=>[[31,0,0],[31,30,31],[0,0,46]] | ⟨7,_⟩=>[[1,0,0],[49,37,12],[25,18,6]]
 | ⟨8,_⟩=>[[31,0,0],[58,52,3],[49,4,2]] | ⟨9,_⟩=>[[60,0,0],[48,12,49],[11,50,12]]
 | ⟨10,_⟩=>[[1,0,0],[5,19,14],[43,6,25]] | ⟨11,_⟩=>[[30,0,0],[27,3,58],[36,25,6]]
 | ⟨12,_⟩=>[[60,0,0],[4,28,47],[27,17,7]]
 | ⟨13,_⟩=>[[38,43,56,37,33,47],[47,27,12,4,55,37],[57,54,41,43,10,26],[39,27,14,2,34,58],
 [27,51,22,11,30,17],[14,60,21,52,34,3]]
 | ⟨14,_⟩=>[[34,6,11,20,37,13],[38,38,21,29,54,20],[4,25,48,6,45,2],[57,45,57,4,45,11],[37,
 52,38,29,25,35],[42,0,10,23,44,25]]
 | ⟨15,_⟩=>[[33,36,36,50,25,36],[12,32,57,21,4,8],[29,5,23,39,38,17],[48,32,21,57,16,57],[20,
 22,20,30,29,21],[12,41,47,10,9,57]]
 | ⟨16,_⟩=>[[11,5,56,44,22,39],[40,27,14,58,36,59],[54,1,50,41,24,54],[1,13,30,13,45,7],[27,
 18,3,2,2,35],[21,12,49,32,24,54]]
 | ⟨17,_⟩=>[[23,55,27,60,34,7],[37,34,5,33,56,55],[24,40,28,20,33,1],[50,58,21,46,52,6],[49,
 53,49,23,24,34],[49,21,3,48,38,3]]
 | ⟨18,_⟩=>[[10,25,19,58,21,41],[16,30,39,21,11,43],[22,59,22,59,50,32],[9,45,13,4,4,22],[16,
 5,4,4,18,53],[16,2,7,12,42,22]]
 | ⟨19,_⟩=>[[0,45,1,0,0,15,0,0],[15,46,15,0,0,0,0,0],[45,1,0,15,0,0,0,0],[56,5,56,0,56,0,5,0],
 [46,20,0,56,10,0,0,0],[31,0,0,0,0,0,0,0],[10,51,0,0,10,0,0,0],[35,1,0,5,60,0,0,56]]
 | ⟨20,_⟩=>[[0,28,19,0,0,14,0,0],[56,33,14,0,0,0,0,0],[56,38,0,28,0,0,0,0],[10,56,33,0,33,0,
 14,0],[5,23,0,33,42,0,0,0],[15,0,0,0,0,0,0,0],[46,38,0,0,42,0,0,0],[51,7,0,56,27,0,0,33]]
 | ⟨21,_⟩=>[[0,21,13,0,0,34,0,0],[1,20,34,0,0,0,0,0],[2,39,0,41,0,0,0,0],[29,31,10,0,10,0,17,
 0],[60,11,0,10,17,0,0,0],[60,0,0,0,0,0,0,0],[31,10,0,0,17,0,0,0],[5,17,0,31,35,0,0,10]]
 | ⟨22,_⟩=>[[46,0,0,0,0,0,0,0,0],[7,43,13,11,13,0,0,0,0],[40,1,7,20,1,0,0,0,0],[10,46,40,5,40,
 0,0,0,0],[50,23,36,41,14,0,0,27,43],[48,58,20,16,45,0,0,15,16],[50,23,14,41,36,43,27,0,0],[13,
 3,16,45,41,45,46,0,0],[40,1,1,20,7,0,0,0,0]]
 | ⟨23,_⟩=>[[46,0,0,0,0,0,0,0,0],[4,17,48,40,48,0,0,0,0],[11,14,31,36,14,0,0,0,0],[10,46,29,5,
 29,0,0,0,0],[41,13,20,25,19,0,0,12,51],[13,3,36,45,16,0,0,46,45],[41,13,19,25,20,51,12,0,0],
 [48,58,45,16,25,16,15,0,0],[11,14,14,36,31,0,0,0,0]] | _=>[[1]]
private def Y8 : Fin 3 → List (List ℕ)
 | 0=>[[45,1,4,25,32,21,4,40,19,11,26,7],[1,5,45,56,40,33,48,6,24,1,13,26],[4,45,13,31,21,54,
  44,33,21,45,1,11],[25,56,31,10,60,50,54,49,6,44,48,4],[32,40,21,60,45,5,60,57,18,21,40,32],
  [21,33,54,50,5,15,50,59,20,54,33,21],[4,48,44,54,60,50,10,49,6,31,56,25],[40,6,33,49,57,59,
  49,9,56,33,6,40],[19,24,21,6,18,20,6,56,56,21,24,19],[11,1,45,44,21,54,31,33,21,13,45,4],[26,
  13,1,48,40,33,56,6,24,45,5,1],[7,26,11,4,32,21,25,40,19,4,1,45]]
 | 1=>[[24,9,19,14,50,4,12,19,51,9,48,60],[9,60,6,27,19,48,58,16,32,52,23,48],[19,6,59,20,8,
  36,52,35,57,6,52,9],[14,27,20,31,1,53,46,15,17,52,58,12],[50,19,8,1,42,16,1,14,59,8,19,50],[4,
  48,36,53,16,18,53,5,19,36,48,4],[12,58,52,46,1,53,31,15,17,20,27,14],[19,16,35,15,14,5,15,56,
  49,35,16,19],[51,32,57,17,59,19,17,49,6,57,32,51],[9,52,6,52,8,36,20,35,57,59,6,19],[48,23,
  52,58,19,48,27,16,32,6,60,9],[60,48,9,12,50,4,14,19,51,19,9,24]]
 | 2=>[[59,40,19,35,17,46,31,19,58,30,13,24],[40,44,51,29,19,36,10,9,38,27,32,13],[19,51,8,58,
  16,7,20,47,52,9,27,30],[35,29,58,59,31,27,22,10,48,20,10,31],[17,19,16,31,48,53,31,15,14,16,
  19,17],[46,36,7,27,53,8,27,5,32,7,36,46],[31,10,20,22,31,27,59,10,48,58,29,35],[19,9,47,10,
  15,5,10,11,41,47,9,19],[58,38,52,48,14,32,48,41,42,52,38,58],[30,27,9,20,16,7,58,47,52,8,51,
  19],[13,32,27,10,19,36,29,9,38,51,44,40],[24,13,30,31,17,46,35,19,58,19,40,59]]
private def YE : Matrix (Fin 4) (Fin 4) (ZMod 61) :=
 zb 61 [[15,21,23,43],[21,15,1,23],[23,1,15,21],[43,23,21,15]]
private def za {R : Type*} [CommRing R] {d : ℕ} (s : Fin 3 → Matrix (Fin d) (Fin d) R) : List
 (Fin 3)->Matrix (Fin d) (Fin d) R
 | []=>1 | g :: gs=>s g*za s gs
private def yC {α : Type*} [AddCommMonoid α] : (d : ℕ) → (Fin d → α) → α
 | 0,_=>0 | d+1,f=>f 0+yC d fun i=>f i.succ
private lemma Zl {α : Type*} [AddCommMonoid α] : ∀ (d : ℕ) (f : Fin d → α), yC d f = ∑ i : Fin d,f i
 | 0,_=>by simp[yC]
 | d+1,f=>by rw[yC,Zl d,Fin.sum_univ_succ]
section MainProofs
open Units (map)
open QuarticTangleAlgebra (σ σInv τ)
open CubicHeckeAlgebra (sInv)
open Module (finrank Basis Finite)
open RingQuot (mkAlgHom liftAlgHom)
open MulOpposite (op unop)
open Complex (exp ofReal)
open List (ofFn finRange)
open Submodule (span subset_span span_induction mkQ fg_def finrank_eq_zero finrank_mono)
open Matrix (vecMul rank reindexAlgEquiv of ext of_apply mul_apply submatrix_apply cons_val_zero
 cons_val_one det_mul det_one rank_le_card_height vecMul_vecMul add_vecMul sub_vecMul
 smul_vecMul vecMul_add vecMul_sub vecMul_smul vecMul_one charpoly_natDegree_eq_dim)
open QuarticTangleAlgebra Polynomial Complex Function Finset Fintype LinearMap
 FreeAlgebra RingQuot IsLocalization
private instance w0 : Fact (Nat.Prime 61) := ⟨by decide⟩
private instance w2 : Fact (Nat.Prime 37) := ⟨by decide⟩
private lemma yI {R : Type*} [CommRing R] {n : ℕ} {a b c : Rˣ}
 (M : Submodule R (VS R n a b c)) (h1 : 1 ∈ M)
 (hs : ∀ i x, x ∈ M → CubicHeckeAlgebra.s R n a b c i * x ∈ M)
 (d : ∀ i x, x ∈ M → sInv R n a b c i * x ∈ M) : M = ⊤ := by
 refine top_unique fun y _=> ?_
 obtain⟨f,rfl⟩:=mkAlgHom_surjective R (CubicHeckeRel R n a b c) y
 simpa using FreeAlgebra.induction R (BraidGen n)
  (motive:=fun z=>∀{x},x∈M->mkAlgHom R (CubicHeckeRel R n a b c) z*x∈M)
  (fun r _ hx=>by rw[AlgHom.commutes,←XO];exact M.smul_mem r hx)
  (fun g _ hx=>by cases g with|s i=>exact hs i _ hx|sInv i=>exact d i _ hx)
  (fun _ _ u v _ hx=>by rw[xl,QT];exact u (v hx))
  (fun _ _ u v _ hx=>by rw[xm,xj];exact M.add_mem (u hx) (v hx)) f h1
private lemma Q7 (R : Type*) [CommRing R] (n : ℕ) (a b c w : Rˣ) (mu d : R) :
 Surjective (zK (R:=R) (n:=n) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=d)):=fun x=>by
 let f:=zK (R:=R) (n:=n) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=d)
 refine (SetLike.ext_iff.mp (yI (LinearMap.range f.toLinearMap) ⟨1,f.map_one⟩
 (fun i _ ⟨u,hu⟩=>⟨σ R n a b c w mu d i*u,
 (f.map_mul ..).trans ((xw (·*f u) (zG ..)).trans (xw _ hu))⟩)
 (fun i _ ⟨u,hu⟩=>⟨σInv R n a b c w mu d i*u,
 (f.map_mul ..).trans ((xw (·*f u) (zv ..)).trans (xw _ hu))⟩)) x).mpr trivial
private lemma yu {R : Type*} [CommRing R] {n : ℕ} {a b c : Rˣ}
 {A : Type*} [Ring A] [Algebra R A] (e d : Fin (n - 1) → A) h1 h2 h3 h4 h5 i :
 CubicHeckeAlgebra.lift (a:=a) (b:=b) (c:=c) e d h1 h2 h3 h4 h5
 (CubicHeckeAlgebra.s R n a b c i)=e i:=by
 change liftAlgHom R _ (mkAlgHom R _ (ι R (BraidGen.s i)))=e i
 rw[liftAlgHom_mkAlgHom_apply];exact lift_ι_apply _ _
private lemma ZQ {R : Type*} [CommRing R] {n : ℕ} {a b c : Rˣ}
 {A : Type*} [Ring A] [Algebra R A] (e d : Fin (n - 1) → A) h1 h2 h3 h4 h5 i :
 CubicHeckeAlgebra.lift (a:=a) (b:=b) (c:=c) e d h1 h2 h3 h4 h5 (sInv R n a b c i)=d i:=by
 change liftAlgHom R _ (mkAlgHom R _ (ι R (BraidGen.sInv i)))=d i
 rw[liftAlgHom_mkAlgHom_apply];exact lift_ι_apply _ _
private lemma yR {K A : Type*} [Field K] [Ring A] [Algebra K A] {m : ℕ}
 {d : Fin m → ℕ} (e : A ≃ₐ[K] ∀ t : Fin m, Matrix (Fin (d t)) (Fin (d t)) K) : IsSemisimpleRing A:=
 RingEquiv.isSemisimpleRing e.symm.toRingEquiv
private def yM {α : Type*} [Semiring α] {d : ℕ} (A B : Fin d → Fin d → α) :
 Fin d->Fin d → α:=fun i k=>yC d fun m=>A i m*B m k
private lemma Zz {α : Type*} [Semiring α] {d : ℕ} (A B : Matrix (Fin d) (Fin d) α) :
 yM A B=A*B:=by ext i k;simp[yM,Zl,vY]
private def qi : (m : ℕ) → (Fin m → Bool) → Bool
 | 0,_=>true
 | m+1,g=>g 0 && qi m (fun j=>g j.succ)
private lemma YU : ∀ {m : ℕ} {g : Fin m → Bool}, qi m g = true ↔ ∀ j, g j = true
 | 0,_=>by simp[qi]
 | _+1,_=>by simp[qi,Fin.forall_fin_succ,YU]
private def qV {α : Type*} [Semiring α] {d : ℕ} (A : Matrix (Fin d) (Fin d) α) :
 ℕ->Matrix (Fin d) (Fin d) α
 | 0=>1
 | 1=>A
 | k+2=>
  let H:=qV A ((k+2) / 2);let H2:=yM H H
  if (k+2) % 2=0 then H2 else yM H2 A
private lemma Qp {α : Type*} [Semiring α] {d : ℕ} (A : Matrix (Fin d)
 (Fin d) α) : ∀ n : ℕ,qV A n=A^n
 | 0=>by rw[qV,pow_zero]
 | 1=>by rw[qV,pow_one]
 | k+2=>by
  have a:=Qp A ((k+2) / 2);simp only[qV,Zz,a,←pow_add]
  by_cases h:(k+2) % 2=0
  · rw[if_pos h];congr 1;omega
  · rw[if_neg h,←pow_succ];congr 1;omega
private def qx : List ℕ → List ℕ → ℕ → ℕ
 | a :: as,b :: bs,s=>qx as bs (s+a*b)
 | _,_,s=>s
private lemma yF : ∀ {d} (u v : Fin d → ℕ) (s), qx (ofFn u) (ofFn v) s=s+yC d fun m=>u m*v m
 | 0,_,_,s=>by simp[qx,yC]
 | _+1,_,_,s=>by rw[vQ,vQ,qx,yF,yC,Nat.add_assoc]
private lemma ZF {α : Type*} {d : ℕ} (f : Fin d → α) (x : α) (i : Fin d) :
 (ofFn f).getD i.1 x=f i:=by
 rw[List.getD_eq_getElem?_getD,List.getElem?_ofFn];simp[i.2]
private def zu (d : ℕ) (f : Fin d → Fin d → ℕ) : List (List ℕ) :=
 ofFn fun i:Fin d=>let r:=f i;ofFn fun j:Fin d=>r j
private def YJ (t : List (List ℕ)) {d : ℕ} (i j : Fin d) : ℕ := (t.getD i.1 []).getD j.1 0
private lemma Qg {d : ℕ} (f : Fin d → Fin d → ℕ) (i j : Fin d) :
 YJ (zu d f) i j=f i j:=by simp[YJ,zu]
private def v0 (d : ℕ) (B : List (List ℕ)) : List (List ℕ) :=
 ofFn fun k:Fin d=>B.map fun r=>r.getD k.1 0
private lemma yZ {d : ℕ} (B : Fin d → Fin d → ℕ) : v0 d (zu d B)=zu d fun k m=>B m k := by
 simp only[v0,zu,List.map_ofFn]
 exact xw ofFn (funext fun k=>xw ofFn (funext fun m=>ZF _ 0 k))
private def qT (p d : ℕ) (A B : Fin d → Fin d → ℕ) : Fin d → Fin d → ℕ :=
 fun i k=>(yC d fun m=>A i m*B m k) % p
private lemma Yz {p d : ℕ} (A B : Fin d → Fin d → ℕ) (i k : Fin d) :
 ((qT p d A B i k : ℕ) : ZMod p)=
 yM (fun r c=>(A r c:ZMod p)) (fun r c=>(B r c:ZMod p)) i k:=by
 simp[qT,yM,Zl,ZMod.natCast_mod]
private def yV (p d : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
 let Bt:=v0 d B
 A.map fun r=>Bt.map fun c=>qx r c 0 % p
private lemma ZE {p d : ℕ} (A B : Fin d → Fin d → ℕ) :
 yV p d (zu d A) (zu d B)=zu d (qT p d A B):=by
 simp only[yV,yZ];simp only[zu,qT,List.map_ofFn]
 exact xw ofFn (funext fun i=>xw ofFn
  (funext fun k=>by dsimp only[Function.comp_def];rw[yF,Nat.zero_add]))
private def wZ (p : ℕ) (A : List (List ℕ)) (v : List ℕ) : List ℕ := A.map fun r=>qx r v 0 % p
private lemma YH {p d : ℕ} (A : Fin d → Fin d → ℕ) (v : Fin d → ℕ) : wZ p (zu d A) (ofFn v)=
 ofFn fun i:Fin d=>(yC d fun m=>A i m*v m) % p:=by
 simp only[wZ,zu,List.map_ofFn]
 exact xw ofFn (funext fun i=>by
  dsimp only[Function.comp_def];rw[yF,Nat.zero_add])
private def YC (i : ℕ) : ℕ → List ℕ → Bool
 | _,[]=>true
 | j,x :: xs=>Nat.beq x (if Nat.beq i j then 1 else 0) && YC i (j+1) xs
private lemma Yh (i : ℕ) : ∀ {d : ℕ} (f : Fin d → ℕ) (o : ℕ),
 YC i o (ofFn f)=true↔∀ k:Fin d,f k=if i=o+k.1 then 1 else 0
 | 0,_,_=>by simp[YC]
 | _+1,_,o=>by
  rw[vQ,YC,Bool.and_eq_true,Nat.beq_eq,Yh,Fin.forall_fin_succ]
  exact and_congr (by simp only[vl,Xd,Nat.beq_eq])
    (forall_congr' fun k=>by simp only[Fin.val_succ,Nat.add_assoc,Nat.add_comm 1 k.1])
private def Y3 : ℕ → List (List ℕ) → Bool
 | _,[]=>true
 | i,r :: rs=>YC i 0 r && Y3 (i+1) rs
private lemma qS : ∀ {d m : ℕ} (f : Fin d → Fin m → ℕ) (o : ℕ), Y3 o (ofFn fun i=>ofFn (f i))=true↔
 ∀ i:Fin d,∀ k:Fin m,f i k=if o+i.1=k.1 then 1 else 0
 | 0,_,_,_=>by simp[Y3]
 | d+1,_,f,o=>by
  rw[vQ,Y3,Bool.and_eq_true,Yh,qS (fun i:Fin d=>f i.succ),Fin.forall_fin_succ]
  exact and_congr
   (forall_congr' fun _=>by simp only[Fin.val_zero,Nat.add_zero,Nat.zero_add];rfl)
   (forall_congr' fun i=>forall_congr' fun _=>by
    simp only[Fin.val_succ,Nat.add_assoc,Nat.add_comm 1 i.1])
private lemma yq {d : ℕ} (f : Fin d → Fin d → ℕ) (o : ℕ) :
 Y3 o (zu d f)=true↔∀ i k:Fin d,f i k=if o+i.1=k.1 then 1 else 0:=
 qS f o
private lemma Qi {p d : ℕ} [NeZero p] {A B : Matrix (Fin d) (Fin d) (ZMod p)}
 (h : Y3 0 (yV p d (zu d fun r c => (A r c).val)
 (zu d fun r c => (B r c).val)) = true) : A * B = 1 := by
 rw[ZE,yq] at h;rw[←Zz];ext i k;have hc:=xw (fun n:ℕ=>(n:ZMod p)) (h i k)
 rw[Yz] at hc;simp only[XU,Nat.zero_add,Fin.val_inj] at hc;rw[hc,X6];split_ifs<;>simp
private def YR {α β : Type*} (g : α → β → Bool) : List α → List β → Bool
 | a :: as,b :: bs=>g a b && YR g as bs
 | _,_=>true
private lemma yW {α β : Type*} (g : α → β → Bool) :
 ∀{d:ℕ} (u:Fin d → α) (v:Fin d → β),YR g (ofFn u) (ofFn v)=true↔∀ i:Fin d,g (u i) (v i)=true
 | 0,_,_=>by simp[YR]
 | _+1,_,_=>by
  rw[vQ,vQ,YR,Bool.and_eq_true,yW,Fin.forall_fin_succ]
private def yz : ℕ → List (List ℕ) → List (List ℕ) → ℕ
 | s,r :: rs,c :: cs=>yz (s+qx r c 0) rs cs
 | s,_,_=>s
private lemma Yl {e : ℕ} : ∀ {d : ℕ} (A B : Fin d → Fin e → ℕ) (s : ℕ),
 yz s (ofFn fun i=>ofFn (A i)) (ofFn fun i=>ofFn (B i))= s+yC d fun i=>yC e fun m=>A i m*B i m
 | 0,_,_,s=>by simp[yz,yC]
 | _+1,_,_,s=>by
  rw[vQ,vQ,yz,yF,Nat.zero_add,Yl,yC,Nat.add_assoc]
private def Zn (t : Fin 24) : Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) (ZMod 61):=
 let f (g:Fin 3) (r:ZMod 61):Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) (ZMod 61):=
  bmmGen24 (1:ZMod 61) 2 3 13 t g-r•1
 match t.1 with
 | 3=>f 0 3 | 4=>f 0 1 | 5=>f 0 2 | 6=>f 0 1*f 0 2
 | 7 | 8=>f 0 1 | 9 | 10=>f 0 2 | 11 | 12=>f 0 3
 | 13=>f 0 1*f 0 2 | 14=>f 0 1*f 0 3 | 15=>f 0 2*f 0 1
 | 16=>f 0 2*f 0 3 | 17=>f 0 3*f 0 1 | 18=>f 0 3*f 0 2
 | 19=>f 0 1*f 0 2*(f 2 1*f 2 3)
 | 20=>f 0 2*f 0 3*(f 2 2*f 2 1)
 | 21=>f 0 3*f 0 1*(f 2 3*f 2 2)
 | 22 | 23=>f 0 1*f 0 2*(f 2 1*f 2 2)
 | _=>1
private def wA (r : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
 | _,[]=>[]
 | i,row :: rs=>row.set i ((row.getD i 0+(61-r)) % 61) :: wA r (i+1) rs
private lemma w4 (r : ℕ) : ∀ {d m : ℕ} (f : Fin d → Fin m → ℕ) (o : ℕ),
 wA r o (ofFn fun i=>ofFn (f i))=
  ofFn fun i:Fin d=>ofFn fun k:Fin m=>if o+i.1=k.1 then (f i k+(61-r)) % 61 else f i k
 | 0,_,_,_=>rfl
 | d+1,_,f,o=>by
  simp only[vQ,wA,w4 r (fun i:Fin d=>f i.succ) (o+1)]
  refine congrArg₂ List.cons (List.ext_getElem (by simp) fun k h1 _=>?_) (xw ofFn (funext fun i=>
   xw ofFn (funext fun k=>by simp only[Fin.val_succ,Nat.add_assoc,Nat.add_comm 1 i.1])))
  simp only[List.getElem_set,List.getElem_ofFn,vl,Nat.add_zero]
  split_ifs with e;· subst k;exact xw (fun x=>(x+(61-r)) % 61) (ZF (f 0) 0 ⟨o,by simpa using h1⟩)
  · rfl
private def ZS (t : Fin 24) (s0 s2 : List (List ℕ)) : List (List ℕ) :=
 let d:=bmmDim24 t
 let c (M:List (List ℕ)) (a b:ℕ):List (List ℕ):=yV 61 d (wA a 0 M) (wA b 0 M)
 let f (a1 a2 b1 b2:ℕ):List (List ℕ):=yV 61 d (c s0 a1 a2) (c s2 b1 b2)
 match t.1 with
 | 3 | 11 | 12=>wA 3 0 s0 | 4 | 7 | 8=>wA 1 0 s0 | 5 | 9 | 10=>wA 2 0 s0
 | 6 | 13=>c s0 1 2 | 14=>c s0 1 3 | 15=>c s0 2 1 | 16=>c s0 2 3
 | 17=>c s0 3 1 | 18=>c s0 3 2
 | 19=>f 1 2 1 3 | 20=>f 2 3 2 1 | 21=>f 3 1 3 2 | 22 | 23=>f 1 2 1 2
 | _=>zu d fun i k=>if i=k then 1 else 0
private lemma qW : ((61 : ℕ) : ZMod 61) = 0 := rfl
private lemma QH (t : Fin 24) (g : Fin 3) (r : ℕ) (hr : r ≤ 3) : (fun u v : Fin (bmmDim24 t)=>
 ((((bmmGen24 (1:ZMod 61) 2 3 13 t g u v).val+ (61-(if u=v then r else 0))) % 61:ℕ):ZMod 61))=
 fun u v=>(bmmGen24 (1:ZMod 61) 2 3 13 t g-(r:ZMod 61)•1) u v:=by
 funext u v;rw[vP,Nat.cast_add,XU]
 by_cases h:u=v
 · subst h;rw[if_pos rfl,Nat.cast_sub (Nat.le_trans hr (by decide)),qW,zero_sub]
   simp[sub_eq_add_neg]
 · rw[if_neg h,Nat.sub_zero,qW,Xd];simp[h]
private lemma QN (t : Fin 24) : ∃ P : Fin (bmmDim24 t)->Fin (bmmDim24 t) → ℕ,
 ZS t (zu (bmmDim24 t) fun r c=>(bmmGen24 (1:ZMod 61) 2 3 13 t 0 r c).val)
  (zu (bmmDim24 t) fun r c=>(bmmGen24 (1:ZMod 61) 2 3 13 t 2 r c).val)=zu (bmmDim24 t) P∧
 ∀ i k,((P i k:ℕ):ZMod 61)=Zn t i k:=by
 have c:∀{t1 t2:List (List ℕ)}
   {A B:Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) (ZMod 61)},
   (∃ X,t1=zu (bmmDim24 t) X∧∀ i k,((X i k:ℕ):ZMod 61)=A i k) →
   (∃ Y,t2=zu (bmmDim24 t) Y∧∀ i k,((Y i k:ℕ):ZMod 61)=B i k) →
   ∃ Z,yV 61 (bmmDim24 t) t1 t2=zu (bmmDim24 t) Z∧
    ∀ i k,((Z i k:ℕ):ZMod 61)=(A*B) i k:=by
  rintro _ _ A B ⟨X,rfl,hX⟩ ⟨Y,rfl,hY⟩
  exact⟨qT 61 (bmmDim24 t) X Y,ZE X Y,fun i k=>by
   rw[Yz,yM,Zl,vY]
   exact sum_congr rfl fun m _=>by rw[hX,hY]⟩
 have b:∀(g:Fin 3) (a:ℕ),a≤3 →
   ∃ X,wA a 0 (zu (bmmDim24 t) fun r c=>(bmmGen24 (1:ZMod 61) 2 3 13 t g r c).val)=
    zu (bmmDim24 t) X∧
    ∀ i k,((X i k:ℕ):ZMod 61)=(bmmGen24 (1:ZMod 61) 2 3 13 t g-(a:ZMod 61)•1) i k:=
  fun g a ha=>⟨_,by
   change wA a 0 (ofFn _)=ofFn _;rw[w4];refine xw ofFn (funext fun i=>xw ofFn (funext fun k=>
    ?_));simp only[Xe,Fin.val_inj];split_ifs;· rfl
   · exact ((Nat.add_mod_right _ 61).trans (Nat.mod_eq_of_lt (ZMod.val_lt _))).symm,
   fun i k=>xx (xx (QH t g a ha) i) k⟩
 have d1:1≤3:=by omega
 have d2:2≤3:=by omega
 have d:3≤3:=by omega
 have ht:=t.2
 match h:t.1 with
|0|1|2=>
  rw[ZS,Zn];simp only[h]
  exact⟨_,rfl,fun i k=>by rw[X6];split_ifs<;>simp⟩
|3|11|12=>rw[ZS,Zn,h];exact b 0 3 d
|4|7|8=>rw[ZS,Zn,h];exact b 0 1 d1
|5|9|10=>rw[ZS,Zn,h];exact b 0 2 d2
|6|13=>rw[ZS,Zn,h];exact c (b 0 1 d1) (b 0 2 d2)
|14=>rw[ZS,Zn,h];exact c (b 0 1 d1) (b 0 3 d)
|15=>rw[ZS,Zn,h];exact c (b 0 2 d2) (b 0 1 d1)
|16=>rw[ZS,Zn,h];exact c (b 0 2 d2) (b 0 3 d)
|17=>rw[ZS,Zn,h];exact c (b 0 3 d) (b 0 1 d1)
|18=>rw[ZS,Zn,h];exact c (b 0 3 d) (b 0 2 d2)
|19=>
  rw[ZS,Zn,h];exact c (c (b 0 1 d1) (b 0 2 d2)) (c (b 2 1 d1) (b 2 3 d))
|20=>
  rw[ZS,Zn,h];exact c (c (b 0 2 d2) (b 0 3 d)) (c (b 2 2 d2) (b 2 1 d1))
|21=>
  rw[ZS,Zn,h];exact c (c (b 0 3 d) (b 0 1 d1)) (c (b 2 3 d) (b 2 2 d2))
|22|23=>
  rw[ZS,Zn,h];exact c (c (b 0 1 d1) (b 0 2 d2)) (c (b 2 1 d1) (b 2 2 d2))
|_+24=>omega
private lemma Qc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
 (a b c j : R) (t : Fin 24) (i : Fin 3) :
 f.mapMatrix (bmmGen24 a b c j t i)=bmmGen24 (f a) (f b) (f c) (f j) t i:=by
 have u:∀{n} (x:R) (v:Fin n->R),
    (fun q=>f (Matrix.vecCons x v q))=Matrix.vecCons (f x) (fun q=>f (v q)):=
  fun _ _=>funext (Fin.cases rfl fun _=>rfl)
 have s:(fun q:Fin 0=>f (Matrix.vecEmpty q))=Matrix.vecEmpty:=funext fun q=>Fin.elim0 q
 have o:∀{m n} (r:Fin n->R) (M:Fin m->Fin n->R),(fun p q=>f (Matrix.vecCons r M p q))=
      Matrix.vecCons (fun q=>f (r q)) (fun p q=>f (M p q)):=
  fun _ _=>funext (Fin.cases rfl fun _=>rfl)
 have e:∀{n},(fun (p:Fin 0) (q:Fin n)=>f ((Matrix.vecEmpty:Fin 0->Fin n->R) p q))=
      Matrix.vecEmpty:=funext fun q=>Fin.elim0 q
 have g:∀{d} {A:Fin d->Fin d->R} {B:Fin d->Fin d->S},(fun p q=>f (A p q))=B->f.mapMatrix A=B:=
  fun h=>vJ fun p q=>xx (xx h p) q
 have J:∀ x,f.mapMatrix (bmmMatS1 x i)=bmmMatS1 (f x) i:=fun _=>by
  fin_cases i<;>(dsimp only[bmmMatS1];exact g (by simp only[o,e,u,s]))
 have H:∀ x y,f.mapMatrix (bmmMatT2 x y i)=bmmMatT2 (f x) (f y) i:=fun _ _=>by
  fin_cases i<;>(dsimp only[bmmMatT2];exact g (by simp only[o,e,u,s];simp))
 have G:∀ x y z,f.mapMatrix (bmmMatV3 x y z i)=bmmMatV3 (f x) (f y) (f z) i:=
  fun _ _ _=>by
    fin_cases i<;>(dsimp only[bmmMatV3,bmmMatW8];exact g (by
     simp only[o,e,u,s];simp))
 have l:∀ x y,f.mapMatrix (bmmMatU3 x y i)=bmmMatU3 (f x) (f y) i:=fun _ _=>by
  fin_cases i<;>(dsimp only[bmmMatU3];exact g (by
   simp only[o,e,u,s];simp[map_ofNat]))
 have k:∀ x y z,f.mapMatrix (bmmMatV6 x y z i)=bmmMatV6 (f x) (f y) (f z) i:=
  fun _ _ _=>by
    fin_cases i<;>(dsimp only[bmmMatV6];exact g (by simp only[o,e,u,s];simp))
 have E:∀ x y z,f.mapMatrix (bmmMatW8 x y z i)=bmmMatW8 (f x) (f y) (f z) i:=
  fun _ _ _=>by
    fin_cases i<;>(dsimp only[bmmMatV3,bmmMatW8];exact g (by
     simp only[o,e,u,s];simp))
 have F:∀ x y z w,f.mapMatrix (bmmMatX9 x y z w i)=bmmMatX9 (f x) (f y) (f z) (f w) i:=
  fun _ _ _ _=>by
    fin_cases i<;>(dsimp only[bmmMatX9];exact g (by simp only[o,e,u,s];simp))
 match t with
|⟨0,_⟩=>exact J a|⟨1,_⟩=>exact J b|⟨2,_⟩=>exact J c
|⟨3,_⟩=>exact H b c|⟨4,_⟩=>exact H c a|⟨5,_⟩=>exact H a b
|⟨6,_⟩=>exact G a b c|⟨7,_⟩=>exact l a b|⟨8,_⟩=>exact l a c
|⟨9,_⟩=>exact l b a|⟨10,_⟩=>exact l b c|⟨11,_⟩=>exact l c a
|⟨12,_⟩=>exact l c b|⟨13,_⟩=>exact k a b c|⟨14,_⟩=>exact k a c b
|⟨15,_⟩=>exact k b a c|⟨16,_⟩=>exact k b c a|⟨17,_⟩=>exact k c a b
|⟨18,_⟩=>exact k c b a|⟨19,_⟩=>exact E a b c|⟨20,_⟩=>exact E b c a
|⟨21,_⟩=>exact E c a b|⟨22,_⟩=>exact F a b c j
|⟨23,_⟩=>exact (F a b c (-j-1)).trans (by rw[xn,xL,vN];rfl)
|⟨_+24,h⟩=>exact absurd h (by omega)
open CubicHeckeAlgebra (s) in
open CubicHeckeAlgebra (baseChange) in
private lemma Qd {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
 (a b c : Rˣ) (j : R) (hj : j ^ 2 + j + 1 = 0) (d : (f j) ^ 2 + f j + 1 = 0)
 (t : Fin 24) (x : VS R 4 a b c) : zh (map f a) (map f b) (map f c) (f j) d t
 (baseChange f x)=f.mapMatrix (zh a b c j hj t x):=by
 let e:VS R 4 a b c →+* Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) S:=
   (zh (map f a) (map f b) (map f c) (f j) d t).toRingHom.comp
     (baseChange f)
 let g:VS R 4 a b c →+* Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) S:=
   f.mapMatrix.comp (zh a b c j hj t).toRingHom
 have hs:∀ i:Fin 3,e (s R 4 a b c i)=
     g (s R 4 a b c i):=fun i=>by
   simpa only[e,g,XH,CubicHeckeAlgebra.Zm,v2,v3,zh,CubicHeckeAlgebra.y2,Units.coe_map,
     MonoidHom.coe_coe] using (Qc f a b c j t i).symm
 have k:∀ i:Fin 3,e (sInv R 4 a b c i)=
     g (sInv R 4 a b c i):=fun i=>by
   calc e (sInv R 4 a b c i)
       =e (sInv R 4 a b c i)*
           (e (s R 4 a b c i)*g (sInv R 4 a b c i)):=by
         rw[hs i,←xl,CubicHeckeAlgebra.Ze,vN,xp]
     _=g (sInv R 4 a b c i):=by
         rw[←QT,←xl,CubicHeckeAlgebra.Zs,vN,xq]
 let M:Submodule R (VS R 4 a b c):=
   { carrier:={z|e z=g z}
     add_mem':=fun ha hb=>by change e _=g _;rw[xm,xm,ha,hb]
     zero_mem':=by change e 0=g 0;rw[vO,vO]
     smul_mem':=fun r {z} hz=>by
       change e _=g _;simp only[e,g,XH,CubicHeckeAlgebra.baseChange_smul,v2,v3,V8]
       have he:e z=g z:=hz;ext p q
       change f r*(zh _ _ _ _ d t (baseChange f z) p q)=f (r*zh a b c j hj t z p q)
       rw[xl];exact xw (f r* ·) (xx (xx he p) q)}
 have h:M=⊤:=yI M (by change e 1=g 1;simp)
   (fun i y hy=>by change e _=g _;rw[xl,xl,hs i,hy])
   (fun i y hy=>by change e _=g _;rw[xl,xl,k i,hy])
 exact (SetLike.ext_iff.mp h x).mpr trivial
private lemma qj {D K : Type*} [CommRing D] [CommRing K] (ι : D →+* K) {j : D}
 (h : j ^ 2 + j + 1 = 0) : (ι j) ^ 2 + ι j + 1 = 0 := by
 simpa only[xm,xo,vN,vO] using xw ι h
private def w8 (p : ℕ) (x : ℤ) : ℕ := (x % p + p).toNat % p
private lemma w9 {p : ℕ} [NeZero p] {x : ℤ} {y : ZMod p} (h : (x : ZMod p) = y) :
 w8 p x = y.val := by
 have hn:0≤x % p+p:=by linarith[Int.emod_nonneg x (Nat.cast_ne_zero.mpr (NeZero.ne p))]
 refine (ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p)))).symm.trans
  (xw ZMod.val ?_)
 rw[vP,←Int.cast_natCast,Int.toNat_of_nonneg hn,Int.cast_add,Int.cast_natCast,
  ZMod.natCast_self,Xd,ZMod.intCast_mod,h]
private def w7 (t : Fin 24) (g : Fin 3) : List (List ℕ) :=
 let M:=bmmGen24 (1:ℤ) 2 3 13 t g
 zu (bmmDim24 t) fun r c=>w8 61 (M r c)
private lemma w6 (t : Fin 24) (g : Fin 3) :
 w7 t g=zu (bmmDim24 t) fun r c=>(bmmGen24 (1:ZMod 61) 2 3 13 t g r c).val:=by
 have hM:=Qc (vM (ZMod 61)) 1 2 3 13 t g
 refine xw (zu _) (funext fun r=>funext fun c=>?_)
 exact w9 (by simpa using xx (xx hM r) c)
private def YT (t : Fin 24) : Bool :=
 let d:=bmmDim24 t;let f:=w7 t 0;let s1:=w7 t 1;let s2:=w7 t 2
 let b:=ZS t f s2;let a:=zt t;let e:=b.getD a.1.1 []
 let i:=b.map fun r=>r.getD a.2.1 0;let h:=e.getD a.2.1 0
 let k:Fin 3->List (List ℕ):= ![f,s1,s2]
 let j:Fin 3->List (List ℕ):= ![v0 d f,v0 d s1,v0 d s2]
 let lt:=ofFn fun m:Fin d=>(zM t m).foldr (fun g u=>wZ 61 (k g) u) i
 let l:=ofFn fun n:Fin d=>(zQ t n).foldl (fun u g=>wZ 61 (j g) u) e
 !Nat.beq (h % 61) 0 &&
  YR (fun row ci=>YR (fun x rk=>Nat.beq (x*h % 61) (ci*rk % 61)) row e) b i &&
  Y3 0 (yV 61 d (v0 d lt) (zu d fun r c=>YJ (Ye t) r c)) &&
  Y3 0 (yV 61 d (zu d fun r c=>YJ (Ya t) r c) l)
private def YP : Fin 4 → List (Fin 3) := ![[0],[0,0],[0,1,2],[2,1,0,0,1,2]]
private def ZZ : Fin 24 → Fin 4 → ZMod 61 :=
 ![![1,1,1,1],![2,4,8,3],![3,9,27,58],![5,13,0,56],![4,10,0,7],![3,5,0,45],![6,14,55,47],
  ![4,6,2,12],![5,11,3,14],![5,9,4,1],![7,17,12,10],![7,19,9,11],![8,22,18,26],![10,20,0,59],
  ![11,25,0,22],![11,23,0,35],![13,31,0,38],![13,33,0,31],![14,36,0,26],![14,30,0,42],
  ![16,36,0,28],![18,46,0,8],![18,42,23,22],![18,42,44,58]]
private lemma Qj (t : Fin 24) (k : Fin 4) :
 (za (bmmGen24 (1:ZMod 61) 2 3 13 t) (YP k)).trace=ZZ t k:=by
 have h:(qi 24 fun t=>
     let d:=bmmDim24 t;let o:=w7 t 0;let s1:=w7 t 1;let s2:=w7 t 2
     let b:=yV 61 d o (yV 61 d s1 s2);let l:=yV 61 d s2 (yV 61 d s1 o)
     Nat.beq ((yC d fun i=>YJ o i i) % 61) (ZZ t 0).val &&
      Nat.beq (yz 0 o (v0 d o) % 61) (ZZ t 1).val &&
      Nat.beq ((yC d fun i=>YJ b i i) % 61) (ZZ t 2).val &&
      Nat.beq (yz 0 l (v0 d b) % 61) (ZZ t 3).val)=true:=rfl
 have ht:=YU.mp h t;simp only[w6,Bool.and_eq_true,Nat.beq_eq] at ht;rcases ht with ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩
 have e:∀{t1 t2:List (List ℕ)}
     {A B:Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) (ZMod 61)},
     (∃ X,t1=zu (bmmDim24 t) X∧∀ u v,((X u v:ℕ):ZMod 61)=A u v) →
     (∃ Y,t2=zu (bmmDim24 t) Y∧∀ u v,((Y u v:ℕ):ZMod 61)=B u v) →
     ∃ Z,yV 61 (bmmDim24 t) t1 t2=zu (bmmDim24 t) Z∧
      ∀ u v,((Z u v:ℕ):ZMod 61)=(A*B) u v:=by
   rintro _ _ A B ⟨X,rfl,hX⟩ ⟨Y,rfl,hY⟩
   exact⟨_,ZE X Y,fun u v=>by
     rw[Yz,←Zz];simp only[yM,hX,hY]⟩
 have a:∀ g,∃ X,(zu (bmmDim24 t) fun r c=>
     (bmmGen24 (1:ZMod 61) 2 3 13 t g r c).val)=zu (bmmDim24 t) X∧
     ∀ u v,((X u v:ℕ):ZMod 61)=bmmGen24 (1:ZMod 61) 2 3 13 t g u v:=
   fun g=>⟨_,rfl,fun u v=>XU _⟩
 have j:∀{tb:List (List ℕ)} {A:Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) (ZMod 61)}
     {z:ZMod 61},(∃ X,tb=zu (bmmDim24 t) X∧∀ u v,((X u v:ℕ):ZMod 61)=A u v) →
     (yC (bmmDim24 t) fun i=>YJ tb i i) % 61=z.val->A.trace=z:=by
   rintro _ A z ⟨X,rfl,hX⟩ hz
   simpa only[vP,XU,Zl,Nat.cast_sum,Qg,hX,Matrix.trace,
     Matrix.diag_apply] using xw (fun n:ℕ=>(n:ZMod 61)) hz
 have f:∀{t1 t2:List (List ℕ)}
     {A B:Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) (ZMod 61)} {z:ZMod 61},
     (∃ X,t1=zu (bmmDim24 t) X∧∀ u v,((X u v:ℕ):ZMod 61)=A u v) →
     (∃ Y,t2=zu (bmmDim24 t) Y∧∀ u v,((Y u v:ℕ):ZMod 61)=B u v) →
     yz 0 t1 (v0 (bmmDim24 t) t2) % 61=z.val->(A*B).trace=z:=by
   rintro _ _ A B z ⟨X,rfl,hX⟩ ⟨Y,rfl,hY⟩ hz;rw[yZ] at hz
   change yz 0 (ofFn fun i=>ofFn (X i))
     (ofFn fun i=>ofFn fun m=>Y m i) % 61=z.val at hz
   rw[Yl,Nat.zero_add] at hz
   simpa only[vP,XU,Zl,Nat.cast_sum,Nat.cast_mul,hX,hY,
     Matrix.trace,Matrix.diag_apply,vY] using
     xw (fun n:ℕ=>(n:ZMod 61)) hz
 fin_cases k
 exacts [by simpa[YP,za] using j (a 0) h0,
   by simpa[YP,za] using f (a 0) (a 0) h1,
   by simpa[YP,za] using j (e (a 0) (e (a 1) (a 2))) h2,
   by simpa[YP,za,XV] using
     f (e (a 2) (e (a 1) (a 0))) (e (a 0) (e (a 1) (a 2))) h3]
private lemma QM : ∀ s t : Fin 24, s ≠ t → bmmDim24 s = bmmDim24 t → ∃ k : Fin 4,ZZ s k≠ZZ t k := by
 have h:(qi 24 fun s=>qi 24 fun t=>decide (s=t∨bmmDim24 s≠bmmDim24 t∨
  ZZ s 0≠ZZ t 0∨ZZ s 1≠ZZ t 1∨
  ZZ s 2≠ZZ t 2∨ZZ s 3≠ZZ t 3))=true:=by decide
 simp only[YU,decide_eq_true_eq] at h;intro s t hs hd;rcases h s t with rfl|h'|h0|h1|h2|h3
 · exact absurd rfl hs
 · exact absurd hd h'
 · exact⟨0,h0⟩
 · exact⟨1,h1⟩
 · exact⟨2,h2⟩
 · exact⟨3,h3⟩
private lemma Qa : qi 21 (fun i => YT ⟨i.1, by omega⟩) = true := rfl
private lemma Q8 : YT 21 = true := rfl
private lemma Q4 : YT 22 = true := rfl
private lemma Q9 : YT 23 = true := rfl
private lemma Qm : qi 24 YT = true := YU.mpr fun t => by
 by_cases h:t.1 < 21;· exact YU.mp Qa ⟨t.1,h⟩
 have:=t.2;interval_cases hv:t.1;exacts[(XZ hv:t=21)▸Q8,(XZ hv:t=22)▸Q4,(XZ hv:t=23)▸Q9]
private lemma Qn : (∀ t : Fin 24,let P := Zn t
 let rc:=zt t;let s:=bmmGen24 (1:ZMod 61) 2 3 13 t
 P rc.1 rc.2≠0∧ (∀ i k,P i k*P rc.1 rc.2=P i rc.2*P rc.1 k)∧
 Matrix.of (fun i m=>(za s (zM t m)*P) i rc.2)*zb 61 (Ye t)=1∧
 zb 61 (Ya t)*Matrix.of (fun n k=>(P*za s (zQ t n)) rc.1 k)=1)∧
 (∀ s t:Fin 24,s≠t->bmmDim24 s=bmmDim24 t →
 ∃ w:List (Fin 3),w.length≤6∧ (za (bmmGen24 (1:ZMod 61) 2 3 13 s) w).trace≠
 (za (bmmGen24 (1:ZMod 61) 2 3 13 t) w).trace):=by
 refine⟨fun t=> ?_,fun s t hst hd=> ?_⟩
 · have ht:=YU.mp Qm t
   simp only[YT,w6,Bool.and_eq_true] at ht;rcases ht with ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
   obtain⟨P,hP,hPc⟩:=QN t;rw[hP] at h1 h2 h3 h4;let d:=bmmDim24 t;let rc:=zt t
   let s:=bmmGen24 (1:ZMod 61) 2 3 13 t;have a:(zu d P).getD rc.1.1 []=ofFn (P rc.1):=ZF _ [] rc.1
   have h:(zu d P).map (fun r=>r.getD rc.2.1 0)=ofFn (fun i=>P i rc.2):=by
     simp only[zu,List.map_ofFn];exact xw ofFn (funext fun _=>ZF _ 0 rc.2)
   have j:∀ g:Fin 3,(![zu d fun r c=>(s 0 r c).val,zu d fun r c=>(s 1 r c).val,
      zu d fun r c=>(s 2 r c).val]:
      Fin 3->List (List ℕ)) g=zu d fun r c=>(s g r c).val:=
     fun g=>by fin_cases g<;>rfl
   have hst:∀ g:Fin 3,(![v0 d (zu d fun r c=>(s 0 r c).val),
      v0 d (zu d fun r c=>(s 1 r c).val),v0 d (zu d fun r c=>(s 2 r c).val)]:
      Fin 3->List (List ℕ)) g=zu d fun r c=>(s g c r).val:=
     fun g=>by fin_cases g<;>exact yZ _
   refine⟨?_,fun i k=> ?_,vJ fun i k=> ?_,vJ fun i k=> ?_⟩
   · rw[a,ZF] at h1
     intro h0;refine (Bool.eq_not_self _).mp (h1.symm.trans (xw (!·) (Nat.beq_eq.mpr ?_)))
     have hc:((P rc.1 rc.2 % 61:ℕ):ZMod 61)=0:=by rw[vP,hPc,h0]
     exact (ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))).symm.trans (xw ZMod.val hc)
   · rw[a,h,ZF] at h2
     have e:=(yW _ (fun u:Fin d=>ofFn (P u))
      (fun u:Fin d=>P u rc.2)).mp h2 i
     have hk:=Nat.eq_of_beq_eq_true ((yW _ (P i) (P rc.1)).mp e k)
     simpa only[vP,Nat.cast_mul,hPc] using
      xw (fun n:ℕ=>(n:ZMod 61)) hk
   · rw[h] at h3
     have x:∀ w:List (Fin 3),∃ f:Fin d→ℕ,
       w.foldr (fun g u=>wZ 61 (![zu d fun r c=>(s 0 r c).val,zu d fun r c=>(s 1 r c).val,
        zu d fun r c=>(s 2 r c).val] g) u)
        (ofFn fun u=>P u rc.2)=ofFn f∧
       ∀ u,((f u:ℕ):ZMod 61)=(za s w*Zn t) u rc.2:=fun w=>by
      induction w with
   |nil=>exact⟨_,rfl,fun u=>by simpa[za] using hPc u rc.2⟩
   |cons g gs ih=>
       obtain⟨f,hf,hfc⟩:=ih;refine⟨_,by rw[List.foldr_cons,hf,j,YH],fun u=> ?_⟩
       rw[za,XV,vY,vP,Zl,Nat.cast_sum]
       exact sum_congr rfl fun b _=>by
        rw[Nat.cast_mul,XU,hfc]
     choose fl hfl hflc using fun m:Fin d=>x (zM t m)
     have p:(ofFn fun m:Fin d=>(zM t m).foldr _ _)=zu d fl:=xw ofFn (funext hfl)
     rw[p,yZ,ZE,yq] at h3;have hc:=xw (fun n:ℕ=>(n:ZMod 61)) (h3 i k)
     simp only[Yz,yM,Zl,hflc,show ∀ u v,((YJ (Ye t) u v:ℕ):ZMod 61)=zb 61 (Ye t) u v from
      fun _ _=>rfl,Nat.zero_add,Fin.val_inj,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at hc
     simpa only[vY,V2,X6] using hc
   · rw[a] at h4
     have l:∀(w:List (Fin 3)) (u:Fin d→ℕ) (M:Matrix (Fin d) (Fin d) (ZMod 61)),
       (∀ q,((u q:ℕ):ZMod 61)=M rc.1 q)->∃ f:Fin d→ℕ,
       w.foldl (fun v g=>wZ 61 (![v0 d (zu d fun r c=>(s 0 r c).val),
        v0 d (zu d fun r c=>(s 1 r c).val),
        v0 d (zu d fun r c=>(s 2 r c).val)] g) v) (ofFn u)=ofFn f∧
       ∀ q,((f q:ℕ):ZMod 61)=(M*za s w) rc.1 q:=fun w=>by
      induction w with
   |nil=>exact fun u M hu=>⟨u,rfl,fun q=>by simpa[za] using hu q⟩
   |cons g gs ih=>
       intro u M hu;rw[List.foldl_cons,hst,YH,za,←XV]
       refine ih _ (M*s g) fun q=> ?_
       rw[vP,Zl,Nat.cast_sum,vY]
       exact sum_congr rfl fun b _=>by
        rw[Nat.cast_mul,Xa,hu,XU]
     choose fr f' hfrc using fun n:Fin d=>
      l (zQ t n) (P rc.1) (Zn t) (fun q=>hPc rc.1 q)
     have o:(ofFn fun n:Fin d=>(zQ t n).foldl _ _)=zu d fr:=xw ofFn (funext f')
     rw[o,ZE,yq] at h4;have hc:=xw (fun n:ℕ=>(n:ZMod 61)) (h4 i k)
     simp only[Yz,yM,Zl,hfrc,show ∀ u v,((YJ (Ya t) u v:ℕ):ZMod 61)=zb 61 (Ya t) u v from
      fun _ _=>rfl,Nat.zero_add,Fin.val_inj,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at hc
     simpa only[vY,V2,X6] using hc
 · obtain⟨k,hk⟩:=QM s t hst hd
   refine⟨YP k,by fin_cases k<;>decide,?_⟩
   rwa[Qj,Qj]
/-- The invertible units `1, 2, 3, 33` in `ZMod 61` (`33 = 6³ mod 61`). -/
def u61_1 : (ZMod 61)ˣ := 1
/-- Invertible parameter `a = 2` in `(ZMod 61)ˣ` for the modular anchor. -/
def u61_2 : (ZMod 61)ˣ := ⟨2, 31, rfl, rfl⟩
/-- Invertible parameter `b = 3` in `(ZMod 61)ˣ` for the modular anchor. -/
def u61_3 : (ZMod 61)ˣ := ⟨3, 41, rfl, rfl⟩
/-- Invertible framing `w = (2 · 3 · 1)³ = 33` in `(ZMod 61)ˣ`. -/
def u61_w : (ZMod 61)ˣ := ⟨33, 37, rfl, rfl⟩
private lemma q6 : VO u61_1 u61_2 u61_3 u61_w (46 : ZMod 61) (29 : ZMod 61) := by
 refine⟨by decide,?_,?_⟩ <;>
   simp only[u61_1,u61_2,u61_3,u61_w,canonicalMu,cubicPoly,sym1,sym2]<;>decide
private lemma Qq : (13 : ZMod 61) ^ 2 + 13 + 1 = 0 := by decide
private def qZ (p s1 s2 pi a : ℕ) (S T : List (List ℕ)) : List (List ℕ) :=
 let b:=yV p 12 S S
 zu 12 fun i k=>
  (pi*(YJ b i k+(p-s1)*YJ S i k+(if Nat.beq i.1 k.1 then s2 else 0)+(p-a)*YJ T i k)) % p
private lemma YK {p : ℕ} [NeZero p] (a b c w : (ZMod p)ˣ) (mu : ZMod p)
 (S T : Matrix (Fin 12) (Fin 12) (ZMod p)) :
 ∃ X,qZ p (sym1 (a:ZMod p) b c).val (sym2 (a:ZMod p) b c).val
 ((a*b*c)⁻¹:(ZMod p)ˣ).1.val (mu*(w⁻¹:(ZMod p)ˣ).1).val
 (zu 12 fun r q=>(S r q).val) (zu 12 fun r q=>(T r q).val)=zu 12 X∧
 ∀ i k,((X i k:ℕ):ZMod p)=qJ a b c w mu S T i k:=by
 refine⟨_,rfl,fun i k=> ?_⟩
 have hp:((p:ℕ):ZMod p)=0:=ZMod.natCast_self p
 have d:∀ x:ZMod p,((p-x.val:ℕ):ZMod p)= -x:=fun x=>by
  rw[Nat.cast_sub (le_of_lt (ZMod.val_lt x)),hp,XU,zero_sub]
 simp only[ZE,Qg,qJ,vP,Nat.cast_mul,Nat.cast_add,Yz,d,XU,yp,X2,X3,xJ,QX]
 have e:yM (fun r q=>S r q) (fun r q=>S r q) i k=(S*S) i k:=by
  simp[yM,Zl,vY]
 rw[e]
 by_cases h:i=k;· subst h;simp[QU];ring1
 · rw[Bool.eq_false_iff.mpr fun e=>h (XZ (Nat.beq_eq.mp e))];simp[h,QU];ring1
private def qP (p : ℕ) (a b c w : (ZMod p)ˣ) (mu d : ZMod p) (e : (ZMod p)ˣ) : List (List ℕ):=
 let un:=a.1.val+b.1.val+c.1.val;let pi:=((a*b*c)⁻¹:(ZMod p)ˣ).1.val
 let vn:=a.1.val*b.1.val+a.1.val*c.1.val+b.1.val*c.1.val;let s:=mu.val*(w⁻¹:(ZMod p)ˣ).1.val % p
 let u:ℤ:=un;let v:ℤ:=vn;let pq:ℤ:=(a*b*c:(ZMod p)ˣ).1.val;let ev:ℤ:=e.1.val;let dv:ℤ:=d.val
 let pz:ℤ:=pi;let p4:ℤ:=((pi^4 % p:ℕ):ℤ)
 let Q1:=yj u v pq ev;let Q0:=Z6 u v pq ev;let U0:=Yi u v pq ev dv;let U1:=Yw u v pq ev dv
 let l:=zu 12 fun r q=>w8 p (pz*Q1 r q)
 let h:=zu 12 fun r q=>w8 p (pz*Q0 (w12Flip r) (w12Flip q))
 let t:=ofFn fun i:Fin 12=>w8 p (p4*U0 i);let t1:=ofFn fun i:Fin 12=>w8 p (p4*U1 i)
 let n:=zu 12 fun r q=>if Nat.beq q.1 8 then t1.getD r.1 0 else 0
 let m:=zu 12 fun r q=>if Nat.beq q.1 11 then t.getD (w12Flip r).1 0 else 0
 let o:=qZ p (un % p) (vn % p) pi s l n;let f:=qZ p (un % p) (vn % p) pi s h m
 let u:=wZ p l t;let k:=wZ p o t;let j:=wZ p f u;let g:=wZ p n t
 v0 12 [t,u,k,wZ p h u,j,wZ p h k,wZ p f k,wZ p l j,g,wZ p h g,wZ p f g,wZ p m g]
private lemma QK {p : ℕ} [NeZero p] {a b c w : (ZMod p)ˣ} {mu d : ZMod p}
 (hSC : VO a b c w mu d) (e : (ZMod p)ˣ)
 (f : ((e : ZMod p) - a) * (e - b) * (e - c) = 0) (i j : Fin 12) :
 ((YJ (qP p a b c w mu d e) i j:ℕ):ZMod p)=zj hSC e f i j:=by
 rw[ym hSC e f,qP,yD];dsimp only[Matrix.of_apply,v0,YJ];rw[ZF _ [] i]
 have k:∀{mt:List (List ℕ)} {vt:List ℕ}
    {MM MN:Matrix (Fin 12) (Fin 12) (ZMod p)},
    (∃ X,mt=zu 12 X∧∀ u v,((X u v:ℕ):ZMod p)=MM u v) →
    (∃ y,vt=ofFn y∧∀ u,((y u:ℕ):ZMod p)=MN u 0) →
    ∃ z,wZ p mt vt=ofFn z∧∀ u,((z u:ℕ):ZMod p)=yn MM MN u 0:=by
   rintro _ _ MM MN ⟨X,rfl,hX⟩ ⟨y,rfl,hy⟩;refine⟨_,YH X y,fun u=> ?_⟩;rw[vP,Zl,Nat.cast_sum,yp,vY]
   exact sum_congr rfl fun m _=>by rw[Nat.cast_mul,hX,hy]
 have h:∀{vt:List ℕ} {MN:Matrix (Fin 12) (Fin 12) (ZMod p)},
    (∃ y,vt=ofFn y∧∀ u,((y u:ℕ):ZMod p)=MN u 0) →
    ((vt.getD i.1 0:ℕ):ZMod p)=MN i 0:=by
   rintro _ _ ⟨y,rfl,hy⟩;rw[ZF];exact hy i
 obtain⟨_,_,p_,q_,u_,v_⟩:=QQ hSC e f;let φ:=vM (ZMod p)
 have cN (z:ZMod p):φ z.val=z:=by simp[φ]
 let un:=a.1.val+b.1.val+c.1.val;let vn:=a.1.val*b.1.val+a.1.val*c.1.val+b.1.val*c.1.val
 let s1:=sym1 (a:ZMod p) b c;let s2:=sym2 (a:ZMod p) b c
 have hu:φ un=s1:=by simp[φ,un,s1,sym1]
 have hv:φ vn=s2:=by simp[φ,vn,s2,sym2];ring1
 have me (k:Fin 12) (r:ℤ) (q:Fin 12):φ (e12 k r q)=e12 k (φ r) q:=by simp[e12,apply_ite φ]
 let pv:=((a*b*c)⁻¹:(ZMod p)ˣ).1;let pq:=(a*b*c:(ZMod p)ˣ).1.val
 have hp4:φ ↑(pv.val^4 % p)=pv^4:=by simp[φ]
 have e4 {x y:ZMod p} (hy:((a*b*c:(ZMod p)ˣ):ZMod p)^4*y=x):pv^4*x=y:=by
  rw[←hy,←QT,←mul_pow,Units.inv_mul,one_pow,xq]
 have wm (x1 x2:ℤ) {y:ZMod p} (h:φ x1*φ x2=y):w8 p (x1*x2)=y.val:=w9 (by rw[Int.cast_mul];exact h)
 let S:=matW12_s a b c w mu e;let T:=matW12_t a b c w mu d e
 have e1 (r q):=wm pv.val (yj un vn pq e.1.val r q) (y:=S 1 r q) (by
  rw[cN,show φ _=yj s1 s2 ↑(a*b*c) ↑e r q from by
   revert r;apply yg;all_goals simp only[yj,Fin.isValue,xQ,xm,xn,xl,xo,xL,me,pq,hu,hv,cN],
   ←q_,X2,QX,←QT,Units.inv_mul,xq];rfl)
 have e2 (r q):=wm pv.val (Z6 un vn pq e.1.val (w12Flip r) (w12Flip q))
  (y:=S 2 r q) (by
  change _=matW12_s0 a b c w mu e (w12Flip r) (w12Flip q);generalize w12Flip r=r',w12Flip q=q'
  rw[cN,show φ _=Z6 s1 s2 ↑(a*b*c) ↑e r' q' from by
   revert r';apply yg;all_goals simp only[Z6,Fin.isValue,xQ,xm,xn,xl,xo,xL,me,pq,hu,hv,cN],
   ←p_,X2,QX,←QT,Units.inv_mul,xq])
 let V0:=vecW12_t0 a b c w mu d e;let V1:=vecW12_t1 a b c w mu d e
 have e0 (r):=wm ↑(pv.val^4 % p) (Yi un vn pq e.1.val d.val r) (y:=V0 r) (by
  rw[hp4];exact e4 ((xx u_ r).trans (by symm;revert r;apply yg;all_goals
   simp only[Yi,Matrix.cons_val,Fin.isValue,xm,xn,xl,xo,xL,vO,pq,hu,hv,cN,s1,s2])))
 have et (r):=wm ↑(pv.val^4 % p) (Yw un vn pq e.1.val d.val r) (y:=V1 r) (by
  rw[hp4];exact e4 ((xx v_ r).trans (by symm;revert r;apply yg;all_goals
   simp only[Yw,Matrix.cons_val,Fin.isValue,xm,xn,xl,xo,vO,pq,hu,hv,cN,s1,s2])))
 have nm (x:ℕ) (y:ZMod p) (hy:φ x=y):x % p=y.val:=by
  rw[←ZMod.val_natCast];exact xw ZMod.val ((Int.cast_natCast x).symm.trans hy)
 dsimp only[un,vn,pq,pv] at e1 e2 e0 et hu hv
 simp only[e1,e2,e0,et,ZF,nm _ _ hu,nm _ _ hv,(ZMod.val_mul mu _).symm]
 simp only[show ∀ r (q:Fin 12),(if q.1.beq 8=true then (V1 r).val else 0)=
   (matW12_t a b c w mu d e 1 r q).val from fun r q=>by
   revert q;apply yg;all_goals simp[V1,matW12_t,matW12_t1,e12],
  show ∀ r (q:Fin 12),(if q.1.beq 11=true then (V0 (w12Flip r)).val else 0)=
   (matW12_t a b c w mu d e 2 r q).val from fun r q=>by
   revert q;apply yg;all_goals simp[V0,matW12_t,matW12_t2,matW12_t0,w12Flip,e12]]
 have mt (M:Matrix (Fin 12) (Fin 12) (ZMod p)):
  ∃ X,(zu 12 fun r q=>(M r q).val)=zu 12 X∧∀ u v,((X u v:ℕ):ZMod p)=M u v:=⟨_,rfl,fun _ _=>XU _⟩
 have s:=mt (S 1);have x:=mt (S 2);have t:=mt (T 1);have E:=mt (T 2)
 have o:=YK a b c w mu (S 1) (T 1);have n:=YK a b c w mu (S 2) (T 2)
 have g:∃ y,(ofFn fun u:Fin 12=>(V0 u).val)=ofFn y∧
  ∀ u,((y u:ℕ):ZMod p)=matW12_t a b c w mu d e 0 u 0:=⟨_,rfl,fun _=>XU _⟩
 have F (M:Matrix (Fin 12) (Fin 12) (ZMod p)):yn 1 M=M:=by rw[yp,Matrix.one_mul]
 have l (A B C:Matrix (Fin 12) (Fin 12) (ZMod p)):yn A (yn B C)=yn (yn A B) C:=by simp only[yp,XV]
 dsimp only[ZB,List.map]
 fin_cases j<;>simp only[Fin.isValue,List.getD_cons_zero,List.getD_cons_succ]
 exacts [(h g).trans (by symm;exact xx (xx (F _) i) 0),h (k s g),h
   (k o g),(h (k x (k s g))).trans (by rw[l];rfl),(h (k n (k s g))).trans (by rw[l];rfl),
   (h (k x (k o g))).trans (by rw[l];rfl),(h (k n (k o g))).trans (by rw[l];rfl),
   (h (k s (k n (k s g)))).trans (by rw[l,l];rfl),h (k t g),(h (k x (k t g))).trans (by rw[l];rfl),
   (h (k n (k t g))).trans (by rw[l];rfl),(h (k E (k t g))).trans (by rw[l];rfl)]
private def Qh (p r : ℕ) (a b c w : (ZMod p)ˣ) (mu d : ZMod p) (f : (ZMod p)ˣ)
 (e : Fin r → Fin 12) (B : List (List ℕ)) : Bool :=
 let g:=qP p a b c w mu d f
 Y3 0 (yV p r (zu r fun u v=>YJ g (e u) (e v)) (zu r fun u v=>YJ B u v))
private lemma YY {p r : ℕ} [NeZero p] {a b c w : (ZMod p)ˣ} {mu e : ZMod p}
 (hSC : VO a b c w mu e) (d : (ZMod p)ˣ)
 (f : ((d : ZMod p) - a) * ((d : ZMod p) - b) * ((d : ZMod p) - c) = 0)
 (g : Fin r → Fin 12) (B : List (List ℕ)) (h : Qh p r a b c w mu e d g B = true) :
 (zj hSC d f).submatrix g g*zb p B=1:=by
 dsimp only[Qh] at h;rw[ZE,yq] at h;ext i k;have hc:=xw (fun n:ℕ=>(n:ZMod p)) (h i k)
 simp only[Yz,QK hSC d f,show ∀ u v,((YJ B u v:ℕ):ZMod p)=zb p B u v from fun _ _=>rfl,
  yM,Zl,Nat.zero_add,Fin.val_inj] at hc
 simpa only[vY,xD,X6,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hc
private lemma Qy : zj q6 u61_1 (zd _ _ _)*zb 61 (Y8 0)=1∧ zj q6 u61_2 (zk _ _ _)*zb 61 (Y8 1)=1∧
 zj q6 u61_3 (zc _ _ _)*zb 61 (Y8 2)=1∧ ye q6*YE=1:=by
 refine⟨YY _ _ _ id _ rfl,YY _ _ _ id _ rfl,YY _ _ _ id _ rfl,?_⟩
 rw[zw q6];exact Qi rfl
private lemma QG {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
 {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) (j : VO (map f a) (map f b) (map f c)
 (map f w) (f mu) (f d)) (e : Rˣ) (h : ((e : R) - a) * ((e : R) - b) * ((e : R) - c) = 0)
 (g : (((map f.toMonoidHom e : Sˣ) : S) - ((map f.toMonoidHom a : Sˣ) : S)) *
 (((map f.toMonoidHom e : Sˣ) : S) - ((map f.toMonoidHom b : Sˣ) : S)) *
 (((map f.toMonoidHom e : Sˣ) : S) - ((map f.toMonoidHom c : Sˣ) : S)) = 0)
 (x : VH R 4 a b c w mu d) : ze j (map f e) g (baseChange f x)=
 f.mapMatrix (ze hSC e h x):=by
 let l:VH R 4 a b c w mu d →+* Matrix (Fin 12) (Fin 12) S:=
   (ze j (map f e) g).toRingHom.comp (baseChange f)
 let m:VH R 4 a b c w mu d →+* Matrix (Fin 12) (Fin 12) S:=f.mapMatrix.comp (ze hSC e h).toRingHom
 have n:∀ r:R,l (aM R _ r)=m (aM R _ r):=fun r=>by
   simp only[l,m,XH,baseChange_algebraMap,v2,v3,Va]
   ext p q;simp only[QU,XR,XW,X2,X6,QX];split_ifs<;>simp
 have he:∀(k:Fin 12) (r:R) (q:Fin 12),f (e12 k r q)=e12 k (f r) q:=fun k r q=>by
   simp only[e12];split_ifs<;>simp
 have F:f (((a*b*c)⁻¹:Rˣ):R)=
     ((((map f a*map f b*map f c)⁻¹:Sˣ):S)):=by
   rw[←xl,←xl];rfl
 have t:matW12_s0 (map f a) (map f b) (map f c) (map f w) (f mu)
     (map f e)=f.mapMatrix (matW12_s0 a b c w mu e):=vJ fun p q=>by
   symm;rw[XR,XW]
   revert p;apply yg;all_goals simp only[matW12_s0,sym1,sym2,xQ,he,Fin.isValue,
     xm,xl,xL,vN,xR,F,Units.coe_map,Units.coe_map_inv];first|done|rfl
 have E:matW12_s1 (map f a) (map f b) (map f c) (map f w) (f mu)
     (map f e)=f.mapMatrix (matW12_s1 a b c w mu e):=vJ fun p q=>by
   symm;rw[XR,XW]
   revert p;apply yg;all_goals simp only[matW12_s1,sym1,sym2,xQ,he,Fin.isValue,
     xm,xl,xL,vN,xR,Units.coe_map,Units.coe_map_inv];first|done|rfl
 have s:matW12_t0 (map f a) (map f b) (map f c) (map f w) (f mu)
     (f d) (map f e)=f.mapMatrix (matW12_t0 a b c w mu d e):=
   vJ fun p q=>by
     symm;rw[XR,XW];dsimp only[matW12_t0];rw[he];congr 1
     revert p;apply yg;all_goals simp only[vecW12_t0,sym1,sym2,Matrix.cons_val,Fin.isValue,
     xm,xl,xo,xL,vN,vO,xR,F,Units.coe_map,Units.coe_map_inv];first|done|rfl
 have u:matW12_t1 (map f a) (map f b) (map f c) (map f w) (f mu)
     (f d) (map f e)=f.mapMatrix (matW12_t1 a b c w mu d e):=
   vJ fun p q=>by
     symm;rw[XR,XW];dsimp only[matW12_t1];rw[he];congr 1
     revert p;apply yg;all_goals simp only[vecW12_t1,sym1,sym2,Matrix.cons_val,Fin.isValue,
     xm,xl,xo,xL,vN,vO,xR,F,Units.coe_map,Units.coe_map_inv];first|done|rfl
 have hs:∀ i:Fin 3,l (σ R 4 a b c w mu d i)=
     m (σ R 4 a b c w mu d i):=fun i=>by
   simp only[l,m,XH,Z5,v2,v3,ze,zF]
   fin_cases i
   · exact t
   · exact E
   · ext p q;exact xx (xx t (w12Flip p)) (w12Flip q)
 have ht:∀ i:Fin 3,l (τ R 4 a b c w mu d i)=
     m (τ R 4 a b c w mu d i):=fun i=>by
   simp only[l,m,XH,zV,v2,v3,ze,zp]
   fin_cases i
   · exact s
   · exact u
   · ext p q;exact xx (xx s (w12Flip p)) (w12Flip q)
 have v:∀ i:Fin 3,l (σInv R 4 a b c w mu d i)=
     m (σInv R 4 a b c w mu d i):=fun i=>by
   calc l (σInv R 4 a b c w mu d i)
       =l (σInv R 4 a b c w mu d i)*
           (l (σ R 4 a b c w mu d i)*m (σInv R 4 a b c w mu d i)):=by
         rw[hs i,←xl,zl,vN,xp]
     _=m (σInv R 4 a b c w mu d i):=by
         rw[←QT,←xl,zn,vN,xq]
 obtain⟨l0,hl⟩:∃ u,u=l:=⟨_,rfl⟩;obtain⟨m0,hm⟩:∃ u,u=m:=⟨_,rfl⟩;rw[←hl,←hm] at hs v ht n
 change l x=m x;rw[←hl,←hm]
 let M:Submodule R (VH R 4 a b c w mu d):=
  { carrier:={z|l0 z=m0 z}
    add_mem':=fun ha hb=>by change l0 _=m0 _;rw[xm,xm,ha,hb]
    zero_mem':=by change l0 0=m0 0;rw[vO,vO]
    smul_mem':=fun r {z} hz=>by change l0 _=m0 _;rw[XO,xl,xl,n,hz]}
 exact (SetLike.ext_iff.mp (zI M (by change l0 1=m0 1;rw[vN,vN])
  (fun i _ hy=>by change l0 _=m0 _;rw[xl,xl,hs i,hy])
  (fun i _ hy=>by change l0 _=m0 _;rw[xl,xl,v i,hy])
  (fun i _ hy=>by change l0 _=m0 _;rw[xl,xl,ht i,hy])) x).mpr trivial
private lemma Yj {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
 {a b c w : Rˣ} {mu e : R} (hSC : VO a b c w mu e) (h : VO (map f a) (map f b) (map f c)
 (map f w) (f mu) (f e)) (d : Rˣ) (i : ((d : R) - a) * ((d : R) - b) * ((d : R) - c) = 0)
 (g : (((map f.toMonoidHom d : Sˣ) : S) - ((map f.toMonoidHom a : Sˣ) : S)) *
 (((map f.toMonoidHom d : Sˣ) : S) - ((map f.toMonoidHom b : Sˣ) : S)) *
 (((map f.toMonoidHom d : Sˣ) : S) - ((map f.toMonoidHom c : Sˣ) : S)) = 0) :
 f.mapMatrix (zj hSC d i)=zj h (map f d) g:=by
 ext k q;simp only[zj,XR,XW,V2]
 have hbc:=xx (xx (QG f hSC h d i g
  (z7 (cellWord12 R a b c w mu e q)*τ R 4 a b c w mu e 0)) k) 0
 simp only[XR,XW] at hbc;rw[←hbc];refine xw (fun z=>ze h (map f d) g z k 0) ?_
 simp only[xl,ZW,zV];refine xw (fun z=>z7 z*_) ?_
 fin_cases q<;>simp only[cellWord12,vN,xl,Z5,zR,zV]
private lemma qz {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
 {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) (e : VO (map f a) (map f b) (map f c)
 (map f w) (f mu) (f d)) : f.mapMatrix (ye hSC)=ye e:=by
 have g:f (((a*b*c)⁻¹:Rˣ):R)=
   ((((map f a*map f b*map f c)⁻¹:Sˣ):S)):=by
  rw[←xl,←xl];rfl
 refine vJ fun k q=> ?_
 rw[XR,XW,zw hSC,zw e]
 fin_cases k<;>fin_cases q<;>simp[sym1,sym2,Units.coe_map_inv]
private lemma qh (t : Fin 24) : 0 < bmmDim24 t := by fin_cases t <;> decide
private lemma qa (t : Fin 28) : 0 < wedDim28 t := by fin_cases t <;> decide
private lemma Yo (t : Fin 24) : bmmDim24 t ≠ 4 ∧ bmmDim24 t ≠ 12 := by
 fin_cases t<;>decide
open CubicHeckeAlgebra (baseChange) in
open Matrix (of) in
private lemma qr {D K : Type*} [CommRing D] [Field K] (f : D →+* ZMod 61)
 (ι : D →+* K) (hι : Injective ι) {aD bD cD : Dˣ} {jD : D}
 (hjD : jD ^ 2 + jD + 1 = 0) (ha : map f aD = u61_1)
 (hb : map f bD = u61_2) (hc : map f cD = u61_3) (hj : f jD = 13) :
 let aK:=map ι aD;let bK:=map ι bD;let cK:=map ι cD
 let d:=qj ι hjD
 (∀ s t:Fin 24,s≠t->bmmDim24 s=bmmDim24 t->∃ w:List (Fin 3),
 (zh aK bK cK (ι jD) d s (zq aK bK cK w)).trace≠ (zh aK bK cK (ι jD) d t (zq aK bK cK w)).trace)∧
 Surjective (yU aK bK cK (ι jD) d):=by
 intro aK bK cK d;obtain⟨hbmm61,htr61⟩:=Qn
 have b:f (aD:D)=1∧f (bD:D)=2∧f (cD:D)=3:=⟨xw Units.val ha,xw Units.val hb,xw Units.val hc⟩
 have c:∀(t:Fin 24) (w:List (Fin 3)),f.mapMatrix (zh aD bD cD jD hjD t (zq aD bD cD w))=
     za (bmmGen24 (1:ZMod 61) 2 3 13 t) w:=by
  intro t w
  have y:∀ g:Fin 3,f.mapMatrix (zh aD bD cD jD hjD t
     (CubicHeckeAlgebra.s D 4 aD bD cD g))=bmmGen24 (1:ZMod 61) 2 3 13 t g:=fun g=>by
   rw[zh,CubicHeckeAlgebra.y2,Qc,b.1,b.2.1,b.2.2,hj]
  induction w with
|nil=>ext p q;simp[zq,za,X6,apply_ite f]
|cons g gs ih=>simp only[zq,za,xl,y g,ih]
 have a:∀ t:Fin 24,f.mapMatrix (zh aD bD cD jD hjD t (ZJ aD bD cD t))=Zn t:=by
  intro t
  have hs:∀ g:Fin 3,f.mapMatrix (zh aD bD cD jD hjD t (CubicHeckeAlgebra.s D 4 aD bD cD g))=
       bmmGen24 (1:ZMod 61) 2 3 13 t g:=by
   intro g;simpa[zq,za] using c t [g]
  have v:∀(g:Fin 3) (r:Dˣ),f.mapMatrix (zh aD bD cD jD hjD t
       (CubicHeckeAlgebra.s D 4 aD bD cD g-aM D _ (r:D)))=
       bmmGen24 (1:ZMod 61) 2 3 13 t g-f (r:D)•1:=fun g r=>by
   rw[xn,xn,hs g];congr 1
   ext p q;simp[QU,X6,apply_ite f]
  have h1:f.mapMatrix (1:Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) D)=1:=by
   ext p q;simp[X6,apply_ite f]
  fin_cases t<;>simp only[ZJ,Zn,Fin.isValue,vN,xl,h1,v,b.1,b.2.1,b.2.2]
 have j:∀ t:Fin 24,Surjective (zh aK bK cK (ι jD) d t):=by
  intro t;obtain⟨hp0,hrk,hL,hR⟩:=hbmm61 t
  refine yh f ι hι (zh aD bD cD jD hjD t).toRingHom
   (zh aK bK cK (ι jD) d t) (baseChange ι)
   (fun x=>Qd ι aD bD cD jD hjD d t x)
   (ZJ aD bD cD t) (fun m=>zq aD bD cD (zM t m))
   (fun n=>zq aD bD cD (zQ t n))
   (zt t).1 (zt t).2 (zb 61 (Ye t)) (zb 61 (Ya t))
   ((isUnit_iff_ne_zero (G₀:=ZMod 61)).mpr (by
     have h:=xx (xx (a t) (zt t).1) (zt t).2;rw[XR,XW] at h
     simpa only[AlgHom.toRingHom_eq_coe,v3,h] using hp0))
   (fun i k=>by
     have h1:=xx (xx (a t) i) k
     have h2:=xx (xx (a t) (zt t).1) (zt t).2
     have E:=xx (xx (a t) i) (zt t).2
     have z:=xx (xx (a t) (zt t).1) k;simp only[XR,XW,v2,v3] at h1 h2 E z ⊢
     rw[h1,h2,E,z];exact hrk i k)
   (by suffices (of fun i m=>f ((zh aD bD cD jD hjD t).toRingHom
           (zq aD bD cD (zM t m)*ZJ aD bD cD t) i (zt t).2))=
           of fun i m=>(za (bmmGen24 (1:ZMod 61) 2 3 13 t)
             (zM t m)*Zn t) i (zt t).2 by rw[this];exact hL
       ext i m;have h:=xx (xx (f.mapMatrix.map_mul
         (zh aD bD cD jD hjD t (zq aD bD cD (zM t m)))
         (zh aD bD cD jD hjD t (ZJ aD bD cD t))) i) (zt t).2
       rw[c,a,XR,XW] at h;
        simpa[xl] using h)
   (by suffices (of fun n k=>f ((zh aD bD cD jD hjD t).toRingHom
           (ZJ aD bD cD t*zq aD bD cD (zQ t n)) (zt t).1 k))=
           of fun n k=>(Zn t*za (bmmGen24 (1:ZMod 61) 2 3 13 t)
             (zQ t n)) (zt t).1 k by rw[this];exact hR
       ext n k;have h:=xx (xx (f.mapMatrix.map_mul
         (zh aD bD cD jD hjD t (ZJ aD bD cD t))
         (zh aD bD cD jD hjD t (zq aD bD cD (zQ t n)))) (zt t).1) k
       rw[c,a,XR,XW] at h;
        simpa[xl] using h)
 have e:∀ s t:Fin 24,s≠t->bmmDim24 s=bmmDim24 t →
   ∃ w:List (Fin 3),(zh aK bK cK (ι jD) d s (zq aK bK cK w)).trace≠
       (zh aK bK cK (ι jD) d t (zq aK bK cK w)).trace:=by
  intro s t hst hds;obtain⟨w,_,n_⟩:=htr61 s t hst hds
  refine⟨w,fun heq=>n_ ?_⟩
  have hbc:∀ r:Fin 24,(zh aK bK cK (ι jD) d r (zq aK bK cK w)).trace=
       ι (zh aD bD cD jD hjD r (zq aD bD cD w)).trace:=fun r=>by
   have hw':∀ u,baseChange ι (zq aD bD cD u)=zq aK bK cK u:=
     fun u=>by induction u with
    |nil=>simp[zq]
    |cons g gs ih=>
         change baseChange ι (CubicHeckeAlgebra.s D 4 aD bD cD g*
           zq aD bD cD gs)=CubicHeckeAlgebra.s K 4 (map ι aD) (map ι bD)
           (map ι cD) g*zq aK bK cK gs
         rw[xl,ih,CubicHeckeAlgebra.Zm]
   rw[←hw' w,Qd ι aD bD cD jD hjD d r];simp[Matrix.trace]
  have F:(zh aD bD cD jD hjD s (zq aD bD cD w)).trace=
     (zh aD bD cD jD hjD t (zq aD bD cD w)).trace:=
   hι ((hbc s).symm.trans (heq.trans (hbc t)))
  have o:∀ r:Fin 24,f (zh aD bD cD jD hjD r (zq aD bD cD w)).trace=
       (za (bmmGen24 (1:ZMod 61) 2 3 13 r) w).trace:=fun r=>by
   rw[←c r w];simp[Matrix.trace]
  rw[←o s,←o t,F]
 have l:Surjective (yU aK bK cK (ι jD) d):=
  ZN qh (zh aK bK cK (ι jD) d)
   j fun s t hst hds=>by
     obtain⟨w,hw'⟩:=e s t hst hds;exact⟨zq aK bK cK w,VD hw'⟩
 exact⟨e,l⟩
private lemma ql {K : Type*} [Field K] {aK bK cK wK : Kˣ} {g b l : K}
 (a : VO aK bK cK wK g b) (j : l ^ 2 + l + 1 = 0) (z : Surjective (ze a aK (zd _ _ _)))
 (y : Surjective (ze a bK (zk _ _ _))) (r : Surjective (ze a cK (zc _ _ _))) (E : Surjective (Zx a))
 (c : ∀ k : Fin 24, Surjective (zh aK bK cK l j k))
 (f : ∀ s t : Fin 24, s ≠ t → bmmDim24 s = bmmDim24 t → ∃ w : List (Fin 3),
 (zh aK bK cK l j s (zq aK bK cK w)).trace ≠ (zh aK bK cK l j t (zq aK bK cK w)).trace)
 (q : (aK : K) ≠ bK) (p : (aK : K) ≠ cK) (hbc : (bK : K) ≠ cK) (o : b ≠ 0) :
 Surjective (yt a l j):=by
 have F:=Q7 K 4 aK bK cK wK g b
 have O {m n:ℕ} (e:Fin m ≃ Fin n) (M:Matrix (Fin m) (Fin m) K):
     (reindexAlgEquiv K K e M).trace=M.trace:=by
   simpa only[Matrix.trace,Matrix.diag_apply,Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,
     xD] using Equiv.sum_comp e.symm fun i=>M i i
 refine ZN qa (ZY a l j)
   (fun t=> ?_) (fun s t hst hds=> ?_)
 · by_cases h24:t.1 < 24
   · rcases t with ⟨k,hk⟩;dsimp only[ZY];rw[dif_pos h24]
     exact (reindexAlgEquiv K K _).surjective.comp ((c ⟨k,h24⟩).comp F)
   · have H:∀{d} (e:Fin 12 ≃ Fin d) {ρ:VH K 4 aK bK cK wK g b →ₐ[K]
         Matrix (Fin 12) (Fin 12) K},Surjective ρ →
         Surjective ((reindexAlgEquiv K K e).toAlgHom.comp ρ):=
       fun {_} e {_} h=>(reindexAlgEquiv K K e).surjective.comp h
     rcases (show t=24∨t=25∨t=26∨t=27 by omega) with rfl|rfl|rfl|rfl
     · dsimp only[ZY];rw[dif_neg (by decide),dif_pos (by decide),
         if_pos (show (24:Fin 28).1=(24:ℕ) from rfl)]
       exact H _ z
     · dsimp only[ZY];rw[dif_neg (by decide),dif_pos (by decide),if_neg (by decide),
         if_pos (show (25:Fin 28).1=(25:ℕ) from rfl)];exact H _ y
     · dsimp only[ZY];rw[dif_neg (by decide),dif_pos (by decide),if_neg (by decide),
         if_neg (by decide)];exact H _ r
     · dsimp only[ZY];rw[dif_neg (by decide),dif_neg (by decide)]
       exact (reindexAlgEquiv K K _).surjective.comp E
 · by_cases hs24:s.1 < 24
   · by_cases ht24:t.1 < 24
     · rcases s with ⟨ks,hks⟩;rcases t with ⟨kt,hkt⟩
       have hne':(⟨ks,hs24⟩:Fin 24)≠⟨kt,ht24⟩:=fun h=>hst (XZ (xw Fin.val h:ks=kt))
       have hd':bmmDim24 ⟨ks,hs24⟩=bmmDim24 ⟨kt,ht24⟩:=by
         simpa[wedDim28,hs24,ht24] using hds
       obtain⟨w,hw'⟩:=f ⟨ks,hs24⟩ ⟨kt,ht24⟩ hne' hd';obtain⟨x,hx⟩:=F (zq aK bK cK w);refine⟨x,VD ?_⟩
       dsimp only[ZY];rw[dif_pos hs24,dif_pos ht24]
       simp only[AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,O,hx];exact hw'
     · exfalso;rcases s with ⟨ks,hks⟩;have h1:=Yo ⟨ks,hs24⟩
       have h2:wedDim28 t=12∨wedDim28 t=4:=by
         rcases (show t=24∨t=25∨t=26∨t=27 by omega) with rfl|rfl|rfl|rfl<;>simp[wedDim28]
       have h3:wedDim28 ⟨ks,hks⟩=bmmDim24 ⟨ks,hs24⟩:=dif_pos hs24;omega
   · by_cases ht24:t.1 < 24
     · exfalso;rcases t with ⟨kt,hkt⟩;have h1:=Yo ⟨kt,ht24⟩
       have h2:wedDim28 s=12∨wedDim28 s=4:=by
         rcases (show s=24∨s=25∨s=26∨s=27 by omega) with rfl|rfl|rfl|rfl<;>simp[wedDim28]
       have h3:wedDim28 ⟨kt,hkt⟩=bmmDim24 ⟨kt,ht24⟩:=dif_pos ht24;omega
     · have J:∀(u v:Kˣ) hu hv,(u:K)≠v →
           ∃ x,ze a u hu x=0∧ze a v hv x≠0:=by
         intro u v hu hv huv;let G:=τ K 4 aK bK cK wK g b 0;let s2:=σ K 4 aK bK cK wK g b 2
         refine⟨G*s2*G-(u:K)•(G*G),?_,fun h0=> ?_⟩
         · rw[xn,V8,(ZP a u hu).1,sub_self]
         · have :=xx (xx h0 0) 0
           rw[xn,V8,(ZP a v hv).1,show G*G=b•G from yX 0,V8] at this
           simp only[X3,X2,xZ,QX,
             show ze a v hv G 0 0=b from (ZP a v hv).2,← QT,←sub_mul] at this
           exact huv (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right
             o)).resolve_right o)).symm
       have N:s=24∨s=25∨s=26:=by
         have :s=24∨s=25∨s=26∨s=27:=by omega
         rcases this with rfl|rfl|rfl|rfl
         · exact VC rfl
         · exact VD (VC rfl)
         · exact VD (VD rfl)
         · exfalso;have:t=24∨t=25∨t=26∨t=27:=by omega
           rcases this with rfl|rfl|rfl|rfl<;>simp[wedDim28] at hds hst
       have P:t=24∨t=25∨t=26:=by
         have :t=24∨t=25∨t=26∨t=27:=by omega
         rcases this with rfl|rfl|rfl|rfl
         · exact VC rfl
         · exact VD (VC rfl)
         · exact VD (VD rfl)
         · exfalso;rcases N with rfl|rfl|rfl<;>simp[wedDim28] at hds
       have L:∀{d1 d2:ℕ} (e1:Fin 12 ≃ Fin d1) (e2:Fin 12 ≃ Fin d2)
           (u v:Kˣ) hu hv,(u:K)≠v →
           ∃ x,(reindexAlgEquiv K K e1) (ze a u hu x)=0∧
             (reindexAlgEquiv K K e2) (ze a v hv x)≠0:=fun e1 e2 u v hu hv h=>
         let ⟨x,h1,h2⟩:=J u v hu hv h
         ⟨x,by rw[h1,vO],
           fun h0=>h2 ((reindexAlgEquiv K K e2).injective (h0.trans (vO _).symm))⟩
       rcases N with rfl|rfl|rfl<;>rcases P with rfl|rfl|rfl
       all_goals first|exact absurd rfl hst |
         (dsimp only[ZY];rw[dif_neg (by decide),dif_pos (by decide),
            dif_neg (by decide),dif_pos (by decide)]
          simp only[show (24:Fin 28).1=24 from rfl,show (25:Fin 28).1=25 from rfl,
            show (26:Fin 28).1=26 from rfl,Nat.reduceEqDiff,↓reduceIte,AlgHom.comp_apply,
            AlgEquiv.coe_toAlgHom]
          first
         |exact (L _ _ aK bK (zd _ _ _) (zk _ _ _) q).imp fun _=>VC
         |exact (L _ _ aK cK (zd _ _ _) (zc _ _ _) p).imp fun _=>VC
         |exact (L _ _ bK aK (zk _ _ _) (zd _ _ _) q.symm).imp fun _=>VC
         |exact (L _ _ bK cK (zk _ _ _) (zc _ _ _) hbc).imp fun _=>VC
         |exact (L _ _ cK aK (zc _ _ _) (zd _ _ _) p.symm).imp fun _=>VC
         |exact (L _ _ cK bK (zc _ _ _) (zk _ _ _) hbc.symm).imp fun _=>VC)
private lemma qm {D K : Type*} [CommRing D] [Field K] (f : D →+* ZMod 61)
 (ι : D →+* K) (hι : Injective ι) {d : ℕ} (GD : Matrix (Fin d) (Fin d) D)
 (GK : Matrix (Fin d) (Fin d) K) (G61 Inv61 : Matrix (Fin d) (Fin d) (ZMod 61))
 (c : ι.mapMatrix GD = GK) (b : f.mapMatrix GD = G61) (a : G61 * Inv61 = 1) : IsUnit GK.det:=by
 rw[←c,←RingHom.map_det,isUnit_iff_ne_zero];intro h0;have e:GD.det=0:=hι (h0.trans ι.map_zero.symm)
 have :=xw Matrix.det a;rw[det_mul,←b,←RingHom.map_det,e,vO,Xb,det_one] at this
 exact zero_ne_one this
private lemma q7 {D : Type*} [CommRing D] (f : D →+* ZMod 61)
 {aD bD cD wD : Dˣ} {mD dD : D} (sD : VO aD bD cD wD mD dD)
 (ha : map f aD = u61_1) (hb : map f bD = u61_2) (hc : map f cD = u61_3)
 (hw : map f wD = u61_w) (hmu : f mD = 46) (hd : f dD = 29)
 (d : Dˣ) (g : ((d : D) - aD) * (d - bD) * (d - cD) = 0)
 (a : (ZMod 61)ˣ) (c : ((a : ZMod 61) - u61_1) * (a - u61_2) * (a - u61_3) = 0)
 (hu : map f d = a) : f.mapMatrix (zj sD d g) = zj q6 a c := by
 have b:(((map f d:(ZMod 61)ˣ):ZMod 61)-(map f aD:(ZMod 61)ˣ))*
   ((map f d:(ZMod 61)ˣ)-(map f bD:(ZMod 61)ˣ))*
   ((map f d:(ZMod 61)ˣ)-(map f cD:(ZMod 61)ˣ))=0:=by rw[ha,hb,hc,hu];exact c
 have e:∀{a' b' c' w' u':(ZMod 61)ˣ} {m' d':ZMod 61}
   (hs:VO a' b' c' w' m' d') (hu':((u':ZMod 61)-a')*(u'-b')*(u'-c')=0),
   a'=u61_1->b'=u61_2->c'=u61_3->w'=u61_w->m'=46->d'=29->u'=a →
   zj hs u' hu'=zj q6 a c:=by
  rintro _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl;rfl
 exact (Yj f sD (sD.map f) d g b).trans (e (sD.map f) b ha hb hc hw hmu hd hu)
private lemma Yb {D K : Type*} [CommRing D] [Field K] (f : D →+* ZMod 61)
 (ι : D →+* K) (hι : Injective ι) {d : ℕ}
 {GD : Matrix (Fin d) (Fin d) D} {G61 Inv61 : Matrix (Fin d) (Fin d) (ZMod 61)}
 (b : f.mapMatrix GD = G61) (a : G61 * Inv61 = 1) : IsUnit (ι GD.det) :=
 isUnit_iff_ne_zero.mpr fun h0=>zero_ne_one (by
  have hm:=xw Matrix.det a
  rwa[det_mul,←b,←RingHom.map_det,hι (h0.trans ι.map_zero.symm),vO,Xb,det_one] at hm)
private lemma Y9 {D K : Type*} [CommRing D] [CommRing K] (ι : D →+* K)
 {aD bD cD wD : Dˣ} {mD dD : D} (sD : VO aD bD cD wD mD dD)
 {aK bK cK wK : Kˣ} {i b : K} (a : VO aK bK cK wK i b)
 (f : Dˣ) (h : ((f : D) - aD) * (f - bD) * (f - cD) = 0)
 (d : Kˣ) (c : ((d : K) - aK) * (d - bK) * (d - cK) = 0) (j : ι.mapMatrix (zj sD f h) = zj a d c)
 (hu : IsUnit (ι (zj sD f h).det)) : Surjective (ze a d c):=
 ZC a d c (by rwa[←j,←RingHom.map_det])
private lemma Yt {D K : Type*} [CommRing D] [Field K]
 (f : D →+* ZMod 61) (ι : D →+* K) (hι : Injective ι) {aD bD cD wD : Dˣ} {mD dD jD : D}
 (sD : VO aD bD cD wD mD dD) (hjD : jD ^ 2 + jD + 1 = 0)
 (ha : map f aD = u61_1) (hb : map f bD = u61_2) (hc : map f cD = u61_3)
 (hw : map f wD = u61_w) (hmu : f mD = 46) (hd : f dD = 29) (hj : f jD = 13) :
 let aK:=map ι aD;let bK:=map ι bD
 let cK:=map ι cD;let wK:=map ι wD
 let a:VO aK bK cK wK (ι mD) (ι dD):=sD.map ι
 let d:(ι jD)^2+ι jD+1=0:=
   ((xm ι (jD^2+jD) 1).trans (congrArg₂ (· + ·)
     ((xm ι (jD^2) jD).trans (xw (· +ι jD) (xo ι jD 2)))
     (vN ι))).symm.trans ((xw ι hjD).trans (vO ι))
 Bijective (yU aK bK cK (ι jD) d)∧Bijective (yt a (ι jD) d)∧
  finrank K (VS K 4 aK bK cK)=648∧finrank K (VH K 4 aK bK cK wK (ι mD) (ι dD))=1096:=by
 classical
 intro aK bK cK wK a d;obtain⟨hsep_bmm,hbmm_surj⟩:=qr f ι hι hjD ha hb hc hj
 obtain⟨hw1,hw2,hw3,hm0⟩:=Qy
 have s:=Y9 ι sD a aD (zd _ _ _) aK (zd _ _ _)
  (Yj ι sD a aD (zd _ _ _) (zd _ _ _))
  (Yb f ι hι (q7 f sD ha hb hc hw hmu hd aD (zd _ _ _) u61_1
   (zd _ _ _) ha) hw1)
 have r:=Y9 ι sD a bD (zk _ _ _) bK (zk _ _ _)
  (Yj ι sD a bD (zk _ _ _) (zk _ _ _))
  (Yb f ι hι (q7 f sD ha hb hc hw hmu hd bD (zk _ _ _) u61_2
   (zk _ _ _) hb) hw2)
 have q:=Y9 ι sD a cD (zc _ _ _) cK (zc _ _ _)
  (Yj ι sD a cD (zc _ _ _) (zc _ _ _))
  (Yb f ι hι (q7 f sD ha hb hc hw hmu hd cD (zc _ _ _) u61_3
   (zc _ _ _) hc) hw3)
 have w:=ZK a (qm f ι hι _ _ _ YE
  (qz ι sD a) ((qz f sD (sD.map f)).trans (by
   rw[zw (sD.map f),zw q6,ha,hb,hc,hw,hmu,hd])) hm0)
 have b:f (aD:D)=1∧f (bD:D)=2∧f (cD:D)=3:=⟨xw Units.val ha,xw Units.val hb,xw Units.val hc⟩
 have i:∀ k:Fin 24,Surjective (zh aK bK cK (ι jD) d k):=
  fun k M=>let ⟨x,hx⟩:=hbmm_surj (fun t=>if h:t=k then h▸M else 0)
   ⟨x,by
     have hk:zh aK bK cK (ι jD) d k x=if h:k=k then h▸M else 0:=xx hx k
     simpa only[↓reduceDIte] using hk⟩
 have ne (u v:Dˣ) (h:f (u:D)≠f (v:D)):((map ι u:Kˣ):K)≠((map ι v:Kˣ):K):=
  fun e=>h (xw f (hι e))
 have p:ι dD≠0:=fun e=>absurd
  (hd.symm.trans ((xw f (hι (e.trans ι.map_zero.symm))).trans f.map_zero)) (by decide)
 have g:=ql a d s r q w i hsep_bmm
  (ne aD bD (by rw[b.1,b.2.1];decide))
  (ne aD cD (by rw[b.1,b.2.2];decide))
  (ne bD cD (by rw[b.2.1,b.2.2];decide)) p
 have c:∀{U V:Type _} [AddCommGroup U] [Module K U] [Finite K U]
   [AddCommGroup V] [Module K V] [Finite K V] (L:U →ₗ[K] V) (N:ℕ),
   finrank K U≤N->finrank K V=N->Surjective L →
   Bijective L∧finrank K U=N:=by
  intro U V _ _ _ _ _ _ L N hle hV hsurj
  have z:finrank K (LinearMap.range L)=N:=by
   rw[range_eq_top.mpr hsurj,finrank_top,hV]
  have y:=finrank_range_add_finrank_ker L;have o:finrank K (LinearMap.ker L)=0
   :=by omega
  have E:finrank K U=N:=by omega
  exact⟨⟨ker_eq_bot.mp (finrank_eq_zero.mp o),hsurj⟩,E⟩
 have l:finrank K (∀ t:Fin 24,Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) K)=
   648:=by
  simp[Module.finrank_pi_fintype,Module.finrank_matrix,←sq,Yq]
 have j:finrank K (∀ t:Fin 28,Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) K)=
   1096:=by
  simp[Module.finrank_pi_fintype,Module.finrank_matrix,←sq,Ys]
 have :Finite K (VS K 4 aK bK cK):=
  Module.Finite.of_fg_top (fg_def.mpr
   ⟨_,Set.finite_range _,(cubicHecke_span_le_four K aK bK cK).2.2.2⟩)
 have m:finrank K (VS K 4 aK bK cK)≤648:=by
  obtain⟨_,_,_,h4⟩:=cubicHecke_span_le_four K aK bK cK;rw[←finrank_top,←h4]
  exact (finrank_span_le_card _).trans (by
    rw[Set.toFinset_range];exact Finset.card_image_le.trans (by simp))
 have :Finite K (VH K 4 aK bK cK wK (ι mD) (ι dD)):=
  quarticTangle4_module_finite K aK bK cK wK (ι mD) (ι dD)
 have n:Surjective (yU aK bK cK (ι jD) d).toLinearMap:=hbmm_surj
 obtain⟨hb1,hf1⟩:=c (yU aK bK cK (ι jD) d).toLinearMap 648
  m l n
 obtain⟨hb2,hf2⟩:=c (yt a (ι jD) d).toLinearMap 1096
  (Zp K aK bK cK wK (ι mD) (ι dD)) j g
 exact⟨hb1,hb2,hf1,hf2⟩
/-- Modular-to-field `24`-block and `28`-block split Wedderburn lifting criterion modulo `61`. -/
theorem wedderburn_of_mod61 {D K : Type*} [CommRing D] [Field K]
    (f : D →+* ZMod 61) (ι : D →+* K) (hι : Injective ι)
    {aD bD cD wD : Dˣ} {mD dD jD : D}
    (sD : IsSelfConsistent aD bD cD wD mD dD) (hjD : jD ^ 2 + jD + 1 = 0)
    (ha : Units.map f aD = u61_1) (hb : Units.map f bD = u61_2) (hc : Units.map f cD = u61_3)
    (hw : Units.map f wD = u61_w) (hmu : f mD = 46) (hd : f dD = 29) (hj : f jD = 13) :
    let aK := Units.map ι aD; let bK := Units.map ι bD
    let cK := Units.map ι cD; let wK := Units.map ι wD
    Bijective (bmmMap24 aK bK cK (ι jD)) ∧
      Bijective (wedderburnMap28 aK bK cK wK (ι mD) (ι dD) (ι jD)) ∧
      Nonempty (CubicHeckeAlgebra K 4 aK bK cK ≃ₐ[K]
        ∀ t : Fin 24, Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) K) ∧
      Nonempty (QuarticTangleAlgebra K 4 aK bK cK wK (ι mD) (ι dD) ≃ₐ[K]
        ∀ t : Fin 28, Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) K) ∧
      Module.finrank K (CubicHeckeAlgebra K 4 aK bK cK) = 648 ∧
      Module.finrank K (QuarticTangleAlgebra K 4 aK bK cK wK (ι mD) (ι dD)) = 1096 := by
 obtain⟨h1,h2,h3,h4⟩:=Yt f ι hι sD hjD ha hb hc hw hmu hd hj;have a:ι jD^2+ι jD+1=0:=qj ι hjD
 exact⟨(show (bmmMap24 _ _ _ (ι jD):_->_)=yU _ _ _ (ι jD) a from
   funext (qI _ _ _ (ι jD) a))▸h1,
  (show (wedderburnMap28 _ _ _ _ _ _ (ι jD):_->_)=yt (sD.map ι) (ι jD) a from
   funext (qG (sD.map ι) (ι jD) a))▸h2,
  ⟨uA _ h1⟩,⟨uA _ h2⟩,h3,h4⟩
/-- Split `28`-block Wedderburn-Artin decomposition of `T_4(𝔽_61)` at `(1, 2, 3), j = 13`. -/
theorem quarticTangle4_wedderburn28_F61 :
   Nonempty (QuarticTangleAlgebra (ZMod 61) 4 u61_1 u61_2 u61_3 u61_w 46 29 ≃ₐ[ZMod 61]
     ∀ t : Fin 28, Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) (ZMod 61)) ∧
   Module.finrank (ZMod 61) (QuarticTangleAlgebra (ZMod 61) 4 u61_1 u61_2 u61_3 u61_w 46 29) =
     1096 := by
 have a:Injective (RingHom.id (ZMod 61)):=fun _ _ h=>h
 obtain⟨_,hbij,_,f'⟩:=Yt (D:=ZMod 61) (K:=ZMod 61)
  (RingHom.id (ZMod 61)) (RingHom.id (ZMod 61))
  a q6 Qq (xS rfl) (xS rfl) (xS rfl)
  (xS rfl) rfl rfl rfl
 exact⟨⟨uA _ hbij⟩,f'⟩
private structure EisensteinInt where
 re:ℤ
 im:ℤ
private abbrev kb := @EisensteinInt
namespace EisensteinInt
private lemma mk_eq {u v : kb} (h1 : u.re = v.re) (h2 : u.im = v.im) : u = v := by
 cases u;cases v;cases h1;cases h2;rfl
private def yw (u v : kb) : EisensteinInt := ⟨u.re + v.re, u.im + v.im⟩
private def qH (u : kb) : EisensteinInt := ⟨-u.re, -u.im⟩
private def Qu (u v : kb) : EisensteinInt := ⟨u.re - v.re, u.im - v.im⟩
private def yx (u v : kb) : EisensteinInt :=
 ⟨u.re*v.re-u.im*v.im,u.re*v.im+u.im*v.re-u.im*v.im⟩
private def ya (n : ℤ) (u : kb) : EisensteinInt := ⟨n * u.re, n * u.im⟩
private lemma z9 : (∀ a b c,yw (yw a b) c=yw a (yw b c))∧(∀ a,yw ⟨0,0⟩ a=a)∧
 (∀ a,yw a ⟨0,0⟩=a)∧(∀ a b,yw a b=yw b a)∧ (∀ a,yw (qH a) a=⟨0,0⟩)∧(∀ a b,Qu a b=yw a (qH b))∧
 (∀ a,ya 0 a=⟨0,0⟩)∧(∀(n:ℕ) a,ya ↑(n+1) a=yw (ya ↑n a) a)∧
 (∀(n:ℕ) a,ya (Int.negSucc n) a=qH (ya ↑n.succ a))∧
 (∀ a b c,yx (yx a b) c=yx a (yx b c))∧(∀ a,yx ⟨1,0⟩ a=a)∧
 (∀ a,yx a ⟨1,0⟩=a)∧(∀ a,yx ⟨0,0⟩ a=⟨0,0⟩)∧(∀ a,yx a ⟨0,0⟩=⟨0,0⟩)∧
 (∀ a b c,yx a (yw b c)=yw (yx a b) (yx a c))∧ (∀ a b c,yx (yw a b) c=yw (yx a c) (yx b c))∧
 (∀ a b,yx a b=yx b a):=by
 refine⟨?_,?_,?_,?_,?_,?_,?_,by
  intros;refine mk_eq ?_ ?_<;>simp[ya,yw]<;>ring1,
   by intros;refine mk_eq ?_ ?_<;>simp[ya,qH,Int.negSucc_eq]<;>ring1,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>
   intros<;>refine mk_eq ?_ ?_<;>dsimp only[yw,qH,Qu,yx,ya]<;>ring1
private instance : CommRing kb := {
 zero:=⟨0,0⟩,one:=⟨1,0⟩,add:=yw,neg:=qH,sub:=Qu,mul:=yx,nsmul:=fun n=>ya n,zsmul:=ya,
 natCast:=fun n=>⟨n,0⟩,intCast:=fun n=>⟨n,0⟩,add_assoc:=z9.1,zero_add:=z9.2.1,add_zero:=z9.2.2.1,
 add_comm:=z9.2.2.2.1,neg_add_cancel:=z9.2.2.2.2.1,sub_eq_add_neg:=z9.2.2.2.2.2.1,
 nsmul_zero:=z9.2.2.2.2.2.2.1,nsmul_succ:=z9.2.2.2.2.2.2.2.1,zsmul_zero':=z9.2.2.2.2.2.2.1,
 zsmul_succ':=z9.2.2.2.2.2.2.2.1,zsmul_neg':=z9.2.2.2.2.2.2.2.2.1,natCast_zero:=rfl,
 natCast_succ:=fun _=>rfl,intCast_ofNat:=fun _=>rfl,intCast_negSucc:=fun _=>rfl,
 mul_assoc:=z9.2.2.2.2.2.2.2.2.2.1,one_mul:=z9.2.2.2.2.2.2.2.2.2.2.1,
 mul_one:=z9.2.2.2.2.2.2.2.2.2.2.2.1,zero_mul:=z9.2.2.2.2.2.2.2.2.2.2.2.2.1,
 mul_zero:=z9.2.2.2.2.2.2.2.2.2.2.2.2.2.1,left_distrib:=z9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
 right_distrib:=z9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,mul_comm:=z9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
private def omega : EisensteinInt := ⟨0, 1⟩
private lemma qq : omega ^ 2 + omega + 1 = 0 := EisensteinInt.mk_eq (by decide) (by decide)
private lemma YA : IsDomain EisensteinInt := by
 have :Nontrivial EisensteinInt:=⟨⟨0,1,fun h=>zero_ne_one (xw re h)⟩⟩
 have :NoZeroDivisors EisensteinInt:=⟨fun {u v} h=>by
  have a:u.re*v.re-u.im*v.im=0:=xw re h;have b:u.re*v.im+u.im*v.re-u.im*v.im=0:=xw im h
  have hn:(2*u.re-u.im)^2+3*u.im^2=0∨
      (2*v.re-v.im)^2+3*v.im^2=0:=mul_eq_zero.mp (by
    linear_combination 16*(u.re*v.re-u.im*v.im-(u.re*v.im+
     u.im*v.re-u.im*v.im))*a+16*(u.re*v.im+u.im*v.re-u.im*v.im)*b)
  rcases hn with hu|hv
  · left;have hi:u.im=0:=by nlinarith [sq_nonneg (2*u.re-u.im),sq_nonneg u.im]
    have h0:2*u.re=0:=eq_zero_of_pow_eq_zero (n:=2) (by rw[hi] at hu;linarith)
    exact mk_eq (show u.re=0 by omega) hi
  · right;have hi:v.im=0:=by nlinarith [sq_nonneg (2*v.re-v.im),sq_nonneg v.im]
    have h0:2*v.re=0:=eq_zero_of_pow_eq_zero (n:=2) (by rw[hi] at hv;linarith)
    exact mk_eq (show v.re=0 by omega) hi⟩
 exact NoZeroDivisors.to_isDomain _
private instance : IsDomain EisensteinInt := YA
private instance : CharZero EisensteinInt := ⟨fun _ _ h => Int.ofNat.inj (xw re h)⟩
private instance : DecidableEq EisensteinInt := fun x y => if hr:x.re=y.re then
 if hi:x.im=y.im then isTrue (mk_eq hr hi) else isFalse fun h=>hi (xw im h)
 else isFalse fun h=>hr (xw re h)
end EisensteinInt
private def qs : kb →+* ZMod 61 where
 toFun u:=(u.re:ZMod 61)+13*(u.im:ZMod 61)
 map_one':=by change ((1:ℤ):ZMod 61)+13*((0:ℤ):ZMod 61)=1;simp
 map_zero':=by change ((0:ℤ):ZMod 61)+13*((0:ℤ):ZMod 61)=0;simp
 map_add' u v:=by
  change ((u.re+v.re:ℤ):ZMod 61)+13*((u.im+v.im:ℤ):ZMod 61)=_;push_cast;ring1
 map_mul' u v:=by
   change ((u.re*v.re-u.im*v.im:ℤ):ZMod 61)+13*((u.re*v.im+u.im*v.re-u.im*v.im:ℤ):ZMod 61)=_
   push_cast;have a:(13:ZMod 61)*13= -13-1:=by decide
   linear_combination (u.im:ZMod 61)*(v.im:ZMod 61)*(-a)
/-- The Eisenstein integer ring `ℤ[ω] = ℤ[exp(2πi/3)]` as a subring of `ℂ`. -/
noncomputable abbrev EisensteinSubring : Subring ℂ :=
  (Algebra.adjoin ℤ ({Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)} : Set ℂ)).toSubring
private noncomputable abbrev kd := @EisensteinSubring
open Complex (I) in
private lemma Y7 : ∃ e : kb ≃+* kd, e EisensteinInt.omega=⟨exp (2*(Real.pi : ℂ)*I / 3),
 Algebra.subset_adjoin (Set.mem_singleton _)⟩:=by
 let ω:ℂ:=exp (2*(uE:ℂ)*I / 3)
 have w3:ω^3=1:=by
  rw[←Complex.exp_nat_mul];convert Complex.exp_two_pi_mul_I using 2;push_cast;ring1
 have a:ω.im≠0:=by
  have he:ω=exp (((2*uE / 3:ℝ):ℂ)*I):=by
    dsimp only[ω];congr 1;push_cast;ring1
  rw[he,Complex.exp_mul_I];simp only[Complex.add_im,Complex.cos_ofReal_im,
    Complex.mul_im,Complex.sin_ofReal_re,Complex.I_im,xp,Complex.sin_ofReal_im,
    Complex.I_re,Xc,Xd,Xe]
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]))
 have hω:ω^2+ω+1=0:=vu
  (show ω-1≠0 from sub_ne_zero.mpr fun h=>a (by simpa using congrArg Complex.im h))
  (by linear_combination w3)
 let g:kb →+* ℂ:=
  { toFun:=fun u=>(u.re:ℂ)+(u.im:ℂ)*ω
    map_one':=by change ((1:ℤ):ℂ)+((0:ℤ):ℂ)*ω=1;simp
    map_zero':=by change ((0:ℤ):ℂ)+((0:ℤ):ℂ)*ω=0;simp
    map_add':=fun u v=>by
      change ((u.re+v.re:ℤ):ℂ)+((u.im+v.im:ℤ):ℂ)*ω=_;push_cast;ring1
    map_mul':=fun u v=>by
      change ((u.re*v.re-u.im*v.im:ℤ):ℂ)+((u.re*v.im+u.im*v.re-u.im*v.im:ℤ):ℂ)*ω=_
      push_cast;linear_combination (u.im:ℂ)*(v.im:ℂ)*(-hω)}
 let f:kb →+* EisensteinSubring:=g.codRestrict kd fun u=>
  EisensteinSubring.add_mem (intCast_mem EisensteinSubring u.re)
    (EisensteinSubring.mul_mem (intCast_mem EisensteinSubring u.im)
      (Algebra.subset_adjoin (Set.mem_singleton ω)))
 have c:Injective f:=fun u v h=>by
  have hc:(u.re:ℂ)+(u.im:ℂ)*ω=(v.re:ℂ)+(v.im:ℂ)*ω:=xw Subtype.val h
  have hi:u.im=v.im:=Int.cast_injective (α:=ℝ) (mul_right_cancel₀ a
    (by simpa[Complex.add_im,Complex.mul_im] using xw Complex.im hc))
  exact EisensteinInt.mk_eq (Int.cast_injective (α:=ℂ)
    (add_right_cancel (by rwa[hi] at hc))) hi
 have b:Surjective f:=fun ⟨z,hz⟩=>by
  obtain⟨u,hu⟩:∃ u:kb,g u=z:=
    Algebra.adjoin_induction
      (fun _ hx=>⟨⟨0,1⟩,by rw[Set.mem_singleton_iff.mp hx];change ((0:ℤ):ℂ)+((1:ℤ):ℂ)*ω=ω;simp⟩)
      (fun n=>⟨⟨n,0⟩,by change ((n:ℤ):ℂ)+((0:ℤ):ℂ)*ω=_;simp⟩)
      (fun _ _ _ _ ⟨u,hu⟩ ⟨v,hv⟩=>⟨u+v,by rw[xm,hu,hv]⟩)
      (fun _ _ _ _ ⟨u,hu⟩ ⟨v,hv⟩=>⟨u*v,by rw[xl,hu,hv]⟩) hz
  exact⟨u,Subtype.ext hu⟩
 refine⟨RingEquiv.ofBijective f ⟨c,b⟩,Subtype.ext ?_⟩
 change ((0:ℤ):ℂ)+((1:ℤ):ℂ)*ω=ω;simp
/-- Cyclotomic field `ℚ(ω) = FractionRing ℤ[ω]` of characteristic zero. -/
abbrev CyclotomicQ3 := FractionRing EisensteinSubring
/-- Generic three-parameter polynomial ring `ℤ[ω][a, b, c]`. -/
abbrev GenericParamRing := MvPolynomial (Fin 3) EisensteinSubring
/-- Generic function field `ℚ(ω)(a, b, c)` over which `H_{4,3}` and `T_4` split completely. -/
abbrev GenericFuncField := FractionRing GenericParamRing
private abbrev kg := @GenericFuncField
/-- Generic parameter `a = X 0` in `ℚ(ω)(a, b, c)ˣ`. -/
noncomputable def genUnit (i : Fin 3) : GenericFuncFieldˣ :=
 Units.mk0 (algebraMap GenericParamRing GenericFuncField (MvPolynomial.X i))
  (fun h => MvPolynomial.X_ne_zero i
   ((IsFractionRing.to_map_eq_zero_iff (K := GenericFuncField)).mp h))
/-- Generic canonical loop parameter `δ_gen = P_0((abc)³) / μ_can(a, b, c) ∈ ℚ(ω)(a, b, c)`. -/
noncomputable def genDelta : GenericFuncField :=
 let a := (genUnit 0 : GenericFuncField); let b := (genUnit 1 : GenericFuncField)
 let c := (genUnit 2 : GenericFuncField)
 cubicPoly a b c ((a * b * c) ^ 3) * (canonicalMu a b c)⁻¹
private noncomputable def yH (e : kb ≃+* kd) : kd →+* ZMod 61:=qs.comp e.symm.toRingHom
private noncomputable def Z0 (e : kb ≃+* kd) :
 GenericParamRing →+* ZMod 61:=MvPolynomial.eval₂Hom (yH e) ![1,2,3]
open MvPolynomial (X) in
private lemma zm :
 let a:=genUnit 0;let b:=genUnit 1;let c:=genUnit 2
 VO a b c ((a*b*c)^3) (canonicalMu (a:kg) b c) genDelta:=by
 intro a b c
 have e:canonicalMu (a:kg) b c≠0:=by
  let d:GenericParamRing:=canonicalMu (X 0) (X 1) (X 2)
  have f:aM GenericParamRing kg d=
     canonicalMu (a:kg) b c:=by
    simp[d,canonicalMu,sym1,sym2,a,b,c,genUnit]
  rw[←f];intro h;have g:=(XX (K:=kg)).mp h;obtain⟨eI,_⟩:=Y7
  have :Z0 eI d=46:=by
    simp only[Z0,d,canonicalMu,sym1,sym2,xl,xn,xm,xo,xh];decide
  rw[g,vO] at this;exact absurd this (by decide)
 exact⟨rfl,rfl,by
  dsimp only[genDelta];rw[Xa,inv_mul_cancel_right₀ e,x6];
   rfl⟩
private lemma y8 {P K F : Type*} [CommRing P] [IsDomain P] [Field K] [Algebra P K]
 [IsFractionRing P K] [CommRing F] [Nontrivial F] (g : P →+* F) (S0 : P) (a : IsUnit (g S0)) :
 ∃(f:xC S0 →+* F) (ι:xC S0 →+* K),
 (∀ x,f (algebraMap P _ x)=g x)∧(∀ x,ι (algebraMap P _ x)=algebraMap P K x)∧ Injective ι∧
 (∀ x,x∣S0->IsUnit (algebraMap P (xC S0) x)):=by
 have b:IsUnit (aM P K S0):=isUnit_iff_ne_zero.mpr fun h=>
   a.ne_zero (by rw[(XX (K:=K)).mp h,vO])
 let ι:xC S0 →+* K:=Away.lift S0 b;have hι:∀ x,ι (aM P _ x)=aM P K x:=Away.lift_eq S0 b
 refine⟨Away.lift S0 a,ι,Away.lift_eq S0 a,hι,?_,?_⟩
 · rw[injective_iff_map_eq_zero];intro z hz
   obtain⟨⟨x,sv⟩,he⟩:=IsLocalization.surj (Submonoid.powers S0) z
   have hx:=xw ι he;rw[xl,hz,Xb,hι] at hx;have c:x=0:=(XX (K:=K)).mp hx.symm
   rw[c,vO] at he;exact (map_units (xC S0) sv).mul_left_eq_zero.mp he
 · rintro x ⟨y,hy⟩
   let d:=(map_units (xC S0)
    (⟨S0,1,pow_one S0⟩:Submonoid.powers S0)).unit
   exact IsUnit.of_mul_eq_one (aM P _ y*↑d⁻¹)
    (by rw[←QT,←xl,←hy];exact d.mul_inv)
private lemma q9 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b c x : R) :
 f (cubicPoly a b c x)=cubicPoly (f a) (f b) (f c) (f x):=by
 dsimp only[cubicPoly,sym1,sym2];simp
private lemma congrArg₄ {α β γ δ ε : Type*} (g : α → β → γ → δ → ε) {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂}
 (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂) :
 g a₁ b₁ c₁ d₁=g a₂ b₂ c₂ d₂:=by subst ha hb hc hd;rfl
/-- Over `GenericFuncField = ℚ(ω)(a, b, c)`, `H₄(a, b, c)` and
`T₄(a, b, c, (a b c)³, μ, δ)` split as 24-block and 28-block matrix products
of dimensions `648` and `1096`. -/
theorem quarticTangle4_wedderburn28_generic :
   let a := genUnit 0; let b := genUnit 1; let c := genUnit 2
   let w := (a * b * c) ^ 3; let mu := canonicalMu (a : GenericFuncField) b c
   Nonempty (CubicHeckeAlgebra GenericFuncField 4 a b c ≃ₐ[GenericFuncField]
       ∀ t : Fin 24, Matrix (Fin (bmmDim24 t)) (Fin (bmmDim24 t)) GenericFuncField) ∧
     Nonempty (QuarticTangleAlgebra GenericFuncField 4 a b c w mu genDelta ≃ₐ[GenericFuncField]
       ∀ t : Fin 28, Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) GenericFuncField) ∧
     IsSemisimpleRing (QuarticTangleAlgebra GenericFuncField 4 a b c w mu genDelta) ∧
     Module.finrank GenericFuncField (CubicHeckeAlgebra GenericFuncField 4 a b c) = 648 ∧
     Module.finrank GenericFuncField
       (QuarticTangleAlgebra GenericFuncField 4 a b c w mu genDelta) = 1096 := by
 intro a b c w mu;let h:GenericParamRing:=mX 0;let
   bP:GenericParamRing:=mX 1
 let g:GenericParamRing:=mX 2;let d:=canonicalMu h bP g;let S0:=h*bP*g*d
 obtain⟨eI,_⟩:=Y7
 have r:Z0 eI S0=32:=by
   simp only[Z0,S0,h,bP,g,d,canonicalMu,sym1,sym2,xl,xm,xn,xo,
      xh,vZ,cons_val_one,Fin.isValue];decide
 have v:IsUnit (Z0 eI S0):=(isUnit_iff_ne_zero (G₀:=ZMod 61)).mpr (by rw[r];decide)
 obtain⟨f,ι,hf,hι,hιi,dvdU⟩:=y8 (K:=kg) (Z0 eI) S0 v;let e:=aM GenericParamRing (xC S0)
 let aD:=(dvdU h ⟨bP*g*d,by simp[S0];ring1⟩).unit;let bD:=(dvdU bP ⟨h*g*d,by simp[S0];ring1⟩).unit
 let cD:=(dvdU g ⟨h*bP*d,by simp[S0];ring1⟩).unit;let p:=(dvdU d ⟨h*bP*g,by simp[S0];ring1⟩).unit
 let wD:=(aD*bD*cD)^3;let jD:=e (MvPolynomial.C (eI EisensteinInt.omega))
 let o:=cubicPoly (aD:xC S0) bD cD wD*↑p⁻¹
 have sD:VO aD bD cD wD (e d) o:=
   ⟨rfl,by simp[aD,bD,cD,d,canonicalMu,sym1,sym2,e],
     by dsimp only[o];rw[Xa,show e d=↑p from rfl,QT,p.inv_mul,xp]⟩
 have hjD:jD^2+jD+1=0:=by
   let s:kb →+* xC S0:=(e.comp MvPolynomial.C).comp eI.toRingHom
   have x:=xw s EisensteinInt.qq;simpa[s,jD] using x
 have k:f aD=1:=by change f (e h)=1;rw[hf];simp[Z0,h]
 have j:f bD=2:=by change f (e bP)=2;rw[hf];simp[Z0,bP]
 have i:f cD=3:=by change f (e g)=3;rw[hf];simp[Z0,g]
 have l:f wD=33:=by
   simp only[wD,x6,xR,xo,xl,k,j,i];decide
 have m:f (e d)=46:=by
   rw[hf];simp only[Z0,d,h,bP,g,canonicalMu,sym1,sym2,xl,xm,xn,
      xo,xh,vZ,cons_val_one,Fin.isValue];decide
 have q:f o=29:=vu (show (46:ZMod 61)≠0 by decide) (by
   have h1:=xw f sD.2.2;rw[xl,m,q9,k,j,i,l] at h1
   exact h1.trans (by decide))
 obtain⟨h1,h2,h4,h5⟩:=Yt f ι hιi sD hjD (xS k) (xS j)
   (xS i) (xS l) m q
   (by dsimp only[jD];rw[hf];simp[Z0,yH];rfl)
 have ha:map ι aD=a:=xS (hι h);have hb:map ι bD=b:=xS (hι bP);have hc:map ι cD=c:=xS (hι g)
 have hw:map ι wD=w:=by simp[wD,w,xo,xl,ha,hb,hc]
 have hm:ι (e d)=mu:=by
   simp only[d,mu,e,canonicalMu,sym1,sym2,xl,xn,xm,xo,hι];rfl
 have hd:ι o=genDelta:=vu
   (show mu≠0 by rw[← hm];exact (map ι.toMonoidHom p).ne_zero) (by
     have h1:=xw ι sD.2.2;rw[xl,hm,q9] at h1
     exact h1.trans ((congrArg₄ cubicPoly (xw Units.val ha) (xw Units.val hb)
       (xw Units.val hc) (xw Units.val hw)).trans zm.2.2.symm))
 rw[ha,hb,hc] at h1 h4
 have ⟨h2',h5'⟩:Bijective (yt zm (ι jD)
     (qj ι hjD))∧
     finrank kg
       (VH kg 4 a b c w mu genDelta)=1096:=by
   have u:∀{a' b' c' w':kgˣ} {m' d'} (hs:VO a' b' c' w' m' d')
       (hj':ι jD^2+ι jD+1=0),map ι aD=a'→map ι bD=b'→map ι cD=c' →
       map ι wD=w'→ι (e d)=m'→ι o=d' →
       Bijective (yt hs (ι jD) hj')∧
        finrank kg (VH _ 4 a' b' c' w' m' d')=1096:=by
     rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl;exact⟨h2,h5⟩
   exact u zm _ ha hb hc hw hm hd
 let n:=uA _ h2';exact⟨⟨uA _ h1⟩,⟨n⟩,yR n,h4,h5'⟩
private lemma QP {n : ℕ} (hn : (n : ℤ) ≠ 0) : (n : CyclotomicQ3) ≠ 0 :=
 Nat.cast_ne_zero.mpr fun h=>hn (by simp[h])
/-- Characteristic-zero 28-block split Wedderburn-Artin decomposition over `ℚ(ω)`. -/
theorem quarticTangle4_wedderburn28_Q_omega :
   let a : CyclotomicQ3ˣ := 1; let b : CyclotomicQ3ˣ := Units.mk0 2 two_ne_zero
   let c : CyclotomicQ3ˣ := Units.mk0 3 three_ne_zero; let w : CyclotomicQ3ˣ := (a * b * c) ^ 3
   let mu : CyclotomicQ3 := 77760; let delta : CyclotomicQ3 := 326671 * (2592 : CyclotomicQ3)⁻¹
   Nonempty (QuarticTangleAlgebra CyclotomicQ3 4 a b c w mu delta ≃ₐ[CyclotomicQ3]
       ∀ t : Fin 28, Matrix (Fin (wedDim28 t)) (Fin (wedDim28 t)) CyclotomicQ3) ∧
     IsSemisimpleRing (QuarticTangleAlgebra CyclotomicQ3 4 a b c w mu delta) ∧
     Module.finrank CyclotomicQ3 (QuarticTangleAlgebra CyclotomicQ3 4 a b c w mu delta) =
      1096 := by
 intro a b c w mu delta;obtain⟨eI,_⟩:=Y7;let S0:EisensteinSubring:=(77760:ℤ)
 have y:yH eI S0=46:=by simp only[S0,map_intCast];decide
 have E:IsUnit (yH eI S0):=(isUnit_iff_ne_zero (G₀:=ZMod 61)).mpr
   (by rw[y];decide)
 obtain⟨f,ι,hf,hι,hιi,dvdU⟩:=y8 (K:=CyclotomicQ3) (yH eI) S0 E;let d:=aM kd (xC S0)
 have mkU:∀ n m:ℤ,n*m=77760->IsUnit (d n):=
   fun n m h=>dvdU n ⟨m,by rw[←Int.cast_mul,h]⟩
 let aD:(xC S0)ˣ:=1;let bD:=(mkU 2 38880 (by decide)).unit
 let cD:=(mkU 3 25920 (by decide)).unit;let i:=(mkU 2592 30 (by decide)).unit
 let wD:=(aD*bD*cD)^3;let mD:=d (77760:ℤ);let r:=d (326671:ℤ)*↑i⁻¹;let e:ℤ →+* xC S0:=d.comp (vM kd)
 have p:(aD:xC S0)=e 1:=(vN e).symm;have o:(bD:xC
   S0)=e 2:=IsUnit.unit_spec _
 have l:(cD:xC S0)=e 3:=IsUnit.unit_spec _;have k:(i:xC S0)=e 2592:=IsUnit.unit_spec _
 have g:∀ n:ℤ,f (e n)=(n:ZMod 61):=fun n=>by
   change f (d (n:kd))=_;rw[hf,map_intCast]
 have hιz:∀ n:ℤ,ι (e n)=(n:CyclotomicQ3):=fun n=>by
   change ι (d (n:kd))=_;rw[hι,map_intCast]
 have sD:VO aD bD cD wD mD r:=⟨rfl,by
      rw[show mD=e 77760 from rfl,p,o,l];simp only[canonicalMu,sym1,sym2,←xl,←xm,←xn,←xo]
      exact xw e (by decide),i.isUnit.mul_right_cancel (by
     have F:mD*r*↑i=e (77760*326671):=by
       change e 77760*(e 326671*↑i⁻¹)*↑i=_;rw[QT,QT,i.inv_mul,xp,←xl]
     rw[F,show (wD:Localization.Away S0)=(aD*bD*cD)^3 from rfl,p,o,l,k,←xl,←
       xl,←xo,←q9,←xl]
     exact xw e (by decide))⟩
 let j:EisensteinSubring:=eI EisensteinInt.omega
 have hjD:d j^2+d j+1=0:=by
   have G:=xw (d.comp eI.toRingHom) EisensteinInt.qq;simpa[j] using G
 have x:f r=29:=mul_right_cancel₀ (show (2592:ZMod 61)≠0 by decide) (by
   have h1:=xw f (show r*↑i=e 326671 by
     change e 326671*↑i⁻¹*↑i=_;rw[QT,i.inv_mul,xp])
   rw[xl,k,g 2592,g 326671] at h1;exact h1.trans (by decide))
 obtain⟨_,h2,_,h5⟩:=Yt f ι hιi sD hjD
   (xS (by change f aD=1;rw[p,g];rfl))
   (xS (by change f bD=2;rw[o,g];rfl))
   (xS (by change f cD=3;rw[l,g];rfl))
   (xS (by change f (((aD:_)*bD*cD)^3)=33;rw[xo,xl,xl,p,o,l,g,g,g];decide))
   (by change f (e 77760)=46;rw[g];decide) x (by rw[hf];simp[j,yH];rfl)
 have ha:map ι aD=a:=xS (by simp[aD,a])
 have hb:map ι bD=b:=xS (by change ι bD=2;rw[o,hιz];norm_cast)
 have hc:map ι cD=c:=xS (by change ι cD=3;rw[l,hιz];norm_cast)
 have hw:map ι wD=w:=by simp[wD,w,xo,xl,ha,hb,hc]
 have hm:ι mD=mu:=by change ι (e 77760)=_;rw[hιz];norm_cast
 have hd:ι r=delta:=by
   have s:ι ↑i=(2592:CyclotomicQ3):=by rw[k,hιz];norm_cast
   have q:(2592:CyclotomicQ3)≠0:=by exact_mod_cast QP (n:=2592) (by decide)
   exact mul_right_cancel₀ q (by
     rw[←s,←xl,show r*↑i=e 326671 by
       change e 326671*↑i⁻¹*↑i=_;rw[QT,i.inv_mul,xp],hιz,
       s];dsimp only[delta];rw[QT,inv_mul_cancel₀ q,xp];norm_cast)
 have z:∀{a' b' c' w':CyclotomicQ3ˣ} {m' d'} (hs:VO a' b' c' w' m' d')
     (hj':ι (d j)^2+ι (d j)+1=0),map ι aD=a'→map ι bD=b'→map ι cD=c' →
     map ι wD=w'→ι mD=m'→ι r=d' →
     Bijective (yt hs _ hj')∧
       finrank CyclotomicQ3 (VH _ 4 a' b' c' w' m' d')=1096:=by
   rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl;exact⟨h2,h5⟩
 have hSC:VO a b c w mu delta:=by
   have v:∀{a' b' c' w':CyclotomicQ3ˣ} {m' d'},
       map ι aD=a'→map ι bD=b'→map ι cD=c' →
       map ι wD=w'→ι mD=m'→ι r=d'→VO a' b' c' w' m' d':=by
     rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
     exact⟨xS (by simp[sD.1,xo,xl]),
       by simp[sD.2.1,canonicalMu,sym1,sym2],by rw[←xl,sD.2.2,q9];rfl⟩
   exact v ha hb hc hw hm hd
 have hjK':=qj ι hjD;obtain⟨h2',h5'⟩:=z hSC hjK' ha hb hc hw hm hd
 let u:=uA (yt hSC _ hjK') h2';exact⟨⟨u⟩,yR u,h5'⟩
/-- Three-variable integer polynomial ring `ℤ[a, b, c]` and its canonical polynomials `p = abc`,
`q = p s_2 - s_1`, and `P_1 = p^8 - s_1 p^5 + s_2 p^2 - 1` (`P_0(p³) = p P_1`, `μ_can = p⁴ q`). -/
abbrev IntParamPoly := MvPolynomial (Fin 3) ℤ
private abbrev kk := @IntParamPoly
/-- Product `p = X 0 * X 1 * X 2 ∈ ℤ[a, b, c]`. -/
noncomputable def univProdP : IntParamPoly := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
private noncomputable abbrev kl := @univProdP
/-- Primitive irreducible factor `q = p s_2 - s_1` of `canonicalMu = p⁴ q` in `ℤ[a, b, c]`. -/
noncomputable def univFactorQ : IntParamPoly :=
 let a : IntParamPoly := MvPolynomial.X 0; let b : IntParamPoly := MvPolynomial.X 1
 let c : IntParamPoly := MvPolynomial.X 2
 univProdP * sym2 a b c - sym1 a b c
private noncomputable abbrev km := @univFactorQ
/-- Reduced loop numerator `P_1 = p^8 - s_1 p^5 + s_2 p^2 - 1` satisfying `P_0(p³) = p P_1`. -/
noncomputable def univLoopNum : IntParamPoly :=
 let a : IntParamPoly := MvPolynomial.X 0; let b : IntParamPoly := MvPolynomial.X 1
 let c : IntParamPoly := MvPolynomial.X 2
 univProdP ^ 8 - sym1 a b c * univProdP ^ 5 + sym2 a b c * univProdP ^ 2 - 1
open Polynomial (C) in
private lemma qU : Prime km∧ ¬(km∣univLoopNum)∧ ∀ i : Fin 3,¬(km∣mX i) := by
 let P2:=xM (Fin 2) ℤ;let e:=MvPolynomial.finSuccEquiv ℤ 2;let c:P2:=mX 0;let b:P2:=mX 1
 let s:Polynomial P2:=C (c*b*(c+b))*uB^2+C
  (c^2*b^2-1)*uB-C (c+b)
 have u7:e km=s:=by
  have hX:∀ i:Fin 3,e (mX i)=
      Fin.cases uB (fun k:Fin 2=>C (mX k)) i:=fun i=>by
    rw[show e (mX i)=_ from MvPolynomial.finSuccEquiv_apply ℤ 2 (mX i),xh]
  simp only[univFactorQ,univProdP,sym1,sym2,xn,xm,xl,hX 0,
    show (1:Fin 3)=Fin.succ (0:Fin 2) from rfl,show (2:Fin 3)=Fin.succ (1:Fin 2) from rfl,hX,
    Fin.cases_zero,Fin.cases_succ]
  simp only[s,c,b,xn,xm,xl,xo,vN];ring1
 have q:c*b*(c+b)≠0:=fun h0=>by
  have :=xw (MvPolynomial.eval (![1,1]:Fin 2→ℤ)) h0;simp[c,b] at this
 have m:∀ n,s.coeff n=(if n=2 then c*b*(c+b) else 0)+
    (if 1=n then c^2*b^2-1 else 0)-(if n=0 then c+b else 0):=fun n=>by
  simp only[s,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,mul_ite,xp,Xc]
 have Q:s.natDegree=2:=natDegree_eq_of_le_of_coeff_ne_zero
  (natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>by
    rw[m,if_neg (by omega),if_neg (by omega),if_neg (by omega)];simp)
  (by rw[m];simpa using q)
 have o:Irreducible s:=by
  refine⟨fun hu=>by have :=natDegree_eq_zero_of_isUnit hu;omega,?_⟩
  intro f g hfg
  have u6:f≠0:=fun h=>by
    rw[h,Xb] at hfg;exact absurd (hfg▸natDegree_zero) (by omega)
  have u5:g≠0:=fun h=>by
    rw[h,Xc] at hfg;exact absurd (hfg▸natDegree_zero) (by omega)
  have ul:f.natDegree+g.natDegree=2:=by
    rw[←natDegree_mul u6 u5,←hfg,Q]
  have a:∀ h:Polynomial P2,h.natDegree=0->h∣s->IsUnit h:=by
    intro h hd ⟨k,hk⟩;rw[Polynomial.eq_C_of_natDegree_eq_zero hd] at hk ⊢
    have uc:h.coeff 0≠0:=fun h0=>by
      rw[h0,vO,Xb] at hk;
       exact q (by simpa[m] using xw (·.coeff 2) hk)
    refine IsUnit.map C (Classical.byContradiction fun hnu=> ?_)
    obtain⟨π,hπi,hπc⟩:=WfDvdMonoid.exists_irreducible_factor hnu uc
    have hπ:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hπi
    have x:∀ n,π∣s.coeff n:=fun n=>dvd_trans hπc ⟨k.coeff n,by
      simpa[coeff_C_mul] using xw (·.coeff n) hk⟩
    have hB:π∣c^2*b^2-1:=by simpa[m] using x 1
    have hC:π∣c+b:=dvd_neg.mp (by simpa[m] using x 0)
    have l:Irreducible (c+b):=by
      let U:=MvPolynomial.finSuccEquiv ℤ 1
      have u8:U (c+b)=uB+C (mX 0):=by
        simp only[c,b,xm,show ∀ j:Fin 2,U (mX j)=_ from
         fun j=>(MvPolynomial.finSuccEquiv_apply ℤ 1 _).trans (xh _ _ _),
         show (1:Fin 2)=Fin.succ 0 from rfl,Fin.cases_zero,Fin.cases_succ]
      rw[←MulEquiv.irreducible_iff U.toRingEquiv.toMulEquiv,
        show U.toRingEquiv.toMulEquiv (c+b)=_ from u8]
      let p:(xM (Fin 1) ℤ)[X]:=uB+C (mX 0);have H:p.Monic:=Polynomial.monic_X_add_C _
      have J:p.natDegree=1:=Polynomial.natDegree_X_add_C _
      have u0 {w:(xM (Fin 1) ℤ)[X]} (hw:w.natDegree=0) (hdv:w∣p):IsUnit w:=by
        rw[Polynomial.eq_C_of_natDegree_eq_zero hw] at hdv ⊢
        refine Polynomial.isUnit_C.mpr (isUnit_of_dvd_one ?_)
        rcases hdv with ⟨r,hr⟩;have L:=xw Polynomial.leadingCoeff hr
        rw[H.leadingCoeff,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C] at L
        exact⟨r.leadingCoeff,L⟩
      refine⟨fun hu=>one_ne_zero (J.symm.trans (natDegree_eq_zero_of_isUnit hu)),fun u v h=>?_⟩
      have h0:u≠0∧v≠0:=mul_ne_zero_iff.mp (h▸H.ne_zero)
      have hd:u.natDegree+v.natDegree=1:=by
        rw[←Polynomial.natDegree_mul h0.1 h0.2,←h,J]
      exact (show u.natDegree=0∨v.natDegree=0 by omega).imp
        (fun h1=>u0 h1 ⟨v,h⟩) (fun h1=>u0 h1 ⟨u,h.trans (Xa u v)⟩)
    rcases dvd_trans (hπi.dvd_symm l hC) hB with ⟨t,ht⟩
    have :=xw (MvPolynomial.eval (![0,0]:Fin 2→ℤ)) ht;simp[c,b] at this
  rcases (by omega:f.natDegree=0∨g.natDegree=0∨(f.natDegree=1∧g.natDegree=1))
    with hf|hg|⟨hf1,hg1⟩
  · exact VC (a f hf ⟨g,hfg⟩)
  · exact VD (a g hg ⟨f,hfg.trans (Xa f g)⟩)
  · exfalso;let T:P2 →+* ℤ:=(MvPolynomial.eval (![2,2]:Fin 2→ℤ))
    let F:=f.map T;let G:=g.map T;have P:T c=2:=MvPolynomial.eval_X 0
    have O:T b=2:=MvPolynomial.eval_X 1
    have E:C (16:ℤ)*uB^2+
        C 15*uB-C 4=F*G:=by
      have :=xw (Polynomial.map T) hfg
      simp only[s,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_C,Polynomial.map_X,xn,xm,xl,xo,vN,P,O] at this
      norm_num at this;exact this
    have z:∀ n,(C (16:ℤ)*uB^2+C 15*uB -
        C 4).coeff n=(if n=2 then 16 else 0)+(if 1=n then 15 else 0) -
        (if n=0 then 4 else 0):=fun n=>by
      simp only[coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,mul_ite,xp,Xc]
    have ue:F.natDegree < 2:=Nat.lt_succ_of_le (hf1▸natDegree_map_le)
    have ud:G.natDegree < 2:=Nat.lt_succ_of_le (hg1▸natDegree_map_le)
    have uf:(16:ℤ)=F.coeff 1*G.coeff 1:=by
      have :=xw (fun p=>p.coeff 2) E
      rw[z 2,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
      simp only[sum_range_succ,Finset.sum_range_zero,↓reduceIte,Nat.reduceEqDiff,Nat.sub_zero,
        Nat.reduceSub,coeff_eq_zero_of_natDegree_lt ue,coeff_eq_zero_of_natDegree_lt ud] at this
      linarith
    have uj:(15:ℤ)=F.coeff 1*G.coeff 0+F.coeff 0*G.coeff 1:=by
      have :=xw (fun p=>p.coeff 1) E
      rw[z 1,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
      simp only[sum_range_succ,Finset.sum_range_zero,↓reduceIte,Nat.reduceEqDiff] at this;linarith
    have Y:(-4:ℤ)=F.coeff 0*G.coeff 0:=by
      have :=xw (fun p=>p.coeff 0) E
      rw[z 0,Polynomial.mul_coeff_zero] at this;norm_num at this;linarith
    let d:ℤ:=F.coeff 1*G.coeff 0-F.coeff 0*G.coeff 1
    have u9:d^2=481:=by
      have :d^2=(F.coeff 1*G.coeff 0+F.coeff 0*G.coeff 1)^2 -
         4*(F.coeff 1*G.coeff 1)*(F.coeff 0*G.coeff 0):=by dsimp only[d];ring1
      rw[this,←uj,←uf,←Y];norm_num
    have un:d.natAbs*d.natAbs=481:=by
      have h1:((d.natAbs*d.natAbs:ℕ):ℤ)=((481:ℕ):ℤ):=by
        rw[Nat.cast_mul,Int.natAbs_mul_self',←sq,u9];rfl
      exact Nat.cast_injective h1
    by_cases h22:d.natAbs < 22
    · interval_cases d.natAbs<;>omega
    · exact absurd (Nat.mul_le_mul (show 22≤d.natAbs by omega) (show 22≤d.natAbs by omega))
        (by omega)
 have N:Irreducible univFactorQ:=by
  rw[←(MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv),
    show e.toRingEquiv.toMulEquiv km=s from u7]
  exact o
 have y: ¬(km∣univLoopNum):=by
  rintro⟨t,ht⟩
  have :=xw (MvPolynomial.eval ![1,1,2]) ht
  simp only[univFactorQ,univLoopNum,univProdP,sym1,sym2,xn,xm,xl,xo,vN,
    MvPolynomial.eval_X,vZ,V0,Matrix.cons_val,Fin.isValue] at this
  omega
 have W:∀ i:Fin 3,¬(km∣mX i):=by
  rintro i ⟨t,ht⟩;have h0:=xw (MvPolynomial.eval (![1,1,2]:Fin 3→ℤ)) ht
  have V:(MvPolynomial.eval (![1,1,2]:Fin 3→ℤ)) km=6:=by
    simp[univFactorQ,univProdP,sym1,sym2]
  rw[xl,V,MvPolynomial.eval_X] at h0
  have Z:(![1,1,2]:Fin 3→ℤ) i=1∨(![1,1,2]:Fin 3→ℤ) i=2:=by
    fin_cases i<;>decide
  rcases Z with h|h<;>(rw[h] at h0;omega)
 exact⟨UniqueFactorizationMonoid.irreducible_iff_prime.mp N,y,W⟩
/-- Laurent polynomial base `ℤ[a^{±1}, b^{±1}, c^{±1}] = Localization.Away (X 0 * X 1 * X 2)`. -/
abbrev UnivBase := Localization.Away univProdP
private abbrev ko := @UnivBase
/-- Defining linear polynomial `(p³ q) · δ - P_1` in `UnivBase[δ]`. -/
noncomputable def univRelPoly : Polynomial UnivBase :=
 Polynomial.C (algebraMap IntParamPoly UnivBase (univProdP ^ 3 * univFactorQ)) * Polynomial.X -
  Polynomial.C (algebraMap IntParamPoly UnivBase univLoopNum)
private noncomputable abbrev kp := @univRelPoly
/-- The universal Reidemeister self-consistent base ring `UnivRing = ℤ[a^{±1}, b^{±1}, c^{±1}, δ]
/ ((abc)³ ((abc) s_2 - s_1) δ - P_1)`. -/
abbrev UnivRing := Polynomial UnivBase ⧸ Ideal.span ({univRelPoly} : Set (Polynomial UnivBase))
private abbrev kq := @UnivRing
open MvPolynomial (X) in
private lemma zo (i : Fin 3) : IsUnit (algebraMap kk ko (X i)) := by
 have a:X i∣univProdP:=by
  fin_cases i
  · exact⟨X 1*X 2,by simp[univProdP];ring1⟩
  · exact⟨X 0*X 2,by simp[univProdP];ring1⟩
  · exact⟨X 0*X 1,by simp[univProdP];ring1⟩
 rcases a with ⟨y,hy⟩
 let uP:=(map_units ko
  (⟨kl,1,pow_one _⟩:Submonoid.powers kl)).unit
 exact IsUnit.of_mul_eq_one (aM kk ko y*((uP⁻¹:koˣ):_))
  (by rw[←QT,←xl,←hy];exact uP.mul_inv)
/-- Universal root units `a_U, b_U, c_U ∈ UnivRingˣ`. -/
noncomputable def univUnit (i : Fin 3) : UnivRingˣ :=
  let f : IntParamPoly →+* UnivRing :=
    (Ideal.Quotient.mk (Ideal.span {univRelPoly})).comp
      (Polynomial.C.comp (algebraMap IntParamPoly UnivBase))
  let uP : UnivRingˣ := Units.map
    ((Ideal.Quotient.mk (Ideal.span {univRelPoly})).comp
      (Polynomial.C : UnivBase →+* Polynomial UnivBase)).toMonoidHom
    (IsLocalization.map_units UnivBase
      (⟨univProdP, 1, pow_one univProdP⟩ : Submonoid.powers univProdP)).unit
  let mkU (x y : IntParamPoly) (h : x * y = univProdP) : UnivRingˣ :=
    let v : UnivRing := f y * ((uP⁻¹ : UnivRingˣ) : UnivRing)
    let hv : f x * v = 1 := (mul_assoc (f x) (f y) _).symm.trans
      ((congrArg (· * ((uP⁻¹ : UnivRingˣ) : UnivRing))
        ((map_mul f x y).symm.trans (congrArg f h))).trans uP.mul_inv)
    ⟨f x, v, hv, (mul_comm v (f x)).trans hv⟩
  match i with
 | 0 => mkU (MvPolynomial.X 0) (MvPolynomial.X 1 * MvPolynomial.X 2) (mul_assoc _ _ _).symm
 | 1 => mkU (MvPolynomial.X 1) (MvPolynomial.X 0 * MvPolynomial.X 2)
      ((mul_assoc _ _ _).symm.trans (congrArg (· * MvPolynomial.X 2) (mul_comm _ _)))
 | 2 => mkU (MvPolynomial.X 2) (MvPolynomial.X 0 * MvPolynomial.X 1) (mul_comm _ _)
private noncomputable abbrev kr := @univUnit
/-- Universal loop parameter `δ_U ∈ UnivRing`. -/
noncomputable def univDelta : UnivRing := Ideal.Quotient.mk _ Polynomial.X
private noncomputable abbrev ku := @univDelta
private lemma Z1 {R : Type*} [CommRing R] (a b c : Rˣ) :
 IsUnit (MvPolynomial.eval₂Hom (Int.castRingHom R) ![(a:R),b,c] kl):=by
 have :vX (vM R) ![(a:R),b,c] kl=
   ((a*b*c:Rˣ):R):=by simp[univProdP]
 exact this▸(a*b*c).isUnit
private lemma Y4 {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) (p : Polynomial ko)
 (hp : p ∈ Ideal.span ({univRelPoly} : Set (Polynomial ko))) :
 eval₂RingHom (Away.lift kl (Z1 a b c)) d p=0:=by
 let g0:kk →+* R:=vX (vM R) ![(a:R),b,c];let g:ko →+* R:=Away.lift kl (Z1 a b c)
 let gX:Polynomial ko →+* R:=eval₂RingHom g d;change gX p=0
 rw[Ideal.mem_span_singleton] at hp;rcases hp with ⟨q,rfl⟩
 rw[xl];suffices gX kp=0 by rw[this,Xb]
 have f:∀ z,g (aM kk ko z)=g0 z:=Away.lift_eq kl (Z1 a b c)
 simp only[univRelPoly,gX,Polynomial.coe_eval₂RingHom,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,f]
 apply z8 (a*b*c)
 have e:((a*b*c:Rˣ):R)=g0 univProdP:=by simp[g0,univProdP]
 have h1:g0 (kl*(kl^3*km))=mu:=by
  rw[hSC.2.1];simp[g0,univProdP,univFactorQ,canonicalMu,sym1,sym2];ring1
 have h2:g0 (kl*univLoopNum)=cubicPoly (a:R) b c (w:R):=by
  rw[hSC.1];simp[g0,univProdP,univLoopNum,cubicPoly,sym1,sym2];ring1
 rw[Xc,mul_sub,←QT,e,←xl g0,h1,←xl g0,h2,hSC.2.2,sub_self]
private noncomputable def yf {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) : kq →+* R :=
 Ideal.Quotient.lift (Ideal.span {kp})
  (eval₂RingHom (Away.lift kl (Z1 a b c)) d)
  (Y4 hSC)
open MvPolynomial (X) in
private lemma qu {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) :
 map (yf hSC) (kr 0)=a∧ map (yf hSC) (kr 1)=b∧ map (yf hSC) (kr 2)=c∧
 Units.map (yf hSC) ((kr 0*kr 1*kr 2)^3)=w∧ yf hSC (canonicalMu (kr 0:kq) (kr 1) (kr 2))=mu∧
 yf hSC ku=d:=by
 have e:∀ i:Fin 3,yf hSC (kr i:kq)=(![(a:R),b,c] i):=fun i=>by
  have h1:(kr i:kq)=vR _ (vS
    (aM kk ko (X i))):=by fin_cases i<;>rfl
  have :yf hSC (vR _ (vS
      (aM kk ko (X i))))=
      Away.lift kl (Z1 a b c)
       (aM kk ko (X i)):=by
    simp[yf]
  exact (xw (yf hSC) h1).trans (this.trans (by rw[Away.lift_eq];simp))
 refine⟨xS (e 0),xS (e 1),xS (e 2),xS (by
    change yf hSC (((kr 0:kq)*kr 1*kr 2)^3)=(w:R)
    simp only[xo,xl,e 0,e 1,e 2];exact (xw Units.val hSC.1).symm),
  (by simp only[canonicalMu,sym1,sym2,xl,xn,xm,xo,e 0,e 1,e 2]
      exact hSC.2.1.symm),by simp[yf,univDelta]⟩
/-- Universal specialization map `UnivRing → R` attached to parameters `(a, b, c, δ)`. -/
noncomputable def univLift {R : Type*} [CommRing R] (a b c : Rˣ) (delta : R) : UnivRing → R :=
  let g0 : IntParamPoly →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![(a : R), b, c]
  @dite _ (IsUnit (g0 univProdP)) (Classical.propDecidable _)
    (fun hu =>
      let gX := Polynomial.eval₂RingHom (IsLocalization.Away.lift univProdP hu) delta
      @dite _ (∀ p ∈ Ideal.span ({univRelPoly} : Set (Polynomial UnivBase)), gX p = 0)
        (Classical.propDecidable _)
        (fun hr => Ideal.Quotient.lift (Ideal.span {univRelPoly}) gX hr) (fun _ => 0))
    (fun _ => 0)
private lemma qC {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R} (hSC : VO a b c w mu d) :
 univLift a b c d=(yf hSC:kq->R):=by
 dsimp only[univLift,yf]
 split_ifs with h1 h2
 · rfl
 · exact (h2 (Y4 hSC)).elim
 · exact (h1 (Z1 a b c)).elim
open Polynomial (X) in
private lemma Y1 : Injective (yf zm) := by
 obtain⟨qp,hq_ndvd,hq_nX⟩:=qU;let a:kk →+* UnivBase:=aM kk ko
 have O:kl≠0:=
   V9 (V9 (v6 0) (v6 1))
     (v6 2)
 have o:Injective a:=
   IsLocalization.injective ko (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero
    O))
 let D0:UnivBase:=a (kl^3*km);let N0:UnivBase:=a univLoopNum
 have F:∀ c:ko,D0∣c*N0->D0∣c:=by
   rintro c ⟨t,ht⟩;obtain⟨⟨xc,sc⟩,hxc⟩:=IsLocalization.surj (Submonoid.powers kl) c
   obtain⟨⟨xt,st⟩,hxt⟩:=IsLocalization.surj (Submonoid.powers kl) t
   obtain⟨kc,hkc⟩:∃ k:ℕ,kl^k=(sc:kk):=sc.2
   obtain⟨kt,hkt⟩:∃ k:ℕ,kl^k=(st:kk):=st.2;rw[←hkc] at hxc;rw[←hkt] at hxt
   have u7:a (xc*univLoopNum*kl^kt)=
       a (kl^3*km*xt*kl^kc):=by
     simp only[xl]
     calc a xc*a univLoopNum*a (kl^kt)
         =(c*a (kl^kc))*N0*a (kl^kt):=by rw[hxc]
       _=(c*N0)*a (kl^kc)*a (kl^kt):=by ring1
       _=D0*(t*a (kl^kt))*a (kl^kc):=by rw[ht];ring1
       _=_:=by rw[hxt];simp only[D0,xl];ring1
   have P:km∣xc*univLoopNum*kl^kt:=
     ⟨kl^3*xt*kl^kc,by rw[o u7];ring1⟩
   have N: ¬(km∣kl):=fun h=>by
     rcases qp.dvd_or_dvd h with h1|h2
     · rcases qp.dvd_or_dvd h1 with h0|h1'
       · exact hq_nX 0 h0
       · exact hq_nX 1 h1'
     · exact hq_nX 2 h2
   have L:km∣xc:=by
     rcases qp.dvd_or_dvd P with h1|h2
     · exact (qp.dvd_or_dvd h1).resolve_right hq_ndvd
     · exact absurd (qp.dvd_of_dvd_pow h2) N
   rcases L with ⟨y,rfl⟩
   refine⟨IsLocalization.mk' ko y
     (⟨kl^(kc+3),kc+3,rfl⟩:Submonoid.powers kl),?_⟩
   have W:IsUnit (a (kl^(kc+3))):=
     map_units ko
       (⟨kl^(kc+3),kc+3,rfl⟩:Submonoid.powers kl)
   apply W.mul_right_cancel
   rw[QT,IsLocalization.mk'_spec,pow_add,xl,←QT,hxc];simp only[D0,xl];ring1
 have e:∀(m:ℕ) (c:ko),D0∣c*N0^m->D0∣c:=fun m=>by
   induction m with
|zero=>intro c h;simpa using h
|succ m ih=>intro c h;exact ih c (F _ (by rwa[pow_succ,←QT] at h))
 let g0:kk →+* GenericFuncField:=
   vX (vM kg)
     ![(genUnit 0:kg),genUnit 1,genUnit 2]
 have l:∀ z,g0 z=aM GenericParamRing kg
     (MvPolynomial.map (vM kd) z):=fun z=>by
   induction z using MvPolynomial.induction_on with
|C n=>simp[g0]
|add p q hp hq=>simp[xm,hp,hq]
|mul_X p i ih=>rw[xl,xl,xl,ih];congr 1;fin_cases i<;>simp[g0,genUnit]
 have w:Injective g0:=fun x y h=>by
   rw[l,l] at h
   exact MvPolynomial.map_injective _ Int.cast_injective
     ((IsFractionRing.injective _ _) h)
 have Q:IsUnit (g0 kl):=by
   have :g0 kl=((genUnit 0*genUnit 1*genUnit 2:kgˣ):_):=by
     simp[g0,univProdP]
   rw[this];exact (genUnit 0*genUnit 1*genUnit 2).isUnit
 let b:ko →+* GenericFuncField:=Away.lift kl Q
 have j:Injective b:=by
   rw[injective_iff_map_eq_zero];intro z hz
   obtain⟨⟨x,s⟩,hxs⟩:=IsLocalization.surj (Submonoid.powers kl) z
   have hx:g0 x=0:=by
     have :=xw b hxs;rw[xl,hz,Xb,Away.lift_eq univProdP Q] at this;exact this.symm
   exact (map_units ko s).mul_right_cancel
     (by rw[Xb,hxs,w (hx.trans g0.map_zero.symm),vO])
 have g:b D0*genDelta=b N0:=by
   have h:=xw (yf zm)
     (show vR (Ideal.span ({kp}:Set _)) kp=0 from
       Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
   rw[vO] at h;change eval₂ b genDelta kp=0 at h
   simp only[univRelPoly,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X] at h;exact sub_eq_zero.mp h
 have V:∀(d:ℕ) (f:Polynomial ko),f.natDegree≤d →
     eval₂ b genDelta f=0 →
     f∈Ideal.span ({kp}:Set (Polynomial ko)):=by
   intro d;induction d with
|zero=>
     intro f hd hf;rw[Polynomial.eq_C_of_natDegree_le_zero hd] at hf ⊢;simp only[eval₂_C] at hf
     rw[j (hf.trans b.map_zero.symm),vO];exact Ideal.zero_mem _
|succ d ih=>
     intro f hd hf
     by_cases hlt:f.natDegree≤d
     · exact ih f hlt hf
     have u9:f.natDegree=d+1:=by omega
     have T:b (∑ i∈Finset.range (d+2),f.coeff i*N0^i*D0^(d+1-i))=0:=by
       rw[map_sum]
       have H:∀ i∈Finset.range (d+2),
           b (f.coeff i*N0^i*D0^(d+1-i))=b (f.coeff i)*genDelta^i*b D0^(d+1):=by
         intro i hi;have u6:i≤d+1:=Nat.lt_succ_iff.mp (mem_range.mp hi)
         calc b (f.coeff i*N0^i*D0^(d+1-i))
             =b (f.coeff i)*(b D0*genDelta)^i*b D0^(d+1-i):=by
               simp[g]
           _=b (f.coeff i)*genDelta^i*(b D0^i*b D0^(d+1-i)):=by ring1
           _=_:=by rw[←pow_add,Nat.add_sub_of_le u6]
       rw[sum_congr rfl H,←Finset.sum_mul,
         ← f.eval₂_eq_sum_range' b (show f.natDegree < d+2 by omega),hf,Xb]
     have v:=j (T.trans b.map_zero.symm);rw[sum_range_succ,Nat.sub_self,pow_zero,xp] at v
     have r:D0∣f.coeff (d+1)*N0^(d+1):=by
       have J:D0∣∑ x∈Finset.range (d+1),f.coeff x*N0^x*D0^(d+1-x):=
         Finset.dvd_sum fun x hx=>by
           have u8:1≤d+1-x:=by have :=mem_range.mp hx;omega
           refine dvd_mul_of_dvd_right ⟨D0^(d-x),?_⟩ _
           rw[←pow_succ',show d-x+1=d+1-x by omega]
       rcases J with ⟨t,ht⟩
       exact⟨-t,by linear_combination v-ht⟩
     obtain⟨u,hu⟩:=e (d+1) (f.coeff (d+1)) r
     let f':Polynomial UnivBase:=f-vS u*X^d*kp
     have u5:∀ n,(vS u*X^d*kp).coeff n=
         (if n=d+1 then u*D0 else 0)-(if n=d then u*N0 else 0):=fun n=>by
       have Y:vS u*X^d*kp=
           vS (u*D0)*X^(d+1) -
           vS (u*N0)*X^d:=by
         simp only[univRelPoly,D0,N0,xl,pow_succ];ring1
       rw[Y,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow];simp only[mul_ite,xp,Xc]
     have E:f'.natDegree≤d:=natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>by
       rw[coeff_sub,u5]
       by_cases hn1:n=d+1
       · subst hn1;rw[if_pos rfl,if_neg (by omega),xT,hu,Xa,sub_self]
       · rw[coeff_eq_zero_of_natDegree_lt (by omega),if_neg hn1,
           if_neg (by omega),sub_self,sub_self]
     have G:eval₂ b genDelta f'=0:=by
       have Z:eval₂ b genDelta kp=0:=by
         simp only[univRelPoly,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X];exact sub_eq_zero.mpr g
       simp[f',hf,Z]
     have U:=ih f' E G
     have hq:vS u*X^d*kp∈
         Ideal.span ({kp}:Set _):=
       Ideal.mem_span_singleton.mpr ⟨vS u*X^d,Xa _ _⟩
     simpa[f'] using Ideal.add_mem _ U hq
 rw[injective_iff_map_eq_zero];intro q hq
 induction q using Quotient.inductionOn with
|h f=>exact Ideal.Quotient.eq_zero_iff_mem.mpr (V f.natDegree f le_rfl hq)
/-- Injectivity of the generic universal specialization `univLift : UnivRing → ℚ(ω)(a, b, c)`. -/
theorem univLift_gen_injective :
    Injective (univLift (genUnit 0) (genUnit 1) (genUnit 2) genDelta) ∧
      ∃ φ : UnivRing →+* GenericFuncField,
        (∀ x, φ x = univLift (genUnit 0) (genUnit 1) (genUnit 2) genDelta x) ∧ Injective φ := by
 exact⟨(qC zm).symm▸Y1,yf zm,fun x=>(xx (qC zm) x).symm,Y1⟩
private lemma ZU {D K AD AK : Type*} [CommRing D] [Field K]
 [Ring AD] [Algebra D AD] [Ring AK] [Algebra K AK] {N : ℕ}
 (ι : D →+* K) (hι : Injective ι) (bc : AD →+* AK) (a : ∀ (r : D) (x : AD), bc (r • x) = ι r • bc x)
 (bD : Fin N → AD) (bK : Fin N → AK) (hb : ∀ i, bc (bD i) = bK i) (c : span D (Set.range bD) = ⊤)
 (b : span K (Set.range bK) = ⊤) (d : finrank K AK = N) :
 Nonempty (Basis (Fin N) D AD)∧LinearIndependent D bD:=by
 have f:xE K bK:=
  VB b.ge (by simp[d])
 have e:xE D bD:=by
  refine linearIndependent_iff.mpr fun g hg i=> ?_
  have :=xw bc hg;simp only[vO,map_sum,a,hb] at this
  exact hι ((linearIndependent_iff.mp f (fun j=>ι (g j)) this i).trans
   ι.map_zero.symm)
 exact⟨⟨vV e c.ge⟩,e⟩
private lemma YW {R S : Type*} [CommRing R] [CommRing S] {l j i m : Rˣ} {e u : R}
 (f : R →+* S) (k : Fin 1096) :
 baseChange f (tangleBasis1096 R l j i m e u k)=
 tangleBasis1096 S (map f l) (map f j) (map f i) (map f m) (f e) (f u) k:=by
 let TU:=VH R 4 l j i m e u
 let d:=baseChange (n:=4) (a:=l) (b:=j) (c:=i) (w:=m) (mu:=e) (delta:=u) f
 have o (g gi:TU) (r:Fin 3):d (pow3 g gi r)=pow3 (d g) (d gi) r:=by fin_cases r<;>simp[d,pow3]
 have s (g1 g1i g2 g2i:TU) (r:Fin 8):d (braidCoset8 g1 g1i g2 g2i r)=
  braidCoset8 (d g1) (d g1i) (d g2) (d g2i) r:=by fin_cases r<;>simp only[braidCoset8,vN,xl]
 have p (g1 g1i g2 g2i g3 g3i:TU) (r:Fin 27):d (braidCoset27 g1 g1i g2 g2i g3 g3i r)=
  braidCoset27 (d g1) (d g1i) (d g2) (d g2i) (d g3) (d g3i) r:=by
  fin_cases r<;>simp only[braidCoset27,vN,xl]
 have q (g gi t:TU) (r:Fin 4):d (cupWord4 g gi t r)=cupWord4 (d g) (d gi) (d t) r:=by
  fin_cases r<;>simp[d,cupWord4]
 have h (r:Fin 12):d (cellWord12 R l j i m e u r)=cellWord12 S _ _ _ _ _ _ r:=by
  fin_cases r<;>simp only[d,cellWord12,vN,xl,Z5,zR,zV]
 simp only[tangleBasis1096,braidBasis648,braidBasis24,cupIdeal4Basis,singleCup4Basis,
  doubleCup4Basis]
 change d _=_;split_ifs<;>simp only[d,Zv,xl,o,s,p,q,h,ZW,Z5,zR,zV]
private lemma wL : finrank kg (VH kg 4 (map (yf zm) (kr 0)) (map (yf zm) (kr 1))
 (map (yf zm) (kr 2)) (map (yf zm) ((kr 0*kr 1*kr 2)^3))
 (yf zm (canonicalMu (kr 0:kq) (kr 1) (kr 2))) (yf zm ku)) = 1096 := by
 obtain⟨aG,bG,cG,wG,mG,dG⟩:=qu zm;rw[wG,mG,dG,aG,bG,cG]
 exact quarticTangle4_wedderburn28_generic.2.2.2.2
private noncomputable instance wF : CommRing kq := Ideal.Quotient.commRing _
private lemma wE :
 LinearIndependent kq (tangleBasis1096 kq (kr 0) (kr 1) (kr 2) ((kr 0*kr 1*kr 2)^3)
 (canonicalMu (kr 0:kq) (kr 1) (kr 2)) ku) := by
 classical
 exact (ZU (D:=kq) (K:=kg) (yf zm) Y1 _ (QuarticTangleAlgebra.baseChange_smul (yf zm))
  (tangleBasis1096 kq _ _ _ _ _ _) (tangleBasis1096 kg _ _ _ _ _ _) (YW (yf zm))
  (VM kq _ _ _ _ _ _).2.2.2 (VM kg _ _ _ _ _ _).2.2.2 wL).2
private noncomputable def wJ : Basis (Fin 1096) kq (VH kq 4 (kr 0) (kr 1) (kr 2)
 ((kr 0*kr 1*kr 2)^3) (canonicalMu (kr 0:kq) (kr 1) (kr 2)) ku) :=
 Module.Basis.mk wE (VM kq (kr 0) (kr 1) (kr 2) ((kr 0*kr 1*kr 2)^3)
  (canonicalMu (kr 0:kq) (kr 1) (kr 2)) ku).2.2.2.ge
private lemma wH : wJ 0 = 1 := by
 rw[wJ,Module.Basis.mk_apply]
 simp[tangleBasis1096,braidBasis648,braidBasis24,pow3,braidCoset8,braidCoset27]
private lemma wB {R S B : Type*} [CommRing R] [CommRing S] [Ring B] [Algebra S B]
 {a b c w : Rˣ} {mu d : R} (f : R →+* S)
 (g : VH S 4 (map f a) (map f b) (map f c) (map f w) (f mu) (f d) →ₐ[S] B)
 (h : VH R 4 a b c w mu d →+* B) (hd : ∀ (r : R) x, h (r • x) = f r • h x)
 (hs : ∀ i, g (baseChange f (σ _ _ _ _ _ _ _ _ i)) = h (σ _ _ _ _ _ _ _ _ i))
 (hi : ∀ i, g (baseChange f (σInv _ _ _ _ _ _ _ _ i)) =
 h (σInv _ _ _ _ _ _ _ _ i))
 (ht : ∀ i, g (baseChange f (τ _ _ _ _ _ _ _ _ i)) = h (τ _ _ _ _ _ _ _ _ i))
 (x) : g (baseChange f x) = h x := by
 let bc:=baseChange (n:=4) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=d) f
 let M : Submodule R (VH R 4 a b c w mu d) :=
  { carrier:={y|g (bc y)=h y}
    add_mem':=fun u v=>by change g _=h _;rw[xm,xm,xm,u,v]
    zero_mem':=by change g _=h _;rw[vO,vO,vO]
    smul_mem':=fun r {y} u=>by
     change g (bc (r•y))=h (r•y)
     rw[QuarticTangleAlgebra.baseChange_smul,g.map_smul_of_tower,u];exact (hd r y).symm }
 have p {u y} (hu : g (bc u)=h u) (hy : y∈M) : u*y∈M:=by
  change g (bc (u*y))=h (u*y);change g (bc y)=h y at hy;rw[xl,xl,xl,hu,hy]
 have E : M=⊤:=zI M (by change g (bc 1)=h 1;rw[vN,vN,vN])
  (fun i _=>p (hs i)) (fun i _=>p (hi i)) (fun i _=>p (ht i))
 exact (SetLike.ext_iff.mp E x).mpr trivial
private lemma wC (R : Type*) [CommRing R] (f : kq →+* R) :
 let o:=kr 0;let m:=kr 1;let l:=kr 2;let s:kqˣ:=(o*m*l)^3;let e:=canonicalMu (o:kq) m l
 ∃ ρR : VH R 4 (map f o) (map f m) (map f l) (map f s) (f e) (f ku) →ₐ[R]
 Matrix (Fin 1096) (Fin 1096) R,
 ∀ x, ρR (baseChange (n:=4) (a:=o) (b:=m) (c:=l) (w:=s) (mu:=e)
 (delta:=ku) f x) = f.mapMatrix ((Algebra.leftMulMatrix wJ) x) := by
 intro o m l s e;let BU:=wJ
 let L:VH kq 4 o m l s e ku →+*
     Matrix (Fin 1096) (Fin 1096) R:=
   f.mapMatrix.comp (Algebra.leftMulMatrix BU).toRingHom
 have t:∀ r:kq,L (aM kq _ r)=aM R _ (f r):=fun r=>by
   simp only[L,XH,v2,v3,Va]
   ext p q;simp[QU,X6,apply_ite f]
 have d:∀(r:kq) x,L (r•x)=f r•L x:=fun r x=>by
   rw[XO,xl,t,←XO]
 let ρR:VH R 4 (map f o) (map f m) (map f l)
     (map f s) (f e) (f ku) →ₐ[R] Matrix (Fin 1096) (Fin 1096) R:=
   QuarticTangleAlgebra.lift
     (fun i=>L (σ _ _ _ _ _ _ _ _ i))
     (fun i=>L (σInv _ _ _ _ _ _ _ _ i))
     (fun i=>L (τ _ _ _ _ _ _ _ _ i))
     (fun i=>by rw[←xl,zl,vN])
     (fun i=>by rw[←xl,zn,vN])
     (fun h=>by rw[←xl,←xl,braid_comm h])
     (fun h=>by rw[←xl,←xl,←xl,←xl,braid_rel (Or.inl h)])
     (fun i=>by rw[←xl,yX,d])
     (fun h=>by rw[←xl,←xl,zW (Or.inl h)])
     (fun h=>by rw[←xl,←xl,Z9 h])
     (fun h=>by rw[←xl,←xl,zN h])
     (fun i=>by rw[←xl,Zi,d];rfl)
     (fun i=>by rw[←xl,Zb,d];rfl)
     (fun h=>by rw[←xl,←xl,yy h,d];rfl)
     (fun h=>by rw[←xl,←xl,Z8 h,d];rfl)
     (fun h=>by rw[←xl,←xl,←xl,ZV h])
     (fun h=>by rw[←xl,←xl,←xl,zY h])
     (fun h=>by rw[←xl,←xl,←xl,Yp h])
     (fun h=>by rw[←xl,←xl,←xl,ZO h])
     (fun h=>by rw[←xl,←xl,←xl,←xl,YI h])
     (fun h=>by rw[←xl,←xl,←xl,←xl,Zh h])
     (fun i=>by
       have :=xw L (zP (R:=kq) (n:=4)
         (a:=o) (b:=m) (c:=l) (w:=s) (mu:=e) (delta:=ku) i)
       simp only[xl,xn,t,d] at this;exact this)
 exact⟨ρR,wB f ρR L d (fun i=>by rw[Z5];exact yo ..)
  (fun i=>by rw[zR];exact Zj ..) (fun i=>by rw[zV];exact yE ..)⟩
/-- Universal free basis theorem for `T_4(R)` (`rank = 1096`). -/
theorem quarticTangle4_free_basis (R : Type*) [CommRing R] {a b c w : Rˣ} {mu delta : R}
   (hSC : IsSelfConsistent a b c w mu delta) :
   LinearIndependent R (tangleBasis1096 R a b c w mu delta) ∧
     span R (Set.range (tangleBasis1096 R a b c w mu delta)) = ⊤ ∧
     Module.Free R (QuarticTangleAlgebra R 4 a b c w mu delta) ∧
     (Nontrivial R → Module.finrank R (QuarticTangleAlgebra R 4 a b c w mu delta) = 1096) := by
 classical
 have hliR:xE R (tangleBasis1096 R a b c w mu delta):=by
   obtain⟨f,ha,hb,hc,hw,hmu,hd⟩:∃ f:kq →+* R,
     Units.map f.toMonoidHom (kr 0)=a∧Units.map f.toMonoidHom (kr 1)=b∧
     Units.map f.toMonoidHom (kr 2)=c∧Units.map f.toMonoidHom ((kr 0*kr 1*kr 2)^3)=w∧
     f (canonicalMu (kr 0:kq) (kr 1) (kr 2))=mu∧f ku=delta:=⟨yf hSC,qu hSC⟩
   clear hSC;subst ha hb hc hw hmu hd;obtain⟨ρR,z⟩:=wC R f;let BU:=wJ
   have N (j):BU j=tangleBasis1096 kq _ _ _ _ _ _ j:=Module.Basis.mk_apply _ _ j
   exact linearIndependent_iff.mpr fun g hg k=>by
     have H (j):ρR (tangleBasis1096 R _ _ _ _ _ _ j) k 0=if j=k then 1 else 0:=by
       have hb:baseChange f (BU j)=tangleBasis1096 R _ _ _ _ _ _ j:=by rw[N];exact YW f j
       rw[←hb,z];simp only[XR,XW]
       rw[Algebra.leftMulMatrix_eq_repr_mul,wH,xp,BU.repr_self,Finsupp.single_apply]
       by_cases hjk:j=k<;>simp[hjk]
     calc g k=∑ j:Fin 1096,g j*if j=k then 1 else 0:=by simp
       _=∑ j,ρR (g j•tangleBasis1096 R _ _ _ _ _ _ j) k 0:=
         Finset.sum_congr rfl fun j _=>by rw[ρR.map_smul_of_tower,X2,smul_eq_mul,H j]
       _=ρR (∑ j,g j•tangleBasis1096 R _ _ _ _ _ _ j) k 0:=by rw[map_sum ρR,Matrix.sum_apply]
       _=0:=(xw (fun x=>ρR x k 0) hg).trans (xx (xx ρR.map_zero k) 0)
 have v:=(VM R a b c w mu delta).2.2.2
 let BR:Basis (Fin 1096) R (VH R 4 a b c w mu delta):=vV
   hliR v.ge
 exact⟨hliR,v,Module.Free.of_basis BR,fun _=>by
  rw[Module.finrank_eq_card_basis BR];simp⟩
/-- Universal free bases of ranks `1, 4, 40, 1096` for `T_1, T_2, T_3,
 T_4` over any self-consistent ring. -/
theorem quarticTangle_free_bases_le_four (R : Type*) [CommRing R] {a b c w : Rˣ} {mu delta : R}
   (hSC : IsSelfConsistent a b c w mu delta) :
   Nonempty (Module.Basis (Fin 1) R (QuarticTangleAlgebra R 1 a b c w mu delta)) ∧
     Nonempty (Module.Basis (Fin 4) R (QuarticTangleAlgebra R 2 a b c w mu delta)) ∧
     Nonempty (Module.Basis (Fin 40) R (QuarticTangleAlgebra R 3 a b c w mu delta)) ∧
     Nonempty (Module.Basis (Fin 1096) R (QuarticTangleAlgebra R 4 a b c w mu delta)) ∧
     LinearIndependent R (cupRight3Basis R a b c w mu delta) := by
 obtain⟨hsp1,hsp2,hsp3,_⟩:=VM R a b c w mu delta
 obtain⟨hli4,hsp4,_,_⟩:=quarticTangle4_free_basis R hSC
 let d:∀ m:ℕ,VH R m a b c w mu delta →ₐ[R]
    VH R (m+1) a b c w mu delta:=fun m=>
  lift (fun i=>σ R (m+1) a b c w mu delta ⟨i.1,by omega⟩)
    (fun i=>σInv R (m+1) a b c w mu delta ⟨i.1,by omega⟩)
    (fun i=>τ R (m+1) a b c w mu delta ⟨i.1,by omega⟩)
    (fun _=>zl _) (fun _=>zn _) (fun h=>braid_comm h)
    (fun h=>braid_rel (VC h)) (fun _=>yX _) (fun h=>zW (VC h))
    (fun h=>Z9 (h.imp id id)) (fun h=>zN (h.imp id id))
    (fun _=>Zi _) (fun _=>Zb _) (fun h=>yy (h.imp id id))
    (fun h=>Z8 (h.imp id id)) (fun h=>ZV (h.imp id id))
    (fun h=>zY (h.imp id id)) (fun h=>Yp (h.imp id id))
    (fun h=>ZO (h.imp id id)) (fun h=>YI (h.imp id id))
    (fun h=>Zh (h.imp id id)) (fun _=>zP _)
 have g:xE R (tangleBasis40 R a b c w mu delta):=by
  let e:ℕ→ℕ:=fun r=>[0,1,2,8].getD r 0
  have n:∀ p q,p < 4->q < 4->e p % 12=e q % 12->p=q:=fun p q hp hq=>by
    interval_cases p<;>interval_cases q<;>decide
  let idx:Fin 40->Fin 1096:=fun k=>
    if k.1 < 24 then ⟨k.1*27,by omega⟩
    else ⟨648+(e ((k.1-24) / 4) % 12)*36+e ((k.1-24) % 4) % 12,by omega⟩
  have v:Injective idx:=fun x y h=>XZ (by
    have hv:=xw Fin.val h;dsimp only[idx] at hv
    by_cases hx:x.1 < 24<;>by_cases hy:y.1 < 24<;>simp only[hx,hy,↓reduceIte] at hv
    · omega
    · omega
    · omega
    · have:=n ((x.1-24) / 4) ((y.1-24) / 4) (by omega) (by omega) (by omega)
      have :=n ((x.1-24) % 4) ((y.1-24) % 4) (by omega) (by omega) (by omega);omega)
  have hs:∀ i:Fin 2,d 3 (σ R 3 a b c w mu delta i)=
      σ R 4 a b c w mu delta ⟨i.1,by omega⟩:=fun _=>by simp only[d,yo]
  have l:∀ i:Fin 2,d 3 (σInv R 3 a b c w mu delta i)=
      σInv R 4 a b c w mu delta ⟨i.1,by omega⟩:=fun _=>by simp only[d,Zj]
  have ht:∀ i:Fin 2,d 3 (τ R 3 a b c w mu delta i)=
      τ R 4 a b c w mu delta ⟨i.1,by omega⟩:=fun _=>by simp only[d,yE]
  have F:∀ r:Fin 4,d 3 (cupWord4 (σ R 3 a b c w mu delta 1)
      (σInv R 3 a b c w mu delta 1) (τ R 3 a b c w mu delta 1) r)=
      cellWord12 R a b c w mu delta ⟨e r.1 % 12,by omega⟩:=fun r=>by
    fin_cases r<;>simp[cupWord4,cellWord12,e,vN,hs,l,ht]
  have t:∀ r:Fin 4,d 3 (cupWord4 (σ R 3 a b c w mu delta 1)
      (σInv R 3 a b c w mu delta 1) (τ R 3 a b c w mu delta 1) r)=
      z7 (cellWord12 R a b c w mu delta ⟨e r.1 % 12,by omega⟩):=fun r=>by
    fin_cases r<;>simp[cupWord4,cellWord12,e,vN,hs,l,ht,zH,Zw,zS,zE]
  suffices he:tangleBasis1096 R a b c w mu delta∘idx=
      (d 3).toLinearMap∘tangleBasis40 R a b c w mu delta from
    XY (d 3).toLinearMap (he▸hli4.comp idx v)
  refine funext fun k=>(?_:d 3 (tangleBasis40 R a b c w mu delta k)=
    tangleBasis1096 R a b c w mu delta (idx k)).symm
  by_cases hk:k.1 < 24
  · have hid:idx k=⟨k.1*27,by omega⟩:=if_pos hk
    rw[hid];dsimp only[tangleBasis40,tangleBasis1096]
    rw[dif_pos hk,dif_pos (show k.1*27 < 648 by omega)];dsimp only[braidBasis648,braidBasis24]
    rw[xl,show (⟨k.1*27 / 27 / 8,_⟩ : Fin 3)=⟨k.1 / 8,by omega⟩ from
          XZ (by dsimp only;omega),show (⟨k.1*27 / 27 % 8,_⟩:Fin 8)=⟨k.1 % 8,by omega⟩ from
          XZ (by dsimp only;omega),
        show (⟨k.1*27 % 27,_⟩:Fin 27)=0 from XZ (by dsimp only;omega),
        show braidCoset27 (σ R 4 a b c w mu delta 0) _ _ _ _ _ 0=1 from rfl,xp]
    refine congrArg₂ (·*·) ?_ ?_
    · generalize (⟨k.1 / 8,_⟩:Fin 3)=p;fin_cases p<;>simp only[pow3,vN,hs,l]<;>rfl
    · generalize (⟨k.1 % 8,_⟩:Fin 8)=r
      fin_cases r<;>simp only[braidCoset8,vN,xl,hs,l]<;>rfl
  · set n0:=(e ((k.1-24) / 4) % 12)*36+e ((k.1-24) % 4) % 12
    have hid:idx k=⟨648+n0,by omega⟩:=by
      rw[show idx k=_ from if_neg hk];exact XZ (by dsimp only[n0];omega)
    rw[hid];dsimp only[tangleBasis40,tangleBasis1096]
    rw[dif_neg hk,dif_neg (show ¬648+n0 < 648 by omega)]
    dsimp only[cupIdeal3Basis,cupIdeal4Basis];simp only[add_tsub_cancel_left]
    rw[dif_pos (show n0 < 432 by omega)];dsimp only[singleCup4Basis]
    rw[Zv,xl,xl,t,ht 0,F,show (⟨n0 / 36,_⟩ : Fin 12)=⟨e ((k.1-24) / 4) % 12,by omega⟩ from
          XZ (by dsimp only[n0];omega),
        show (⟨n0 % 36 / 12,_⟩:Fin 3)=0 from XZ (by dsimp only[n0];omega),
        show (⟨n0 % 12,_⟩ : Fin 12)=⟨e ((k.1-24) % 4) % 12,by omega⟩ from
          XZ (by dsimp only[n0];omega),show pow3 (σ R 4 a b c w mu delta 2) _ 0=1 from rfl,xp];rfl
 have f:xE R (cupRight3Basis R a b c w mu delta):=by
  have he:(tangleBasis40 R a b c w mu delta∘fun i:Fin 4=>(⟨24+i.1,by omega⟩:Fin 40))=
    cupRight3Basis R a b c w mu delta:=by
    ext i;fin_cases i<;>simp[tangleBasis40,cupIdeal3Basis,cupRight3Basis,cupWord4]
  exact he▸g.comp _ (fun x y h=>XZ (by have :24+x.1=24+y.1:=xw Fin.val h;omega))
 have o:xE R (tangleBasis4 R a b c w mu delta):=by
  let idx:Fin 4->Fin 40:= ![0,8,16,24]
  have E:d 2 (σ R 2 a b c w mu delta 0)=σ R 3 a b c w mu delta 0:=yo ..
  have s:d 2 (σInv R 2 a b c w mu delta 0)=σInv R 3 a b c w mu delta 0:=Zj ..
  have z:d 2 (τ R 2 a b c w mu delta 0)=τ R 3 a b c w mu delta 0:=yE ..
  have he:tangleBasis40 R a b c w mu delta∘idx=
    (d 2).toLinearMap∘tangleBasis4 R a b c w mu delta:=funext fun j=>by
    symm;change d 2 (tangleBasis4 R a b c w mu delta j)=_
    fin_cases j<;>simp[tangleBasis4,tangleBasis40,idx,braidBasis24,pow3,braidCoset8,
      cupIdeal3Basis,cupWord4,E,s,z]
  refine XY (d 2).toLinearMap (he▸g.comp idx fun x y h=>by
    have hv:=xw Fin.val h
    fin_cases x<;>fin_cases y<;>first|rfl|exact absurd hv (by decide))
 have u:xE R
    (fun _:Fin 1=>(1:VH R 1 a b c w mu delta)):=by
  let G:=shift (R:=R) (m:=1) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta)
  have he:tangleBasis4 R a b c w mu delta∘![0]=G.toLinearMap∘fun _:Fin 1=>1:=
    funext fun _=>by simp[tangleBasis4,cupWord4]
  exact XY G.toLinearMap
    (he▸o.comp ![0] fun _ _ _=>Subsingleton.elim ..)
 exact⟨⟨vV u hsp1.ge⟩,⟨vV o hsp2.ge⟩,
  ⟨vV g hsp3.ge⟩,⟨vV hli4 hsp4.ge⟩,f⟩
private lemma qo {S : Type*} [CommRing S] (f : ko →+* S) (k : Fin 648) :
 let c:=(zo 0).unit;let b:=(zo 1).unit
 let a:=(zo 2).unit
 CubicHeckeAlgebra.baseChange f (cubicBasis648 ko c b a k)=
 cubicBasis648 S (map f c) (map f b) (map f a) k:=by
 intro c b a;dsimp only[cubicBasis648,braidBasis648,braidBasis24];simp only[xl]
 refine congrArg₂ (·*·) (congrArg₂ (·*·) ?_ ?_) ?_
 · generalize (⟨k.1 / 27 / 8,_⟩:Fin 3)=r
   fin_cases r<;>simp[pow3,CubicHeckeAlgebra.Zm,CubicHeckeAlgebra.Zr]
 · generalize (⟨k.1 / 27 % 8,_⟩:Fin 8)=r
   fin_cases r<;>simp only[braidCoset8,vN,xl,CubicHeckeAlgebra.Zm,CubicHeckeAlgebra.Zr]
 · generalize (⟨k.1 % 27,_⟩:Fin 27)=r
   fin_cases r<;>simp only[braidCoset27,vN,xl,CubicHeckeAlgebra.Zm,CubicHeckeAlgebra.Zr]
private lemma qL : LinearIndependent ko (cubicBasis648 ko (zo 0).unit (zo 1).unit (zo 2).unit) := by
 let f:=(zo 0).unit;let e:=(zo 1).unit;let d:=(zo 2).unit
 let g0:kk →+* GenericFuncField:=vX
  (vM kg) ![(genUnit 0:kg),genUnit 1,genUnit 2]
 have j:IsUnit (g0 kl):=by
  rw[show g0 univProdP=↑(genUnit 0*genUnit 1*genUnit 2) by simp[g0,univProdP]]
  exact (genUnit 0*genUnit 1*genUnit 2).isUnit
 let ι:ko →+* GenericFuncField:=Away.lift kl j
 have hι:Injective ι:=fun x y h=>Polynomial.C_injective<|by
  obtain⟨q,hq⟩:=Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp (Y1 (by
      change eval₂ (Away.lift kl _) genDelta (vS x)=
        eval₂ (Away.lift kl _) genDelta (vS y)
      simpa only[eval₂_C] using h)))
  by_contra n_
  have g:q≠0:=fun h0=>n_ (by simpa[h0,sub_eq_zero] using hq)
  have c:univRelPoly.natDegree=1:=by
    have b:kl≠0:=V9
      (V9 (v6 0) (v6 1))
        (v6 2)
    have :aM kk ko (kl^3*km)≠0:=fun h0=>
      qU.1.ne_zero ((mul_eq_zero.mp (IsLocalization.injective ko
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero b))
        (h0.trans (vO _).symm))).resolve_left (pow_ne_zero 3 b))
    have a (n):univRelPoly.coeff n=
        (if n=1 then aM kk ko (kl^3*km) else 0) -
        (if n=0 then aM kk ko univLoopNum else 0):=by
      rw[univRelPoly,coeff_sub,coeff_C_mul,coeff_X,coeff_C,mul_ite,xp,Xc]
      by_cases h1:n=1
      · subst h1;rfl
      · rw[if_neg h1,if_neg (Ne.symm h1)]
    exact natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun n hn=>by
        rw[a,if_neg (by omega),if_neg (by omega),xT])
      (by rw[a];simpa using this)
  have hm:=natDegree_mul (p:=kp) (q:=q) (fun h0=>by simp[h0] at c) g
  rw[←xn] at hq;rw[←hq,natDegree_C,c] at hm;omega
 have k (i:Fin 3):map ι (zo i).unit=genUnit i:=
  xS (by change ι (aM _ _ (mX i))=_;fin_cases i<;>simp[ι,g0])
 exact (ZU (D:=ko) (K:=kg) ι hι _
  (CubicHeckeAlgebra.baseChange_smul ι) (cubicBasis648 ko f e d)
  (cubicBasis648 kg (map ι f) (map ι e) (map ι d))
  (qo ι) (cubicHecke_span_le_four ko f e d).2.2.2
  (cubicHecke_span_le_four kg _ _ _).2.2.2
  (by rw[show map ι f=genUnit 0 from k 0,show map ι e=genUnit 1 from k 1,
        show map ι d=genUnit 2 from k 2]
      exact quarticTangle4_wedderburn28_generic.2.2.2.1)).2
/-- Universal free bases of Marin's ranks `1, 3, 24, 648` for `H_{1,3}, H_{2,3}, H_{3,3},
 H_{4,3}`. -/
theorem cubicHecke_free_bases_le_four (R : Type*) [CommRing R] (a b c : Rˣ) :
   Nonempty (Module.Basis (Fin 1) R (CubicHeckeAlgebra R 1 a b c)) ∧
     Nonempty (Module.Basis (Fin 3) R (CubicHeckeAlgebra R 2 a b c)) ∧
     Nonempty (Module.Basis (Fin 24) R (CubicHeckeAlgebra R 3 a b c)) ∧
     Nonempty (Module.Basis (Fin 648) R (CubicHeckeAlgebra R 4 a b c)) := by
 obtain⟨hsp1,hsp2,hsp3,hsp4⟩:=cubicHecke_span_le_four R a b c
 let G:koˣ:=(zo 0).unit;let F:koˣ:=(zo 1).unit;let E:koˣ:=(zo 2).unit
 have J:xE R (cubicBasis648 R a b c):=Fintype.linearIndependent_iff.mpr
    fun g hg=>by
  let o:kk →+* R:=vX (vM R) ![(a:R),b,c]
  have W:IsUnit (o kl):=by
    rw[show o univProdP=↑(a*b*c) by simp[o,univProdP]];exact (a*b*c).isUnit
  let e:ko →+* R:=Away.lift kl W
  have u6:map e G=a:=xS (by
   change e (aM _ _ (mX 0))=_;simp[e,o])
  have u5:map e F=b:=xS (by
   change e (aM _ _ (mX 1))=_;simp[e,o])
  have Z:map e E=c:=xS (by
   change e (aM _ _ (mX 2))=_;simp[e,o])
  let B4:=vV qL (cubicHecke_span_le_four ko G F E).2.2.2.ge
  let f:VS ko 4 G F E->Matrix (Fin 648) (Fin 648) R:=
    fun u=>Matrix.of fun j k=>e (B4.repr (u*B4 k) j)
  have d:∀ u v,f u*f v=f (u*v):=fun u v=>vJ fun j k=>by
    have Y:u*v*B4 k=∑ m,B4.repr (v*B4 k) m•(u*B4 m):=by
      rw[QT];conv_lhs=>rw[←B4.sum_repr (v*B4 k)];simp only[Finset.mul_sum,QV]
    simp only[f,vY,V2,Y,map_sum,V8,Finsupp.coe_finsetSum,Finsupp.coe_smul,
      Finset.sum_apply,x8,QX,xl,Xa (e (B4.repr (v*B4 k) _))]
  have q:f 1=1:=vJ fun j k=>by
    simp only[f,V2,xq,B4.repr_self,Finsupp.single_apply,X6]
    by_cases h:k=j
    · subst h;simp
    · rw[if_neg h,if_neg (Ne.symm h),vO]
  let w:=CubicHeckeAlgebra.lift (R:=R) (n:=4) (a:=map e G)
    (b:=map e F) (c:=map e E)
    (fun i=>f (CubicHeckeAlgebra.s _ 4 G F E i))
    (fun i=>f (sInv _ 4 G F E i))
    (fun _=>by rw[d,CubicHeckeAlgebra.Ze,q])
    (fun _=>by rw[d,CubicHeckeAlgebra.Zs,q])
    (fun h=>by rw[d,d,CubicHeckeAlgebra.braid_comm h])
    (fun h=>by rw[d,d,d,d,CubicHeckeAlgebra.braid_rel (Or.inl h)])
    (fun i=>by
      have hs:∀ u (r:ko),f u-aM R _ (e r)=f (u-aM _ _ r):=
        fun u r=>vJ fun j k=>by
          simp only[f,X3,V2,QU,sub_mul,QW,xq,xn,V8,Finsupp.coe_sub,Finsupp.coe_smul,vI,x8,
            QX,B4.repr_self,Finsupp.single_apply,X2,X6,xl]
          by_cases h:k=j
          · subst h;simp
          · rw[if_neg h,if_neg (Ne.symm h)];simp
      change (f _-aM R _ (e G))*(f _-aM R _ (e F))*(f _-aM R _ (e E))=0
      rw[hs,hs,hs,d,d,CubicHeckeAlgebra.cubic i]
      ext j k;simp[f])
  have Q:∀ x,w (CubicHeckeAlgebra.baseChange e x)=f x:=fun x=>
    (SetLike.ext_iff.mp (yI
      { carrier:={z|w (CubicHeckeAlgebra.baseChange e z)=f z}
        add_mem':=fun hp hq=>by
         change _=_;rw[xm,xm,hp,hq];ext;simp[f,xj]
        zero_mem':=by change _=_;rw[vO,vO];ext;simp[f]
        smul_mem':=fun r {p} hp=>by
          change _=_;rw[CubicHeckeAlgebra.baseChange_smul,V8,hp];ext
          simp only[f,V2,QW,LinearEquiv.map_smul,Finsupp.coe_smul,x8,X2,QX,xl]}
      (by change _=_;simp[q])
      (fun i _ hy=>by
        change _=_;rw[xl,xl,hy,←d,CubicHeckeAlgebra.Zm]
        exact xw (· *_) (yu ..))
      (fun i _ hy=>by
        change _=_;rw[xl,xl,hy,←d,CubicHeckeAlgebra.Zr]
        exact xw (· *_) (ZQ ..))) x).mpr trivial
  have h1:B4 0=1:=by
    simp[B4,cubicBasis648,braidBasis648,braidBasis24,pow3,braidCoset8,braidCoset27]
  have tr:∀{a' b' c':Rˣ},a'=a->b'=b->c'=c->∑ k,g k•cubicBasis648 R a' b' c' k=0:=by
    rintro _ _ _ rfl rfl rfl;exact hg
  have hg':=tr u6 u5 Z;intro k;have h0:=xw (fun z=>w z k 0) hg'
  have U:∀ t,w (cubicBasis648 R (map e G) (map e F)
      (map e E) t) k 0=if t=k then 1 else 0:=fun t=>by
    rw[←qo e t,Q];simp only[f,V2]
    rw[h1,xp,show cubicBasis648 UnivBase G F E t=B4 t from
      (Module.Basis.mk_apply _ _ t).symm,B4.repr_self,Finsupp.single_apply]
    split_ifs<;>simp
  simp only[vO,map_sum,V8,Matrix.sum_apply,X2,xZ,
    QX,U,mul_boole,Finset.sum_ite_eq',mem_univ,↓reduceIte] at h0
  exact h0
 let l:∀ m,VS R m a b c →ₐ[R] VS R (m+1) a b c:=fun m=>
  CubicHeckeAlgebra.lift (fun i=>CubicHeckeAlgebra.s R (m+1) a b c ⟨i.1,by omega⟩)
    (fun i=>sInv R (m+1) a b c ⟨i.1,by omega⟩)
    (fun _=>CubicHeckeAlgebra.Ze _) (fun _=>CubicHeckeAlgebra.Zs _) (fun
      h=>CubicHeckeAlgebra.braid_comm h)
    (fun h=>CubicHeckeAlgebra.braid_rel (VC h)) (fun _=>CubicHeckeAlgebra.cubic _)
 have L:xE R (cubicBasis24 R a b c):=by
  let idx:Fin 24->Fin 648:=fun k=>⟨k.1*27,by omega⟩
  have P (i:Fin 2):l 3 (CubicHeckeAlgebra.s R 3 a b c i)=
    CubicHeckeAlgebra.s R 4 a b c ⟨i.1,by omega⟩:=by dsimp only[l];exact yu ..
  have H (i:Fin 2):l 3 (sInv R 3 a b c i)=
    sInv R 4 a b c ⟨i.1,by omega⟩:=by dsimp only[l];exact ZQ ..
  have he:cubicBasis648 R a b c∘idx=(l 3).toLinearMap∘cubicBasis24 R a b c:=funext fun k=>by
    symm;change l 3 (cubicBasis24 R a b c k)=cubicBasis648 R a b c ⟨k.1*27,by omega⟩
    dsimp only[cubicBasis24,cubicBasis648,braidBasis648,braidBasis24]
    rw[xl,show (⟨k.1*27 % 27,_⟩ : Fin 27)=0 from XZ (by dsimp only;omega),
        show (⟨k.1*27 / 27 / 8,_⟩ : Fin 3)=⟨k.1 / 8,by omega⟩ from
          XZ (by dsimp only;omega),show (⟨k.1*27 / 27 % 8,_⟩:Fin 8)=⟨k.1 % 8,by omega⟩ from
          XZ (by dsimp only;omega),
        show braidCoset27 (CubicHeckeAlgebra.s R 4 a b c 0) _ _ _ _ _ 0=1 from rfl,xp]
    refine congrArg₂ (·*·) ?_ ?_
    · generalize (⟨k.1 / 8,_⟩:Fin 3)=r;fin_cases r<;>simp only[pow3,vN,P,H]<;>rfl
    · generalize (⟨k.1 % 8,_⟩:Fin 8)=r
      fin_cases r<;>simp only[braidCoset8,vN,xl,P,H]<;>rfl
  exact XY (l 3).toLinearMap
    (he▸J.comp idx fun x y h=>XZ (by have :x.1*27=y.1*27:=xw Fin.val h;omega))
 have N:xE R (cubicBasis3 R a b c):=by
  let idx:Fin 3->Fin 24:=fun k=>⟨k.1*8,by omega⟩
  have V:l 2 (CubicHeckeAlgebra.s R 2 a b c 0)=CubicHeckeAlgebra.s R 3 a b c 0:=
    by dsimp only[l];exact yu ..
  have O:l 2 (sInv R 2 a b c 0)=sInv R 3 a b c 0:=
    by dsimp only[l];exact ZQ ..
  have he:cubicBasis24 R a b c∘idx=(l 2).toLinearMap∘cubicBasis3 R a b c:=funext fun k=>by
    symm;change l 2 (cubicBasis3 R a b c k)=cubicBasis24 R a b c (idx k)
    fin_cases k<;>simp[cubicBasis3,cubicBasis24,idx,pow3,braidBasis24,braidCoset8,V,O]
  exact XY (l 2).toLinearMap
    (he▸L.comp idx fun x y h=>XZ (by have :x.1*8=y.1*8:=xw Fin.val h;omega))
 have T:xE R (cubicBasis1 R a b c):=by
  have he:cubicBasis3 R a b c∘![0]=(l 1).toLinearMap∘cubicBasis1 R a b c:=
    funext fun k=>by simp[cubicBasis1,cubicBasis3,pow3]
  exact XY (l 1).toLinearMap
    (he▸N.comp ![0] fun x y _=>Subsingleton.elim x y)
 exact⟨⟨vV T hsp1.ge⟩,⟨vV N hsp2.ge⟩,
  ⟨vV L hsp3.ge⟩,⟨vV J hsp4.ge⟩⟩
/-- Theorem 1 (Reidemeister self-consistency iff). -/
theorem reidemeister_selfConsistency_iff {R : Type*} [CommRing R] [Nontrivial R]
  {a b c w : Rˣ} {mu delta : R} :
  LinearIndependent R (cupRight3Basis R a b c w mu delta) ↔
   IsSelfConsistent a b c w mu delta :=
 ⟨reidemeister_selfConsistency_of_linearIndependent,
  fun hSC => (quarticTangle_free_bases_le_four R hSC).2.2.2.2⟩
/-- Universal dimension bounds and exact top-dimension dichotomy over EVERY field `K`. -/
theorem quarticTangle4_finrank_bounds_and_iff (K : Type*) [Field K]
   (a b c w : Kˣ) (mu delta : K) :
   (24 ≤ Module.finrank K (QuarticTangleAlgebra K 3 a b c w mu delta) ∧
     Module.finrank K (QuarticTangleAlgebra K 3 a b c w mu delta) ≤ 40) ∧
   (648 ≤ Module.finrank K (QuarticTangleAlgebra K 4 a b c w mu delta) ∧
     Module.finrank K (QuarticTangleAlgebra K 4 a b c w mu delta) ≤ 1096) ∧
   (Module.finrank K (QuarticTangleAlgebra K 4 a b c w mu delta) = 1096 ↔
     IsSelfConsistent a b c w mu delta) ∧
   (Module.finrank K (QuarticTangleAlgebra K 3 a b c w mu delta) = 40 ↔
     IsSelfConsistent a b c w mu delta) ∧
   (Module.finrank K (cupRight3Submodule K a b c w mu delta) = 4 ↔
     IsSelfConsistent a b c w mu delta) := by
 have e:∀ m:ℕ,Surjective (zK (R:=K) (n:=m) (a:=a)
    (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta)):=
  fun m x=>by
    let f:=zK (R:=K) (n:=m) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta)
    have ht:=yI (LinearMap.range f.toLinearMap) ⟨1,f.map_one⟩
     (fun i _ ⟨u,hu⟩=>⟨σ K m a b c w mu delta i*u,
       (f.map_mul ..).trans ((xw (·*f u) (zG ..)).trans (xw _ hu))⟩)
     (fun i _ ⟨u,hu⟩=>⟨σInv K m a b c w mu delta i*u,
       (f.map_mul ..).trans ((xw (·*f u) (zv ..)).trans (xw _ hu))⟩)
    exact (SetLike.ext_iff.mp ht x).mpr trivial
 obtain⟨_,_,⟨bH3⟩,⟨bH4⟩⟩:=cubicHecke_free_bases_le_four K a b c
 have :Finite K (VH K 3 a b c w mu delta):=
  Module.Finite.of_fg_top (fg_def.mpr
    ⟨_,Set.finite_range _,(VM K a b c w mu delta).2.2.1⟩)
 have :Finite K (VH K 4 a b c w mu delta):=quarticTangle4_module_finite K a b c w mu delta
 have G:24≤finrank K (VH K 3 a b c w mu delta):=by
  have :=finrank_range_le (zK (R:=K) (n:=3) (a:=a) (b:=b) (c:=c) (w:=
   w) (mu:=mu) (delta:=delta)).toLinearMap
  rwa[range_eq_top.mpr (e 3),finrank_top,Module.finrank_eq_card_basis bH3,XB] at this
 have F:648≤finrank K (VH K 4 a b c w mu delta):=by
  have :=finrank_range_le (zK (R:=K) (n:=4) (a:=a) (b:=b) (c:=c) (w:=
   w) (mu:=mu) (delta:=delta)).toLinearMap
  rwa[range_eq_top.mpr (e 4),finrank_top,Module.finrank_eq_card_basis bH4,XB] at this
 have k:finrank K (cupRight3Submodule K a b c w mu delta)=4↔
    VO a b c w mu delta:=by
  have l:cupRight3Submodule K a b c w mu delta=
     span K (Set.range (cupRight3Basis K a b c w mu delta)):=
    zJ K a b c w mu delta
  constructor
  · intro f';exact VN (linearIndependent_iff_card_eq_finrank_span.mpr
     (by rw[Set.finrank,←l,f',XB]))
  · intro hSC
    have hli:=(quarticTangle_free_bases_le_four K hSC).2.2.2.2;rw[l,finrank_span_eq_card hli,XB]
 have q:finrank K (VH K 3 a b c w mu delta)=40↔
    VO a b c w mu delta:=by
  constructor
  · intro f'
    have hli:=VB
     (VM K a b c w mu delta).2.2.1.ge (by simp[f'])
    let idx:Fin 4->Fin 40:=fun j=>⟨24+j.1,by omega⟩
    have E:xE K (cupRight3Basis K a b c w mu delta):=by
     have he:tangleBasis40 K a b c w mu delta∘idx=cupRight3Basis K a b c w mu delta:=funext
       fun j=>by fin_cases j<;>simp[idx,tangleBasis40,cupRight3Basis,cupIdeal3Basis,cupWord4]
     exact he▸hli.comp idx (fun x y h=>XZ (by
       have :=xw Fin.val h;dsimp only[idx] at this;omega))
    exact VN E
  · intro hSC
    obtain⟨_,_,⟨b3⟩,_,_⟩:=quarticTangle_free_bases_le_four K hSC
    rw[Module.finrank_eq_card_basis b3,XB]
 have o:finrank K (VH K 4 a b c w mu delta)=1096↔
    VO a b c w mu delta:=by
  constructor
  · intro f'
    have hli:=VB
     (VM K a b c w mu delta).2.2.2.ge (by simp[f'])
    let idx:Fin 4->Fin 1096:= ![648,649,650,656]
    have hli4':=hli.comp idx (fun x y h=>by fin_cases x<;>fin_cases y<;>simp[idx] at h ⊢)
    refine VN
     (Fintype.linearIndependent_iff.mpr fun g hg=> ?_)
    let d:VH K 3 a b c w mu delta →ₐ[K]
       VH K 4 a b c w mu delta:=
     QuarticTangleAlgebra.lift
       (fun i=>σ K 4 a b c w mu delta ⟨i.1,by omega⟩)
       (fun i=>σInv K 4 a b c w mu delta ⟨i.1,by omega⟩)
       (fun i=>τ K 4 a b c w mu delta ⟨i.1,by omega⟩)
       (fun _=>zl _) (fun _=>zn _)
       (fun h=>braid_comm h)
       (fun h=>braid_rel (VC h))
       (fun _=>yX _)
       (fun h=>zW (VC h))
       (fun h=>Z9 (h.imp id id))
       (fun h=>zN (h.imp id id))
       (fun _=>Zi _) (fun _=>Zb _)
       (fun h=>yy (h.imp id id))
       (fun h=>Z8 (h.imp id id))
       (fun h=>ZV (h.imp id id))
       (fun h=>zY (h.imp id id))
       (fun h=>Yp (h.imp id id))
       (fun h=>ZO (h.imp id id))
       (fun h=>YI (h.imp id id))
       (fun h=>Zh (h.imp id id))
       (fun _=>zP _)
    have H:∀ j:Fin 4,d (cupRight3Basis K a b c w mu delta j)=tangleBasis1096 K a b c w mu delta (idx
        j):=fun j=>by
     have hs:∀ i:Fin 2,d (σ K 3 a b c w mu delta i)=
        σ K 4 a b c w mu delta ⟨i.1,by omega⟩:=fun _=>by simp only[d,yo]
     have J:∀ i:Fin 2,d (σInv K 3 a b c w mu delta i)=
        σInv K 4 a b c w mu delta ⟨i.1,by omega⟩:=fun _=>by simp only[d,Zj]
     have ht:∀ i:Fin 2,d (τ K 3 a b c w mu delta i)=
        τ K 4 a b c w mu delta ⟨i.1,by omega⟩:=fun _=>by simp only[d,yE]
     have s (m) (hm:648+m < 1096) (hm2:m < 432) (h1:m / 36=0) (h2:m % 36 / 12=0):
        tangleBasis1096 K a b c w mu delta ⟨648+m,hm⟩=
         τ K 4 a b c w mu delta 0*cellWord12 K a b c w mu delta ⟨m % 12,by omega⟩:=by
       dsimp only[tangleBasis1096];rw[dif_neg (by omega)];dsimp only[cupIdeal4Basis]
       simp only[add_tsub_cancel_left];rw[dif_pos hm2];dsimp only[singleCup4Basis]
       rw[show (⟨m / 36,_⟩:Fin 12)=0 from XZ h1,show (⟨m % 36 / 12,_⟩:Fin 3)=0 from XZ h2]
       simp[cellWord12,pow3,Zv,zH]
     fin_cases j
     · simp only[Fin.isValue,cupRight3Basis,cupWord4,xp,ht]
       exact (xp _).symm.trans (s 0 (by decide) (by decide) rfl rfl).symm
     · simp only[Fin.isValue,cupRight3Basis,cupWord4,xl,hs,ht]
       exact (s 1 (by decide) (by decide) rfl rfl).symm
     · simp only[Fin.isValue,cupRight3Basis,cupWord4,xl,J,ht]
       exact (s 2 (by decide) (by decide) rfl rfl).symm
     · simp only[Fin.isValue,cupRight3Basis,cupWord4,xl,ht]
       exact (s 8 (by decide) (by decide) rfl rfl).symm
    have L:=xw d hg;simp only[vO,map_sum,V8,H] at L;exact Fintype.linearIndependent_iff.mp hli4' g L
  · intro hSC;exact (quarticTangle4_free_basis K hSC).2.2.2 inferInstance
 exact⟨⟨G,y3 K a b c w mu delta⟩,⟨F,Zp K a b c w mu delta⟩,o,q,k⟩
/-- Cellular filtration free ranks and unique `4`-strand link-closure invariant `cl_4`. -/
theorem quarticTangle4_filtration_and_closure (R : Type*) [CommRing R] [Nontrivial R]
   {a b c w : Rˣ} {mu delta : R} (hSC : IsSelfConsistent a b c w mu delta) :
   let I0 := span R (Set.range (doubleCup4Basis R a b c w mu delta))
   let I1 := span R (Set.range (cupIdeal4Basis R a b c w mu delta))
   let e02 := τ R 4 a b c w mu delta 0 * τ R 4 a b c w mu delta 2
   Nonempty (Module.Basis (Fin 16) R I0) ∧
     Nonempty (Module.Basis (Fin 448) R I1) ∧
     I1 = LinearMap.ker (toCubicHecke (R := R) (n := 4) (a := a) (b := b) (c := c)
       (w := w) (mu := mu) (delta := delta)) ∧
     ∃! cl : QuarticTangleAlgebra R 4 a b c w mu delta →ₗ[R] R,
       (∀ x, e02 * x * e02 = cl x • e02) := by
 intro I0 I1 e02;obtain⟨hli,_,_,_⟩:=quarticTangle4_free_basis R hSC
 have t:xE R (cupIdeal4Basis R a b c w mu delta):=by
   let idx:Fin 448->Fin 1096:=fun k=>⟨648+k.1,by omega⟩
   convert hli.comp idx (fun x y h=>XZ (by
    have :=xw Fin.val h;dsimp only[idx] at this;omega)) using 1
   funext k;simp[idx,tangleBasis1096,show ¬648+k.1 < 648 by omega]
 have N:xE R (doubleCup4Basis R a b c w mu delta):=by
   let idx:Fin 16->Fin 448:=fun k=>⟨432+k.1,by omega⟩
   convert t.comp idx (fun x y h=>XZ (by
    have :=xw Fin.val h;dsimp only[idx] at this;omega)) using 1
   funext k;simp[idx,cupIdeal4Basis,show ¬432+k.1 < 432 by omega]
 have Q:I1=LinearMap.ker (zK (R:=R) (n:=4) (a:=a) (b:=b) (c:=c) (w:=
  w) (mu:=mu) (delta:=delta)).toLinearMap:=by
   apply vv
   · rw[Submodule.span_le];rintro _ ⟨k,rfl⟩
     change zK (R:=R) (n:=4) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta) _=0
     simp only[cupIdeal4Basis];split_ifs<;>
       simp[singleCup4Basis,Zv,doubleCup4Basis,cupWord4,xl,ZX]
   · intro x hx
     let B:=vV hli (VM R a b c w mu delta).2.2.2.ge;have l:=(B.sum_repr x).symm
     have hB:∀ k,B k=tangleBasis1096 R a b c w mu delta k:=Module.Basis.mk_apply _ _
     simp_rw[hB] at l
     have o:∑ k:Fin 1096,B.repr x k•tangleBasis1096 R a b c w mu delta k=
         (∑ k:Fin 648,B.repr x ⟨k.1,by omega⟩ •
           tangleBasis1096 R a b c w mu delta ⟨k.1,by omega⟩)+
         (∑ k:Fin 448,B.repr x ⟨648+k.1,by omega⟩ •
           cupIdeal4Basis R a b c w mu delta k):=by
       have h1:∀ k:Fin 448,tangleBasis1096 R a b c w mu delta ⟨648+k.1,by omega⟩ =
           cupIdeal4Basis R a b c w mu delta k:=fun k=>by
         simp[tangleBasis1096,show ¬648+k.1 < 648 by omega]
       simp_rw[←h1]
       let e:Fin 648 ⊕ Fin 448 ≃ Fin 1096:=finSumFinEquiv
       rw[←Equiv.sum_comp e,Fintype.sum_sum_type];rfl
     have H:∀ k:Fin 448,zK (R:=R) (n:=4) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=
          delta) (cupIdeal4Basis R a b c w mu delta k)=0:=fun k=>by
       simp only[cupIdeal4Basis];split_ifs<;>simp[singleCup4Basis,Zv,doubleCup4Basis,cupWord4,xl,ZX]
     have L:∀ k:Fin 648,zK (R:=R) (n:=4) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=
          delta) (tangleBasis1096 R a b c w mu delta ⟨k.1,by omega⟩)=cubicBasis648 R a b c k
            :=fun k=>by
       simp only[tangleBasis1096,k.2,↓reduceDIte]
       dsimp only[cubicBasis648,braidBasis648,braidBasis24]
       simp only[xl];refine congrArg₂ (·*·) ?_ ?_
       · refine congrArg₂ (·*·) ?_ ?_
         · generalize (⟨k.1 / 27 / 8,_⟩:Fin 3)=r
           fin_cases r<;>simp[pow3,zG,zv]
         · generalize (⟨k.1 / 27 % 8,_⟩:Fin 8)=r
           fin_cases r<;>simp only[braidCoset8,vN,xl,zG,zv]
       · generalize (⟨k.1 % 27,_⟩:Fin 27)=r
         fin_cases r<;>simp only[braidCoset27,vN,xl,zG,zv]
     obtain⟨_,_,_,⟨bH4⟩⟩:=cubicHecke_free_bases_le_four R a b c
     have h0 : ∑ k:Fin 648,B.repr x ⟨k.1,by omega⟩•cubicBasis648 R a b c k=0:=by
       have :=xw (zK (R:=R) (n:=4) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=mu) (delta:=delta)) (l.trans o)
       simpa[show zK (R:=R) (n:=4) (a:=a) (b:=b) (c:=c) (w:=w) (mu:=
        mu) (delta:=delta) x=0 from hx,xm,map_sum,V8,H,L] using this.symm
     have u6:xE R (cubicBasis648 R a b c):=by
       let φ:(Fin 648->R) →ₗ[R] VS R 4 a b c:=Fintype.linearCombination R (cubicBasis648 R a b c)
       have V:Surjective φ:=fun y=>by
         rw[←LinearMap.mem_range,Fintype.range_linearCombination,
           (cubicHecke_span_le_four R a b c).2.2.2];trivial
       have u7:=OrzechProperty.injective_of_surjective_endomorphism
         (bH4.equivFun.toLinearMap.comp φ) (bH4.equivFun.surjective.comp V)
       refine linearIndependent_iff.mpr fun g hg i=> ?_
       have hφ:(bH4.equivFun.toLinearMap.comp φ) g=(bH4.equivFun.toLinearMap.comp φ) 0:=by
         simp only[LinearMap.comp_apply,vO,φ,Fintype.linearCombination_apply,hg]
       exact xx (u7 hφ) i
     have uc:∀ k:Fin 648,B.repr x ⟨k.1,by omega⟩=0 :=
       have ud:=linearIndependent_iff.mp u6 (fun k:Fin 648=>B.repr x ⟨k.1,by omega⟩)
       ud h0
     rw[l,o,Xi fun k _=>by rw[uc k,vE],Xe]
     exact Submodule.sum_mem I1 fun k _=>I1.smul_mem _ (QZ ⟨k,rfl⟩)
 have O:FarIdx (n:=4) 0 2:=VC (by decide);have P:AdjIdx (n:=4) 0 1:=VC rfl
 have u8:AdjIdx (n:=4) 1 2:=VC rfl;let G:=τ R 4 a b c w mu delta 0
 let f:=τ R 4 a b c w mu delta 1;let m:=τ R 4 a b c w mu delta 2
 have ue:G*m=m*G:=zW O;let sc:Fin 4->R:= ![1,(w:R),((w⁻¹:Rˣ):R),delta]
 have U:∀ i:Fin 4,G*f*cupWord4 (σ R 4 a b c w mu delta 1)
     (σInv R 4 a b c w mu delta 1) f i*e02=sc i•e02:=fun i=>by
   have F:G*f*e02=e02:=by dsimp only[e02];rw[←QT,Z9 P]
   fin_cases i<;>dsimp only[cupWord4,sc,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,cons_val_zero,
     cons_val_one,Matrix.cons_val]
   · rw[xp,F,vF]
   · rw[QT G f,Zb,QV,QW,F]
   · rw[QT G f,ZD,QV,QW,F]
   · rw[QT G f f,yX,QV,QW,F]
 have T:∀ j:Fin 4,e02*cupWord4 (σ R 4 a b c w mu delta 1)
     (σInv R 4 a b c w mu delta 1) f j*(f*m)=sc j•e02:=fun j=>by
   have E:G*(m*(f*m))=e02:=by
     rw[←QT m,Z9 (Or.inr rfl:AdjIdx (n:=4) 2 1)]
   fin_cases j<;>dsimp only[cupWord4,sc,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,cons_val_zero,
     cons_val_one,Matrix.cons_val,e02]
   · rw[xp,QT,E,vF]
   · simp only[QT];rw[←QT _ f m,Zi,QW,QV,QV,E]
   · simp only[QT];rw[←QT _ f m,yl,QW,QV,QV,E]
   · simp only[QT];rw[←QT f f m,yX,QW,QV,QV,E]
 have J:∀ x,∃ r:R,e02*x*e02=r•e02:=fun x=>by
   obtain⟨ht02_mem,hI0_cl⟩:=ZR R a b c w mu delta
   have u5:e02*x*e02∈I0:=(hI0_cl e02 _ ((hI0_cl x e02 ht02_mem).2)).2
   have Z:∀ z∈I0,∃ r:R,G*f*z*(f*m)=r•e02:=fun z hz=>
     ZT (s:=Set.range (doubleCup4Basis R a b c w mu delta))
       (p:=fun y=>∃ r:R,G*f*y*(f*m)=r•e02) hz
       (by rintro _ ⟨k,rfl⟩;exact⟨sc ⟨k.1 / 4,by omega⟩*sc ⟨k.1 % 4,by omega⟩,by
         dsimp only[doubleCup4Basis]
         have u9:∀ p u v q:VH R 4 a b c w mu delta,
             p*(u*e02*v)*q=p*u*e02*v*q:=fun _ _ _ _=>by simp only[QT]
         rw[u9,U,QW,QW,T,vK]⟩)
       ⟨0,by simp⟩
       (fun p q ⟨rp,hp⟩ ⟨rq,hq⟩=>⟨rp+rq,by rw[xk,xj,hp,hq,add_smul]⟩)
       (fun c p ⟨rp,hp⟩=>⟨c*rp,by rw[QV,QW,hp,vK]⟩)
   obtain⟨r,hr⟩:=Z (e02*x*e02) u5;refine⟨r,?_⟩
   have hL:G*f*e02=e02:=by simpa only[cupWord4,sc,vZ,xp,vF] using U 0
   have hR:e02*(f*m)=e02:=by simpa only[cupWord4,sc,vZ,xp,vF] using T 0
   calc e02*x*e02=(G*f*e02)*x*(e02*(f*m)):=by rw[hL,hR]
     _=G*f*(e02*x*e02)*(f*m):=by simp only[QT]
     _=r•e02:=hr
 have d:∀ r1 r2:R,r1•e02=r2•e02->r1=r2:=fun r1 r2 h=>by
   have h0:doubleCup4Basis R a b c w mu delta 0=e02:=by
     simp[doubleCup4Basis,cupWord4,e02]
   let g:Fin 16->R:=fun k=>if k=0 then r1-r2 else 0
   have Y:∑ k:Fin 16,g k•doubleCup4Basis R a b c w mu delta k=0:=by
     rw[Vb 0 (fun k hk=>by simp[g,hk])]
     dsimp only[g];rw[if_pos rfl,h0,sub_smul r1 r2 e02,h,sub_self]
   exact sub_eq_zero.mp (by simpa[g] using Fintype.linearIndependent_iff.mp N g Y 0)
 choose cl k' using J
 let W:VH R 4 a b c w mu delta →ₗ[R] R:=
   { toFun:=cl
     map_add':=fun x y=>d _ _ (by
       rw[←k',add_smul,←k',←k',xk,xj])
     map_smul':=fun c x=>d _ _ (by
       rw[←k',RingHom.id_apply,QX,←vK,←k',QV,QW])}
 rw[←YV] at Q
 exact⟨⟨Module.Basis.span N⟩,⟨Module.Basis.span t⟩,Q,W,k',
   fun cl' c'=>LinearMap.ext fun x=>d _ _ ((c' x).symm.trans (k' x))⟩
private def Zo {R : Type*} [CommRing R] (b : R) : Fin 12 → R :=
 let d:=b^4-1
 ![0,b*d,-(b^3*d),-(b^4),b^2,b^6,-(b^4),0,d^2,-(b^3*d),b*d,0]
private def y5 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) : Fin 12 → R :=
 vecMul (Zo (b:R)) (matW12_s1 a b c w mu a)-(a:R)•Zo (b:R)
private def ZM {R : Type*} [CommRing R] (b c : R) : Fin 12 → R :=
 let d:=b^4-1;let g:=b+c;let h:=b^3*c+1
 ![d*h,-(b^2*c*d),-(b*d),b^5*c,-(b^3*c),b^4,-(b^2),0,b*g*d,-(b^4*g),b^2*g,0]
private def yv {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) : Fin 12 → R :=
 vecMul (ZM (b:R) c) (matW12_s1 a b c w mu c)-(c:R)•ZM (b:R) c
private def YG {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) : Fin 12 → R :=
 vecMul (yv a b c w mu) (matW12_s2 a b c w mu c)-(c:R)•yv a b c w mu
private lemma qN {R : Type*} [CommRing R] {a b c w : Rˣ} {mu d : R}
 (hSC : VO a b c w mu d) (e : Rˣ) (g : ((e : R) - a) * (e - b) * (e - c) = 0)
 {m : ℕ} (f : Fin m → Fin 12 → R)
 (hs : ∀ (i : Fin 3) (k : Fin m), vecMul (f k) (matW12_s a b c w mu e i) ∈ span R (Set.range f))
 (ht : ∀ (i : Fin 3) (k : Fin m), vecMul (f k) (ze hSC e g (τ R 4 a b c w mu d i)) = 0) :
 let S:=span R (Set.range f)
 (∀ x,∀ z∈S,vecMul z (ze hSC e g x)∈S)∧ (∀ i,∀ z∈S,vecMul z (ze hSC e g (τ R 4 a b c w mu d i))=0)∧
 (∀ z∈S,vecMul z (zj hSC e g)=0):=by
 intro S;let ρ:=ze hSC e g
 have F:∀ M:Matrix (Fin 12) (Fin 12) R,(∀ k,vecMul (f k) M∈S) →
    ∀ z∈S,vecMul z M∈S:=fun M hM z hz=>
  ZT (p:=fun z=>vecMul z M∈S) hz (by rintro _ ⟨k,rfl⟩;exact hM k) (by simp)
    (fun _ _ ha hb=>by rw[vL];exact S.add_mem ha hb)
    (fun r _ ha=>by rw[vW];exact S.smul_mem r ha)
 have h:∀ i,∀ z∈S,vecMul z (ρ (τ R 4 a b c w mu d i))=0:=fun i z hz=>
  ZT (p:=fun z=>vecMul z (ρ (τ R 4 a b c w mu d i))=0) hz
    (by rintro _ ⟨k,rfl⟩;exact ht i k) (by simp)
    (fun _ _ ha hb=>by rw[vL,ha,hb,Xd])
    (fun r _ ha=>by rw[vW,ha,smul_zero])
 have j:∀ i,∀ z∈S,vecMul z (ρ (σ R 4 a b c w mu d i))∈S:=fun i=>
  F _ fun k=>by simpa[ρ,ze,zF] using hs i k
 have v:∀ i,∀ z∈S,vecMul z (ρ (σInv R 4 a b c w mu d i))∈S:=fun i z hz=>by
  let si:=σInv R 4 a b c w mu d i;let s:=σ R 4 a b c w mu d i
  have t:=xw (si* ·) (zP (R:=R) (n:=4) (a:=a) (b:=b) (c:=c)
    (w:=w) (mu:=mu) (delta:=d) i)
  have h1:si*(mu•τ R 4 a b c w mu d i)=
      (mu*((w⁻¹:Rˣ):R))•τ R 4 a b c w mu d i:=by
    rw[QV,yl,vK]
  have h2:si*((s-aM R _ (a:R))*(s-aM R _ (b:R))*
      (s-aM R _ (c:R)))=s*s-sym1 (a:R) b c•s+
      sym2 (a:R) b c•1-((a*b*c:Rˣ):R)•si:=by
    simp only[QU,sym1,sym2,xR,mul_sub,sub_mul,
      QV,QW,xp,xq,←QT,show si*s=1 from zn i,smul_sub,vK];module
  rw[h1,h2] at t
  have E:si=(((a*b*c)⁻¹:Rˣ):R)•(s*s-sym1 (a:R) b c•s+
      sym2 (a:R) b c•1-(mu*((w⁻¹:Rˣ):R))•τ R 4 a b c w mu d i):=by
    have l:((a*b*c:Rˣ):R)•si=s*s-sym1 (a:R) b c•s+
        sym2 (a:R) b c•1-(mu*((w⁻¹:Rˣ):R))•τ R 4 a b c w mu d i:=by
      rw[←t];abel
    simpa only[vK,(a*b*c).inv_mul,vF] using
      xw ((((a*b*c)⁻¹:Rˣ):R)• ·) l
  have :=xw (fun u=>vecMul z (ρ u)) E
  simp only[V8,xn,xm,xl,vN,vecMul_smul,vecMul_sub,vecMul_add,
    vecMul_one,←V1,h i z hz,smul_zero,xT] at this
  rw[this];exact S.smul_mem _ (S.add_mem (S.sub_mem (j i _ (j i z hz))
    (S.smul_mem _ (j i z hz))) (S.smul_mem _ hz))
 have o:∀ x,∀ z∈S,vecMul z (ρ x)∈S:=fun x=>
  (SetLike.ext_iff.mp (zI
    { carrier:={y|∀ z∈S,vecMul z (ρ y)∈S}
      add_mem':=fun {_ _} hp hq z hz=>by
       rw[xm,vecMul_add];exact S.add_mem (hp z hz) (hq z hz)
      zero_mem':=fun z _=>by simp
      smul_mem':=fun r {_} hp z hz=>by
       rw[V8,vecMul_smul];exact S.smul_mem r (hp z hz)}
    (fun z hz=>by simpa using hz)
    (fun i _ hy z hz=>by rw[xl,←V1];exact hy _ (j i z hz))
    (fun i _ hy z hz=>by rw[xl,←V1];exact hy _ (v i z hz))
    (fun i _ _ z hz=>by
     rw[xl,←V1,h i z hz,Matrix.zero_vecMul];exact S.zero_mem))
    x).mpr trivial
 refine⟨o,h,fun z hz=>funext fun q=> ?_⟩
 have :=xx (h 0 _ (o (z7 (cellWord12 R a b c w mu d q)) z hz)) 0;rw[vecMul_vecMul,←xl] at this
 simpa only[vecMul,dotProduct,zj,V2,Pi.zero_apply,ρ] using this
private lemma yK {K : Type*} [Field K] {a b c w : Kˣ} {mu d : K}
 (hSC : VO a b c w mu d) (he7 : (a : K) * (b : K) ^ 3 = -1) :
 (a:K)= -((b:K)⁻¹^3)∧((a⁻¹:Kˣ):K)= -((b:K)^3)∧ ((b⁻¹:Kˣ):K)=(b:K)⁻¹∧((c⁻¹:Kˣ):K)=(c:K)⁻¹∧
 (((a*b*c:Kˣ)):K)= -((b:K)⁻¹^2*c)∧ (((a*b*c)⁻¹:Kˣ):K)= -((b:K)^2*(c:K)⁻¹)∧
 (w:K)= -((b:K)⁻¹^6*(c:K)^3)∧ ((w⁻¹:Kˣ):K)= -((b:K)^6*(c:K)⁻¹^3)∧
 mu= -((b:K)⁻¹^13*(c:K)^4*((b:K)^4-1)*((b:K)^2+b*c+c^2))∧
 mu*((w⁻¹:Kˣ):K)=(b:K)⁻¹^7*c*((b:K)^4-1)*((b:K)^2+b*c+c^2):=by
 have j:(b:K)≠0:=b.ne_zero;have h:(c:K)≠0:=c.ne_zero
 have ha:(a:K)= -((b:K)⁻¹^3):=by field_simp;linear_combination he7
 have k:((a⁻¹:Kˣ):K)= -((b:K)^3):=z8 a (by rw[a.mul_inv];linear_combination he7)
 have i:((b⁻¹:Kˣ):K)=(b:K)⁻¹:=z8 b (by rw[b.mul_inv,mul_inv_cancel₀ j])
 have g:((c⁻¹:Kˣ):K)=(c:K)⁻¹:=z8 c (by rw[c.mul_inv,mul_inv_cancel₀ h])
 have hp:(((a*b*c:Kˣ)):K)= -((b:K)⁻¹^2*c):=by simp only[xR,ha];field_simp
 have e:(((a*b*c)⁻¹:Kˣ):K)= -((b:K)^2*(c:K)⁻¹):=z8 (a*b*c)
  (by rw[(a*b*c).mul_inv,hp];field_simp)
 have hw:(w:K)= -((b:K)⁻¹^6*(c:K)^3):=by rw[hSC.1,x6,hp];ring1
 have f:((w⁻¹:Kˣ):K)= -((b:K)^6*(c:K)⁻¹^3):=by rw[Zc hSC,e];ring1
 have hm:mu= -((b:K)⁻¹^13*(c:K)^4*((b:K)^4-1)*((b:K)^2+b*c+c^2)):=by
  rw[hSC.2.1,canonicalMu,sym1,sym2,ha];field_simp;ring1
 exact⟨ha,k,i,g,hp,e,hw,f,hm,by rw[hm,f];field_simp⟩
private lemma yT {α : Type*} (f g : Fin 12 → α) (l : f 0 = g 0) (h1 : f 1 = g 1)
 (h2 : f 2 = g 2) (k : f 3 = g 3) (j : f 4 = g 4) (i : f 5 = g 5) (h : f 6 = g 6)
 (e : f 7 = g 7) (d : f 8 = g 8) (c : f 9 = g 9) (b : f 10 = g 10) (a : f 11 = g 11) :
 f=g:=funext fun q=>by fin_cases q;exacts[l,h1,h2,k,j,i,h,e,d,c,b,a]
private lemma v5 {R : Type*} [AddCommMonoid R] (f : Fin 12 → R) :
 ∑ k,f k=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11:=by simp[Fin.sum_univ_succ,add_assoc]
private lemma v1 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) :
 y5 a b c w mu = let b0:=(b:R);let d:=b0^4-1;let u:=b0*d*(-sym2 (a:R) b c-b0^2)
  let v:=b0*d*(b0+c);let q:=b0*d*((a*b*c:Rˣ):R)+(a:R)*b0^3*d
  ![u,v,q,0,(a:R)*b0^2*d,-((a:R)*b0^6),0,b0^2,2*b0*d*(mu*((w⁻¹:Rˣ):R))+d^2*((w:R)-a),q,v,u]:=by
 refine yT _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;all_goals (
  simp only[y5,Zo,vI,x8,QX,vecMul,dotProduct,v5];dsimp only[matW12_s1]
  simp only[Matrix.cons_val,xQ,e12,sym1,Fin.isValue,Fin.reduceEq,↓reduceIte];ring1)
private lemma v4 {R : Type*} [CommRing R] (a b c w : Rˣ) (mu : R) :
 yv a b c w mu = let b0:=(b:R);let c0:=(c:R);let d:=b0^4-1;let g:=b0+c0;let s2:=sym2 (a:R) b0 c0
  ![b0^2*c0*d*s2-b0*d-c0*d*(b0^3*c0+1),d*(b0^3*c0+1)-b0^2*c0*d*((a:R)+b0),
   b0*c0*d*(1-b0*((a*b*c:Rˣ):R)),0,b0^3*c0*g,-(c0*b0^4),0,-(b0^3*c0),
   (b0^2*g-b0^2*c0*d)*(mu*((w⁻¹:Rˣ):R))+b0*g*d*((w:R)-c0),
   b0^2*g*(((a*b*c:Rˣ):R)+b0^2*c0),b0^2*g*((a:R)+b0),-(b0^2*g*(b0^2+s2))]:=by
 refine yT _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;all_goals (
  simp only[yv,ZM,vI,x8,QX,vecMul,dotProduct,v5];dsimp only[matW12_s1]
  simp only[Matrix.cons_val,xQ,e12,sym1,Fin.isValue,Fin.reduceEq,↓reduceIte];ring1)
private lemma Qo {K : Type*} [Field K] {a b c w : Kˣ} {mu d : K}
 (hSC : VO a b c w mu d) (he7 : (a : K) * (b : K) ^ 3 = -1)
 (e : (b : K) ^ 4 - 1 ≠ 0) (hmu : mu ≠ 0) :
 let l:=Zo (b:K);let m:=y5 a b c w mu
 vecMul l (matW12_s0 a b c w mu a)=(c:K)•l∧ vecMul m (matW12_s1 a b c w mu a)=(c:K)•m∧
 vecMul l (matW12_t0 a b c w mu d a)=0∧ vecMul m (matW12_t0 a b c w mu d a)=0∧
 vecMul l (matW12_t1 a b c w mu d a)=0:=by
 intro l m;have t:(b:K)≠0:=b.ne_zero;have s:(c:K)≠0:=c.ne_zero
 obtain⟨ha,a_,_,_,hp,i',hw,w',hm,mw⟩:=yK hSC he7
 let n:K:=(b:K)⁻¹^5*(c:K)⁻¹^3*((c:K)-b)*((c:K)^3+(b:K)^7)*((c:K)^2+(b:K)^6)
 have hd:((b:K)^4-1)*d=n:=by
   have o:=hSC.2.2;rw[cubicPoly,hw,ha] at o
   exact vu (show -((b:K)⁻¹^13*(c:K)^4*((b:K)^2+b*c+c^2))≠0 from
    fun h0=>hmu (by rw[hm];linear_combination ((b:K)^4-1)*h0))
    (by rw[show -((b:K)⁻¹^13*(c:K)^4*((b:K)^2+b*c+c^2))*(((b:K)^4-1)*d)=mu*d by
      rw[hm];ring1,o];dsimp only[n];field_simp;ring1)
 have p:((b:K)^4-1)^2*d=((b:K)^4-1)*n:=by rw[sq,QT,hd]
 have r (k:Fin 12) (x wt:Fin 12->K) (h:∑ i,x i*wt i=0):vecMul x (fun i j=>e12 k (wt i) j)=0:=
   funext fun q=>by dsimp only[vecMul,dotProduct,e12];split_ifs;exacts[h,by simp]
 refine⟨?_,?_,r 0 _ _ ?_,r 0 _ _ ?_,r 8 _ _ ?_⟩
 · refine yT _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
   all_goals (
    dsimp only[l,Zo,matW12_s0,vecMul,dotProduct];simp only[xQ,x8,QX,v5]
    simp only[Matrix.cons_val,e12,Fin.isValue,Fin.reduceEq,↓reduceIte,Xc,Xb,Xd,Xe])
   all_goals first|ring1|(simp only[mw,sym1,sym2,hp,ha,a_];field_simp)
   all_goals ring1
 · dsimp only[m];rw[v1];refine yT _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;all_goals (
    dsimp only[matW12_s1,vecMul,dotProduct];rw[v5]
    simp only[xQ,x8,QX,e12,Matrix.cons_val,Fin.isValue,Fin.reduceEq,↓reduceIte,
   Xc,Xb,Xd,Xe]
    first|done|ring1|(simp only[mw,sym1,sym2,hp,hw,ha,a_];field_simp;first|done|ring1))
 · dsimp only[l,Zo,vecW12_t0]
   simp only[v5,Fin.isValue,vZ,V0,Matrix.cons_val,Xb,Xc,Xd,Xe,hw,w',ha,a_];field_simp;ring1
 · dsimp only[m];rw[v1,v5];dsimp only[vecW12_t0,Matrix.cons_val,Fin.isValue]
   rw[show (b:K)*((b:K)^4-1)*(-sym2 (a:K) b c-(b:K)^2)*d=
    (b:K)*(-sym2 (a:K) b c-(b:K)^2)*n by rw[←hd];ring1]
   simp only[n,sym1,sym2,hp,i',hw,w',ha,a_,hm];field_simp;ring1
 · dsimp only[l,Zo,vecW12_t1]
   simp only[v5,Fin.isValue,vZ,V0,Matrix.cons_val,Xb,Xc,Xd,Xe,p]
   simp only[n,sym1,sym2,hp,i',hw,w',ha,a_,hm];field_simp;ring1
private lemma Qb {K : Type*} [Field K] {a b c w : Kˣ} {mu d : K}
 (hSC : VO a b c w mu d) (he7 : (a : K) * (b : K) ^ 3 = -1) :
 vecMul (y5 a b c w mu) (matW12_s0 a b c w mu a)= (-((a:K)*c))•Zo (b:K)+(a:K)•y5 a b c w mu:=by
 have h:(b:K)≠0:=b.ne_zero;have g:(c:K)≠0:=c.ne_zero;obtain⟨ha,a_,_,_,hp,i',hw,w',hm,mw⟩:=yK hSC he7
 rw[v1];refine yT _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;all_goals (
  dsimp only[Zo,matW12_s0,vecMul,dotProduct];rw[v5]
  simp only[xQ,x8,QX,e12,Matrix.cons_val,Fin.isValue,Fin.reduceEq,↓reduceIte,Xc,
   Xb,Xd,Xe]
  first|done|ring1|(simp only[mw,sym1,sym2,hp,i',hw,ha,a_];field_simp;first|done|ring1))
private lemma Qt {K : Type*} [Field K] {a b c w : Kˣ} {mu d : K}
 (hSC : VO a b c w mu d) (he7 : (a : K) * (b : K) ^ 3 = -1) (hmu : mu ≠ 0) :
 let g:=ZM (b:K) c
 vecMul g (matW12_t0 a b c w mu d c)=0∧ vecMul g (matW12_t1 a b c w mu d c)=0∧
 ∑ i,g i*vecW12_t0 a b c w mu d c (w12Flip i)=0∧ vecMul g (matW12_s0 a b c w mu c)=(a:K)•g∧
 vecMul g (matW12_s2 a b c w mu c)=(c:K)•g:=by
 intro g;have t:(b:K)≠0:=b.ne_zero;have s:(c:K)≠0:=c.ne_zero
 obtain⟨ha,_,_,c_,hp,i',hw,w',hm,mw⟩:=yK hSC he7
 let l:K:=(b:K)⁻¹^5*(c:K)⁻¹^3*((c:K)-b)*((c:K)^3+(b:K)^7)*((c:K)^2+(b:K)^6)
 have hd:((b:K)^4-1)*d=l:=by
   have m:=hSC.2.2;rw[cubicPoly,hw,ha] at m
   exact vu (show -((b:K)⁻¹^13*(c:K)^4*((b:K)^2+b*c+c^2))≠0 from
    fun h0=>hmu (by rw[hm];linear_combination ((b:K)^4-1)*h0))
    (by rw[show -((b:K)⁻¹^13*(c:K)^4*((b:K)^2+b*c+c^2))*(((b:K)^4-1)*d)=mu*d by
      rw[hm];ring1,m];dsimp only[l];field_simp;ring1)
 have o (x:K):((b:K)^4-1)*x*d=l*x:=by rw[mul_right_comm,hd]
 have n (x:K):x*((b:K)^4-1)*d=x*l:=by rw[QT,hd]
 have p (k:Fin 12):w12Flip k=![11,10,9,6,4,5,3,7,8,2,1,0] k:=rfl
 have r (k:Fin 12) (x wt:Fin 12->K) (h:∑ i,x i*wt i=0):vecMul x (fun i j=>e12 k (wt i) j)=0:=
   funext fun q=>by dsimp only[vecMul,dotProduct,e12];split_ifs;exacts[h,by simp]
 refine⟨r 0 _ _ ?_,r 8 _ _ ?_,?_,?_,?_⟩
 · dsimp only[g,ZM,vecW12_t0]
   simp only[v5,Fin.isValue,vZ,V0,Matrix.cons_val,o,l,sym1,sym2,hp,hw,w',ha,c_,
  hm];field_simp;ring1
 · dsimp only[g,ZM,vecW12_t1]
   simp only[v5,Fin.isValue,vZ,V0,Matrix.cons_val,n,l,sym1,sym2,hp,i',hw,w',ha,c_,
  hm];field_simp;ring1
 · dsimp only[g,ZM,vecW12_t0]
   simp only[v5,p,Fin.isValue,vZ,V0,Matrix.cons_val,hw,w',ha,c_];field_simp;ring1
 · refine yT _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
   all_goals (
    dsimp only[g,ZM,matW12_s0,vecMul,dotProduct];simp only[xQ,x8,QX,v5]
    simp only[Matrix.cons_val,e12,Fin.isValue,Fin.reduceEq,↓reduceIte,Xc,Xb,Xd,Xe])
   all_goals first|ring1|(simp only[mw,sym1,sym2,hp,hw,ha,c_];field_simp)
   all_goals ring1
 · refine yT _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
   all_goals (
    dsimp only[g,ZM,matW12_s2,vecMul,dotProduct];simp only[xD,x8,QX,v5,p]
    simp only[Matrix.cons_val,Fin.isValue,matW12_s0,xQ,e12,Fin.reduceEq,↓reduceIte,Xc,Xb,Xd,Xe])
   all_goals first|ring1|(simp only[mw,sym1,sym2,hp,ha,c_];field_simp)
   all_goals ring1
private lemma Q5 {K : Type*} [Field K] {a b c w : Kˣ} {mu d : K}
 (hSC : VO a b c w mu d) (he7 : (a : K) * (b : K) ^ 3 = -1) :
 vecMul (yv a b c w mu) (matW12_s1 a b c w mu c)=(a:K)•yv a b c w mu:=by
 have h:(b:K)≠0:=b.ne_zero;have g:(c:K)≠0:=c.ne_zero;obtain⟨ha,_,_,c_,hp,_,hw,_,_,mw⟩:=yK hSC he7
 rw[v4];refine yT _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;all_goals (
  dsimp only[matW12_s1,vecMul,dotProduct];rw[v5]
  simp only[xQ,x8,QX,e12,Matrix.cons_val,Fin.isValue,Fin.reduceEq,↓reduceIte,Xc,
   Xb,Xd,Xe]
  first|done|ring1|(simp only[mw,sym1,sym2,hp,hw,ha,c_];field_simp;first|done|ring1))
private lemma v9 {K : Type*} [Field K] {a b c w : Kˣ} {mu d : K}
 (hSC : VO a b c w mu d) (he7 : (a : K) * (b : K) ^ 3 = -1) :
 vecMul (yv a b c w mu) (matW12_s0 a b c w mu c)= (-((a:K)*c))•ZM (b:K) c+(c:K)•yv a b c w mu:=by
 have h:(b:K)≠0:=b.ne_zero;have g:(c:K)≠0:=c.ne_zero;obtain⟨ha,_,_,c_,hp,i',hw,_,_,mw⟩:=yK hSC he7
 rw[v4];refine yT _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;all_goals (
  dsimp only[ZM,matW12_s0,vecMul,dotProduct];rw[v5]
  simp only[xQ,x8,QX,e12,Matrix.cons_val,Fin.isValue,Fin.reduceEq,↓reduceIte,Xc,
   Xb,Xd,Xe]
  first|done|ring1|(simp only[mw,sym1,sym2,hp,i',hw,ha,c_];field_simp;first|done|ring1))
private lemma Qv {K : Type*} [Field K] {a b c w : Kˣ} {mu d : K}
 (hSC : VO a b c w mu d) (he7 : (a : K) * (b : K) ^ 3 = -1)
 (l : (b : K) ^ 4 - 1 ≠ 0) (hmu : mu ≠ 0) :
 let v:Fin 2->Fin 12->K:= ![Zo (b:K),y5 a b c w mu]
 let u:Fin 3->Fin 12->K:= ![ZM (b:K) c,yv a b c w mu,YG a b c w mu]
 let ρa:=ze hSC a (zd (a:K) b c);let ρc:=ze hSC c (zc (a:K) b c)
 let Ra:=span K (Set.range v);let Rc:=span K (Set.range u)
 (∀ x,∀ z∈Ra,vecMul z (ρa x)∈Ra)∧ (∀ i,∀ z∈Ra,vecMul z (ρa (τ K 4 a b c w mu d i))=0)∧
 (∀ z∈Ra,vecMul z (zj hSC a (zd (a:K) b c))=0)∧ (∀ x,∀ z∈Rc,vecMul z (ρc x)∈Rc)∧
 (∀ i,∀ z∈Rc,vecMul z (ρc (τ K 4 a b c w mu d i))=0)∧
 (∀ z∈Rc,vecMul z (zj hSC c (zc (a:K) b c))=0):=by
 intro v u ρa ρc Ra Rc;obtain⟨a0,a1,t0,t1,t2⟩:=Qo hSC he7 l hmu;have H:=Qb hSC he7
 have O:vecMul (v 1) (matW12_t1 a b c w mu d a)=0:=by
  have u5:matW12_s1 a b c w mu a*matW12_t1 a b c w mu d a=
      (w:K)•matW12_t1 a b c w mu d a:=by
    have e:=xw ρa (Zi (R:=K) (n:=4) 1);simp only[ρa,ze,xl,V8,zF,zp] at e;exact e
  change vecMul (vecMul (Zo (b:K)) (matW12_s1 a b c w mu a)-(a:K)•Zo (b:K)) _=0
  rw[sub_vecMul,vW,V1,u5,vecMul_smul,t2,smul_zero,smul_zero,xT]
 obtain⟨b0,b1,b2,c0,c2⟩:=Qt hSC he7 hmu;have o:=Q5 hSC he7;have J:=v9 hSC he7
 have V (f:Fin 12->K):∑ k,f k=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11:=by
  simp[Fin.sum_univ_succ];ring1
 have wf (k:Fin 12):w12Flip k=![11,10,9,6,4,5,3,7,8,2,1,0] k:=rfl
 have G (k:Fin 2):(fun i=>v k (w12Flip i))=v k:=by
  fin_cases k
  · ext i;change Zo (b:K) (w12Flip i)=Zo (b:K) i;fin_cases i<;>simp[Zo,w12Flip]
  · ext i;change y5 a b c w mu (w12Flip i)=y5 a b c w mu i;rw[v1];fin_cases i<;>rfl
 have N (k:Fin 2) (M:Matrix (Fin 12) (Fin 12) K) (y:Fin 12->K)
    (hy:(fun i=>y (w12Flip i))=y) (h:vecMul (v k) M=y):
    vecMul (v k) (M.submatrix w12Flip w12Flip)=y:=funext fun q=>by
  have hq:=(xx h (w12Flip q)).trans (xx hy q);rw[←hq];dsimp only[vecMul,dotProduct]
  exact sum_equiv (Involutive.toPerm w12Flip zx) _ _
    fun i=>by simp[Involutive.toPerm,congrFun (G k) i]
 have E (i:Fin 3):vecMul (u 0) (ρc (τ K 4 a b c w mu d i))=0:=by
  fin_cases i<;>simp only[ρc,ze,zp,matW12_t,matW12_t2,Fin.isValue]
  exacts[b0,b1,funext fun q=>by
    dsimp only[matW12_t0,Matrix.submatrix_apply,vecMul,dotProduct,e12]
    split_ifs;exacts[b2,by simp]]
 have Q:vecMul (v 0) (matW12_s1 a b c w mu a)=(a:K)•v 0+v 1:=by ext;simp[v,y5]
 have F (k:Fin 2):v k∈Ra:=QZ ⟨k,rfl⟩
 have P (k:Fin 2):vecMul (v k) (matW12_t0 a b c w mu d a)=0:=by
  fin_cases k;exacts[t0,t1]
 have Z (k:Fin 2):vecMul (v k) (matW12_t1 a b c w mu d a)=0:=by
  fin_cases k;exacts[t2,O]
 obtain⟨j1,j2,j3⟩:=qN hSC a (zd (a:K) b c) v
  (fun i k=>by
    fin_cases i<;>fin_cases k<;>simp only[matW12_s,matW12_s2]
    exacts[a0▸Ra.smul_mem _ (F 0),H▸Ra.add_mem (Ra.smul_mem _ (F 0)) (Ra.smul_mem _ (F 1)),
      Q▸Ra.add_mem (Ra.smul_mem _ (F 0)) (F 1),a1▸Ra.smul_mem _ (F 1),
      (N 0 _ _ (funext fun i=>xw ((c:K)* ·) (xx (G 0) i)) a0)▸
        Ra.smul_mem _ (F 0),(N 1 _ _ (funext fun i=>congrArg₂ (·+·) (xw (-((a:K)*c)* ·)
        (xx (G 0) i)) (xw ((a:K)* ·) (xx (G 1) i))) H)▸
        Ra.add_mem (Ra.smul_mem _ (F 0)) (Ra.smul_mem _ (F 1))])
  (fun i k=>by
    fin_cases i<;>simp only[ze,zp,matW12_t,matW12_t2]
    exacts[P k,Z k,N k _ 0 rfl (P k)])
 have s:vecMul (u 0) (matW12_s1 a b c w mu c)=(c:K)•u 0+u 1:=by ext;simp[u,yv]
 have m:vecMul (u 1) (matW12_s2 a b c w mu c)=(c:K)•u 1+u 2:=by ext;simp[u,YG]
 have ms0:matW12_s a b c w mu c 0=matW12_s0 a b c w mu c:=rfl
 have ms1:matW12_s a b c w mu c 1=matW12_s1 a b c w mu c:=rfl
 have ms2:matW12_s a b c w mu c 2=matW12_s2 a b c w mu c:=rfl
 have u00:vecMul (u 0) (matW12_s0 a b c w mu c)=(a:K)•u 0:=c0
 have u20:vecMul (u 0) (matW12_s2 a b c w mu c)=(c:K)•u 0:=c2
 have u11:vecMul (u 1) (matW12_s1 a b c w mu c)=(a:K)•u 1:=o
 have ρs (g:Fin 3):ρc (σ K 4 a b c w mu d g)=matW12_s a b c w mu c g:=by
  simp only[ρc,ze,zF]
 have L (i j:Fin 3) (h:@AdjIdx 4 i j):
    matW12_s a b c w mu c i*matW12_s a b c w mu c j*matW12_s a b c w mu c i=
    matW12_s a b c w mu c j*matW12_s a b c w mu c i*matW12_s a b c w mu c j:=by
  simpa only[xl,ρs] using xw ρc (braid_rel (R:=K) (n:=4) h)
 have u10:vecMul (u 1) (matW12_s0 a b c w mu c)=(-((a:K)*c))•u 0+(c:K)•u 1:=J
 have U:vecMul (u 2) (matW12_s0 a b c w mu c)=(c:K)•u 2:=by
  have u6:matW12_s0 a b c w mu c*matW12_s2 a b c w mu c=
      matW12_s2 a b c w mu c*matW12_s0 a b c w mu c:=by
    simpa only[xl,ρs,ms0,ms2] using
      xw ρc (braid_comm (R:=K) (n:=4) (i:=0) (j:=2) (by decide))
  change vecMul (vecMul (u 1) (matW12_s2 a b c w mu c)-(c:K)•u 1) _=_
  rw[sub_vecMul,vW,V1,←u6,←V1,u10,vL,vW,vW,u20,m];module
 have r:vecMul (u 2) (matW12_s1 a b c w mu c)=(-((a:K)*c))•u 1+(c:K)•u 2:=by
  have h:=xw (vecMul (u 0)) (L 1 2 (VC rfl))
  dsimp only[matW12_s] at h;simp only[←V1,s,m,u20,u11,vL,vW,vH,vK] at h
  ext q;have hq:=xx h q;simp only[xQ,x8,QX] at hq ⊢;linear_combination hq
 have T:vecMul (u 2) (matW12_s2 a b c w mu c)=(a:K)•u 2:=by
  have h:=xw (vecMul (u 1)) (L 1 2 (VC rfl))
  dsimp only[matW12_s] at h;simp only[←V1,m,r,u11,vL,vW,vH,vK] at h
  ext q;exact vu c.ne_zero (by
   have hq:=xx h q;simp only[xQ,x8,QX] at hq ⊢;linear_combination -hq)
 have p (z:Fin 12->K) (g i:Fin 3) (q:Kˣ) (hi:vecMul z (matW12_s a b c w mu c i)=(q:K)•z)
    (hg:vecMul z (ρc (τ K 4 a b c w mu d g))=0) (ha:@AdjIdx 4 i g):
    vecMul (vecMul z (matW12_s a b c w mu c g)) (ρc (τ K 4 a b c w mu d i))=0:=by
  have hv:vecMul z (ρc (σInv K 4 a b c w mu d i))=((q⁻¹:Kˣ):K)•z:=by
   have h1:=xw (fun y=>vecMul y (ρc (σInv K 4 a b c w mu d i))) hi.symm
   simpa only[←ρs i,V1,←xl,zl,vN,vecMul_one,vW,vK,q.inv_mul,vF] using
    xw (((q⁻¹:Kˣ):K)• ·) h1
  rw[←ρs g,V1,←xl,←ZO ha,xl,xl,←V1,←V1,hv,vW,hg,smul_zero,Matrix.zero_vecMul]
 have pq (z:Fin 12->K) (g:Fin 3) (hg:vecMul z (ρc (τ K 4 a b c w mu d g))=0):
    vecMul (vecMul z (matW12_s a b c w mu c g)) (ρc (τ K 4 a b c w mu d g))=0:=by
  rw[←ρs g,V1,←xl,Zi,V8,vecMul_smul,hg,smul_zero]
 have pf (z:Fin 12->K) (g i:Fin 3) (hg:vecMul z (ρc (τ K 4 a b c w mu d i))=0) (hf:@FarIdx 4 g i):
    vecMul (vecMul z (matW12_s a b c w mu c g)) (ρc (τ K 4 a b c w mu d i))=0:=by
  rw[←ρs g,V1,←xl,zN hf,xl,←V1,hg,Matrix.zero_vecMul]
 have t (i:Fin 3):vecMul (u 1) (ρc (τ K 4 a b c w mu d i))=0:=by
  change vecMul (vecMul (u 0) (matW12_s a b c w mu c 1)-(c:K)•u 0) _=0
  rw[sub_vecMul,vW,E i,smul_zero,xT];fin_cases i
  exacts[p (u 0) 1 0 a (ms0.symm▸u00) (E 1) (Or.inl rfl),pq (u 0) 1 (E 1),
   p (u 0) 1 2 c (ms2.symm▸u20) (E 1) (Or.inr rfl)]
 have W (i:Fin 3):vecMul (u 2) (ρc (τ K 4 a b c w mu d i))=0:=by
  change vecMul (vecMul (u 1) (matW12_s a b c w mu c 2)-(c:K)•u 1) _=0
  rw[sub_vecMul,vW,t i,smul_zero,xT];fin_cases i
  exacts[pf (u 1) 2 0 (t 0) (Or.inr (by decide)),p (u 1) 2 1 a (ms1.symm▸u11) (t 2) (Or.inl rfl),
   pq (u 1) 2 (t 2)]
 have u' (k:Fin 3):u k∈Rc:=QZ ⟨k,rfl⟩
 obtain⟨k1,k2,k3⟩:=qN hSC c (zc (a:K) b c) u
  (fun i k=>by
    fin_cases i<;>fin_cases k<;>dsimp only[matW12_s]
    exacts[c0▸Rc.smul_mem _ (u' 0),J▸Rc.add_mem (Rc.smul_mem _ (u' 0)) (Rc.smul_mem _ (u' 1)),
      U▸Rc.smul_mem _ (u' 2),s▸Rc.add_mem (Rc.smul_mem _ (u' 0)) (u' 1),o▸Rc.smul_mem _ (u' 1),
      r▸Rc.add_mem (Rc.smul_mem _ (u' 1)) (Rc.smul_mem _ (u' 2)),
      c2▸Rc.smul_mem _ (u' 0),m▸Rc.add_mem (Rc.smul_mem _ (u' 1)) (u' 2),
      T▸Rc.smul_mem _ (u' 2)])
  (fun i k=>by fin_cases k;exacts[E i,t i,W i])
 exact⟨j1,j2,j3,k1,k2,k3⟩
private structure E7CellCarrier (K : Type*) where
 vec:Fin 12->K
private abbrev VW := @E7CellCarrier.mk
open QuarticTangleAlgebra Polynomial Complex Function Finset Fintype LinearMap
 FreeAlgebra RingQuot IsLocalization
/-- Theorem 3a (Universal `E_7` radical drop and non-semisimplicity of `T_4(K)`). -/
theorem e7_hypersurface_radical_and_nonsemisimple (K : Type*) [Field K]
   {a b c w : Kˣ} {mu delta : K} (hSC : IsSelfConsistent a b c w mu delta)
   (he7 : (a : K) * (b : K) ^ 3 = -1) (hb4 : (b : K) ^ 4 ≠ 1) (hbc : (b : K) + c ≠ 0)
   (hmu : mu ≠ 0) :
   Module.finrank K (QuarticTangleAlgebra K 4 a b c w mu delta) = 1096 ∧
     (gramW12 a b c w mu delta a).rank ≤ 10 ∧
     ((c : K) ≠ a → (gramW12 a b c w mu delta c).rank ≤ 9) ∧
     ¬ IsSemisimpleRing (QuarticTangleAlgebra K 4 a b c w mu delta) := by
 have h:(b:K)^4-1≠0:=sub_ne_zero.mpr hb4;obtain⟨hRa_st,hRa_t,hRa_G,_,_,hRc_G⟩:=Qv hSC he7 h hmu
 let v:Fin 2->Fin 12->K:= ![Zo (b:K),y5 a b c w mu]
 let u:Fin 3->Fin 12->K:= ![ZM (b:K) c,yv a b c w mu,YG a b c w mu]
 have l:(b:K)≠0:=b.ne_zero;have T:(c:K)≠0:=c.ne_zero
 have d:(a:K)= -((b:K)⁻¹^3):=by field_simp;linear_combination he7
 have e:∀ f:Fin 12->K,∑ i:Fin 12,f i=
   f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11:=fun f=>by
  simp[Fin.sum_univ_succ];ring1
 have u7:xE K v:=by
  refine linearIndependent_iff.mpr fun g hg k=> ?_
  have h11:=xx hg 11;have un:=xx hg 10
  have Y:(((a*b*c)⁻¹:Kˣ):K)= -((b:K)^2*(c:K)⁻¹):=
   z8 (a*b*c) (by
     rw[(a*b*c).mul_inv,xR,xR,d];field_simp)
  have o:v 1 11= -((b:K)⁻¹^2*((b:K)+c)*((b:K)^4-1)^2):=by
   change y5 a b c w mu 11=_;simp only[y5,Zo,vI,x8,QX,vecMul,dotProduct,e]
   simp only[matW12_s1,xQ,e12,Fin.isValue,Fin.reduceEq,vZ,V0,
     Matrix.cons_val,↓reduceIte,Xc,Xd,Xe,hSC.2.1,canonicalMu,sym1,sym2,Zc hSC,Y,xR,d]
   field_simp;ring1
  have p:v 0 11=0:=by simp[v,Zo]
  have t:v 0 10=(b:K)*((b:K)^4-1):=by simp[v,Zo]
  have hg1:g 1=0:=(mul_eq_zero.mp (by
   simpa[Fin.sum_univ_two,p] using h11)).resolve_right (by
     rw[o];exact neg_ne_zero.mpr (V9
       (V9 (pow_ne_zero 2 (inv_ne_zero l)) hbc) (pow_ne_zero 2 h)))
  have hg0:g 0=0:=(mul_eq_zero.mp (by
   simpa[Fin.sum_univ_two,hg1,t] using un)).resolve_right (V9 l h)
  fin_cases k<;>assumption
 have j:∀(G:Matrix (Fin 12) (Fin 12) K) {m:ℕ} (f:Fin m->Fin 12->K),
   xE K f->(∀ k,vecMul (f k) G=0)->G.rank≤12-m:=by
  intro G m f hli hker;rw[←Matrix.rank_transpose,Matrix.rank]
  have W:span K (Set.range f)≤LinearMap.ker G.transpose.mulVecLin:=by
   rw[Submodule.span_le];rintro _ ⟨k,rfl⟩
   change G.transpose.mulVec (f k)=0;rw[Matrix.mulVec_transpose];exact hker k
  have us:m≤finrank K (LinearMap.ker G.transpose.mulVecLin):=by
   have :=finrank_mono W;rwa[finrank_span_eq_card hli,XB] at this
  have uc:=finrank_range_add_finrank_ker G.transpose.mulVecLin;rw[Module.finrank_pi,XB] at uc;omega
 have Q:(c:K)≠a->(zj hSC c (zc (a:K) b c)).rank≤9:=fun ca=>by
  have hh:(b:K)^3*c+1≠0:=fun h0=>
   ca (by rw[d];field_simp;linear_combination h0)
  have ul:((c⁻¹:Kˣ):K)=(c:K)⁻¹:=z8 c (by rw[c.mul_inv,mul_inv_cancel₀ T])
  have Z:(((a*b*c)⁻¹:Kˣ):K)= -((b:K)^2*(c:K)⁻¹):=
   z8 (a*b*c) (by
     rw[(a*b*c).mul_inv,xR,xR,d];field_simp)
  have u8:xE K u:=by
   refine linearIndependent_iff.mpr fun g hg k=> ?_
   have h7:=xx hg 7;have h11:=xx hg 11;have h0:=xx hg 0
   have u6:mu*((w⁻¹:Kˣ):K)=(b:K)⁻¹^7*c*
       (b^6+b^5*c+b^4*c^2-b^2-b*c-c^2):=by
     rw[Zc hSC,hSC.2.1,canonicalMu,Z,sym1,sym2];simp only[d];field_simp;ring1
   have L:u 1 7= -((b:K)^3*c):=by
     change yv a b c w mu 7=_
     simp only[yv,ZM,vI,x8,QX,vecMul,dotProduct,e]
     simp only[matW12_s1,xQ,e12,Fin.isValue,Fin.reduceEq,vZ,V0,
       Matrix.cons_val,↓reduceIte];ring1
   have J:u 2 7=0:=by
     change YG a b c w mu 7=0;have wf (k:Fin 12):w12Flip k=![11,10,9,6,4,5,3,7,8,2,1,0] k:=rfl
     simp only[YG,yv,ZM,xQ,vI,x8,QX,vecMul,dotProduct,e,matW12_s2,matW12_s1,Fin.isValue]
     dsimp only[submatrix_apply];simp only[wf,Matrix.cons_val,matW12_s0,xQ,e12,Fin.isValue,
       Fin.reduceEq,↓reduceIte,Xc,Xb,Xd,Xe,xT];ring1
   have z:u 2 11=(b:K)⁻¹^3*c*((b:K)^4-1)*((b:K)^3*c+1):=by
     change YG a b c w mu 11=_;have wf (k:Fin 12):w12Flip k=![11,10,9,6,4,5,3,7,8,2,1,0] k:=rfl
     simp only[YG,yv,ZM,xQ,vI,x8,QX,vecMul,dotProduct,e,matW12_s2,matW12_s1,Fin.isValue]
     dsimp only[submatrix_apply];simp only[wf,Matrix.cons_val,matW12_s0,xQ,e12,Fin.isValue,
       Fin.reduceEq,↓reduceIte,Xc,Xb,Xd,Xe,xT]
     rw[u6,hSC.1,ul,Z,sym1,sym2]
     simp only[x6,xR,d];field_simp;ring1
   have O:u 0 7=0:=by simp[u,ZM]
   have E:u 0 11=0:=by simp[u,ZM]
   have P:u 0 0=((b:K)^4-1)*((b:K)^3*c+1):=by simp[u,ZM]
   have hg1:g 1=0:=(mul_eq_zero.mp (by
     simpa[vG,O,J] using h7)).resolve_right (by
       rw[L];exact neg_ne_zero.mpr (V9 (pow_ne_zero 3 l) T))
   have uf:g 2=0:=(mul_eq_zero.mp (by
     simpa[vG,hg1,E] using h11)).resolve_right (by
       rw[z];exact V9 (V9 (V9
        (pow_ne_zero 3 (inv_ne_zero l)) T) h) hh)
   have hg0:g 0=0:=(mul_eq_zero.mp (by
     simpa[vG,hg1,uf,P] using h0)).resolve_right (V9 h hh)
   fin_cases k<;>assumption
  exact j _ u u8 fun k=>hRc_G _ (QZ ⟨k,rfl⟩)
 have u5: ¬IsSemisimpleRing (VH K 4 a b c w mu delta):=by
  intro hss;let A:=VH K 4 a b c w mu delta;let ρa:=ze hSC a (zd
   (a:K) b c)
  let _:AddCommGroup (E7CellCarrier K):=
   { add:=fun x y=>⟨x.1+y.1⟩,zero:=⟨0⟩,neg:=fun x=>⟨-x.1⟩,
     sub:=fun x y=>⟨x.1-y.1⟩,nsmul:=fun n x=>⟨n•x.1⟩,zsmul:=fun n x=>⟨n•x.1⟩,
     add_assoc:=fun _ _ _=>xw VW (add_assoc _ _ _),zero_add:=fun _=>xw VW (Xe _),
     add_zero:=fun _=>xw VW (Xd _),add_comm:=fun _ _=>xw VW (add_comm _ _),
     neg_add_cancel:=fun _=>xw VW (neg_add_cancel _),
     sub_eq_add_neg:=fun _ _=>xw VW (sub_eq_add_neg _ _),nsmul_zero:=fun _=>xw VW (zero_nsmul _),
     nsmul_succ:=fun n x=>xw VW (succ_nsmul x.1 n),zsmul_zero':=fun _=>xw VW (zero_zsmul _),
     zsmul_succ':=fun n x=>xw VW (SubNegMonoid.zsmul_succ' n x.1),
     zsmul_neg':=fun n x=>xw VW (SubNegMonoid.zsmul_neg' n x.1)}
  let _:Module A (E7CellCarrier K):=
   { smul:=fun x m=>⟨vecMul m.1 (ρa (z7 x))⟩
     one_smul:=fun _=>xw VW
       (by rw[zH,vN,vecMul_one])
     mul_smul:=fun _ _ _=>xw VW
       (by rw[zg,xl,←V1];rfl)
     smul_zero:=fun _=>xw VW (Matrix.zero_vecMul _)
     smul_add:=fun _ _ _=>xw VW (vL _ _ _)
     add_smul:=fun _ _ _=>xw VW
       (by rw[zU,xm,vecMul_add];rfl)
     zero_smul:=fun _=>xw VW
       (by rw[Z4,vO,Matrix.vecMul_zero])}
  let Ra:=span K (Set.range v)
  let N:Submodule A (E7CellCarrier K):=
   { carrier:={m|m.1∈Ra},add_mem':=fun hx hy=>Ra.add_mem hx hy,
     zero_mem':=Ra.zero_mem,smul_mem':=fun _ {_} hm=>hRa_st _ _ hm}
  have :IsSemisimpleModule A (E7CellCarrier K):=inferInstance
  obtain⟨C,hC⟩:=ComplementedLattice.exists_isCompl N
  rcases Submodule.mem_sup.mp (show (⟨e12 8 (1:K)⟩:E7CellCarrier K)∈N ⊔ C from
   hC.sup_eq_top.symm▸trivial) with ⟨r,hr,y,hy,hry⟩
  let F:A:=τ K 4 a b c w mu delta 0
  have uk:(⟨e12 0 (1:K)⟩:E7CellCarrier K)∈C:=by
   have :=xw (F• ·) hry
   have ue:F•r=0:=xw VW
     (by simpa[F,zE] using hRa_t 0 r.1 hr)
   have um:F•(⟨e12 8 (1:K)⟩:E7CellCarrier K)=⟨e12 0 1⟩:=
     xw VW (by
       change vecMul (e12 8 1) (ρa (z7 F))=e12 0 1
       rw[show ρa (z7 F)=matW12_t0 a b c w mu delta a by
        simp[ρa,F,zE,ze,zp,matW12_t];rfl,zs,vF];rfl)
   rw[vH,ue,Xe,um] at this;exact this▸C.smul_mem F hy
  have uj:∀ i:Fin 12,(⟨e12 i (1:K)⟩:E7CellCarrier K)∈C:=fun i=>by
   have :z7 (cellWord12 K a b c w mu delta i)•
       (⟨e12 0 (1:K)⟩:E7CellCarrier K)=⟨e12 i 1⟩:=
     xw VW (by
       change vecMul (e12 0 1) (ρa (z7 _))=_;rw[Z7,zs,vF]
       exact Zy hSC a _ i)
   exact this▸C.smul_mem _ uk
  have U:(⟨v 0⟩:E7CellCarrier K)∈C:=by
   have V:∀(s:Finset (Fin 12)) (f:Fin 12->Fin 12->K),
       (∑ i∈s,(⟨f i⟩:E7CellCarrier K))=⟨∑ i∈s,f i⟩:=fun s f=>by
     induction s using Finset.induction_on with
  |empty=>rfl
  |insert i s hi ih=>rw[Finset.sum_insert hi,Finset.sum_insert hi,ih];rfl
   have u9:(⟨v 0⟩:E7CellCarrier K)=
       ∑ i:Fin 12,aM K A (v 0 i)•(⟨e12 i (1:K)⟩:E7CellCarrier K):=by
     have ud:∀(r0:K) (m:E7CellCarrier K),aM K A r0•m=⟨r0•m.1⟩:=
       fun r0 m=>xw VW (by
        rw[QU,zT,zH,V8,vN,vecMul_smul,vecMul_one])
     simp_rw[ud];rw[V];congr 1;ext q;simp[e12]
   rw[u9];exact Submodule.sum_mem C fun i _=>C.smul_mem _ (uj i)
  have H:(⟨v 0⟩:E7CellCarrier K)=0:=(Submodule.mem_bot A).mp (hC.inf_eq_bot▸⟨QZ ⟨0,rfl⟩,U⟩)
  exact V9 l h (by
   have h0:v 0=0:=xw E7CellCarrier.vec H
   simpa[v,Zo,e12] using xx h0 10)
 exact⟨(quarticTangle4_free_basis K hSC).2.2.2 inferInstance,(zZ hSC a (zd _ _ _)).symm▸
   j _ v u7 fun k=>hRa_G _ (QZ ⟨k,rfl⟩),
  fun ca=>(zZ hSC c (zc _ _ _)).symm▸Q ca,u5⟩
private def QO : List (List ℕ) :=
 [[25,30,23,32,32,36,23,36,17,29],[30,15,22,34,0,6,21,21,36,6],[23,22,26,35,1,4,31,15,29,11],
  [32,34,35,17,28,27,11,27,11,30],[32,0,1,28,11,20,4,26,33,17],[36,6,4,27,20,20,26,2,26,17],
  [23,21,31,11,4,26,26,17,34,30],[36,21,15,27,26,2,17,30,14,34],
  [17,36,29,11,33,26,34,14,10,26],[29,6,11,30,17,17,30,34,26,4]]
private def QL : List (List ℕ) :=
 [[6,35,27,20,11,26,18,0,16,25,23,9],[35,24,5,22,0,28,5,23,9,14,36,23],
  [27,5,33,1,15,21,12,19,18,21,14,25],[20,22,1,24,18,6,15,5,20,12,5,18],
  [11,0,15,18,4,6,18,22,27,15,0,11],[26,28,21,6,6,14,6,36,4,21,28,26],
  [18,5,12,15,18,6,24,5,20,1,22,20],[0,23,19,5,22,36,5,34,32,19,23,0],
  [16,9,18,20,27,4,20,32,3,18,9,16],[25,14,21,12,15,21,1,19,18,33,5,27],
  [23,36,14,5,0,28,22,23,9,5,24,35],[9,23,25,18,11,26,20,0,16,27,35,6]]
private def QR : List (List ℕ) :=
 [[7,21,27,8,33,17,18,34,8],[21,34,10,25,29,13,36,8,5],[27,10,32,4,36,28,23,32,1],
  [8,25,4,22,29,33,36,25,14],[33,29,36,29,9,27,27,32,20],[17,13,28,33,27,20,22,29,15],
  [18,36,23,36,27,22,9,18,9],[34,8,32,25,32,29,18,11,0],[8,5,1,14,20,15,9,0,18]]
private def QF : Matrix (Fin 4) (Fin 4) (ZMod 37) :=
 zb 37 [[26,5,5,7],[5,17,3,5],[5,3,17,5],[7,5,5,26]]
private def qF : Fin 9 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 7, 9]
/-- Invertible parameter `a = 23` in `(ZMod 37)ˣ` with `a b³ = -1`. -/
def u37_a : (ZMod 37)ˣ := ⟨23, 29, rfl, rfl⟩
/-- Invertible parameter `b = 2` in `(ZMod 37)ˣ` on the `E₇` hypersurface. -/
def u37_b : (ZMod 37)ˣ := ⟨2, 19, rfl, rfl⟩
/-- Invertible parameter `c = 3` in `(ZMod 37)ˣ` on the `E₇` hypersurface. -/
def u37_c : (ZMod 37)ˣ := ⟨3, 25, rfl, rfl⟩
/-- Invertible framing `w = (a b c)³ = 10` in `(ZMod 37)ˣ` at `(23, 2, 3)`. -/
def u37_w : (ZMod 37)ˣ := ⟨36, 36, rfl, rfl⟩
private lemma yS : VO u37_a u37_b u37_c u37_w (15 : ZMod 37) (3 : ZMod 37) :=
 ⟨by decide,by decide,by decide⟩
private lemma uH : (zj yS u37_a (zd _ _ _)).submatrix (fun i:Fin 10=>⟨i.1,by omega⟩)
 (fun i:Fin 10=>⟨i.1,by omega⟩)*zb 37 QO=1:=YY _ _ _ _ _ rfl
private lemma uJ : zj yS u37_b (zk _ _ _)*zb 37 QL=1:=YY _ _ _ (fun x=>x) _ rfl
private lemma uK : (zj yS u37_c (zc _ _ _)).submatrix qF qF*zb 37 QR=1:=YY _ _ _ qF _ rfl
/-- Generic `E_7` function field `ℚ(b, c) = FractionRing (MvPolynomial (Fin 2) ℤ)`. -/
abbrev E7FuncField := FractionRing (MvPolynomial (Fin 2) ℤ)
private abbrev kv := @E7FuncField
/-- Generic `E_7` coordinate units `b = X 0`, `c = X 1` in `ℚ(b, c)ˣ`. -/
noncomputable def e7GenUnit (i : Fin 2) : E7FuncFieldˣ :=
 Units.mk0 (algebraMap (MvPolynomial (Fin 2) ℤ) E7FuncField (MvPolynomial.X i))
  (fun h => MvPolynomial.X_ne_zero i
   ((IsFractionRing.to_map_eq_zero_iff (K := E7FuncField)).mp h))
private lemma Zu {D K : Type*} [CommRing D] [Field K]
 (f : D →+* ZMod 37) (ι : D →+* K) (hι : Injective ι) {n r : ℕ}
 (GD : Matrix (Fin n) (Fin n) D) (GK : Matrix (Fin n) (Fin n) K)
 (G37 : Matrix (Fin n) (Fin n) (ZMod 37)) (a : Fin r → Fin n)
 (Inv : Matrix (Fin r) (Fin r) (ZMod 37)) (d : ι.mapMatrix GD = GK) (c : f.mapMatrix GD = G37)
 (b : G37.submatrix a a * Inv = 1) : r ≤ GK.rank := by
 have m:(GK.submatrix a a).det≠0:=by
  rw[show GK.submatrix a a=ι.mapMatrix (GD.submatrix a a) by rw[← d];rfl,
    ← RingHom.map_det];intro h0
  have h1:=xw Matrix.det b
  rw[det_mul,show G37.submatrix a a=f.mapMatrix (GD.submatrix a a) by
     rw[←c];rfl,←RingHom.map_det,hι (h0.trans ι.map_zero.symm),vO,Xb,det_one] at h1
  exact absurd h1 (by decide)
 have l:xE K (GK.submatrix a a).transpose:=
  Matrix.linearIndependent_cols_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr m))
 let e:(Fin n->K) →ₗ[K] (Fin r->K):=
  { toFun:=fun v i=>v (a i),map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
 have hli:xE K (fun j:Fin r=>GK.mulVecLin (Pi.single (a j) 1)):=by
  refine XY e ?_
  have o:(e ∘ fun j:Fin r=>GK.mulVecLin (Pi.single (a j) 1))=
     (GK.submatrix a a).transpose:=by
    funext j i;simp[e]
  rwa[o]
 have h:∀ j:Fin r,GK.mulVecLin (Pi.single (a j) 1)∈LinearMap.range GK.mulVecLin:=
  fun j=>⟨Pi.single (a j) 1,rfl⟩
 let g:Fin r->LinearMap.range GK.mulVecLin:=fun j=>⟨_,h j⟩
 have k:xE K g:=XY (LinearMap.range GK.mulVecLin).subtype hli
 simpa[Matrix.rank] using k.fintype_card_le_finrank
private lemma q8 {D : Type*} [CommRing D] (f : D →+* ZMod 37)
 {aD bD cD wD : Dˣ} {mD dD : D} (sD : VO aD bD cD wD mD dD)
 (ha : map f aD = u37_a) (hb : map f bD = u37_b) (hc : map f cD = u37_c)
 (hw : map f wD = u37_w) (hmu : f mD = 15) (hd : f dD = 3)
 (d : Dˣ) (g : ((d : D) - aD) * (d - bD) * (d - cD) = 0)
 (a : (ZMod 37)ˣ) (c : ((a : ZMod 37) - u37_a) * (a - u37_b) * (a - u37_c) = 0)
 (hu : map f d = a) : f.mapMatrix (zj sD d g) = zj yS a c := by
 have b:(((map f d:(ZMod 37)ˣ):ZMod 37)-(map f aD:(ZMod 37)ˣ))*
   ((map f d:(ZMod 37)ˣ)-(map f bD:(ZMod 37)ˣ))*
   ((map f d:(ZMod 37)ˣ)-(map f cD:(ZMod 37)ˣ))=0:=by rw[ha,hb,hc,hu];exact c
 have e:∀{a' b' c' w' u':(ZMod 37)ˣ} {m' d':ZMod 37}
   (hs:VO a' b' c' w' m' d') (hu':((u':ZMod 37)-a')*(u'-b')*(u'-c')=0),
   a'=u37_a->b'=u37_b->c'=u37_c->w'=u37_w->m'=15->d'=3->u'=a →
   zj hs u' hu'=zj yS a c:=by
  rintro _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl;rfl
 exact (Yj f sD (sD.map f) d g b).trans (e (sD.map f) b ha hb hc hw hmu hd hu)
private lemma qk {D K : Type*} [CommRing D] [Field K]
 (f : D →+* ZMod 37) (ι : D →+* K) (hι : Injective ι)
 {aD bD cD wD : Dˣ} {mD dD : D} (sD : VO aD bD cD wD mD dD)
 {aK bK cK wK : Kˣ} {l a : K} (c : VO aK bK cK wK l a)
 (h : Dˣ) (k : ((h : D) - aD) * (h - bD) * (h - cD) = 0)
 (e : Kˣ) (j : ((e : K) - aK) * (e - bK) * (e - cK) = 0)
 {G37 : Matrix (Fin 12) (Fin 12) (ZMod 37)} {r : ℕ} (d : Fin r → Fin 12)
 {b : Matrix (Fin r) (Fin r) (ZMod 37)} (n : ι.mapMatrix (zj sD h k) = zj c e j)
 (m : f.mapMatrix (zj sD h k) = G37) (hc : G37.submatrix d d * b = 1) : r≤(zj c e j).rank:=
 Zu f ι hι _ _ _ d b n m hc
private lemma qf {D K : Type*} [CommRing D] [Field K]
 (f : D →+* ZMod 37) (ι : D →+* K) (hι : Injective ι)
 {aD bD cD wD : Dˣ} {mD dD : D} (sD : VO aD bD cD wD mD dD)
 (ha : map f aD = u37_a) (hb : map f bD = u37_b) (hc : map f cD = u37_c)
 (hw : map f wD = u37_w) (hmu : f mD = 15) (hd : f dD = 3) :
 let a:=sD.map ι
 10≤(zj a (map ι aD) (zd _ _ _)).rank∧ 12≤(zj a (map ι bD) (zk _ _ _)).rank∧
 9≤(zj a (map ι cD) (zc _ _ _)).rank∧ 4≤(ye a).rank:=by
 intro a;have c1:=uH;have c2:=uJ;have c3:=uK;have c4:ye yS*QF=1:=(zw yS).symm▸Qi rfl
 exact⟨qk f ι hι sD a aD (zd _ _ _) _ (zd _ _ _) (fun i=>⟨i.1,by omega⟩)
     (Yj ι sD a aD _ _) (q8 f sD ha hb hc hw hmu hd aD _ u37_a (zd _ _ _) ha)
     c1,qk f ι hι sD a bD (zk _ _ _) _ (zk _ _ _) id
     (Yj ι sD a bD _ _) (q8 f sD ha hb hc hw hmu hd bD _ u37_b (zk _ _ _) hb)
     c2,qk f ι hι sD a cD (zc _ _ _) _ (zc _ _ _) qF
     (Yj ι sD a cD _ _) (q8 f sD ha hb hc hw hmu hd cD _ u37_c (zc _ _ _) hc)
     c3,Zu f ι hι _ _ _ id _ (qz ι sD a)
     ((qz f sD (sD.map f)).trans (g7 (sD.map f) ha hb hc hw hmu hd)) c4⟩
 where
  g7:∀{a' b' c' w':(ZMod 37)ˣ} {m' d':ZMod 37}
      (hs:VO a' b' c' w' m' d'),a'=u37_a->b'=u37_b->c'=u37_c →
      w'=u37_w->m'=15->d'=3->ye hs=ye yS:=by
   rintro _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl;rfl
private lemma q5 {S : Type*} [CommRing S] (b c : Sˣ) :
 (b:S)^13*canonicalMu (-(((b⁻¹:Sˣ):S)^3)) (b:S) (c:S)= (c:S)^4*(b*c+c^2-b^4*c^2+b^2-b^6-b^5*c):=by
 dsimp only[canonicalMu,sym1,sym2]
 have g (k:ℕ):((b:S)*((b⁻¹:Sˣ):S))^k=1:=by rw[b.mul_inv,one_pow]
 linear_combination -(b:S)^5*(c:S)^5*g 12+(b:S)^2*(c:S)^4*g 15-(b:S)^6*(c:S)^4*g 12+(c:S)^6*g
  18-(b:S)^4*(c:S)^6*g 15+(b:S)*(c:S)^5*g 18
/-- Theorem 3b (Exact Gram-rank pattern `(10, 12, 9, 4)` on the `E_7` hypersurface). -/
theorem e7_hypersurface_exact_gram_ranks :
   (IsSelfConsistent u37_a u37_b u37_c u37_w (15 : ZMod 37) (3 : ZMod 37) ∧
     (gramW12 u37_a u37_b u37_c u37_w (15 : ZMod 37) 3 u37_a).rank = 10 ∧
     (gramW12 u37_a u37_b u37_c u37_w (15 : ZMod 37) 3 u37_b).rank = 12 ∧
     (gramW12 u37_a u37_b u37_c u37_w (15 : ZMod 37) 3 u37_c).rank = 9 ∧
     (gramM0 u37_a u37_b u37_c u37_w (15 : ZMod 37) 3).rank = 4 ∧
     ¬ IsSemisimpleRing (QuarticTangleAlgebra (ZMod 37) 4 u37_a u37_b u37_c u37_w 15 3)) ∧
   (∃ (a b c w : ℚˣ) (mu delta : ℚ), IsSelfConsistent a b c w mu delta ∧
     (a : ℚ) * (b : ℚ) ^ 3 = -1 ∧
     Module.finrank ℚ (QuarticTangleAlgebra ℚ 4 a b c w mu delta) = 1096 ∧
     (gramW12 a b c w mu delta a).rank = 10 ∧
     (gramW12 a b c w mu delta b).rank = 12 ∧
     (gramW12 a b c w mu delta c).rank = 9 ∧
     (gramM0 a b c w mu delta).rank = 4 ∧ 10 ^ 2 + 12 ^ 2 + 9 ^ 2 + 4 ^ 2 = 341 ∧
     ¬ IsSemisimpleRing (QuarticTangleAlgebra ℚ 4 a b c w mu delta)) ∧
   (let b := e7GenUnit 0; let c := e7GenUnit 1; let a := -(b⁻¹ ^ 3)
    let w := (a * b * c) ^ 3; let mu := canonicalMu (a : E7FuncField) b c
    ∃ delta : E7FuncField, IsSelfConsistent a b c w mu delta ∧
      (a : E7FuncField) * (b : E7FuncField) ^ 3 = -1 ∧
      Module.finrank E7FuncField (QuarticTangleAlgebra E7FuncField 4 a b c w mu delta) = 1096 ∧
      (gramW12 a b c w mu delta a).rank = 10 ∧
      (gramW12 a b c w mu delta b).rank = 12 ∧
      (gramW12 a b c w mu delta c).rank = 9 ∧
      (gramM0 a b c w mu delta).rank = 4 ∧
      ¬ IsSemisimpleRing (QuarticTangleAlgebra E7FuncField 4 a b c w mu delta)) := by
 have m:=e7_hypersurface_radical_and_nonsemisimple (ZMod 37) (a:=u37_a) (b:=u37_b)
   (c:=u37_c) yS (by decide) (by decide) (by decide) (by decide)
 have r:Injective (RingHom.id (ZMod 37)):=fun _ _ h=>h
 obtain⟨r1,r2,r3,r4⟩:=qf (D:=ZMod 37) (K:=ZMod 37) (RingHom.id (ZMod 37)) (RingHom.id (ZMod 37))
   r yS (xS rfl) (xS rfl) (xS rfl)
   (xS rfl) rfl rfl
 rw[←zZ _ _ _] at r1 r2 r3;rw[←YD _] at r4
 refine⟨⟨yS,vv m.2.1 r1,vv (rank_le_card_height _) r2,
   vv (m.2.2.1 (by decide)) r3,vv (rank_le_card_height _) r4,m.2.2.2⟩,?_,?_⟩
 · let v:ℤ:= -23085;let S0:ℤ:=6*v
   have hS:IsUnit (vM (ZMod 37) S0):=(isUnit_iff_ne_zero (G₀:=
    ZMod 37)).mpr (by dsimp only[S0,v];decide)
   obtain⟨f,ι,hf,hι,hιi,dvdU⟩:=y8 (K:=ℚ) (vM (ZMod 37)) S0 hS;let toD:=aM ℤ (xC S0)
   let bD:=(dvdU 2 ⟨3*v,by ring1⟩).unit;let cD:=(dvdU 3 ⟨2*v,by ring1⟩).unit
   let mU:=(dvdU v ⟨6,by ring1⟩).unit;let aD:= -(bD⁻¹^3);let wD:=(aD*bD*cD)^3
   let mD:=canonicalMu (aD:xC S0) bD cD
   have hmuE:(bD:xC S0)^13*mD=↑mU:=by
     have hbE:(bD:xC S0)=toD 2:=IsUnit.unit_spec _;have hcE:(cD:xC S0)=toD 3:=IsUnit.unit_spec _
     have hmE:(mU:xC S0)=toD v:=IsUnit.unit_spec _
     have haE:(aD:xC S0)= -(((bD⁻¹:(xC S0)ˣ):_)^3):=by
      simp only[aD,uC,x6]
     dsimp only[mD];rw[haE,q5 bD cD,hbE,hcE,hmE];simp only[←xo,←xl,←xn,←xm];exact xw toD (by decide)
   let dD:=cubicPoly (aD:xC S0) bD cD wD*((bD:_)^13*↑mU⁻¹)
   have sD:VO aD bD cD wD mD dD:=⟨rfl,rfl,by
     change mD*(cubicPoly ↑aD ↑bD ↑cD ↑wD*(↑bD^13*↑mU⁻¹))=_
     rw[show mD*(cubicPoly ↑aD ↑bD ↑cD ↑wD*(↑bD^13*↑mU⁻¹))=
      cubicPoly ↑aD ↑bD ↑cD ↑wD*((↑bD^13*mD)*↑mU⁻¹) by ring1,hmuE,mU.mul_inv,xp]⟩
   have hfb:map f bD=u37_b:=xS (by change f (toD 2)=2;rw[hf];rfl)
   have hfc:map f cD=u37_c:=xS (by change f (toD 3)=3;rw[hf];rfl)
   have fb0:f ↑bD=2:=xw Units.val hfb;have fc0:f ↑cD=3:=xw Units.val hfc
   have fbi:f ↑(bD⁻¹)=19:=vu (show f ↑bD≠0 by rw[fb0];decide)
     (by rw[←xl,bD.mul_inv,vN,fb0];decide)
   have fa0:f ↑aD=23:=by
     change f ↑(-(bD⁻¹^3))=23;rw[uC,x6,xL,xo,fbi];decide
   have hfa:map f aD=u37_a:=xS fa0
   have fw0:f ↑wD=36:=by
     change f ↑((aD*bD*cD)^3)=36;rw[x6,xR,xR,xo,xl,xl,fa0,fb0,fc0];decide
   have hfw:map f wD=u37_w:=xS fw0
   have hfm:f mD=15:=by
     simp only[mD,canonicalMu,sym1,sym2,xl,xm,xn,xo,fa0,fb0,fc0];decide
   have hfd:f dD=3:=vu (show f mD≠0 by rw[hfm];decide) (by
     rw[←xl,sD.2.2,hfm]
     simp only[cubicPoly,xl,xn,fa0,fb0,fc0,fw0];decide)
   obtain⟨g1,g2,g3,g4⟩:=qf f ι hιi sD hfa hfb hfc hfw hfm hfd
   have q:((map ι bD:ℚˣ):ℚ)=2:=by change ι (toD 2)=2;rw[hι];rfl
   have y:((map ι cD:ℚˣ):ℚ)=3:=by change ι (toD 3)=3;rw[hι];rfl
   have z:ι ↑(bD⁻¹)=2⁻¹:=vu (show ι ↑bD≠0 by rw[show ι ↑bD=2 from q];norm_num)
     (by rw[←xl,bD.mul_inv,vN,show ι ↑bD=2 from q];norm_num)
   have E:((map ι aD:ℚˣ):ℚ)= -8⁻¹:=by
     change ι ↑(-(bD⁻¹^3))= -8⁻¹;rw[uC,x6,xL,xo,z];norm_num
   have he7:((map ι aD:ℚˣ):ℚ)*((map ι bD:ℚˣ):ℚ)^3= -1:=by rw[E,q];norm_num
   have G:ι mD≠0:=fun h=>(map ι mU).ne_zero
     (by change ι ↑mU=0;rw[←hmuE,xl,h,Xc])
   obtain⟨f',hl1,hl3,hns⟩:=e7_hypersurface_radical_and_nonsemisimple ℚ (sD.map ι) he7
     (by rw[q];norm_num) (by rw[q,y];norm_num) G
   rw[←zZ (sD.map ι) _ (zd _ _ _)] at g1;rw[←zZ (sD.map ι) _ (zk _ _ _)] at g2
   rw[←zZ (sD.map ι) _ (zc _ _ _)] at g3;rw[←YD (sD.map ι)] at g4
   exact⟨_,_,_,_,_,_,sD.map ι,he7,f',vv hl1 g1,
     vv (rank_le_card_height _) g2,vv (hl3 (by rw[y,E];norm_num)) g3,
     vv (rank_le_card_height _) g4,rfl,hns⟩
 · intro b c a _ _
   let e:xM (Fin 2) ℤ:=mX 0;let j:xM (Fin 2) ℤ:=mX 1
   let u:xM (Fin 2) ℤ:=j^4*(e*j+j^2-e^4*j^2+e^2-e^6-e^5*j);let S0:=e*j*u
   let i:xM (Fin 2) ℤ →+* ZMod 37:=vX (vM _) ![2,3]
   have hS:IsUnit (i S0):=(isUnit_iff_ne_zero (G₀:=ZMod 37)).mpr (by
     simp only[i,S0,e,j,u,xl,xm,xn,xo,xh,vZ,cons_val_one,Fin.isValue];decide)
   obtain⟨f,ι,hf,hι,hιi,dvdU⟩:=y8 (K:=kv) i S0 hS;let toD:=aM (xM (Fin 2) ℤ) (xC S0)
   let bD:=(dvdU e ⟨j*u,by simp[S0];ring1⟩).unit;let cD:=(dvdU j ⟨e*u,by simp[S0];ring1⟩).unit
   let mU:=(dvdU u ⟨e*j,by simp[S0];ring1⟩).unit;let aD:= -(bD⁻¹^3);let wD:=(aD*bD*cD)^3
   let mD:=canonicalMu (aD:xC S0) bD cD
   have hmuE:(bD:xC S0)^13*mD=↑mU:=by
     have hbE:(bD:xC S0)=toD e:=IsUnit.unit_spec _;have hcE:(cD:xC S0)=toD j:=IsUnit.unit_spec _
     have hmE:(mU:xC S0)=toD u:=IsUnit.unit_spec _
     have haE:(aD:xC S0)= -(((bD⁻¹:(xC S0)ˣ):_)^3):=by
      simp only[aD,uC,x6]
     dsimp only[mD];rw[haE,q5 bD cD,hbE,hcE,hmE];simp only[u,xl,xm,xn,xo]
   let dD:=cubicPoly (aD:xC S0) bD cD wD*((bD:_)^13*↑mU⁻¹)
   have sD:VO aD bD cD wD mD dD:=⟨rfl,rfl,by
     change mD*(cubicPoly ↑aD ↑bD ↑cD ↑wD*(↑bD^13*↑mU⁻¹))=_
     rw[show mD*(cubicPoly ↑aD ↑bD ↑cD ↑wD*(↑bD^13*↑mU⁻¹))=
      cubicPoly ↑aD ↑bD ↑cD ↑wD*((↑bD^13*mD)*↑mU⁻¹) by ring1,hmuE,mU.mul_inv,xp]⟩
   have hfb:map f bD=u37_b:=xS (by change f (toD e)=2;simp[toD,hf,i,e])
   have hfc:map f cD=u37_c:=xS (by change f (toD j)=3;simp[toD,hf,i,j])
   have fb0:f ↑bD=2:=xw Units.val hfb;have fc0:f ↑cD=3:=xw Units.val hfc
   have fbi:f ↑(bD⁻¹)=19:=vu (show f ↑bD≠0 by rw[fb0];decide)
     (by rw[←xl,bD.mul_inv,vN,fb0];decide)
   have fa0:f ↑aD=23:=by
     change f ↑(-(bD⁻¹^3))=23;rw[uC,x6,xL,xo,fbi];decide
   have hfa:map f aD=u37_a:=xS fa0
   have fw0:f ↑wD=36:=by
     change f ↑((aD*bD*cD)^3)=36;rw[x6,xR,xR,xo,xl,xl,fa0,fb0,fc0];decide
   have hfw:map f wD=u37_w:=xS fw0
   have hfm:f mD=15:=by
     simp only[mD,canonicalMu,sym1,sym2,xl,xm,xn,xo,fa0,fb0,fc0];decide
   have hfd:f dD=3:=vu (show f mD≠0 by rw[hfm];decide) (by
     rw[←xl,sD.2.2,hfm]
     simp only[cubicPoly,xl,xn,fa0,fb0,fc0,fw0];decide)
   obtain⟨g1,g2,g3,g4⟩:=qf f ι hιi sD hfa hfb hfc hfw hfm hfd
   have g:map ι bD=b:=xS (hι e);have k:map ι cD=c:=xS (hι j)
   have l:map ι aD=a:=by simp[aD,a,xo,g]
   have o:map ι wD=(a*b*c)^3:=by simp[wD,xo,xl,l,g,k]
   have n:ι mD=canonicalMu (a:kv) b c:=by
     simp only[mD,canonicalMu,sym1,sym2,xl,xn,xm,xo]
     rw[←congrArg Units.val l,←congrArg Units.val g,←congrArg Units.val k];rfl
   have d:VO a b c ((a*b*c)^3) (canonicalMu (a:kv) b c) (ι dD):=by
     have :=sD.map ι;rwa[l,g,k,o,n] at this
   have he7:(a:kv)*(b:kv)^3= -1:=by
     simp only[a,uC,x6,neg_mul];rw[←mul_pow,Units.inv_mul,one_pow]
   have t:∀ p:xM (Fin 2) ℤ,i p≠0->aM (xM (Fin 2) ℤ) kv p≠0:=
     fun p hp h=>hp (by rw[(XX (K:=E7FuncField)).mp h,vO])
   have J:(b:kv)=aM (xM (Fin 2) ℤ) kv e:=rfl;have L:(c:kv)=aM (xM (Fin 2) ℤ) kv j:=rfl
   have x:canonicalMu (a:kv) b c≠0:=fun h=>(map ι mU).ne_zero
     (by change ι ↑mU=0;rw[←hmuE,xl,n,h,Xc])
   obtain⟨f',hl1,hl3,hns⟩:=e7_hypersurface_radical_and_nonsemisimple kv d he7
     (fun h=>t (e^4-1) (by
      simp only[i,e,xn,xo,vN,xh,vZ,Fin.isValue];decide)
      (by rw[xn,xo,vN,←J];exact sub_eq_zero.mpr h))
     (fun h=>t (e+j) (by
      simp only[i,e,j,xm,xh,vZ,cons_val_one,Fin.isValue];decide)
      (by rw[xm,←J,←L];exact h)) x
   have H:(c:kv)≠a:=fun h=>t (e^3*j+1) (by
     simp only[i,e,j,xm,xl,xo,vN,xh,vZ,cons_val_one,Fin.isValue];decide)
     (by rw[xm,xl,xo,vN,←J,←L,h,Xa,he7,neg_add_cancel])
   have s:∀{a1 b1 c1 w1:kvˣ} {m1:kv}
      (hs:VO a1 b1 c1 w1 m1 (ι dD)) (u1:kvˣ) (v_) (u2:kvˣ)
      (hu2),a1=a->b1=b->c1=c->w1=(a*b*c)^3->m1=canonicalMu (a:kv) b c->u1=u2 →
      zj hs u1 v_=zj d u2 hu2:=by
     rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl;rfl
   have F:∀{a1 b1 c1 w1:kvˣ} {m1:kv}
      (hs:VO a1 b1 c1 w1 m1 (ι dD)),a1=a->b1=b->c1=c->w1=(a*b*c)^3 →
      m1=canonicalMu (a:kv) b c->ye hs=ye d:=by
     rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl;rfl
   rw[s _ _ _ a (zd _ _ _) l g k o n l] at g1;rw[s _ _ _ b (zk _ _ _) l g k o n g] at g2
   rw[s _ _ _ c (zc _ _ _) l g k o n k] at g3;rw[F _ l g k o n] at g4;rw[←zZ d a (zd _ _ _)] at g1
   rw[←zZ d b (zk _ _ _)] at g2;rw[←zZ d c (zc _ _ _)] at g3;rw[←YD d] at g4
   exact⟨ι dD,d,he7,f',vv hl1 g1,vv (rank_le_card_height _) g2,
     vv (hl3 H) g3,vv (rank_le_card_height _) g4,hns⟩
/-- Canonical loop function `δ_E7(m, u)` along `(a, b, c) = (u³, -u⁻¹, u⁻ᵐ)` (`a b³ = -1`). -/
noncomputable def e7SubexceptionalDelta (m : ℤ) (u : ℝ) : ℝ :=
 let a : ℝ := u ^ (3 : ℤ); let b : ℝ := -(u ^ (-1 : ℤ)); let c : ℝ := u ^ (-m)
 cubicPoly a b c ((a * b * c) ^ 3) / canonicalMu a b c
/-- Canonical loop function `δ_{3/2}(v)` along spin-`3/2` `(a, b, c) = (v⁹, -v⁻³, v⁻¹¹)`. -/
noncomputable def spinThreeHalfDelta (v : ℝ) : ℝ :=
 let a : ℝ := v ^ (9 : ℤ); let b : ℝ := -(v ^ (-3 : ℤ)); let c : ℝ := v ^ (-11 : ℤ)
 cubicPoly a b c ((a * b * c) ^ 3) / canonicalMu a b c
/-- Theorem 3c (Exact `E_7` subexceptional limit `7 - 3m` and spin-`3/2` limit `-4`). -/
theorem e7_subexceptional_classical_limit :
   (∀ m : ℤ, Filter.Tendsto (e7SubexceptionalDelta m)
     (nhdsWithin (1 : ℝ) ({1}ᶜ)) (nhds (7 - 3 * (m : ℝ)))) ∧
   ([3, 5, 7, 9, 13, 21].map (fun m : ℤ => 7 - 3 * m) = [-2, -8, -14, -20, -32, -56]) ∧
   Filter.Tendsto spinThreeHalfDelta (nhdsWithin (1 : ℝ) ({1}ᶜ)) (nhds (-4 : ℝ)) := by
 have d:∀ k:ℤ,HasDerivAt (fun u:ℝ=>u^k) (k:ℝ) 1:=fun k=>by
   simpa using hasDerivAt_zpow k (1:ℝ) (VC one_ne_zero)
 have e:∀(k ec:ℤ),k≠0 →
    Filter.Tendsto (fun u:ℝ=>
     let a:=u^(3*k);let b:= -(u^(-k));let c:=u^ec
     cubicPoly a b c ((a*b*c)^3) / canonicalMu a b c)
     (nhdsWithin 1 ({1}ᶜ)) (nhds ((7*(k:ℝ)+3*(ec:ℝ)) / (k:ℝ))):=by
   intro k ec hk
   let f:ℝ→ℝ:=fun u=>
    let a:=u^(3*k);let b:= -(u^(-k));let c:=u^ec;let w:=(a*b*c)^3
    (w-a)*(w-b)*(w-c)
   let g:ℝ→ℝ:=fun u=>canonicalMu (u^(3*k)) (-(u^(-k))) (u^ec)
   have p:HasDerivAt (fun u:ℝ=>u^(3*k)* -(u^(-k))*u^ec)
     (-(2*(k:ℝ)+ec)) 1:=by
    exact (((d (3*k)).mul (d (-k)).neg).mul (d ec)).congr_deriv (by norm_num;ring1)
   have l:HasDerivAt (fun u:ℝ=>(u^(3*k)* -(u^(-k))*u^ec)^3)
     (3* -(2*(k:ℝ)+ec)) 1:=(p.pow 3).congr_deriv (by norm_num)
   have s:HasDerivAt f (-4*(7*(k:ℝ)+3*ec)) 1:=by
    exact ((((l.sub (d (3*k))).mul (l.sub (d (-k)).neg)).mul
     (l.sub (d ec)))).congr_deriv (by norm_num;ring1)
   have r:HasDerivAt g (-4*(k:ℝ)) 1:=by
    have o:=((d (3*k)).add (d (-k)).neg).add (d ec)
    have n:=(((d (3*k)).mul (d (-k)).neg).add
     ((d (-k)).neg.mul (d ec))).add ((d ec).mul (d (3*k)))
    exact ((p.pow 4).mul ((p.mul n).sub o)).congr_deriv (by norm_num;ring1)
   have j:f 1=0:=by norm_num [f]
   have i:g 1=0:=by norm_num [g,canonicalMu,sym1,sym2]
   have h: -4*(k:ℝ)≠0:=V9 (by norm_num) (Int.cast_ne_zero.mpr hk)
   have hq:=((hasDerivAt_iff_tendsto_slope.mp s).div
    (hasDerivAt_iff_tendsto_slope.mp r) h).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu=>by
     rw[Pi.div_apply,slope_def_field,slope_def_field,j,i,xT,xT,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr hu)])
   have q:(k:ℝ)≠0:=Int.cast_ne_zero.mpr hk
   rwa[show -4*(7*(k:ℝ)+3*(ec:ℝ)) / (-4*(k:ℝ))=(7*(k:ℝ)+3*(ec:ℝ)) / (k:ℝ)
    by field_simp] at hq
 refine⟨fun m=> ?_,by decide,?_⟩
 · have h1:=e 1 (-m) one_ne_zero
   rw[show (7*((1:ℤ):ℝ)+3*((-m:ℤ):ℝ)) / ((1:ℤ):ℝ)=7-3*(m:ℝ) by push_cast;ring1] at h1
   exact h1.congr fun u=>by simp[e7SubexceptionalDelta]
 · have h1:=e 3 (-11) (by decide)
   rw[show (7*((3:ℤ):ℝ)+3*((-11:ℤ):ℝ)) / ((3:ℤ):ℝ)= -4 by norm_num] at h1
   exact h1.congr fun u=>by simp[spinThreeHalfDelta]
/-- Normal subgroup relations presenting Coxeter's truncated braid group `B_n / ⟨σ_i^d = 1⟩` as a
quotient of `FreeGroup (Fin (n - 1))`. -/
inductive CoxeterBraidRel (n d : ℕ) : FreeGroup (Fin (n - 1)) → Prop
 | far {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1) :
     CoxeterBraidRel n d
       (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹)
 | braid {i j : Fin (n - 1)} (h : j.1 = i.1 + 1) :
     CoxeterBraidRel n d (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
       (FreeGroup.of j)⁻¹ * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹)
 | pow (i : Fin (n - 1)) : CoxeterBraidRel n d ((FreeGroup.of i) ^ d)
/-- Coxeter's factor group `B_n / ⟨σ_i^d = 1⟩` (Coxeter 1957). -/
abbrev CoxeterBraidGroup (n d : ℕ) :=
 FreeGroup (Fin (n - 1)) ⧸ Subgroup.normalClosure (Set.ofPred (CoxeterBraidRel n d))
private abbrev kw := @CoxeterBraidGroup
private def z6 (n d : ℕ) (i : Fin (n - 1)) : kw n d :=
 QuotientGroup.mk (FreeGroup.of i)
/-- Defining relations of the general degree-`k` tangle algebra `T_{n, k}` (`k = m + 1`, with `m`
invertible root parameters `roots`). -/
def IsDegreeKTangleRelPair {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {n m : ℕ}
    (roots : Fin m → Rˣ) (w : Rˣ) (mu delta : R) (s si t : Fin (n - 1) → A) (x y : A) : Prop :=
  (∃ i, (x = s i * si i ∧ y = 1) ∨ (x = si i * s i ∧ y = 1) ∨
    (x = t i * t i ∧ y = delta • t i) ∨ (x = s i * t i ∧ y = (w : R) • t i) ∨
    (x = t i * s i ∧ y = (w : R) • t i) ∨
    (x = ((List.finRange m).map fun r => s i - algebraMap R A (roots r : R)).prod ∧
      y = mu • t i)) ∨
  (∃ i j : Fin (n - 1),
    (i.1 + 2 ≤ j.1 ∧ ((x = s i * s j ∧ y = s j * s i) ∨ (x = t i * t j ∧ y = t j * t i))) ∨
    (j.1 = i.1 + 1 ∧ x = s i * s j * s i ∧ y = s j * s i * s j) ∨
    (FarIdx i j ∧ x = s i * t j ∧ y = t j * s i) ∨
    (AdjIdx i j ∧ ((x = t i * t j * t i ∧ y = t i) ∨
      (x = t i * s j * t i ∧ y = ((w⁻¹ : Rˣ) : R) • t i) ∨
      (x = t i * si j * t i ∧ y = (w : R) • t i) ∨
      (x = t i * t j * s i ∧ y = t i * si j) ∨ (x = t i * t j * si i ∧ y = t i * s j) ∨
      (x = s i * t j * t i ∧ y = si j * t i) ∨ (x = si i * t j * t i ∧ y = s j * t i) ∨
      (x = s i * s j * t i ∧ y = t j * s i * s j) ∨
      (x = si i * si j * t i ∧ y = t j * si i * si j))))
/-- Defining relations of the degree-`k` (`k = m + 1`) `n`-strand braid-tangle algebra. -/
inductive DegreeKTangleRel (R : Type*) [CommRing R] (n m : ℕ) (roots : Fin m → Rˣ) (w : Rˣ)
    (mu delta : R) (x y : FreeAlgebra R (TangleGen n)) : Prop
 | mk : IsDegreeKTangleRelPair roots w mu delta (fun i => FreeAlgebra.ι R (.σ i))
      (fun i => FreeAlgebra.ι R (.σInv i)) (fun i => FreeAlgebra.ι R (.τ i)) x y →
      DegreeKTangleRel R n m roots w mu delta x y
/-- General degree-`k` (`k = m + 1`) tangle algebra on `n` strands over `R`. -/
abbrev DegreeKTangleAlgebra (R : Type*) [CommRing R] (n m : ℕ) (roots : Fin m → Rˣ) (w : Rˣ)
  (mu delta : R) :=
 RingQuot (DegreeKTangleRel R n m roots w mu delta)
/-- The `i`-th cup-cap generator `τ_i` in `DegreeKTangleAlgebra`. -/
def degreeK_τ (R : Type*) [CommRing R] (n m : ℕ) (roots : Fin m → Rˣ) (w : Rˣ) (mu delta : R)
  (i : Fin (n - 1)) : DegreeKTangleAlgebra R n m roots w mu delta :=
 mkAlgHom R _ (ι R (.τ i))
private def Z2 {R : Type*} [CommRing R] {N : ℕ} (z : R) (i : Fin N) : Matrix (Fin N) (Fin N) R :=
 Matrix.of fun r c=>
  if r=i then
   if c=i then z else if c.1=i.1+1 then 1 else if i.1=c.1+1 then -z else 0
  else if r=c then 1 else 0
private def Zd {R : Type*} [CommRing R] {N : ℕ} (a : R) (i : Fin N) : Matrix (Fin N) (Fin N) R :=
 Matrix.of fun r c=>
  if r=i then
   if c=i then a else if c.1=i.1+1 then -a else if i.1=c.1+1 then 1 else 0
  else if r=c then 1 else 0
private lemma QC {R : Type*} [CommRing R] {N : ℕ} (z : Rˣ) :
 let P:=Z2 (N:=N) (z:R);let Q:=Zd (N:=N) ((z⁻¹:Rˣ):R)
 (∀ i,P i*Q i=1)∧(∀ i,Q i*P i=1)∧ (∀ i,(P i-1)*(P i-(z:R)•1)=0)∧
 (∀{i j:Fin N},i.1+2≤j.1->P i*P j=P j*P i)∧ (∀{i j:Fin N},i.1+1=j.1->P i*P j*P i=P j*P i*P j):=by
 intro P Q;have z_:(z:R)*((z⁻¹:Rˣ):R)=1:=Units.mul_inv z
 have z':((z⁻¹:Rˣ):R)*(z:R)=1:=Units.inv_mul z
 have g:∀(a b c0:R) (i:Fin N) (A:Matrix (Fin N) (Fin N) R) (r c:Fin N),(Matrix.of (fun r' k:Fin N=>
       if r'=i then if k=i then a else if k.1=i.1+1 then b
         else if i.1=k.1+1 then c0 else 0
       else if r'=k then 1 else 0)*A) r c=
     if r=i then a*A i c+
       (if h1:i.1+1 < N then b*A ⟨i.1+1,h1⟩ c else 0)+
       (if h0:0 < i.1 then c0*A ⟨i.1-1,Nat.lt_trans (Nat.sub_lt h0 Nat.one_pos) i.2⟩ c else 0)
     else A r c:=fun a b c0 i A r c=>by
   simp only[vY,V2]
   by_cases hr:r=i
   · subst r;simp only[↓reduceIte]
     have ht:∀ k:Fin N,
         (if k=i then a else if k.1=i.1+1 then b else if i.1=k.1+1 then c0 else 0)*A k c=
         (if k=i then a*A i c else 0)+(if k.1=i.1+1 then b*A k c else 0)+
           (if i.1=k.1+1 then c0*A k c else 0):=fun k=>by
       by_cases h0:k=i
       · subst k;simp
       · by_cases h1:k.1=i.1+1
         · simp[h0,h1,show ¬i.1=i.1+1+1 by omega]
         · by_cases h2:i.1=k.1+1<;>simp[h0,h1,h2,show ¬k.1=k.1+1+1 by omega]
     simp_rw[ht,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (mem_univ _)]
     refine congrArg₂ (·+·) (congrArg₂ (·+·) rfl ?_) ?_
     · by_cases h1:i.1+1 < N
       · rw[dif_pos h1,Vb ⟨i.1+1,h1⟩
           (fun k hk=>if_neg fun he=>hk (XZ he)),if_pos rfl]
       · rw[dif_neg h1];exact Xi fun k _=>if_neg fun he=>h1 (by omega)
     · by_cases h0:0 < i.1
       · have q:i.1-1 < N:=Nat.lt_trans (Nat.sub_lt h0 Nat.one_pos) i.2
         rw[dif_pos h0,Vb ⟨i.1-1,q⟩
           (fun k hk=>if_neg fun he=>hk (XZ (by dsimp only;omega))),
           if_pos (show i.1=(i.1-1)+1 by omega)]
       · rw[dif_neg h0];exact Xi fun k _=>if_neg fun he=>h0 (by omega)
   · simp only[hr,↓reduceIte,ite_mul,xq,Xb,Finset.sum_ite_eq,mem_univ]
 have e:∀(i:Fin N) (A:Matrix (Fin N) (Fin N) R) (r c:Fin N),(P i*A) r c=if r=i then (z:R)*A i c+
       (if h1:i.1+1 < N then (1:R)*A ⟨i.1+1,h1⟩ c else 0)+
       (if h0:0 < i.1 then (-(z:R))*A ⟨i.1-1,Nat.lt_trans (Nat.sub_lt h0 Nat.one_pos) i.2⟩ c else 0)
     else A r c:=fun i A r c=>g (z:R) 1 (-(z:R)) i A r c
 have p:∀(i:Fin N) (A:Matrix (Fin N) (Fin N) R) (r c:Fin N),
     (Q i*A) r c=if r=i then ((z⁻¹:Rˣ):R)*A i c+
       (if h1:i.1+1 < N then (-((z⁻¹:Rˣ):R))*A ⟨i.1+1,h1⟩ c else 0)+
       (if h0:0 < i.1 then (1:R)*A ⟨i.1-1,Nat.lt_trans (Nat.sub_lt h0 Nat.one_pos) i.2⟩ c else 0)
     else A r c:=fun i A r c=>g ((z⁻¹:Rˣ):R) (-((z⁻¹:Rˣ):R)) 1 i A r c
 have d:∀(i r c:Fin N),P i r c=
     if r.1=i.1 then if c.1=i.1 then (z:R) else if c.1=i.1+1 then 1
       else if i.1=c.1+1 then -(z:R) else 0
     else if r.1=c.1 then 1 else 0:=fun i r c=>by
   simp only[P,Z2,V2,Fin.ext_iff]
 have n:∀(i r c:Fin N),Q i r c=
     if r.1=i.1 then if c.1=i.1 then ((z⁻¹:Rˣ):R)
       else if c.1=i.1+1 then -((z⁻¹:Rˣ):R)
       else if i.1=c.1+1 then 1 else 0
     else if r.1=c.1 then 1 else 0:=fun i r c=>by
   simp only[Q,Zd,V2,Fin.ext_iff]
 have f:∀ r c:Fin N,(1:Matrix (Fin N) (Fin N) R) r c=
     if r.1=c.1 then 1 else 0:=fun r c=>by simp[X6,Fin.ext_iff]
 refine⟨fun i=>vJ fun r c=> ?_,fun i=>vJ fun r c=> ?_,fun i=> ?_,
   fun {i j} hij=>vJ fun r c=> ?_,fun {i j} hij=>vJ fun r c=> ?_⟩
 · rw[e,f]
   by_cases hri:r=i
   · subst r;simp only[↓reduceIte,n,xq,neg_mul]
     by_cases h1:i.1+1 < N<;>by_cases h0:0 < i.1<;>
       simp only[h1,h0,↓reduceDIte]<;>
       split_ifs<;>first|omega|linear_combination z_|linear_combination -z_|ring1
   · rw[if_neg hri,n,if_neg fun h=>hri (XZ h)]
 · rw[p,f]
   by_cases hri:r=i
   · subst r;simp only[↓reduceIte,d,xq,neg_mul]
     by_cases h1:i.1+1 < N<;>by_cases h0:0 < i.1<;>
       simp only[h1,h0,↓reduceDIte]<;>
       split_ifs<;>first|omega|linear_combination z'|linear_combination -z'|ring1
   · rw[if_neg hri,d,if_neg fun h=>hri (XZ h)]
 · suffices h:P i*P i=((z:R)+1)•P i-(z:R)•1 by
     simp only[sub_mul,mul_sub,xp,xq,QV,h,add_smul,vF];module
   ext r c;rw[e];simp only[X3,X2,QX,f]
   by_cases hri:r=i
   · subst r;simp only[↓reduceIte,d,xq,neg_mul]
     by_cases h1:i.1+1 < N<;>by_cases h0:0 < i.1<;>
       simp only[h1,h0,↓reduceDIte]<;>split_ifs<;>first|omega|ring1
   · rw[if_neg hri,d,if_neg fun h=>hri (XZ h)];split_ifs<;>ring1
 · have o (u v:Fin N) (huv:u.1+2≤v.1∨v.1+2≤u.1):(P u*P v) u c=P u u c:=by
     rw[e,if_pos rfl,d,if_neg (by omega),d,if_pos rfl]
     have w:(if h1:u.1+1 < N then (1:R)*P v ⟨u.1+1,h1⟩ c else 0)=
         if c.1=u.1+1 then 1 else 0:=by
       by_cases h1:u.1+1 < N
       · rw[dif_pos h1,xq,d,if_neg (by dsimp only;omega)];dsimp only
         by_cases hc:c.1=u.1+1
         · rw[if_pos hc.symm,if_pos hc]
         · rw[if_neg (Ne.symm hc),if_neg hc]
       · rw[dif_neg h1,if_neg fun hc:c.1=u.1+1=>h1 (hc▸c.2)]
     have x:(if h0:0 < u.1 then (-(z:R))*P v ⟨u.1-1,
           Nat.lt_trans (Nat.sub_lt h0 Nat.one_pos) u.2⟩ c else 0)=
         if u.1=c.1+1 then -(z:R) else 0:=by
       by_cases h0:0 < u.1
       · rw[dif_pos h0,d,if_neg (by dsimp only;omega)];dsimp only
         by_cases hc:u.1=c.1+1
         · rw[if_pos (by omega),if_pos hc,xp]
         · rw[if_neg (by omega),if_neg hc,Xc]
       · rw[dif_neg h0,if_neg (by omega)]
     rw[w,x]
     by_cases c0:c.1=u.1
     · rw[if_pos c0.symm,xp,if_neg (by omega),if_neg (by omega),if_pos c0,Xd,Xd]
     · rw[if_neg (Ne.symm c0),Xc,Xe,if_neg c0]
       by_cases c1:c.1=u.1+1
       · rw[if_pos c1,if_neg (by omega),if_pos c1,Xd]
       · rw[if_neg c1,Xe,if_neg c1]
   by_cases h1:r=i
   · subst r;rw[o i j (Or.inl hij),e,if_neg fun h=>by have :=congrArg Fin.val h;omega]
   · by_cases h2:r=j
     · subst r;rw[e,if_neg h1,o j i (Or.inr hij)]
     · rw[e,if_neg h1,e,if_neg h2,d,if_neg fun h=>h2 (XZ h),d,if_neg fun h=>h1 (XZ h)]
 · have m (A:Matrix (Fin N) (Fin N) R) (u:Fin N) (hu:A u u=0):(A*P u) u c=A u c:=by
     rw[vY,Vb c fun k hk=>by
       by_cases hku:k=u
       · subst hku;rw[hu,Xb]
       · rw[d,if_neg fun h=>hku (XZ h),if_neg fun h=>hk (XZ h),Xc]]
     by_cases hcu:c=u
     · subst hcu;rw[hu,Xb]
     · rw[d,if_neg fun h=>hcu (XZ h),if_pos rfl,xp]
   have l:i≠j:=fun h=>by have :=xw Fin.val h;omega
   by_cases hri:r=i
   · subst r
     have t:(P i*P j) i i=0:=by
       have h1:i.1+1 < N:=hij▸j.2;have he:(⟨i.1+1,h1⟩:Fin N)=j:=XZ hij
       rw[e,if_pos rfl,dif_pos h1,he,xq,d,if_neg (by omega),if_pos rfl,xp,
         d,if_pos rfl,if_neg (by omega),if_neg (by omega),if_pos hij.symm]
       by_cases h0:0 < i.1
       · rw[dif_pos h0,d,if_neg (by dsimp only;omega),if_neg (by dsimp only;omega),
           Xc,Xd,add_neg_cancel]
       · rw[dif_neg h0,Xd,add_neg_cancel]
     rw[m (P i*P j) i t,XV,e j,if_neg l]
   · by_cases hrj:r=j
     · subst r
       have s:(P j*P i) j j=0:=by
         have h0:0 < j.1:=by omega
         have he:(⟨j.1-1,Nat.lt_trans (Nat.sub_lt h0 Nat.one_pos) j.2⟩:Fin N)=i:=
           XZ (by dsimp only;omega)
         rw[e,if_pos rfl,dif_pos h0,he,d,if_neg (by omega),if_pos rfl,xp,
           d,if_pos rfl,if_neg (by omega),if_pos hij.symm,xp]
         by_cases h1:j.1+1 < N
         · rw[dif_pos h1,d,if_neg (by dsimp only;omega),if_neg (by dsimp only;omega),
             Xc,Xd,add_neg_cancel]
         · rw[dif_neg h1,Xd,add_neg_cancel]
       rw[XV,e,if_neg (Ne.symm l),m (P j*P i) j s]
     · simp only[XV]
       rw[e,if_neg hri,e,if_neg hrj,e,if_neg hrj,e,if_neg hri,
         d,if_neg fun h=>hri (XZ h),d,if_neg fun h=>hrj (XZ h)]
private lemma yN {R : Type*} [CommRing R] {m N : ℕ} (hm : m ≤ N) (z : Rˣ) :
 let d:Matrix (Fin N) (Fin N) R->Matrix (Fin m) (Fin m) R:=
     fun A=>A.submatrix (fun r=>⟨r.1,XS r.2 hm⟩)
      (fun c=>⟨c.1,XS c.2 hm⟩)
   let UT:Set (Matrix (Fin N) (Fin N) R):={A | ∀(r c:Fin N),m≤r.1->c.1 < m->A r c=0}
   (∀ A∈UT,∀ B∈UT,A*B∈UT∧d (A*B)=d A*d B)∧
     ((1:Matrix (Fin N) (Fin N) R)∈UT∧d 1=1)∧
     (∀ i:Fin m,Z2 (N:=N) (z:R) ⟨i.1,XS i.2 hm⟩∈UT∧
      d (Z2 (N:=N) (z:R) ⟨i.1,XS i.2 hm⟩)=Z2 (z:R) i∧
      Zd (N:=N) ((z⁻¹:Rˣ):R) ⟨i.1,XS i.2 hm⟩∈UT∧
      d (Zd (N:=N) ((z⁻¹:Rˣ):R) ⟨i.1,XS i.2 hm⟩)=
       Zd ((z⁻¹:Rˣ):R) i):=by
 intro d UT
 refine⟨fun A hA B hB=>⟨fun r c hr hc=> ?_,?_⟩,
   ⟨fun r c hr hc=>by simp[X6,Fin.ext_iff];omega,by
    ext r c;simp[d,X6,Fin.ext_iff]⟩,
   fun i=>⟨?_,?_,?_,?_⟩⟩
 · simp only[vY]
   refine Xi fun k _=> ?_
   by_cases hk:k.1 < m
   · rw[hA r k hr hk,Xb]
   · rw[hB k c (by omega) hc,Xc]
 · ext r c;simp only[d,xD,vY]
   have hr':r.1 < N:=XS r.2 hm;have hc':c.1 < N:=XS c.2 hm
   have j:∑ k:Fin N,A ⟨r.1,hr'⟩ k*B k ⟨c.1,hc'⟩=
      ∑ k:Fin N,if k.1 < m then A ⟨r.1,hr'⟩ k*B k ⟨c.1,hc'⟩ else 0:=
     sum_congr rfl fun k _=>by
      by_cases hk:k.1 < m
      · simp[hk]
      · simp[hk,hB k ⟨c.1,hc'⟩ (by omega) c.2]
   rw[j];let e (k:Fin m):Fin N:=⟨k.1,XS k.2 hm⟩
   have l:Injective e:=fun a b h=>XZ (by simpa only[e] using xw Fin.val h)
   exact (Fintype.sum_of_injective e l
     (g:=fun k:Fin N=>if k.1 < m then A ⟨r.1,hr'⟩ k*B k ⟨c.1,hc'⟩ else 0)
     (f:=fun k:Fin m=>A ⟨r.1,hr'⟩ (e k)*B (e k) ⟨c.1,hc'⟩)
     (fun k hk=>if_neg fun h=>hk ⟨⟨k.1,h⟩,rfl⟩) (fun k=>(if_pos k.2).symm)).symm
 · intro r c hr hc;simp[Z2,Fin.ext_iff,show r.1≠i.1 by omega,show r.1≠c.1 by omega]
 · ext r c;simp[d,Z2,Fin.ext_iff]
 · intro r c hr hc;simp[Zd,Fin.ext_iff,show r.1≠i.1 by omega,show r.1≠c.1 by omega]
 · ext r c;simp[d,Zd,Fin.ext_iff]
private lemma QE :
 let z:kbˣ:=⟨⟨0,1⟩,⟨-1,-1⟩,by decide,by decide⟩
 let W:Matrix (Fin 5) (Fin 5) EisensteinInt:=((finRange 5).map fun i:Fin 5=>
 if i.1 % 2=0 then Z2 (z:kb) i else Zd ((z⁻¹:kbˣ):kb) i).prod
 (W^12-1)*(W^12-1)=0∧
 (W ^ 12 - 1 : Matrix (Fin 5) (Fin 5) kb) ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨4,2⟩:=by
 intro z W
 let W5:Matrix (Fin 5) (Fin 5) EisensteinInt:=
  ![![⟨1,1⟩,⟨0,-1⟩,⟨0,1⟩,⟨1,0⟩,⟨-1,-1⟩],![⟨1,0⟩,⟨0,-1⟩,⟨0,1⟩,⟨1,0⟩,⟨-1,-1⟩],
    ![⟨0,0⟩,⟨0,-1⟩,⟨1,1⟩,⟨0,-1⟩,⟨-1,0⟩],![⟨0,0⟩,⟨0,0⟩,⟨1,0⟩,⟨0,-1⟩,⟨-1,0⟩],
    ![⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,-1⟩,⟨0,1⟩]]
 let W53:Matrix (Fin 5) (Fin 5) EisensteinInt:=
  ![![⟨1,0⟩,⟨1,0⟩,⟨0,1⟩,⟨0,-1⟩,⟨0,-1⟩],![⟨1,0⟩,⟨1,-1⟩,⟨1,2⟩,⟨0,-2⟩,⟨-2,-2⟩],
    ![⟨1,-1⟩,⟨-1,-2⟩,⟨2,2⟩,⟨-1,-2⟩,⟨-2,-1⟩],![⟨0,-1⟩,⟨-1,-2⟩,⟨1,1⟩,⟨-1,-1⟩,⟨-1,0⟩],
    ![⟨0,0⟩,⟨-1,-1⟩,⟨1,0⟩,⟨-1,0⟩,⟨0,0⟩]]
 let W56:Matrix (Fin 5) (Fin 5) EisensteinInt:=
  ![![⟨2,1⟩,⟨1,-1⟩,⟨0,2⟩,⟨1,-1⟩,⟨-1,-3⟩],![⟨3,0⟩,⟨0,-3⟩,⟨1,4⟩,⟨1,-3⟩,⟨-4,-4⟩],
    ![⟨2,-2⟩,⟨-2,-4⟩,⟨3,4⟩,⟨-2,-4⟩,⟨-4,-2⟩],![⟨0,-2⟩,⟨-2,-3⟩,⟨3,2⟩,⟨-3,-3⟩,⟨-3,0⟩],
    ![⟨0,-1⟩,⟨-2,-1⟩,⟨2,0⟩,⟨-2,-1⟩,⟨-1,1⟩]]
 let N5:Matrix (Fin 5) (Fin 5) EisensteinInt:=
  ![![⟨4,2⟩,⟨2,-2⟩,⟨-2,2⟩,⟨2,-2⟩,⟨-2,-4⟩],![⟨6,0⟩,⟨0,-6⟩,⟨0,6⟩,⟨0,-6⟩,⟨-6,-6⟩],
    ![⟨4,-4⟩,⟨-4,-8⟩,⟨4,8⟩,⟨-4,-8⟩,⟨-8,-4⟩],![⟨0,-6⟩,⟨-6,-6⟩,⟨6,6⟩,⟨-6,-6⟩,⟨-6,0⟩],
    ![⟨-2,-4⟩,⟨-4,-2⟩,⟨4,2⟩,⟨-4,-2⟩,⟨-2,2⟩]]
 have a:W=W5:=by
  simp only[W,List.finRange_succ,List.finRange_zero,List.map,List.prod_cons,List.prod_nil,
    xp,←Zz,z,Fin.isValue];ext i k;fin_cases i<;>fin_cases k<;>decide
 have d:W5^3=W53:=by
  rw[show (3:ℕ)=1+1+1 from rfl,pow_succ,pow_succ,pow_one,←Zz,←Zz]
  ext i k;fin_cases i<;>fin_cases k<;>decide
 have c:W5^6=W56:=by
  rw[show (6:ℕ)=3+3 from rfl,pow_add,d,←Zz];ext i k;fin_cases i<;>fin_cases k<;>decide
 have b:W5^12-1=N5:=by
  rw[show (12:ℕ)=6+6 from rfl,pow_add,c,←Zz];ext i k;by_cases h:i=k
  · subst h;change yM W56 W56 i i-(1:Matrix (Fin 5) (Fin 5) kb) i i=N5 i i
    rw[Matrix.one_apply_eq];fin_cases i<;>decide
  · change yM W56 W56 i k-(1:Matrix (Fin 5) (Fin 5) kb) i k=N5 i k
    rw[Matrix.one_apply_ne h,xT]
    fin_cases i<;>fin_cases k<;>first|exact absurd rfl h|decide
 rw[a,b];refine⟨?_,rfl⟩;rw[←Zz];ext i k;fin_cases i<;>fin_cases k<;>decide
/-- Theorem 4a (Coxeter's braid quotient infiniteness theorem, 1957). -/
theorem coxeter_braid_infinite_above_threshold (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
   (hth : (n : ℚ)⁻¹ + (d : ℚ)⁻¹ ≤ 2⁻¹) :
   ∃ g : CoxeterBraidGroup n d, Injective (fun r : ℕ => g ^ r) := by
 have Q:∀{R:Type} [CommRing R] (z:Rˣ),∑ t∈Finset.range d,(z:R)^t=0 →
     ∃ φ:kw n d →* (Matrix (Fin (n-1)) (Fin (n-1)) R)ˣ,(∀ i,(φ (z6 n d i):Matrix _ _ R)=Z2 (z:R) i)∧
       (∀ i,(φ (z6 n d i)⁻¹:Matrix _ _ R)=Zd ((z⁻¹:Rˣ):R) i):=by
   intro R _ z hsum;let o:=QC (N:=n-1) z
   let u:Fin (n-1)->(Matrix (Fin (n-1)) (Fin (n-1)) R)ˣ:=
     fun i=>⟨Z2 (z:R) i,Zd ((z⁻¹:Rˣ):R) i,o.1 i,o.2.1 i⟩
   refine⟨QuotientGroup.lift _ (FreeGroup.lift u) fun x hx=>?_,fun i=>by simp[z6,u],
     fun i=>by simp[z6,u]⟩
   refine Subgroup.normalClosure_le_normal (fun g hg=> ?_) hx
   change FreeGroup.lift u g=1;have T:∀ k,FreeGroup.lift u (FreeGroup.of k)=u k:=fun _=>by simp
   cases hg with
| @far i j hfar=>
     simp only[xl,map_inv,T];rw[show u i*u j=u j*u i from xS (o.2.2.2.1 hfar)];group
| @braid i j hbr=>
     simp only[xl,map_inv,T]
     have h:u i*u j*u i=u j*u i*u j:=xS (o.2.2.2.2 hbr.symm)
     rw[show u i*u j*u i*(u j)⁻¹*(u i)⁻¹*(u j)⁻¹=
       (u i*u j*u i)*(u j*u i*u j)⁻¹ by group,h,mul_inv_cancel]
|pow i=>
     simp only[xo,T];apply xS;let P:=Z2 (N:=n-1) (z:R) i;change P^d=1
     have hq:P*(P-1)=(z:R)•(P-1):=by
       have h0:=o.2.2.1 i;simp only[sub_mul,mul_sub,xp,xq,QV,smul_sub] at h0 ⊢
       exact sub_eq_zero.mp (by rw[←h0])
     have hpow:∀ k:ℕ,P^k-1=(∑ t∈Finset.range k,(z:R)^t)•(P-1):=fun k=>by
       induction k with
    |zero=>simp
    |succ k ih=>
         rw[show P^(k+1)-1=P*(P^k-1)+(P-1) by
               simp only[pow_succ',mul_sub,xp,sub_add_sub_cancel],
             ih,QV,hq,vK,sum_range_succ',add_smul,pow_zero,vF,Finset.sum_mul]
         congr 2;exact sum_congr rfl fun t _=>(pow_succ (z:R) t).symm
     exact sub_eq_zero.mp (by rw[hpow d,hsum,vE])
 have f:∀{R:Type} [CommRing R] (z:Rˣ)
     (hsum:∑ t∈Finset.range d,(z:R)^t=0) (m:ℕ) (hm:m≤n-1),
     let W:Matrix (Fin m) (Fin m) R:=((finRange m).map fun i:Fin m=>
       if i.1 % 2=0 then Z2 (z:R) i else Zd ((z⁻¹:Rˣ):R) i).prod
     ∃(g:kw n d) (φ:kw n d →*
         (Matrix (Fin (n-1)) (Fin (n-1)) R)ˣ),
       ∀ s:ℕ,(φ (g^s):Matrix (Fin (n-1)) (Fin (n-1)) R).submatrix
         (fun a:Fin m=>⟨a.1,XS a.2 hm⟩)
         (fun b:Fin m=>⟨b.1,XS b.2 hm⟩)=W^s:=by
   intro R _ z hsum m hm W;obtain⟨φ,hφp,hφn⟩:=Q z hsum
   obtain⟨hmul,hone,hgen⟩:=yN hm z
   let g:kw n d:=((finRange m).map fun i:Fin m=>
     if i.1 % 2=0 then z6 n d ⟨i.1,XS i.2 hm⟩
     else (z6 n d ⟨i.1,XS i.2 hm⟩)⁻¹).prod
   have U:∀ L:List (Fin m),
       let x:=(L.map fun i:Fin m=>
         if i.1 % 2=0 then z6 n d ⟨i.1,XS i.2 hm⟩
         else (z6 n d ⟨i.1,XS i.2 hm⟩)⁻¹).prod
       (∀(a b:Fin (n-1)),m≤a.1->b.1 < m->(φ x:Matrix _ _ R) a b=0)∧
         (φ x:Matrix (Fin (n-1)) (Fin (n-1)) R).submatrix
           (fun a:Fin m=>⟨a.1,XS a.2 hm⟩)
           (fun b:Fin m=>⟨b.1,XS b.2 hm⟩)=
         (L.map fun i:Fin m=>
           if i.1 % 2=0 then Z2 (z:R) i else Zd ((z⁻¹:Rˣ):R) i).prod:=by
     intro L;induction L with
  |nil=>simpa using hone
  |cons i L ih=>
       simp only[List.map_cons,List.prod_cons,xl,xR]
       obtain⟨hp1,hp2,hn1,hn2⟩:=hgen i
       by_cases he:i.1 % 2=0<;>simp only[he,↓reduceIte,hφp,hφn]
       · obtain⟨u1,u2⟩:=hmul _ hp1 _ ih.1;exact⟨u1,u2.trans (congrArg₂ (·*·) hp2 ih.2)⟩
       · obtain⟨u1,u2⟩:=hmul _ hn1 _ ih.1;exact⟨u1,u2.trans (congrArg₂ (·*·) hn2 ih.2)⟩
   obtain⟨hgUT,hgS⟩:=U (finRange m)
   have hpow:∀ s:ℕ,(∀(a b:Fin (n-1)),m≤a.1->b.1 < m->(φ (g^s):Matrix _ _ R) a b=0)∧
         (φ (g^s):Matrix (Fin (n-1)) (Fin (n-1)) R).submatrix
           (fun a:Fin m=>⟨a.1,XS a.2 hm⟩)
           (fun b:Fin m=>⟨b.1,XS b.2 hm⟩)=W^s:=fun s=>by
     induction s with
  |zero=>simpa using hone
  |succ s ih=>
       simp only[pow_succ,xl,xR]
       obtain⟨u1,u2⟩:=hmul _ ih.1 _ hgUT;exact⟨u1,u2.trans (congrArg₂ (·*·) ih.2 hgS)⟩
   exact⟨g,φ,fun s=>(hpow s).2⟩
 have c:∀{R:Type} [CommRing R] [CharZero R] (z:Rˣ)
     (hsum:∑ t∈Finset.range d,(z:R)^t=0) (m:ℕ) (hm:m≤n-1) (hm0:0 < m)
     (cyc:ℕ),
     let W:Matrix (Fin m) (Fin m) R:=((finRange m).map fun i:Fin m=>
       if i.1 % 2=0 then Z2 (z:R) i else Zd ((z⁻¹:Rˣ):R) i).prod
     let N:=W^cyc-1
     N*N=0->N ⟨0,hm0⟩ ⟨0,hm0⟩≠0 →
     (∀(k:ℤ),k≠0->(k:R)*N ⟨0,hm0⟩ ⟨0,hm0⟩≠0) →
     ∃ g:kw n d,Injective (fun r:ℕ=>g^r):=by
   intro R _ _ z hsum m hm hm0 cyc W N hN2 hN0 hnz;obtain⟨g,φ,hφ⟩:=f z hsum m hm
   have y:∀ r:ℕ,(W^cyc)^r=1+(r:R)•N:=fun r=>by
     induction r with
  |zero=>simp
  |succ r ih=>
       rw[pow_succ,ih,show W^cyc=1+N by simp[N]]
       simp only[xj,xk,xq,xp,QW,hN2,smul_zero,Xd,Nat.cast_succ,add_smul,vF];abel
   refine⟨g^cyc,fun r s hrs=> ?_⟩
   have u9:g^(cyc*r)=g^(cyc*s):=by rw[pow_mul,pow_mul];exact hrs
   have h1:W^(cyc*r)=W^(cyc*s):=by rw[←hφ,←hφ,u9]
   rw[pow_mul,pow_mul,y,y] at h1;have ue:=xx (xx h1 ⟨0,hm0⟩) ⟨0,hm0⟩
   simp only[xJ,X2,QX,add_right_inj] at ue
   have u7:((r:ℤ)-(s:ℤ):R)*N ⟨0,hm0⟩ ⟨0,hm0⟩=0:=by
     push_cast;linear_combination ue
   by_contra n_
   exact hnz ((r:ℤ)-s) (sub_ne_zero.mpr (by omega)) (by simpa only[Int.cast_sub] using u7)
 have e:∀(m:ℕ) (hm:m≤n-1) (hd3:3≤d),
     let zC:ℂ:=exp (2*uE*uD / d);have u6:zC≠0:=exp_ne_zero _
     let z:ℂˣ:=Units.mk0 zC u6
     let W:Matrix (Fin m) (Fin m) ℂ:=((finRange m).map fun i:Fin m=>
       if i.1 % 2=0 then Z2 (z:ℂ) i else Zd ((z⁻¹:ℂˣ):ℂ) i).prod
     (m:ℝ) < ‖W.trace‖ →
     ∃ g:kw n d,Injective (fun r:ℕ=>g^r):=by
   intro m hm hd3 zC u6 z W r_
   have uj:zC^d=1:=by
     rw[←exp_nat_mul];have hd0:(d:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
     rw[show (d:ℂ)*(2*↑uE*uD / ↑d)=2*↑uE*uD by field_simp]
     exact exp_two_pi_mul_I
   have uk:zC≠1:=by
     intro h1;rw[exp_eq_one_iff] at h1;rcases h1 with ⟨k,hk⟩
     have hd0:(d:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
     have i':(2*(uE:ℂ)*uD)≠0:=
       V9 (V9 two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
         I_ne_zero
     have ur:(1:ℂ)=k*d:=by
       apply mul_right_cancel₀ i'
       calc 1*(2*↑uE*uD)=(2*↑uE*uD / ↑d)*↑d:=by field_simp
         _= ↑k*↑d*(2*↑uE*uD):=by rw[hk];ring1
     have U7:(1:ℤ)=k*(d:ℤ):=by exact_mod_cast ur
     have :(d:ℤ)∣1:=⟨k,by linarith⟩
     have :=Int.le_of_dvd one_pos this;omega
   have hsum:∑ t∈Finset.range d,(z:ℂ)^t=0:=
     mul_right_cancel₀ (sub_ne_zero.mpr (show (z:ℂ)≠1 from uk)) (by
       rw[geom_sum_mul,Xb];exact sub_eq_zero.mpr uj)
   obtain⟨g,φ,hφ⟩:=f z hsum m hm
   have V:∀ k:ℕ,0 < k->W^k≠1:=by
     intro k hk hWk;have u8:W.charpoly.Splits:=IsAlgClosed.splits _
     have Z:W.charpoly.roots.card=m:=by
       rw[splits_iff_card_roots.mp u8,charpoly_natDegree_eq_dim,XB]
     have G:W.trace=W.charpoly.roots.sum:=Matrix.trace_eq_sum_roots_charpoly_of_splits u8
     have H:∀ x∈W.charpoly.roots,‖x‖≤1:=fun x hx=>by
       have um:W.charpoly.eval x=0:=(Polynomial.mem_roots W.charpoly_monic.ne_zero).mp hx
       have Y:(x•(1:Matrix (Fin m) (Fin m) ℂ)-W).det=0:=by
         have hd:x•(1:Matrix (Fin m) (Fin m) ℂ)=Matrix.scalar (Fin m) x:=by
           ext p q;by_cases hpq:p=q<;>simp[hpq,Matrix.scalar_apply]
         rwa[hd,←Matrix.eval_charpoly]
       obtain⟨v,hv0,hv⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr Y
       have ud:W.mulVec v=x•v:=
         (sub_eq_zero.mp (by simpa[Matrix.sub_mulVec,Matrix.smul_mulVec] using hv)).symm
       have l:∀ t:ℕ,(W^t).mulVec v=(x^t)•v:=fun t=>by
         induction t with
      |zero=>simp
      |succ t ih=>rw[pow_succ',←Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,ud,vK,pow_succ]
       have ul:x^k=1:=by
         obtain⟨j,hj⟩:∃ j,v j≠0:=Function.ne_iff.mp hv0
         have :=xx (l k) j;rw[hWk,Matrix.one_mulVec,x8,QX] at this
         exact mul_right_cancel₀ hj (by simpa using this.symm)
       have :‖x‖^k=1:=by rw[←norm_pow,ul,norm_one]
       exact le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg x) hk.ne').mp this)
     have U6:‖W.trace‖≤m:=by
       rw[G]
       calc ‖W.charpoly.roots.sum‖≤(W.charpoly.roots.map (‖·‖)).sum :=
             norm_multiset_sum_le _
         _≤(W.charpoly.roots.map fun _=>(1:ℝ)).sum:=Multiset.sum_map_le_sum_map _ _ H
         _=m:=by simp[Z]
     linarith
   refine⟨g,fun r s hrs=> ?_⟩
   by_contra n_
   have w:∀ a b:ℕ,a < b->g^a≠g^b:=fun a b hab he=>by
     have :g^(b-a)=1:=mul_left_cancel (a:=g^a)
       (by rw[←pow_add,Nat.add_sub_of_le hab.le,xp,he.symm])
     refine V (b-a) (by omega) ((hφ (b-a)).symm.trans ?_)
     rw[this,vN];ext u v;simp[X6,Fin.ext_iff]
   rcases lt_or_gt_of_ne n_ with h|h
   · exact w r s h hrs
   · exact w s r h hrs.symm
 have J:(3≤n∧d=6)∨(3≤n∧7≤d)∨(4≤n∧d=4)∨
     (4≤n∧5≤d)∨(6≤n∧d=3):=by
   have uz:(0:ℚ) < n:=Nat.cast_pos.mpr (by omega)
   have U8:(0:ℚ) < d:=Nat.cast_pos.mpr (by omega)
   have hmul:(2:ℚ)*(d+n)≤n*d:=by
     have :=mul_le_mul_of_nonneg_right hth (by positivity:(0:ℚ)≤2*n*d);field_simp at this;linarith
   have un:2*(d+n)≤n*d:=by exact_mod_cast hmul
   by_cases h6:6≤n
   · rcases (show d=2∨d=3∨d=4∨5≤d by omega) with rfl|rfl|rfl|hd5<;>omega
   · interval_cases n<;>omega
 rcases J with ⟨hn3,rfl⟩|⟨hn3,hd7⟩|⟨hn4,rfl⟩|⟨hn4,hd5⟩|⟨hn6,rfl⟩
 · let z:kbˣ:=⟨⟨1,1⟩,⟨0,-1⟩,by decide,by decide⟩
   let W2:Matrix (Fin 2) (Fin 2) EisensteinInt:=yM (Z2 ⟨1,1⟩ 0) (Zd ⟨0,-1⟩ 1)
   have u5:((finRange 2).map fun i:Fin 2=>
       if i.1 % 2=0 then Z2 (z:kb) i
       else Zd ((z⁻¹:kbˣ):kb) i).prod=W2:=by
     simp[List.finRange_succ,W2,Zz,z]
   let N2:Matrix (Fin 2) (Fin 2) EisensteinInt:=fun i k=>
     ⟨(W2 i k).re-(if i=k then 1 else 0),(W2 i k).im⟩
   have F:W2^1-1=N2:=by
     rw[pow_one];ext i k;by_cases h:i=k
     · subst h;rw[X3,Matrix.one_apply_eq]
       exact EisensteinInt.mk_eq (by simp only[N2,↓reduceIte];rfl)
         (by dsimp only[N2];exact xT _)
     · exact EisensteinInt.mk_eq (by simp[N2,h,Matrix.one_apply_ne h])
         (by simp[N2,Matrix.one_apply_ne h])
   have O:N2 ⟨0,by decide⟩ ⟨0,by decide⟩=⟨1,1⟩:=by decide
   exact c (R:=kb) z (by decide) 2 (by omega) (by decide) 1
     (by rw[u5,F,←Zz];ext i k;fin_cases i<;>fin_cases k<;>decide)
     (by rw[u5,F,O];decide)
     (fun k hk h=>hk (by
       rw[u5,F,O] at h
       have :=xw EisensteinInt.re h;change k*1-0*1=0 at this;omega))
 · refine e 2 (by omega) (by omega) ?_
   set θ:ℝ:=2*uE / d;let zC:ℂ:=exp (2*↑uE*uD / ↑d)
   have hzi:(((Units.mk0 zC (exp_ne_zero _))⁻¹:ℂˣ):ℂ)=exp (-(↑θ*uD)):=by
     rw[Units.val_inv_eq_inv_val,Units.val_mk0,←exp_neg];congr 1;simp[θ];ring1
   have hz_eq:zC=exp (↑θ*uD):=by dsimp only[zC];congr 1;push_cast [θ];ring1
   have r_:(((finRange 2).map fun i:Fin 2=>
       if i.1 % 2=0 then Z2 zC i
       else Zd (((Units.mk0 zC (exp_ne_zero _))⁻¹:ℂˣ):ℂ) i).prod).trace=
       ((1+2*Real.cos θ:ℝ):ℂ):=by
     simp only[List.finRange_succ,List.finRange_zero,List.map,List.prod_cons,List.prod_nil,
       xp,vl,Fin.succ_zero_eq_one,Fin.val_one,↓reduceIte,show ¬1 % 2=0 by decide,
       Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,vY,Z2,Zd,V2,Fin.isValue]
     rw[show (((Units.mk0 zC (exp_ne_zero _))⁻¹:ℂˣ):ℂ)=cexp (-(↑θ*I)) from hzi,hz_eq,
       show -(↑θ*I)=↑(-θ)*I by push_cast;ring1,Complex.exp_mul_I,Complex.exp_mul_I]
     simp only[Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg];push_cast;ring1
   refine lt_of_lt_of_eq ?_ (xw norm r_).symm;rw[Complex.norm_real]
   have ux:(1 / 2:ℝ) < Real.cos θ:=by
     rw[show (1 / 2:ℝ)=Real.cos (uE / 3) from Real.cos_pi_div_three.symm]
     refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
     have hdR:(7:ℝ)≤d:=by exact_mod_cast hd7
     have i':=Real.pi_pos
     rw[show θ=2*uE / d from rfl,div_lt_div_iff₀ (by linarith) (by norm_num)];nlinarith
   rw[Real.norm_of_nonneg (by linarith)];norm_num;linarith
 · let z:ℂˣ:=⟨uD,-uD,by simp,by simp⟩
   have hsum:∑ t∈Finset.range 4,(z:ℂ)^t=0:=by simp[z,sum_range_succ]
   have hzi:(↑z⁻¹:ℂ)= -uD:=rfl
   let M3:Matrix (Fin 3) (Fin 3) ℂ:=!![1+I,1-I,-1;1,1-I,-1;0,-I,I]
   have hW:((finRange 3).map fun i:Fin 3=>if i.1 % 2=0 then Z2 (z:ℂ) i
       else Zd (↑z⁻¹:ℂ) i).prod=M3:=by
     rw[hzi];ext i k;fin_cases i<;>fin_cases k<;>
       simp[M3,z,List.finRange_succ,vY,vG,Z2,Zd,Complex.ext_iff]
   have hN:M3^4-1=!![2+2*I,2-2*I,-2-2*I;4,-4*I,-4;2-2*I,-2-2*I,-2+2*I]:=by
     have h2:M3^2=!![1+I,2-I,-2-I;2,1-2*I,-2;-I,-I,-1+I]:=by
       rw[sq];ext i k;fin_cases i<;>fin_cases k<;>
         simp[M3,vY,vG,Complex.ext_iff]<;>norm_num
     rw[show (4:ℕ)=2+2 from rfl,pow_add,h2]
     ext i k;fin_cases i<;>fin_cases k<;>simp[Complex.ext_iff]<;>norm_num
   refine c z hsum 3 (by omega) (by decide) 4 ?_ ?_ ?_
   · rw[hW,hN];ext i k;fin_cases i<;>fin_cases k<;>
       simp[vY,vG,Complex.ext_iff]<;>norm_num
   · rw[hW,hN];intro h;have :=xw Complex.re h;norm_num at this
   · rw[hW,hN];intro k hk h
     exact hk (Int.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
       fun h0=>by have :=xw Complex.re h0;norm_num at this))
 · refine e 3 (by omega) (by omega) ?_
   set θ:ℝ:=2*uE / d;let zC:ℂ:=exp (2*↑uE*uD / ↑d)
   have hzi:(((Units.mk0 zC (exp_ne_zero _))⁻¹:ℂˣ):ℂ)=
       exp (-(↑θ*uD)):=by
     rw[Units.val_inv_eq_inv_val,Units.val_mk0,←exp_neg];congr 1;simp[θ];ring1
   have hz_eq:zC=exp (↑θ*uD):=by dsimp only[zC];congr 1;push_cast [θ];ring1
   have r_:(((finRange 3).map fun i:Fin 3=>
       if i.1 % 2=0 then Z2 zC i
       else Zd (((Units.mk0 zC (exp_ne_zero _))⁻¹:ℂˣ):ℂ) i).prod).trace=
       ((2+3*Real.cos θ:ℝ):ℂ)+((Real.sin θ:ℝ):ℂ)*uD:=by
     have hW:((finRange 3).map fun i:Fin 3=>
         if i.1 % 2=0 then Z2 zC i
         else Zd (((Units.mk0 zC (exp_ne_zero _))⁻¹:ℂˣ):ℂ) i).prod=
         Z2 zC 0*(Zd (((Units.mk0 zC (exp_ne_zero _))⁻¹:ℂˣ):ℂ) 1*Z2 zC 2):=by
        simp[List.finRange_succ]
     rw[hW]
     simp only[Matrix.trace,vG,Matrix.diag_apply,vY,Z2,Zd,V2,
       Fin.isValue,vl,Fin.val_one,Fin.val_two,↓reduceIte,(by decide:(0:Fin 3)≠1),
       (by decide:(0:Fin 3)≠2),(by decide:(1:Fin 3)≠0),(by decide:(1:Fin 3)≠2),
       (by decide:(2:Fin 3)≠0),(by decide:(2:Fin 3)≠1)]
     rw[show (((Units.mk0 zC (exp_ne_zero _))⁻¹:ℂˣ):ℂ)=cexp (-(↑θ*I)) from hzi,hz_eq,
       show -(↑θ*I)=↑(-θ)*I by push_cast;ring1,Complex.exp_mul_I,Complex.exp_mul_I]
     simp only[Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg];push_cast
     linear_combination Complex.cos_sq_add_sin_sq (θ:ℂ)-Complex.sin (θ:ℂ)^2*Complex.I_sq
   have E:Real.cos (2*uE / 5)≤Real.cos θ:=by
     refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
     have hdR:(5:ℝ)≤d:=by exact_mod_cast hd5
     exact div_le_div_of_nonneg_left (by linarith [Real.pi_pos]) (by norm_num) hdR
   have us:(3 / 10:ℝ) < Real.cos (2*uE / 5):=by
     set c5:=Real.cos (2*uE / 5)
     have uv:0 < c5:=Real.cos_pos_of_mem_Ioo
       ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
     have uw:c5 < 1:=by
       rw[←Real.cos_zero]
       exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos])
         (by linarith [Real.pi_pos])
     have uu:Real.cos (2*(2*uE / 5))=Real.cos (3*(2*uE / 5)):=by
       rw[show 3*(2*uE / 5)=2*uE-2*(2*uE / 5) by ring1,Real.cos_two_pi_sub]
     rw[Real.cos_two_mul,Real.cos_three_mul] at uu
     have uc:(c5-1)*(4*c5^2+2*c5-1)=0:=by linarith
     have hq:4*c5^2+2*c5-1=0:=(mul_eq_zero.mp uc).resolve_left (by linarith);nlinarith
   have hc:(3 / 10:ℝ) < Real.cos θ:=lt_of_lt_of_le us E
   have uy:(9:ℝ) < ‖((2+3*Real.cos θ:ℝ):ℂ)+
    ((Real.sin θ:ℝ):ℂ)*uD‖^2:=by
     rw[Complex.sq_norm,Complex.normSq_add_mul_I];nlinarith [Real.sin_sq_add_cos_sq θ]
   refine lt_of_lt_of_eq ?_ (xw norm r_).symm
   set v:=‖((2+3*Real.cos θ:ℝ):ℂ)+((Real.sin θ:ℝ):ℂ)*uD‖
   have hv:0≤v:=norm_nonneg _;norm_num;nlinarith
 · obtain⟨hN0,hN00⟩:=QE
   exact c (R:=kb) ⟨⟨0,1⟩,⟨-1,-1⟩,by decide,by decide⟩ (by decide)
     5 (by omega) (by decide) 12 hN0 (by rw[hN00];decide)
     (fun k hk h=>hk (by
       rw[hN00] at h;have :=xw EisensteinInt.re h;change k*4-0*2=0 at this;omega))
private noncomputable abbrev mS := @MonoidAlgebra.single
private lemma yO {n d : ℕ} (c : ℂ) :
 let s:Fin (n-1)->MonoidAlgebra ℂ (kw n d):=
    fun i=>mS (z6 n d i) c
 (∀{i j:Fin (n-1)},i.1+2≤j.1->s i*s j=s j*s i)∧
  (∀{i j:Fin (n-1)},i.1+1=j.1->s i*s j*s i=s j*s i*s j)∧(∀ i,s i^d=(c^d)•1):=by
 intro s;refine⟨fun {i j} h=> ?_,fun {i j} h=> ?_,fun i=> ?_⟩
 · have h1:z6 n d i*z6 n d j*(z6 n d i)⁻¹*(z6 n d j)⁻¹=
  1:=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (CoxeterBraidRel.far h))
   have he:z6 n d i*z6 n d j=z6 n d j*z6 n d i:=
    eq_of_mul_inv_eq_one (by simpa only[_root_.mul_inv_rev,QT] using h1)
   simp only[s,MonoidAlgebra.single_mul_single,he]
 · have h1:z6 n d i*z6 n d j*z6 n d i*
      (z6 n d j)⁻¹*(z6 n d i)⁻¹*(z6 n d j)⁻¹=1:=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (CoxeterBraidRel.braid
     h.symm))
   have he:z6 n d i*z6 n d j*z6 n d i=
      z6 n d j*z6 n d i*z6 n d j:=
    eq_of_mul_inv_eq_one (by simpa only[_root_.mul_inv_rev,QT] using h1)
   simp only[s,MonoidAlgebra.single_mul_single,he]
 · have hp:∀ m,s i^m=mS (z6 n d i^m) (c^m):=fun m=>by
    induction m with
 |zero=>simp[MonoidAlgebra.one_def]
 |succ m ih=>simp[pow_succ,ih,s,MonoidAlgebra.single_mul_single]
   have h1:z6 n d i^d=1:=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (CoxeterBraidRel.pow i))
   rw[hp,h1,MonoidAlgebra.one_def,xg,QX,xp]
private lemma y6 {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
 (hth : (n : ℚ)⁻¹ + (d : ℚ)⁻¹ ≤ 2⁻¹) {B : Type*} [Ring B] [Algebra ℂ B]
 (π : B →ₐ[ℂ] MonoidAlgebra ℂ (kw n d)) {c : ℂ} (hc : c ≠ 0)
 (hs : ∀ i, ∃ x, π x = mS (z6 n d i) c)
 (a : ∀ i, ∃ x, π x = mS (z6 n d i)⁻¹ c⁻¹) : ¬Finite ℂ B:=fun _=>by
 let A:=MonoidAlgebra ℂ (kw n d)
 have l:∀ g:kw n d,∃ x,π x=mS g 1:=fun g=>by
  obtain⟨w,rfl⟩:=QuotientGroup.mk_surjective g
  refine FreeGroup.induction_on (C:=fun w=>∃ x,π x=mS (QuotientGroup.mk w) 1)
   w ⟨1,by simp[MonoidAlgebra.one_def]⟩ (fun i=>let ⟨x,hx⟩:=hs i;⟨c⁻¹•x,by
   rw[map_smul,hx,xg,QX,inv_mul_cancel₀ hc];rfl⟩) (fun i _=>let ⟨x,hx⟩:=a i;⟨c•x,by
   rw[map_smul,hx,xg,QX,mul_inv_cancel₀ hc];rfl⟩) (fun u v ⟨xu,hu⟩ ⟨xv,hv⟩=>⟨xu*xv,by
   rw[map_mul,hu,hv,MonoidAlgebra.single_mul_single,xp];rfl⟩)
 have b:Surjective π:=fun y=>MonoidAlgebra.induction_linear y ⟨0,vO π⟩
  (fun _ _ ⟨x1,h1⟩ ⟨x2,h2⟩=>⟨x1+x2,by rw[map_add,h1,h2]⟩) fun g r=>
  let ⟨x,hx⟩:=l g;⟨r•x,by rw[map_smul,hx,xg,QX,xp]⟩
 obtain⟨g,hgi⟩:=coxeter_braid_infinite_above_threshold n d hn hd hth
 have hli:LinearIndependent ℂ (fun r:ℕ=>(mS (g^r) 1:A)):=
  linearIndependent_iff'.mpr fun s k hsum r hr=>by
    have :=xw (fun f:A=>MonoidAlgebra.coeffAddEquiv f (g^r)) hsum
    simp only[map_sum,vO,Finsupp.coe_finsetSum,Finset.sum_apply,Finsupp.coe_zero,
     Pi.zero_apply,xg,QX,xp] at this
    let _:=Classical.decEq (kw n d)
    have m:∀(x:kw n d) (c:ℂ),MonoidAlgebra.coeffAddEquiv (mS x c) (g^r)=
      if x=g^r then c else 0:=fun _ _=>Finsupp.single_apply
    simp only[m] at this
    rwa[sum_eq_single r (fun t _ ht=>if_neg fun e=>ht (hgi e))
     (fun h=>absurd hr h),if_pos rfl] at this
 have :Finite ℂ A:=Module.Finite.of_surjective π.toLinearMap b
 have j:=(hli.comp (fun i:Fin (finrank ℂ A+1)=>(i:ℕ))
  Fin.val_injective).fintype_card_le_finrank
 rw[Fintype.card_fin] at j;exact Nat.not_succ_le_self _ j
/-- Above `1/n + 1/(k - 1) ≤ 1/2`,
 the degree-`k` tangle algebra admits infinite-dimensional specializations with `τ_i ≠ 0`. -/
theorem degreeKTangle_infinite_above_shifted_threshold (n k : ℕ) (hn : 2 ≤ n) (hk : 4 ≤ k)
   (hth : (n : ℚ)⁻¹ + ((k - 1 : ℕ) : ℚ)⁻¹ ≤ 2⁻¹) :
   ∃ (roots : Fin (k - 1) → ℂˣ) (w : ℂˣ) (mu delta : ℂ),
     Injective roots ∧
       (∀ i : Fin (n - 1), degreeK_τ ℂ n (k - 1) roots w mu delta i ≠ 0) ∧
       ¬ Module.Finite ℂ (DegreeKTangleAlgebra ℂ n (k - 1) roots w mu delta) := by
 set d:=k-1;have hd:3≤d:=by omega
 let ζ:ℂ:=exp (2*↑uE*uD / ↑d)
 have hζd:ζ^d=1:=by
   rw[←exp_nat_mul,show (d:ℂ)*(2*↑uE*uD / ↑d)=
     2*↑uE*uD by have :(d:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);field_simp,
     exp_two_pi_mul_I]
 let roots:Fin d→ℂˣ:=fun r=>Units.mk0 (ζ^r.1) (pow_ne_zero _ (exp_ne_zero _))
 have F:Injective roots:=fun a b h=>XZ<|by
   by_contra n_
   have z:∀{p q:ℕ},p < q->q < d→ζ^p≠ζ^q:=fun {p q} hpq hqd he=>by
     have h1:ζ^(q-p)=1:=vu (pow_ne_zero p (exp_ne_zero _))
       (by rw[←pow_add,Nat.add_sub_of_le hpq.le,xp,he.symm])
     rw[←exp_nat_mul,exp_eq_one_iff] at h1;rcases h1 with ⟨m,hm⟩
     have u6:2*(uE:ℂ)*uD≠0:=V9
       (V9 two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
     have hZ:((q-p:ℕ):ℤ)=m*d:=by
       exact_mod_cast mul_right_cancel₀ u6 (show ((q-p:ℕ):ℂ)*(2*↑uE*uD)=
         ↑m*↑d*(2*↑uE*uD) by
         have uj:(d:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
         calc _=↑(q-p)*(2*↑uE*uD / ↑d)*↑d:=by field_simp
           _=_:=by rw[hm];ring1)
     have uf:0 < ((q-p:ℕ):ℤ)∧((q-p:ℕ):ℤ) < d:=⟨by omega,by omega⟩
     rcases lt_trichotomy m 0 with hm0|rfl|hm0
     · nlinarith [show m≤ -1 by omega]
     · omega
     · nlinarith [show 1≤m by omega]
   have hv:ζ^a.1=ζ^b.1:=xw Units.val h;rcases lt_or_gt_of_ne n_ with hlt|hlt
   exacts[z hlt b.2 hv,z hlt a.2 hv.symm]
 have J:uB^d-(1:Polynomial ℂ)=
     ((finRange d).map fun r=>uB-vS (roots r:ℂ)).prod:=by
   let P:Polynomial ℂ:=uB^d-1;let Q:Polynomial ℂ:=∏ r:Fin d,(uB-vS
     (roots r:ℂ))
   have ue:Q=((finRange d).map fun r=>uB-vS (roots r:ℂ)).prod:=
     Fin.prod_univ_def _
   have O:Q∣P:=by
     have ud:Q=∏ x∈univ.image (fun r:Fin d=>(roots r:ℂ)),(uB-vS x):=
       (Finset.prod_image (f:=fun x:ℂ=>uB-vS x)
         fun _ _ _ _ e=>F (xS e)).symm
     rw[ud]
     refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy=>
       Polynomial.pairwise_coprime_X_sub_C Function.injective_id hxy) fun x hx=> ?_
     rcases Finset.mem_image.mp hx with ⟨r,_,rfl⟩
     exact Polynomial.dvd_iff_isRoot.mpr (by
       simp only[P,roots,Units.val_mk0,Polynomial.IsRoot.def,Polynomial.eval_sub,
         Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]
       rw[←pow_mul,Xa,pow_mul,hζd,one_pow,sub_self])
   rcases O with ⟨U,hU⟩;have W:P.Monic:=Polynomial.monic_X_pow_sub_C 1 (by omega)
   have V:Q.Monic:=Polynomial.monic_prod_of_monic _ _ fun _ _=>Polynomial.monic_X_sub_C _
   have T:P.natDegree=Q.natDegree:=by
     dsimp only[P,Q]
     rw[show (1:Polynomial ℂ)=vS 1 from rfl,natDegree_X_pow_sub_C,
       natDegree_prod_of_monic _ _ fun _ _=>Polynomial.monic_X_sub_C _];simp
   have uc:U.natDegree=0:=by
     have :=natDegree_mul V.ne_zero
       (show U≠0 by rintro rfl;rw[Xc] at hU;exact W.ne_zero hU)
     rw[←hU,T] at this;omega
   rw[Polynomial.eq_C_of_natDegree_eq_zero uc] at hU;have N:=xw leadingCoeff hU
   rw[W.leadingCoeff,leadingCoeff_mul,V.leadingCoeff,xq,leadingCoeff_C] at N
   change P=_;rw[hU,←N,Polynomial.C_1,xp,ue]
 let g:ℂˣ:=1;let s:ℂˣ:= -1
 let t:ℂ:=((finRange d).tail.map fun r=>(-1:ℂ)-(roots r:ℂ)).prod
 have u5:roots ⟨0,by omega⟩=1:=xS (by simp[roots]);refine⟨roots,s,t,-2,F,fun i h0=> ?_,?_⟩
 · have hp:=yr (R:=ℂ) (n:=n) (a:=g) (b:=g) (c:=g) (w:=s) (mu:=4)
     (delta:= -2) (by ext;simp[g,s]) (by simp[g,s];norm_num)
     (by simp[g];norm_num)
   have E:∀ j,tlCross (n:=n) g j*tlCross g j=1:=fun j=>by
     have Z:tlMat (n:=n) g j*tlMat g j=(-2:ℂ)•tlMat g j:=hp.2.2.1 j
     simp only[tlCross,g,inv_one,Units.val_one,vF,xj,xk,xq,xp,Z];ext;simp;ring1
   have H:∀ j,tlCross (n:=n) g j*tlMat g j=(-1:ℂ)•tlMat g j∧
       tlMat (n:=n) g j*tlCross g j=(-1:ℂ)•tlMat g j:=
     fun j=>⟨hp.2.2.2.2.2.2.1 j,hp.2.2.2.2.2.2.2.1 j⟩
   let o:xN ℂ (TangleGen n) →ₐ[ℂ] Matrix (Fin n->Bool) (Fin n->Bool) ℂ:=
     mF ℂ fun | .σ j=>tlCross g j | .σInv j=>tlCross g j | .τ j=>tlMat g j
   let ρ:DegreeKTangleAlgebra ℂ n d roots s t (-2) →ₐ[ℂ] _:=
     liftAlgHom ℂ ⟨o,fun {x y} (hr:DegreeKTangleRel ℂ n d roots s t (-2) x y)=>by
       have v {a0 b0:Fin (n-1)} (h:AdjIdx a0 b0):
           tlMat (n:=n) g a0*tlMat g b0*tlCross g a0=tlMat g a0*tlCross g b0:=by
         simp only[tlCross,g,inv_one,Units.val_one,vF,xk,xp];rw[hp.2.2.2.2.1 h,add_comm]
       have u {a0 b0:Fin (n-1)} (h:AdjIdx a0 b0):
           tlCross (n:=n) g a0*tlMat g b0*tlMat g a0=tlCross g b0*tlMat g a0:=by
         simp only[tlCross,g,inv_one,Units.val_one,vF,xj,xq];rw[hp.2.2.2.2.1 h,add_comm]
       rcases hr with
         ⟨⟨j,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ |
         ⟨_,_,⟨h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨h,rfl,rfl⟩|⟨h,rfl,rfl⟩ |
           ⟨h,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ |
             ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩⟩⟩
       · simpa[o] using E j
       · simpa[o] using E j
       · simpa[o] using hp.2.2.1 j
       · simpa[o,s] using (H j).1
       · simpa[o,s] using (H j).2
       rotate_left 1
       · simpa[o] using hp.1 h
       · simpa[o] using hp.2.2.2.1 h
       · simpa[o] using hp.2.1 h
       · simpa[o] using hp.2.2.2.2.2.1 h
       · simpa[o] using hp.2.2.2.2.1 h
       · simpa[o,s] using hp.2.2.2.2.2.2.2.2.1 h
       · simpa[o,s] using hp.2.2.2.2.2.2.2.2.1 h
       · simpa[o] using v h
       · simpa[o] using v h
       · simpa[o] using u h
       · simpa[o] using u h
       · simpa[o] using hp.2.2.2.2.2.2.2.2.2.1 h
       · simpa[o] using hp.2.2.2.2.2.2.2.2.2.1 h
       · have G:∀ L:List (Fin d),(L.map fun r=>tlCross (n:=n) g j-aM ℂ _ (roots r:ℂ)).prod*
               tlMat g j=(L.map fun r=>(-1:ℂ)-(roots r:ℂ)).prod•tlMat g j:=
                fun L=>by
           induction L with
        |nil=>simp
        |cons r L ih=>
             simp only[List.map_cons,List.prod_cons,XV,ih,QV]
             rw[sub_mul,(H j).1,QU,QW,xq,← sub_smul,vK,Xa]
         have u7:finRange d=⟨0,by omega⟩ :: (finRange d).tail:=by
           rcases h:finRange d with _|⟨a0,tl⟩
           · exact absurd (xw List.length h) (by simp;omega)
           · have u9:a0=⟨0,by omega⟩:=XZ (by
               have :=xw (·[0]?) h
               simp[show 0 < d by omega] at this
               exact xw Fin.val this.symm)
             simp[u9]
         simp only[map_list_prod,List.map_map,V8,o,lift_ι_apply]
         conv_lhs=>rw[u7]
         rw[List.map_cons,List.prod_cons]
         have h0:(o ∘ fun r=>
             ι ℂ (TangleGen.σ j)-aM ℂ _ (roots r:ℂ)) ⟨0,by omega⟩=
             tlMat g j:=by simp[o,u5,tlCross,g]
         have Y:((finRange d).tail.map (o ∘ fun r=>
             ι ℂ (TangleGen.σ j)-aM ℂ _ (roots r:ℂ)))=
             ((finRange d).tail.map fun r=>
             tlCross (n:=n) g j-aM ℂ _ (roots r:ℂ)):=
           List.map_congr_left fun r _=>by simp[o]
         rw[h0,Y,(Commute.list_prod_right _ _ fun _ hm=>by
           rcases List.mem_map.mp hm with ⟨r,_,rfl⟩
           rw[show tlMat (n:=n) g j=tlCross g j-1 by simp[tlCross,g]]
           exact ((Commute.refl _).sub_right (Algebra.commute_algebraMap_right _ _)).sub_left
             (Commute.one_left _)).eq,G]⟩
   have n_:(⟨i.1,by omega⟩ : Fin n)≠⟨i.1+1,by omega⟩ :=
     fun e=>by have :i.1=i.1+1:=xw Fin.val e;omega
   have:=xx (xx (xw ρ h0) (fun k=>decide (k=⟨i.1,by omega⟩)))
     (fun k=>decide (k=⟨i.1,by omega⟩))
   simp[ρ,o,degreeK_τ,tlMat,tlSinglet,g,n_.symm] at this
 · obtain⟨hfar,hbr,hord⟩:=yO (n:=n) (d:=d) 1
   let l:xN ℂ (TangleGen n) →ₐ[ℂ] MonoidAlgebra ℂ (kw n d):=
     mF ℂ fun
      | .σ i=>mS (z6 n d i) 1
      | .σInv i=>mS (z6 n d i)⁻¹ 1
      | .τ _=>0
   let π:DegreeKTangleAlgebra ℂ n d roots s t (-2) →ₐ[ℂ] _:=
     liftAlgHom ℂ ⟨l,fun {x y} (hr:DegreeKTangleRel ℂ n d roots s t (-2) x y)=>by
       rcases hr with
         ⟨⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ |
         ⟨_,_,⟨h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨h,rfl,rfl⟩|⟨_,rfl,rfl⟩ |
           ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ |
             ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩⟩⟩
       · simp only[xl,vN,l,lift_ι_apply]
         rw[MonoidAlgebra.single_mul_single,mul_inv_cancel,xp,MonoidAlgebra.one_def]
       · simp only[xl,vN,l,lift_ι_apply]
         rw[MonoidAlgebra.single_mul_single,inv_mul_cancel,xp,MonoidAlgebra.one_def]
       · simp[l]
       · simp[l]
       · simp[l]
       · rw[V8,show l (ι ℂ (.τ i))=0 by simp[l],smul_zero]
         have u8:l (((finRange d).map fun r=>
             ι ℂ (TangleGen.σ i)-aM ℂ _ (roots r:ℂ)).prod)=
             aeval (l (ι ℂ (.σ i))) (uB^d-(1:Polynomial ℂ)):=by
           rw[J,map_list_prod,map_list_prod,List.map_map,List.map_map];congr 1
           ext r;simp[aeval_C]
         rw[u8,xn,xo,vN,aeval_X,show l (ι ℂ (.σ i))^d=1 by
           simpa[l] using hord i,sub_self]
       · simpa[l] using hfar h
       · simp[l]
       · simpa[l] using hbr h.symm
       all_goals simp[l]⟩
   exact y6 hn (by omega) hth π one_ne_zero
     (fun i=>⟨mkAlgHom ℂ _ (ι ℂ (.σ i)),by simp[π,l]⟩)
     (fun i=>⟨mkAlgHom ℂ _ (ι ℂ (.σInv i)),by simp[π,l]⟩)
/-- For every `n ≥ 6`,
 both a complex self-consistent `E_7` specialization with `τ_i ≠ 0` and the universal `T_n` are not
 finitely generated modules. -/
theorem quarticTangle_infinite_ge_six (n : ℕ) (hn : 6 ≤ n) :
   (∃ (a b c w : ℂˣ) (mu delta : ℂ), IsSelfConsistent a b c w mu delta ∧
       (a : ℂ) * (b : ℂ) ^ 3 = -1 ∧
       (a : ℂ) ≠ b ∧ (b : ℂ) ≠ c ∧ (a : ℂ) ≠ c ∧
       (∀ i : Fin (n - 1), τ ℂ n a b c w mu delta i ≠ 0) ∧
       ¬ Module.Finite ℂ (QuarticTangleAlgebra ℂ n a b c w mu delta)) ∧
   (let _ : CommRing UnivRing := Ideal.Quotient.commRing _
    let aU := univUnit 0; let bU := univUnit 1; let cU := univUnit 2
    ¬ Module.Finite UnivRing (QuarticTangleAlgebra UnivRing n aU bU cU ((aU * bU * cU) ^ 3)
        (canonicalMu (aU : UnivRing) bU cU) univDelta)) := by
 let ω:ℂ:=exp (2*↑uE*uD / 3);let lam:ℂ:=exp (5*↑uE*uD / 12)
 have w3:ω^3=1:=by
   rw[←exp_nat_mul,Nat.cast_ofNat,show (3:ℂ)*(2*↑uE*uD / 3)=
     2*↑uE*uD by ring1,exp_two_pi_mul_I]
 have w1:ω≠1:=fun h=>by
   obtain⟨m,hm⟩:=exp_eq_one_iff.mp h
   have V:2*(uE:ℂ)*uD≠0:=V9
     (V9 two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
   have hc:(1:ℂ)=↑m*3:=mul_right_cancel₀ V (by
     calc (1 : ℂ)*(2*↑uE*uD)=(2*↑uE*uD / 3)*3:=by ring1
       _= ↑m*3*(2*↑uE*uD):=by rw[hm];ring1)
   have hZ:(1:ℤ)=m*3:=by exact_mod_cast hc
   omega
 have hωq:ω^2+ω+1=0:=vu (sub_ne_zero.mpr w1)
   (by linear_combination w3)
 have q:lam^4= -ω:=by
   rw[←exp_nat_mul,Nat.cast_ofNat,show (4:ℂ)*(5*↑uE*uD / 12)=
     2*↑uE*uD / 3+↑uE*uD by ring1,exp_add,Complex.exp_pi_mul_I,mul_neg_one]
 have hω0:ω≠0:=exp_ne_zero _;have g:lam≠0:=exp_ne_zero _
 let a:ℂˣ:=Units.mk0 (lam*ω^2) (V9 g (pow_ne_zero 2 hω0));let b:ℂˣ:=Units.mk0 (lam*ω) (V9 g hω0)
 let c:ℂˣ:=Units.mk0 lam g;let w:ℂˣ:=(a*b*c)^3;let delta:ℂ:= -((b:ℂ)^2)-(↑b⁻¹:ℂ)^2
 have he7:(a:ℂ)*(b:ℂ)^3= -1:=by
   change lam*ω^2*(lam*ω)^3= -1
   calc _=lam^4*ω^2*ω^3:=by ring1
     _= -1:=by rw[q,w3];linear_combination -w3
 have z:(w:ℂ)=a:=by
   change (lam*ω^2*(lam*ω)*lam)^3=lam*ω^2
   calc _=lam*(lam^4)^2*(ω^3)^3:=by ring1
     _=_:=by rw[q,w3];ring1
 have J:(a:ℂ)+b+c=0:=by
   change lam*ω^2+lam*ω+lam=0;linear_combination lam*hωq
 have H:(a:ℂ)*b+b*c+c*a=0:=by
   change lam*ω^2*(lam*ω)+lam*ω*lam+lam*(lam*ω^2)=0;linear_combination lam^2*w3+lam^2*hωq
 have L:canonicalMu (a:ℂ) b c=0:=by simp[canonicalMu,sym1,sym2,J,H]
 have hSC:VO a b c w 0 delta:=⟨rfl,L.symm,by
   rw[Xb,z];dsimp only[cubicPoly,sym1,sym2];ring1⟩
 have hτ:∀ i:Fin (n-1),τ ℂ n a b c w 0 delta i≠0:=fun i h0=>by
   have T:w= -(b⁻¹^3):=xS (mul_right_cancel₀ (pow_ne_zero 3 b.ne_zero) (by
     rw[z,uC,x6,neg_mul,←mul_pow,b.inv_mul,one_pow,he7]))
   have hp:=yr (R:=ℂ) (n:=n) (a:=b) (b:=c) (c:=a) (w:=w) (mu:=0)
     (delta:=delta) T (by simp[z]) rfl
   let ρ:VH ℂ n a b c w 0 delta →ₐ[ℂ] _:=
     zz (tlCross b) (tlMat b) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
       hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1
       hp.2.2.2.2.2.2.2.2.2.1 fun j=>by
         have h:=hp.2.2.2.2.2.2.2.2.2.2 j
         have Y:Commute (tlCross (n:=n) b j-aM ℂ _ (a:ℂ))
             ((tlCross b j-aM ℂ _ (b:ℂ))*(tlCross b j-aM ℂ _ (c:ℂ))):=
           (((Commute.refl _).sub_right (Algebra.commute_algebraMap_right _ _)).sub_left
             (Algebra.commute_algebraMap_left _ _)).mul_right
             (((Commute.refl _).sub_right (Algebra.commute_algebraMap_right _ _)).sub_left
               (Algebra.commute_algebraMap_left _ _))
         rwa[QT,Y.eq]
   have W:(⟨i.1,by omega⟩ : Fin n)≠⟨i.1+1,by omega⟩ :=
     fun e=>by have :i.1=i.1+1:=xw Fin.val e;omega
   have:=xx (xx (xw ρ h0) (fun k=>decide (k=⟨i.1,by omega⟩)))
     (fun k=>decide (k=⟨i.1,by omega⟩))
   simp[ρ,zp,tlMat,tlSinglet,W.symm] at this
 have o: ¬Finite ℂ (VH ℂ n a b c w 0 delta):=by
   obtain⟨hfar,hbr,hord⟩:=yO (n:=n) (d:=3) lam
   let l:Fin (n-1)->MonoidAlgebra ℂ (kw n 3):=
     fun i=>mS (z6 n 3 i) lam
   let v:Fin (n-1)->MonoidAlgebra ℂ (kw n 3):=
     fun i=>mS (z6 n 3 i)⁻¹ lam⁻¹
   let π:=QuarticTangleAlgebra.lift (R:=ℂ) (n:=n) (a:=a) (b:=b) (c:=c)
     (w:=w) (mu:=0) (delta:=delta) l v (fun _=>0)
     (fun _=>by dsimp only[l,v];rw[MonoidAlgebra.single_mul_single,mul_inv_cancel,
       mul_inv_cancel₀ g,MonoidAlgebra.one_def])
     (fun _=>by dsimp only[l,v];rw[MonoidAlgebra.single_mul_single,inv_mul_cancel,
       inv_mul_cancel₀ g,MonoidAlgebra.one_def])
     (fun h=>hfar h) (fun h=>hbr h.symm)
     (fun _=>by simp) (fun _=>by simp) (fun _=>by simp) (fun _=>by simp)
     (fun _=>by simp) (fun _=>by simp) (fun _=>by simp) (fun _=>by simp)
     (fun _=>by simp) (fun _=>by simp) (fun _=>by simp) (fun _=>by simp)
     (fun _=>by simp) (fun _=>by simp)
     (fun i=>by
       have U:(l i-aM ℂ _ (a:ℂ))*(l i-aM ℂ _ (b:ℂ))*
           (l i-aM ℂ _ (c:ℂ))=l i^3-(lam^3)•1:=by
         simp only[QU,sub_mul,mul_sub,QW,QV,
           xq,xp];rw[show l i^3=l i*l i*l i from pow_three' ..]
         have e3:(a:ℂ)*b*c=lam^3:=by
           change lam*ω^2*(lam*ω)*lam=lam^3;linear_combination lam^3*w3
         rw[show l i*l i*l i-(a:ℂ)•(l i*l i) -
             (b:ℂ)•(l i*l i-(a:ℂ)•l i) -
             (c:ℂ)•(l i*l i-(a:ℂ)•l i-(b:ℂ)•(l i-(a:ℂ)•1))=
             l i*l i*l i-((a:ℂ)+b+c)•(l i*l i)+
             ((a:ℂ)*b+b*c+c*a)•l i-((a:ℂ)*b*c)•1 by module,J,H,e3,vE,vE,xT,Xd]
       rw[U,hord i,sub_self,vE])
   exact y6 (by omega) (by decide)
     (by have :(n:ℚ)⁻¹≤6⁻¹:=inv_anti₀ (by norm_num) (by exact_mod_cast hn);linarith)
     π g (fun i=>⟨σ ℂ n a b c w 0 delta i,yo ..⟩)
     (fun i=>⟨σInv ℂ n a b c w 0 delta i,Zj ..⟩)
 let Q:=kr 0;let P:=kr 1;let O:=kr 2;let wU:=(Q*P*O)^3;let F:=canonicalMu (Q:kq) P O
 have t: ¬Finite kq
     (VH kq n Q P O wU F ku):=fun hfin=>by
   obtain⟨S,hS⟩:=Module.Finite.fg_top (R:=kq)
     (M:=VH kq n Q P O wU F ku)
   let f:=yf hSC;obtain⟨ha,hb,hc,hw,hmu,hd⟩:=qu hSC
   let bc:=baseChange (n:=n) (a:=kr 0) (b:=kr 1)
     (c:=kr 2) (w:=(kr 0*kr 1*kr 2)^3)
     (mu:=canonicalMu (kr 0:kq) (kr 1) (kr 2)) (delta:=ku) f
   let M:=span ℂ (bc '' (S:Set _))
   have N (u):bc u∈M:=ZT (s:=(S:Set _)) (p:=fun u=>bc u∈M)
     (hS.symm▸Submodule.mem_top) (fun x hx=>QZ ⟨x,hx,rfl⟩) (by simp)
     (fun _ _ hx hy=>by rw[xm];exact M.add_mem hx hy)
     (fun r _ hx=>by rw[QuarticTangleAlgebra.baseChange_smul];exact M.smul_mem (f r) hx)
   have E (g0 y) (hy:y∈M):bc g0*y∈M:=ZT (p:=fun y=>bc g0*y∈M) hy
     (by rintro _ ⟨x,_,rfl⟩;rw[←xl];exact N (g0*x)) (by simp)
     (fun _ _ hp hq=>by rw[xk];exact M.add_mem hp hq)
     (fun r _ hp=>by rw[QV];exact M.smul_mem r hp)
   have G:=zI M (by simpa using N 1)
     (fun i y hy=>by
       simpa[bc,QuarticTangleAlgebra.Z5] using E (σ _ n _ _ _ _ _ _ i) y hy)
     (fun i y hy=>by
       simpa[bc,QuarticTangleAlgebra.zR] using E (σInv _ n _ _ _ _ _ _ i) y hy)
     (fun i y hy=>by
       simpa[bc,QuarticTangleAlgebra.zV] using E (τ _ n _ _ _ _ _ _ i) y hy)
   let A':=VH ℂ n (map f (kr 0)) (map f (kr 1))
     (map f (kr 2)) (Units.map f ((kr 0*kr 1*kr 2)^3))
     (f (canonicalMu (kr 0:kq) (kr 1) (kr 2))) (f ku)
   let _:=Classical.decEq A'
   have q':Finite ℂ A':=Module.finite_def.mpr ⟨S.image bc,by simpa[M] using G⟩
   exact o ((fun {a1 b1 c1 w1:ℂˣ} {m1 d1:ℂ} (e1:a1=a) (e2:b1=b) (e3:c1=c) (e4:w1=w)
     (e5:m1=_) (e6:d1=_) (h:Finite ℂ (VH ℂ n a1 b1 c1 w1 m1 d1))=>by
       subst e1 e2 e3 e4 e5 e6;exact h) ha hb hc hw hmu hd q')
 have hbc:(b:ℂ)≠c:=fun h=>w1 (vu g (by simpa[b,c] using h))
 have u5:(a:ℂ)≠b:=fun h=>w1 (vu hω0
   (by simpa[a,b,sq,QT] using vu g h))
 have Z:(a:ℂ)≠c:=fun h=>w1 (vu (pow_ne_zero 2 hω0)
   (by rw[←pow_succ,w3,show ω^2=1 from vu g (by simpa[a,c] using h),xp]))
 exact⟨⟨a,b,c,w,0,delta,hSC,he7,u5,hbc,Z,hτ,o⟩,t⟩
end MainProofs

end Mathoverflow413581

open OMA.S_mo_413581 in
theorem OMA.solution : type_of% @OMA.S_mo_413581.main := by
 intro K _ a b c w mu delta
 let g : Mathoverflow413581.TangleGen 4 → QuarticTangleAlgebra K 4 a b c w mu delta
  | .σ i => RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (.σ i))
  | .σInv i => RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (.σInv i))
  | .τ i => RingQuot.mkAlgHom K _ (FreeAlgebra.ι K (.τ i))
 have hg {u v} (h : Mathoverflow413581.QuarticTangleRel K 4 a b c w mu delta u v) :
   FreeAlgebra.lift K g u = FreeAlgebra.lift K g v := by
    have mk {x y} (hr : QuarticTangleRel K 4 a b c w mu delta x y) := RingQuot.mkAlgHom_rel K hr
    rcases h with
      ⟨⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨i, j, ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ |
        ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩⟩
    · simpa[g] using mk (.σ_mul_σInv i)
    · simpa[g] using mk (.σInv_mul_σ i)
    · simpa[g,Algebra.smul_def] using mk (.τ_sq i)
    · simpa[g,Algebra.smul_def] using mk (.σ_mul_τ i)
    · simpa[g,Algebra.smul_def] using mk (.τ_mul_σ i)
    · simpa[g,Algebra.smul_def] using mk (.cubic_skein i)
    · simpa[g] using mk (.σ_comm_far h)
    · simpa[g] using mk (.τ_comm_far h)
    · simpa[g] using mk (.braid_rel h)
    · simpa[g] using mk (.σ_τ_comm_far h)
    · simpa[g] using mk (.τ_adj h)
    · simpa[g,Algebra.smul_def] using mk (.τ_σ_τ h)
    · simpa[g,Algebra.smul_def] using mk (.τ_σInv_τ h)
    · simpa[g] using mk (.τ_τ_σ h)
    · simpa[g] using mk (.τ_τ_σInv h)
    · simpa[g] using mk (.σ_τ_τ h)
    · simpa[g] using mk (.σInv_τ_τ h)
    · simpa[g] using mk (.σ_σ_τ h)
    · simpa[g] using mk (.σInv_σInv_τ h)
 let φ := RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K g, @hg⟩
 have hφ (x) : φ (RingQuot.mkAlgHom K _ (FreeAlgebra.ι K x)) = g x := by
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
 have hs : Function.Surjective φ := fun y => by
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (QuarticTangleRel K 4 a b c w mu delta) y
  refine FreeAlgebra.induction K (TangleGen 4)
   (fun r => ⟨algebraMap K _ r, by rw [AlgHom.commutes,AlgHom.commutes]⟩)
   (fun | .σ i => ⟨_, hφ (.σ i)⟩ | .σInv i => ⟨_, hφ (.σInv i)⟩ | .τ i => ⟨_, hφ (.τ i)⟩)
   (fun _ _ ⟨u,hu⟩ ⟨v,hv⟩=>⟨u*v,by simp[hu,hv]⟩)
   (fun _ _ ⟨u,hu⟩ ⟨v,hv⟩=>⟨u+v,by simp[hu,hv]⟩) z
 have := Mathoverflow413581.quarticTangle4_module_finite K a b c w mu delta
 exact Module.Finite.of_surjective φ.toLinearMap hs
