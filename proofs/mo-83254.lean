import OMAStatements.S_mo_83254
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace MO83254
open LinearAlgebra

variable {E : Type} {B : Type*} [Ring E] [Algebra ℂ E] [Semiring B] [Algebra ℂ B]

private theorem gpLift_factor (f : E →ₐ[ℂ] B) (t : B)
    (i : Bool) (e : Factors E i) :
    gpLift f t (FreeProduct.ι ℂ (Factors E) i e) = (factorMaps f t (i := i)) e :=
  DFunLike.congr_fun (FreeProduct.lift_comp_ι ℂ (Factors E) (i := i) (factorMaps f t)) e

@[simp] theorem gpLift_coeff (f : E →ₐ[ℂ] B) (t : B) (e : E) :
    gpLift f t (coeff E e) = f e :=
  gpLift_factor f t false e

@[simp] theorem gpLift_scalarPoly (f : E →ₐ[ℂ] B) (t : B) (p : Polynomial ℂ) :
    gpLift f t (scalarPoly E p) = Polynomial.aeval t p :=
  gpLift_factor f t true p

@[simp] theorem gpLift_x (f : E →ₐ[ℂ] B) (t : B) :
    gpLift f t (x E) = t := by
  simp [x]

theorem gpLift_unique (f : E →ₐ[ℂ] B) (t : B) (g : GP E →ₐ[ℂ] B)
    (hf : ∀ a : E, g (coeff E a) = f a) (ht : g (x E) = t) :
    g = gpLift f t := by
  apply FreeProduct.lift_unique
  intro i
  cases i with
  | false => exact AlgHom.ext hf
  | true =>
      apply Polynomial.algHom_ext
      exact ht.trans (Polynomial.aeval_X t).symm

@[simp] theorem gpMap_coeff {E' : Type} [Ring E'] [Algebra ℂ E']
    (f : E →ₐ[ℂ] E') (a : E) : gpMap f (coeff E a) = coeff E' (f a) := by
  simp [gpMap]

@[simp] theorem gpMap_x {E' : Type} [Ring E'] [Algebra ℂ E']
    (f : E →ₐ[ℂ] E') : gpMap f (x E) = x E' := by
  simp [gpMap]

@[simp] theorem eval_coeff (t a : E) : eval t (coeff E a) = a := by
  simp [eval]

@[simp] theorem eval_x (t : E) : eval t (x E) = t := by
  simp [eval]

theorem coeff_injective (E : Type) [Ring E] [Algebra ℂ E] :
    Function.Injective (coeff E) :=
  Function.LeftInverse.injective (eval_coeff (0 : E))

theorem central_of_commute (a : E) (ha : Commute (coeff E a) (x E)) :
    ∀ t : E, Commute a t := by
  intro t
  have h := congrArg (eval t) ha.eq
  simpa [Commute, SemiconjBy] using h

/-- A faithful evaluation after coefficient extension proves the extension injective. -/
theorem gpMap_injective_of_eval {E' : Type} [Ring E'] [Algebra ℂ E']
    (f : E →ₐ[ℂ] E') (t : E') (h : Function.Injective (gpLift f t)) :
    Function.Injective (gpMap f) := by
  have heq : (eval t).comp (gpMap f) = gpLift f t :=
    gpLift_unique f t _ (fun a => by simp) (by simp)
  intro p q hpq
  apply h
  rw [← heq]
  exact congrArg (eval t) hpq

/-- Induction from coefficient constants and one indeterminate, using sums and products. -/
theorem gp_induction (P : GP E → Prop)
    (hcoeff : ∀ a, P (coeff E a)) (hx : P (x E))
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) (p : GP E) : P p := by
  let S : Subalgebra ℂ (GP E) :=
    { carrier := {q | P q}
      add_mem' := fun ha hb => hadd _ _ ha hb
      mul_mem' := fun ha hb => hmul _ _ ha hb
      algebraMap_mem' := fun z => by
        change P (algebraMap ℂ (GP E) z)
        rw [← (coeff E).commutes z]
        exact hcoeff _ }
  let toS : GP E →ₐ[ℂ] S := gpLift ((coeff E).codRestrict S hcoeff) ⟨x E, hx⟩
  have hidentity : S.val.comp toS = AlgHom.id ℂ (GP E) := by
    have hL :=
      gpLift_unique (coeff E) (x E) (S.val.comp toS)
        (fun a => by change ((toS (coeff E a) : S) : GP E) = _; simp [toS])
        (by change ((toS (x E) : S) : GP E) = _; simp [toS])
    have hR := gpLift_unique (coeff E) (x E) (AlgHom.id ℂ (GP E))
      (fun _ => rfl) rfl
    exact hL.trans hR.symm
  have hp : ((toS p : S) : GP E) = p := DFunLike.congr_fun hidentity p
  exact hp ▸ (toS p).property

end MO83254

namespace MO83254Endomorphism

/-- The countable product of copies of a complex vector space. -/
abbrev V (W : Type*) := ℕ → W

abbrev E (W : Type*) [AddCommGroup W] [Module ℂ W] := Module.End ℂ (V W)

variable (W : Type*) [AddCommGroup W] [Module ℂ W]

/-- Insert one copy of the full sequence into a residue class modulo three. -/
def u (i : Fin 3) : E W where
  toFun f k := if k % 3 = i.val then f (k / 3) else 0
  map_add' f g := by
    funext k
    by_cases h : k % 3 = i.val <;> simp [h, Pi.add_apply]
  map_smul' c f := by
    funext k
    by_cases h : k % 3 = i.val <;> simp [h, Pi.smul_apply]

/-- Select the copy of the full sequence on a residue class modulo three. -/
def v (i : Fin 3) : E W where
  toFun f k := f (3 * k + i.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem v_mul_u_self (i : Fin 3) : v W i * u W i = 1 := by
  apply LinearMap.ext
  intro f
  funext k
  change (if (3 * k + i.val) % 3 = i.val then f ((3 * k + i.val) / 3) else 0) = f k
  have hi := i.isLt
  have hrem : (3 * k + i.val) % 3 = i.val := by omega
  have hquot : (3 * k + i.val) / 3 = k := by omega
  rw [if_pos hrem, hquot]

theorem v_mul_u_ne {i j : Fin 3} (hij : i ≠ j) : v W i * u W j = 0 := by
  apply LinearMap.ext
  intro f
  funext k
  change (if (3 * k + i.val) % 3 = j.val then f ((3 * k + i.val) / 3) else 0) = 0
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi := i.isLt
  have hrem : (3 * k + i.val) % 3 = i.val := by omega
  rw [hrem, if_neg hne]

private def evaluateFirst (φ₀ : W →ₗ[ℂ] ℂ) : V W →ₗ[ℂ] ℂ :=
  φ₀.comp (LinearMap.proj (0 : ℕ))

theorem center_iff_scalar (w₀ : W) (φ₀ : W →ₗ[ℂ] ℂ) (hφ : φ₀ w₀ = 1) (T : E W) :
    T ∈ Subring.center (E W) ↔ ∃ c : ℂ, T = algebraMap ℂ (E W) c := by
  constructor
  · intro hT
    let e : V W := fun _ => w₀
    refine ⟨φ₀ (T e 0), ?_⟩
    apply LinearMap.ext
    intro w
    let A : E W := (evaluateFirst W φ₀).smulRight w
    have h := congrArg (fun F : E W => F e) ((Subring.mem_center_iff.mp hT) A)
    change A (T e) = T (A e) at h
    have he : A e = w := by
      change φ₀ w₀ • w = w
      rw [hφ, one_smul]
    rw [he] at h
    change φ₀ (T e 0) • w = T w at h
    rw [Algebra.algebraMap_eq_smul_one]
    exact h.symm
  · rintro ⟨c, rfl⟩
    exact Subring.mem_center_iff.mpr fun A => (Algebra.commutes c A).symm

end MO83254Endomorphism

namespace MO83254

/-- The left regular representation acting separately on each term of a sequence. -/
noncomputable def regularRep (A : Type) [Ring A] [Algebra ℂ A] :
    GP A →ₐ[ℂ] Module.End ℂ (ℕ → GP A) where
  toFun p := (LinearMap.mulLeft ℂ p).compLeft ℕ
  map_zero' := by
    apply LinearMap.ext
    intro f
    funext k
    change 0 * f k = 0
    exact zero_mul _
  map_one' := by
    apply LinearMap.ext
    intro f
    funext k
    change 1 * f k = f k
    exact one_mul _
  map_add' p q := by
    apply LinearMap.ext
    intro f
    funext k
    change (p + q) * f k = p * f k + q * f k
    exact add_mul _ _ _
  map_mul' p q := by
    apply LinearMap.ext
    intro f
    funext k
    change (p * q) * f k = p * (q * f k)
    exact mul_assoc _ _ _
  commutes' c := by
    apply LinearMap.ext
    intro f
    funext k
    change algebraMap ℂ (GP A) c * f k = c • f k
    exact (Algebra.smul_def c (f k)).symm

@[simp]
theorem regularRep_apply (A : Type) [Ring A] [Algebra ℂ A]
    (p : GP A) (f : ℕ → GP A) (k : ℕ) :
    regularRep A p f k = p * f k := rfl

theorem regularRep_injective (A : Type) [Ring A] [Algebra ℂ A] :
    Function.Injective (regularRep A) := by
  intro p q hpq
  have h := congrArg (fun T : Module.End ℂ (ℕ → GP A) => T (fun _ => 1) 0) hpq
  simpa only [regularRep_apply, mul_one] using h

/-- Original matrices act by left multiplication on each sequence term. -/
noncomputable def matrixToEnd (n : ℕ) : Mat n →ₐ[ℂ] CoeffEnd n :=
  (regularRep (Mat n)).comp (coeff (Mat n))

theorem matrixToEnd_injective (n : ℕ) : Function.Injective (matrixToEnd n) :=
  (regularRep_injective (Mat n)).comp (coeff_injective (Mat n))

@[simp]
theorem matrixToEnd_apply (n : ℕ) (a : Mat n) (f : ℕ → GP (Mat n)) (k : ℕ) :
    matrixToEnd n a f k = coeff (Mat n) a * f k := rfl

theorem matrixGPToEndGP_injective (n : ℕ) :
    Function.Injective (gpMap (E := Mat n) (E' := CoeffEnd n) (matrixToEnd n)) := by
  let t : CoeffEnd n := regularRep (Mat n) (x (Mat n))
  have hRep : regularRep (Mat n) = gpLift (E := Mat n) (B := CoeffEnd n) (matrixToEnd n) t :=
    gpLift_unique _ _ _ (fun _ => rfl) rfl
  apply gpMap_injective_of_eval (E := Mat n) (E' := CoeffEnd n) (matrixToEnd n) t
  rw [← hRep]
  exact regularRep_injective (Mat n)

/-- Evaluate the indeterminate at zero and take the first diagonal entry. -/
noncomputable def regularFunctional (n : ℕ) : GP (Mat n) →ₗ[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ (0 : Fin (n + 1)) 0).comp
    (eval (0 : Mat n)).toLinearMap

@[simp]
theorem regularFunctional_one (n : ℕ) : regularFunctional n 1 = 1 := by
  change (eval (0 : Mat n) 1) 0 0 = 1
  rw [map_one, Matrix.one_apply_eq]

instance instNontrivialCoeffEnd (n : ℕ) : Nontrivial (CoeffEnd n) := by
  refine nontrivial_of_ne 1 0 ?_
  intro h
  have hvalue := congrArg
    (fun T : CoeffEnd n => regularFunctional n (T (fun _ => 1) 0)) h
  apply (one_ne_zero : (1 : ℂ) ≠ 0)
  simpa only [Module.End.one_apply, LinearMap.zero_apply, Pi.zero_apply,
    regularFunctional_one, map_zero] using hvalue

end MO83254

namespace MO83254

section PolynomialFactors

variable {E P : Type*} [Ring E] [Ring P]

/-- A constant plus one occurrence of the indeterminate, with nonzero coefficients on both sides. -/
def IsLinearFactor (coeff : E →+* P) (x f : P) : Prop :=
  ∃ a b c : E, b ≠ 0 ∧ c ≠ 0 ∧ f = coeff a + coeff b * x * coeff c

/-- Products of finitely many of the specified linear factors, in their stated order. -/
def linearProducts (coeff : E →+* P) (x : P) : Submonoid P where
  carrier := {p | ∃ factors : List P,
    (∀ f ∈ factors, IsLinearFactor coeff x f) ∧ factors.prod = p}
  one_mem' := ⟨[], by simp, rfl⟩
  mul_mem' := by
    rintro a b ⟨as, ha, rfl⟩ ⟨bs, hb, rfl⟩
    refine ⟨as ++ bs, ?_, List.prod_append⟩
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact ha f hf
    · exact hb f hf

private theorem linear_mem (coeff : E →+* P) (x : P) (a b c : E)
    (hb : b ≠ 0) (hc : c ≠ 0) :
    coeff a + coeff b * x * coeff c ∈ linearProducts coeff x := by
  refine ⟨[coeff a + coeff b * x * coeff c], ?_, by simp⟩
  intro f hf
  rcases List.mem_singleton.mp hf with rfl
  exact ⟨a, b, c, hb, hc, rfl⟩

end PolynomialFactors

section Corners

variable {E P : Type*} [Ring E] [Nontrivial E] [Ring P]
variable (coeff : E →+* P) (x : P) (u v : Fin 3 → E)
variable (same : ∀ i, v i * u i = 1)
variable (apart : ∀ i j, i ≠ j → v i * u j = 0)

include same in
private theorem u_ne_zero (i : Fin 3) : u i ≠ 0 := by
  intro h
  have hcheck := same i
  rw [h, mul_zero] at hcheck
  exact zero_ne_one hcheck

include same in
private theorem v_ne_zero (i : Fin 3) : v i ≠ 0 := by
  intro h
  have hcheck := same i
  rw [h, zero_mul] at hcheck
  exact zero_ne_one hcheck

private def corner (i j : Fin 3) (p : P) : P :=
  coeff (u i) * p * coeff (v j)

private abbrev transvection (i j : Fin 3) (p : P) : P :=
  1 + corner coeff u v i j p

include apart in
omit [Nontrivial E] in
private theorem corner_mul_of_ne (i j k l : Fin 3) (p q : P) (h : j ≠ k) :
    corner coeff u v i j p * corner coeff u v k l q = 0 := by
  have hzero : coeff (v j) * coeff (u k) = 0 := by
    rw [← map_mul, apart j k h, map_zero]
  calc
    _ = coeff (u i) * p * (coeff (v j) * coeff (u k)) * q * coeff (v l) := by
      simp only [corner, mul_assoc]
    _ = 0 := by simp [hzero]

include same in
omit [Nontrivial E] in
private theorem corner_mul_same (i j l : Fin 3) (p q : P) :
    corner coeff u v i j p * corner coeff u v j l q = corner coeff u v i l (p * q) := by
  have hone : coeff (v j) * coeff (u j) = 1 := by
    rw [← map_mul, same j, map_one]
  calc
    _ = coeff (u i) * p * (coeff (v j) * coeff (u j)) * q * coeff (v l) := by
      simp only [corner, mul_assoc]
    _ = _ := by simp [hone, corner, mul_assoc]

include apart in
omit [Nontrivial E] in
private theorem transvection_add (i j : Fin 3) (h : i ≠ j) (p q : P) :
    transvection coeff u v i j (p + q) =
      transvection coeff u v i j p * transvection coeff u v i j q := by
  have hz := corner_mul_of_ne coeff u v apart i j i j p q h.symm
  unfold transvection
  rw [show corner coeff u v i j (p + q) = corner coeff u v i j p +
      corner coeff u v i j q by simp [corner, mul_add, add_mul]]
  simp [add_mul, mul_add, hz, add_assoc]

private theorem commutator_identity (a b : P)
    (ha : a * a = 0) (hb : b * b = 0) (hba : b * a = 0) :
    (1 + a) * (1 + b) * (1 + -a) * (1 + -b) = 1 + a * b := by
  have hab_a : a * b * a = 0 := by rw [mul_assoc, hba, mul_zero]
  have hab_b : a * b * b = 0 := by rw [mul_assoc, hb, mul_zero]
  have h1 : (1 + a + b + a * b) * a = a := by
    simp [add_mul, ha, hba, hab_a]
  have h2 : (1 + b + a * b) * b = b := by
    simp [add_mul, hb, hab_b]
  calc
    _ = (1 + a + b + a * b) * (1 + -a) * (1 + -b) := by noncomm_ring
    _ = (1 + b + a * b) * (1 + -b) := by
      congr 1
      rw [mul_add, mul_one, mul_neg, h1]
      abel
    _ = 1 + a * b := by
      rw [mul_add, mul_one, mul_neg, h2]
      abel

include same apart in
omit [Nontrivial E] in
private theorem transvection_mul (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (p q : P) :
    transvection coeff u v i j (p * q) =
      transvection coeff u v i k p * transvection coeff u v k j q *
      transvection coeff u v i k (-p) * transvection coeff u v k j (-q) := by
  have ha := corner_mul_of_ne coeff u v apart i k i k p p hik.symm
  have hb := corner_mul_of_ne coeff u v apart k j k j q q hkj.symm
  have hba := corner_mul_of_ne coeff u v apart k j i k q p hij.symm
  have h := commutator_identity _ _ ha hb hba
  rw [corner_mul_same coeff u v same] at h
  have hneg (i j : Fin 3) (p : P) :
      corner coeff u v i j (-p) = -corner coeff u v i j p := by simp [corner]
  simpa only [transvection, hneg] using h.symm

include same in
private theorem transvection_x (i j : Fin 3) :
    transvection coeff u v i j x ∈ linearProducts coeff x := by
  simpa [transvection, corner] using linear_mem coeff x 1 (u i) (v j)
    (u_ne_zero u v same i) (v_ne_zero u v same j)

include same in
private theorem transvection_neg_x (i j : Fin 3) :
    transvection coeff u v i j (-x) ∈ linearProducts coeff x := by
  simpa [transvection, corner] using linear_mem coeff x 1 (-u i) (v j)
    (neg_ne_zero.mpr (u_ne_zero u v same i)) (v_ne_zero u v same j)

include same apart in
private theorem transvection_coeff (i j : Fin 3) (h : i ≠ j) (a : E) :
    transvection coeff u v i j (coeff a) ∈ linearProducts coeff x := by
  let c := 1 + u i * a * v j
  have hc : coeff c = transvection coeff u v i j (coeff a) := by
    simp [c, corner]
  have hp := linear_mem coeff x c (u i) (v j)
    (u_ne_zero u v same i) (v_ne_zero u v same j)
  have hneg := transvection_neg_x coeff x u v same i j
  have heq : coeff c + coeff (u i) * x * coeff (v j) =
      transvection coeff u v i j (coeff a + x) := by
    rw [hc]
    simp [corner, mul_add, add_mul, add_assoc]
  rw [heq] at hp
  have hprod := (linearProducts coeff x).mul_mem hp hneg
  rwa [← transvection_add coeff u v apart i j h, add_neg_cancel_right] at hprod

private def CanInsert (p : P) : Prop :=
  ∀ i j : Fin 3, i ≠ j →
    transvection coeff u v i j p ∈ linearProducts coeff x ∧
      transvection coeff u v i j (-p) ∈ linearProducts coeff x

include same apart in
private theorem canInsert_coeff (a : E) :
    CanInsert coeff x u v (coeff a) := by
  intro i j hij
  refine ⟨transvection_coeff coeff x u v same apart i j hij a, ?_⟩
  rw [← map_neg]
  exact transvection_coeff coeff x u v same apart i j hij (-a)

include same in
include same in
private theorem canInsert_x : CanInsert coeff x u v x := by
  intro i j _
  exact ⟨transvection_x coeff x u v same i j, transvection_neg_x coeff x u v same i j⟩

include apart in
omit [Nontrivial E] in
private theorem canInsert_add {p q : P} (hp : CanInsert coeff x u v p)
    (hq : CanInsert coeff x u v q) : CanInsert coeff x u v (p + q) := by
  intro i j hij
  rw [neg_add, transvection_add coeff u v apart i j hij p q,
    transvection_add coeff u v apart i j hij (-p) (-q)]
  exact ⟨mul_mem (hp i j hij).1 (hq i j hij).1, mul_mem (hp i j hij).2 (hq i j hij).2⟩

include same apart in
omit [Nontrivial E] in
private theorem canInsert_mul {p q : P} (hp : CanInsert coeff x u v p)
    (hq : CanInsert coeff x u v q) : CanInsert coeff x u v (p * q) := by
  intro i j hij
  have hexAll : ∀ a b : Fin 3, ∃ k : Fin 3, a ≠ k ∧ k ≠ b := by decide
  have hex := hexAll i j
  obtain ⟨k, hik, hkj⟩ := hex
  have hpi := hp i k hik
  have hqj := hq k j hkj
  rw [← neg_mul, transvection_mul coeff u v same apart i j k hij hik hkj p q,
    transvection_mul coeff u v same apart i j k hij hik hkj (-p) q, neg_neg]
  exact ⟨mul_mem (mul_mem (mul_mem hpi.1 hqj.1) hpi.2) hqj.2,
    mul_mem (mul_mem (mul_mem hpi.2 hqj.1) hpi.1) hqj.2⟩

include same apart in
private theorem retract_splits (i j : Fin 3) (hij : i ≠ j) (p : P)
    (hp : CanInsert coeff x u v p) :
    p ∈ linearProducts coeff x := by
  have hui := u_ne_zero u v same i
  have hvj := v_ne_zero u v same j
  have hine : (1 : E) ≠ 0 := one_ne_zero
  have hxneg := transvection_neg_x coeff x u v same i j
  have hvi : coeff (v i) ∈ linearProducts coeff x := by
    have hlin := linear_mem coeff x (v i) 1 (v j) hine hvj
    have hprod := mul_mem hlin hxneg
    have hcalc : (coeff (v i) + coeff 1 * x * coeff (v j)) *
        transvection coeff u v i j (-x) = coeff (v i) := by
      have hcancel : coeff (v i) * coeff (u i) = 1 := by
        rw [← map_mul, same i, map_one]
      have hlinEq : coeff (v i) * transvection coeff u v i j x =
          coeff (v i) + coeff 1 * x * coeff (v j) := by
        simp only [transvection, corner, mul_add, mul_one, ← mul_assoc, hcancel, map_one]
      calc
        _ = coeff (v i) * (transvection coeff u v i j x *
            transvection coeff u v i j (-x)) := by rw [← mul_assoc, hlinEq]
        _ = _ := by
          rw [← transvection_add coeff u v apart i j hij, add_neg_cancel]
          simp [transvection, corner]
    exact hcalc ▸ hprod
  have huj : coeff (u j) ∈ linearProducts coeff x := by
    have hlin := linear_mem coeff x (u j) (u i) 1 hui hine
    have hprod := mul_mem hxneg hlin
    have hcalc : transvection coeff u v i j (-x) *
        (coeff (u j) + coeff (u i) * x * coeff 1) = coeff (u j) := by
      have hcancel : coeff (v j) * coeff (u j) = 1 := by
        rw [← map_mul, same j, map_one]
      have hlinEq : transvection coeff u v i j x * coeff (u j) =
          coeff (u j) + coeff (u i) * x * coeff 1 := by
        simp only [transvection, corner, add_mul, one_mul, mul_assoc, hcancel, map_one, mul_one]
      calc
        _ = (transvection coeff u v i j (-x) *
            transvection coeff u v i j x) * coeff (u j) := by
          rw [mul_assoc (transvection coeff u v i j (-x))
            (transvection coeff u v i j x) (coeff (u j)), hlinEq]
        _ = _ := by
          rw [← transvection_add coeff u v apart i j hij, neg_add_cancel]
          simp [transvection, corner]
    exact hcalc ▸ hprod
  have heq : coeff (v i) * transvection coeff u v i j p * coeff (u j) = p := by
    have hleft : coeff (v i) * coeff (u i) = 1 := by rw [← map_mul, same i, map_one]
    have hright : coeff (v j) * coeff (u j) = 1 := by rw [← map_mul, same j, map_one]
    have hzero : coeff (v i) * coeff (u j) = 0 := by
      rw [← map_mul, apart i j hij, map_zero]
    have hcorner : coeff (v i) * corner coeff u v i j p * coeff (u j) = p := by
      calc
        _ = (coeff (v i) * coeff (u i)) * p * (coeff (v j) * coeff (u j)) := by
          simp only [corner, mul_assoc]
        _ = p := by simp [hleft, hright]
    simp only [transvection, mul_add, mul_one, add_mul, hzero, hcorner, zero_add]
  exact heq ▸ mul_mem (mul_mem hvi (hp i j hij).1) huj

include same apart in
theorem splits_of_induction
    (inductionOn : ∀ (Q : P → Prop),
      (∀ a : E, Q (coeff a)) → Q x →
      (∀ p q, Q p → Q q → Q (p + q)) →
      (∀ p q, Q p → Q q → Q (p * q)) → ∀ p, Q p)
    (p : P) : p ∈ linearProducts coeff x := by
  apply retract_splits coeff x u v same apart 0 1 (by decide)
  exact inductionOn (CanInsert coeff x u v) (canInsert_coeff coeff x u v same apart)
    (canInsert_x coeff x u v same) (fun _ _ => canInsert_add coeff x u v apart)
    (fun _ _ => canInsert_mul coeff x u v same apart) p

end Corners

end MO83254

namespace MO83254

/-- A word with one indeterminate and nonzero outer endomorphisms is not constant.
Evaluation at zero reads the constant term; a rank-one evaluation detects the word. -/
theorem linear_ne_constant {V : Type} [AddCommGroup V] [Module ℂ V]
    (a b c d : Module.End ℂ V) (hb : b ≠ 0) (hc : c ≠ 0) :
    coeff (Module.End ℂ V) a + coeff (Module.End ℂ V) b * x (Module.End ℂ V) *
      coeff (Module.End ℂ V) c ≠ coeff (Module.End ℂ V) d := by
  intro h
  have had : a = d := by
    simpa using congrArg (eval (0 : Module.End ℂ V)) h
  obtain ⟨w, hw⟩ : ∃ w, c w ≠ 0 := by
    by_contra! hz
    exact hc (LinearMap.ext fun w => by simpa using hz w)
  obtain ⟨u, hu⟩ : ∃ u, b u ≠ 0 := by
    by_contra! hz
    exact hb (LinearMap.ext fun u => by simpa using hz u)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  let t : Module.End ℂ V := LinearMap.smulRight φ u
  have ht : a + b * t * c = d := by simpa using congrArg (eval t) h
  have hzero : b * t * c = 0 :=
    add_left_cancel (ht.trans (had.symm.trans (add_zero a).symm))
  have htest := congrArg (fun f : Module.End ℂ V => f w) hzero
  exact hu (by simpa [t, Module.End.mul_apply, LinearMap.smulRight_apply, hφ] using htest)

end MO83254

open MO83254

theorem OMA.solution : type_of% @OMA.S_mo_83254.main := by
  intro n
  refine ⟨matrixToEnd n, matrixToEnd_injective n, matrixGPToEndGP_injective n, ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      exact Subring.mem_center_iff.mpr fun b => (central_of_commute a ha b).symm.eq
    · intro ha
      obtain ⟨z, rfl⟩ :=
        (MO83254Endomorphism.center_iff_scalar (GP (Mat n)) (1 : GP (Mat n))
          (regularFunctional n) (regularFunctional_one n) a).mp ha
      rw [(coeff (CoeffEnd n)).commutes z]
      exact Algebra.commutes z _
  · intro f
    let W := GP (Mat n)
    have h := splits_of_induction (coeff (CoeffEnd n)).toRingHom (x (CoeffEnd n))
      (MO83254Endomorphism.u W) (MO83254Endomorphism.v W)
      (MO83254Endomorphism.v_mul_u_self W)
      (fun _ _ hij => MO83254Endomorphism.v_mul_u_ne W hij)
      (gp_induction (E := CoeffEnd n)) f
    obtain ⟨fs, hs, heq⟩ := h
    refine ⟨fs, heq, ?_⟩
    intro g hg
    obtain ⟨a, b, c, hb, hc, rfl⟩ := hs g hg
    exact ⟨a, b, c, hb, hc, rfl, fun d => linear_ne_constant a b c d hb hc⟩
