import OMAStatements.S_mo_62460
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.FieldTheory.IsAlgClosed.Classification

namespace OMA.P_mo_62460

open Matrix OMA.S_mo_62460
open scoped Matrix

local instance instMatrixLieRing {n : ℕ} {R : Type} [CommRing R] :
    LieRing (Matrix (Fin n) (Fin n) R) :=
  LieRing.ofAssociativeRing

local instance instMatrixLieAlgebra {n : ℕ} {R : Type} [CommRing R] :
    LieAlgebra R (Matrix (Fin n) (Fin n) R) :=
  LieAlgebra.ofAssociativeAlgebra

/-! ### Part 1: Algebraic `ℚ`-subgroups of `GL_n`, dual-number Lie algebras, and `exp` -/

noncomputable def mapGL {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']
    (f : R →+* R') (g : GeneralLinearGroup (Fin n) R) :
    GeneralLinearGroup (Fin n) R' :=
  Units.map (RingHom.mapMatrix f).toMonoidHom g

lemma mapGL_val {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']
    (f : R →+* R') (g : GeneralLinearGroup (Fin n) R) :
    (mapGL f g).1 = g.1.map f := rfl

lemma mapGL_inv {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']
    (f : R →+* R') (g : GeneralLinearGroup (Fin n) R) :
    (mapGL f g).inv = g.inv.map f := rfl

lemma evalGL_mapGL {n : ℕ} {R R' : Type} [CommRing R] [Algebra ℚ R]
    [CommRing R'] [Algebra ℚ R'] (f : R →ₐ[ℚ] R')
    (g : GeneralLinearGroup (Fin n) R) (P : MvPolynomial (GLVar n) ℚ) :
    evalGL (mapGL f.toRingHom g) P = f (evalGL g P) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    simp only [evalGL, evalGLCoord, MvPolynomial.eval₂_C]
    exact (f.commutes q).symm
  | add P Q ihP ihQ =>
    simp only [evalGL, evalGLCoord, MvPolynomial.eval₂_add, map_add] at ihP ihQ ⊢
    rw [ihP, ihQ]
  | mul_X P v ih =>
    simp only [evalGL, evalGLCoord, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      map_mul] at ih ⊢
    rw [ih]
    congr 1
    cases v with
    | none =>
      change (g.inv.map f.toRingHom).det = f g.inv.det
      exact (RingHom.map_det f.toRingHom g.inv).symm
    | some ij => rfl

lemma mem_glZeroLocus_mapGL {n : ℕ} {R R' : Type} [CommRing R] [Algebra ℚ R]
    [CommRing R'] [Algebra ℚ R'] (f : R →ₐ[ℚ] R')
    {S : Set (MvPolynomial (GLVar n) ℚ)} {g : GeneralLinearGroup (Fin n) R}
    (hg : g ∈ glZeroLocus R S) :
    mapGL f.toRingHom g ∈ glZeroLocus R' S := by
  intro P hP
  rw [evalGL_mapGL, hg P hP, map_zero]

lemma mem_glZeroLocus_of_mapGL_injective {n : ℕ} {R R' : Type}
    [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R']
    (f : R →ₐ[ℚ] R') (hf : Function.Injective f)
    {S : Set (MvPolynomial (GLVar n) ℚ)} {g : GeneralLinearGroup (Fin n) R}
    (hg : mapGL f.toRingHom g ∈ glZeroLocus R' S) :
    g ∈ glZeroLocus R S := by
  intro P hP
  apply hf
  rw [map_zero, ← evalGL_mapGL]
  exact hg P hP

def mtDefSet (A : AbelianVarietyOverNumberField) :
    Set (MvPolynomial (GLVar (2 * A.g)) ℚ) :=
  {P | ∃ S, ContainsDeligneTorus A S ∧ P ∈ S}

lemma glZeroLocus_mtDefSet (A : AbelianVarietyOverNumberField)
    (R : Type) [CommRing R] [Algebra ℚ R] :
    glZeroLocus R (mtDefSet A) = mumfordTatePts A R := by
  ext g
  constructor
  · intro hg S hS P hP
    exact hg P ⟨S, hS, hP⟩
  · rintro hg P ⟨S, hS, hP⟩
    exact hg S hS P hP

lemma containsDeligneTorus_mtDefSet (A : AbelianVarietyOverNumberField) :
    ContainsDeligneTorus A (mtDefSet A) := by
  constructor
  · intro R _ _
    refine ⟨?_, ?_, ?_⟩
    · rintro P ⟨S, hS, hP⟩
      exact (hS.1 R).1 P hP
    · rintro g₁ hg₁ g₂ hg₂ P ⟨S, hS, hP⟩
      exact (hS.1 R).2.1 g₁ (fun Q hQ => hg₁ Q ⟨S, hS, hQ⟩)
        g₂ (fun Q hQ => hg₂ Q ⟨S, hS, hQ⟩) P hP
    · rintro g hg P ⟨S, hS, hP⟩
      exact (hS.1 R).2.2 g (fun Q hQ => hg Q ⟨S, hS, hQ⟩) P hP
  · rintro z g hz hgz P ⟨S, hS, hP⟩
    exact hS.2 z g hz hgz P hP

def mtDerDefSet (A : AbelianVarietyOverNumberField) :
    Set (MvPolynomial (GLVar (2 * A.g)) ℚ) :=
  {P | ∃ S, ContainsMTCommutators A S ∧ P ∈ S}

lemma glZeroLocus_mtDerDefSet (A : AbelianVarietyOverNumberField)
    (R : Type) [CommRing R] [Algebra ℚ R] :
    glZeroLocus R (mtDerDefSet A) = mumfordTateDerivedPts A R := by
  ext g
  constructor
  · intro hg S hS P hP
    exact hg P ⟨S, hS, hP⟩
  · rintro hg P ⟨S, hS, hP⟩
    exact hg S hS P hP

lemma containsMTCommutators_mtDerDefSet (A : AbelianVarietyOverNumberField) :
    ContainsMTCommutators A (mtDerDefSet A) := by
  constructor
  · intro R _ _
    refine ⟨?_, ?_, ?_⟩
    · rintro P ⟨S, hS, hP⟩
      exact (hS.1 R).1 P hP
    · rintro g₁ hg₁ g₂ hg₂ P ⟨S, hS, hP⟩
      exact (hS.1 R).2.1 g₁ (fun Q hQ => hg₁ Q ⟨S, hS, hQ⟩)
        g₂ (fun Q hQ => hg₂ Q ⟨S, hS, hQ⟩) P hP
    · rintro g hg P ⟨S, hS, hP⟩
      exact (hS.1 R).2.2 g (fun Q hQ => hg Q ⟨S, hS, hQ⟩) P hP
  · rintro a ha b hb P ⟨S, hS, hP⟩
    exact hS.2 a ha b hb P hP

/-- Elementary ring of dual numbers `R[ε]/(ε²)` with `rfl`-clean `ℚ`-algebra structure. -/
structure DualR (R : Type) where
  fst : R
  snd : R

lemma DualR.ext {R : Type} {a b : DualR R} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance instDualRCommRing (R : Type) [CommRing R] : CommRing (DualR R) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  mul a b := ⟨a.fst * b.fst, a.fst * b.snd + a.snd * b.fst⟩
  nsmul k a := ⟨k • a.fst, k • a.snd⟩
  zsmul k a := ⟨k • a.fst, k • a.snd⟩
  natCast k := ⟨k, 0⟩
  intCast k := ⟨k, 0⟩
  add_assoc _ _ _ := DualR.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := DualR.ext (zero_add _) (zero_add _)
  add_zero _ := DualR.ext (add_zero _) (add_zero _)
  add_comm _ _ := DualR.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := DualR.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := DualR.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := DualR.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := DualR.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := DualR.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := DualR.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := DualR.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  natCast_zero := DualR.ext Nat.cast_zero rfl
  natCast_succ _ := DualR.ext (Nat.cast_succ _) (add_zero _).symm
  intCast_ofNat _ := DualR.ext (Int.cast_natCast _) rfl
  intCast_negSucc _ := DualR.ext (Int.cast_negSucc _) neg_zero.symm
  mul_assoc a b c := DualR.ext (mul_assoc _ _ _)
    (show a.fst * b.fst * c.snd + (a.fst * b.snd + a.snd * b.fst) * c.fst =
      a.fst * (b.fst * c.snd + b.snd * c.fst) + a.snd * (b.fst * c.fst) by ring)
  one_mul a := DualR.ext (one_mul _) (show 1 * a.snd + 0 * a.fst = a.snd by ring)
  mul_one a := DualR.ext (mul_one _) (show a.fst * 0 + a.snd * 1 = a.snd by ring)
  zero_mul a := DualR.ext (zero_mul _) (show 0 * a.snd + 0 * a.fst = 0 by ring)
  mul_zero a := DualR.ext (mul_zero _) (show a.fst * 0 + a.snd * 0 = 0 by ring)
  left_distrib a b c := DualR.ext (mul_add _ _ _)
    (show a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
      a.fst * b.snd + a.snd * b.fst + (a.fst * c.snd + a.snd * c.fst) by ring)
  right_distrib a b c := DualR.ext (add_mul _ _ _)
    (show (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
      a.fst * c.snd + a.snd * c.fst + (b.fst * c.snd + b.snd * c.fst) by ring)
  mul_comm a b := DualR.ext (mul_comm _ _)
    (show a.fst * b.snd + a.snd * b.fst = b.fst * a.snd + b.snd * a.fst by ring)

lemma DualR.add_def {R : Type} [CommRing R] (a b : DualR R) :
    a + b = ⟨a.fst + b.fst, a.snd + b.snd⟩ := rfl

lemma DualR.mul_def {R : Type} [CommRing R] (a b : DualR R) :
    a * b = ⟨a.fst * b.fst, a.fst * b.snd + a.snd * b.fst⟩ := rfl

lemma DualR.zero_def {R : Type} [CommRing R] : (0 : DualR R) = ⟨0, 0⟩ := rfl

def DualR.inlHom (R : Type) [CommRing R] : R →+* DualR R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := DualR.ext rfl (show (0 : R) = a * 0 + 0 * b by ring)
  map_zero' := rfl
  map_add' _ _ := DualR.ext rfl (zero_add 0).symm

def DualR.fstHom (R : Type) [CommRing R] : DualR R →+* R where
  toFun z := z.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma DualR.fst_sum {ι R : Type} [CommRing R] (s : Finset ι) (f : ι → DualR R) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (DualR.fstHom R) f s

lemma DualR.snd_sum {ι R : Type} [CommRing R] (s : Finset ι) (f : ι → DualR R) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

noncomputable instance instDualRAlgebraRat (R : Type) [CommRing R] [Algebra ℚ R] :
    Algebra ℚ (DualR R) :=
  ((DualR.inlHom R).comp (algebraMap ℚ R)).toAlgebra

def DualR.inlAlg (R : Type) [CommRing R] [Algebra ℚ R] : R →ₐ[ℚ] DualR R where
  toRingHom := DualR.inlHom R
  commutes' _ := rfl

def dualMat {n : ℕ} {R : Type} [CommRing R] (M X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) (DualR R) :=
  fun i j => ⟨M i j, X i j⟩

lemma dualMat_mul {n : ℕ} {R : Type} [CommRing R]
    (M₁ X₁ M₂ X₂ : Matrix (Fin n) (Fin n) R) :
    dualMat M₁ X₁ * dualMat M₂ X₂ = dualMat (M₁ * M₂) (M₁ * X₂ + X₁ * M₂) := by
  ext i j; apply DualR.ext
  · simp [dualMat, Matrix.mul_apply, DualR.fst_sum]; rfl
  · simp only [dualMat, Matrix.mul_apply, Matrix.add_apply, DualR.snd_sum,
      ← Finset.sum_add_distrib]; rfl

lemma dualMat_one {n : ℕ} {R : Type} [CommRing R] :
    dualMat (1 : Matrix (Fin n) (Fin n) R) 0 = 1 := by
  ext i j; apply DualR.ext <;> (by_cases h : i = j <;> simp [dualMat, Matrix.one_apply, h] <;> rfl)

def onePlusEps {n : ℕ} {R : Type} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) : GeneralLinearGroup (Fin n) (DualR R) where
  val := dualMat 1 X
  inv := dualMat 1 (-X)
  val_inv := by rw [dualMat_mul]; simp [dualMat_one]
  inv_val := by rw [dualMat_mul]; simp [dualMat_one]

lemma det_dualMat_one {n : ℕ} {R : Type} [CommRing R]
    (X : Matrix (Fin n) (Fin n) R) :
    (dualMat 1 X).det = ⟨1, X.trace⟩ := by
  apply DualR.ext
  · have h1 : (DualR.fstHom R).mapMatrix (dualMat 1 X) = 1 := by ext i j; rfl
    have hd := RingHom.map_det (DualR.fstHom R) (dualMat 1 X)
    rw [h1, Matrix.det_one] at hd; exact hd
  · rw [Matrix.det_apply, DualR.snd_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ • ∏ i : Fin n, dualMat 1 X (σ i) i).snd =
          if σ = 1 then X.trace else 0 := by
      intro σ
      by_cases hσ : σ = 1
      · subst hσ
        rw [if_pos rfl, Equiv.Perm.sign_one]
        have hprod : ∀ s : Finset (Fin n),
            (∏ i ∈ s, dualMat 1 X i i) = ⟨1, ∑ i ∈ s, X i i⟩ := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => rfl
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
            have hda : dualMat 1 X a a = ⟨1, X a a⟩ := by simp [dualMat]
            rw [hda]; refine DualR.ext (one_mul 1) ?_
            change (1 : R) * (∑ i ∈ s, X i i) + X a a * 1 = X a a + ∑ i ∈ s, X i i; ring
        have hp1 : (∏ i : Fin n, dualMat 1 X ((1 : Equiv.Perm (Fin n)) i) i) =
            ⟨1, X.trace⟩ := hprod Finset.univ
        rw [hp1]; change ((1 : ℤ) • X.trace) = X.trace; exact one_zsmul _
      · rw [if_neg hσ]
        have hex : ∃ i : Fin n, σ i ≠ i := by
          by_contra hall
          exact hσ (Equiv.ext fun i => Classical.not_not.mp fun h => hall ⟨i, h⟩)
        rcases hex with ⟨i₀, hi₀⟩
        have hi₁ : σ (σ i₀) ≠ σ i₀ := fun h2 => hi₀ (σ.injective h2)
        have hzero : ∏ i : Fin n, dualMat 1 X (σ i) i = 0 := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase (Finset.univ.erase i₀) _
              (Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ (σ i₀)⟩), ← mul_assoc]
          have hmul : dualMat 1 X (σ i₀) i₀ * dualMat 1 X (σ (σ i₀)) (σ i₀) = 0 := by
            simp only [dualMat, Matrix.one_apply, if_neg hi₀, if_neg hi₁, DualR.mul_def,
              DualR.zero_def, zero_mul, mul_zero, add_zero]
          rw [hmul, zero_mul]
        rw [hzero, smul_zero]; rfl
    simp [hterm]

noncomputable def glDiffCoeff {n : ℕ} (P : MvPolynomial (GLVar n) ℚ)
    (i j : Fin n) : ℚ :=
  evalGL (1 : GeneralLinearGroup (Fin n) ℚ) (MvPolynomial.pderiv (some (i, j)) P) -
    if i = j then evalGL (1 : GeneralLinearGroup (Fin n) ℚ) (MvPolynomial.pderiv none P) else 0

lemma evalGLCoord_dual {n : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
    (M X : Matrix (Fin n) (Fin n) R) (d₀ d₁ : R)
    (P : MvPolynomial (GLVar n) ℚ) :
    evalGLCoord (R := DualR R) (dualMat M X) ⟨d₀, d₁⟩ P =
      ⟨evalGLCoord M d₀ P,
        ∑ i, ∑ j, X i j * evalGLCoord M d₀ (MvPolynomial.pderiv (some (i, j)) P) +
          d₁ * evalGLCoord M d₀ (MvPolynomial.pderiv none P)⟩ := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    simp only [evalGLCoord, MvPolynomial.eval₂_C, MvPolynomial.pderiv_C,
      MvPolynomial.eval₂_zero, mul_zero, Finset.sum_const_zero, add_zero]; rfl
  | add P Q ihP ihQ =>
    simp only [evalGLCoord, MvPolynomial.eval₂_add, map_add] at ihP ihQ ⊢
    rw [ihP, ihQ]; refine DualR.ext rfl ?_
    change _ + _ = _; simp only [mul_add, Finset.sum_add_distrib]; ring
  | mul_X P v ih =>
    have hmul : ∀ Q v, evalGLCoord (R := R) M d₀ (Q * MvPolynomial.X v) =
        evalGLCoord M d₀ Q * Option.casesOn v d₀ (fun ij => M ij.1 ij.2) := fun Q v => by
      simp [evalGLCoord, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    have hadd : ∀ Q₁ Q₂, evalGLCoord (R := R) M d₀ (Q₁ + Q₂) =
        evalGLCoord M d₀ Q₁ + evalGLCoord M d₀ Q₂ := fun Q₁ Q₂ => by
      simp [evalGLCoord, MvPolynomial.eval₂_add]
    have hpv : ∀ (w : GLVar n),
        evalGLCoord M d₀ (MvPolynomial.pderiv w (P * MvPolynomial.X v)) =
          evalGLCoord M d₀ P * (if v = w then 1 else 0) +
          Option.casesOn v d₀ (fun ij => M ij.1 ij.2) *
            evalGLCoord M d₀ (MvPolynomial.pderiv w P) := by
      intro w
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hadd]
      simp only [evalGLCoord, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases h : v = w <;> simp [h, MvPolynomial.eval₂_one, MvPolynomial.eval₂_zero]
    have hlhs : evalGLCoord (R := DualR R) (dualMat M X) ⟨d₀, d₁⟩ (P * MvPolynomial.X v) =
        evalGLCoord (R := DualR R) (dualMat M X) ⟨d₀, d₁⟩ P *
          Option.casesOn v ⟨d₀, d₁⟩ (fun ij => ⟨M ij.1 ij.2, X ij.1 ij.2⟩) := by
      simp [evalGLCoord, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, dualMat]
    rw [hlhs, ih]; simp_rw [hpv, hmul]
    cases v with
    | none =>
      refine DualR.ext rfl ?_
      change evalGLCoord M d₀ P * d₁ + _ * d₀ = _
      simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_add, mul_one, mul_add, add_mul,
        Finset.sum_mul]
      have hc : ∑ i : Fin n, ∑ j : Fin n,
          X i j * evalGLCoord M d₀ (MvPolynomial.pderiv (some (i, j)) P) * d₀ =
          ∑ i : Fin n, ∑ j : Fin n,
            X i j * (d₀ * evalGLCoord M d₀ (MvPolynomial.pderiv (some (i, j)) P)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hc]; ring
    | some kl =>
      rcases kl with ⟨k, l⟩
      refine DualR.ext rfl ?_
      change evalGLCoord M d₀ P * X k l + _ * M k l = _
      simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_add, mul_add, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul]
      have hsum : ∑ i : Fin n, ∑ j : Fin n,
          X i j * (evalGLCoord M d₀ P *
            if (some (k, l) : GLVar n) = some (i, j) then (1 : R) else 0) =
          evalGLCoord M d₀ P * X k l := by
        rw [Finset.sum_eq_single k
          (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi])
          (fun h => absurd (Finset.mem_univ k) h),
          Finset.sum_eq_single l (fun j _ hj => by simp [Ne.symm hj])
          (fun h => absurd (Finset.mem_univ l) h)]
        simp [mul_comm]
      have hc : ∑ i : Fin n, ∑ j : Fin n,
          X i j * evalGLCoord M d₀ (MvPolynomial.pderiv (some (i, j)) P) * M k l =
          ∑ i : Fin n, ∑ j : Fin n,
            X i j * (M k l * evalGLCoord M d₀ (MvPolynomial.pderiv (some (i, j)) P)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, hc]; ring

lemma evalGL_onePlusEps_eq {n : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
    (X : Matrix (Fin n) (Fin n) R) (P : MvPolynomial (GLVar n) ℚ) :
    evalGL (onePlusEps X) P =
      ⟨evalGL (1 : GeneralLinearGroup (Fin n) R) P,
        ∑ i, ∑ j, algebraMap ℚ R (glDiffCoeff P i j) * X i j⟩ := by
  have h1det : (1 : GeneralLinearGroup (Fin n) R).inv.det = 1 := Matrix.det_one
  have hmap : ∀ Q : MvPolynomial (GLVar n) ℚ,
      evalGLCoord (1 : Matrix (Fin n) (Fin n) R) 1 Q =
        algebraMap ℚ R (evalGL (1 : GeneralLinearGroup (Fin n) ℚ) Q) := by
    intro Q
    have h := evalGL_mapGL (Algebra.ofId ℚ R) (1 : GeneralLinearGroup (Fin n) ℚ) Q
    have hm1 : mapGL (Algebra.ofId ℚ R).toRingHom (1 : GeneralLinearGroup (Fin n) ℚ) = 1 :=
      map_one _
    rw [hm1] at h; unfold evalGL at h; rwa [h1det] at h
  unfold evalGL
  rw [show (onePlusEps X).inv.det = ⟨1, (-X).trace⟩ from det_dualMat_one (-X),
    show (onePlusEps X).1 = dualMat 1 X from rfl, evalGLCoord_dual, h1det]
  refine DualR.ext rfl ?_
  dsimp only
  simp_rw [hmap, glDiffCoeff, map_sub, sub_mul, Finset.sum_sub_distrib, Matrix.trace_neg,
    Matrix.trace, Matrix.diag]
  rw [neg_mul, ← sub_eq_add_neg, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
      (fun hi => absurd (Finset.mem_univ i) hi)]
    simp [mul_comm]

lemma evalGL_onePlusEps_snd {n : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
    (X : Matrix (Fin n) (Fin n) R) (P : MvPolynomial (GLVar n) ℚ) :
    (evalGL (onePlusEps X) P).snd =
      ∑ i, ∑ j, algebraMap ℚ R (glDiffCoeff P i j) * X i j := by
  rw [evalGL_onePlusEps_eq]

lemma evalGL_onePlusEps_fst {n : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
    (X : Matrix (Fin n) (Fin n) R) (P : MvPolynomial (GLVar n) ℚ) :
    (evalGL (onePlusEps X) P).fst = evalGL (1 : GeneralLinearGroup (Fin n) R) P := by
  rw [evalGL_onePlusEps_eq]

lemma mem_glZeroLocus_onePlusEps_iff {n : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
    {S : Set (MvPolynomial (GLVar n) ℚ)} (hS : IsRatAlgSubgroup n S)
    (X : Matrix (Fin n) (Fin n) R) :
    onePlusEps X ∈ glZeroLocus (DualR R) S ↔
      ∀ P ∈ S, ∑ i, ∑ j, algebraMap ℚ R (glDiffCoeff P i j) * X i j = 0 := by
  constructor
  · intro hX P hP; rw [← evalGL_onePlusEps_snd, hX P hP]; rfl
  · intro hX P hP
    apply DualR.ext
    · rw [evalGL_onePlusEps_fst]; exact (hS R).1 P hP
    · rw [evalGL_onePlusEps_snd]; exact hX P hP

def algGrpLie {n : ℕ} {S : Set (MvPolynomial (GLVar n) ℚ)} (hS : IsRatAlgSubgroup n S)
    (R : Type) [CommRing R] [Algebra ℚ R] :
    LieSubalgebra R (Matrix (Fin n) (Fin n) R) where
  carrier := {X | ∀ P ∈ S, ∑ i, ∑ j, algebraMap ℚ R (glDiffCoeff P i j) * X i j = 0}
  zero_mem' := by intro P _; simp
  add_mem' := by
    intro X Y hX hY P hP
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, hX P hP, hY P hP, add_zero]
  smul_mem' := by
    intro c X hX P hP
    have : ∑ i, ∑ j, algebraMap ℚ R (glDiffCoeff P i j) * (c • X) i j =
        c * ∑ i, ∑ j, algebraMap ℚ R (glDiffCoeff P i j) * X i j := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, hX P hP, mul_zero]
  lie_mem' := by
    intro X Y hX hY
    let R₂ := DualR (DualR R)
    let mk2 : R → R → R → R → R₂ := fun a b c d => ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have mk2_mul : ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R,
        mk2 a₁ b₁ c₁ d₁ * mk2 a₂ b₂ c₂ d₂ =
          mk2 (a₁ * a₂) (a₁ * b₂ + b₁ * a₂) (a₁ * c₂ + c₁ * a₂)
            (a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂) := fun a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ =>
      DualR.ext (DualR.ext rfl rfl) (DualR.ext rfl
        (show (a₁ * d₂ + b₁ * c₂) + (c₁ * b₂ + d₁ * a₂) =
          a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂ by ring))
    let f₁ : DualR R →ₐ[ℚ] R₂ :=
      { toFun := fun z => mk2 z.fst z.snd 0 0
        map_one' := rfl
        map_mul' := fun _ _ => by
          rw [mk2_mul]; refine DualR.ext (DualR.ext rfl rfl) (DualR.ext ?_ ?_) <;>
            (change (0 : R) = _; ring)
        map_zero' := rfl
        map_add' := fun _ _ => DualR.ext (DualR.ext rfl rfl)
          (DualR.ext (add_zero 0).symm (add_zero 0).symm)
        commutes' := fun _ => rfl }
    let f₂ : DualR R →ₐ[ℚ] R₂ :=
      { toFun := fun z => mk2 z.fst 0 z.snd 0
        map_one' := rfl
        map_mul' := fun _ _ => by
          rw [mk2_mul]; refine DualR.ext (DualR.ext rfl ?_) (DualR.ext rfl ?_) <;>
            (change (0 : R) = _; ring)
        map_zero' := rfl
        map_add' := fun _ _ => DualR.ext (DualR.ext rfl (add_zero 0).symm)
          (DualR.ext rfl (add_zero 0).symm)
        commutes' := fun _ => rfl }
    let f₁₂ : DualR R →ₐ[ℚ] R₂ :=
      { toFun := fun z => mk2 z.fst 0 0 z.snd
        map_one' := rfl
        map_mul' := fun a b => by
          rw [mk2_mul]; refine DualR.ext (DualR.ext rfl (show (0 : R) = _ by ring))
            (DualR.ext (show (0 : R) = _ by ring)
              (show a.fst * b.snd + a.snd * b.fst =
                a.fst * b.snd + 0 * 0 + 0 * 0 + a.snd * b.fst by ring))
        map_zero' := rfl
        map_add' := fun _ _ => DualR.ext (DualR.ext rfl (add_zero 0).symm)
          (DualR.ext (add_zero 0).symm rfl)
        commutes' := fun _ => rfl }
    have hg₁ : mapGL f₁.toRingHom (onePlusEps X) ∈ glZeroLocus R₂ S :=
      mem_glZeroLocus_mapGL f₁ ((mem_glZeroLocus_onePlusEps_iff hS X).mpr hX)
    have hg₂ : mapGL f₂.toRingHom (onePlusEps Y) ∈ glZeroLocus R₂ S :=
      mem_glZeroLocus_mapGL f₂ ((mem_glZeroLocus_onePlusEps_iff hS Y).mpr hY)
    have hcomm : mapGL f₁.toRingHom (onePlusEps X) * mapGL f₂.toRingHom (onePlusEps Y) *
        (mapGL f₁.toRingHom (onePlusEps X))⁻¹ * (mapGL f₂.toRingHom (onePlusEps Y))⁻¹ ∈
        glZeroLocus R₂ S := by
      have H := hS R₂
      exact H.2.1 _ (H.2.1 _ (H.2.1 _ hg₁ _ hg₂) _ (H.2.2 _ hg₁)) _ (H.2.2 _ hg₂)
    let mat2 (A B C D : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R₂ :=
      Matrix.of fun i j => mk2 (A i j) (B i j) (C i j) (D i j)
    have hmat_eq : ∀ (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin n) (Fin n) R),
        mat2 A₁ B₁ C₁ D₁ * mat2 A₂ B₂ C₂ D₂ =
        mat2 (A₁ * A₂) (A₁ * B₂ + B₁ * A₂) (A₁ * C₂ + C₁ * A₂)
          (A₁ * D₂ + B₁ * C₂ + C₁ * B₂ + D₁ * A₂) := by
      intro A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂
      ext i j
      have hsum : (mat2 A₁ B₁ C₁ D₁ * mat2 A₂ B₂ C₂ D₂) i j =
          ∑ k, mk2 (A₁ i k * A₂ k j) (A₁ i k * B₂ k j + B₁ i k * A₂ k j)
            (A₁ i k * C₂ k j + C₁ i k * A₂ k j)
            (A₁ i k * D₂ k j + B₁ i k * C₂ k j + C₁ i k * B₂ k j + D₁ i k * A₂ k j) := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => mk2_mul ..
      rw [hsum]
      refine DualR.ext (DualR.ext ?_ ?_) (DualR.ext ?_ ?_)
      · rw [DualR.fst_sum, DualR.fst_sum]; rfl
      · rw [DualR.fst_sum, DualR.snd_sum]; simp only [mk2, Finset.sum_add_distrib]; rfl
      · rw [DualR.snd_sum, DualR.fst_sum]; simp only [mk2, Finset.sum_add_distrib]; rfl
      · rw [DualR.snd_sum, DualR.snd_sum]; simp only [mk2, Finset.sum_add_distrib]; rfl
    have heq : mapGL f₁.toRingHom (onePlusEps X) * mapGL f₂.toRingHom (onePlusEps Y) *
        (mapGL f₁.toRingHom (onePlusEps X))⁻¹ * (mapGL f₂.toRingHom (onePlusEps Y))⁻¹ =
        mapGL f₁₂.toRingHom (onePlusEps ⁅X, Y⁆) := by
      apply Units.ext
      have hm1 : ∀ Z : Matrix (Fin n) (Fin n) R,
          (dualMat 1 Z).map f₁.toRingHom = mat2 1 Z 0 0 := fun _ => rfl
      have hm2 : ∀ Z : Matrix (Fin n) (Fin n) R,
          (dualMat 1 Z).map f₂.toRingHom = mat2 1 0 Z 0 := fun _ => rfl
      have hm12 : ∀ Z : Matrix (Fin n) (Fin n) R,
          (dualMat 1 Z).map f₁₂.toRingHom = mat2 1 0 0 Z := fun _ => rfl
      change (dualMat 1 X).map f₁.toRingHom * (dualMat 1 Y).map f₂.toRingHom *
        (dualMat 1 (-X)).map f₁.toRingHom * (dualMat 1 (-Y)).map f₂.toRingHom =
        (dualMat 1 (X * Y - Y * X)).map f₁₂.toRingHom
      rw [hm1, hm2, hm1, hm2, hm12, hmat_eq, hmat_eq, hmat_eq]
      congr 1 <;> noncomm_ring
    rw [heq] at hcomm
    have hf12 : Function.Injective f₁₂ := fun _ _ hab =>
      DualR.ext (congrArg (fun w : R₂ => w.fst.fst) hab) (congrArg (fun w : R₂ => w.snd.snd) hab)
    exact (mem_glZeroLocus_onePlusEps_iff hS ⁅X, Y⁆).mp
      (mem_glZeroLocus_of_mapGL_injective f₁₂ hf12 hcomm)

lemma algGrpLie_conj {n : ℕ} {S : Set (MvPolynomial (GLVar n) ℚ)}
    (hS : IsRatAlgSubgroup n S) {R : Type} [CommRing R] [Algebra ℚ R]
    {g : GeneralLinearGroup (Fin n) R} (hg : g ∈ glZeroLocus R S)
    {X : Matrix (Fin n) (Fin n) R} (hX : X ∈ algGrpLie hS R) :
    g.inv * X * g.1 ∈ algGrpLie hS R := by
  have hgD : mapGL (DualR.inlAlg R).toRingHom g ∈ glZeroLocus (DualR R) S :=
    mem_glZeroLocus_mapGL (DualR.inlAlg R) hg
  have hXD : onePlusEps X ∈ glZeroLocus (DualR R) S :=
    (mem_glZeroLocus_onePlusEps_iff hS X).mpr hX
  have H := hS (DualR R)
  have hprod : (mapGL (DualR.inlAlg R).toRingHom g)⁻¹ * onePlusEps X *
      mapGL (DualR.inlAlg R).toRingHom g ∈ glZeroLocus (DualR R) S :=
    H.2.1 _ (H.2.1 _ (H.2.2 _ hgD) _ hXD) _ hgD
  have heq : (mapGL (DualR.inlAlg R).toRingHom g)⁻¹ * onePlusEps X *
      mapGL (DualR.inlAlg R).toRingHom g = onePlusEps (g.inv * X * g.1) := by
    apply Units.ext
    change dualMat g.inv 0 * dualMat 1 X * dualMat g.1 0 = dualMat 1 (g.inv * X * g.1)
    rw [dualMat_mul, dualMat_mul]; simp
  rw [heq] at hprod
  exact (mem_glZeroLocus_onePlusEps_iff hS _).mp hprod

lemma algGrpLie_map {n : ℕ} {S : Set (MvPolynomial (GLVar n) ℚ)}
    (hS : IsRatAlgSubgroup n S) {R R' : Type} [CommRing R] [Algebra ℚ R]
    [CommRing R'] [Algebra ℚ R'] (f : R →ₐ[ℚ] R')
    {X : Matrix (Fin n) (Fin n) R} (hX : X ∈ algGrpLie hS R) :
    X.map f.toRingHom ∈ algGrpLie hS R' := by
  intro P hP
  have := congrArg f (hX P hP)
  simp only [map_zero, map_sum, map_mul, AlgHom.commutes] at this
  exact this

/-- A `ℚ`-defined subspace of `R^I` is spanned over `R` by `ℚ`-elements. -/
lemma algGrpLie_eq_span_rat {n : ℕ} {S : Set (MvPolynomial (GLVar n) ℚ)}
    (hS : IsRatAlgSubgroup n S) (R : Type) [Field R] [Algebra ℚ R]
    (X : Matrix (Fin n) (Fin n) R) (hX : X ∈ algGrpLie hS R) :
    X ∈ Submodule.span R
      ((fun Y : Matrix (Fin n) (Fin n) ℚ => Y.map (algebraMap ℚ R)) ''
        (algGrpLie hS ℚ : Set (Matrix (Fin n) (Fin n) ℚ))) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ R
  let s : Finset _ := (Finset.univ.biUnion fun i : Fin n =>
    Finset.univ.biUnion fun j : Fin n => (b.repr (X i j)).support)
  let Y : _ → Matrix (Fin n) (Fin n) ℚ := fun α i j => b.repr (X i j) α
  have hY : ∀ α, Y α ∈ algGrpLie hS ℚ := by
    intro α P hP
    have h0 := congrArg (fun r => b.repr r α) (hX P hP)
    simp only [map_zero, Finsupp.zero_apply, map_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : algebraMap ℚ R (glDiffCoeff P i j) * X i j = glDiffCoeff P i j • X i j :=
      (Algebra.smul_def _ _).symm
    rw [h1, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; rfl
  have hXeq : X = ∑ α ∈ s, b α • (Y α).map (algebraMap ℚ R) := by
    ext i j
    have hsum : ∑ α ∈ (b.repr (X i j)).support, b.repr (X i j) α • b α = X i j := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr (X i j)
    have hsub : (b.repr (X i j)).support ⊆ s := fun α hα =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hα⟩⟩
    have hsum' : ∑ α ∈ s, b.repr (X i j) α • b α = X i j :=
      (Finset.sum_subset hsub (fun α _ hα => by
        rw [Finsupp.notMem_support_iff.mp hα, zero_smul])).symm.trans hsum
    rw [← hsum', Matrix.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    change b.repr (X i j) α • b α = b α * algebraMap ℚ R (b.repr (X i j) α)
    rw [Algebra.smul_def, mul_comm]
  rw [hXeq]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨Y α, hY α, rfl⟩)

lemma algGrpLie_complex_iff_re_im {n : ℕ} {S : Set (MvPolynomial (GLVar n) ℚ)}
    (hS : IsRatAlgSubgroup n S) (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ algGrpLie hS ℂ ↔
      (fun i j => (X i j).re) ∈ algGrpLie hS ℝ ∧
      (fun i j => (X i j).im) ∈ algGrpLie hS ℝ := by
  have hcast : ∀ q : ℚ, (algebraMap ℚ ℂ q) = ((algebraMap ℚ ℝ q : ℝ) : ℂ) := fun _ => rfl
  constructor
  · intro hX
    refine ⟨fun P hP => ?_, fun P hP => ?_⟩
    · have h := congrArg Complex.re (hX P hP)
      simpa [hcast, Complex.mul_re] using h
    · have h := congrArg Complex.im (hX P hP)
      simpa [hcast, Complex.mul_im] using h
  · rintro ⟨hre, him⟩ P hP
    apply Complex.ext
    · simpa [hcast, Complex.mul_re] using hre P hP
    · simpa [hcast, Complex.mul_im] using him P hP

/-- Exponential `exp(X)` as an element of `GL_n(ℂ)`. -/
noncomputable def expGL {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    GeneralLinearGroup (Fin n) ℂ where
  val := NormedSpace.exp X
  inv := NormedSpace.exp (-X)
  val_inv := by
    rw [← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    rw [← Matrix.exp_add_of_commute (-X) X (Commute.refl X).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]

lemma hasDerivAt_det_matrix {n : ℕ} (f : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (f' : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (hf : ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t)
    (h0 : f t = 1) :
    HasDerivAt (fun s => (f s).det) f'.trace t := by
  simp_rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun s => Equiv.Perm.sign σ • ∏ i : Fin n, f s (σ i) i)
        (if σ = 1 then f'.trace else 0) t := by
    intro σ
    have hprod : HasDerivAt (fun s => ∏ i : Fin n, f s (σ i) i)
        (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, f t (σ j) j) * f' (σ i) i) t := by
      simpa [Finset.prod_fn, smul_eq_mul] using
        (HasDerivAt.finsetProd (u := Finset.univ) fun i _ => hf (σ i) i)
    have hsmul : HasDerivAt (fun s => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, f s (σ i) i)
        ((Equiv.Perm.sign σ : ℂ) *
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, f t (σ j) j) * f' (σ i) i) t :=
      hprod.const_mul _
    have hceq : (fun s => Equiv.Perm.sign σ • ∏ i : Fin n, f s (σ i) i) =
        (fun s => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, f s (σ i) i) := by
      ext s; exact zsmul_eq_mul _ _
    rw [hceq]
    have hsm := hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
    have hval : ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, f t (σ j) j) * f' (σ i) i =
        if σ = 1 then f'.trace else 0 := by
      rw [h0]
      by_cases hσ : σ = 1
      · subst hσ; simp [Matrix.trace, Matrix.diag, Matrix.one_apply]
      · rw [if_neg hσ]; apply mul_eq_zero_of_right
        refine Finset.sum_eq_zero fun i _ => ?_
        have hex : ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
          by_contra hall; apply hσ; ext k
          have hall' : ∀ j ∈ Finset.univ.erase i, σ j = j := fun j hj =>
            Classical.not_not.mp fun h => hall ⟨j, hj, h⟩
          by_cases hk : k = i
          · subst hk; by_contra hki
            have hki' : σ k ≠ k := fun h => hki (congrArg Fin.val h)
            exact hki' (σ.injective (hall' (σ k) (Finset.mem_erase.mpr ⟨hki', Finset.mem_univ _⟩)))
          · exact congrArg Fin.val (hall' k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))
        rcases hex with ⟨j, hj, hσj⟩
        exact mul_eq_zero_of_left (Finset.prod_eq_zero hj (by simp [hσj])) _
    rwa [hval] at hsm
  have hsum := HasDerivAt.sum (u := Finset.univ) fun σ _ => hterm σ
  simpa [Finset.sum_fn] using hsum

lemma hasDerivAt_exp_entry {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (i j : Fin n) :
    HasDerivAt (fun s => NormedSpace.exp (s • X) i j)
      ((NormedSpace.exp (t • X) * X) i j) t := by
  let : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) X t
  let projL : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact projL.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma det_exp_complex {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (NormedSpace.exp X).det = Complex.exp X.trace := by
  let φ : ℂ → ℂ := fun t => (NormedSpace.exp (t • X)).det * Complex.exp (-(t * X.trace))
  have hderiv : ∀ t : ℂ, HasDerivAt φ 0 t := by
    intro t
    have hdet0 : HasDerivAt (fun u : ℂ => (NormedSpace.exp (u • X)).det) X.trace 0 := by
      refine hasDerivAt_det_matrix (fun u => NormedSpace.exp (u • X)) X 0
        (fun i j => ?_) (by simp)
      simpa using hasDerivAt_exp_entry X 0 i j
    have hshift : HasDerivAt (fun s : ℂ => (NormedSpace.exp ((s - t) • X)).det) X.trace t := by
      have hsub : HasDerivAt (fun s : ℂ => s - t) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t
      have hc := HasDerivAt.comp (h := fun s : ℂ => s - t)
        (h₂ := fun u : ℂ => (NormedSpace.exp (u • X)).det) t (by simpa using hdet0) hsub
      simpa only [Function.comp_def, mul_one] using hc
    have hdet : HasDerivAt (fun s : ℂ => (NormedSpace.exp (s • X)).det)
        ((NormedSpace.exp (t • X)).det * X.trace) t := by
      have heq : (fun s : ℂ => (NormedSpace.exp (s • X)).det) =
          (fun s : ℂ => (NormedSpace.exp (t • X)).det *
            (NormedSpace.exp ((s - t) • X)).det) := by
        ext s
        rw [← Matrix.det_mul, ← Matrix.exp_add_of_commute _ _
          ((Commute.refl X).smul_left t |>.smul_right (s - t)), ← add_smul, add_sub_cancel]
      rw [heq]
      exact hshift.const_mul _
    have hexp : HasDerivAt (fun s : ℂ => Complex.exp (-(s * X.trace)))
        (Complex.exp (-(t * X.trace)) * (-X.trace)) t := by
      have hlin : HasDerivAt (fun s : ℂ => -(s * X.trace)) (-(1 * X.trace)) t :=
        ((hasDerivAt_id t).mul_const X.trace).neg
      simpa using hlin.cexp
    have hmul := hdet.mul hexp
    have h0' : (NormedSpace.exp (t • X)).det * X.trace * Complex.exp (-(t * X.trace)) +
        (NormedSpace.exp (t • X)).det * (Complex.exp (-(t * X.trace)) * -X.trace) = 0 := by ring
    rwa [h0'] at hmul
  have hconst : φ 1 = φ 0 :=
    is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
      (fun t => (hderiv t).deriv) 1 0
  have hφ0 : φ 0 = 1 := by simp [φ]
  rw [hφ0] at hconst
  simp only [φ, one_smul, one_mul] at hconst
  calc
    (NormedSpace.exp X).det
      = (NormedSpace.exp X).det * Complex.exp (-X.trace) * Complex.exp X.trace := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp X.trace := by rw [hconst, one_mul]

/-- Evaluation of a complex polynomial in `ℂ[GL_n]` at `(M, dInv)`. -/
noncomputable def evalGLCoordC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (dInv : ℂ)
    (P : MvPolynomial (GLVar n) ℂ) : ℂ :=
  MvPolynomial.eval (fun v => Option.casesOn v dInv (fun ij => M ij.1 ij.2)) P

/-- Left-invariant derivation on `ℂ[GL_n]` associated to `X ∈ M_n(ℂ)`. -/
noncomputable def glLeftDeriv {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Derivation ℂ (MvPolynomial (GLVar n) ℂ) (MvPolynomial (GLVar n) ℂ) :=
  MvPolynomial.mkDerivation ℂ fun v =>
    Option.casesOn v (-(MvPolynomial.C X.trace * MvPolynomial.X none))
      (fun ij => ∑ k : Fin n, MvPolynomial.X (some (ij.1, k)) * MvPolynomial.C (X k ij.2))

lemma evalGLCoord_alg_dual_right {n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (g : GeneralLinearGroup (Fin n) R) (X : Matrix (Fin n) (Fin n) ℂ)
    (P : MvPolynomial (GLVar n) ℂ) :
    MvPolynomial.eval₂ ((DualR.inlHom R).comp (algebraMap ℂ R))
      (fun v : GLVar n => Option.casesOn v
        (⟨g.inv.det, -g.inv.det * algebraMap ℂ R X.trace⟩ : DualR R)
        (fun ij => ⟨g.1 ij.1 ij.2,
          (g.1 * X.map (algebraMap ℂ R)) ij.1 ij.2⟩)) P =
      ⟨MvPolynomial.eval₂ (algebraMap ℂ R)
          (fun v => Option.casesOn v g.inv.det (fun ij => g.1 ij.1 ij.2)) P,
        MvPolynomial.eval₂ (algebraMap ℂ R)
          (fun v => Option.casesOn v g.inv.det (fun ij => g.1 ij.1 ij.2))
          (glLeftDeriv X P)⟩ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : glLeftDeriv X (MvPolynomial.C c) = 0 := by
      change glLeftDeriv X (algebraMap ℂ _ c) = 0; exact Derivation.map_algebraMap _ c
    rw [h0, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_zero]; rfl
  | add P Q ihP ihQ =>
    rw [MvPolynomial.eval₂_add, ihP, ihQ, map_add,
      MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]; rfl
  | mul_X P v ih =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ih, Derivation.leibniz]
    simp only [smul_eq_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_X]
    cases v with
    | none =>
      refine DualR.ext rfl ?_
      change _ * (-g.inv.det * _) + _ * g.inv.det = _
      simp only [glLeftDeriv, MvPolynomial.mkDerivation_X,
        MvPolynomial.eval₂_neg, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_X]; ring
    | some ij =>
      refine DualR.ext rfl ?_
      change _ * (g.1 * X.map (algebraMap ℂ R)) ij.1 ij.2 + _ * g.1 ij.1 ij.2 = _
      simp only [glLeftDeriv, MvPolynomial.mkDerivation_X,
        MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_C, Matrix.mul_apply, Matrix.map_apply]; ring

lemma hasDerivAt_evalGLCoordC_exp {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (P : MvPolynomial (GLVar n) ℂ) (t : ℂ) :
    HasDerivAt
      (fun s => evalGLCoordC (NormedSpace.exp (s • X)) (Complex.exp (-(s * X.trace))) P)
      (evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace)))
        (glLeftDeriv X P)) t := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace)))
        (glLeftDeriv X (MvPolynomial.C c)) = 0 := by
      change MvPolynomial.eval _ ((glLeftDeriv X) (algebraMap ℂ _ c)) = 0
      rw [Derivation.map_algebraMap, map_zero]
    rw [h0]
    simpa [evalGLCoordC] using hasDerivAt_const t c
  | add P Q ihP ihQ =>
    have h := ihP.add ihQ
    have hfn : (fun s => evalGLCoordC (NormedSpace.exp (s • X)) (Complex.exp (-(s * X.trace))) P +
        evalGLCoordC (NormedSpace.exp (s • X)) (Complex.exp (-(s * X.trace))) Q) =
        (fun s => evalGLCoordC (NormedSpace.exp (s • X))
          (Complex.exp (-(s * X.trace))) (P + Q)) := by
      ext s; simp [evalGLCoordC]
    have hpt : evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace)))
          (glLeftDeriv X P) +
        evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace)))
          (glLeftDeriv X Q) =
        evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace)))
          (glLeftDeriv X (P + Q)) := by
      simp [evalGLCoordC]
    exact hpt ▸ hfn ▸ h
  | mul_X P v ih =>
    have hv : HasDerivAt
        (fun s => Option.casesOn v (Complex.exp (-(s * X.trace)))
          (fun ij => NormedSpace.exp (s • X) ij.1 ij.2))
        (evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace)))
          (glLeftDeriv X (MvPolynomial.X v))) t := by
      cases v with
      | none =>
        have hlin : HasDerivAt (fun s : ℂ => -(s * X.trace)) (-(1 * X.trace)) t :=
          ((hasDerivAt_id t).mul_const X.trace).neg
        have hc := hlin.cexp
        have heq : Complex.exp (-(t * X.trace)) * -(1 * X.trace) =
            evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace)))
              (glLeftDeriv X (MvPolynomial.X none)) := by
          simp [evalGLCoordC, glLeftDeriv, MvPolynomial.mkDerivation_X]; ring
        rwa [heq] at hc
      | some ij =>
        have hc := hasDerivAt_exp_entry X t ij.1 ij.2
        have heq : (NormedSpace.exp (t • X) * X) ij.1 ij.2 =
            evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace)))
              (glLeftDeriv X (MvPolynomial.X (some ij))) := by
          simp [evalGLCoordC, glLeftDeriv, MvPolynomial.mkDerivation_X, Matrix.mul_apply]
        rwa [heq] at hc
    have hm := ih.mul hv
    have hfn : (fun s => evalGLCoordC (NormedSpace.exp (s • X)) (Complex.exp (-(s * X.trace))) P *
        Option.casesOn v (Complex.exp (-(s * X.trace)))
          (fun ij => NormedSpace.exp (s • X) ij.1 ij.2)) =
        (fun s => evalGLCoordC (NormedSpace.exp (s • X))
          (Complex.exp (-(s * X.trace))) (P * MvPolynomial.X v)) := by
      ext s; simp [evalGLCoordC]
    have hpt : evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace)))
          (glLeftDeriv X P) *
          Option.casesOn v (Complex.exp (-(t * X.trace)))
            (fun ij => NormedSpace.exp (t • X) ij.1 ij.2) +
        evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace))) P *
          evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace)))
            (glLeftDeriv X (MvPolynomial.X v)) =
        evalGLCoordC (NormedSpace.exp (t • X)) (Complex.exp (-(t * X.trace)))
          (glLeftDeriv X (P * MvPolynomial.X v)) := by
      simp only [evalGLCoordC, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        MvPolynomial.eval_X]
      ring
    exact hpt ▸ hfn ▸ hm

lemma expGL_mem_glZeroLocus {n : ℕ} {S : Set (MvPolynomial (GLVar n) ℚ)}
    (hS : IsRatAlgSubgroup n S) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ algGrpLie hS ℂ) :
    expGL X ∈ glZeroLocus ℂ S := by
  let J : Set (MvPolynomial (GLVar n) ℂ) :=
    {Q | ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra ℚ R] [IsScalarTower ℚ ℂ R]
      (g : GeneralLinearGroup (Fin n) R), g ∈ glZeroLocus R S →
      MvPolynomial.eval₂ (algebraMap ℂ R)
        (fun v => Option.casesOn v g.inv.det (fun ij => g.1 ij.1 ij.2)) Q = 0}
  have hJ_deriv : ∀ Q ∈ J, glLeftDeriv X Q ∈ J := by
    intro Q hQ R _ _ _ _ g hg
    let inlR : R →ₐ[ℚ] DualR R := DualR.inlAlg R
    let cToR : ℂ →ₐ[ℚ] R := IsScalarTower.toAlgHom ℚ ℂ R
    have hgD : mapGL inlR.toRingHom g ∈ glZeroLocus (DualR R) S :=
      mem_glZeroLocus_mapGL inlR hg
    have hXR : X.map (algebraMap ℂ R) ∈ algGrpLie hS R := algGrpLie_map hS cToR hX
    have hXD : onePlusEps (X.map (algebraMap ℂ R)) ∈ glZeroLocus (DualR R) S :=
      (mem_glZeroLocus_onePlusEps_iff hS _).mpr hXR
    have hprod : mapGL inlR.toRingHom g * onePlusEps (X.map (algebraMap ℂ R)) ∈
        glZeroLocus (DualR R) S :=
      (hS (DualR R)).2.1 _ hgD _ hXD
    let algCD : Algebra ℂ (DualR R) :=
      ((DualR.inlHom R).comp (algebraMap ℂ R)).toAlgebra
    have htower : @IsScalarTower ℚ ℂ (DualR R) _ algCD.toSMul _ :=
      @IsScalarTower.of_algebraMap_eq ℚ ℂ (DualR R) _ _ _ _ algCD _ fun q => by
        change DualR.inlHom R (algebraMap ℚ R q) =
          DualR.inlHom R (algebraMap ℂ R (algebraMap ℚ ℂ q))
        rw [← IsScalarTower.algebraMap_apply ℚ ℂ R]
    have h0 := @hQ (DualR R) _ algCD _ htower _ hprod
    have hval : (mapGL inlR.toRingHom g * onePlusEps (X.map (algebraMap ℂ R))).1 =
        dualMat g.1 (g.1 * X.map (algebraMap ℂ R)) := by
      change dualMat g.1 0 * dualMat 1 (X.map (algebraMap ℂ R)) = _
      rw [dualMat_mul]; simp
    have hdet : (mapGL inlR.toRingHom g * onePlusEps (X.map (algebraMap ℂ R))).inv.det =
        ⟨g.inv.det, -g.inv.det * algebraMap ℂ R X.trace⟩ := by
      change (dualMat 1 (-X.map (algebraMap ℂ R)) * g.inv.map inlR.toRingHom).det = _
      rw [Matrix.det_mul, det_dualMat_one,
        show (g.inv.map inlR.toRingHom).det = ⟨g.inv.det, 0⟩ from
          (RingHom.map_det inlR.toRingHom g.inv).symm]
      have htr : (-X.map (algebraMap ℂ R)).trace = -algebraMap ℂ R X.trace := by
        simp [Matrix.trace, Matrix.diag, map_sum]
      rw [htr]; refine DualR.ext (one_mul _) ?_; change (1 : R) * 0 + _ * _ = _; ring
    have h0' : (MvPolynomial.eval₂ ((DualR.inlHom R).comp (algebraMap ℂ R))
        (fun v : GLVar n => Option.casesOn v
          (mapGL inlR.toRingHom g * onePlusEps (X.map (algebraMap ℂ R))).inv.det
          (fun ij => (mapGL inlR.toRingHom g *
            onePlusEps (X.map (algebraMap ℂ R))).1 ij.1 ij.2)) Q).snd = 0 :=
      congrArg DualR.snd h0
    have hfun : (fun v : GLVar n => Option.casesOn (motive := fun _ => DualR R) v
        (mapGL inlR.toRingHom g * onePlusEps (X.map (algebraMap ℂ R))).inv.det
        (fun ij => (mapGL inlR.toRingHom g *
          onePlusEps (X.map (algebraMap ℂ R))).1 ij.1 ij.2)) =
        (fun v : GLVar n => Option.casesOn (motive := fun _ => DualR R) v
          ⟨g.inv.det, -g.inv.det * algebraMap ℂ R X.trace⟩
          (fun ij => ⟨g.1 ij.1 ij.2, (g.1 * X.map (algebraMap ℂ R)) ij.1 ij.2⟩)) := by
      ext v; cases v with
      | none => exact hdet
      | some ij => rw [hval]; rfl
    change (MvPolynomial.eval₂ ((DualR.inlHom R).comp (algebraMap ℂ R)) _ Q).snd = 0 at h0'
    rw [hfun, evalGLCoord_alg_dual_right] at h0'
    exact h0'
  have hJ_iter : ∀ m : ℕ, ∀ Q ∈ J, (glLeftDeriv X)^[m] Q ∈ J := by
    intro m
    induction m with
    | zero => intro Q hQ; exact hQ
    | succ m ih => intro Q hQ; rw [Function.iterate_succ']; exact hJ_deriv _ (ih Q hQ)
  intro P hP
  let PC : MvPolynomial (GLVar n) ℂ := MvPolynomial.map (algebraMap ℚ ℂ) P
  have hPC : PC ∈ J := by
    intro R _ _ _ _ g hg
    simp only [PC, MvPolynomial.eval₂_map, ← IsScalarTower.algebraMap_eq ℚ ℂ R]
    exact hg P hP
  let f : MvPolynomial (GLVar n) ℂ → ℂ → ℂ := fun Q s =>
    evalGLCoordC (NormedSpace.exp (s • X)) (Complex.exp (-(s * X.trace))) Q
  have hdiff : ∀ Q, Differentiable ℂ (f Q) :=
    fun Q s => (hasDerivAt_evalGLCoordC_exp X Q s).differentiableAt
  have hana : AnalyticOnNhd ℂ (f PC) Set.univ :=
    fun s _ => (hdiff PC).analyticAt s
  have hzero0 : ∀ m : ℕ, f ((glLeftDeriv X)^[m] PC) 0 = 0 := by
    intro m
    have hm := hJ_iter m PC hPC ℂ (1 : GeneralLinearGroup (Fin n) ℂ) ((hS ℂ).1)
    have h0s : NormedSpace.exp ((0 : ℂ) • X) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
    have h0e : Complex.exp (-((0 : ℂ) * X.trace)) = 1 := by
      rw [zero_mul, neg_zero, Complex.exp_zero]
    change evalGLCoordC (NormedSpace.exp ((0 : ℂ) • X)) (Complex.exp (-((0 : ℂ) * X.trace))) _ = 0
    rw [h0s, h0e]
    have h1d : (1 : GeneralLinearGroup (Fin n) ℂ).inv.det = 1 :=
      Matrix.det_one
    rw [h1d] at hm
    unfold evalGLCoordC
    rw [← MvPolynomial.eval₂_id]
    exact hm
  have hiter : ∀ (m : ℕ) (Q : MvPolynomial (GLVar n) ℂ),
      iteratedDeriv m (f Q) = f ((glLeftDeriv X)^[m] Q) := by
    intro m
    induction m with
    | zero => intro Q; rfl
    | succ m ih =>
      intro Q
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      ext s
      exact (hasDerivAt_evalGLCoordC_exp X ((glLeftDeriv X)^[m] Q) s).deriv
  have hev : f PC =ᶠ[nhds (0 : ℂ)] 0 := by
    rcases (hana 0 (Set.mem_univ 0)) with ⟨p, r, hp⟩
    have hpa : HasFPowerSeriesAt (f PC) p 0 := ⟨r, hp⟩
    change ∀ᶠ z in nhds (0 : ℂ), f PC z = 0
    rw [hpa.locally_zero_iff]
    ext m
    have hcoeff : (m.factorial : ℂ) * p.coeff m = iteratedDeriv m (f PC) 0 := by
      have hf1 : iteratedFDeriv ℂ m (f PC) 0 (fun _ => (1 : ℂ)) =
          m.factorial • p m (fun _ => (1 : ℂ)) := (hp.factorial_smul (1 : ℂ) m).symm
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
        nsmul_eq_mul] at hf1
      exact hf1.symm
    rw [hiter m PC, hzero0 m] at hcoeff
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    exact (mul_eq_zero.mp hcoeff).resolve_left hfac
  have hall : Set.EqOn (f PC) 0 Set.univ :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hev
  have h1 : f PC 1 = 0 := hall (Set.mem_univ 1)
  have hdet_inv : (expGL X).inv.det = Complex.exp (-X.trace) := by
    change (NormedSpace.exp (-X)).det = Complex.exp (-X.trace)
    rw [det_exp_complex, Matrix.trace_neg]
  unfold evalGL evalGLCoord
  rw [hdet_inv]
  change evalGLCoordC (NormedSpace.exp ((1 : ℂ) • X))
    (Complex.exp (-((1 : ℂ) * X.trace))) PC = 0 at h1
  rw [one_smul, one_mul] at h1
  unfold evalGLCoordC at h1
  rw [MvPolynomial.eval_map] at h1
  exact h1

/-! ### Mumford-Tate Lie algebra, derived Lie algebra, and Riemann reductivity -/

def mtLie (A : AbelianVarietyOverNumberField) (R : Type) [CommRing R] [Algebra ℚ R] :
    LieSubalgebra R (Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R) :=
  algGrpLie (containsDeligneTorus_mtDefSet A).1 R

def mtDerLie (A : AbelianVarietyOverNumberField) (R : Type) [CommRing R] [Algebra ℚ R] :
    LieSubalgebra R (Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R) :=
  algGrpLie (containsMTCommutators_mtDerDefSet A).1 R

lemma hasDerivAt_evalGL_curve {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [Algebra ℚ 𝕜]
    (γ : 𝕜 → GeneralLinearGroup (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin n) 𝕜)
    (hγ0 : γ 0 = 1)
    (hγ' : ∀ i j, HasDerivAt (fun s => (γ s).1 i j) (X i j) 0)
    (hγinv' : ∀ i j, HasDerivAt (fun s => (γ s).inv i j) (-X i j) 0)
    (P : MvPolynomial (GLVar n) ℚ) :
    HasDerivAt (fun s => evalGL (γ s) P)
      (∑ i, ∑ j, algebraMap ℚ 𝕜 (glDiffCoeff P i j) * X i j) 0 := by
  have hdet' : HasDerivAt (fun s => (γ s).inv.det) (-X).trace 0 := by
    simp_rw [Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        HasDerivAt (fun s => Equiv.Perm.sign σ • ∏ i : Fin n, (γ s).inv (σ i) i)
          (if σ = 1 then (-X).trace else 0) 0 := by
      intro σ
      have hprod : HasDerivAt (fun s => ∏ i : Fin n, (γ s).inv (σ i) i)
          (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (γ 0).inv (σ j) j) * (-X) (σ i) i) 0 := by
        simpa [Finset.prod_fn, smul_eq_mul] using
          (HasDerivAt.finsetProd (u := Finset.univ) fun i _ => hγinv' (σ i) i)
      have hceq : (fun s => Equiv.Perm.sign σ • ∏ i : Fin n, (γ s).inv (σ i) i) =
          (fun s => ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin n, (γ s).inv (σ i) i) := by
        ext s; exact zsmul_eq_mul _ _
      rw [hceq]
      have hsm := hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : 𝕜)
      have hval : ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, (γ 0).inv (σ j) j) * (-X) (σ i) i =
          if σ = 1 then (-X).trace else 0 := by
        rw [hγ0]
        by_cases hσ : σ = 1
        · subst hσ; simp [Matrix.trace, Matrix.diag]
        · rw [if_neg hσ]; apply mul_eq_zero_of_right
          refine Finset.sum_eq_zero fun i _ => ?_
          have hex : ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
            by_contra hall; apply hσ; ext k
            have hall' : ∀ j ∈ Finset.univ.erase i, σ j = j := fun j hj =>
              Classical.not_not.mp fun h => hall ⟨j, hj, h⟩
            by_cases hk : k = i
            · subst hk; by_contra hki
              have hki' : σ k ≠ k := fun h => hki (congrArg Fin.val h)
              exact hki' (σ.injective
                (hall' (σ k) (Finset.mem_erase.mpr ⟨hki', Finset.mem_univ _⟩)))
            · exact congrArg Fin.val (hall' k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))
          rcases hex with ⟨j, hj, hσj⟩
          exact mul_eq_zero_of_left (Finset.prod_eq_zero hj (by simp [hσj])) _
      rwa [hval] at hsm
    have hsum := HasDerivAt.sum (u := Finset.univ) fun σ _ => hterm σ
    simpa [Finset.sum_fn] using hsum
  have hcoord : ∀ Q : MvPolynomial (GLVar n) ℚ,
      HasDerivAt (fun s => evalGL (γ s) Q)
        (∑ i, ∑ j, algebraMap ℚ 𝕜 (glDiffCoeff Q i j) * X i j) 0 := by
    intro Q
    rw [← evalGL_onePlusEps_snd]
    induction Q using MvPolynomial.induction_on with
    | C q =>
      have hs : (evalGL (onePlusEps X) (MvPolynomial.C q)).snd = 0 := by
        rw [evalGL_onePlusEps_snd]
        simp [glDiffCoeff, evalGL, evalGLCoord, MvPolynomial.eval₂_zero]
      rw [hs]
      simpa [evalGL, evalGLCoord] using hasDerivAt_const (0 : 𝕜) (algebraMap ℚ 𝕜 q)
    | add Q₁ Q₂ ih₁ ih₂ =>
      have ha := ih₁.add ih₂
      have hfn : (fun s : 𝕜 => evalGL (γ s) Q₁ + evalGL (γ s) Q₂) =
          (fun s => evalGL (γ s) (Q₁ + Q₂)) := by
        ext s; simp [evalGL, evalGLCoord, MvPolynomial.eval₂_add]
      have hpt : (evalGL (onePlusEps X) Q₁).snd + (evalGL (onePlusEps X) Q₂).snd =
          (evalGL (onePlusEps X) (Q₁ + Q₂)).snd := by
        change (evalGL (onePlusEps X) Q₁ + evalGL (onePlusEps X) Q₂).snd = _
        simp [evalGL, evalGLCoord, MvPolynomial.eval₂_add]
      exact hpt ▸ hfn ▸ ha
    | mul_X Q v ih =>
      have hv : HasDerivAt
          (fun s : 𝕜 => Option.casesOn (motive := fun _ => 𝕜) v
            (γ s).inv.det (fun ij => (γ s).1 ij.1 ij.2))
          ((Option.casesOn (motive := fun _ => DualR 𝕜) v (onePlusEps X).inv.det
            (fun ij => (onePlusEps X).1 ij.1 ij.2)).snd) (0 : 𝕜) := by
        cases v with
        | none =>
          have hd : ((onePlusEps X).inv.det).snd = (-X).trace := by
            change (dualMat 1 (-X)).det.snd = (-X).trace; rw [det_dualMat_one]
          rw [hd]; exact hdet'
        | some ij => exact hγ' ij.1 ij.2
      have hfstQ : evalGL (γ 0) Q = (evalGL (onePlusEps X) Q).fst := by
        rw [hγ0, evalGL_onePlusEps_fst]
      have hfstv : Option.casesOn (motive := fun _ => 𝕜) v (γ 0).inv.det
            (fun ij => (γ 0).1 ij.1 ij.2) =
          (Option.casesOn (motive := fun _ => DualR 𝕜) v (onePlusEps X).inv.det
            (fun ij => (onePlusEps X).1 ij.1 ij.2)).fst := by
        rw [hγ0]
        cases v with
        | none =>
          change (1 : Matrix (Fin n) (Fin n) 𝕜).det = (dualMat 1 (-X)).det.fst
          rw [Matrix.det_one, det_dualMat_one]
        | some ij => rfl
      have hmul := ih.mul hv
      have hpt : (evalGL (onePlusEps X) Q).snd *
            Option.casesOn (motive := fun _ => 𝕜) v (γ 0).inv.det (fun ij => (γ 0).1 ij.1 ij.2) +
          evalGL (γ 0) Q *
            (Option.casesOn (motive := fun _ => DualR 𝕜) v (onePlusEps X).inv.det
              (fun ij => (onePlusEps X).1 ij.1 ij.2)).snd =
          (evalGL (onePlusEps X) (Q * MvPolynomial.X v)).snd := by
        rw [hfstQ, hfstv]
        have hmul_ev : evalGL (onePlusEps X) (Q * MvPolynomial.X v) =
            evalGL (onePlusEps X) Q * evalGL (onePlusEps X) (MvPolynomial.X v) :=
          MvPolynomial.eval₂_mul _ _
        rw [hmul_ev]
        cases v with
        | none =>
          have hx : evalGL (onePlusEps X) (MvPolynomial.X (none : GLVar n)) =
              (onePlusEps X).inv.det := MvPolynomial.eval₂_X _ _ none
          rw [hx]; change _ = (evalGL (onePlusEps X) Q).fst * _ +
            (evalGL (onePlusEps X) Q).snd * _; ring
        | some ij =>
          have hx : evalGL (onePlusEps X) (MvPolynomial.X (some ij : GLVar n)) =
              (onePlusEps X).1 ij.1 ij.2 := MvPolynomial.eval₂_X _ _ (some ij)
          rw [hx]; change _ = (evalGL (onePlusEps X) Q).fst * _ +
            (evalGL (onePlusEps X) Q).snd * _; ring
      have hfn : (fun s : 𝕜 => evalGL (γ s) Q *
          Option.casesOn v (γ s).inv.det (fun ij => (γ s).1 ij.1 ij.2)) =
          (fun s => evalGL (γ s) (Q * MvPolynomial.X v)) := by
        ext s; simp [evalGL, evalGLCoord, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      exact hpt ▸ hfn ▸ hmul
  exact hcoord P

lemma lie_mem_mtDerLie (A : AbelianVarietyOverNumberField)
    {X Y : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ}
    (hX : X ∈ mtLie A ℂ) (hY : Y ∈ mtLie A ℂ) :
    ⁅X, Y⁆ ∈ mtDerLie A ℂ := by
  have hcomm_mem : ∀ u v : ℂ,
      expGL (u • X) * expGL (v • Y) * (expGL (u • X))⁻¹ * (expGL (v • Y))⁻¹ ∈
        glZeroLocus ℂ (mtDerDefSet A) := by
    intro u v
    have hu : expGL (u • X) ∈ mumfordTatePts A ℂ := by
      rw [← glZeroLocus_mtDefSet]
      exact expGL_mem_glZeroLocus (containsDeligneTorus_mtDefSet A).1
        ((mtLie A ℂ).smul_mem u hX)
    have hv : expGL (v • Y) ∈ mumfordTatePts A ℂ := by
      rw [← glZeroLocus_mtDefSet]
      exact expGL_mem_glZeroLocus (containsDeligneTorus_mtDefSet A).1
        ((mtLie A ℂ).smul_mem v hY)
    exact (containsMTCommutators_mtDerDefSet A).2 _ hu _ hv
  have hconj_mem : ∀ v : ℂ,
      X - NormedSpace.exp (v • Y) * X * NormedSpace.exp (-(v • Y)) ∈ mtDerLie A ℂ := by
    intro v P hP
    let γ : ℂ → GeneralLinearGroup (Fin (2 * A.g)) ℂ := fun u =>
      expGL (u • X) * expGL (v • Y) * (expGL (u • X))⁻¹ * (expGL (v • Y))⁻¹
    let Bv := NormedSpace.exp (v • Y)
    let Bvinv := NormedSpace.exp (-(v • Y))
    have hBv : Bv * Bvinv = 1 := (expGL (v • Y)).val_inv
    have hexp0 : expGL (0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) = 1 := by
      apply Units.ext; exact NormedSpace.exp_zero
    have hγ0 : γ 0 = 1 := by
      simp only [γ, zero_smul, hexp0, one_mul, inv_one, mul_one, mul_inv_cancel]
    have hmul_deriv : ∀ (f g : ℂ → Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ)
        (f' g' : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ),
        (∀ i j, HasDerivAt (fun s => f s i j) (f' i j) 0) →
        (∀ i j, HasDerivAt (fun s => g s i j) (g' i j) 0) →
        ∀ i j, HasDerivAt (fun s => (f s * g s) i j) ((f' * g 0 + f 0 * g') i j) 0 := by
      intro f g f' g' hf hg i j
      have hsum : HasDerivAt (fun s => ∑ k, f s i k * g s k j)
          (∑ k, (f' i k * g 0 k j + f 0 i k * g' k j)) (0 : ℂ) :=
        HasDerivAt.fun_sum fun k _ => (hf i k).mul (hg k j)
      simpa only [Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_apply] using hsum
    have he1 : ∀ i j, HasDerivAt (fun u : ℂ => NormedSpace.exp (u • X) i j) (X i j) (0 : ℂ) :=
      fun i j => by
        have h := hasDerivAt_exp_entry X (0 : ℂ) i j
        rw [zero_smul, NormedSpace.exp_zero, one_mul] at h; exact h
    have he2 : ∀ i j, HasDerivAt (fun u : ℂ => NormedSpace.exp (u • (-X)) i j) ((-X) i j) (0 : ℂ) :=
      fun i j => by
        have h := hasDerivAt_exp_entry (-X) (0 : ℂ) i j
        rw [zero_smul, NormedSpace.exp_zero, one_mul] at h; exact h
    have hc1 : ∀ i j, HasDerivAt (fun _ : ℂ => Bv i j) ((0 : Matrix _ _ ℂ) i j) 0 :=
      fun i j => hasDerivAt_const 0 _
    have hc2 : ∀ i j, HasDerivAt (fun _ : ℂ => Bvinv i j) ((0 : Matrix _ _ ℂ) i j) 0 :=
      fun i j => hasDerivAt_const 0 _
    have hγ' : ∀ i j, HasDerivAt (fun u => (γ u).1 i j) ((X - Bv * X * Bvinv) i j) 0 := by
      intro i j
      have h12 := hmul_deriv _ _ _ _ he1 hc1
      have h123 := hmul_deriv _ _ _ _ h12 he2
      have h1234 := hmul_deriv _ _ _ _ h123 hc2 i j
      have he0 : NormedSpace.exp ((0 : ℂ) • X) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
      have hen0 : NormedSpace.exp ((0 : ℂ) • (-X)) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
      have hval : (fun u => (γ u).1 i j) =
          (fun u => (NormedSpace.exp (u • X) * Bv * NormedSpace.exp (u • (-X)) * Bvinv) i j) := by
        ext u; change (NormedSpace.exp (u • X) * Bv *
          NormedSpace.exp (-(u • X)) * Bvinv) i j = _; rw [smul_neg]
      rw [hval]
      have hpt : (((X * Bv + 1 * (0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ)) * 1 +
          (1 * Bv) * (-X)) * Bvinv + (1 * Bv * 1) * 0) = X - Bv * X * Bvinv := by
        simp only [mul_zero, add_zero, one_mul, mul_one, mul_neg,
          add_mul, neg_mul, mul_assoc, hBv, sub_eq_add_neg]
      rw [he0, hen0, hpt] at h1234; exact h1234
    have hγinv' : ∀ i j, HasDerivAt (fun u => (γ u).inv i j)
        ((-(X - Bv * X * Bvinv)) i j) 0 := by
      intro i j
      have he0 : NormedSpace.exp ((0 : ℂ) • X) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
      have hen0 : NormedSpace.exp ((0 : ℂ) • (-X)) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
      have h12 := hmul_deriv _ _ _ _ hc1 he1
      have h123 := hmul_deriv _ _ _ _ h12 hc2
      have h1234 := hmul_deriv _ _ _ _ h123 he2 i j
      have hval : (fun u => (γ u).inv i j) =
          (fun u => (Bv * NormedSpace.exp (u • X) * Bvinv * NormedSpace.exp (u • (-X))) i j) := by
        ext u
        have h1 : ∀ {G : Type} [Group G] (a b : G),
            (a * b * a⁻¹ * b⁻¹)⁻¹ = b * a * b⁻¹ * a⁻¹ := fun a b => by group
        have h2 : (γ u).inv = ((γ u)⁻¹).1 := rfl
        rw [h2, h1]; change (Bv * NormedSpace.exp (u • X) * Bvinv *
          NormedSpace.exp (-(u • X))) i j = _; rw [smul_neg]
      rw [hval]
      have hpt : ((((0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) * 1 + Bv * X) * Bvinv +
          (Bv * 1) * 0) * 1 + (Bv * 1 * Bvinv) * (-X)) = -(X - Bv * X * Bvinv) := by
        simp only [mul_zero, zero_add, add_zero, mul_one, hBv, one_mul, mul_neg]; abel
      rw [he0, hen0, hpt] at h1234; exact h1234
    have hd := hasDerivAt_evalGL_curve γ (X - Bv * X * Bvinv) hγ0 hγ' hγinv' P
    have hzero : HasDerivAt (fun u => evalGL (γ u) P) 0 0 := by
      have heq : (fun u => evalGL (γ u) P) = fun _ => 0 := by
        ext u; exact hcomm_mem u v P hP
      rw [heq]; exact hasDerivAt_const 0 0
    exact hd.unique hzero
  intro P hP
  have hmul_deriv : ∀ (f g : ℂ → Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ)
      (f' g' : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ),
      (∀ i j, HasDerivAt (fun s => f s i j) (f' i j) 0) →
      (∀ i j, HasDerivAt (fun s => g s i j) (g' i j) 0) →
      ∀ i j, HasDerivAt (fun s => (f s * g s) i j) ((f' * g 0 + f 0 * g') i j) 0 := by
    intro f g f' g' hf hg i j
    have hsum : HasDerivAt (fun s => ∑ k, f s i k * g s k j)
        (∑ k, (f' i k * g 0 k j + f 0 i k * g' k j)) (0 : ℂ) :=
      HasDerivAt.fun_sum fun k _ => (hf i k).mul (hg k j)
    simpa only [Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_apply] using hsum
  have he1 : ∀ i j, HasDerivAt (fun v : ℂ => NormedSpace.exp (v • Y) i j) (Y i j) (0 : ℂ) :=
    fun i j => by
      have h := hasDerivAt_exp_entry Y (0 : ℂ) i j
      rw [zero_smul, NormedSpace.exp_zero, one_mul] at h; exact h
  have he2 : ∀ i j, HasDerivAt (fun v : ℂ => NormedSpace.exp (v • (-Y)) i j) ((-Y) i j) (0 : ℂ) :=
    fun i j => by
      have h := hasDerivAt_exp_entry (-Y) (0 : ℂ) i j
      rw [zero_smul, NormedSpace.exp_zero, one_mul] at h; exact h
  have hcX : ∀ i j, HasDerivAt (fun _ : ℂ => X i j) ((0 : Matrix _ _ ℂ) i j) (0 : ℂ) :=
    fun i j => hasDerivAt_const (0 : ℂ) _
  have hentry : ∀ i j, HasDerivAt
      (fun v : ℂ => (X - NormedSpace.exp (v • Y) * X * NormedSpace.exp (-(v • Y))) i j)
      ((X * Y - Y * X) i j) (0 : ℂ) := by
    intro i j
    have h12 := hmul_deriv _ _ _ _ he1 hcX
    have h123 := hmul_deriv _ _ _ _ h12 he2 i j
    have hsub := (hcX i j).sub h123
    have heq : (fun v : ℂ => (X - NormedSpace.exp (v • Y) * X * NormedSpace.exp (-(v • Y))) i j) =
        (fun v : ℂ => X i j - (NormedSpace.exp (v • Y) * X * NormedSpace.exp (v • (-Y))) i j) := by
      ext v; simp [smul_neg]
    rw [heq]
    have he0 : NormedSpace.exp ((0 : ℂ) • Y) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
    have hen0 : NormedSpace.exp ((0 : ℂ) • (-Y)) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
    have hptM : ((Y * X + 1 * (0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ)) * 1 +
        (1 * X) * (-Y)) = Y * X - X * Y := by
      simp only [mul_zero, add_zero, mul_one, one_mul, mul_neg, sub_eq_add_neg]
    rw [he0, hen0, hptM] at hsub
    have hpt : ((0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) i j - (Y * X - X * Y) i j) =
        (X * Y - Y * X) i j := by simp only [Matrix.zero_apply, Matrix.sub_apply]; ring
    rwa [hpt] at hsub
  have hsum : HasDerivAt
      (fun v : ℂ => ∑ i, ∑ j, algebraMap ℚ ℂ (glDiffCoeff P i j) *
        (X - NormedSpace.exp (v • Y) * X * NormedSpace.exp (-(v • Y))) i j)
      (∑ i, ∑ j, algebraMap ℚ ℂ (glDiffCoeff P i j) * ⁅X, Y⁆ i j) (0 : ℂ) := by
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hentry i j).const_mul (algebraMap ℚ ℂ (glDiffCoeff P i j))
  have hzero : HasDerivAt
      (fun v : ℂ => ∑ i, ∑ j, algebraMap ℚ ℂ (glDiffCoeff P i j) *
        (X - NormedSpace.exp (v • Y) * X * NormedSpace.exp (-(v • Y))) i j) (0 : ℂ) (0 : ℂ) := by
    have heq : (fun v : ℂ => ∑ i, ∑ j, algebraMap ℚ ℂ (glDiffCoeff P i j) *
        (X - NormedSpace.exp (v • Y) * X * NormedSpace.exp (-(v • Y))) i j) =
        fun _ : ℂ => (0 : ℂ) := by
      ext v; exact hconj_mem v P hP
    rw [heq]; exact hasDerivAt_const (0 : ℂ) (0 : ℂ)
  exact hsum.unique hzero

/-- The derived Lie subalgebra `h_R = [g_R, g_R]` of `mtLie A R`. -/
def mtCommLie (A : AbelianVarietyOverNumberField) (R : Type) [CommRing R] [Algebra ℚ R] :
    LieSubalgebra R (Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R) where
  toSubmodule := Submodule.span R
    {Z | ∃ X ∈ mtLie A R, ∃ Y ∈ mtLie A R, ⁅X, Y⁆ = Z}
  lie_mem' := by
    intro U V hU hV
    refine Submodule.span_induction
      (p := fun U _ => ⁅U, V⁆ ∈ Submodule.span R _) ?_ ?_ ?_ ?_ hU
    · rintro _ ⟨X, hX, Y, hY, rfl⟩
      exact Submodule.subset_span ⟨⁅X, Y⁆, (mtLie A R).lie_mem hX hY,
        V, Submodule.span_le.mpr
          (by rintro _ ⟨X', hX', Y', hY', rfl⟩; exact (mtLie A R).lie_mem hX' hY') hV, rfl⟩
    · simp
    · intro a b _ _ ha hb; rw [add_lie]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [smul_lie]; exact Submodule.smul_mem _ c ha

lemma mtCommLie_le_mtLie (A : AbelianVarietyOverNumberField)
    (R : Type) [CommRing R] [Algebra ℚ R] :
    mtCommLie A R ≤ mtLie A R := by
  change (mtCommLie A R).toSubmodule ≤ (mtLie A R).toSubmodule
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨X, hX, Y, hY, rfl⟩
  exact (mtLie A R).lie_mem hX hY

lemma mtCommLie_le_mtDerLie_complex (A : AbelianVarietyOverNumberField) :
    mtCommLie A ℂ ≤ mtDerLie A ℂ := by
  change (mtCommLie A ℂ).toSubmodule ≤ (mtDerLie A ℂ).toSubmodule
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨X, hX, Y, hY, rfl⟩
  exact lie_mem_mtDerLie A hX hY

lemma expGL_mem_mtDer (A : AbelianVarietyOverNumberField)
    {Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ}
    (hZ : Z ∈ mtCommLie A ℂ) :
    expGL Z ∈ mumfordTateDerivedPts A ℂ := by
  rw [← glZeroLocus_mtDerDefSet]
  exact expGL_mem_glZeroLocus (containsMTCommutators_mtDerDefSet A).1
    (mtCommLie_le_mtDerLie_complex A hZ)

lemma mtCommLie_eq_span_rat (A : AbelianVarietyOverNumberField)
    (R : Type) [Field R] [Algebra ℚ R] :
    (mtCommLie A R).toSubmodule = Submodule.span R
      ((fun Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ => Z.map (algebraMap ℚ R)) ''
        (mtCommLie A ℚ : Set (Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ))) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    have hXs := algGrpLie_eq_span_rat (containsDeligneTorus_mtDefSet A).1 R X hX
    have hYs := algGrpLie_eq_span_rat (containsDeligneTorus_mtDefSet A).1 R Y hY
    refine Submodule.span_induction
      (p := fun U _ => ⁅U, Y⁆ ∈ Submodule.span R _) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [add_lie]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [smul_lie]; exact Submodule.smul_mem _ c ha) hXs
    rintro _ ⟨X₀, hX₀, rfl⟩
    refine Submodule.span_induction
      (p := fun V _ => ⁅X₀.map (algebraMap ℚ R), V⁆ ∈ Submodule.span R _) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [lie_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [lie_smul]; exact Submodule.smul_mem _ c ha) hYs
    rintro _ ⟨Y₀, hY₀, rfl⟩
    have hmap : ⁅X₀.map (algebraMap ℚ R), Y₀.map (algebraMap ℚ R)⁆ =
        ⁅X₀, Y₀⁆.map (algebraMap ℚ R) := by
      ext i j; simp [Ring.lie_def, Matrix.mul_apply, map_sub, map_sum, map_mul]
    rw [hmap]
    exact Submodule.subset_span ⟨⁅X₀, Y₀⁆, Submodule.subset_span ⟨X₀, hX₀, Y₀, hY₀, rfl⟩, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨Z, hZ, rfl⟩
    refine Submodule.span_induction
      (p := fun W _ => W.map (algebraMap ℚ R) ∈ (mtCommLie A R).toSubmodule) ?_
      (by
        have h0 : (0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ).map (algebraMap ℚ R) = 0 := by
          ext i j; exact map_zero (algebraMap ℚ R)
        rw [h0]; exact (mtCommLie A R).zero_mem)
      (fun a b _ _ ha hb => by
        have hma : (a + b).map (algebraMap ℚ R) =
            a.map (algebraMap ℚ R) + b.map (algebraMap ℚ R) := by
          ext i j; exact map_add (algebraMap ℚ R) (a i j) (b i j)
        rw [hma]; exact (mtCommLie A R).add_mem ha hb)
      (fun c a _ ha => by
        have hms : (c • a).map (algebraMap ℚ R) =
            algebraMap ℚ R c • a.map (algebraMap ℚ R) := by
          ext i j; change algebraMap ℚ R (c * a i j) = algebraMap ℚ R c * algebraMap ℚ R (a i j)
          exact map_mul _ _ _
        rw [hms]; exact (mtCommLie A R).smul_mem _ ha)
      (show Z ∈ (mtCommLie A ℚ).toSubmodule from hZ)
    rintro _ ⟨X₀, hX₀, Y₀, hY₀, rfl⟩
    have hmap : ⁅X₀, Y₀⁆.map (algebraMap ℚ R) =
        ⁅X₀.map (algebraMap ℚ R), Y₀.map (algebraMap ℚ R)⁆ := by
      ext i j; simp [Ring.lie_def, Matrix.mul_apply, map_sub, map_sum, map_mul]
    rw [hmap]
    exact Submodule.subset_span
      ⟨_, algGrpLie_map _ (Algebra.ofId ℚ R) hX₀,
       _, algGrpLie_map _ (Algebra.ofId ℚ R) hY₀, rfl⟩

lemma mtCommLie_map (A : AbelianVarietyOverNumberField)
    {R R' : Type} [Field R] [Algebra ℚ R] [Field R'] [Algebra ℚ R'] (f : R →ₐ[ℚ] R')
    {Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R} (hZ : Z ∈ mtCommLie A R) :
    Z.map f.toRingHom ∈ mtCommLie A R' := by
  have hZs : Z ∈ (mtCommLie A R).toSubmodule := hZ
  refine Submodule.span_induction
    (p := fun W _ => W.map f.toRingHom ∈ (mtCommLie A R').toSubmodule) ?_
    (by
      have h0 : (0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R).map f.toRingHom = 0 := by
        ext i j; exact map_zero f
      rw [h0]; exact (mtCommLie A R').zero_mem)
    (fun a b _ _ ha hb => by
      have hma : (a + b).map f.toRingHom = a.map f.toRingHom + b.map f.toRingHom := by
        ext i j; exact map_add f _ _
      rw [hma]; exact (mtCommLie A R').add_mem ha hb)
    (fun c a _ ha => by
      have hms : (c • a).map f.toRingHom = f c • a.map f.toRingHom := by
        ext i j; exact map_mul f _ _
      rw [hms]; exact (mtCommLie A R').smul_mem _ ha) hZs
  rintro _ ⟨X, hX, Y, hY, rfl⟩
  have hmap : ⁅X, Y⁆.map f.toRingHom = ⁅X.map f.toRingHom, Y.map f.toRingHom⁆ := by
    ext i j; simp [Ring.lie_def, Matrix.mul_apply, map_sub, map_sum, map_mul]
  rw [hmap]
  exact Submodule.subset_span ⟨_, algGrpLie_map _ f hX, _, algGrpLie_map _ f hY, rfl⟩

lemma mtCommLie_complex_re_im (A : AbelianVarietyOverNumberField)
    {Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ} (hZ : Z ∈ mtCommLie A ℂ) :
    (fun i j => (Z i j).re) ∈ mtCommLie A ℝ ∧
    (fun i j => (Z i j).im) ∈ mtCommLie A ℝ := by
  have hspan : Z ∈ (mtCommLie A ℂ).toSubmodule := hZ
  rw [mtCommLie_eq_span_rat A ℂ] at hspan
  refine Submodule.span_induction
    (p := fun W _ => (fun i j => (W i j).re) ∈ mtCommLie A ℝ ∧
      (fun i j => (W i j).im) ∈ mtCommLie A ℝ) ?_
    ⟨(mtCommLie A ℝ).zero_mem, (mtCommLie A ℝ).zero_mem⟩
    (fun a b _ _ ha hb =>
      ⟨(mtCommLie A ℝ).add_mem ha.1 hb.1, (mtCommLie A ℝ).add_mem ha.2 hb.2⟩)
    (fun c a _ ha => by
      have hre : (fun i j => ((c • a) i j).re) =
          c.re • (fun i j => (a i j).re) - c.im • (fun i j => (a i j).im) := by
        ext i j; simp [Complex.mul_re]
      have him : (fun i j => ((c • a) i j).im) =
          c.re • (fun i j => (a i j).im) + c.im • (fun i j => (a i j).re) := by
        ext i j; simp [Complex.mul_im]
      rw [hre, him]
      exact ⟨(mtCommLie A ℝ).sub_mem ((mtCommLie A ℝ).smul_mem _ ha.1)
          ((mtCommLie A ℝ).smul_mem _ ha.2),
        (mtCommLie A ℝ).add_mem ((mtCommLie A ℝ).smul_mem _ ha.2)
          ((mtCommLie A ℝ).smul_mem _ ha.1)⟩) hspan
  rintro _ ⟨Z₀, hZ₀, rfl⟩
  have hre : (fun i j => ((Z₀.map (algebraMap ℚ ℂ)) i j).re) = Z₀.map (algebraMap ℚ ℝ) := by
    ext i j; simp
  have him : (fun i j => ((Z₀.map (algebraMap ℚ ℂ)) i j).im) = 0 := by
    ext i j; simp
  rw [hre, him]
  exact ⟨mtCommLie_map A (Algebra.ofId ℚ ℝ) hZ₀, (mtCommLie A ℝ).zero_mem⟩

/-! ### Part 2: Hodge structure, Riemann polarization, and semisimplicity of `[g, g]` -/

lemma complexStruct_spec (A : AbelianVarietyOverNumberField) (r : Fin (2 * A.g) → ℝ) :
    ∑ k, (((complexStruct A).mulVec r) k : ℂ) • A.periods k =
      Complex.I • ∑ l, (r l : ℂ) • A.periods l := by
  have hcol : ∀ l, ∑ k, (complexStruct A k l : ℂ) • A.periods k =
      Complex.I • A.periods l := fun l =>
    Function.surjInv_eq A.periods_basis.2 (Complex.I • A.periods l)
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  calc
    ∑ k, ((complexStruct A k l : ℂ) * (r l : ℂ)) • A.periods k
      = (r l : ℂ) • ∑ k, (complexStruct A k l : ℂ) • A.periods k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_comm, mul_smul]
    _ = Complex.I • (r l : ℂ) • A.periods l := by
        rw [hcol l, smul_comm]

lemma complexStruct_sq (A : AbelianVarietyOverNumberField) :
    complexStruct A * complexStruct A = -1 := by
  ext k l
  let e : Fin (2 * A.g) → ℝ := Pi.single l 1
  have h1 := complexStruct_spec A ((complexStruct A).mulVec e)
  rw [complexStruct_spec A e, smul_smul, Complex.I_mul_I, neg_one_smul,
    ← Finset.sum_neg_distrib] at h1
  have h2 : ∑ m, ((-e m : ℝ) : ℂ) • A.periods m =
      -∑ m, (e m : ℂ) • A.periods m := by
    simp [Finset.sum_neg_distrib]
  have hinj : (complexStruct A).mulVec ((complexStruct A).mulVec e) = -e := by
    apply A.periods_basis.1
    simpa using h1
  have hk := congrFun hinj k
  rw [Matrix.mulVec_mulVec] at hk
  simpa [e, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using hk

noncomputable def hodgeC (A : AbelianVarietyOverNumberField) :
    Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ :=
  -(complexStruct A).transpose

lemma hodgeC_sq (A : AbelianVarietyOverNumberField) :
    hodgeC A * hodgeC A = -1 := by
  unfold hodgeC
  rw [neg_mul_neg, ← Matrix.transpose_mul, complexStruct_sq, Matrix.transpose_neg,
    Matrix.transpose_one]

lemma deligneTorusMat_eq (A : AbelianVarietyOverNumberField) (z : ℂ) :
    deligneTorusMat A z = (z⁻¹).re • 1 - (z⁻¹).im • hodgeC A := by
  simp [deligneTorusMat, hodgeC, sub_eq_add_neg]

lemma deligneTorusMat_mul (A : AbelianVarietyOverNumberField) (z w : ℂ) :
    deligneTorusMat A z * deligneTorusMat A w = deligneTorusMat A (z * w) := by
  rw [deligneTorusMat_eq, deligneTorusMat_eq, deligneTorusMat_eq, _root_.mul_inv_rev]
  have hmul : ((z⁻¹).re • (1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) -
        (z⁻¹).im • hodgeC A) *
      ((w⁻¹).re • 1 - (w⁻¹).im • hodgeC A) =
      ((z⁻¹).re * (w⁻¹).re - (z⁻¹).im * (w⁻¹).im) • 1 -
      ((z⁻¹).re * (w⁻¹).im + (z⁻¹).im * (w⁻¹).re) • hodgeC A := by
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hodgeC_sq, smul_neg]
    ext i j
    simp
    ring
  rw [hmul]
  have hre : (w⁻¹ * z⁻¹).re = (z⁻¹).re * (w⁻¹).re - (z⁻¹).im * (w⁻¹).im := by
    simp [Complex.mul_re]; ring
  have him : (w⁻¹ * z⁻¹).im = (z⁻¹).re * (w⁻¹).im + (z⁻¹).im * (w⁻¹).re := by
    simp [Complex.mul_im]; ring
  rw [hre, him]

noncomputable def deligneTorusGL (A : AbelianVarietyOverNumberField) {z : ℂ} (hz : z ≠ 0) :
    GeneralLinearGroup (Fin (2 * A.g)) ℝ where
  val := deligneTorusMat A z
  inv := deligneTorusMat A z⁻¹
  val_inv := by
    rw [deligneTorusMat_mul, mul_inv_cancel₀ hz]
    simp [deligneTorusMat]
  inv_val := by
    rw [deligneTorusMat_mul, inv_mul_cancel₀ hz]
    simp [deligneTorusMat]

lemma deligneTorusGL_mem_mt (A : AbelianVarietyOverNumberField) {z : ℂ} (hz : z ≠ 0) :
    deligneTorusGL A hz ∈ mumfordTatePts A ℝ := by
  intro S hS
  exact hS.2 z (deligneTorusGL A hz) hz rfl

noncomputable def hodgeCGL (A : AbelianVarietyOverNumberField) :
    GeneralLinearGroup (Fin (2 * A.g)) ℝ where
  val := hodgeC A
  inv := -hodgeC A
  val_inv := by rw [mul_neg, hodgeC_sq, neg_neg]
  inv_val := by rw [neg_mul, hodgeC_sq, neg_neg]

lemma hodgeCGL_mem_mt (A : AbelianVarietyOverNumberField) :
    hodgeCGL A ∈ mumfordTatePts A ℝ := by
  have heq : hodgeCGL A = deligneTorusGL A Complex.I_ne_zero := by
    apply Units.ext
    change hodgeC A = deligneTorusMat A Complex.I
    rw [deligneTorusMat_eq]
    simp
  rw [heq]
  exact deligneTorusGL_mem_mt A Complex.I_ne_zero

lemma one_mem_mtLie_real (A : AbelianVarietyOverNumberField) :
    (1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) ∈ mtLie A ℝ := by
  intro P hP
  let γ : ℝ → GeneralLinearGroup (Fin (2 * A.g)) ℝ := fun s =>
    deligneTorusGL A (Complex.exp_ne_zero (-(s : ℂ)))
  have hval : ∀ s : ℝ, (γ s).1 = Real.exp s • 1 := by
    intro s
    change deligneTorusMat A (Complex.exp (-(s : ℂ))) = _
    rw [deligneTorusMat_eq, ← Complex.exp_neg, neg_neg, ← Complex.ofReal_exp,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
  have hinv : ∀ s : ℝ, (γ s).inv = Real.exp (-s) • 1 := by
    intro s
    change deligneTorusMat A (Complex.exp (-(s : ℂ)))⁻¹ = _
    rw [deligneTorusMat_eq, inv_inv, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
  have hγ0 : γ 0 = 1 := by apply Units.ext; change (γ 0).1 = 1; simp [hval]
  have hγ' : ∀ i j, HasDerivAt (fun s => (γ s).1 i j)
      ((1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) i j) 0 := by
    intro i j
    simp_rw [hval, Matrix.smul_apply, smul_eq_mul]
    simpa using (Real.hasDerivAt_exp 0).mul_const ((1 : Matrix _ _ ℝ) i j)
  have hγinv' : ∀ i j, HasDerivAt (fun s => (γ s).inv i j)
      (-(1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) i j) 0 := by
    intro i j
    simp_rw [hinv, Matrix.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).mul_const ((1 : Matrix _ _ ℝ) i j)
  have hd := hasDerivAt_evalGL_curve γ 1 hγ0 hγ' hγinv' P
  have h0 : HasDerivAt (fun s => evalGL (γ s) P) 0 0 := by
    have heq : (fun s => evalGL (γ s) P) = fun _ => 0 := by
      ext s
      have hm := deligneTorusGL_mem_mt A (Complex.exp_ne_zero (-(s : ℂ)))
      rw [← glZeroLocus_mtDefSet] at hm
      exact hm P hP
    rw [heq]; exact hasDerivAt_const 0 0
  exact hd.unique h0

lemma hodgeC_mem_mtLie_real (A : AbelianVarietyOverNumberField) :
    hodgeC A ∈ mtLie A ℝ := by
  intro P hP
  let γ : ℝ → GeneralLinearGroup (Fin (2 * A.g)) ℝ := fun s =>
    deligneTorusGL A (Complex.exp_ne_zero ((s : ℂ) * Complex.I))
  have hval : ∀ s : ℝ, (γ s).1 = Real.cos s • 1 + Real.sin s • hodgeC A := by
    intro s
    change deligneTorusMat A (Complex.exp ((s : ℂ) * Complex.I)) = _
    rw [deligneTorusMat_eq, ← Complex.exp_neg]
    have hneg : -((s : ℂ) * Complex.I) = ((-s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hneg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add]
  have hinv : ∀ s : ℝ, (γ s).inv = Real.cos s • 1 - Real.sin s • hodgeC A := by
    intro s
    change deligneTorusMat A (Complex.exp ((s : ℂ) * Complex.I))⁻¹ = _
    rw [deligneTorusMat_eq, inv_inv, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hγ0 : γ 0 = 1 := by apply Units.ext; change (γ 0).1 = 1; simp [hval]
  have hγ' : ∀ i j, HasDerivAt (fun s => (γ s).1 i j) (hodgeC A i j) 0 := by
    intro i j
    simp_rw [hval, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h := ((Real.hasDerivAt_cos 0).mul_const ((1 : Matrix _ _ ℝ) i j)).add
      ((Real.hasDerivAt_sin 0).mul_const (hodgeC A i j))
    have hpt : -Real.sin 0 * (1 : Matrix _ _ ℝ) i j + Real.cos 0 * hodgeC A i j =
        hodgeC A i j := by simp
    rwa [hpt] at h
  have hγinv' : ∀ i j, HasDerivAt (fun s => (γ s).inv i j) (-hodgeC A i j) 0 := by
    intro i j
    simp_rw [hinv, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h := ((Real.hasDerivAt_cos 0).mul_const ((1 : Matrix _ _ ℝ) i j)).sub
      ((Real.hasDerivAt_sin 0).mul_const (hodgeC A i j))
    have hpt : -Real.sin 0 * (1 : Matrix _ _ ℝ) i j - Real.cos 0 * hodgeC A i j =
        -hodgeC A i j := by simp
    rwa [hpt] at h
  have hd := hasDerivAt_evalGL_curve γ (hodgeC A) hγ0 hγ' hγinv' P
  have h0 : HasDerivAt (fun s => evalGL (γ s) P) 0 0 := by
    have heq : (fun s => evalGL (γ s) P) = fun _ => 0 := by
      ext s
      have hm := deligneTorusGL_mem_mt A (Complex.exp_ne_zero ((s : ℂ) * Complex.I))
      rw [← glZeroLocus_mtDefSet] at hm
      exact hm P hP
    rw [heq]; exact hasDerivAt_const 0 0
  exact hd.unique h0

/-- The Riemann polarization over `ℚ` and its inverse `Q = E⁻¹`. -/
def riemannRat (A : AbelianVarietyOverNumberField) :
    Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ :=
  A.riemannForm.map (Int.cast : ℤ → ℚ)

lemma riemannRat_skew (A : AbelianVarietyOverNumberField) :
    (riemannRat A).transpose = -riemannRat A := by
  ext i j
  have h := congrFun (congrFun A.riemannForm_skew i) j
  simp only [riemannRat, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢
  exact_mod_cast h

lemma riemannReal_hodge (A : AbelianVarietyOverNumberField) :
    (complexStruct A).transpose * (A.riemannForm.map (Int.cast : ℤ → ℝ)) *
      complexStruct A = A.riemannForm.map (Int.cast : ℤ → ℝ) := by
  ext i j
  let ei : Fin (2 * A.g) → ℝ := Pi.single i 1
  let ej : Fin (2 * A.g) → ℝ := Pi.single j 1
  have h := A.riemannForm_hodge ei ej ((complexStruct A).mulVec ei)
    ((complexStruct A).mulVec ej) (complexStruct_spec A ei) (complexStruct_spec A ej)
  have hlhs : dotProduct ((complexStruct A).mulVec ei)
      ((A.riemannForm.map (Int.cast : ℤ → ℝ)).mulVec ((complexStruct A).mulVec ej)) =
      ((complexStruct A).transpose * (A.riemannForm.map (Int.cast : ℤ → ℝ)) *
        complexStruct A) i j := by
    have hvi : (complexStruct A).mulVec ei = fun a => complexStruct A a i := by
      ext a; simp [ei, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hvj : (complexStruct A).mulVec ej = fun b => complexStruct A b j := by
      ext b; simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hvi, hvj]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hrhs : dotProduct ei ((A.riemannForm.map (Int.cast : ℤ → ℝ)).mulVec ej) =
      (A.riemannForm.map (Int.cast : ℤ → ℝ)) i j := by
    simp [ei, ej, Matrix.mulVec, dotProduct, Pi.single_apply]
  rwa [hlhs, hrhs] at h

lemma riemannReal_pos (A : AbelianVarietyOverNumberField)
    {a : Fin (2 * A.g) → ℝ} (ha : a ≠ 0) :
    0 < dotProduct ((complexStruct A).mulVec a)
      ((A.riemannForm.map (Int.cast : ℤ → ℝ)).mulVec a) :=
  A.riemannForm_pos a ((complexStruct A).mulVec a) ha (complexStruct_spec A a)

lemma isUnit_det_riemannRat (A : AbelianVarietyOverNumberField) :
    IsUnit (riemannRat A).det := by
  apply Ne.isUnit
  intro hdet
  have hdetR : (A.riemannForm.map (Int.cast : ℤ → ℝ)).det = 0 := by
    have hmap : A.riemannForm.map (Int.cast : ℤ → ℝ) =
        (algebraMap ℚ ℝ).mapMatrix (riemannRat A) := by
      ext i j; simp [riemannRat]
    rw [hmap, ← RingHom.map_det, hdet, map_zero]
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetR with ⟨a, ha, hEa⟩
  have hpos := riemannReal_pos A ha
  rw [hEa, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

noncomputable def riemannInv (A : AbelianVarietyOverNumberField) :
    Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ :=
  (riemannRat A)⁻¹

lemma riemannInv_mul (A : AbelianVarietyOverNumberField) :
    riemannInv A * riemannRat A = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_riemannRat A)

lemma mul_riemannInv (A : AbelianVarietyOverNumberField) :
    riemannRat A * riemannInv A = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_riemannRat A)

lemma riemannInv_skew (A : AbelianVarietyOverNumberField) :
    (riemannInv A).transpose = -riemannInv A := by
  have h1 : (riemannRat A).transpose * (riemannInv A).transpose = 1 := by
    rw [← Matrix.transpose_mul, riemannInv_mul, Matrix.transpose_one]
  rw [riemannRat_skew, neg_mul] at h1
  have h2 : riemannRat A * -(riemannInv A).transpose = 1 := by
    rw [mul_neg]; exact h1
  have h3 := congrArg (riemannInv A * ·) h2
  simp only [← mul_assoc, riemannInv_mul, one_mul, mul_one] at h3
  exact neg_eq_iff_eq_neg.mp h3

noncomputable def riemannInvReal (A : AbelianVarietyOverNumberField) :
    Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ :=
  (riemannInv A).map (algebraMap ℚ ℝ)

lemma riemannInvReal_mul (A : AbelianVarietyOverNumberField) :
    riemannInvReal A * (A.riemannForm.map (Int.cast : ℤ → ℝ)) = 1 := by
  have hmap : A.riemannForm.map (Int.cast : ℤ → ℝ) =
      (riemannRat A).map (algebraMap ℚ ℝ) := by ext i j; simp [riemannRat]
  rw [hmap, riemannInvReal, ← Matrix.map_mul, riemannInv_mul]
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma mul_riemannInvReal (A : AbelianVarietyOverNumberField) :
    (A.riemannForm.map (Int.cast : ℤ → ℝ)) * riemannInvReal A = 1 := by
  have hmap : A.riemannForm.map (Int.cast : ℤ → ℝ) =
      (riemannRat A).map (algebraMap ℚ ℝ) := by ext i j; simp [riemannRat]
  rw [hmap, riemannInvReal, ← Matrix.map_mul, mul_riemannInv]
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma riemannInvReal_skew (A : AbelianVarietyOverNumberField) :
    (riemannInvReal A).transpose = -riemannInvReal A := by
  ext i j
  have h := congrFun (congrFun (riemannInv_skew A) i) j
  simp only [riemannInvReal, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢
  rw [h, map_neg]

lemma hodgeC_riemannInvReal (A : AbelianVarietyOverNumberField) :
    (hodgeC A).transpose * riemannInvReal A * hodgeC A = riemannInvReal A := by
  let ER := A.riemannForm.map (Int.cast : ℤ → ℝ)
  let Q := riemannInvReal A
  let J := complexStruct A
  have hJEJ : J.transpose * ER * J = ER := riemannReal_hodge A
  have hstep : Q * J.transpose = -J * Q := by
    have h1 : J.transpose * ER = -ER * J := by
      calc
        J.transpose * ER = J.transpose * ER * (J * -J) := by
          rw [mul_neg, complexStruct_sq, neg_neg, mul_one]
        _ = (J.transpose * ER * J) * -J := by simp [mul_assoc]
        _ = -ER * J := by rw [hJEJ, mul_neg, neg_mul]
    calc
      Q * J.transpose = Q * (J.transpose * ER) * Q := by
        rw [mul_assoc Q (J.transpose * ER) Q, mul_assoc J.transpose ER Q,
          mul_riemannInvReal, mul_one]
      _ = Q * (-ER * J) * Q := by rw [h1]
      _ = -J * Q := by
        simp only [neg_mul, mul_neg, ← mul_assoc]
        have hQE : Q * ER = 1 := riemannInvReal_mul A
        rw [hQE, one_mul]
  unfold hodgeC
  rw [Matrix.transpose_neg, Matrix.transpose_transpose,
    show -J * Q * -J.transpose = J * (Q * J.transpose) by noncomm_ring, hstep]
  have hJJ : J * J = -1 := complexStruct_sq A
  calc J * (-J * Q) = -(J * J) * Q := by noncomm_ring
    _ = Q := by rw [hJJ, neg_neg, one_mul]

lemma deligneTorus_gsp (A : AbelianVarietyOverNumberField) {z : ℂ} (_hz : z ≠ 0) :
    (deligneTorusMat A z).transpose * riemannInvReal A * deligneTorusMat A z =
      Complex.normSq z⁻¹ • riemannInvReal A := by
  rw [deligneTorusMat_eq]
  let a := (z⁻¹).re
  let b := (z⁻¹).im
  let Q := riemannInvReal A
  let C := hodgeC A
  have hcross : C.transpose * Q + Q * C = 0 := by
    have h2 := congrArg (· * C) (hodgeC_riemannInvReal A)
    rw [mul_assoc (C.transpose * Q) C C, hodgeC_sq, mul_neg, mul_one] at h2
    rw [← h2, add_neg_cancel]
  change (a • 1 - b • C).transpose * Q * (a • 1 - b • C) = (a * a + b * b) • Q
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_smul]
  have hexp : (a • 1 - b • C.transpose) * Q * (a • 1 - b • C) =
      (a * a) • Q - (a * b) • (C.transpose * Q + Q * C) +
        (b * b) • (C.transpose * Q * C) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add]
    ext i j; simp; ring
  rw [hexp, hcross, smul_zero, sub_zero, hodgeC_riemannInvReal, ← add_smul]

/-- `GSp(Q)` is a `ℚ`-algebraic subgroup containing `h(ℂˣ)`, so `g_ℝ ⊆ gsp(Q)`. -/
lemma mtLie_gsp (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ} (hX : X ∈ mtLie A ℝ) :
    ∃ c : ℝ, X.transpose * riemannInvReal A + riemannInvReal A * X =
      c • riemannInvReal A := by
  have hQne : riemannInv A ≠ 0 := by
    intro h0
    have h1 := riemannInv_mul A
    rw [h0, zero_mul] at h1
    let i0 : Fin (2 * A.g) := ⟨0, by omega⟩
    exact zero_ne_one (congrFun (congrFun h1 i0) i0)
  have hex_entry : ∃ k₀ l₀ : Fin (2 * A.g), riemannInv A k₀ l₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hQne (Matrix.ext hall)
  rcases hex_entry with ⟨k₀, l₀, hkl⟩
  let Q := riemannInv A
  let matVar : Fin (2 * A.g) → Fin (2 * A.g) → MvPolynomial (GLVar (2 * A.g)) ℚ :=
    fun i j => MvPolynomial.X (some (i, j))
  let quadPoly : Fin (2 * A.g) → Fin (2 * A.g) → MvPolynomial (GLVar (2 * A.g)) ℚ :=
    fun i j => ∑ r, ∑ s, MvPolynomial.C (Q r s) * matVar r i * matVar s j
  let S_gsp : Set (MvPolynomial (GLVar (2 * A.g)) ℚ) :=
    {P | ∃ i j : Fin (2 * A.g),
      P = MvPolynomial.C (Q k₀ l₀) * quadPoly i j -
        MvPolynomial.C (Q i j) * quadPoly k₀ l₀}
  have hmem_iff : ∀ (R : Type) [CommRing R] [Algebra ℚ R]
      (g : GeneralLinearGroup (Fin (2 * A.g)) R),
      g ∈ glZeroLocus R S_gsp ↔
        ∃ μ : R, g.1.transpose * Q.map (algebraMap ℚ R) * g.1 =
          μ • Q.map (algebraMap ℚ R) := by
    intro R _ _ g
    have heval : ∀ i j, evalGL g (quadPoly i j) =
        (g.1.transpose * Q.map (algebraMap ℚ R) * g.1) i j := by
      intro i j
      simp only [quadPoly, matVar, evalGL, evalGLCoord, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    have hev_sub : ∀ i j, evalGL g
        (MvPolynomial.C (Q k₀ l₀) * quadPoly i j - MvPolynomial.C (Q i j) * quadPoly k₀ l₀) =
        algebraMap ℚ R (Q k₀ l₀) * evalGL g (quadPoly i j) -
        algebraMap ℚ R (Q i j) * evalGL g (quadPoly k₀ l₀) := fun i j => by
      simp [evalGL, evalGLCoord, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_C]
    constructor
    · intro hgS
      let q0 : R := algebraMap ℚ R ((Q k₀ l₀)⁻¹)
      refine ⟨q0 * (g.1.transpose * Q.map (algebraMap ℚ R) * g.1) k₀ l₀, ?_⟩
      ext i j
      have hij := hgS _ ⟨i, j, rfl⟩
      rw [hev_sub, heval i j, heval k₀ l₀, sub_eq_zero] at hij
      have hmul := congrArg (q0 * ·) hij
      have hq0 : q0 * algebraMap ℚ R (Q k₀ l₀) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hkl, map_one]
      rw [← mul_assoc, hq0, one_mul] at hmul
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [hmul]; ring
    · rintro ⟨μ, hμ⟩ _ ⟨i, j, rfl⟩
      rw [hev_sub, heval i j, heval k₀ l₀, hμ]
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      ring
  have hcontains : ContainsDeligneTorus A S_gsp := by
    constructor
    · intro R _ _
      refine ⟨?_, ?_, ?_⟩
      · rw [hmem_iff]; exact ⟨1, by simp⟩
      · intro g₁ hg₁ g₂ hg₂
        rw [hmem_iff] at hg₁ hg₂ ⊢
        rcases hg₁ with ⟨μ₁, hμ₁⟩
        rcases hg₂ with ⟨μ₂, hμ₂⟩
        refine ⟨μ₁ * μ₂, ?_⟩
        change (g₁.1 * g₂.1).transpose * Q.map (algebraMap ℚ R) * (g₁.1 * g₂.1) = _
        rw [Matrix.transpose_mul]
        calc
          g₂.1.transpose * g₁.1.transpose * Q.map (algebraMap ℚ R) * (g₁.1 * g₂.1)
            = g₂.1.transpose * (g₁.1.transpose * Q.map (algebraMap ℚ R) * g₁.1) * g₂.1 := by
              simp [mul_assoc]
          _ = μ₁ • (g₂.1.transpose * Q.map (algebraMap ℚ R) * g₂.1) := by
              rw [hμ₁]; simp
          _ = (μ₁ * μ₂) • Q.map (algebraMap ℚ R) := by rw [hμ₂, smul_smul]
      · intro g hg
        rw [hmem_iff] at hg ⊢
        rcases hg with ⟨μ, hμ⟩
        -- Show μ is invertible in R using (Q k₀ l₀)⁻¹
        let QR := Q.map (algebraMap ℚ R)
        have hQR_inv : QR * (riemannRat A).map (algebraMap ℚ R) = 1 := by
          have := congrArg (fun M : Matrix _ _ ℚ => M.map (algebraMap ℚ R)) (riemannInv_mul A)
          rw [Matrix.map_mul] at this
          exact this.trans (by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h])
        have hinv_mul : μ • (g.inv.transpose * QR * g.inv) = QR := by
          calc
            μ • (g.inv.transpose * QR * g.inv)
              = g.inv.transpose * (μ • QR) * g.inv := by
                simp
            _ = g.inv.transpose * (g.1.transpose * QR * g.1) * g.inv := by rw [← hμ]
            _ = (g.1 * g.inv).transpose * QR * (g.1 * g.inv) := by
                simp only [Matrix.transpose_mul, mul_assoc]
            _ = QR := by rw [g.val_inv, Matrix.transpose_one, one_mul, mul_one]
        let ν : R := algebraMap ℚ R ((Q k₀ l₀)⁻¹) * (g.inv.transpose * QR * g.inv) k₀ l₀
        have hμν : μ * ν = 1 := by
          have hk := congrFun (congrFun hinv_mul k₀) l₀
          simp only [Matrix.smul_apply, smul_eq_mul, QR, Matrix.map_apply] at hk
          calc
            μ * ν = algebraMap ℚ R ((Q k₀ l₀)⁻¹) *
                (μ * (g.inv.transpose * QR * g.inv) k₀ l₀) := by ring
            _ = algebraMap ℚ R ((Q k₀ l₀)⁻¹) * algebraMap ℚ R (Q k₀ l₀) := by rw [hk]
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hkl, map_one]
        let _ := hQR_inv
        refine ⟨ν, ?_⟩
        calc
          g.inv.transpose * QR * g.inv
            = (ν * μ) • (g.inv.transpose * QR * g.inv) := by
              rw [mul_comm ν μ, hμν, one_smul]
          _ = ν • (μ • (g.inv.transpose * QR * g.inv)) := by rw [mul_smul]
          _ = ν • QR := by rw [hinv_mul]
    · intro z g hz hgz
      rw [hmem_iff]
      refine ⟨Complex.normSq z⁻¹, ?_⟩
      rw [hgz]
      exact deligneTorus_gsp A hz
  have hXD : onePlusEps X ∈ glZeroLocus (DualR ℝ) S_gsp := by
    have hmt : onePlusEps X ∈ glZeroLocus (DualR ℝ) (mtDefSet A) :=
      (mem_glZeroLocus_onePlusEps_iff (containsDeligneTorus_mtDefSet A).1 X).mpr hX
    rw [glZeroLocus_mtDefSet] at hmt
    exact hmt S_gsp hcontains
  rw [hmem_iff] at hXD
  rcases hXD with ⟨μ, hμ⟩
  refine ⟨μ.snd, ?_⟩
  ext i j
  have hij := congrArg DualR.snd (congrFun (congrFun hμ i) j)
  have hmapD : Q.map (algebraMap ℚ (DualR ℝ)) = dualMat (riemannInvReal A) 0 := rfl
  have htrD : (onePlusEps X).1.transpose = dualMat 1 X.transpose := by
    ext r s; apply DualR.ext
    · by_cases h : s = r
      · subst h; rfl
      · have h' : r ≠ s := Ne.symm h
        change (1 : Matrix _ _ ℝ) s r = (1 : Matrix _ _ ℝ) r s
        simp [h, h']
    · rfl
  change (((onePlusEps X).1.transpose * Q.map (algebraMap ℚ (DualR ℝ)) *
    (onePlusEps X).1) i j).snd = ((μ • Q.map (algebraMap ℚ (DualR ℝ))) i j).snd at hij
  rw [htrD, hmapD] at hij
  change ((dualMat 1 X.transpose * dualMat (riemannInvReal A) 0 * dualMat 1 X) i j).snd =
    (μ * ⟨riemannInvReal A i j, 0⟩).snd at hij
  rw [dualMat_mul, dualMat_mul] at hij
  simp only [one_mul, mul_one, mul_zero, zero_add] at hij
  change (riemannInvReal A * X + X.transpose * riemannInvReal A) i j =
    μ.fst * 0 + μ.snd * riemannInvReal A i j at hij
  have h1 : (riemannInvReal A * X) i j + (X.transpose * riemannInvReal A) i j =
      μ.snd * riemannInvReal A i j := by simpa using hij
  change (X.transpose * riemannInvReal A) i j + (riemannInvReal A * X) i j =
    μ.snd * riemannInvReal A i j
  linarith

/-- The symmetric positive-definite polarization matrix `B = Q * C` on `ℝ^{2g}`. -/
noncomputable def polarB (A : AbelianVarietyOverNumberField) :
    Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ :=
  riemannInvReal A * hodgeC A

lemma polarB_symm (A : AbelianVarietyOverNumberField) :
    (polarB A).transpose = polarB A := by
  unfold polarB
  rw [Matrix.transpose_mul, riemannInvReal_skew]
  have h := congrArg (· * hodgeC A) (hodgeC_riemannInvReal A)
  rw [mul_assoc (_ * _) (hodgeC A) (hodgeC A), hodgeC_sq, mul_neg, mul_one] at h
  rw [mul_neg, h]

lemma polarB_posDef (A : AbelianVarietyOverNumberField) : (polarB A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · simpa [Matrix.IsHermitian] using polarB_symm A
  · intro u hu
    let ER := A.riemannForm.map (Int.cast : ℤ → ℝ)
    let a := (riemannInvReal A).mulVec u
    have ha : a ≠ 0 := by
      intro h0
      apply hu
      have := congrArg ER.mulVec h0
      rw [Matrix.mulVec_mulVec, mul_riemannInvReal, Matrix.one_mulVec, Matrix.mulVec_zero]
        at this
      exact this
    have hu_eq : u = ER.mulVec a := by
      simp only [a, Matrix.mulVec_mulVec, ER, mul_riemannInvReal, Matrix.one_mulVec]
    have hER_skew : ER.transpose = -ER := by
      ext i j
      have := congrFun (congrFun A.riemannForm_skew i) j
      simp only [ER, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at this ⊢
      exact_mod_cast this
    have hcalc : dotProduct (star u) ((polarB A).mulVec u) =
        dotProduct ((complexStruct A).mulVec a) (ER.mulVec a) := by
      have hsu : star u = u := rfl
      have hmat : ER.transpose * polarB A * ER = (complexStruct A).transpose * ER := by
        rw [hER_skew]
        unfold polarB hodgeC
        simp only [ER, mul_neg, neg_mul, ← mul_assoc, mul_riemannInvReal, one_mul, neg_neg]
      rw [hsu, hu_eq, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hmat,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hcalc]
    exact riemannReal_pos A ha

lemma isUnit_det_polarB (A : AbelianVarietyOverNumberField) :
    IsUnit (polarB A).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (polarB_posDef A).isUnit

noncomputable def adjB (A : AbelianVarietyOverNumberField)
    (X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) :
    Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ :=
  (polarB A)⁻¹ * X.transpose * polarB A

lemma polarB_inv_eq (A : AbelianVarietyOverNumberField) :
    (polarB A)⁻¹ = -hodgeC A * A.riemannForm.map (Int.cast : ℤ → ℝ) := by
  have hmul : polarB A * (-hodgeC A * A.riemannForm.map (Int.cast : ℤ → ℝ)) = 1 := by
    unfold polarB
    calc
      riemannInvReal A * hodgeC A * (-hodgeC A * A.riemannForm.map (Int.cast : ℤ → ℝ))
        = riemannInvReal A * (hodgeC A * -hodgeC A) *
            A.riemannForm.map (Int.cast : ℤ → ℝ) := by simp [mul_assoc]
      _ = 1 := by rw [mul_neg, hodgeC_sq, neg_neg, mul_one, riemannInvReal_mul]
  have h := congrArg ((polarB A)⁻¹ * ·) hmul
  rw [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_polarB A), one_mul, mul_one] at h
  exact h.symm

lemma polarB_mul (A : AbelianVarietyOverNumberField) :
    polarB A * (polarB A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_polarB A)

lemma inv_mul_polarB (A : AbelianVarietyOverNumberField) :
    (polarB A)⁻¹ * polarB A = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_polarB A)

lemma adjB_of_gsp (A : AbelianVarietyOverNumberField)
    {X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ} {c : ℝ}
    (hX : X.transpose * riemannInvReal A + riemannInvReal A * X = c • riemannInvReal A) :
    adjB A X = c • 1 - (-hodgeC A) * X * hodgeC A := by
  have hXQ : X.transpose * riemannInvReal A =
      c • riemannInvReal A - riemannInvReal A * X := eq_sub_of_add_eq hX
  unfold adjB
  rw [polarB_inv_eq, show polarB A = riemannInvReal A * hodgeC A from rfl]
  calc
    -hodgeC A * A.riemannForm.map (Int.cast : ℤ → ℝ) * X.transpose *
        (riemannInvReal A * hodgeC A)
      = -hodgeC A * A.riemannForm.map (Int.cast : ℤ → ℝ) *
          (X.transpose * riemannInvReal A) * hodgeC A := by simp [mul_assoc]
    _ = -hodgeC A * A.riemannForm.map (Int.cast : ℤ → ℝ) *
          (c • riemannInvReal A - riemannInvReal A * X) * hodgeC A := by rw [hXQ]
    _ = c • 1 - (-hodgeC A) * X * hodgeC A := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
        have h1 : -hodgeC A * A.riemannForm.map (Int.cast : ℤ → ℝ) *
            riemannInvReal A * hodgeC A = 1 := by
          rw [mul_assoc (-hodgeC A), mul_riemannInvReal, mul_one, neg_mul, hodgeC_sq, neg_neg]
        have h2 : -hodgeC A * A.riemannForm.map (Int.cast : ℤ → ℝ) *
            (riemannInvReal A * X) * hodgeC A = -hodgeC A * X * hodgeC A := by
          rw [← mul_assoc (-hodgeC A * _), mul_assoc (-hodgeC A), mul_riemannInvReal, mul_one]
        rw [h1, h2]

lemma adjB_add (A : AbelianVarietyOverNumberField)
    (X Y : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) :
    adjB A (X + Y) = adjB A X + adjB A Y := by
  simp [adjB, Matrix.transpose_add, mul_add, add_mul]

lemma adjB_smul (A : AbelianVarietyOverNumberField) (c : ℝ)
    (X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) :
    adjB A (c • X) = c • adjB A X := by
  simp [adjB, Matrix.transpose_smul]
lemma adjB_mul (A : AbelianVarietyOverNumberField)
    (X Y : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) :
    adjB A (X * Y) = adjB A Y * adjB A X := by
  unfold adjB
  rw [Matrix.transpose_mul]
  calc
    (polarB A)⁻¹ * (Y.transpose * X.transpose) * polarB A
      = (polarB A)⁻¹ * Y.transpose * (polarB A * (polarB A)⁻¹) *
          X.transpose * polarB A := by rw [polarB_mul]; simp [mul_assoc]
    _ = (polarB A)⁻¹ * Y.transpose * polarB A *
          ((polarB A)⁻¹ * X.transpose * polarB A) := by simp [mul_assoc]

lemma adjB_invol (A : AbelianVarietyOverNumberField)
    (X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) :
    adjB A (adjB A X) = X := by
  unfold adjB
  have hBinv_symm : ((polarB A)⁻¹).transpose = (polarB A)⁻¹ := by
    have h := congrArg Matrix.transpose (polarB_mul A)
    rw [Matrix.transpose_mul, polarB_symm, Matrix.transpose_one] at h
    have h2 := congrArg (· * (polarB A)⁻¹) h
    rw [mul_assoc, polarB_mul, mul_one, one_mul] at h2
    exact h2
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, polarB_symm, hBinv_symm]
  simp only [← mul_assoc, inv_mul_polarB, one_mul]
  rw [mul_assoc, inv_mul_polarB, mul_one]

lemma adjB_hodgeC (A : AbelianVarietyOverNumberField) :
    adjB A (hodgeC A) = -hodgeC A := by
  have h : (hodgeC A).transpose * riemannInvReal A + riemannInvReal A * hodgeC A =
      (0 : ℝ) • riemannInvReal A := by
    have h1 := congrArg (· * hodgeC A) (hodgeC_riemannInvReal A)
    rw [mul_assoc (_ * _) (hodgeC A) (hodgeC A), hodgeC_sq, mul_neg, mul_one] at h1
    rw [zero_smul, ← h1, add_neg_cancel]
  rw [adjB_of_gsp A h, zero_smul, zero_sub]
  simp [neg_mul, hodgeC_sq]

lemma adjB_mem_mtLie (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ} (hX : X ∈ mtLie A ℝ) :
    adjB A X ∈ mtLie A ℝ := by
  rcases mtLie_gsp A hg hX with ⟨c, hc⟩
  rw [adjB_of_gsp A hc]
  have hC : hodgeCGL A ∈ glZeroLocus ℝ (mtDefSet A) := by
    rw [glZeroLocus_mtDefSet]; exact hodgeCGL_mem_mt A
  have hconj : (-hodgeC A) * X * hodgeC A ∈ mtLie A ℝ :=
    algGrpLie_conj (containsDeligneTorus_mtDefSet A).1 hC hX
  exact (mtLie A ℝ).sub_mem ((mtLie A ℝ).smul_mem c (one_mem_mtLie_real A)) hconj

lemma trace_mul_adjB_pos (A : AbelianVarietyOverNumberField)
    {X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ} (hX : X ≠ 0) :
    0 < (X * adjB A X).trace := by
  have hB : (polarB A).IsHermitian := by simpa [Matrix.IsHermitian] using polarB_symm A
  let U : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ := (hB.eigenvectorUnitary : Matrix _ _ ℝ)
  let d : Fin (2 * A.g) → ℝ := hB.eigenvalues
  have hd_pos : ∀ i, 0 < d i := (polarB_posDef A).eigenvalues_pos
  have hU_mul : U * U.transpose = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hUt_mul : U.transpose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hspec : polarB A = U * Matrix.diagonal d * U.transpose := by
    have hs := hB.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hs
  have hBinv : (polarB A)⁻¹ = U * Matrix.diagonal (fun i => (d i)⁻¹) * U.transpose := by
    have hmul : polarB A * (U * Matrix.diagonal (fun i => (d i)⁻¹) * U.transpose) = 1 := by
      rw [hspec]
      have hdd : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases h : i = j
        · subst h; simp [mul_inv_cancel₀ (ne_of_gt (hd_pos i))]
        · simp [h]
      calc
        U * Matrix.diagonal d * U.transpose *
            (U * Matrix.diagonal (fun i => (d i)⁻¹) * U.transpose)
          = U * Matrix.diagonal d * (U.transpose * U) *
              Matrix.diagonal (fun i => (d i)⁻¹) * U.transpose := by simp [mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) * U.transpose := by
              rw [hUt_mul, mul_one]; simp [mul_assoc]
        _ = 1 := by rw [hdd, mul_one, hU_mul]
    have h := congrArg ((polarB A)⁻¹ * ·) hmul
    rw [← mul_assoc, inv_mul_polarB, one_mul, mul_one] at h
    exact h.symm
  let Y : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ := U.transpose * X * U
  have hY_ne : Y ≠ 0 := by
    intro h0
    apply hX
    calc
      X = (U * U.transpose) * X * (U * U.transpose) := by simp [hU_mul]
      _ = U * Y * U.transpose := by simp [Y, mul_assoc]
      _ = 0 := by simp [h0]
  have htr : (X * adjB A X).trace = ∑ i, ∑ j, (Y i j) ^ 2 * (d i * (d j)⁻¹) := by
    unfold adjB
    rw [hBinv, hspec]
    have hXeq : X = U * Y * U.transpose := by
      calc
        X = (U * U.transpose) * X * (U * U.transpose) := by simp [hU_mul]
        _ = U * Y * U.transpose := by simp [Y, mul_assoc]
    have hXteq : X.transpose = U * Y.transpose * U.transpose := by
      have := congrArg Matrix.transpose hXeq
      simpa [Matrix.transpose_mul, mul_assoc] using this
    have hprod : X * (U * Matrix.diagonal (fun i => (d i)⁻¹) * U.transpose * X.transpose *
        (U * Matrix.diagonal d * U.transpose)) =
        U * (Y * Matrix.diagonal (fun i => (d i)⁻¹) * Y.transpose * Matrix.diagonal d) *
          U.transpose := by
      nth_rw 1 [hXeq]
      rw [hXteq]
      have hsimp : ∀ M N : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ,
          M * U.transpose * (U * N) = M * N := fun M N => by
        rw [mul_assoc M, ← mul_assoc U.transpose, hUt_mul, one_mul]
      let D1 := Matrix.diagonal (fun i => (d i)⁻¹)
      let D2 := Matrix.diagonal d
      change U * Y * U.transpose * (U * D1 * U.transpose * (U * Y.transpose * U.transpose) *
        (U * D2 * U.transpose)) = U * (Y * D1 * Y.transpose * D2) * U.transpose
      have hcancel : ∀ M N : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ,
          M * U.transpose * (U * N) = M * N := fun M N => by
        rw [mul_assoc M, ← mul_assoc U.transpose, hUt_mul, one_mul]
      simp only [mul_assoc]
      simp only [← mul_assoc U.transpose U, hUt_mul, one_mul]
    rw [hprod, Matrix.trace_mul_cycle U _ U.transpose, hUt_mul, one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [htr]
  have hex : ∃ i₀ j₀, Y i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hY_ne (Matrix.ext hall)
  rcases hex with ⟨i₀, j₀, hij⟩
  have hnonneg : ∀ i j, 0 ≤ (Y i j) ^ 2 * (d i * (d j)⁻¹) := fun i j =>
    mul_nonneg (sq_nonneg _)
      (mul_nonneg (le_of_lt (hd_pos i)) (inv_nonneg.mpr (le_of_lt (hd_pos j))))
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ => hnonneg i₀ j)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (sq_pos_of_ne_zero hij)
        (mul_pos (hd_pos i₀) (inv_pos.mpr (hd_pos j₀)))⟩⟩

lemma adjB_mem_mtCommLie (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ} (hZ : Z ∈ mtCommLie A ℝ) :
    adjB A Z = -((-hodgeC A) * Z * hodgeC A) ∧ Z ∈ mtCommLie A ℝ := by
  refine Submodule.span_induction
    (p := fun W _ => adjB A W = -((-hodgeC A) * W * hodgeC A) ∧ W ∈ mtCommLie A ℝ)
    ?_ ?_ ?_ ?_ hZ
  · rintro _ ⟨X, hX, Y, hY, rfl⟩
    rcases mtLie_gsp A hg hX with ⟨cX, hcX⟩
    rcases mtLie_gsp A hg hY with ⟨cY, hcY⟩
    have hcomm : ⁅X, Y⁆.transpose * riemannInvReal A + riemannInvReal A * ⁅X, Y⁆ =
        (0 : ℝ) • riemannInvReal A := by
      have hXt : X.transpose * riemannInvReal A =
          cX • riemannInvReal A - riemannInvReal A * X := eq_sub_of_add_eq hcX
      have hYt : Y.transpose * riemannInvReal A =
          cY • riemannInvReal A - riemannInvReal A * Y := eq_sub_of_add_eq hcY
      change (X * Y - Y * X).transpose * riemannInvReal A +
        riemannInvReal A * (X * Y - Y * X) = 0 • riemannInvReal A
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul,
        mul_assoc Y.transpose, hXt, mul_sub, mul_smul_comm, ← mul_assoc Y.transpose, hYt,
        mul_assoc X.transpose, hYt, mul_sub, mul_smul_comm, ← mul_assoc X.transpose, hXt]
      simp only [zero_smul, sub_mul, mul_sub, smul_mul_assoc, mul_assoc]
      ext i j; simp; ring
    have heq : adjB A ⁅X, Y⁆ = -((-hodgeC A) * ⁅X, Y⁆ * hodgeC A) := by
      rw [adjB_of_gsp A hcomm, zero_smul, zero_sub]
    refine ⟨heq, Submodule.subset_span ⟨X, hX, Y, hY, rfl⟩⟩
  · exact ⟨by simp [adjB], (mtCommLie A ℝ).zero_mem⟩
  · intro a b _ _ ha hb
    refine ⟨?_, (mtCommLie A ℝ).add_mem ha.2 hb.2⟩
    rw [adjB_add, ha.1, hb.1, mul_add, add_mul, neg_add]
  · intro c a _ ha
    refine ⟨?_, (mtCommLie A ℝ).smul_mem c ha.2⟩
    rw [adjB_smul, ha.1, mul_smul_comm, smul_mul_assoc, smul_neg]

lemma adjB_closed_mtCommLie (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ} (hZ : Z ∈ mtCommLie A ℝ) :
    adjB A Z ∈ mtCommLie A ℝ := by
  rw [(adjB_mem_mtCommLie A hg hZ).1]
  apply (mtCommLie A ℝ).neg_mem
  have hC : hodgeCGL A ∈ glZeroLocus ℝ (mtDefSet A) := by
    rw [glZeroLocus_mtDefSet]; exact hodgeCGL_mem_mt A
  refine Submodule.span_induction
    (p := fun W _ => (-hodgeC A) * W * hodgeC A ∈ mtCommLie A ℝ) ?_
    (by simp)
    (fun a b _ _ ha hb => by
      simp only [mul_add, add_mul]; exact (mtCommLie A ℝ).add_mem ha hb)
    (fun c a _ ha => by
      simp only [mul_smul_comm, smul_mul_assoc]; exact (mtCommLie A ℝ).smul_mem c ha) hZ
  rintro _ ⟨X, hX, Y, hY, rfl⟩
  have hX' : (-hodgeC A) * X * hodgeC A ∈ mtLie A ℝ :=
    algGrpLie_conj (containsDeligneTorus_mtDefSet A).1 hC hX
  have hY' : (-hodgeC A) * Y * hodgeC A ∈ mtLie A ℝ :=
    algGrpLie_conj (containsDeligneTorus_mtDefSet A).1 hC hY
  have hbr : (-hodgeC A) * ⁅X, Y⁆ * hodgeC A =
      ⁅(-hodgeC A) * X * hodgeC A, (-hodgeC A) * Y * hodgeC A⁆ := by
    have hCC : hodgeC A * -hodgeC A = 1 := by rw [mul_neg, hodgeC_sq, neg_neg]
    change (-hodgeC A) * (X * Y - Y * X) * hodgeC A =
      (-hodgeC A) * X * hodgeC A * ((-hodgeC A) * Y * hodgeC A) -
      (-hodgeC A) * Y * hodgeC A * ((-hodgeC A) * X * hodgeC A)
    have h1 : (-hodgeC A) * X * hodgeC A * ((-hodgeC A) * Y * hodgeC A) =
        (-hodgeC A) * (X * Y) * hodgeC A := by
      calc
        (-hodgeC A) * X * hodgeC A * ((-hodgeC A) * Y * hodgeC A)
          = (-hodgeC A) * X * (hodgeC A * -hodgeC A) * Y * hodgeC A := by simp [mul_assoc]
        _ = (-hodgeC A) * (X * Y) * hodgeC A := by rw [hCC, mul_one]; simp [mul_assoc]
    have h2 : (-hodgeC A) * Y * hodgeC A * ((-hodgeC A) * X * hodgeC A) =
        (-hodgeC A) * (Y * X) * hodgeC A := by
      calc
        (-hodgeC A) * Y * hodgeC A * ((-hodgeC A) * X * hodgeC A)
          = (-hodgeC A) * Y * (hodgeC A * -hodgeC A) * X * hodgeC A := by simp [mul_assoc]
        _ = (-hodgeC A) * (Y * X) * hodgeC A := by rw [hCC, mul_one]; simp [mul_assoc]
    rw [h1, h2, mul_sub, sub_mul]
  rw [hbr]
  exact Submodule.subset_span ⟨_, hX', _, hY', rfl⟩

/-- Nondegeneracy of the trace form and Killing form on `mtCommLie A`. -/
lemma mtCommLie_center_trivial_real (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ} (hZ : Z ∈ mtCommLie A ℝ)
    (hcent : ∀ W ∈ mtCommLie A ℝ, ⁅Z, W⁆ = 0) : Z = 0 := by
  by_contra hne
  let Zs := adjB A Z
  have hZs_mem : Zs ∈ mtCommLie A ℝ := adjB_closed_mtCommLie A hg hZ
  have hZs_cent : ∀ X ∈ mtLie A ℝ, ⁅X, Zs⁆ ∈ mtCommLie A ℝ := fun X hX =>
    Submodule.subset_span ⟨X, hX, Zs, mtCommLie_le_mtLie A ℝ hZs_mem, rfl⟩
  -- For any X, Y ∈ mtLie A ℝ, tr(⁅X, Y⁆ * Zs) = tr(X * ⁅Y, Zs⁆)
  -- Show ⁅Y, Zs⁆ = 0 for all Y ∈ mtLie A ℝ:
  have hZs_cent_comm : ∀ W ∈ mtCommLie A ℝ, ⁅Zs, W⁆ = 0 := by
    intro W hW
    have h1 := hcent (adjB A W) (adjB_closed_mtCommLie A hg hW)
    have h2 := congrArg (adjB A) h1
    have hbr : adjB A ⁅Z, adjB A W⁆ = -⁅Zs, W⁆ := by
      change adjB A (Z * adjB A W - adjB A W * Z) = -(Zs * W - W * Zs)
      rw [show Z * adjB A W - adjB A W * Z = Z * adjB A W + (-1 : ℝ) • (adjB A W * Z) by
        simp [sub_eq_add_neg], adjB_add, adjB_smul, adjB_mul, adjB_mul, adjB_invol]
      change W * Zs + (-1 : ℝ) • (Zs * W) = -(Zs * W - W * Zs)
      ext i j; simp; ring
    rw [hbr, show adjB A 0 = 0 by simp [adjB]] at h2
    exact neg_eq_zero.mp h2
  have hY_Zs : ∀ Y ∈ mtLie A ℝ, ⁅Y, Zs⁆ = 0 := by
    intro Y hY
    have hmem : ⁅Y, Zs⁆ ∈ mtCommLie A ℝ := hZs_cent Y hY
    -- ⁅Y, Zs⁆ commutes with Zs, and so does adjB A ⁅Y, Zs⁆:
    have hU := adjB_closed_mtCommLie A hg hmem
    have htr : (⁅Y, Zs⁆ * adjB A ⁅Y, Zs⁆).trace = 0 := by
      let U := adjB A ⁅Y, Zs⁆
      have hUZs : ⁅Zs, U⁆ = 0 := hZs_cent_comm U hU
      have hcomm : Zs * U = U * Zs := sub_eq_zero.mp hUZs
      calc
        ((Y * Zs - Zs * Y) * U).trace
          = (Y * (Zs * U)).trace - (Zs * Y * U).trace := by
            rw [sub_mul, Matrix.trace_sub, mul_assoc]
        _ = (Y * (U * Zs)).trace - (Y * (U * Zs)).trace := by
            rw [hcomm, mul_assoc Zs Y U, Matrix.trace_mul_comm Zs (Y * U), mul_assoc]
        _ = 0 := sub_self _
    by_contra hne2
    exact ne_of_gt (trace_mul_adjB_pos A hne2) htr
  have htrZ : ∀ W ∈ mtCommLie A ℝ, (W * Zs).trace = 0 := by
    intro W hW
    refine Submodule.span_induction (p := fun V _ => (V * Zs).trace = 0) ?_
      (by simp)
      (fun a b _ _ ha hb => by rw [add_mul, Matrix.trace_add, ha, hb, add_zero])
      (fun c a _ ha => by rw [smul_mul_assoc, Matrix.trace_smul, ha, smul_zero]) hW
    rintro _ ⟨X, hX, Y, hY, rfl⟩
    have hYZ : Y * Zs = Zs * Y := sub_eq_zero.mp (hY_Zs Y hY)
    calc
      ((X * Y - Y * X) * Zs).trace
        = (X * (Y * Zs)).trace - (Y * X * Zs).trace := by
          rw [sub_mul, Matrix.trace_sub, mul_assoc]
      _ = (X * (Zs * Y)).trace - (X * (Zs * Y)).trace := by
          rw [hYZ, mul_assoc Y X Zs, Matrix.trace_mul_comm Y (X * Zs), mul_assoc]
      _ = 0 := sub_self _
  exact ne_of_gt (trace_mul_adjB_pos A hne) (htrZ Z hZ)

lemma killingForm_mtCommLie_real_pos (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {Z : mtCommLie A ℝ} (hZ : Z ≠ 0) :
    0 < LieModule.traceForm ℝ (mtCommLie A ℝ) (mtCommLie A ℝ)
      Z ⟨adjB A Z.1, adjB_closed_mtCommLie A hg Z.2⟩ := by
  let L := mtCommLie A ℝ
  -- Construct an orthonormal basis of L for ⟨X, Y⟩ = tr(X * adjB A Y)
  have hsymm : ∀ X Y : L, (X.1 * adjB A Y.1).trace = (Y.1 * adjB A X.1).trace := by
    intro X Y
    have h := Matrix.trace_transpose (X.1 * adjB A Y.1)
    have hBinv_symm : ((polarB A)⁻¹).transpose = (polarB A)⁻¹ := by
      have ht := congrArg Matrix.transpose (polarB_mul A)
      rw [Matrix.transpose_mul, polarB_symm, Matrix.transpose_one] at ht
      have h2 := congrArg (· * (polarB A)⁻¹) ht
      rw [mul_assoc, polarB_mul, mul_one, one_mul] at h2; exact h2
    have htr_eq : (X.1 * adjB A Y.1).transpose =
        polarB A * Y.1 * (polarB A)⁻¹ * X.1.transpose := by
      simp [adjB, Matrix.transpose_mul, polarB_symm, hBinv_symm, mul_assoc]
    rw [← h, htr_eq]
    calc
      (polarB A * Y.1 * (polarB A)⁻¹ * X.1.transpose).trace
        = (Y.1 * ((polarB A)⁻¹ * X.1.transpose * polarB A)).trace := by
          rw [show polarB A * Y.1 * (polarB A)⁻¹ * X.1.transpose =
            polarB A * (Y.1 * ((polarB A)⁻¹ * X.1.transpose)) by simp [mul_assoc],
            Matrix.trace_mul_comm (polarB A) _]
          simp [mul_assoc]
      _ = (Y.1 * adjB A X.1).trace := rfl
  -- Gram-Schmidt orthonormal basis of L
  have honb : ∃ (m : ℕ) (e : Module.Basis (Fin m) ℝ L),
      ∀ i j, ((e i).1 * adjB A (e j).1).trace = if i = j then 1 else 0 := by
    have hgs : ∀ (k : ℕ) (S : Submodule ℝ L), Module.finrank ℝ S = k →
        ∃ e : Module.Basis (Fin k) ℝ S,
          ∀ i j, (((e i).1 : L).1 * adjB A ((e j).1 : L).1).trace =
            if i = j then 1 else 0 := by
      intro k
      induction k with
      | zero =>
        intro S hS
        have : Subsingleton S := Module.finrank_zero_iff.mp hS
        refine ⟨(Module.Basis.empty S).reindex (Equiv.equivOfIsEmpty PEmpty.{1} (Fin 0)), ?_⟩
        intro i; exact Fin.elim0 i
      | succ k ih =>
        intro S hS
        have hne : S ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hS; omega
        rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v₀, hv₀S, hv₀⟩
        have hnorm_pos : 0 < (v₀.1 * adjB A v₀.1).trace :=
          trace_mul_adjB_pos A (fun h => hv₀ (Subtype.ext h))
        let c : ℝ := (Real.sqrt (v₀.1 * adjB A v₀.1).trace)⁻¹
        let u : S := ⟨c • v₀, S.smul_mem c hv₀S⟩
        have huu : ((u.1 : L).1 * adjB A (u.1 : L).1).trace = 1 := by
          change ((c • v₀.1) * adjB A (c • v₀.1)).trace = 1
          rw [adjB_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul,
            smul_eq_mul]
          simp only [c, ← mul_inv, Real.mul_self_sqrt (le_of_lt hnorm_pos),
            inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
        let φ : S →ₗ[ℝ] ℝ :=
          { toFun := fun w => ((w.1 : L).1 * adjB A (u.1 : L).1).trace
            map_add' := fun a b => by
              change ((a.1.1 + b.1.1) * _).trace = _
              rw [add_mul, Matrix.trace_add]
            map_smul' := fun r a => by
              change ((r • a.1.1) * _).trace = _
              rw [smul_mul_assoc, Matrix.trace_smul, RingHom.id_apply] }
        let T : Submodule ℝ S := LinearMap.ker φ
        have hcompl : ∀ w : S, w - φ w • u ∈ T := by
          intro w; change φ (w - φ w • u) = 0
          simp [map_sub, map_smul, φ, huu]
        have hdisj : Disjoint (Submodule.span ℝ {u}) T := by
          rw [Submodule.disjoint_def]
          intro w hwu hwT
          rcases Submodule.mem_span_singleton.mp hwu with ⟨r, rfl⟩
          have : φ (r • u) = 0 := hwT
          have hr : r = 0 := by simpa [map_smul, φ, huu] using this
          simp [hr]
        have hsup : Submodule.span ℝ {u} ⊔ T = ⊤ := by
          rw [eq_top_iff]
          intro w _
          have hw : w = φ w • u + (w - φ w • u) := by abel
          rw [hw]
          exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
            (hcompl w)
        have hu_ne : u ≠ 0 := by intro h0; simp [h0, adjB] at huu
        have hdimT : Module.finrank ℝ T = k := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {u}) T
          rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero,
            finrank_span_singleton hu_ne, hS] at h1
          omega
        let T' : Submodule ℝ L := Submodule.map S.subtype T
        have hT'_equiv : T ≃ₗ[ℝ] T' :=
          LinearEquiv.ofInjective S.subtype Subtype.val_injective |> fun _ =>
            Submodule.equivMapOfInjective S.subtype Subtype.val_injective T
        have hdimT' : Module.finrank ℝ T' = k := by
          rw [← hT'_equiv.finrank_eq, hdimT]
        rcases ih T' hdimT' with ⟨eT, heT⟩
        let vec : Fin (k + 1) → S :=
          Fin.cases u (fun i => ⟨(eT i).1, by
            rcases (eT i).2 with ⟨w, _, hw⟩; rw [← hw]; exact w.2⟩)
        have horth : ∀ i j : Fin (k + 1),
            (((vec i).1 : L).1 * adjB A ((vec j).1 : L).1).trace =
              if i = j then 1 else 0 := by
          intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · refine Fin.cases ?_ (fun j' => ?_) j
            · simp [vec, huu]
            · simp only [Fin.succ_ne_zero _ |>.symm, ↓reduceIte, vec,
                Fin.cases_zero, Fin.cases_succ]
              rw [hsymm]
              rcases (eT j').2 with ⟨w, hwT, hw⟩
              have : φ w = 0 := hwT
              have hweq : (w.1 : L).1 = ((eT j').1 : L).1 := congrArg Subtype.val hw
              rw [← hweq]; exact this
          · refine Fin.cases ?_ (fun j' => ?_) j
            · simp only [Fin.succ_ne_zero, ↓reduceIte, vec, Fin.cases_zero, Fin.cases_succ]
              rcases (eT i').2 with ⟨w, hwT, hw⟩
              have : φ w = 0 := hwT
              have hweq : (w.1 : L).1 = ((eT i').1 : L).1 := congrArg Subtype.val hw
              rw [← hweq]; exact this
            · simpa [vec, Fin.succ_inj] using heT i' j'
        have hli : LinearIndependent ℝ vec := by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          have hval : ∑ j, g j • ((vec j).1 : L).1 = 0 := by
            ext p q
            have hpq := congrArg (fun w : S => w.1.1 p q) hg
            have hsum_pq : ∀ s : Finset (Fin (k + 1)),
                ((∑ j ∈ s, g j • vec j : S).1 : L).1 p q =
                  ∑ j ∈ s, g j * ((vec j).1 : L).1 p q := fun s => by
              induction s using Finset.induction_on with
              | empty => rfl
              | @insert a s ha ihs =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ihs]; rfl
            change (∑ j, g j • vec j).1.1 p q = 0 at hpq
            rw [hsum_pq] at hpq
            simpa [Matrix.sum_apply, Matrix.smul_apply] using hpq
          have h0 := congrArg (fun M => (M * adjB A ((vec i).1 : L).1).trace) hval
          simp only [Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul,
            smul_eq_mul, horth, zero_mul, Matrix.trace_zero, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
          exact h0
        have hcard : Fintype.card (Fin (k + 1)) = Module.finrank ℝ S :=
          (Fintype.card_fin (k + 1)).trans hS.symm
        refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hcard, fun i j => ?_⟩
        simp only [coe_basisOfLinearIndependentOfCardEqFinrank]; exact horth i j
    rcases hgs (Module.finrank ℝ L) ⊤ (@finrank_top ℝ L _ _ _) with ⟨e, he⟩
    let eL : Module.Basis (Fin (Module.finrank ℝ L)) ℝ L :=
      e.map (Submodule.topEquiv (R := ℝ) (M := L))
    exact ⟨Module.finrank ℝ L, eL, fun i j => he i j⟩
  rcases honb with ⟨m, e, he⟩
  let Zs : L := ⟨adjB A Z.1, adjB_closed_mtCommLie A hg Z.2⟩
  let adZ : Module.End ℝ L := LieModule.toEnd ℝ L L Z
  let adZs : Module.End ℝ L := LieModule.toEnd ℝ L L Zs
  have hadj : ∀ X Y : L, ((adZ X).1 * adjB A Y.1).trace =
      (X.1 * adjB A (adZs Y).1).trace := by
    intro X Y
    have h1 : (adZ X).1 = Z.1 * X.1 - X.1 * Z.1 := rfl
    have h2 : adjB A (adZs Y).1 = adjB A Y.1 * Z.1 - Z.1 * adjB A Y.1 := by
      change adjB A (Zs.1 * Y.1 - Y.1 * Zs.1) = _
      rw [show Zs.1 * Y.1 - Y.1 * Zs.1 = Zs.1 * Y.1 + (-1 : ℝ) • (Y.1 * Zs.1) by
        simp [sub_eq_add_neg], adjB_add, adjB_smul, adjB_mul, adjB_mul, adjB_invol A Z.1]
      ext i j; simp; ring
    rw [h1, h2, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      mul_assoc Z.1 X.1, Matrix.trace_mul_comm Z.1 (X.1 * adjB A Y.1),
      ← mul_assoc X.1 (adjB A Y.1) Z.1, mul_assoc X.1 Z.1 (adjB A Y.1)]
  have hrepr : ∀ (w : L) (i : Fin m), e.repr w i = (w.1 * adjB A (e i).1).trace := by
    intro w i
    have hw := e.sum_repr w
    have h := congrArg (fun u : L => (u.1 * adjB A (e i).1).trace) hw
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_mul,
      smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, he,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hkill : LieModule.traceForm ℝ L L Z Zs =
      ∑ i : Fin m, ∑ j : Fin m, (e.repr (adZ (e j)) i) ^ 2 := by
    change LinearMap.trace ℝ L (adZ ∘ₗ adZs) = _
    rw [LinearMap.trace_eq_matrix_trace ℝ e (adZ ∘ₗ adZs), LinearMap.toMatrix_comp e e e]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, LinearMap.toMatrix_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : e.repr (adZs (e i)) j = e.repr (adZ (e j)) i := by
      rw [hrepr, hrepr, hsymm (adZs (e i)) (e j), ← hadj]
    rw [hji, sq]
  rw [hkill]
  have hnotcent : ∃ j : Fin m, adZ (e j) ≠ 0 := by
    by_contra hall; push Not at hall
    have hcent : ∀ W ∈ mtCommLie A ℝ, ⁅Z.1, W⁆ = 0 := by
      intro W hW
      let w : L := ⟨W, hW⟩
      have hadw : adZ w = 0 := by
        rw [← e.sum_repr w, map_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hall j, smul_zero]
      exact congrArg Subtype.val hadw
    exact hZ (Subtype.ext (mtCommLie_center_trivial_real A hg Z.2 hcent))
  rcases hnotcent with ⟨j₀, hj₀⟩
  have hex_i : ∃ i₀ : Fin m, e.repr (adZ (e j₀)) i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hj₀ (e.repr.injective (by ext i; simp [hall i]))
  rcases hex_i with ⟨i₀, hi₀⟩
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hi₀⟩⟩

/-- Base-change basis of `mtCommLie A R` from a `ℚ`-basis of `mtCommLie A ℚ`. -/
noncomputable def mtCommLieBasisMap (A : AbelianVarietyOverNumberField)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ (mtCommLie A ℚ))
    (R : Type) [Field R] [Algebra ℚ R] :
    Module.Basis ι R (mtCommLie A R) := by
  let v : ι → mtCommLie A R := fun i =>
    ⟨(b i).1.map (algebraMap ℚ R), mtCommLie_map A (Algebra.ofId ℚ R) (b i).2⟩
  have hli : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    let bR := Module.Basis.ofVectorSpace ℚ R
    have hcoeff : ∀ α i, bR.repr (r i) α = 0 := by
      intro α
      have h0 : ∑ i, bR.repr (r i) α • b i = 0 := by
        apply Subtype.ext
        ext p q
        have hval0 : (∑ i, r i • (v i).1) p q = 0 := by
          have h00 : (∑ i, r i • v i).1 = 0 := congrArg Subtype.val hr
          rw [AddSubmonoidClass.coe_finsetSum] at h00
          exact congrFun (congrFun h00 p) q
        have hpq := congrArg (fun x : R => bR.repr x α) hval0
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, v, Matrix.map_apply,
          map_zero, map_sum, Finsupp.zero_apply, Finsupp.coe_finsetSum, Finset.sum_apply] at hpq
        have hpq' : ∑ i, (b i).1 p q * bR.repr (r i) α = 0 := by
          rw [← hpq]; refine Finset.sum_congr rfl fun i _ => ?_
          have hs : r i * algebraMap ℚ R ((b i).1 p q) = (b i).1 p q • r i := by
            rw [mul_comm, Algebra.smul_def]
          rw [hs, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hcoe : (∑ i, bR.repr (r i) α • b i).1 = ∑ i, bR.repr (r i) α • (b i).1 :=
          AddSubmonoidClass.coe_finsetSum _ _
        rw [hcoe]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans hpq'
      exact Fintype.linearIndependent_iff.mp b.linearIndependent _ h0
    intro i
    exact bR.repr.injective (by ext α; simp [hcoeff α i])
  have hspan : ⊤ ≤ Submodule.span R (Set.range v) := by
    rintro ⟨W, hW⟩ _
    have hWs : W ∈ (mtCommLie A R).toSubmodule := hW
    rw [mtCommLie_eq_span_rat A R] at hWs
    have hsub : ∀ U ∈ Submodule.span R
        ((fun Z : Matrix _ _ ℚ => Z.map (algebraMap ℚ R)) ''
          (mtCommLie A ℚ : Set (Matrix _ _ ℚ))),
        ∃ hU : U ∈ mtCommLie A R,
          (⟨U, hU⟩ : mtCommLie A R) ∈ Submodule.span R (Set.range v) := by
      intro U hU
      refine Submodule.span_induction
        (p := fun U _ => ∃ hU : U ∈ mtCommLie A R,
          (⟨U, hU⟩ : mtCommLie A R) ∈ Submodule.span R (Set.range v)) ?_
        ⟨(mtCommLie A R).zero_mem, Submodule.zero_mem _⟩
        (fun x y _ _ ⟨hx, hxs⟩ ⟨hy, hys⟩ =>
          ⟨(mtCommLie A R).add_mem hx hy, Submodule.add_mem _ hxs hys⟩)
        (fun c x _ ⟨hx, hxs⟩ =>
          ⟨(mtCommLie A R).smul_mem c hx, Submodule.smul_mem _ c hxs⟩) hU
      rintro _ ⟨Z, hZ, rfl⟩
      refine ⟨mtCommLie_map A (Algebra.ofId ℚ R) hZ, ?_⟩
      have hZeq := b.sum_repr ⟨Z, hZ⟩
      have hval : (⟨Z.map (algebraMap ℚ R), mtCommLie_map A (Algebra.ofId ℚ R) hZ⟩ :
          mtCommLie A R) = ∑ i, algebraMap ℚ R (b.repr ⟨Z, hZ⟩ i) • v i := by
        apply Subtype.ext
        have h1 := congrArg (fun u : mtCommLie A ℚ => u.1.map (algebraMap ℚ R)) hZeq.symm
        ext p q
        have hpq := congrFun (congrFun h1 p) q
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.map_apply,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at hpq ⊢
        exact hpq
      rw [hval]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rcases hsub W hWs with ⟨_, hmem⟩
    exact hmem
  exact Module.Basis.mk hli hspan

lemma killingForm_basis_map (A : AbelianVarietyOverNumberField)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ (mtCommLie A ℚ))
    (R : Type) [Field R] [Algebra ℚ R] (i j : ι) :
    LieModule.traceForm R (mtCommLie A R) (mtCommLie A R)
      (mtCommLieBasisMap A b R i) (mtCommLieBasisMap A b R j) =
    algebraMap ℚ R (LieModule.traceForm ℚ (mtCommLie A ℚ) (mtCommLie A ℚ) (b i) (b j)) := by
  let bR := mtCommLieBasisMap A b R
  have hval : ∀ k, (bR k).1 = (b k).1.map (algebraMap ℚ R) := fun k => by
    change (mtCommLieBasisMap A b R k).1 = _; unfold mtCommLieBasisMap; rw [Module.Basis.mk_apply]
  have had_repr : ∀ p q r : ι,
      bR.repr ⁅bR p, bR q⁆ r = algebraMap ℚ R (b.repr ⁅b p, b q⁆ r) := by
    intro p q r
    have hbr : ⁅bR p, bR q⁆ = ∑ s, algebraMap ℚ R (b.repr ⁅b p, b q⁆ s) • bR s := by
      apply Subtype.ext
      have h1 : (∑ s, b.repr ⁅b p, b q⁆ s • (b s).1) = (⁅b p, b q⁆ : mtCommLie A ℚ).1 := by
        have hs := congrArg Subtype.val (b.sum_repr ⁅b p, b q⁆)
        rwa [AddSubmonoidClass.coe_finsetSum] at hs
      have h2 : (⁅bR p, bR q⁆ : mtCommLie A R).1 =
          (⁅b p, b q⁆ : mtCommLie A ℚ).1.map (algebraMap ℚ R) := by
        ext u v
        change ((bR p).1 * (bR q).1 - (bR q).1 * (bR p).1) u v =
          algebraMap ℚ R (((b p).1 * (b q).1 - (b q).1 * (b p).1) u v)
        simp only [hval, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply,
          map_sub, map_sum, map_mul]
      rw [h2, ← h1, AddSubmonoidClass.coe_finsetSum]
      ext u v
      simp only [SetLike.val_smul, hval, Matrix.map_apply, Matrix.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    rw [hbr, map_sum]
    simp [bR.repr_self, Finsupp.single_apply]
  change LinearMap.trace R _ ((LieModule.toEnd R _ _ (bR i)).comp
      (LieModule.toEnd R _ _ (bR j))) =
    algebraMap ℚ R (LinearMap.trace ℚ _ ((LieModule.toEnd ℚ _ _ (b i)).comp
      (LieModule.toEnd ℚ _ _ (b j))))
  rw [LinearMap.trace_eq_matrix_trace R bR, LinearMap.trace_eq_matrix_trace ℚ b,
    LinearMap.toMatrix_comp bR bR bR, LinearMap.toMatrix_comp b b b]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, LinearMap.toMatrix_apply,
    LieModule.toEnd_apply_apply, had_repr, map_sum, map_mul]

lemma isKilling_mtCommLie (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    (R : Type) [Field R] [Algebra ℚ R] :
    LieAlgebra.IsKilling R (mtCommLie A R) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ (mtCommLie A ℚ)
  let M : Matrix _ _ ℚ := fun i j =>
    LieModule.traceForm ℚ (mtCommLie A ℚ) (mtCommLie A ℚ) (b i) (b j)
  have hdet_ne : M.det ≠ 0 := by
    intro hdet
    have hdetR : (M.map (algebraMap ℚ ℝ)).det = 0 := by
      change ((algebraMap ℚ ℝ).mapMatrix M).det = 0
      rw [← RingHom.map_det, hdet, map_zero]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetR with ⟨v, hv, hMv⟩
    let bR := mtCommLieBasisMap A b ℝ
    let Z : mtCommLie A ℝ := ∑ j, v j • bR j
    have hZ : Z ≠ 0 := by
      intro h0
      apply hv
      ext j
      have := congrArg (fun u => bR.repr u j) h0
      simpa [Z, LinearEquiv.map_smul, bR.repr_self, Finsupp.single_apply] using this
    have hkill0 : ∀ W : mtCommLie A ℝ,
        LieModule.traceForm ℝ (mtCommLie A ℝ) (mtCommLie A ℝ) Z W = 0 := by
      intro W
      rw [← bR.sum_repr W, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hlin : LieModule.traceForm ℝ (mtCommLie A ℝ) (mtCommLie A ℝ) Z (bR i) =
          ∑ j, v j * LieModule.traceForm ℝ (mtCommLie A ℝ) (mtCommLie A ℝ) (bR j) (bR i) := by
        change (LieModule.traceForm ℝ (mtCommLie A ℝ) (mtCommLie A ℝ) (∑ j, v j • bR j)) (bR i) = _
        rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [map_smul, smul_eq_mul, hlin]
      rw [mul_eq_zero]; right
      have hi : ∑ j, algebraMap ℚ ℝ (M i j) * v j = 0 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using congrFun hMv i
      rw [← hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [killingForm_basis_map A b ℝ j i]
      have hsym : M i j = M j i :=
        LieModule.traceForm_comm ℚ (mtCommLie A ℚ) (mtCommLie A ℚ) (b i) (b j)
      rw [hsym, mul_comm]
    exact ne_of_gt (killingForm_mtCommLie_real_pos A hg hZ) (hkill0 _)
  refine ⟨eq_bot_iff.mpr fun Z hZ_mem => ?_⟩
  have hZ : LieModule.traceForm R (mtCommLie A R) (mtCommLie A R) Z = 0 := by
    have hm : Z ∈ (LieIdeal.killingCompl R (mtCommLie A R) ⊤ :
        Submodule R (mtCommLie A R)) := hZ_mem
    rwa [LieIdeal.coe_killingCompl_top, LinearMap.mem_ker] at hm
  let bR := mtCommLieBasisMap A b R
  let v := fun j => bR.repr Z j
  have hMv : (M.map (algebraMap ℚ R)).mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    have hi : LieModule.traceForm R (mtCommLie A R) (mtCommLie A R) Z (bR i) = 0 := by
      have := LinearMap.congr_fun hZ (bR i)
      exact this
    have hi' : ∑ j, bR.repr Z j *
        algebraMap ℚ R (LieModule.traceForm ℚ (mtCommLie A ℚ) (mtCommLie A ℚ) (b j) (b i)) = 0 := by
      rw [← hi]
      have htf : LieModule.traceForm R (mtCommLie A R) (mtCommLie A R) Z (bR i) =
          (LieModule.traceForm R (mtCommLie A R) (mtCommLie A R)
            (∑ j, bR.repr Z j • bR j)) (bR i) := by rw [bR.sum_repr Z]
      rw [htf, map_sum, LinearMap.sum_apply]
      refine (Finset.sum_congr rfl fun j _ => ?_).symm
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, killingForm_basis_map A b R]
    replace hi := hi'
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsym : M i j = M j i :=
      LieModule.traceForm_comm ℚ (mtCommLie A ℚ) (mtCommLie A ℚ) (b i) (b j)
    change algebraMap ℚ R (M i j) * bR.repr Z j = _
    rw [hsym, mul_comm]
  have hdetR : (M.map (algebraMap ℚ R)).det ≠ 0 := by
    change ((algebraMap ℚ R).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    intro h0
    exact hdet_ne ((injective_iff_map_eq_zero (algebraMap ℚ R)).mp
      (algebraMap ℚ R).injective _ h0)
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetR hMv
  rw [← bR.sum_repr Z]
  exact Finset.sum_eq_zero fun j _ => by
    have : v j = 0 := congrFun hv0 j
    simp [v, this]

/-- Reductive decomposition `g_R = z(g_R) ⊕ h_R` (in particular for `R = ℝ`). -/
lemma mtLie_decomp_real (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ} (hX : X ∈ mtLie A ℝ) :
    ∃ Zc ∈ mtLie A ℝ, ∃ Xh ∈ mtCommLie A ℝ,
      X = Zc + Xh ∧ (∀ Y ∈ mtLie A ℝ, ⁅Zc, Y⁆ = 0) ∧
      (X = -adjB A X → Zc = -adjB A Zc ∧ Xh = -adjB A Xh) := by
  classical
  let L := mtCommLie A ℝ
  have : LieAlgebra.IsKilling ℝ L := isKilling_mtCommLie A hg ℝ
  -- Use the linear functional W ↦ killingForm_extension: ad(X)|_L is a derivation of L,
  -- or simpler: take the trace-form projection onto L!
  let b := Module.Basis.ofVectorSpace ℝ L
  let G : Matrix _ _ ℝ := fun i j => ((b i).1 * (b j).1).trace
  have hG_det : G.det ≠ 0 := by
    intro hdet
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv, hGv⟩
    let U : L := ∑ j, v j • b j
    have hU : U ≠ 0 := fun h0 => hv (by
      ext j; simpa [U, b.repr_self, Finsupp.single_apply] using congrArg (fun w => b.repr w j) h0)
    have htr0 : ∀ W : L, (U.1 * W.1).trace = 0 := by
      intro W
      have hWsum : W.1 = ∑ i, b.repr W i • (b i).1 := by
        have hs := congrArg Subtype.val (b.sum_repr W).symm
        rwa [AddSubmonoidClass.coe_finsetSum] at hs
      rw [hWsum, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_eq_zero]; right
      have hi : ∑ j, ((b i).1 * (b j).1).trace * v j = 0 := by
        simpa [Matrix.mulVec, dotProduct, G] using congrFun hGv i
      rw [show U.1 = ∑ j, v j • (b j).1 from AddSubmonoidClass.coe_finsetSum _ _,
        Matrix.sum_mul, Matrix.trace_sum, ← hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, mul_comm]
    exact ne_of_gt (trace_mul_adjB_pos A (fun h => hU (Subtype.ext h)))
      (htr0 ⟨adjB A U.1, adjB_closed_mtCommLie A hg U.2⟩)
  let rhs := fun i => ((b i).1 * X).trace
  let coeff := G⁻¹.mulVec rhs
  have hGcoeff : G.mulVec coeff = rhs := by
    simp [coeff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG_det.isUnit]
  let Xh : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ := (∑ j, coeff j • b j).1
  have hXh_mem : Xh ∈ mtCommLie A ℝ := (∑ j, coeff j • b j).2
  let Zc := X - Xh
  have hZc_mem : Zc ∈ mtLie A ℝ := (mtLie A ℝ).sub_mem hX (mtCommLie_le_mtLie A ℝ hXh_mem)
  have horth : ∀ W ∈ mtCommLie A ℝ, (W * Zc).trace = 0 := by
    intro W hW
    let w : L := ⟨W, hW⟩
    have hbi : ∀ i, ((b i).1 * Zc).trace = 0 := by
      intro i
      have hi := congrFun hGcoeff i
      simp only [Zc, mul_sub, Matrix.trace_sub]
      have hi' : ∑ j, ((b i).1 * (b j).1).trace * coeff j = ((b i).1 * X).trace := by
        simpa [Matrix.mulVec, dotProduct, G, rhs] using hi
      have hsum_xh : Xh = ∑ j, coeff j • (b j).1 := AddSubmonoidClass.coe_finsetSum _ _
      rw [sub_eq_zero, ← hi', hsum_xh, Matrix.mul_sum, Matrix.trace_sum]
      refine (Finset.sum_congr rfl fun j _ => ?_).symm
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_comm]
    have hw1 : W = ∑ i, b.repr w i • (b i).1 := by
      have hs : W = (∑ i, b.repr w i • b i).1 := congrArg Subtype.val (b.sum_repr w).symm
      rwa [AddSubmonoidClass.coe_finsetSum] at hs
    rw [hw1, Matrix.sum_mul, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_mul_assoc, Matrix.trace_smul, hbi i, smul_zero]
  have hcent : ∀ Y ∈ mtLie A ℝ, ⁅Zc, Y⁆ = 0 := by
    intro Y hY
    have hbr_mem : ⁅Zc, Y⁆ ∈ mtCommLie A ℝ := Submodule.subset_span ⟨Zc, hZc_mem, Y, hY, rfl⟩
    by_contra hne
    have hU_mem : adjB A ⁅Zc, Y⁆ ∈ mtCommLie A ℝ := adjB_closed_mtCommLie A hg hbr_mem
    have hW_mem : ⁅Y, adjB A ⁅Zc, Y⁆⁆ ∈ mtCommLie A ℝ :=
      Submodule.subset_span ⟨Y, hY, _, mtCommLie_le_mtLie A ℝ hU_mem, rfl⟩
    have h0 := horth _ hW_mem
    have heq : (⁅Y, adjB A ⁅Zc, Y⁆⁆ * Zc).trace = (⁅Zc, Y⁆ * adjB A ⁅Zc, Y⁆).trace := by
      let U := adjB A ⁅Zc, Y⁆
      change ((Y * U - U * Y) * Zc).trace = ((Zc * Y - Y * Zc) * U).trace
      simp only [sub_mul, Matrix.trace_sub]
      have h1 : (Y * U * Zc).trace = (Zc * Y * U).trace := by
        rw [Matrix.trace_mul_comm (Y * U) Zc, mul_assoc]
      have h2 : (U * Y * Zc).trace = (Y * Zc * U).trace := by
        rw [mul_assoc U Y Zc, Matrix.trace_mul_comm U (Y * Zc)]
      rw [h1, h2]
    rw [heq] at h0
    exact ne_of_gt (trace_mul_adjB_pos A hne) h0
  refine ⟨Zc, hZc_mem, Xh, hXh_mem, by simp [Zc], hcent, ?_⟩
  intro hskew
  have horth_diff : ∀ W ∈ mtCommLie A ℝ, (W * (Xh + adjB A Xh)).trace = 0 := by
    intro W hW
    have h1 : Zc + adjB A Zc = -(Xh + adjB A Xh) := by
      have : X + adjB A X = 0 := by nth_rw 1 [hskew]; simp
      have hXeq : X = Zc + Xh := by simp [Zc]
      rw [hXeq, adjB_add] at this
      ext i j
      have hij := congrFun (congrFun this i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
      linarith
    have h2 : (W * (Zc + adjB A Zc)).trace = 0 := by
      rw [mul_add, Matrix.trace_add, horth W hW, zero_add]
      have htr : (W * adjB A Zc).trace = (adjB A W * Zc).trace := by
        have ht := Matrix.trace_transpose (W * adjB A Zc)
        have hBinv_symm : ((polarB A)⁻¹).transpose = (polarB A)⁻¹ := by
          have hp := congrArg Matrix.transpose (polarB_mul A)
          rw [Matrix.transpose_mul, polarB_symm, Matrix.transpose_one] at hp
          have hq := congrArg (· * (polarB A)⁻¹) hp
          rw [mul_assoc, polarB_mul, mul_one, one_mul] at hq; exact hq
        rw [← ht]
        simp only [adjB, Matrix.transpose_mul, polarB_symm, hBinv_symm,
          Matrix.transpose_transpose]
        have hassoc : polarB A * (Zc * (polarB A)⁻¹) * W.transpose =
            polarB A * (Zc * ((polarB A)⁻¹ * W.transpose)) := by simp [mul_assoc]
        rw [hassoc, Matrix.trace_mul_comm (polarB A)]
        simp only [mul_assoc]
        rw [Matrix.trace_mul_comm Zc]
        simp [mul_assoc]
      rw [htr]
      exact horth _ (adjB_closed_mtCommLie A hg hW)
    rw [h1, mul_neg, Matrix.trace_neg, neg_eq_zero] at h2
    exact h2
  have hXh_skew : Xh + adjB A Xh = 0 := by
    by_contra hne
    have hmem : Xh + adjB A Xh ∈ mtCommLie A ℝ :=
      (mtCommLie A ℝ).add_mem hXh_mem (adjB_closed_mtCommLie A hg hXh_mem)
    have h0 := horth_diff _ (adjB_closed_mtCommLie A hg hmem)
    rw [Matrix.trace_mul_comm] at h0
    exact ne_of_gt (trace_mul_adjB_pos A hne) h0
  have hXh_eq : Xh = -adjB A Xh := eq_neg_of_add_eq_zero_left hXh_skew
  refine ⟨?_, hXh_eq⟩
  have hadj_sub : adjB A (X - Xh) = adjB A X - adjB A Xh := by
    rw [sub_eq_add_neg, show -Xh = (-1 : ℝ) • Xh by simp, adjB_add, adjB_smul]
    simp [sub_eq_add_neg]
  change X - Xh = -adjB A (X - Xh)
  rw [hadj_sub, neg_sub, sub_eq_add_neg]
  conv_lhs => rw [hskew, hXh_eq]
  abel

/-- Complex Hermitian polarization `B_ℂ` and `B_ℂ`-adjoint on `M_{2g}(ℂ)`. -/
noncomputable def polarBC (A : AbelianVarietyOverNumberField) :
    Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ :=
  (polarB A).map Complex.ofRealHom

noncomputable def polarBCInv (A : AbelianVarietyOverNumberField) :
    Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ :=
  ((polarB A)⁻¹).map Complex.ofRealHom

lemma polarBC_mul_inv (A : AbelianVarietyOverNumberField) :
    polarBC A * polarBCInv A = 1 := by
  rw [polarBC, polarBCInv, ← Matrix.map_mul, polarB_mul]
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma polarBCInv_mul (A : AbelianVarietyOverNumberField) :
    polarBCInv A * polarBC A = 1 := by
  rw [polarBC, polarBCInv, ← Matrix.map_mul, inv_mul_polarB]
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma polarBC_hermitian (A : AbelianVarietyOverNumberField) :
    (polarBC A).conjTranspose = polarBC A := by
  ext i j
  have h := congrFun (congrFun (polarB_symm A) i) j
  simp only [polarBC, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.star_def, Complex.conj_ofReal]
  exact congrArg _ h

noncomputable def adjBC (A : AbelianVarietyOverNumberField)
    (X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) :
    Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ :=
  polarBCInv A * X.conjTranspose * polarBC A

lemma adjBC_re_im (A : AbelianVarietyOverNumberField)
    (X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) :
    adjBC A X = (adjB A (fun i j => (X i j).re)).map Complex.ofRealHom -
      Complex.I • (adjB A (fun i j => (X i j).im)).map Complex.ofRealHom := by
  let U : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ := fun i j => (X i j).re
  let V : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ := fun i j => (X i j).im
  have hXct : X.conjTranspose = U.transpose.map Complex.ofRealHom -
      Complex.I • V.transpose.map Complex.ofRealHom := by
    ext i j; apply Complex.ext
    · change (star (X j i)).re = U j i - (Complex.I * (V j i : ℂ)).re; simp [U, V]
    · change (star (X j i)).im = 0 - (Complex.I * (V j i : ℂ)).im; simp [V]
  unfold adjBC adjB polarBC polarBCInv
  rw [hXct, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  ext i j; simp [U, V, Matrix.mul_apply]

lemma adjBC_closed_mtCommLie (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ} (hZ : Z ∈ mtCommLie A ℂ) :
    adjBC A Z ∈ mtCommLie A ℂ := by
  rcases mtCommLie_complex_re_im A hZ with ⟨hre, him⟩
  let rToC : ℝ →ₐ[ℚ] ℂ :=
    { toRingHom := Complex.ofRealHom
      commutes' := fun _ => rfl }
  rw [adjBC_re_im]
  exact (mtCommLie A ℂ).sub_mem
    (mtCommLie_map A rToC (adjB_closed_mtCommLie A hg hre))
    ((mtCommLie A ℂ).smul_mem Complex.I
      (mtCommLie_map A rToC (adjB_closed_mtCommLie A hg him)))

lemma adjBC_add (A : AbelianVarietyOverNumberField)
    (X Y : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) :
    adjBC A (X + Y) = adjBC A X + adjBC A Y := by
  simp [adjBC, Matrix.conjTranspose_add, mul_add, add_mul]

lemma adjBC_smul (A : AbelianVarietyOverNumberField) (c : ℂ)
    (X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) :
    adjBC A (c • X) = star c • adjBC A X := by
  simp [adjBC, Matrix.conjTranspose_smul]
lemma adjBC_mul (A : AbelianVarietyOverNumberField)
    (X Y : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) :
    adjBC A (X * Y) = adjBC A Y * adjBC A X := by
  unfold adjBC
  rw [Matrix.conjTranspose_mul]
  calc
    polarBCInv A * (Y.conjTranspose * X.conjTranspose) * polarBC A
      = polarBCInv A * Y.conjTranspose * (polarBC A * polarBCInv A) *
          X.conjTranspose * polarBC A := by rw [polarBC_mul_inv]; simp [mul_assoc]
    _ = _ := by simp [mul_assoc]

lemma trace_mul_adjBC_re_pos (A : AbelianVarietyOverNumberField)
    {X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ} (hX : X ≠ 0) :
    0 < (X * adjBC A X).trace.re := by
  let U : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ := fun i j => (X i j).re
  let V : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ := fun i j => (X i j).im
  have hXeq : X = U.map Complex.ofRealHom + Complex.I • V.map Complex.ofRealHom := by
    ext i j; apply Complex.ext
    · change (X i j).re = U i j + (Complex.I * (V i j : ℂ)).re; simp [U, V]
    · change (X i j).im = 0 + (Complex.I * (V i j : ℂ)).im; simp [V]
  have hre : (X * adjBC A X).trace.re =
      (U * adjB A U).trace + (V * adjB A V).trace := by
    have haeq : adjBC A X = (adjB A U).map Complex.ofRealHom -
        Complex.I • (adjB A V).map Complex.ofRealHom := adjBC_re_im A X
    have hmr : ∀ M N : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ,
        ((M.map Complex.ofRealHom * N.map Complex.ofRealHom).trace).re = (M * N).trace ∧
        ((M.map Complex.ofRealHom * N.map Complex.ofRealHom).trace).im = 0 := fun M N => by
      rw [← Matrix.map_mul]; simp [Matrix.trace, Matrix.diag]
    rw [haeq]; nth_rw 1 [hXeq]
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im,
      (hmr U (adjB A U)).1, (hmr U (adjB A V)).2, (hmr V (adjB A U)).2,
      (hmr V (adjB A V)).1]
    ring
  rw [hre]
  have hUV : U ≠ 0 ∨ V ≠ 0 := by
    by_contra h; push Not at h
    exact hX (by rw [hXeq, h.1, h.2]; ext i j; simp)
  have hnn : ∀ M : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ, 0 ≤ (M * adjB A M).trace := by
    intro M
    by_cases hM : M = 0
    · simp [hM]
    · exact le_of_lt (trace_mul_adjB_pos A hM)
  rcases hUV with hU | hV
  · exact add_pos_of_pos_of_nonneg (trace_mul_adjB_pos A hU) (hnn V)
  · exact add_pos_of_nonneg_of_pos (hnn U) (trace_mul_adjB_pos A hV)

/-- Hermitian inner product `⟨u, v⟩_B = uᴴ B_ℂ v` on `ℂ^{2g}` (conjugate-linear in `u`). -/
noncomputable def innerBC (A : AbelianVarietyOverNumberField)
    (u v : Fin (2 * A.g) → ℂ) : ℂ :=
  dotProduct (star u) ((polarBC A).mulVec v)

lemma innerBC_comm_conj (A : AbelianVarietyOverNumberField)
    (u v : Fin (2 * A.g) → ℂ) :
    innerBC A v u = star (innerBC A u v) := by
  unfold innerBC
  rw [← star_dotProduct_star, star_star, Matrix.star_mulVec, polarBC_hermitian,
    Matrix.dotProduct_mulVec]

lemma innerBC_self_pos (A : AbelianVarietyOverNumberField)
    {u : Fin (2 * A.g) → ℂ} (hu : u ≠ 0) :
    0 < (innerBC A u u).re ∧ (innerBC A u u).im = 0 := by
  have him : (innerBC A u u).im = 0 := by
    have h := innerBC_comm_conj A u u
    have hi := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at hi
    linarith
  refine ⟨?_, him⟩
  let x : Fin (2 * A.g) → ℝ := fun i => (u i).re
  let y : Fin (2 * A.g) → ℝ := fun i => (u i).im
  have hsym : ∀ p q : Fin (2 * A.g) → ℝ,
      dotProduct p ((polarB A).mulVec q) = dotProduct q ((polarB A).mulVec p) := by
    intro p q
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, polarB_symm]
  have hre : (innerBC A u u).re =
      dotProduct x ((polarB A).mulVec x) + dotProduct y ((polarB A).mulVec y) := by
    have hcalc : (innerBC A u u).re =
        dotProduct x ((polarB A).mulVec x) + dotProduct y ((polarB A).mulVec y) +
        (dotProduct x ((polarB A).mulVec y) - dotProduct y ((polarB A).mulVec x)) * 0 := by
      simp only [innerBC, polarBC, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.re_sum, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
        Finset.mul_sum, mul_zero]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [x, y, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]
    simpa using hcalc
  rw [hre]
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h
    exact hu (funext fun i => Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  have hpos : ∀ p : Fin (2 * A.g) → ℝ, p ≠ 0 → 0 < dotProduct p ((polarB A).mulVec p) :=
    fun p hp => (polarB_posDef A).dotProduct_mulVec_pos hp
  have hnn : ∀ p : Fin (2 * A.g) → ℝ, 0 ≤ dotProduct p ((polarB A).mulVec p) := fun p => by
    by_cases hp : p = 0
    · simp [hp]
    · exact le_of_lt (hpos p hp)
  rcases hxy with hx | hy
  · exact add_pos_of_pos_of_nonneg (hpos x hx) (hnn y)
  · exact add_pos_of_nonneg_of_pos (hnn x) (hpos y hy)

lemma innerBC_adjBC (A : AbelianVarietyOverNumberField)
    (X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ)
    (u v : Fin (2 * A.g) → ℂ) :
    innerBC A (X.mulVec u) v = innerBC A u ((adjBC A X).mulVec v) := by
  unfold innerBC adjBC
  rw [Matrix.star_mulVec, Matrix.mulVec_mulVec, ← mul_assoc (polarBC A),
    ← mul_assoc (polarBC A) (polarBCInv A), polarBC_mul_inv, one_mul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-! ### Part 3: `sl_2` integer diagonalizability and rational torus Galois norm -/

/-- A triple `(h, e, f)` of linear endomorphisms satisfying the `sl_2` commutation relations. -/
structure EndSl2 {M : Type} [AddCommGroup M] [Module ℂ M]
    (h e f : Module.End ℂ M) : Prop where
  he : h * e - e * h = (2 : ℂ) • e
  hf : h * f - f * h = -((2 : ℂ) • f)
  ef : e * f - f * e = h

lemma EndSl2.h_apply_e_pow {M : Type} [AddCommGroup M] [Module ℂ M]
    {h e f : Module.End ℂ M} (t : EndSl2 h e f) (k : ℕ) (v : M) :
    h ((e ^ k) v) = (e ^ k) (h v + (2 * (k : ℂ)) • v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hev : ∀ w, h (e w) = e (h w + (2 : ℂ) • w) := fun w => by
      have := LinearMap.congr_fun t.he w
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
      rw [map_add, map_smul, sub_eq_iff_eq_add.mp this, add_comm]
    rw [pow_succ', Module.End.mul_apply, hev, ih, ← map_smul, ← map_add,
      ← Module.End.mul_apply, ← pow_succ']
    congr 1
    push_cast
    rw [add_assoc, ← add_smul]
    congr 1; ring

lemma EndSl2.h_apply_f_pow {M : Type} [AddCommGroup M] [Module ℂ M]
    {h e f : Module.End ℂ M} (t : EndSl2 h e f) (k : ℕ) (v : M) :
    h ((f ^ k) v) = (f ^ k) (h v - (2 * (k : ℂ)) • v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfv : ∀ w, h (f w) = f (h w - (2 : ℂ) • w) := fun w => by
      have := LinearMap.congr_fun t.hf w
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
        LinearMap.smul_apply] at this
      rw [map_sub, map_smul, sub_eq_iff_eq_add.mp this, neg_add_eq_sub]
    rw [pow_succ', Module.End.mul_apply, hfv, ih, ← map_smul, ← map_sub,
      ← Module.End.mul_apply, ← pow_succ']
    congr 1
    push_cast
    rw [sub_sub, ← add_smul]
    congr 1; ring

lemma EndSl2.e_apply_f_pow {M : Type} [AddCommGroup M] [Module ℂ M]
    {h e f : Module.End ℂ M} (t : EndSl2 h e f) {u : M} (heu : e u = 0) :
    ∀ k : ℕ, e ((f ^ (k + 1)) u) =
      ((k + 1 : ℂ)) • (f ^ k) (h u - (k : ℂ) • u) := by
  intro k
  have hefv : ∀ w, e (f w) = f (e w) + h w := fun w => by
    have := LinearMap.congr_fun t.ef w
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
    rw [sub_eq_iff_eq_add.mp this, add_comm]
  induction k with
  | zero => simp [hefv, heu]
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ', Module.End.mul_apply,
      hefv, ih, t.h_apply_f_pow (k + 1) u, map_smul, ← Module.End.mul_apply, ← pow_succ']
    rw [map_sub, map_smul, map_sub, map_smul, map_sub, map_smul]
    push_cast
    module

lemma linIndep_eigenvectors {M : Type} [AddCommGroup M] [Module ℂ M]
    (T : Module.End ℂ M) :
    ∀ (m : ℕ) (v : Fin m → M) (μ : Fin m → ℂ),
      Function.Injective μ → (∀ i, v i ≠ 0) → (∀ i, T (v i) = μ i • v i) →
      LinearIndependent ℂ v := by
  intro m
  induction m with
  | zero => intro v _ _ _ _; exact linearIndependent_empty_type
  | succ m ih =>
    intro v μ hμ hv hT
    have hprev : LinearIndependent ℂ (fun i : Fin m => v i.castSucc) :=
      ih _ (fun i => μ i.castSucc) (fun i j h => Fin.castSucc_inj.mp (hμ h))
        (fun i => hv i.castSucc) (fun i => hT i.castSucc)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hTc := congrArg T hc
    have hμc := congrArg (μ (Fin.last m) • ·) hc
    rw [Fin.sum_univ_castSucc] at hc hTc hμc
    simp only [map_zero, smul_zero, map_add, map_sum, map_smul, hT,
      Finset.smul_sum, smul_add, smul_comm (μ (Fin.last m))] at hTc hμc
    have hdiff : ∑ i : Fin m, (c i.castSucc * (μ i.castSucc - μ (Fin.last m))) •
        v i.castSucc = 0 := by
      have := sub_eq_zero.mpr (hTc.trans hμc.symm)
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib] at this
      convert this using 2 with i
      rw [mul_sub, sub_smul, mul_smul, mul_smul]
    have hci : ∀ i : Fin m, c i.castSucc = 0 := by
      intro i
      have h0 := Fintype.linearIndependent_iff.mp hprev _ hdiff i
      have hne : μ i.castSucc - μ (Fin.last m) ≠ 0 :=
        sub_ne_zero.mpr fun h => Fin.castSucc_ne_last i (hμ h)
      exact (mul_eq_zero.mp h0).resolve_right hne
    have hclast : c (Fin.last m) = 0 := by
      simp only [hci, zero_smul, Finset.sum_const_zero, zero_add, smul_eq_zero] at hc
      exact hc.resolve_right (hv (Fin.last m))
    intro i
    refine Fin.lastCases hclast hci i

lemma exists_eigenvector_complex {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [Nontrivial M] (T : Module.End ℂ M) :
    ∃ (μ : ℂ) (v : M), v ≠ 0 ∧ T v = μ • v := by
  have hdeg : 0 < T.charpoly.natDegree := by
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_pos
  have hne : T.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree T.charpoly_monic.ne_zero]
    exact_mod_cast ne_of_gt hdeg
  classical
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root T.charpoly hne
  have hdet : LinearMap.det (T - μ • (1 : Module.End ℂ M)) = 0 := by
    have h0 : Polynomial.eval μ T.charpoly = 0 := hμ
    let b := Module.Basis.ofVectorSpace ℂ M
    have hm : (LinearMap.toMatrix b b T).charpoly = T.charpoly := LinearMap.charpoly_toMatrix T b
    rw [← hm, Matrix.eval_charpoly] at h0
    have hneg : LinearMap.toMatrix b b (T - μ • (1 : Module.End ℂ M)) =
        -(Matrix.scalar _ μ - LinearMap.toMatrix b b T) := by
      ext i j
      rw [map_sub, map_smul, LinearMap.toMatrix_one]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply,
        Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
      ring
    rw [← LinearMap.det_toMatrix b, hneg, Matrix.det_neg, h0, mul_zero]
  have hker : LinearMap.ker (T - μ • (1 : Module.End ℂ M)) ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (T - μ • (1 : Module.End ℂ M)) :=
      LinearMap.ker_eq_bot.mp hbot
    have hbij : Function.Bijective (T - μ • (1 : Module.End ℂ M)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective _ hbij
    exact e.isUnit_det'.ne_zero hdet
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨v, hv, hvne⟩
  refine ⟨μ, v, hvne, ?_⟩
  have : T v - μ • v = 0 := hv
  exact sub_eq_zero.mp this

/-- An `sl_2`-invariant submodule of `M`. -/
def IsSl2Inv {M : Type} [AddCommGroup M] [Module ℂ M]
    (h e f : Module.End ℂ M) (W : Submodule ℂ M) : Prop :=
  (∀ w ∈ W, h w ∈ W) ∧ (∀ w ∈ W, e w ∈ W) ∧ (∀ w ∈ W, f w ∈ W)

lemma EndSl2.restrict {M : Type} [AddCommGroup M] [Module ℂ M]
    {h e f : Module.End ℂ M} (t : EndSl2 h e f) {W : Submodule ℂ M}
    (hW : IsSl2Inv h e f W) :
    EndSl2 (h.restrict hW.1) (e.restrict hW.2.1) (f.restrict hW.2.2) where
  he := by ext ⟨w, _⟩; exact LinearMap.congr_fun t.he w
  hf := by ext ⟨w, _⟩; exact LinearMap.congr_fun t.hf w
  ef := by ext ⟨w, _⟩; exact LinearMap.congr_fun t.ef w

lemma EndSl2.quotient {M : Type} [AddCommGroup M] [Module ℂ M]
    {h e f : Module.End ℂ M} (t : EndSl2 h e f) {W : Submodule ℂ M}
    (hW : IsSl2Inv h e f W) :
    EndSl2
      (Submodule.mapQ W W h (fun _ hw => hW.1 _ hw))
      (Submodule.mapQ W W e (fun _ hw => hW.2.1 _ hw))
      (Submodule.mapQ W W f (fun _ hw => hW.2.2 _ hw)) where
  he := by
    refine LinearMap.ext fun x => ?_
    rcases Submodule.Quotient.mk_surjective W x with ⟨w, rfl⟩
    exact congrArg (Submodule.Quotient.mk (p := W)) (LinearMap.congr_fun t.he w)
  hf := by
    refine LinearMap.ext fun x => ?_
    rcases Submodule.Quotient.mk_surjective W x with ⟨w, rfl⟩
    exact congrArg (Submodule.Quotient.mk (p := W)) (LinearMap.congr_fun t.hf w)
  ef := by
    refine LinearMap.ext fun x => ?_
    rcases Submodule.Quotient.mk_surjective W x with ⟨w, rfl⟩
    exact congrArg (Submodule.Quotient.mk (p := W)) (LinearMap.congr_fun t.ef w)

/-- Every nonzero finite-dimensional `sl_2`-module contains a primitive vector of weight `d ∈ ℕ`
generating a `(d+1)`-dimensional `sl_2`-submodule with Casimir `d(d+2)`. -/
lemma EndSl2.exists_primitive {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [Nontrivial M] {h e f : Module.End ℂ M} (t : EndSl2 h e f) :
    ∃ (d : ℕ) (u : M), u ≠ 0 ∧ e u = 0 ∧ h u = (d : ℂ) • u ∧
      (f ^ (d + 1)) u = 0 ∧ (f ^ d) u ≠ 0 := by
  rcases exists_eigenvector_complex h with ⟨μ₀, v₀, hv₀, hhv₀⟩
  have he_eig : ∀ k : ℕ, h ((e ^ k) v₀) = (μ₀ + 2 * (k : ℂ)) • (e ^ k) v₀ := by
    intro k
    rw [t.h_apply_e_pow, hhv₀, ← add_smul, map_smul]
  have he_van : ∃ k : ℕ, (e ^ (k + 1)) v₀ = 0 := by
    by_contra hall
    push Not at hall
    let N := Module.finrank ℂ M
    have hli : LinearIndependent ℂ (fun i : Fin (N + 1) => (e ^ i.1) v₀) := by
      refine linIndep_eigenvectors h (N + 1) _ (fun i => μ₀ + 2 * (i.1 : ℂ)) ?_ ?_
        (fun i => he_eig i.1)
      · intro i j hij
        have h1 : (i.1 : ℂ) = (j.1 : ℂ) :=
          mul_left_cancel₀ (two_ne_zero' ℂ) (add_left_cancel hij)
        exact Fin.ext (Nat.cast_injective h1)
      · intro i
        cases hi : i.1 with
        | zero => simpa [hi] using hv₀
        | succ k => simpa [hi] using hall k
    have hle := hli.fintype_card_le_finrank
    simp [N] at hle
  -- Find smallest k with e^{k+1} v₀ = 0
  have he_max : ∃ k : ℕ, (e ^ k) v₀ ≠ 0 ∧ (e ^ (k + 1)) v₀ = 0 := by
    rcases he_van with ⟨K, hK⟩
    induction K with
    | zero => exact ⟨0, by simpa using hv₀, hK⟩
    | succ K ih =>
      by_cases h1 : (e ^ (K + 1)) v₀ = 0
      · exact ih h1
      · exact ⟨K + 1, h1, hK⟩
  rcases he_max with ⟨k₀, hu_ne, heu'⟩
  let u := (e ^ k₀) v₀
  let μ := μ₀ + 2 * (k₀ : ℂ)
  have heu : e u = 0 := by simpa [u, pow_succ'] using heu'
  have hhu : h u = μ • u := he_eig k₀
  have hf_eig : ∀ j : ℕ, h ((f ^ j) u) = (μ - 2 * (j : ℂ)) • (f ^ j) u := by
    intro j
    rw [t.h_apply_f_pow, hhu, ← sub_smul, map_smul]
  have hf_van : ∃ d : ℕ, (f ^ (d + 1)) u = 0 := by
    by_contra hall
    push Not at hall
    let N := Module.finrank ℂ M
    have hli : LinearIndependent ℂ (fun i : Fin (N + 1) => (f ^ i.1) u) := by
      refine linIndep_eigenvectors h (N + 1) _ (fun i => μ - 2 * (i.1 : ℂ)) ?_ ?_
        (fun i => hf_eig i.1)
      · intro i j hij
        have h1 : (i.1 : ℂ) = (j.1 : ℂ) :=
          mul_left_cancel₀ (two_ne_zero' ℂ) (neg_injective (add_left_cancel hij))
        exact Fin.ext (Nat.cast_injective h1)
      · intro i
        cases hi : i.1 with
        | zero => simpa [hi] using hu_ne
        | succ j => simpa [hi] using hall j
    have hle := hli.fintype_card_le_finrank
    simp [N] at hle
  have hf_max : ∃ d : ℕ, (f ^ d) u ≠ 0 ∧ (f ^ (d + 1)) u = 0 := by
    rcases hf_van with ⟨D, hD⟩
    induction D with
    | zero => exact ⟨0, by simpa using hu_ne, hD⟩
    | succ D ih =>
      by_cases h1 : (f ^ (D + 1)) u = 0
      · exact ih h1
      · exact ⟨D + 1, h1, hD⟩
  rcases hf_max with ⟨d, hfd_ne, hfd1⟩
  have hef := t.e_apply_f_pow heu d
  rw [hfd1, map_zero, hhu, ← sub_smul, map_smul, smul_smul] at hef
  have hprod0 : ((d : ℂ) + 1) * (μ - (d : ℂ)) = 0 :=
    (smul_eq_zero.mp hef.symm).resolve_right hfd_ne
  have hd1_ne : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hμ : μ = (d : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hd1_ne)
  exact ⟨d, u, hu_ne, heu, hμ ▸ hhu, hfd1, hfd_ne⟩

/-- Casimir operator `Ω = h² + 2 h + 4 f e`, central for `(h, e, f)`. -/
def EndSl2.casimir {M : Type} [AddCommGroup M] [Module ℂ M]
    (h e f : Module.End ℂ M) : Module.End ℂ M :=
  h * h + (2 : ℂ) • h + (4 : ℂ) • (f * e)

lemma EndSl2.casimir_comm {M : Type} [AddCommGroup M] [Module ℂ M]
    {h e f : Module.End ℂ M} (t : EndSl2 h e f) :
    EndSl2.casimir h e f * h = h * EndSl2.casimir h e f ∧
    EndSl2.casimir h e f * e = e * EndSl2.casimir h e f ∧
    EndSl2.casimir h e f * f = f * EndSl2.casimir h e f := by
  have hhe : h * e = e * h + (2 : ℂ) • e := by rw [sub_eq_iff_eq_add.mp t.he, add_comm]
  have hhf : h * f = f * h - (2 : ℂ) • f := by rw [sub_eq_iff_eq_add.mp t.hf, neg_add_eq_sub]
  have hef : e * f = f * e + h := by rw [sub_eq_iff_eq_add.mp t.ef, add_comm]
  have hfh : f * h = h * f + (2 : ℂ) • f := by rw [hhf]; abel
  have heh : e * h = h * e - (2 : ℂ) • e := by rw [hhe]; abel
  refine ⟨?_, ?_, ?_⟩
  · unfold EndSl2.casimir
    ext v
    have h1 : f * e * h = h * (f * e) := by
      calc
        f * e * h = f * (e * h) := by rw [mul_assoc]
        _ = f * (h * e - (2 : ℂ) • e) := by rw [heh]
        _ = (f * h) * e - (2 : ℂ) • (f * e) := by
          simp [mul_sub, mul_assoc]
        _ = h * (f * e) := by
          rw [hfh]; simp [add_mul, mul_assoc]
    simp [add_mul, mul_add, h1, mul_assoc]
  · unfold EndSl2.casimir
    have hfe : f * e * e = e * (f * e) - h * e := by
      calc
        f * e * e = (e * f - h) * e := by rw [hef, add_sub_cancel_right]
        _ = e * (f * e) - h * e := by rw [sub_mul, mul_assoc]
    have hh2e : h * h * e = e * (h * h) + (4 : ℂ) • (e * h) + (4 : ℂ) • e := by
      calc
        h * h * e = h * (h * e) := by rw [mul_assoc]
        _ = h * (e * h + (2 : ℂ) • e) := by rw [hhe]
        _ = (h * e) * h + (2 : ℂ) • (h * e) := by
          simp [mul_add, mul_assoc]
        _ = (e * h + (2 : ℂ) • e) * h + (2 : ℂ) • (e * h + (2 : ℂ) • e) := by rw [hhe]
        _ = e * (h * h) + (4 : ℂ) • (e * h) + (4 : ℂ) • e := by
          simp only [add_mul, smul_add, smul_mul_assoc, smul_smul, mul_assoc]
          norm_num
          ext v; simp only [LinearMap.add_apply, LinearMap.smul_apply]; module
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hh2e, hfe]
    rw [hhe]
    ext v; simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]; module
  · unfold EndSl2.casimir
    have hff : f * e * f = f * (f * e) + f * h := by
      rw [mul_assoc, hef, mul_add]
    have hh2f : h * h * f = f * (h * h) - (4 : ℂ) • (f * h) + (4 : ℂ) • f := by
      calc
        h * h * f = h * (h * f) := by rw [mul_assoc]
        _ = h * (f * h - (2 : ℂ) • f) := by rw [hhf]
        _ = (h * f) * h - (2 : ℂ) • (h * f) := by
          simp [mul_sub, mul_assoc]
        _ = (f * h - (2 : ℂ) • f) * h - (2 : ℂ) • (f * h - (2 : ℂ) • f) := by rw [hhf]
        _ = f * (h * h) - (4 : ℂ) • (f * h) + (4 : ℂ) • f := by
          simp only [sub_mul, smul_sub, smul_mul_assoc, smul_smul, mul_assoc]
          norm_num
          ext v; simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
          module
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hh2f, hff, hhf]
    ext v; simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]; module

/-- Fitting decomposition of `M` for any endomorphism `T : End_ℂ M`:
`ker (T^N) ⊔ range (T^N) = ⊤` and `Disjoint (ker (T^N)) (range (T^N))` for `N = finrank ℂ M`. -/
lemma fitting_decomp {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (T : Module.End ℂ M) :
    let N := Module.finrank ℂ M
    LinearMap.ker (T ^ N) ⊔ LinearMap.range (T ^ N) = ⊤ ∧
    Disjoint (LinearMap.ker (T ^ N)) (LinearMap.range (T ^ N)) := by
  intro N
  have hker_stab : LinearMap.ker (T ^ N) = LinearMap.ker (T ^ (N + 1)) := by
    by_contra hne
    have hstrict : ∀ k ≤ N, LinearMap.ker (T ^ k) < LinearMap.ker (T ^ (k + 1)) := by
      intro k hk
      refine lt_of_le_of_ne (fun v hv => by
        change (T ^ (k + 1)) v = 0; rw [pow_succ', Module.End.mul_apply, hv, map_zero]) ?_
      intro heq
      have hstep : ∀ m, LinearMap.ker (T ^ (k + m)) = LinearMap.ker (T ^ (k + m + 1)) := by
        intro m
        induction m with
        | zero => simpa using heq
        | succ m ih =>
          apply le_antisymm
          · intro v hv; change (T ^ _) v = 0
            rw [pow_succ', Module.End.mul_apply, hv, map_zero]
          · intro v hv
            have hTv : T v ∈ LinearMap.ker (T ^ (k + m + 1)) := by
              change (T ^ (k + m + 1)) (T v) = 0
              rw [← Module.End.mul_apply, ← pow_succ]
              simpa [Nat.add_assoc] using hv
            rw [← ih] at hTv
            change (T ^ (k + (m + 1))) v = 0
            rw [← Nat.add_assoc, pow_succ, Module.End.mul_apply]
            exact hTv
      have := hstep (N - k)
      rw [Nat.add_sub_cancel' hk] at this
      exact hne this
    have hdim : ∀ k ≤ N + 1, k ≤ Module.finrank ℂ (LinearMap.ker (T ^ k)) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
        have hprev := ih (by omega)
        omega
    have h1 := hdim (N + 1) le_rfl
    have h2 := Submodule.finrank_le (LinearMap.ker (T ^ (N + 1)))
    omega
  have hker_2N : LinearMap.ker (T ^ (2 * N)) = LinearMap.ker (T ^ N) := by
    have hadd : ∀ m, LinearMap.ker (T ^ (N + m)) = LinearMap.ker (T ^ N) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        apply le_antisymm
        · intro v hv
          have hTm : (T ^ m) v ∈ LinearMap.ker (T ^ (N + 1)) := by
            change (T ^ (N + 1)) ((T ^ m) v) = 0
            rw [← Module.End.mul_apply, ← pow_add]
            simpa [show N + 1 + m = N + (m + 1) by omega] using hv
          rw [← hker_stab] at hTm
          have : v ∈ LinearMap.ker (T ^ (N + m)) := by
            change (T ^ (N + m)) v = 0; rw [pow_add, Module.End.mul_apply]; exact hTm
          rwa [ih] at this
        · intro v hv
          change (T ^ (N + (m + 1))) v = 0
          rw [show N + (m + 1) = (m + 1) + N by omega, pow_add, Module.End.mul_apply,
            show (T ^ N) v = 0 from hv, map_zero]
    simpa [two_mul] using hadd N
  have hdisj : Disjoint (LinearMap.ker (T ^ N)) (LinearMap.range (T ^ N)) := by
    rw [Submodule.disjoint_def]
    intro v hvk hvr
    rcases hvr with ⟨u, rfl⟩
    have hu : u ∈ LinearMap.ker (T ^ (2 * N)) := by
      change (T ^ (2 * N)) u = 0
      rw [two_mul, pow_add, Module.End.mul_apply]; exact hvk
    rw [hker_2N] at hu
    exact hu
  refine ⟨?_, hdisj⟩
  apply Submodule.eq_top_of_finrank_eq
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (T ^ N)) (LinearMap.range (T ^ N))
  rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
  have hrn := LinearMap.finrank_range_add_finrank_ker (T ^ N)
  omega

/-- For any finite-dimensional complex `sl_2`-module `(h, e, f)`, `M` is spanned by
eigenvectors of `h` with integer eigenvalues. -/
lemma EndSl2.span_int_eigenvectors :
    ∀ (dim : ℕ) {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M],
      Module.finrank ℂ M = dim →
      ∀ {h e f : Module.End ℂ M}, EndSl2 h e f →
      (⊤ : Submodule ℂ M) ≤ Submodule.span ℂ {v : M | ∃ k : ℤ, h v = (k : ℂ) • v} := by
  intro dim
  induction dim using Nat.strong_induction_on with
  | h dim ih =>
    intro M _ _ _ hdim h e f t
    by_cases h0 : dim = 0
    · subst h0
      have hsub : Subsingleton M := Module.finrank_zero_iff.mp hdim
      intro v _; rw [hsub.elim v 0]; exact Submodule.zero_mem _
    have hdim_pos : 0 < Module.finrank ℂ M := by omega
    have _ : Nontrivial M := Module.nontrivial_of_finrank_pos hdim_pos
    let Ω := EndSl2.casimir h e f
    rcases t.casimir_comm with ⟨hΩh, hΩe, hΩf⟩
    let commInv : ∀ S : Module.End ℂ M,
        S * h = h * S → S * e = e * S → S * f = f * S →
        IsSl2Inv h e f (LinearMap.ker S) ∧ IsSl2Inv h e f (LinearMap.range S) := by
      intro S sh se sf
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · intro w hw; change S (h w) = 0
        rw [← Module.End.mul_apply, sh, Module.End.mul_apply, hw, map_zero]
      · intro w hw; change S (e w) = 0
        rw [← Module.End.mul_apply, se, Module.End.mul_apply, hw, map_zero]
      · intro w hw; change S (f w) = 0
        rw [← Module.End.mul_apply, sf, Module.End.mul_apply, hw, map_zero]
      · rintro _ ⟨u, rfl⟩; refine ⟨h u, ?_⟩
        change S (h u) = h (S u); exact LinearMap.congr_fun sh u
      · rintro _ ⟨u, rfl⟩; refine ⟨e u, ?_⟩
        change S (e u) = e (S u); exact LinearMap.congr_fun se u
      · rintro _ ⟨u, rfl⟩; refine ⟨f u, ?_⟩
        change S (f u) = f (S u); exact LinearMap.congr_fun sf u
    have hpow_comm : ∀ (c : ℂ) (m : ℕ) (X : Module.End ℂ M), Ω * X = X * Ω →
        (Ω - c • 1) ^ m * X = X * (Ω - c • 1) ^ m := by
      intro c m X hX
      exact (Commute.sub_left hX (Algebra.commute_algebraMap_left c X)).pow_left m
    -- Pick a primitive vector u of weight d : ℕ, giving Casimir eigenvalue c = d(d+2)
    rcases t.exists_primitive with ⟨d, u₀, hu₀, heu₀, hhu₀, _, _⟩
    let c : ℂ := (d : ℂ) * ((d : ℂ) + 2)
    have hΩu₀ : (Ω - c • 1) u₀ = 0 := by
      simp only [Ω, EndSl2.casimir, c, LinearMap.sub_apply, LinearMap.add_apply,
        Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
        heu₀, map_zero, smul_zero, add_zero, hhu₀, map_smul, smul_smul, ← add_smul, ← sub_smul]
      have : (d : ℂ) * (d : ℂ) + 2 * (d : ℂ) - (d : ℂ) * ((d : ℂ) + 2) = 0 := by ring
      rw [this, zero_smul]
    let T := Ω - c • (1 : Module.End ℂ M)
    rcases fitting_decomp T with ⟨hfit_sup, hfit_disj⟩
    let K := LinearMap.ker (T ^ Module.finrank ℂ M)
    let R := LinearMap.range (T ^ Module.finrank ℂ M)
    have hK_ne : K ≠ ⊥ := by
      intro hbot
      apply hu₀
      have huK : u₀ ∈ K := by
        change (T ^ Module.finrank ℂ M) u₀ = 0
        have hd_pos : 0 < Module.finrank ℂ M := by omega
        rw [← Nat.sub_add_cancel hd_pos, pow_succ, Module.End.mul_apply, hΩu₀, map_zero]
      rw [hbot] at huK; exact huK
    by_cases hR_ne : R ≠ ⊥
    · -- Split M = K ⊕ R into two strictly smaller sl_2-submodules!
      have hKR := commInv (T ^ Module.finrank ℂ M)
        (hpow_comm c _ h hΩh) (hpow_comm c _ e hΩe) (hpow_comm c _ f hΩf)
      have hdim_sum : Module.finrank ℂ K + Module.finrank ℂ R = dim := by
        have hs := Submodule.finrank_sup_add_finrank_inf_eq K R
        rw [hfit_sup, hfit_disj.eq_bot, finrank_top, finrank_bot, add_zero, hdim] at hs
        exact hs.symm
      have hK_pos : 0 < Module.finrank ℂ K := by
        have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK_ne
        exact Module.finrank_pos
      have hR_pos : 0 < Module.finrank ℂ R := by
        have : Nontrivial R := Submodule.nontrivial_iff_ne_bot.mpr hR_ne
        exact Module.finrank_pos
      have ihK := ih (Module.finrank ℂ K) (by omega) rfl (t.restrict hKR.1)
      have ihR := ih (Module.finrank ℂ R) (by omega) rfl (t.restrict hKR.2)
      have hlift : ∀ (W : Submodule ℂ M) (hW : IsSl2Inv h e f W),
          (⊤ : Submodule ℂ W) ≤ Submodule.span ℂ
            {w : W | ∃ k : ℤ, (h.restrict hW.1) w = (k : ℂ) • w} →
          W ≤ Submodule.span ℂ {v : M | ∃ k : ℤ, h v = (k : ℂ) • v} := by
        intro W hW hsub v hv
        have hmem := hsub (Submodule.mem_top (x := (⟨v, hv⟩ : W)))
        have := Submodule.span_induction
          (p := fun (w : W) _ => (w : M) ∈ Submodule.span ℂ {v : M | ∃ k : ℤ, h v = (k : ℂ) • v})
          (fun w hw => by
            rcases hw with ⟨k, hk⟩
            exact Submodule.subset_span ⟨k, congrArg Subtype.val hk⟩)
          (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun r _ _ ha => Submodule.smul_mem _ r ha) hmem
        exact this
      rw [← hfit_sup]
      exact sup_le (hlift K hKR.1 ihK) (hlift R hKR.2 ihR)
    · -- T = Ω - d(d+2) is nilpotent on M! Every primitive vector in any subquotient has weight d!
      push Not at hR_ne
      have hT_nil : T ^ Module.finrank ℂ M = 0 := by
        ext v
        have : (T ^ Module.finrank ℂ M) v ∈ R := ⟨v, rfl⟩
        rw [hR_ne] at this; exact this
      have hprim_eq : ∀ {Q : Type} [AddCommGroup Q] [Module ℂ Q]
          {hQ eQ fQ : Module.End ℂ Q} (tQ : EndSl2 hQ eQ fQ)
          (π : M →ₗ[ℂ] Q), Function.Surjective π →
          (∀ v, π (h v) = hQ (π v)) → (∀ v, π (e v) = eQ (π v)) →
          (∀ v, π (f v) = fQ (π v)) →
          ∀ (d' : ℕ) (q : Q), q ≠ 0 → eQ q = 0 → hQ q = (d' : ℂ) • q → d' = d := by
        intro Q _ _ hQ eQ fQ _ π hπ hπh hπe hπf d' q hq heq hhq
        let c' : ℂ := (d' : ℂ) * ((d' : ℂ) + 2)
        have hΩπ : ∀ m : ℕ, ∀ v : M,
            π ((T ^ m) v) = ((EndSl2.casimir hQ eQ fQ - c • 1) ^ m) (π v) := by
          intro m
          induction m with
          | zero => intro v; rfl
          | succ m ihm =>
            intro v
            rw [pow_succ', Module.End.mul_apply,
              show π (T ((T ^ m) v)) = (EndSl2.casimir hQ eQ fQ - c • 1) (π ((T ^ m) v)) by
                simp [T, Ω, EndSl2.casimir, hπh, hπe, hπf],
              ihm, ← Module.End.mul_apply, ← pow_succ']
        have hact : ∀ m : ℕ, ((EndSl2.casimir hQ eQ fQ - c • 1) ^ m) q =
            (c' - c) ^ m • q := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', Module.End.mul_apply, ihm, map_smul]
            have h1 : (EndSl2.casimir hQ eQ fQ - c • 1) q = (c' - c) • q := by
              simp only [EndSl2.casimir, c', LinearMap.sub_apply, LinearMap.add_apply,
                Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
                heq, map_zero, smul_zero, add_zero, hhq, map_smul, smul_smul,
                ← add_smul, ← sub_smul]
              congr 1; ring
            rw [h1, smul_smul, mul_comm, ← pow_succ']
        rcases hπ q with ⟨v, rfl⟩
        have h0 := hΩπ (Module.finrank ℂ M) v
        rw [hT_nil, LinearMap.zero_apply, map_zero, hact] at h0
        have hc0 : c' - c = 0 :=
          eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0.symm).resolve_right hq)
        have hceq : (d' : ℝ) * ((d' : ℝ) + 2) = (d : ℝ) * ((d : ℝ) + 2) := by
          have := congrArg Complex.re (sub_eq_zero.mp hc0)
          simpa [c', c] using this
        have hnat : d' * (d' + 2) = d * (d + 2) := by exact_mod_cast hceq
        nlinarith
      -- All eigenvalues of h on M lie in {-d, ..., d}, excluding d + 2 and -(d + 2).
      have heig_bound : ∀ (μ : ℂ) (v : M), v ≠ 0 → h v = μ • v →
          μ ≠ (d : ℂ) + 2 ∧ μ ≠ -((d : ℂ) + 2) := by
        -- Prove for both t and t.symm (-h, f, e) that no eigenvector has eigenvalue d + 2:
        have hno_top : ∀ {h' e' f' : Module.End ℂ M} (t' : EndSl2 h' e' f'),
            (∀ (d' : ℕ) (u : M), u ≠ 0 → e' u = 0 → h' u = (d' : ℂ) • u → d' = d) →
            ∀ (v : M), v ≠ 0 → h' v ≠ ((d : ℂ) + 2) • v := by
          intro h' e' f' t' hd' v hv hhv
          have he_eig : ∀ k : ℕ, h' ((e' ^ k) v) =
              ((d : ℂ) + 2 + 2 * (k : ℂ)) • (e' ^ k) v := by
            intro k; rw [t'.h_apply_e_pow, hhv, ← add_smul, map_smul]
          have he_van : ∃ k : ℕ, (e' ^ (k + 1)) v = 0 := by
            by_contra hall; push Not at hall
            let N := Module.finrank ℂ M
            have hli : LinearIndependent ℂ (fun i : Fin (N + 1) => (e' ^ i.1) v) := by
              refine linIndep_eigenvectors h' (N + 1) _
                (fun i => (d : ℂ) + 2 + 2 * (i.1 : ℂ))
                (fun i j hij => Fin.ext (Nat.cast_injective
                  (mul_left_cancel₀ (two_ne_zero' ℂ) (add_left_cancel hij))))
                (fun i => by cases hi : i.1 <;> [simpa [hi] using hv; simpa [hi] using hall _])
                (fun i => he_eig i.1)
            have hle := hli.fintype_card_le_finrank; simp [N] at hle
          have he_max : ∃ k : ℕ, (e' ^ k) v ≠ 0 ∧ (e' ^ (k + 1)) v = 0 := by
            rcases he_van with ⟨K₀, hK₀⟩
            induction K₀ with
            | zero => exact ⟨0, by simpa using hv, hK₀⟩
            | succ K₀ ihK =>
              by_cases h1 : (e' ^ (K₀ + 1)) v = 0
              · exact ihK h1
              · exact ⟨K₀ + 1, h1, hK₀⟩
          rcases he_max with ⟨k₀, huk, heuk'⟩
          have heuk : e' ((e' ^ k₀) v) = 0 := by simpa [pow_succ'] using heuk'
          have hhuk : h' ((e' ^ k₀) v) = ((d + 2 + 2 * k₀ : ℕ) : ℂ) • (e' ^ k₀) v := by
            convert he_eig k₀ using 2; push_cast; ring
          have heqd := hd' (d + 2 + 2 * k₀) _ huk heuk hhuk
          omega
        have tsym : EndSl2 (-h) f e :=
          { he := by
              rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
                ← neg_sub, t.hf, neg_neg]
            hf := by
              rw [neg_mul, mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
                ← neg_sub, t.he]
            ef := by
              have := congrArg Neg.neg t.ef
              simpa [neg_sub] using this }
        have hcas_sym : EndSl2.casimir (-h) f e = Ω := by
          unfold Ω EndSl2.casimir
          have hfe : e * f = f * e + h := by rw [sub_eq_iff_eq_add.mp t.ef, add_comm]
          simp only [neg_mul, mul_neg, neg_neg, smul_neg, hfe, smul_add]
          ext w; simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply]
          module
        intro μ v hv hhv
        refine ⟨fun hμ => hno_top t
            (fun d' u hu heu hhu => hprim_eq t LinearMap.id Function.surjective_id
              (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) d' u hu heu hhu)
            v hv (hμ ▸ hhv),
          fun hμ => hno_top tsym
            (fun d' u hu hfu hnhu => by
              let c' : ℂ := (d' : ℂ) * ((d' : ℂ) + 2)
              have h1 : (Ω - c • 1) u = (c' - c) • u := by
                rw [← hcas_sym]
                simp only [EndSl2.casimir, c', LinearMap.sub_apply, LinearMap.add_apply,
                  Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
                  hfu, map_zero, smul_zero, add_zero, hnhu, map_smul, smul_smul,
                  ← add_smul, ← sub_smul]
                congr 1; ring
              have hact : ∀ m : ℕ, (T ^ m) u = (c' - c) ^ m • u := by
                intro m; induction m with
                | zero => simp
                | succ m ihm =>
                  rw [pow_succ', Module.End.mul_apply, ihm, map_smul, h1, smul_smul,
                    mul_comm, ← pow_succ']
              have h0 := hact (Module.finrank ℂ M)
              rw [hT_nil, LinearMap.zero_apply] at h0
              have hc0 := sub_eq_zero.mp
                (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0.symm).resolve_right hu))
              have hnat : d' * (d' + 2) = d * (d + 2) := by
                have hre := congrArg Complex.re hc0
                have hr : (d' : ℝ) * ((d' : ℝ) + 2) = (d : ℝ) * ((d : ℝ) + 2) := by
                  simpa [c', c] using hre
                exact_mod_cast hr
              nlinarith)
            v hv (by rw [LinearMap.neg_apply, hhv, hμ, neg_smul, neg_neg])⟩
      have hker_zero : ∀ (μ : ℂ), (∀ v : M, v ≠ 0 → h v ≠ μ • v) →
          ∀ m : ℕ, LinearMap.ker ((h - μ • 1) ^ m) = ⊥ := by
        intro μ hno m
        induction m with
        | zero => rw [pow_zero]; exact LinearMap.ker_eq_bot.mpr Function.injective_id
        | succ m ihm =>
          rw [eq_bot_iff]
          intro v hv
          have h1 : (h - μ • 1) v ∈ LinearMap.ker ((h - μ • 1) ^ m) := by
            change ((h - μ • 1) ^ m) ((h - μ • 1) v) = 0
            rw [← Module.End.mul_apply, ← pow_succ]; exact hv
          rw [ihm, Submodule.mem_bot] at h1
          by_contra hvne
          exact hno v hvne (sub_eq_zero.mp h1)
      -- Generalized d-eigenspace Ed = ker ((h - d)^N) has e = 0, f^{d+1} = 0, and h = d!
      let Hd := h - (d : ℂ) • (1 : Module.End ℂ M)
      let N := Module.finrank ℂ M
      let Ed := LinearMap.ker (Hd ^ N)
      have he_shift : ∀ (μ : ℂ) (m : ℕ),
          (h - (μ + 2) • 1) ^ m * e = e * (h - μ • 1) ^ m := by
        intro μ m
        have h1 : (h - (μ + 2) • 1) * e = e * (h - μ • 1) := by
          have hhe : h * e = e * h + (2 : ℂ) • e := by rw [sub_eq_iff_eq_add.mp t.he, add_comm]
          rw [sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hhe, add_smul]
          abel
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, mul_assoc, h1, ← mul_assoc, ihm, mul_assoc, ← pow_succ]
      have hf_shift : ∀ (μ : ℂ) (m : ℕ),
          (h - (μ - 2) • 1) ^ m * f = f * (h - μ • 1) ^ m := by
        intro μ m
        have h1 : (h - (μ - 2) • 1) * f = f * (h - μ • 1) := by
          have hhf : h * f = f * h - (2 : ℂ) • f := by
            rw [sub_eq_iff_eq_add.mp t.hf, neg_add_eq_sub]
          rw [sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hhf, sub_smul]
          abel
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, mul_assoc, h1, ← mul_assoc, ihm, mul_assoc, ← pow_succ]
      have hEd_e : ∀ v ∈ Ed, e v = 0 := by
        intro v hv
        have : e v ∈ LinearMap.ker ((h - ((d : ℂ) + 2) • 1) ^ N) := by
          change (((h - ((d : ℂ) + 2) • 1) ^ N * e) : Module.End ℂ M) v = 0
          rw [he_shift, Module.End.mul_apply, show ((h - (d : ℂ) • 1) ^ N) v = 0 from hv,
            map_zero]
        rw [hker_zero _ (fun w hw hhw => (heig_bound _ w hw hhw).1 rfl) N] at this
        exact this
      have hEd_f : ∀ v ∈ Ed, (f ^ (d + 1)) v = 0 := by
        intro v hv
        have hfpow : ∀ k : ℕ,
            (h - ((d : ℂ) - 2 * (k : ℂ)) • 1) ^ N * f ^ k = f ^ k * Hd ^ N := by
          intro k
          induction k with
          | zero => simp [Hd]
          | succ k ihk =>
            have hsc : (d : ℂ) - 2 * ((k + 1 : ℕ) : ℂ) =
                ((d : ℂ) - 2 * (k : ℂ)) - 2 := by push_cast; ring
            rw [hsc, pow_succ', ← mul_assoc, hf_shift, mul_assoc, ihk, ← mul_assoc, ← pow_succ']
        have hmem : (f ^ (d + 1)) v ∈
            LinearMap.ker ((h - ((d : ℂ) - 2 * ((d + 1 : ℕ) : ℂ)) • 1) ^ N) := by
          change (((h - ((d : ℂ) - 2 * ((d + 1 : ℕ) : ℂ)) • 1) ^ N * f ^ (d + 1)) :
            Module.End ℂ M) v = 0
          rw [hfpow, Module.End.mul_apply, show (Hd ^ N) v = 0 from hv, map_zero]
        have hval : (d : ℂ) - 2 * ((d + 1 : ℕ) : ℂ) = -((d : ℂ) + 2) := by push_cast; ring
        rw [hval, hker_zero _ (fun w hw hhw => (heig_bound _ w hw hhw).2 rfl) N] at hmem
        exact hmem
      have hEd_h : ∀ m : ℕ, ∀ v : M, (Hd ^ m) v = 0 → Hd v = 0 := by
        intro m
        induction m with
        | zero => intro v hv; simp at hv; simp [hv]
        | succ m ihm =>
          intro v hv
          by_cases hm : m = 0
          · subst hm; simpa using hv
          have hvEd : v ∈ Ed := by
            -- Reduce via (Hd^2) w = 0 => Hd w = 0
            have h2 : (Hd ^ m) (Hd v) = 0 := by
              rw [← Module.End.mul_apply, ← pow_succ]; exact hv
            let w := Hd v
            have hHw : Hd w = 0 := ihm w h2
            -- So Hd^2 v = 0, hence v ∈ Ed since N ≥ 1:
            have hH2v : (Hd ^ 2) v = 0 := by
              rw [sq, Module.End.mul_apply]; exact hHw
            change (Hd ^ N) v = 0
            by_cases hN1 : N ≤ 1
            · have hN : N = 1 := by omega
              have hdim1 : Module.finrank ℂ M = 1 := hN
              rcases (finrank_eq_one_iff_of_nonzero' u₀ hu₀).mp hdim1 v with ⟨r, rfl⟩
              rw [hN, pow_one, map_smul]; simp [Hd, hhu₀]
            · rw [← Nat.sub_add_cancel (show 2 ≤ N by omega), pow_add,
                Module.End.mul_apply, hH2v, map_zero]
          let w := Hd v
          have hHw : Hd w = 0 := ihm w (by rw [← Module.End.mul_apply, ← pow_succ]; exact hv)
          have hhw : h w = (d : ℂ) • w := sub_eq_zero.mp hHw
          have hev : e v = 0 := hEd_e v hvEd
          have hfv : (f ^ (d + 1)) v = 0 := hEd_f v hvEd
          have hef := t.e_apply_f_pow hev d
          rw [hfv, map_zero] at hef
          have hfdw : (f ^ d) w = 0 := by
            have hd1 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
            exact (smul_eq_zero.mp hef.symm).resolve_left hd1
          have hew : e w = 0 := by
            have hwEd : w ∈ Ed := by
              have hNpos : 0 < N := by omega
              change (Hd ^ N) w = 0
              rw [← Nat.sub_add_cancel hNpos, pow_succ, Module.End.mul_apply, hHw, map_zero]
            exact hEd_e w hwEd
          -- Pull f^d w = 0 back to w = 0 by applying e d times!
          have hback : ∀ j ≤ d, (f ^ (d - j)) w = 0 := by
            intro j
            induction j with
            | zero => intro _; simpa using hfdw
            | succ j ihj =>
              intro hj
              have hprev := ihj (Nat.le_of_succ_le hj)
              have hsub : d - j = (d - (j + 1)) + 1 := by omega
              rw [hsub] at hprev
              have hefj := t.e_apply_f_pow hew (d - (j + 1))
              rw [hprev, map_zero, hhw, ← sub_smul, map_smul, smul_smul] at hefj
              have hcoef : (((d - (j + 1) : ℕ) : ℂ) + 1) *
                  ((d : ℂ) - ((d - (j + 1) : ℕ) : ℂ)) ≠ 0 := by
                refine mul_ne_zero ?_ ?_
                · exact_mod_cast Nat.succ_ne_zero (d - (j + 1))
                · have hlt : d - (j + 1) < d := by omega
                  exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt hlt).symm)
              exact (smul_eq_zero.mp hefj.symm).resolve_left hcoef
          simpa using hback d le_rfl
      -- Let M' = span {f^j v | v ∈ Ed, j ≤ d}; it is an sl_2-submodule with M' = ⊤!
      let Sgen : Set M := {y | ∃ v ∈ Ed, ∃ j ≤ d, y = (f ^ j) v}
      let M' : Submodule ℂ M := Submodule.span ℂ Sgen
      have hM'_eig : M' ≤ Submodule.span ℂ {y : M | ∃ k : ℤ, h y = (k : ℂ) • y} := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨v, hv, j, _, rfl⟩
        have hhv : h v = (d : ℂ) • v := sub_eq_zero.mp (hEd_h N v hv)
        refine Submodule.subset_span ⟨(d : ℤ) - 2 * (j : ℤ), ?_⟩
        rw [t.h_apply_f_pow, hhv, ← sub_smul, map_smul]
        congr 1; push_cast; ring
      have hM'_inv : IsSl2Inv h e f M' := by
        have hgen : ∀ (g : Module.End ℂ M), (∀ y ∈ Sgen, g y ∈ M') → ∀ w ∈ M', g w ∈ M' :=
          fun g hg w hw => Submodule.span_induction hg (by simp)
            (fun _ _ _ _ ha hb => by rw [map_add]; exact M'.add_mem ha hb)
            (fun r _ _ ha => by rw [map_smul]; exact M'.smul_mem r ha) hw
        refine ⟨hgen h ?_, hgen e ?_, hgen f ?_⟩
        · rintro _ ⟨v, hv, j, hj, rfl⟩
          have hhv : h v = (d : ℂ) • v := sub_eq_zero.mp (hEd_h N v hv)
          rw [t.h_apply_f_pow, hhv, ← sub_smul, map_smul]
          exact M'.smul_mem _ (Submodule.subset_span ⟨v, hv, j, hj, rfl⟩)
        · rintro _ ⟨v, hv, j, hj, rfl⟩
          have hhv : h v = (d : ℂ) • v := sub_eq_zero.mp (hEd_h N v hv)
          cases j with
          | zero => simp [hEd_e v hv]
          | succ j =>
            rw [t.e_apply_f_pow (hEd_e v hv) j, hhv, ← sub_smul, map_smul, smul_smul]
            exact M'.smul_mem _ (Submodule.subset_span ⟨v, hv, j, by omega, rfl⟩)
        · rintro _ ⟨v, hv, j, hj, rfl⟩
          rw [← Module.End.mul_apply, ← pow_succ']
          by_cases hjd : j + 1 ≤ d
          · exact Submodule.subset_span ⟨v, hv, j + 1, hjd, rfl⟩
          · have : j + 1 = d + 1 := by omega
            rw [this, hEd_f v hv]; exact M'.zero_mem
      have hEd_le : Ed ≤ M' := fun v hv =>
        Submodule.subset_span ⟨v, hv, 0, Nat.zero_le d, by simp⟩
      have hM'_top : M' = ⊤ := by
        by_contra hne_top
        have : Nontrivial (M ⧸ M') := Submodule.Quotient.nontrivial_iff.mpr hne_top
        let tQ := t.quotient hM'_inv
        rcases tQ.exists_primitive with ⟨d', q, hq, heq, hhq, _, _⟩
        have hd' : d' = d := hprim_eq tQ (Submodule.mkQ M')
          (Submodule.Quotient.mk_surjective M') (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          d' q hq heq hhq
        subst d'
        rcases Submodule.Quotient.mk_surjective M' q with ⟨w, rfl⟩
        rcases fitting_decomp Hd with ⟨hH_sup, _⟩
        have hw_mem : w ∈ Ed ⊔ LinearMap.range (Hd ^ N) := by
          rw [hH_sup]; exact Submodule.mem_top
        rcases Submodule.mem_sup.mp hw_mem with ⟨w₁, hw₁, w₂, ⟨u, rfl⟩, rfl⟩
        have hHdQ : ∀ m : ℕ, ∀ x : M,
            Submodule.mkQ M' ((Hd ^ m) x) =
              ((Submodule.mapQ M' M' h (fun _ hx => hM'_inv.1 _ hx) -
                (d : ℂ) • 1) ^ m) (Submodule.mkQ M' x) := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro x
            rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ihm]
            rfl
        have hq2 : Submodule.mkQ M' ((Hd ^ N) u) = Submodule.mkQ M' (w₁ + (Hd ^ N) u) := by
          have hw10 : Submodule.mkQ M' w₁ = 0 :=
            (Submodule.Quotient.mk_eq_zero M').mpr (hEd_le hw₁)
          rw [map_add, hw10, zero_add]
        have hHd1 : (Submodule.mapQ M' M' h (fun _ hx => hM'_inv.1 _ hx) - (d : ℂ) • 1)
            (Submodule.mkQ M' ((Hd ^ N) u)) = 0 := by
          rw [hq2]; exact sub_eq_zero.mpr hhq
        have hu_ker : Submodule.mkQ M' ((Hd ^ (N + 1)) u) = 0 := by
          rw [pow_succ', Module.End.mul_apply]
          have hstep := hHdQ 1 ((Hd ^ N) u); rw [pow_one] at hstep
          rw [hstep]; exact hHd1
        -- Iterating gives q = mkQ ((Hd^N) u) = 0 since ker(Hd_Q^N) stabilizes:
        let HQ := Submodule.mapQ M' M' h (fun _ hx => hM'_inv.1 _ hx) - (d : ℂ) • 1
        rcases fitting_decomp HQ with ⟨_, hHQ_disj⟩
        let NQ := Module.finrank ℂ (M ⧸ M')
        have hNQ_le : NQ ≤ N := Submodule.finrank_quotient_le M'
        have hqin_ker : Submodule.mkQ M' ((Hd ^ N) u) ∈ LinearMap.ker (HQ ^ NQ) := by
          by_cases hNQ0 : NQ = 0
          · have hsub : Subsingleton (M ⧸ M') := Module.finrank_zero_iff.mp hNQ0
            exact absurd (hsub.elim _ _) hq
          change (HQ ^ NQ) _ = 0
          rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hNQ0), pow_succ,
            Module.End.mul_apply, (show HQ (Submodule.mkQ M' ((Hd ^ N) u)) = 0 from hHd1), map_zero]
        have hqin_rng : Submodule.mkQ M' ((Hd ^ N) u) ∈ LinearMap.range (HQ ^ NQ) := by
          refine ⟨Submodule.mkQ M' ((Hd ^ (N - NQ)) u), ?_⟩
          rw [← hHdQ NQ, ← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' hNQ_le]
        have h0q : Submodule.mkQ M' ((Hd ^ N) u) = 0 :=
          Submodule.disjoint_def.mp hHQ_disj _ hqin_ker hqin_rng
        rw [hq2] at h0q
        exact hq h0q
      rw [← hM'_top]
      exact hM'_eig

lemma matrix_sl2_span_int_eigenvectors {n : ℕ}
    {h e f : Matrix (Fin n) (Fin n) ℂ}
    (hhe : ⁅h, e⁆ = (2 : ℂ) • e) (hhf : ⁅h, f⁆ = -((2 : ℂ) • f))
    (hef : ⁅e, f⁆ = h) :
    (⊤ : Submodule ℂ (Fin n → ℂ)) ≤
      Submodule.span ℂ {v : Fin n → ℂ | ∃ k : ℤ, h.mulVec v = (k : ℂ) • v} := by
  have t : EndSl2 (Matrix.toLin' h) (Matrix.toLin' e) (Matrix.toLin' f) :=
    { he := by
        change h.toLin'.comp e.toLin' - e.toLin'.comp h.toLin' = (2 : ℂ) • e.toLin'
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub, ← map_smul]; congr 1
      hf := by
        change h.toLin'.comp f.toLin' - f.toLin'.comp h.toLin' = -((2 : ℂ) • f.toLin')
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub, ← map_smul, ← map_neg]
        congr 1
      ef := by
        change e.toLin'.comp f.toLin' - f.toLin'.comp e.toLin' = h.toLin'
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub]; congr 1 }
  exact t.span_int_eigenvectors (Module.finrank ℂ (Fin n → ℂ)) rfl

/-- Simultaneous integer weight decomposition for commuting integer-diagonalizable matrices. -/
lemma simul_int_weight_decomp {n : ℕ} :
    ∀ (r : ℕ) (H : Fin r → Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, H i * H j = H j * H i) →
      (∀ j, (⊤ : Submodule ℂ (Fin n → ℂ)) ≤
        Submodule.span ℂ {v : Fin n → ℂ | ∃ k : ℤ, (H j).mulVec v = (k : ℂ) • v}) →
      ∃ (s : ℕ) (wt : Fin s → Fin r → ℤ),
        Function.Injective wt ∧
        (∀ p : Fin s, ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ j, (H j).mulVec v = (wt p j : ℂ) • v) ∧
        (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ Submodule.span ℂ
          {v : Fin n → ℂ | ∃ p : Fin s, ∀ j, (H j).mulVec v = (wt p j : ℂ) • v} := by
  intro r H hcomm hdiag
  let eigSpace : (Fin r → ℤ) → Submodule ℂ (Fin n → ℂ) := fun a =>
    { carrier := {v | ∀ j, (H j).mulVec v = (a j : ℂ) • v}
      zero_mem' := fun j => by simp
      add_mem' := fun {u v} hu hv j => by rw [Matrix.mulVec_add, hu j, hv j, smul_add]
      smul_mem' := fun c {u} hu j => by
        rw [Matrix.mulVec_smul, hu j, smul_comm] }
  have hspan_all : ∀ (m : ℕ) (hm : m ≤ r),
      (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ Submodule.span ℂ
        {v : Fin n → ℂ | ∃ a : Fin m → ℤ,
          ∀ j : Fin m, (H ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩).mulVec v =
            (a j : ℂ) • v} := by
    intro m
    induction m with
    | zero =>
      intro _ v _
      exact Submodule.subset_span ⟨Fin.elim0, fun j => Fin.elim0 j⟩
    | succ m ihm =>
      intro hm
      let jm : Fin r := ⟨m, hm⟩
      -- Every vector is a sum of H jm-eigenvectors; and H jm preserves each prefix weight space!
      have hproj : ∀ (k : ℤ) (a : Fin m → ℤ) (v : Fin n → ℂ),
          (∀ j : Fin m, (H ⟨j.1, by omega⟩).mulVec v = (a j : ℂ) • v) →
          v ∈ Submodule.span ℂ {w : Fin n → ℂ | ∃ l : ℤ,
            (H jm).mulVec w = (l : ℂ) • w ∧
            ∀ j : Fin m, (H ⟨j.1, by omega⟩).mulVec w = (a j : ℂ) • w} := by
        intro _ a v hv
        have htop := hdiag jm (Submodule.mem_top (x := v))
        -- Write v = ∑_{l ∈ F} w_l with (H jm) w_l = l • w_l; use Lagrange projection onto each l!
        have hfin : ∃ (F : Finset ℤ) (w : ℤ → (Fin n → ℂ)),
            v = ∑ l ∈ F, w l ∧ ∀ l ∈ F, (H jm).mulVec (w l) = (l : ℂ) • w l := by
          refine Submodule.span_induction
            (p := fun u _ => ∃ (F : Finset ℤ) (w : ℤ → (Fin n → ℂ)),
              u = ∑ l ∈ F, w l ∧ ∀ l ∈ F, (H jm).mulVec (w l) = (l : ℂ) • w l)
            ?_ ⟨∅, 0, by simp, by simp⟩ ?_ ?_ htop
          · rintro u ⟨l, hl⟩
            exact ⟨{l}, fun x => if x = l then u else 0, by simp,
              by intro x hx; rw [Finset.mem_singleton.mp hx]; simpa using hl⟩
          · rintro u₁ u₂ _ _ ⟨F₁, w₁, rfl, hw₁⟩ ⟨F₂, w₂, rfl, hw₂⟩
            classical
            refine ⟨F₁ ∪ F₂,
              fun l => (if l ∈ F₁ then w₁ l else 0) + (if l ∈ F₂ then w₂ l else 0), ?_, ?_⟩
            · rw [Finset.sum_add_distrib]
              congr 1
              · rw [← Finset.sum_filter]; simp
              · rw [← Finset.sum_filter]; simp
            · intro l _
              rw [Matrix.mulVec_add]
              by_cases h1 : l ∈ F₁ <;> by_cases h2 : l ∈ F₂ <;>
                simp [h1, h2, hw₁, hw₂, smul_add]
          · rintro c u _ ⟨F, w, rfl, hw⟩
            exact ⟨F, fun l => c • w l, by rw [Finset.smul_sum],
              fun l hl => by rw [Matrix.mulVec_smul, hw l hl, smul_comm]⟩
        rcases hfin with ⟨F, w, hvw, hw⟩
        -- For each l₀ ∈ F, Lagrange interpolation in H jm applied to v recovers w l₀.
        have hlag : ∀ l₀ ∈ F, ∃ P : Polynomial ℂ,
            (Polynomial.aeval (H jm) P).mulVec v = w l₀ := by
          intro l₀ hl₀
          let P : Polynomial ℂ := ∏ l ∈ F.erase l₀,
            Polynomial.C (((l₀ : ℂ) - (l : ℂ))⁻¹) *
              (Polynomial.X - Polynomial.C (l : ℂ))
          have hact : ∀ (Q : Polynomial ℂ) (l : ℤ) (u : Fin n → ℂ),
              (H jm).mulVec u = (l : ℂ) • u →
              (Polynomial.aeval (H jm) Q).mulVec u = Polynomial.eval (l : ℂ) Q • u := by
            intro Q l u hu
            induction Q using Polynomial.induction_on' with
            | add p q ihp ihq =>
              rw [map_add, Matrix.add_mulVec, ihp, ihq, Polynomial.eval_add, add_smul]
            | monomial d c =>
              simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
                Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, smul_mul_assoc, one_mul,
                mul_smul]
              congr 1
              induction d with
              | zero => simp
              | succ d ihd =>
                rw [pow_succ', ← Matrix.mulVec_mulVec, ihd, Matrix.mulVec_smul, hu,
                  smul_smul, pow_succ', mul_comm]
          refine ⟨P, ?_⟩
          rw [hvw, Matrix.mulVec_sum]
          have hterm : ∀ l ∈ F, (Polynomial.aeval (H jm) P).mulVec (w l) =
              if l = l₀ then w l₀ else 0 := by
            intro l hl
            rw [hact P l (w l) (hw l hl), Polynomial.eval_prod]
            by_cases hll : l = l₀
            · subst hll
              have h1 : ∏ x ∈ F.erase l, Polynomial.eval (l : ℂ)
                  (Polynomial.C (((l : ℂ) - (x : ℂ))⁻¹) *
                    (Polynomial.X - Polynomial.C (x : ℂ))) = 1 := by
                refine Finset.prod_eq_one fun x hx => ?_
                have hne : (l : ℂ) - (x : ℂ) ≠ 0 :=
                  sub_ne_zero.mpr (by exact_mod_cast (Finset.ne_of_mem_erase hx).symm)
                simp [inv_mul_cancel₀ hne]
              rw [if_pos rfl, h1, one_smul]
            · rw [if_neg hll]
              have h0 : ∏ x ∈ F.erase l₀, Polynomial.eval (l : ℂ)
                  (Polynomial.C (((l₀ : ℂ) - (x : ℂ))⁻¹) *
                    (Polynomial.X - Polynomial.C (x : ℂ))) = 0 :=
                Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hll, hl⟩) (by simp)
              rw [h0, zero_smul]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hl₀]
        have hw_prev : ∀ l₀ ∈ F, ∀ j : Fin m,
            (H ⟨j.1, by omega⟩).mulVec (w l₀) = (a j : ℂ) • w l₀ := by
          intro l₀ hl₀ j
          rcases hlag l₀ hl₀ with ⟨P, hPv⟩
          have hcommP : H ⟨j.1, by omega⟩ * Polynomial.aeval (H jm) P =
              Polynomial.aeval (H jm) P * H ⟨j.1, by omega⟩ := by
            refine Polynomial.induction_on' P
              (fun p q hp hq => by simp only [map_add, mul_add, add_mul, hp, hq])
              (fun k c => ?_)
            simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
              smul_mul_assoc, mul_smul_comm, one_mul]
            exact congrArg (c • ·) ((Commute.pow_right (hcomm _ jm) k).eq)
          rw [← hPv, Matrix.mulVec_mulVec, hcommP, ← Matrix.mulVec_mulVec, hv j,
            Matrix.mulVec_smul]
        rw [hvw]
        exact Submodule.sum_mem _ fun l hl =>
          Submodule.subset_span ⟨l, hw l hl, hw_prev l hl⟩
      intro v _
      have hprev := ihm (Nat.le_of_succ_le hm) (Submodule.mem_top (x := v))
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun c _ _ ha => Submodule.smul_mem _ c ha) hprev
      rintro u ⟨a, ha⟩
      refine Submodule.span_mono ?_ (hproj 0 a u ha)
      rintro w ⟨l, hl, hw⟩
      refine ⟨Fin.snoc a l, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [Fin.snoc_last, jm] using hl
      · simpa [Fin.snoc_castSucc] using hw i
  have htop := hspan_all r le_rfl
  -- Collect the finitely many weights occurring in a basis expansion of Fin n → ℂ:
  have hfin_wt : ∃ F : Finset (Fin r → ℤ),
      (∀ a ∈ F, eigSpace a ≠ ⊥) ∧
      (⊤ : Submodule ℂ (Fin n → ℂ)) ≤
        Submodule.span ℂ {v | ∃ a ∈ F, v ∈ eigSpace a} := by
    classical
    have hvec : ∀ i : Fin n, ∃ Fi : Finset (Fin r → ℤ),
        (∀ a ∈ Fi, eigSpace a ≠ ⊥) ∧
        (Pi.single i (1 : ℂ) : Fin n → ℂ) ∈
          Submodule.span ℂ {v | ∃ a ∈ Fi, v ∈ eigSpace a} := by
      intro i
      refine Submodule.span_induction
        (p := fun u _ => ∃ Fi : Finset (Fin r → ℤ),
          (∀ a ∈ Fi, eigSpace a ≠ ⊥) ∧
          u ∈ Submodule.span ℂ {v | ∃ a ∈ Fi, v ∈ eigSpace a})
        ?_ ⟨∅, by simp, Submodule.zero_mem _⟩ ?_ ?_
        (htop (Submodule.mem_top (x := (Pi.single i (1 : ℂ) : Fin n → ℂ))))
      · rintro u ⟨a, ha⟩
        by_cases hu : u = 0
        · exact ⟨∅, by simp, hu ▸ Submodule.zero_mem _⟩
        · refine ⟨{a}, ?_, Submodule.subset_span ⟨a, Finset.mem_singleton_self a, fun j => ha j⟩⟩
          intro b hb; rw [Finset.mem_singleton.mp hb]
          intro hbot; apply hu
          have : u ∈ eigSpace a := fun j => ha j
          rw [hbot] at this; exact this
      · rintro u₁ u₂ _ _ ⟨F₁, hF₁, hu₁⟩ ⟨F₂, hF₂, hu₂⟩
        refine ⟨F₁ ∪ F₂, fun a ha => (Finset.mem_union.mp ha).elim (hF₁ a) (hF₂ a),
          Submodule.add_mem _
            (Submodule.span_mono (fun _ hw => by
              rcases hw with ⟨a, ha, hv⟩; exact ⟨a, Finset.mem_union_left F₂ ha, hv⟩) hu₁)
            (Submodule.span_mono (fun _ hw => by
              rcases hw with ⟨a, ha, hv⟩; exact ⟨a, Finset.mem_union_right F₁ ha, hv⟩) hu₂)⟩
      · rintro c u _ ⟨Fi, hFi, hu⟩
        exact ⟨Fi, hFi, Submodule.smul_mem _ c hu⟩
    choose Fi hFi_ne hFi_mem using hvec
    let F := Finset.univ.biUnion Fi
    refine ⟨F, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨i, _, hai⟩
      exact hFi_ne i a hai
    · intro v _
      have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℂ) := by
        ext k; simp [Pi.single_apply]
      rw [hv]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.span_mono (fun _ hw0 => by
          rcases hw0 with ⟨a, ha, hw⟩
          exact ⟨a, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩, hw⟩) (hFi_mem i))
  rcases hfin_wt with ⟨F, hF_ne, hF_span⟩
  let eF := F.equivFin
  refine ⟨F.card, fun p => (eF.symm p).1, fun p q h => eF.symm.injective (Subtype.ext h), ?_, ?_⟩
  · intro p
    rcases Submodule.exists_mem_ne_zero_of_ne_bot (hF_ne _ (eF.symm p).2) with ⟨v, hv, hvne⟩
    exact ⟨v, hvne, hv⟩
  · refine hF_span.trans (Submodule.span_mono ?_)
    rintro v ⟨a, ha, hv⟩
    refine ⟨eF ⟨a, ha⟩, fun j => ?_⟩
    simp only [Equiv.symm_apply_apply]; exact hv j

/-- Base change of a Cartan subalgebra of `mtCommLie A ℚ` is a Cartan subalgebra of
`mtCommLie A ℂ`. -/
noncomputable def cartanBaseChange (A : AbelianVarietyOverNumberField)
    (tQ : LieSubalgebra ℚ (mtCommLie A ℚ)) :
    LieSubalgebra ℂ (mtCommLie A ℂ) where
  toSubmodule := Submodule.span ℂ
    {Z : mtCommLie A ℂ | ∃ Y ∈ tQ,
      Z.1 = Y.1.map (algebraMap ℚ ℂ)}
  lie_mem' := by
    intro U V hU hV
    refine Submodule.span_induction
      (p := fun U _ => ⁅U, V⁆ ∈ Submodule.span ℂ _) ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [add_lie]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha => by rw [smul_lie]; exact Submodule.smul_mem _ c ha) hU
    rintro U ⟨Y₁, hY₁, hU1⟩
    refine Submodule.span_induction
      (p := fun V _ => ⁅U, V⁆ ∈ Submodule.span ℂ _) ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [lie_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha => by rw [lie_smul]; exact Submodule.smul_mem _ c ha) hV
    rintro V ⟨Y₂, hY₂, hV1⟩
    refine Submodule.subset_span ⟨⁅Y₁, Y₂⁆, tQ.lie_mem hY₁ hY₂, ?_⟩
    change U.1 * V.1 - V.1 * U.1 = (Y₁.1 * Y₂.1 - Y₂.1 * Y₁.1).map (algebraMap ℚ ℂ)
    rw [hU1, hV1]
    ext i j; simp [Matrix.mul_apply]

lemma isCartanSubalgebra_baseChange (A : AbelianVarietyOverNumberField)
    (tQ : LieSubalgebra ℚ (mtCommLie A ℚ)) (htQ : tQ.IsCartanSubalgebra) :
    (cartanBaseChange A tQ).IsCartanSubalgebra := by
  let tC := cartanBaseChange A tQ
  have hnil : LieModule.IsNilpotent tC tC := by
    have hnq : LieModule.IsNilpotent tQ tQ := htQ.1
    rcases (LieModule.isNilpotent_iff ℚ tQ tQ).mp hnq with ⟨k, hk⟩
    rw [LieModule.isNilpotent_iff ℂ tC tC]
    refine ⟨k, ?_⟩
    -- lowerCentralSeries ℂ tC tC k is spanned by mapped elements of lowerCentralSeries ℚ tQ tQ k
    have hlcs : ∀ m : ℕ, (LieModule.lowerCentralSeries ℂ tC tC m).toSubmodule ≤
        Submodule.span ℂ {W : tC | ∃ Y : tQ, Y ∈ LieModule.lowerCentralSeries ℚ tQ tQ m ∧
          W.1.1 = Y.1.1.map (algebraMap ℚ ℂ)} := by
      intro m
      induction m with
      | zero =>
        rintro ⟨Z, hZ⟩ _
        have hmem : ∀ U (hU : U ∈ tC),
            (⟨U, hU⟩ : tC) ∈ Submodule.span ℂ
              {W : tC | ∃ Y : tQ, Y ∈ LieModule.lowerCentralSeries ℚ tQ tQ 0 ∧
                W.1.1 = Y.1.1.map (algebraMap ℚ ℂ)} := by
          intro U hU
          exact Submodule.span_induction
            (p := fun U hU => (⟨U, hU⟩ : tC) ∈ Submodule.span ℂ _)
            (fun U hU0 => by
              rcases hU0 with ⟨Y, hY, hUY⟩
              exact Submodule.subset_span ⟨⟨Y, hY⟩, LieSubmodule.mem_top _, hUY⟩)
            (Submodule.zero_mem _)
            (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
            (fun c _ _ ha => Submodule.smul_mem _ c ha) hU
        exact hmem Z hZ
      | succ m ihm =>
        rw [LieModule.lowerCentralSeries_succ]
        change (LieSubmodule.lieSpan ℂ tC _).toSubmodule ≤ _
        have hle : {x : tC | ∃ (u : tC) (v : tC),
            v ∈ LieModule.lowerCentralSeries ℂ tC tC m ∧ ⁅u, v⁆ = x} ⊆
            (Submodule.span ℂ {W : tC | ∃ Y : tQ,
              Y ∈ LieModule.lowerCentralSeries ℚ tQ tQ (m + 1) ∧
              W.1.1 = Y.1.1.map (algebraMap ℚ ℂ)} : Set tC) := by
          rintro _ ⟨⟨u, hu⟩, v, hv, rfl⟩
          have hvs := ihm hv
          have hus : u ∈ tC.toSubmodule := hu
          have hu_gen : ∀ (u₀ : mtCommLie A ℂ), u₀ ∈ tC.toSubmodule →
              ∀ hu₀ : u₀ ∈ tC, ⁅(⟨u₀, hu₀⟩ : tC), v⁆ ∈ Submodule.span ℂ
                {W : tC | ∃ Y : tQ, Y ∈ LieModule.lowerCentralSeries ℚ tQ tQ (m + 1) ∧
                  W.1.1 = Y.1.1.map (algebraMap ℚ ℂ)} := fun u₀ hu₀s =>
            Submodule.span_induction
              (p := fun u₀ hu₀ => ∀ hu₀' : u₀ ∈ tC, ⁅(⟨u₀, hu₀⟩ : tC), v⁆ ∈ _)
              (fun u₀ h0 hu₀' => ?_)
              (fun _ => by
                have hz : (⟨0, tC.zero_mem⟩ : tC) = 0 := rfl
                rw [hz, zero_lie]; exact Submodule.zero_mem _)
              (fun a b ha0 hb0 ha hb hab => by
                have heq : (⟨a + b, hab⟩ : tC) = ⟨a, ha0⟩ + ⟨b, hb0⟩ := rfl
                rw [heq, add_lie]; exact Submodule.add_mem _ (ha ha0) (hb hb0))
              (fun c a ha0 ha hca => by
                have heq : (⟨c • a, hca⟩ : tC) = c • ⟨a, ha0⟩ := rfl
                rw [heq, smul_lie]; exact Submodule.smul_mem _ c (ha ha0)) hu₀s
          refine hu_gen u hus hu
          rcases h0 with ⟨Y₁, hY₁, huY⟩
          let _ := hu₀'
          refine Submodule.span_induction
            (p := fun w _ => ⁅(⟨u₀, Submodule.subset_span ⟨Y₁, hY₁, huY⟩⟩ : tC), w⁆ ∈
              Submodule.span ℂ _)
            ?_ (by simp)
            (fun _ _ _ _ ha hb => by rw [lie_add]; exact Submodule.add_mem _ ha hb)
            (fun c _ _ ha => by rw [lie_smul]; exact Submodule.smul_mem _ c ha) hvs
          rintro w ⟨Y₂, hY₂, hwY⟩
          refine Submodule.subset_span ⟨⁅(⟨Y₁, hY₁⟩ : tQ), Y₂⁆, ?_, ?_⟩
          · rw [LieModule.lowerCentralSeries_succ]
            exact LieSubmodule.subset_lieSpan
              ⟨⟨(⟨Y₁, hY₁⟩ : tQ), LieSubmodule.mem_top _⟩, ⟨Y₂, hY₂⟩, rfl⟩
          · change u₀.1 * w.1.1 - w.1.1 * u₀.1 =
              (Y₁.1 * Y₂.1.1 - Y₂.1.1 * Y₁.1).map (algebraMap ℚ ℂ)
            rw [huY, hwY]; ext i j; simp [Matrix.mul_apply]
        let Ssub : LieSubmodule ℂ tC tC :=
          { toSubmodule := Submodule.span ℂ {W : tC | ∃ Y : tQ,
              Y ∈ LieModule.lowerCentralSeries ℚ tQ tQ (m + 1) ∧
              W.1.1 = Y.1.1.map (algebraMap ℚ ℂ)}
            lie_mem := fun {u w} hw => by
              have hu_cl : ∀ a ∈ tC.toSubmodule, ∀ ha : a ∈ tC,
                  ⁅(⟨a, ha⟩ : tC), w⁆ ∈ Submodule.span ℂ
                    {W : tC | ∃ Y : tQ, Y ∈ LieModule.lowerCentralSeries ℚ tQ tQ (m + 1) ∧
                      W.1.1 = Y.1.1.map (algebraMap ℚ ℂ)} := fun a has =>
                Submodule.span_induction (p := fun a _ => ∀ ha : a ∈ tC, ⁅(⟨a, ha⟩ : tC), w⁆ ∈ _)
                  (fun a h0 ha => by
                    rcases h0 with ⟨Y₁, hY₁, haY⟩
                    refine Submodule.span_induction
                      (p := fun z _ => ⁅(⟨a, ha⟩ : tC), z⁆ ∈ _)
                      (fun z hz0 => by
                        rcases hz0 with ⟨Y₂, hY₂, hzY⟩
                        refine Submodule.subset_span ⟨⁅(⟨Y₁, hY₁⟩ : tQ), Y₂⁆,
                          (LieModule.lowerCentralSeries ℚ tQ tQ (m + 1)).lie_mem hY₂, ?_⟩
                        change a.1 * z.1.1 - z.1.1 * a.1 =
                          (Y₁.1 * Y₂.1.1 - Y₂.1.1 * Y₁.1).map (algebraMap ℚ ℂ)
                        rw [haY, hzY]; ext i j; simp [Matrix.mul_apply])
                      (by rw [lie_zero]; exact Submodule.zero_mem _)
                      (fun _ _ _ _ h1 h2 => by rw [lie_add]; exact Submodule.add_mem _ h1 h2)
                      (fun c _ _ h1 => by rw [lie_smul]; exact Submodule.smul_mem _ c h1) hw)
                  (fun _ => by
                    have hz : (⟨0, tC.zero_mem⟩ : tC) = 0 := rfl
                    rw [hz, zero_lie]; exact Submodule.zero_mem _)
                  (fun a b ha0 hb0 ha hb hab => by
                    have heq : (⟨a + b, hab⟩ : tC) = ⟨a, ha0⟩ + ⟨b, hb0⟩ := rfl
                    rw [heq, add_lie]; exact Submodule.add_mem _ (ha ha0) (hb hb0))
                  (fun c a ha0 ha hca => by
                    have heq : (⟨c • a, hca⟩ : tC) = c • ⟨a, ha0⟩ := rfl
                    rw [heq, smul_lie]; exact Submodule.smul_mem _ c (ha ha0)) has
              exact hu_cl u.1 u.2 u.2 }
        change (LieSubmodule.lieSpan ℂ tC _).toSubmodule ≤ Ssub.toSubmodule
        refine LieSubmodule.lieSpan_le.mpr ?_
        rintro _ ⟨⟨u, _⟩, ⟨v, hv⟩, rfl⟩
        exact hle ⟨u, v, hv, rfl⟩
    rw [eq_bot_iff]
    intro x hx
    have hxs := hlcs k hx
    rw [hk] at hxs
    refine Submodule.span_induction (p := fun x _ => x ∈ (⊥ : LieSubmodule ℂ tC tC)) ?_
      (LieSubmodule.zero_mem _)
      (fun _ _ _ _ ha hb => (⊥ : LieSubmodule ℂ tC tC).add_mem ha hb)
      (fun c _ _ ha => (⊥ : LieSubmodule ℂ tC tC).smul_mem c ha) hxs
    rintro w ⟨Y, hY, hwY⟩
    have hY0 : Y = 0 := hY
    have hw0 : w = 0 := by
      apply Subtype.ext; apply Subtype.ext
      rw [hwY, hY0]; ext i j; simp
    rw [hw0]; exact LieSubmodule.zero_mem _
  refine ⟨hnil, ?_⟩
  refine le_antisymm (fun Z hZ => ?_) (cartanBaseChange A tQ).le_normalizer
  let b := Module.Basis.ofVectorSpace ℚ (mtCommLie A ℚ)
  let bC := mtCommLieBasisMap A b ℂ
  let bR := Module.Basis.ofVectorSpace ℚ ℂ
  let Zα : _ → mtCommLie A ℚ := fun α => ∑ i, bR.repr (bC.repr Z i) α • b i
  -- Now reassemble Z = ∑_{α ∈ s} bR α • (Zα α)_ℂ ∈ tC!
  have hZα_in : ∀ α, Zα α ∈ tQ := by
    intro α
    -- Call hmem_tQ_of_map cleanly:
    rw [← htQ.2, LieSubalgebra.mem_normalizer_iff]
    intro Y hY
    let YC : mtCommLie A ℂ :=
      ⟨Y.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) Y.2⟩
    have hbrC : ⁅Z, YC⁆ ∈ tC :=
      (LieSubalgebra.mem_normalizer_iff tC Z).mp hZ YC (Submodule.subset_span ⟨Y, hY, rfl⟩)
    by_contra hnot
    rcases Submodule.exists_le_ker_of_notMem hnot with ⟨φ, hφ_ne, hφ_ker⟩
    let φC : mtCommLie A ℂ →ₗ[ℂ] ℂ :=
      bC.constr ℂ (fun i => algebraMap ℚ ℂ (φ (b i)))
    have hφmap : ∀ W : mtCommLie A ℚ,
        φC ⟨W.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) W.2⟩ =
          algebraMap ℚ ℂ (φ W) := by
      intro W
      have hWeq : (⟨W.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) W.2⟩ :
          mtCommLie A ℂ) = ∑ j, algebraMap ℚ ℂ (b.repr W j) • bC j := by
        apply Subtype.ext
        have hbC_v : ∀ j, (bC j).1 = (b j).1.map (algebraMap ℚ ℂ) := fun j => by
          change (mtCommLieBasisMap A b ℂ j).1 = _
          unfold mtCommLieBasisMap; rw [Module.Basis.mk_apply]
        have hw : W.1 = ∑ j, b.repr W j • (b j).1 := by
          have hs := congrArg Subtype.val (b.sum_repr W).symm
          rwa [AddSubmonoidClass.coe_finsetSum] at hs
        change W.1.map (algebraMap ℚ ℂ) = (∑ j, algebraMap ℚ ℂ (b.repr W j) • bC j).1
        rw [hw, AddSubmonoidClass.coe_finsetSum]
        ext p q
        simp only [SetLike.val_smul, hbC_v, Matrix.map_apply, Matrix.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
      rw [hWeq, map_sum]
      simp only [map_smul, φC, Module.Basis.constr_basis, smul_eq_mul, ← map_mul, ← map_sum]
      congr 1; conv_rhs => rw [← b.sum_repr W]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    have hφC_tC : ∀ U ∈ tC, φC U = 0 := fun U hU =>
      Submodule.span_induction (p := fun U _ => φC U = 0)
        (fun U (hU0 : ∃ Y₀ ∈ tQ, U.1 = Y₀.1.map (algebraMap ℚ ℂ)) => by
          rcases hU0 with ⟨Y₀, hY₀, hUY₀⟩
          have hU : U = ⟨Y₀.1.map (algebraMap ℚ ℂ),
              mtCommLie_map A (Algebra.ofId ℚ ℂ) Y₀.2⟩ := Subtype.ext hUY₀
          rw [hU, hφmap, show φ Y₀ = 0 from hφ_ker hY₀, map_zero])
        (map_zero φC)
        (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c _ _ ha => by rw [map_smul, ha, smul_zero]) hU
    have h0 : bR.repr (φC ⁅Z, YC⁆) α = 0 := by
      rw [hφC_tC _ hbrC, map_zero, Finsupp.zero_apply]
    have hZsum : Z = ∑ i, bC.repr Z i • bC i := (bC.sum_repr Z).symm
    have hbiY : ∀ i, ⁅bC i, YC⁆ =
        ⟨⁅b i, Y⁆.1.map (algebraMap ℚ ℂ),
          mtCommLie_map A (Algebra.ofId ℚ ℂ) ⁅b i, Y⁆.2⟩ := by
      intro i; apply Subtype.ext
      ext p q; simp [bC, YC, mtCommLieBasisMap, Ring.lie_def, Matrix.mul_apply]
    nth_rw 1 [hZsum] at h0
    simp only [sum_lie, smul_lie, map_sum, map_smul, hbiY, hφmap, smul_eq_mul] at h0
    have hsc : ∀ (c : ℂ) (q : ℚ), c * algebraMap ℚ ℂ q = q • c := fun c q => by
      rw [mul_comm, Algebra.smul_def]
    have h0' : ∑ i, φ ⁅b i, Y⁆ * bR.repr (bC.repr Z i) α = 0 := by
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at h0
      rw [← h0]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsc, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have heq : φ ⁅Zα α, Y⁆ = ∑ i, φ ⁅b i, Y⁆ * bR.repr (bC.repr Z i) α := by
      simp only [Zα, sum_lie, smul_lie, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact hφ_ne (heq.trans h0')
  classical
  let s := Finset.univ.biUnion fun i => (bR.repr (bC.repr Z i)).support
  have hZeq : Z = ∑ α ∈ s, bR α •
      (⟨(Zα α).1.map (algebraMap ℚ ℂ),
        mtCommLie_map A (Algebra.ofId ℚ ℂ) (Zα α).2⟩ : mtCommLie A ℂ) := by
    have hmapZα : ∀ α, (⟨(Zα α).1.map (algebraMap ℚ ℂ),
        mtCommLie_map A (Algebra.ofId ℚ ℂ) (Zα α).2⟩ : mtCommLie A ℂ) =
        ∑ i, algebraMap ℚ ℂ (bR.repr (bC.repr Z i) α) • bC i := by
      intro α; apply Subtype.ext
      have hbC_val : ∀ i, (bC i).1 = (b i).1.map (algebraMap ℚ ℂ) := fun i => by
        change (mtCommLieBasisMap A b ℂ i).1 = _
        unfold mtCommLieBasisMap; rw [Module.Basis.mk_apply]
      have hZα_val : (Zα α).1 = ∑ i, bR.repr (bC.repr Z i) α • (b i).1 :=
        AddSubmonoidClass.coe_finsetSum _ _
      change (Zα α).1.map (algebraMap ℚ ℂ) =
        (∑ i, algebraMap ℚ ℂ (bR.repr (bC.repr Z i) α) • bC i).1
      rw [hZα_val, AddSubmonoidClass.coe_finsetSum]
      ext p q
      simp only [SetLike.val_smul, hbC_val, Matrix.map_apply, Matrix.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun _ _ => by
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    simp_rw [hmapZα, Finset.smul_sum]
    rw [Finset.sum_comm]
    nth_rw 1 [← bC.sum_repr Z]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← smul_assoc, smul_eq_mul]
    rw [← Finset.sum_smul]
    congr 1
    have hsum := bR.linearCombination_repr (bC.repr Z i)
    rw [Finsupp.linearCombination_apply] at hsum
    change (bR.repr (bC.repr Z i)).sum (fun α c => c • bR α) = bC.repr Z i at hsum
    have hsub : (bR.repr (bC.repr Z i)).support ⊆ s :=
      fun α hα => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hα⟩
    have hss : ∑ α ∈ s, bR.repr (bC.repr Z i) α • bR α = bC.repr Z i :=
      (Finset.sum_subset hsub fun α _ hα => by
        have h0 : bR.repr (bC.repr Z i) α = 0 := Finsupp.notMem_support_iff.mp hα
        rw [h0, zero_smul]).symm.trans (by rwa [Finsupp.sum] at hsum)
    conv_lhs => rw [← hss]
    exact Finset.sum_congr rfl fun α _ => by rw [Algebra.smul_def, mul_comm]
  rw [hZeq]
  exact Submodule.sum_mem _ fun α _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Zα α, hZα_in α, rfl⟩)

/-- Base-`(2M+1)` digit uniqueness: if `∀ j, d₁ j < B ∧ d₂ j < B` and
`∑ j : Fin r, d₁ j * B^j = ∑ j : Fin r, d₂ j * B^j`, then `d₁ = d₂`. -/
lemma base_digits_unique (B : ℕ) (hB : 0 < B) :
    ∀ (r : ℕ) (d₁ d₂ : Fin r → ℕ),
      (∀ j, d₁ j < B) → (∀ j, d₂ j < B) →
      ∑ j : Fin r, d₁ j * B ^ j.1 = ∑ j : Fin r, d₂ j * B ^ j.1 →
      d₁ = d₂ := by
  intro r
  induction r with
  | zero => intro d₁ d₂ _ _ _; ext j; exact Fin.elim0 j
  | succ r ih =>
    intro d₁ d₂ h1 h2 hsum
    have hsplit : ∀ d : Fin (r + 1) → ℕ,
        ∑ j : Fin (r + 1), d j * B ^ j.1 =
          d 0 + B * ∑ i : Fin r, d i.succ * B ^ i.1 := by
      intro d
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit d₁, hsplit d₂] at hsum
    have h0 : d₁ 0 = d₂ 0 := by
      have hm := congrArg (· % B) hsum
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h1 0),
        Nat.mod_eq_of_lt (h2 0)] at hm
      exact hm
    rw [h0] at hsum
    have hrest : ∑ i : Fin r, d₁ i.succ * B ^ i.1 = ∑ i : Fin r, d₂ i.succ * B ^ i.1 :=
      Nat.eq_of_mul_eq_mul_left hB (add_left_cancel hsum)
    have hsucc := ih (fun i => d₁ i.succ) (fun i => d₂ i.succ)
      (fun i => h1 i.succ) (fun i => h2 i.succ) hrest
    ext j
    exact Fin.cases h0 (fun i => congrFun hsucc i) j

/-- Polynomial vanishing on `ℚ^m` (embedded in `ℂ^m`) is the zero polynomial. -/
lemma mvPoly_eq_zero_of_eval_rat_zero :
    ∀ (m : ℕ) (F : MvPolynomial (Fin m) ℂ),
      (∀ q : Fin m → ℚ, MvPolynomial.eval (fun i => (q i : ℂ)) F = 0) → F = 0 := by
  intro m
  induction m with
  | zero =>
    intro F hF
    rw [MvPolynomial.eq_C_of_isEmpty F]
    have h0 := hF Fin.elim0
    rw [MvPolynomial.eq_C_of_isEmpty F, MvPolynomial.eval_C] at h0
    rw [h0, map_zero]
  | succ m ih =>
    intro F hF
    let e := MvPolynomial.finSuccEquiv ℂ m
    apply e.injective
    rw [map_zero]
    let P : Polynomial (MvPolynomial (Fin m) ℂ) := e F
    change P = 0; apply Polynomial.ext; intro d; rw [Polynomial.coeff_zero]
    refine ih (P.coeff d) fun q => ?_
    let p : Polynomial ℂ := P.map (MvPolynomial.eval (fun i => (q i : ℂ)))
    have hp_zero : p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinf : (Set.range (fun r : ℚ => (r : ℂ))).Infinite :=
        Set.infinite_range_of_injective Rat.cast_injective
      refine hinf.mono ?_
      rintro _ ⟨r, rfl⟩
      change Polynomial.eval (r : ℂ) p = 0
      have hev := MvPolynomial.eval_eq_eval_mv_eval' (fun i => (q i : ℂ)) (r : ℂ) F
      let rq : Fin (m + 1) → ℚ := Fin.cons r q
      have h0 := hF rq
      have hcons : (fun i : Fin (m + 1) => (rq i : ℂ)) =
          Fin.cons (r : ℂ) (fun i : Fin m => (q i : ℂ)) := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [rq]
      rw [hcons, hev] at h0
      exact h0
    have := congrArg (fun Q : Polynomial ℂ => Q.coeff d) hp_zero
    simpa [p] using this

/-- Hyperplane avoidance over `ℚ`: given finitely many nonzero vectors `w_i : Fin r → ℂ`,
there exists `q : Fin r → ℚ` with `∑ k, (q k : ℂ) * w_i k ≠ 0` for all `i`. -/
lemma exists_rat_avoiding_hyperplanes {r t : ℕ} (w : Fin t → Fin r → ℂ)
    (hw : ∀ i, w i ≠ 0) :
    ∃ q : Fin r → ℚ, ∀ i, ∑ k, (q k : ℂ) * w i k ≠ 0 := by
  by_contra hall
  push Not at hall
  let F : MvPolynomial (Fin r) ℂ :=
    ∏ i : Fin t, ∑ k : Fin r, MvPolynomial.C (w i k) * MvPolynomial.X k
  have hF0 : F = 0 := by
    refine mvPoly_eq_zero_of_eval_rat_zero r F fun q => ?_
    rcases hall q with ⟨i, hi⟩
    simp only [F, map_prod, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [← hi]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hFne : F ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    intro h0
    apply hw i
    ext k
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single k 1)) h0
    simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_eq_single_iff] at hc
    exact hc
  exact hFne hF0

/-- Dedekind character-independence + base-`B` digit uniqueness extracts a zero weight
from the Galois-norm eigenvalue-`1` condition over `Lˣ`. -/
private lemma exists_zero_weight_of_norm_eigen
    {r s : ℕ} (hs_pos : 0 < s) (wt : Fin s → Fin r → ℤ)
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (embL : L →ₐ[ℚ] ℂ)
    (galAct : (L ≃ₐ[ℚ] L) → Fin s → Fin s)
    (hgal1 : ∀ p, galAct (1 : L ≃ₐ[ℚ] L)⁻¹ p = p)
    (hnorm_eigen : ∀ z : Fin r → Lˣ, ∃ p : Fin s,
      ∏ j : Fin r, ∏ σ : (L ≃ₐ[ℚ] L),
        embL (σ (z j).1) ^ wt (galAct σ⁻¹ p) j = 1) :
    ∃ p₀ : Fin s, ∀ j : Fin r, wt p₀ j = 0 := by
  classical
  -- Deduce ∃ p₀ : Fin s, ∀ j : Fin r, wt p₀ j = 0 via polynomial identity + Artin independence!
  let M : ℕ := 1 + Finset.univ.sup (fun pj : Fin s × Fin r => (wt pj.1 pj.2).natAbs)
  have hM_bound : ∀ (p : Fin s) (j : Fin r),
      (wt p j).natAbs < M ∧ 0 < wt p j + (M : ℤ) := by
    intro p j
    have hle : (wt p j).natAbs ≤
        Finset.univ.sup (fun pj : Fin s × Fin r => (wt pj.1 pj.2).natAbs) :=
      Finset.le_sup (f := fun pj : Fin s × Fin r => (wt pj.1 pj.2).natAbs)
        (Finset.mem_univ (p, j))
    have hlt : (wt p j).natAbs < M := by omega
    refine ⟨hlt, ?_⟩
    have habs : -((wt p j).natAbs : ℤ) ≤ wt p j := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
    omega
  let d := Module.finrank ℚ L
  let bL : Module.Basis (Fin d) ℚ L := Module.finBasis ℚ L
  let linForm : Fin r → (L ≃ₐ[ℚ] L) → MvPolynomial (Fin (r * d)) ℂ := fun j σ =>
    ∑ k : Fin d, MvPolynomial.C (embL (σ (bL k))) *
      MvPolynomial.X (finProdFinEquiv (j, k))
  let expNat : Fin s → Fin r → (L ≃ₐ[ℚ] L) → ℕ := fun p j σ =>
    (wt (galAct σ⁻¹ p) j + (M : ℤ)).toNat
  let Ffac : Fin s → MvPolynomial (Fin (r * d)) ℂ := fun p =>
    (∏ j : Fin r, ∏ σ : (L ≃ₐ[ℚ] L), linForm j σ ^ expNat p j σ) -
    (∏ j : Fin r, ∏ σ : (L ≃ₐ[ℚ] L), linForm j σ ^ M)
  let Fpoly : MvPolynomial (Fin (r * d)) ℂ := ∏ p : Fin s, Ffac p
  have hFpoly_zero : Fpoly = 0 := by
    refine mvPoly_eq_zero_of_eval_rat_zero (r * d) Fpoly fun q => ?_
    let z : Fin r → L := fun j => ∑ k : Fin d, q (finProdFinEquiv (j, k)) • bL k
    have hlin_eval : ∀ j σ,
        MvPolynomial.eval (fun idx => (q idx : ℂ)) (linForm j σ) = embL (σ (z j)) := by
      intro j σ
      simp only [linForm, z, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Algebra.smul_def, σ.commutes, embL.commutes]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]; rfl
    by_cases hz0 : ∃ j, z j = 0
    · rcases hz0 with ⟨j₀, hj₀⟩
      have hfac0 : ∀ p : Fin s,
          MvPolynomial.eval (fun idx => (q idx : ℂ)) (Ffac p) = 0 := by
        intro p
        have h1 : ∏ j : Fin r, ∏ σ : (L ≃ₐ[ℚ] L),
            embL (σ (z j)) ^ expNat p j σ = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          refine Finset.prod_eq_zero (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)) ?_
          have hpos : 0 < expNat p j₀ 1 := by
            have := (hM_bound (galAct 1⁻¹ p) j₀).2
            simp only [expNat]; omega
          simp [hj₀, zero_pow (Nat.ne_of_gt hpos)]
        have h2 : ∏ j : Fin r, ∏ σ : (L ≃ₐ[ℚ] L), embL (σ (z j)) ^ M = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          refine Finset.prod_eq_zero (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)) ?_
          have hMpos : M ≠ 0 := by simp [M]
          simp [hj₀, zero_pow hMpos]
        simp only [Ffac, map_sub, map_prod, map_pow, hlin_eval, h1, h2, sub_self]
      let p0 : Fin s := ⟨0, hs_pos⟩
      have hp0 : MvPolynomial.eval (fun idx => (q idx : ℂ)) (Ffac p0) = 0 := hfac0 p0
      rw [map_prod]
      exact Finset.prod_eq_zero_iff.mpr ⟨p0, Finset.mem_univ p0, hp0⟩
    · push Not at hz0
      let zU : Fin r → Lˣ := fun j => Units.mk0 (z j) (hz0 j)
      rcases hnorm_eigen zU with ⟨p, hp⟩
      rw [map_prod]
      refine Finset.prod_eq_zero_iff.mpr ⟨p, Finset.mem_univ p, ?_⟩
      simp only [Ffac, map_sub, map_prod, map_pow, hlin_eval]
      apply sub_eq_zero.mpr
      have hmul : (∏ j : Fin r, ∏ σ : (L ≃ₐ[ℚ] L), embL (σ (z j)) ^ expNat p j σ) =
          (∏ j : Fin r, ∏ σ : (L ≃ₐ[ℚ] L), embL (σ (z j)) ^ wt (galAct σ⁻¹ p) j) *
          (∏ j : Fin r, ∏ σ : (L ≃ₐ[ℚ] L), embL (σ (z j)) ^ M) := by
        simp_rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun σ _ => ?_
        have hne : embL (σ (z j)) ≠ 0 := fun h0 =>
          hz0 j (σ.injective (embL.injective (by simpa using h0)))
        have hexp : (expNat p j σ : ℤ) = wt (galAct σ⁻¹ p) j + (M : ℤ) :=
          Int.toNat_of_nonneg (le_of_lt (hM_bound (galAct σ⁻¹ p) j).2)
        rw [← zpow_natCast, ← zpow_natCast (embL (σ (z j))) M, ← zpow_add₀ hne, hexp]
      rw [hmul, show (∏ j, ∏ σ, embL (σ (z j)) ^ wt (galAct σ⁻¹ p) j) = 1 from hp, one_mul]
  -- By Dedekind linear independence of characters, choose w : Fin (r*d) → ℂ setting
  -- linForm j σ = 2^{(2M+1)^j} for σ = 1 and 1 for σ ≠ 1!
  have hcard_gal : Fintype.card (L ≃ₐ[ℚ] L) = d := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L
  let egal : Fin d ≃ (L ≃ₐ[ℚ] L) := (Fintype.equivFinOfCardEq hcard_gal).symm
  let Tgal : Matrix (Fin d) (Fin d) ℂ := fun a k => embL (egal a (bL k))
  have hTgal_det : Tgal.det ≠ 0 := by
    intro hdet
    rcases Matrix.exists_vecMul_eq_zero_iff.mpr hdet with ⟨c, hc_ne, hcT⟩
    have hli : LinearIndependent ℂ
        (fun σ : L ≃ₐ[ℚ] L => (fun x : L => embL (σ x))) :=
      (linearIndependent_monoidHom L ℂ).comp
        (fun σ : L ≃ₐ[ℚ] L => (embL.toRingHom.comp σ.toRingHom).toMonoidHom)
        (fun σ₁ σ₂ h => AlgEquiv.ext fun x =>
          embL.injective (DFunLike.congr_fun h x))
    have hrel : ∑ a : Fin d, c a • (fun x : L => embL (egal a x)) = 0 := by
      funext x
      have hx := (bL.sum_repr x).symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hx]
      simp only [map_sum, Algebra.smul_def, map_mul, AlgEquiv.commutes, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk := congrFun hcT k
      simp only [Matrix.vecMul, dotProduct, Tgal, Pi.zero_apply] at hk
      have hpull : ∑ a : Fin d, c a * (embL (algebraMap ℚ L (bL.repr x k)) *
          embL (egal a (bL k))) =
          embL (algebraMap ℚ L (bL.repr x k)) * ∑ a : Fin d, c a * embL (egal a (bL k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hpull, hk, mul_zero]
    have hli' := hli.comp egal egal.injective
    have hall0 := Fintype.linearIndependent_iff.mp hli' c hrel
    exact hc_ne (funext hall0)
  let B : ℕ := 2 * M + 1
  let target : Fin r → Fin d → ℂ := fun j a =>
    if egal a = 1 then (2 : ℂ) ^ (B ^ j.1) else 1
  let wj : Fin r → Fin d → ℂ := fun j => Tgal⁻¹.mulVec (target j)
  have hwj_spec : ∀ (j : Fin r) (σ : (L ≃ₐ[ℚ] L)),
      ∑ k : Fin d, embL (σ (bL k)) * wj j k =
        if σ = 1 then (2 : ℂ) ^ (B ^ j.1) else 1 := by
    intro j σ
    have ha := congrFun (show Tgal.mulVec (wj j) = target j by
      simp [wj, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTgal_det.isUnit]) (egal.symm σ)
    simpa [Matrix.mulVec, dotProduct, Tgal, target] using ha
  let w : Fin (r * d) → ℂ := fun idx =>
    wj (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hev0 : MvPolynomial.eval w Fpoly = 0 := by rw [hFpoly_zero, map_zero]
  have hlin_w : ∀ j σ, MvPolynomial.eval w (linForm j σ) =
      if σ = 1 then (2 : ℂ) ^ (B ^ j.1) else 1 := by
    intro j σ
    simp only [linForm, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      w, Equiv.symm_apply_apply]
    exact hwj_spec j σ
  simp only [Fpoly, Ffac, map_prod, map_sub, map_pow, hlin_w] at hev0
  rcases Finset.prod_eq_zero_iff.mp hev0 with ⟨p₀, _, hp₀⟩
  have hpow_eq : ∀ f : (L ≃ₐ[ℚ] L) → ℕ, ∀ j : Fin r,
      ∏ σ : (L ≃ₐ[ℚ] L), (if σ = 1 then (2 : ℂ) ^ (B ^ j.1) else 1) ^ f σ =
        (2 : ℂ) ^ (f 1 * B ^ j.1) := by
    intro f j
    rw [Finset.prod_eq_single (1 : L ≃ₐ[ℚ] L)]
    · rw [if_pos rfl, ← pow_mul, mul_comm]
    · intro σ _ hσ; simp [hσ]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hpow_eq, Finset.prod_pow_eq_pow_sum] at hp₀
  have h2eq : (2 : ℕ) ^ (∑ j : Fin r, expNat p₀ j 1 * B ^ j.1) =
      (2 : ℕ) ^ (∑ j : Fin r, M * B ^ j.1) := by
    have hc := sub_eq_zero.mp hp₀
    exact_mod_cast hc
  have hsum_eq : ∑ j : Fin r, expNat p₀ j 1 * B ^ j.1 = ∑ j : Fin r, M * B ^ j.1 :=
    Nat.pow_right_injective (by norm_num : 1 < 2) h2eq
  have hgal1_p₀ : galAct (1 : L ≃ₐ[ℚ] L)⁻¹ p₀ = p₀ := hgal1 p₀
  have hdig := base_digits_unique B (by simp [B]) r
    (fun j => expNat p₀ j 1) (fun _ => M)
    (fun j => by
      have hb := hM_bound p₀ j
      have habs := Int.le_natAbs (a := wt p₀ j)
      simp only [expNat, hgal1, B]; omega)
    (fun _ => by simp [B]; omega)
    hsum_eq
  have hwt0 : ∀ j : Fin r, wt p₀ j = 0 := by
    intro j
    have hj : expNat p₀ j 1 = M := congrFun hdig j
    have hb := (hM_bound p₀ j).2
    simp only [expNat, hgal1_p₀] at hj
    omega
  exact ⟨p₀, hwt0⟩

/-- Galois-norm zero-weight core: given commuting matrices `H j ∈ mtDerLie A ℂ` with
simultaneous integer weights `wt : Fin s → Fin r → ℤ`, a rational matrix `Y₀M` whose
complexification acts by distinct eigenvalues `embL (μL p)` inside a finite Galois
extension `L/ℚ`, if every `g ∈ mumfordTateDerivedPts A ℚ` fixes a nonzero vector in
`ℚ^{2g}`, then some weight `wt p₀` is identically zero. -/
private lemma exists_zero_weight_of_galois_norm (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    (h1 : ∀ g ∈ mumfordTateDerivedPts A ℚ, ∃ v : H1Rat A, v ≠ 0 ∧ g.1.mulVec v = v)
    {r s : ℕ} {H : Fin r → Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ}
    (hH_mem : ∀ j, H j ∈ mtCommLie A ℂ)
    {wt : Fin s → Fin r → ℤ}
    (hwt_ne : ∀ p, ∃ v : Fin (2 * A.g) → ℂ, v ≠ 0 ∧ ∀ j, (H j).mulVec v = (wt p j : ℂ) • v)
    (hwt_span : (⊤ : Submodule ℂ (Fin (2 * A.g) → ℂ)) ≤
      Submodule.span ℂ {v | ∃ p, ∀ j, (H j).mulVec v = (wt p j : ℂ) • v})
    {Y₀M : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ}
    {Y₀CM : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ}
    (hY₀C_mat : Y₀CM = Y₀M.map (algebraMap ℚ ℂ))
    {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (embL : L →ₐ[ℚ] ℂ)
    {μL : Fin s → L} (hμL_inj : Function.Injective μL)
    (hY₀_act : ∀ (p : Fin s) (v : Fin (2 * A.g) → ℂ),
      (∀ j, (H j).mulVec v = (wt p j : ℂ) • v) → Y₀CM.mulVec v = embL (μL p) • v) :
    ∃ p₀ : Fin s, ∀ j : Fin r, wt p₀ j = 0 := by
  classical
  -- Lagrange basis polynomials E_p ∈ L[X] with eval (μL q) (E_p) = δ_{pq}:
  let lagP : Fin s → Polynomial L := fun p =>
    ∏ q ∈ Finset.univ.erase p,
      Polynomial.C ((μL p - μL q)⁻¹) * (Polynomial.X - Polynomial.C (μL q))
  have hlag_eval : ∀ p q : Fin s, Polynomial.eval (μL q) (lagP p) = if q = p then 1 else 0 := by
    intro p q
    simp only [lagP, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    by_cases hqp : q = p
    · subst hqp; rw [if_pos rfl]
      refine Finset.prod_eq_one fun x hx => ?_
      have hne : μL q - μL x ≠ 0 :=
        sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hx).symm (hμL_inj h)
      exact inv_mul_cancel₀ hne
    · rw [if_neg hqp]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩) (by simp)
  -- Action of Polynomial.aeval Y₀L Q on a weight-p vector (over ℂ):
  let Y₀L : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) L := Y₀M.map (algebraMap ℚ L)
  have haeval_act : ∀ (Q : Polynomial L) (p : Fin s) (v : Fin (2 * A.g) → ℂ),
      (∀ j, (H j).mulVec v = (wt p j : ℂ) • v) →
      ((Polynomial.aeval Y₀L Q).map embL.toRingHom).mulVec v =
        embL (Polynomial.eval (μL p) Q) • v := by
    intro Q p v hv
    have hYv : Y₀CM.mulVec v = embL (μL p) • v := hY₀_act p v hv
    have hYL_map : Y₀L.map embL.toRingHom = Y₀CM := by
      rw [hY₀C_mat]; ext a b; simp [Y₀L]
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ ih₁ ih₂ =>
      rw [map_add, Matrix.map_add _ (map_add _), Matrix.add_mulVec, ih₁, ih₂,
        Polynomial.eval_add, map_add, add_smul]
    | monomial d c =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      have hsm : (c • Y₀L ^ d).map embL.toRingHom =
          embL c • (Y₀L.map embL.toRingHom) ^ d := by
        have hpow : ∀ m : ℕ, (Y₀L ^ m).map embL.toRingHom = (Y₀L.map embL.toRingHom) ^ m := by
          intro m; induction m with
          | zero => ext a b; by_cases h : a = b <;> simp [h]
          | succ m ihm => rw [pow_succ, Matrix.map_mul, ihm, pow_succ]
        rw [← hpow]; ext a b; simp
      rw [hsm, hYL_map, Matrix.smul_mulVec, mul_smul]
      clear hsm
      congr 1
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihd, Matrix.mulVec_smul, hYv,
          smul_smul, ← pow_succ]
  have hmat_eq_of_wt : ∀ M₁ M₂ : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ,
      (∀ (p : Fin s) (v : Fin (2 * A.g) → ℂ),
        (∀ j, (H j).mulVec v = (wt p j : ℂ) • v) → M₁.mulVec v = M₂.mulVec v) →
      M₁ = M₂ := by
    intro M₁ M₂ hact
    have hall : ∀ v : Fin (2 * A.g) → ℂ, M₁.mulVec v = M₂.mulVec v := fun v =>
      Submodule.span_induction
        (p := fun u _ => M₁.mulVec u = M₂.mulVec u)
        (fun u hu => by rcases hu with ⟨p, hp⟩; exact hact p u hp)
        (by simp)
        (fun _ _ _ _ ha hb => by rw [Matrix.mulVec_add, Matrix.mulVec_add, ha, hb])
        (fun c _ _ ha => by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ha])
        (hwt_span (Submodule.mem_top (x := v)))
    ext a b
    simpa using congrFun (hall (Pi.single b 1)) a
  -- Also: the set {μL p | p : Fin s} is stable under Gal(L/ℚ)!
  have hgal_perm : ∀ (σ : L ≃ₐ[ℚ] L) (p : Fin s), ∃ q : Fin s, σ (μL p) = μL q := by
    intro σ p
    -- If σ (μL p) ∉ range μL, then Y₀L - σ(μL p) • 1 acts invertibly on all weight spaces,
    -- yet its determinant is eval (σ(μL p)) cp = σ(eval (μL p) cp) = 0!
    by_contra hnot
    push Not at hnot
    let Pinv : Polynomial L := ∑ q : Fin s,
      Polynomial.C ((μL q - σ (μL p))⁻¹) * lagP q
    have hmul1 : ((Y₀L - σ (μL p) • 1) * Polynomial.aeval Y₀L Pinv).map embL.toRingHom = 1 := by
      apply hmat_eq_of_wt
      intro q v hv
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, haeval_act Pinv q v hv,
        Matrix.mulVec_smul, Matrix.map_sub _ (map_sub _), Matrix.sub_mulVec]
      have hYL_map : Y₀L.map embL.toRingHom = Y₀CM := by
        rw [hY₀C_mat]; ext a b; simp [Y₀L]
      have hsc_map : (σ (μL p) • (1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) L)).map
          embL.toRingHom =
          embL (σ (μL p)) • 1 := by
        ext a b; by_cases h : a = b <;> simp [h]
      rw [hYL_map, hsc_map, hY₀_act q v hv, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← sub_smul, smul_smul]
      have hev : Polynomial.eval (μL q) Pinv = (μL q - σ (μL p))⁻¹ := by
        simp [Pinv, Polynomial.eval_finsetSum, hlag_eval]
      have hne : embL (μL q) - embL (σ (μL p)) ≠ 0 :=
        sub_ne_zero.mpr fun h => hnot q (embL.injective h.symm)
      rw [hev, map_inv₀, map_sub, inv_mul_cancel₀ hne, one_smul]
    have hdet1 : ((Y₀L - σ (μL p) • 1).map embL.toRingHom).det ≠ 0 := by
      intro hd0
      have := congrArg Matrix.det hmul1
      rw [Matrix.map_mul, Matrix.det_mul, hd0, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    have hdet0 : ((Y₀L - σ (μL p) • 1).map embL.toRingHom).det = 0 := by
      have hneg : (Y₀L - σ (μL p) • 1).map embL.toRingHom =
          -(Matrix.scalar (Fin (2 * A.g)) (embL (σ (μL p))) -
            Y₀M.map (algebraMap ℚ ℂ)) := by
        have hcast : ∀ q : ℚ, embL.toRingHom (algebraMap ℚ L q) = algebraMap ℚ ℂ q :=
          embL.commutes
        ext a b; by_cases h : a = b
        · subst h
          simp only [Y₀L, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply_eq, smul_eq_mul, mul_one, map_sub, hcast, Matrix.neg_apply,
            Matrix.scalar_apply, Matrix.diagonal_apply_eq, neg_sub]; rfl
        · simp only [Y₀L, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply_ne h, smul_eq_mul, mul_zero, sub_zero, hcast, Matrix.neg_apply,
            Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h, zero_sub, neg_neg]
      rw [hneg, Matrix.det_neg, ← Matrix.eval_charpoly, Matrix.charpoly_map]
      have hrootL : Polynomial.aeval (μL p) Y₀M.charpoly = 0 := by
        apply embL.injective
        change embL (Polynomial.aeval (μL p) Y₀M.charpoly) = embL 0
        rw [map_zero, ← Polynomial.aeval_algHom_apply embL, Polynomial.aeval_def,
          Polynomial.eval₂_eq_eval_map]
        rcases hwt_ne p with ⟨v, hvne, hv⟩
        have hYv : Y₀CM.mulVec v = embL (μL p) • v := hY₀_act p v hv
        have hd : (Matrix.scalar (Fin (2 * A.g)) (embL (μL p)) - Y₀CM).det = 0 :=
          Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, by
            simp [Matrix.sub_mulVec, Matrix.scalar_apply, hYv]⟩
        rwa [hY₀C_mat, ← Matrix.eval_charpoly, Matrix.charpoly_map] at hd
      have hrootσ : Polynomial.aeval (σ (μL p)) Y₀M.charpoly = 0 := by
        have hs := Polynomial.aeval_algHom_apply σ.toAlgHom (μL p) Y₀M.charpoly
        change Polynomial.aeval (σ (μL p)) Y₀M.charpoly =
          σ (Polynomial.aeval (μL p) Y₀M.charpoly) at hs
        rw [hs, hrootL, map_zero]
      have hrootC : Polynomial.eval (embL (σ (μL p))) (Y₀M.charpoly.map (algebraMap ℚ ℂ)) = 0 := by
        rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def,
          Polynomial.aeval_algHom_apply embL, hrootσ, map_zero]
      rw [hrootC, mul_zero]
    exact hdet1 hdet0
  -- Construct 1-parameter subgroup matrices Λ(j, z) ∈ GL_{2g}(L) for z ∈ Lˣ!
  let cocharPoly : Fin r → Lˣ → Polynomial L := fun j z =>
    ∑ p : Fin s, Polynomial.C ((z ^ (wt p j) : Lˣ) : L) * lagP p
  let cocharGL : Fin r → Lˣ → GeneralLinearGroup (Fin (2 * A.g)) L := fun j z =>
    { val := Polynomial.aeval Y₀L (cocharPoly j z)
      inv := Polynomial.aeval Y₀L (cocharPoly j z⁻¹)
      val_inv := by
        apply Matrix.ext; intro a b
        apply embL.injective
        have h1 : ((Polynomial.aeval Y₀L (cocharPoly j z) *
            Polynomial.aeval Y₀L (cocharPoly j z⁻¹)).map embL.toRingHom) = 1 := by
          apply hmat_eq_of_wt
          intro p v hv
          rw [← map_mul, haeval_act _ p v hv, Polynomial.eval_mul]
          have he1 : Polynomial.eval (μL p) (cocharPoly j z) = ((z ^ wt p j : Lˣ) : L) := by
            simp [cocharPoly, Polynomial.eval_finsetSum, hlag_eval]
          have he2 : Polynomial.eval (μL p) (cocharPoly j z⁻¹) = ((z⁻¹ ^ wt p j : Lˣ) : L) := by
            simp [cocharPoly, Polynomial.eval_finsetSum, hlag_eval]
          rw [he1, he2, ← Units.val_mul, _root_.inv_zpow, mul_inv_cancel, Units.val_one, map_one,
            one_smul, Matrix.one_mulVec]
        have hab := congrFun (congrFun h1 a) b
        by_cases h : a = b
        · subst h; simpa only [Matrix.map_apply, Matrix.one_apply_eq, map_one] using hab
        · simpa only [Matrix.map_apply, Matrix.one_apply_ne h, map_zero] using hab
      inv_val := by
        apply Matrix.ext; intro a b
        apply embL.injective
        have h1 : ((Polynomial.aeval Y₀L (cocharPoly j z⁻¹) *
            Polynomial.aeval Y₀L (cocharPoly j z)).map embL.toRingHom) = 1 := by
          apply hmat_eq_of_wt
          intro p v hv
          rw [← map_mul, haeval_act _ p v hv, Polynomial.eval_mul]
          have he1 : Polynomial.eval (μL p) (cocharPoly j z⁻¹) = ((z⁻¹ ^ wt p j : Lˣ) : L) := by
            simp [cocharPoly, Polynomial.eval_finsetSum, hlag_eval]
          have he2 : Polynomial.eval (μL p) (cocharPoly j z) = ((z ^ wt p j : Lˣ) : L) := by
            simp [cocharPoly, Polynomial.eval_finsetSum, hlag_eval]
          rw [he1, he2, ← Units.val_mul, _root_.inv_zpow, inv_mul_cancel, Units.val_one, map_one,
            one_smul, Matrix.one_mulVec]
        have hab := congrFun (congrFun h1 a) b
        by_cases h : a = b
        · subst h; simpa only [Matrix.map_apply, Matrix.one_apply_eq, map_one] using hab
        · simpa only [Matrix.map_apply, Matrix.one_apply_ne h, map_zero] using hab }
  -- Show cocharGL j z ∈ mumfordTateDerivedPts A L via exp(log(z) • H j) ∈ MT^der(ℂ)!
  have hexp_eig : ∀ (X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) (c : ℂ)
      (v : Fin (2 * A.g) → ℂ), X.mulVec v = c • v →
      (NormedSpace.exp X).mulVec v = Complex.exp c • v := by
    intro X c v hXv
    let φ : ℂ → (Fin (2 * A.g) → ℂ) := fun t =>
      Complex.exp (-(t * c)) • (NormedSpace.exp (t • X)).mulVec v
    have hderiv : ∀ (t : ℂ) (i : Fin (2 * A.g)), HasDerivAt (fun u => φ u i) 0 t := by
      intro t i
      have hmv : HasDerivAt (fun u => ((NormedSpace.exp (u • X)).mulVec v) i)
          (((NormedSpace.exp (t • X) * X).mulVec v) i) t := by
        simp only [Matrix.mulVec, dotProduct]
        exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_exp_entry X t i k).mul_const (v k)
      have hmv_eq : ((NormedSpace.exp (t • X) * X).mulVec v) i =
          c * ((NormedSpace.exp (t • X)).mulVec v) i := by
        rw [← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hmv_eq] at hmv
      have hexp : HasDerivAt (fun u : ℂ => Complex.exp (-(u * c)))
          (Complex.exp (-(t * c)) * (-c)) t :=
        (by
          have h1 : HasDerivAt (fun s : ℂ => -(s * c)) (-(1 * c)) t :=
            HasDerivAt.neg ((hasDerivAt_id t).mul_const c)
          rwa [one_mul] at h1 : HasDerivAt (fun s : ℂ => -(s * c)) (-c) t).cexp
      have hmul := hexp.mul hmv
      have h0 : Complex.exp (-(t * c)) * (-c) * ((NormedSpace.exp (t • X)).mulVec v) i +
          Complex.exp (-(t * c)) * (c * ((NormedSpace.exp (t • X)).mulVec v) i) = 0 := by ring
      rwa [h0] at hmul
    ext i
    have hc10 : φ 1 i = φ 0 i :=
      is_const_of_deriv_eq_zero (fun t => (hderiv t i).differentiableAt)
        (fun t => (hderiv t i).deriv) 1 0
    have h0 : φ 0 i = v i := by simp [φ]
    rw [h0] at hc10
    simp only [φ, one_smul, one_mul, Pi.smul_apply, smul_eq_mul] at hc10 ⊢
    calc
      (NormedSpace.exp X).mulVec v i
        = Complex.exp c * (Complex.exp (-c) * (NormedSpace.exp X).mulVec v i) := by
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp c * v i := by rw [hc10]
  have hcochar_mem : ∀ (j : Fin r) (z : Lˣ), cocharGL j z ∈ mumfordTateDerivedPts A L := by
    intro j z
    rw [← glZeroLocus_mtDerDefSet]
    refine mem_glZeroLocus_of_mapGL_injective embL embL.injective ?_
    have heq : mapGL embL.toRingHom (cocharGL j z) =
        expGL (Complex.log (embL z.1) • H j) := by
      apply Units.ext
      apply hmat_eq_of_wt
      intro p v hv
      change ((Polynomial.aeval Y₀L (cocharPoly j z)).map embL.toRingHom).mulVec v =
        (NormedSpace.exp (Complex.log (embL z.1) • H j)).mulVec v
      rw [haeval_act _ p v hv]
      have hev : Polynomial.eval (μL p) (cocharPoly j z) = ((z ^ wt p j : Lˣ) : L) := by
        simp [cocharPoly, Polynomial.eval_finsetSum, hlag_eval]
      have hHv : (Complex.log (embL z.1) • H j).mulVec v =
          (Complex.log (embL z.1) * (wt p j : ℂ)) • v := by
        rw [Matrix.smul_mulVec, hv j, smul_smul]
      rw [hev, hexp_eig _ _ v hHv]
      congr 1
      have hzne : embL (z : L) ≠ 0 := fun h0 =>
        z.ne_zero (embL.injective (by rw [map_zero]; exact h0))
      rw [mul_comm, Complex.exp_int_mul, Complex.exp_log hzne]
      simp [Units.val_zpow_eq_zpow_val]
    rw [heq, glZeroLocus_mtDerDefSet]
    exact expGL_mem_mtDer A ((mtCommLie A ℂ).smul_mem _ (hH_mem j))
  -- Galois conjugates σ(cocharGL j z) are also polynomials in Y₀L, hence all pairwise commute!
  have hmap_poly : ∀ (σ : L ≃ₐ[ℚ] L) (Q : Polynomial L),
      (Polynomial.aeval Y₀L Q).map σ.toRingHom =
        Polynomial.aeval Y₀L (Polynomial.map σ.toRingHom Q) := by
    intro σ Q
    have hYσ : Y₀L.map σ.toRingHom = Y₀L := by
      ext a b; simp [Y₀L]
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ ih₁ ih₂ =>
      rw [map_add, Matrix.map_add _ (map_add _), ih₁, ih₂, Polynomial.map_add, map_add]
    | monomial d c =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      have hpow : ∀ m : ℕ, (Y₀L ^ m).map σ.toRingHom = Y₀L ^ m := by
        intro m; induction m with
        | zero => ext a b; by_cases h : a = b <;> simp [h]
        | succ m ihm => rw [pow_succ, Matrix.map_mul, ihm, hYσ]
      ext a b
      have hab := congrFun (congrFun (hpow d) a) b
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul] at hab ⊢
      rw [hab]
  let galFactor : Fin r × (L ≃ₐ[ℚ] L) → (Fin r → Lˣ) →
      GeneralLinearGroup (Fin (2 * A.g)) L :=
    fun js z => mapGL js.2.toRingHom (cocharGL js.1 (z js.1))
  have hfactor_poly : ∀ js z, (galFactor js z).1 =
      Polynomial.aeval Y₀L (Polynomial.map js.2.toRingHom (cocharPoly js.1 (z js.1))) :=
    fun js z => hmap_poly js.2 _
  have hfactor_comm : ∀ js₁ js₂ z,
      galFactor js₁ z * galFactor js₂ z = galFactor js₂ z * galFactor js₁ z := by
    intro js₁ js₂ z
    apply Units.ext
    change (galFactor js₁ z).1 * (galFactor js₂ z).1 =
      (galFactor js₂ z).1 * (galFactor js₁ z).1
    let P₁ := (cocharPoly js₁.1 (z js₁.1)).map js₁.2.toRingHom
    let P₂ := (cocharPoly js₂.1 (z js₂.1)).map js₂.2.toRingHom
    have hmul : Polynomial.aeval Y₀L P₁ * Polynomial.aeval Y₀L P₂ =
        Polynomial.aeval Y₀L P₂ * Polynomial.aeval Y₀L P₁ := by
      rw [← map_mul, mul_comm P₁ P₂, map_mul]
    rw [hfactor_poly, hfactor_poly]; exact hmul
  -- Define G(z) = ∏_{j, σ} σ(cocharGL j (z j)) ∈ GL_{2g}(L) via an explicit ordering!
  let idxEquiv := Fintype.equivFin (Fin r × (L ≃ₐ[ℚ] L))
  let prodGL : ∀ (k : ℕ), (Fin k → GeneralLinearGroup (Fin (2 * A.g)) L) →
      GeneralLinearGroup (Fin (2 * A.g)) L :=
    fun k fs => (List.ofFn fs).prod
  have hprod_mem : ∀ (k : ℕ) (fs : Fin k → GeneralLinearGroup (Fin (2 * A.g)) L),
      (∀ i, fs i ∈ glZeroLocus L (mtDerDefSet A)) →
      prodGL k fs ∈ glZeroLocus L (mtDerDefSet A) := by
    intro k
    induction k with
    | zero => intro _ _; exact ((containsMTCommutators_mtDerDefSet A).1 L).1
    | succ k ih =>
      intro fs hfs
      simp only [prodGL, List.ofFn_succ, List.prod_cons]
      exact ((containsMTCommutators_mtDerDefSet A).1 L).2.1 _ (hfs 0) _
        (ih _ fun i => hfs i.succ)
  have hprod_perm : ∀ (k : ℕ) (fs : Fin k → GeneralLinearGroup (Fin (2 * A.g)) L)
      (π : Equiv.Perm (Fin k)),
      (∀ i j, fs i * fs j = fs j * fs i) →
      prodGL k (fun i => fs (π i)) = prodGL k fs := by
    intro k fs π hcomm
    let Hsub := Subgroup.closure (Set.range fs)
    -- Commute all elements via List.Perm.prod_eq'
    have hperm : (List.ofFn (fun i => fs (π i))).Perm (List.ofFn fs) := by
      rw [List.perm_iff_count]
      intro g
      have : ((List.finRange k).map (fun i => fs (π i))).Perm ((List.finRange k).map fs) := by
        have hp : ((List.finRange k).map π).Perm (List.finRange k) := by
          rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map π.injective)
            (List.nodup_finRange k)]
          intro i
          simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
          exact ⟨π.symm i, π.apply_symm_apply i⟩
        simpa only [List.map_map, Function.comp_def] using hp.map fs
      exact List.perm_iff_count.mp (by simpa [List.ofFn_eq_map] using this) g
    let _ := Hsub
    refine hperm.prod_eq' ?_
    rw [List.pairwise_iff_get]
    intro i j _
    simp only [List.get_ofFn]
    exact hcomm _ _
  let normGL : (Fin r → Lˣ) → GeneralLinearGroup (Fin (2 * A.g)) L := fun z =>
    prodGL _ (fun i => galFactor (idxEquiv.symm i) z)
  have hnorm_mem : ∀ z, normGL z ∈ mumfordTateDerivedPts A L := by
    intro z
    rw [← glZeroLocus_mtDerDefSet]
    refine hprod_mem _ _ fun i => ?_
    refine mem_glZeroLocus_mapGL (idxEquiv.symm i).2.toAlgHom ?_
    rw [glZeroLocus_mtDerDefSet]
    exact hcochar_mem _ _
  have hnorm_gal : ∀ (τ : L ≃ₐ[ℚ] L) (z : Fin r → Lˣ),
      mapGL τ.toRingHom (normGL z) = normGL z := by
    intro τ z
    have hmap_prod : ∀ (k : ℕ) (fs : Fin k → GeneralLinearGroup (Fin (2 * A.g)) L),
        mapGL τ.toRingHom (prodGL k fs) = prodGL k (fun i => mapGL τ.toRingHom (fs i)) := by
      intro k; induction k with
      | zero => intro _; exact map_one _
      | succ k ih =>
        intro fs
        have hc : prodGL (k + 1) fs = fs 0 * prodGL k (fun i => fs i.succ) := by
          simp only [prodGL, List.ofFn_succ, List.prod_cons]
        have hc' : prodGL (k + 1) (fun i => mapGL τ.toRingHom (fs i)) =
            mapGL τ.toRingHom (fs 0) * prodGL k (fun i => mapGL τ.toRingHom (fs i.succ)) := by
          simp only [prodGL, List.ofFn_succ, List.prod_cons]
        have hmulm : mapGL τ.toRingHom (fs 0 * prodGL k (fun i => fs i.succ)) =
            mapGL τ.toRingHom (fs 0) * mapGL τ.toRingHom (prodGL k (fun i => fs i.succ)) :=
          map_mul _ _ _
        rw [hc, hc', hmulm, ih (fun i => fs i.succ)]
    rw [hmap_prod]
    let π0 : Equiv.Perm (Fin r × (L ≃ₐ[ℚ] L)) :=
      { toFun := fun js => (js.1, τ * js.2)
        invFun := fun js => (js.1, τ⁻¹ * js.2)
        left_inv := fun js => by simp
        right_inv := fun js => by simp }
    let π : Equiv.Perm _ := idxEquiv.symm.trans (π0.trans idxEquiv)
    have hfn : (fun i => mapGL τ.toRingHom (galFactor (idxEquiv.symm i) z)) =
        (fun i => galFactor (idxEquiv.symm (π i)) z) := by
      ext i a b
      simp [π, π0, galFactor, mapGL, AlgEquiv.mul_apply]
    rw [hfn]
    exact hprod_perm _ _ π (fun i j => hfactor_comm _ _ z)
  -- Hence every entry of normGL z is in ℚ, giving gQ(z) ∈ mumfordTateDerivedPts A ℚ!
  have hrat_of_gal : ∀ x : L, (∀ τ : L ≃ₐ[ℚ] L, τ x = x) → ∃ q : ℚ, algebraMap ℚ L q = x := by
    intro x hx
    have hmem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) :=
      fun ⟨τ, _⟩ => hx τ
    rw [IsGalois.fixedField_top] at hmem
    exact hmem
  -- For every z : Fin r → Lˣ, ∃ p : Fin s, ∏_{j, σ} embL (σ (z j)) ^ (wt (σ⁻¹ p) j) = 1!
  let galAct : (L ≃ₐ[ℚ] L) → Fin s → Fin s := fun σ p =>
    Classical.choose (hgal_perm σ p)
  have hgalAct_spec : ∀ σ p, σ (μL p) = μL (galAct σ p) := fun σ p =>
    Classical.choose_spec (hgal_perm σ p)
  have hnorm_eigen : ∀ z : Fin r → Lˣ, ∃ p : Fin s,
      ∏ j : Fin r, ∏ σ : (L ≃ₐ[ℚ] L),
        embL ((σ (z j) : L)) ^ (wt (galAct σ⁻¹ p) j) = 1 := by
    intro z
    have hvalQ : ∀ a b, ∃ q : ℚ, algebraMap ℚ L q = (normGL z).1 a b := fun a b =>
      hrat_of_gal _ fun τ => by
        have := hnorm_gal τ z
        exact congrFun (congrFun (congrArg (fun u : GeneralLinearGroup _ L => u.1) this) a) b
    have hinvQ : ∀ a b, ∃ q : ℚ, algebraMap ℚ L q = (normGL z).inv a b := fun a b =>
      hrat_of_gal _ fun τ => by
        have := hnorm_gal τ z
        exact congrFun (congrFun (congrArg (fun u : GeneralLinearGroup _ L => u.inv) this) a) b
    choose Mq hMq using hvalQ
    choose Nq hNq using hinvQ
    let gQ : GeneralLinearGroup (Fin (2 * A.g)) ℚ :=
      { val := Mq
        inv := Nq
        val_inv := by
          ext a b; apply (algebraMap ℚ L).injective
          have h1 : algebraMap ℚ L (∑ c, Mq a c * Nq c b) =
              ∑ c, (normGL z).1 a c * (normGL z).inv c b := by
            rw [map_sum]; exact Finset.sum_congr rfl fun c _ => by rw [map_mul, hMq, hNq]
          have h2 : ∑ c, (normGL z).1 a c * (normGL z).inv c b =
              (1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) L) a b :=
            congrFun (congrFun (normGL z).val_inv a) b
          change algebraMap ℚ L (∑ c, Mq a c * Nq c b) =
            algebraMap ℚ L ((1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ) a b)
          rw [h1, h2]
          by_cases h : a = b
          · subst h; simp only [Matrix.one_apply_eq, map_one]
          · simp only [Matrix.one_apply_ne h, map_zero]
        inv_val := by
          ext a b; apply (algebraMap ℚ L).injective
          have h1 : algebraMap ℚ L (∑ c, Nq a c * Mq c b) =
              ∑ c, (normGL z).inv a c * (normGL z).1 c b := by
            rw [map_sum]; exact Finset.sum_congr rfl fun c _ => by rw [map_mul, hNq, hMq]
          have h2 : ∑ c, (normGL z).inv a c * (normGL z).1 c b =
              (1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) L) a b :=
            congrFun (congrFun (normGL z).inv_val a) b
          change algebraMap ℚ L (∑ c, Nq a c * Mq c b) =
            algebraMap ℚ L ((1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ) a b)
          rw [h1, h2]
          by_cases h : a = b
          · subst h; simp only [Matrix.one_apply_eq, map_one]
          · simp only [Matrix.one_apply_ne h, map_zero] }
    have hmap_gQ : mapGL (algebraMap ℚ L) gQ = normGL z := by
      apply Units.ext; ext a b; exact hMq a b
    have hgQ_mem : gQ ∈ mumfordTateDerivedPts A ℚ := by
      rw [← glZeroLocus_mtDerDefSet]
      refine mem_glZeroLocus_of_mapGL_injective (Algebra.ofId ℚ L)
        (algebraMap ℚ L).injective ?_
      change mapGL (algebraMap ℚ L) gQ ∈ _
      rw [hmap_gQ, glZeroLocus_mtDerDefSet]
      exact hnorm_mem z
    rcases h1 gQ hgQ_mem with ⟨vQ, hvQ_ne, hvQ_fix⟩
    -- Therefore det((normGL z)_ℂ - 1) = 0!
    let vC : Fin (2 * A.g) → ℂ := fun a => (vQ a : ℂ)
    have hvC_ne : vC ≠ 0 := fun h0 => hvQ_ne (funext fun a =>
      by simpa [vC] using congrFun h0 a)
    have hvC_fix : ((normGL z).1.map embL.toRingHom).mulVec vC = vC := by
      have hmc : (normGL z).1.map embL.toRingHom = gQ.1.map (algebraMap ℚ ℂ) := by
        rw [← hmap_gQ]; ext a b; simp [mapGL]
      rw [hmc]
      ext a
      have ha := congrArg (algebraMap ℚ ℂ) (congrFun hvQ_fix a)
      simpa [vC, Matrix.mulVec, dotProduct] using ha
    -- Compute the eigenvalue of (normGL z)_ℂ on weight p:
    let eig : Fin s → ℂ := fun p =>
      ∏ js : Fin r × (L ≃ₐ[ℚ] L),
        embL (js.2 (z js.1)) ^ (wt (galAct js.2⁻¹ p) js.1)
    have hfactor_act : ∀ js (p : Fin s) (v : Fin (2 * A.g) → ℂ),
        (∀ j, (H j).mulVec v = (wt p j : ℂ) • v) →
        ((galFactor js z).1.map embL.toRingHom).mulVec v =
          (embL (js.2 (z js.1)) ^ (wt (galAct js.2⁻¹ p) js.1)) • v := by
      intro js p v hv
      rw [hfactor_poly, haeval_act _ p v hv]
      congr 1
      have hμinv : js.2 (μL (galAct js.2⁻¹ p)) = μL p := by
        rw [← hgalAct_spec js.2⁻¹ p]; exact js.2.apply_symm_apply (μL p)
      have hevm : Polynomial.eval (js.2 (μL (galAct js.2⁻¹ p)))
          (Polynomial.map js.2.toRingHom (cocharPoly js.1 (z js.1))) =
          js.2 (Polynomial.eval (μL (galAct js.2⁻¹ p)) (cocharPoly js.1 (z js.1))) :=
        Polynomial.eval_map_apply js.2.toRingHom (μL (galAct js.2⁻¹ p))
      rw [← hμinv, hevm]
      have hev : Polynomial.eval (μL (galAct js.2⁻¹ p)) (cocharPoly js.1 (z js.1)) =
          (((z js.1) ^ (wt (galAct js.2⁻¹ p) js.1) : Lˣ) : L) := by
        simp [cocharPoly, Polynomial.eval_finsetSum, hlag_eval]
      rw [hev]
      simp [Units.val_zpow_eq_zpow_val]
    have hnorm_act : ∀ (p : Fin s) (v : Fin (2 * A.g) → ℂ),
        (∀ j, (H j).mulVec v = (wt p j : ℂ) • v) →
        ((normGL z).1.map embL.toRingHom).mulVec v = eig p • v := by
      intro p v hv
      have hprod_act : ∀ (k : ℕ) (fs : Fin k → GeneralLinearGroup (Fin (2 * A.g)) L)
          (cs : Fin k → ℂ),
          (∀ i, ((fs i).1.map embL.toRingHom).mulVec v = cs i • v) →
          ((prodGL k fs).1.map embL.toRingHom).mulVec v = (∏ i, cs i) • v := by
        intro k; induction k with
        | zero => intro _ _ _; simp [prodGL]
        | succ k ih =>
          intro fs cs hcs
          have hc : prodGL (k + 1) fs = fs 0 * prodGL k (fun i => fs i.succ) := by
            simp only [prodGL, List.ofFn_succ, List.prod_cons]
          rw [hc]
          change (((fs 0).1 * (prodGL k (fun i => fs i.succ)).1).map embL.toRingHom).mulVec v = _
          rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, ih _ _ (fun i => hcs i.succ),
            Matrix.mulVec_smul, hcs 0, smul_smul, Fin.prod_univ_succ,
            mul_comm (∏ i : Fin k, cs i.succ) (cs 0)]
      rw [hprod_act _ _ _ (fun i => hfactor_act (idxEquiv.symm i) p v hv)]
      congr 1
      exact Equiv.prod_comp idxEquiv.symm
        (fun js => embL (js.2 (z js.1)) ^ (wt (galAct js.2⁻¹ p) js.1))
    by_contra hno
    push Not at hno
    -- If eig p ≠ 1 for all p, then (normGL z)_ℂ - 1 has inverse ∑ (eig p - 1)⁻¹ lagP_ℂ p.
    let PinvC : Polynomial ℂ := ∑ p : Fin s,
      Polynomial.C ((eig p - 1)⁻¹) * Polynomial.map embL.toRingHom (lagP p)
    have hinv1 : Polynomial.aeval Y₀CM PinvC *
        ((normGL z).1.map embL.toRingHom - 1) = 1 := by
      apply hmat_eq_of_wt
      intro p v hv
      have hsubv : eig p • v - v = (eig p - 1) • v := by rw [sub_smul, one_smul]
      rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hnorm_act p v hv,
        Matrix.one_mulVec, hsubv, Matrix.mulVec_smul]
      have hPact : (Polynomial.aeval Y₀CM PinvC).mulVec v = (eig p - 1)⁻¹ • v := by
        simp only [PinvC, map_sum, map_mul, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          Matrix.sum_mulVec, Matrix.smul_mulVec]
        have hterm : ∀ q : Fin s,
            (Polynomial.aeval Y₀CM (Polynomial.map embL.toRingHom (lagP q))).mulVec v =
              (if p = q then (1 : ℂ) else 0) • v := by
          intro q
          have hmeq : Polynomial.aeval Y₀CM (Polynomial.map embL.toRingHom (lagP q)) =
              (Polynomial.aeval Y₀L (lagP q)).map embL.toRingHom := by
            have hYL_map : Y₀L.map embL.toRingHom = Y₀CM := by
              rw [hY₀C_mat]; ext a b; simp [Y₀L]
            rw [← hYL_map]
            induction (lagP q) using Polynomial.induction_on' with
            | add a b iha ihb =>
              rw [Polynomial.map_add, map_add, iha, ihb, map_add, Matrix.map_add _ (map_add _)]
            | monomial d c =>
              simp only [Polynomial.map_monomial, Polynomial.aeval_monomial,
                Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
              have hpow : ∀ m : ℕ, (Y₀L.map embL.toRingHom) ^ m =
                  (Y₀L ^ m).map embL.toRingHom := by
                intro m; induction m with
                | zero => ext a b; by_cases h : a = b <;> simp [h]
                | succ m ihm => rw [pow_succ, ihm, pow_succ, Matrix.map_mul]
              rw [hpow]; ext a b; simp
          rw [hmeq, haeval_act _ p v hv, hlag_eval q p]
          by_cases hpq : p = q <;> simp [hpq]
        simp_rw [hterm]
        simp
      rw [hPact, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (by
        simpa [eig, Fintype.prod_prod_type] using hno p)), one_smul]
    have h0v := congrArg (fun M => M.mulVec vC) hinv1
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hvC_fix, Matrix.one_mulVec,
      sub_self, Matrix.mulVec_zero] at h0v
    exact hvC_ne h0v.symm
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs' : s = 0 := by omega
    let e0 : Fin (2 * A.g) → ℂ := Pi.single ⟨0, by omega⟩ 1
    have he0 : e0 ≠ 0 := fun h => (one_ne_zero' ℂ) (by simpa [e0] using congrFun h ⟨0, by omega⟩)
    have hmem := hwt_span (Submodule.mem_top (x := e0))
    have hset : {v : Fin (2 * A.g) → ℂ | ∃ p : Fin s,
        ∀ j, (H j).mulVec v = (wt p j : ℂ) • v} = ∅ := by
      ext v; simp; intro p; exact Fin.elim0 (hs' ▸ p)
    rw [hset, Submodule.span_empty] at hmem
    exact he0 hmem
  exact exists_zero_weight_of_norm_eigen hs_pos wt embL galAct
    (fun p => hμL_inj (by simpa using (hgalAct_spec 1 p).symm)) hnorm_eigen

/-- Rational torus Galois norm: if every `g ∈ mumfordTateDerivedPts A ℚ` fixes a nonzero
vector in `ℚ^{2g}`, then every element of any Cartan subalgebra `tQ` of `mtCommLie A ℚ`
has determinant `0`. -/
lemma det_eq_zero_on_cartan (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    (h1 : ∀ g ∈ mumfordTateDerivedPts A ℚ, ∃ v : H1Rat A, v ≠ 0 ∧ g.1.mulVec v = v)
    (tQ : LieSubalgebra ℚ (mtCommLie A ℚ)) (htQ : tQ.IsCartanSubalgebra) :
    ∀ Y ∈ tQ, Y.1.det = 0 := by
  classical
  let hC := mtCommLie A ℂ
  have : LieAlgebra.IsKilling ℂ hC := isKilling_mtCommLie A hg ℂ
  let tC : LieSubalgebra ℂ (mtCommLie A ℂ) := cartanBaseChange A tQ
  have : LieSubalgebra.IsCartanSubalgebra tC := isCartanSubalgebra_baseChange A tQ htQ
  have : IsLieAbelian tC := inferInstance
  -- tC is spanned by elements sitting in sl_2-triples in hC (namely the coroots)!
  let S_cor : Set tC := {x : tC | ∃ e f : hC, IsSl2Triple (x : hC) e f}
  have hcor_span : (⊤ : Submodule ℂ tC) ≤ Submodule.span ℂ S_cor := by
    have htop :=
      LieAlgebra.IsKilling.biSup_corootSpace_eq_top (K := ℂ) (L := mtCommLie A ℂ) (H := tC)
    have htop' : (⨆ α : LieModule.Weight ℂ tC (mtCommLie A ℂ), ⨆ (_ : α.IsNonZero),
        (LieAlgebra.corootSpace α).toSubmodule) = ⊤ := by
      simpa only [← LieSubmodule.toSubmodule_inj, LieSubmodule.top_toSubmodule,
        LieSubmodule.iSup_toSubmodule] using htop
    rw [← htop']
    refine iSup_le fun α => iSup_le fun hα => ?_
    rw [LieAlgebra.IsKilling.coe_corootSpace_eq_span_singleton,
      Submodule.span_singleton_le_iff_mem]
    rcases LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero hα with
      ⟨h, e, f, ht, he, hf⟩
    have hhc : h = (LieAlgebra.IsKilling.coroot
        (K := ℂ) (L := mtCommLie A ℂ) (H := tC) α : mtCommLie A ℂ) :=
      ht.h_eq_coroot hα he hf
    exact Submodule.subset_span ⟨e, f, hhc ▸ ht⟩
  -- Extract a finite basis H : Fin r → tC of tC lying in S_cor!
  rcases exists_linearIndependent ℂ S_cor with ⟨B, hB_sub, hB_span, hB_li⟩
  have : Finite B := hB_li.finite
  cases nonempty_fintype B
  let r := Fintype.card B
  let eB : Fin r ≃ B := (Fintype.equivFin B).symm
  let bH : Module.Basis (Fin r) ℂ tC :=
    (Module.Basis.mk hB_li (by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hB_span]; exact hcor_span)).reindex eB.symm
  have hbH_mem : ∀ j : Fin r, bH j ∈ S_cor := fun j => by
    simp only [bH, Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply]
    exact hB_sub (eB j).2
  let H : Fin r → Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ := fun j => (bH j).1.1
  have hH_comm : ∀ i j, H i * H j = H j * H i := by
    intro i j
    have h0 : ⁅bH i, bH j⁆ = 0 := LieModule.IsTrivial.trivial (bH i) (bH j)
    have h1 : H i * H j - H j * H i = 0 := congrArg (fun w : tC => w.1.1) h0
    exact sub_eq_zero.mp h1
  have hH_diag : ∀ j, (⊤ : Submodule ℂ (Fin (2 * A.g) → ℂ)) ≤
      Submodule.span ℂ {v | ∃ k : ℤ, (H j).mulVec v = (k : ℂ) • v} := by
    intro j
    rcases hbH_mem j with ⟨e, f, ht⟩
    exact matrix_sl2_span_int_eigenvectors
      (congrArg Subtype.val (ht.lie_h_e_smul ℂ))
      (congrArg Subtype.val (ht.lie_lie_smul_f ℂ))
      (congrArg Subtype.val ht.lie_e_f)
  rcases simul_int_weight_decomp r H hH_comm hH_diag with ⟨s, wt, hwt_inj, hwt_ne, hwt_span⟩
  -- Pick a ℚ-basis u of tQ and a regular Y₀ = ∑ m_k u_k ∈ tQ separating distinct weights!
  let bu := Module.Basis.ofVectorSpace ℚ tQ
  let uC : _ → tC := fun k =>
    ⟨⟨(bu k).1.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) (bu k).1.2⟩,
      Submodule.subset_span ⟨(bu k).1, (bu k).2, rfl⟩⟩
  let wtLin : Fin s → (tC →ₗ[ℂ] ℂ) := fun p =>
    bH.constr ℂ (fun j => (wt p j : ℂ))
  have hwtLin_act : ∀ (Z : tC) (p : Fin s) (v : Fin (2 * A.g) → ℂ),
      (∀ j, (H j).mulVec v = (wt p j : ℂ) • v) →
      Z.1.1.mulVec v = wtLin p Z • v := by
    intro Z p v hv
    have hZ := (bH.sum_repr Z).symm
    have hZmat : Z.1.1 = ∑ j, bH.repr Z j • H j := by
      have h1 : Z.1 = (∑ j, bH.repr Z j • bH j).1 := congrArg Subtype.val hZ
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      have h2 : Z.1.1 = (∑ j, bH.repr Z j • (bH j).1).1 := congrArg Subtype.val h1
      rwa [AddSubmonoidClass.coe_finsetSum] at h2
    rw [hZmat, Matrix.sum_mulVec]
    simp_rw [Matrix.smul_mulVec, hv, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    nth_rw 2 [hZ]
    simp [wtLin, smul_eq_mul]
  let IU := Module.Basis.ofVectorSpaceIndex ℚ tQ
  let eu := Fintype.equivFin IU
  let pairs := {pq : Fin s × Fin s // pq.1 ≠ pq.2}
  let ep := Fintype.equivFin pairs
  have hw_ne : ∀ idx : Fin (Fintype.card pairs),
      (fun k : Fin (Fintype.card IU) =>
        wtLin (ep.symm idx).1.1 (uC (eu.symm k)) -
        wtLin (ep.symm idx).1.2 (uC (eu.symm k))) ≠ 0 := by
    intro idx h0
    let p := (ep.symm idx).1.1
    let q := (ep.symm idx).1.2
    have hpq : p ≠ q := (ep.symm idx).2
    have heq_u : ∀ k, wtLin p (uC k) = wtLin q (uC k) := fun k =>
      sub_eq_zero.mp (by simpa [p, q] using congrFun h0 (eu k))
    have heq_all : ∀ Z : tC, wtLin p Z = wtLin q Z := by
      rintro ⟨Z, hZ⟩
      have hsp : Z ∈ Submodule.span ℂ
          {W : mtCommLie A ℂ | ∃ Y ∈ tQ, W.1 = Y.1.map (algebraMap ℚ ℂ)} := hZ
      refine Submodule.span_induction
        (p := fun W hW => wtLin p ⟨W, hW⟩ = wtLin q ⟨W, hW⟩)
        (fun W ⟨Y, hY, hWY⟩ => ?_)
        (by
          have hz : (⟨0, Submodule.zero_mem _⟩ : tC) = 0 := rfl
          rw [hz, map_zero, map_zero])
        (fun a b ha hb iha ihb => by
          have hadd : (⟨a + b, Submodule.add_mem _ ha hb⟩ : tC) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [hadd, map_add, map_add, iha, ihb])
        (fun c a ha iha => by
          have hsm : (⟨c • a, Submodule.smul_mem _ c ha⟩ : tC) = c • ⟨a, ha⟩ := rfl
          rw [hsm, map_smul, map_smul, iha]) hsp
      have hYsum := (bu.sum_repr ⟨Y, hY⟩).symm
      have hZeq : (⟨W, Submodule.subset_span ⟨Y, hY, hWY⟩⟩ : tC) =
          ∑ k, algebraMap ℚ ℂ (bu.repr ⟨Y, hY⟩ k) • uC k := by
        apply Subtype.ext; apply Subtype.ext; ext a b
        have hc0 := congrArg (fun w : tQ => w.1) hYsum
        rw [AddSubmonoidClass.coe_finsetSum] at hc0
        have hc1 := congrArg Subtype.val hc0
        rw [AddSubmonoidClass.coe_finsetSum] at hc1
        have hcab := congrArg (algebraMap ℚ ℂ) (congrFun (congrFun hc1 a) b)
        have h1 : (∑ k, algebraMap ℚ ℂ (bu.repr ⟨Y, hY⟩ k) • uC k).1.1 =
            ∑ k, algebraMap ℚ ℂ (bu.repr ⟨Y, hY⟩ k) • (uC k).1.1 := by
          have ht : (∑ k, algebraMap ℚ ℂ (bu.repr ⟨Y, hY⟩ k) • uC k).1 =
              ∑ k, algebraMap ℚ ℂ (bu.repr ⟨Y, hY⟩ k) • (uC k).1 :=
            AddSubmonoidClass.coe_finsetSum _ _
          rw [ht]; exact AddSubmonoidClass.coe_finsetSum _ _
        change W.1 a b = (∑ k, algebraMap ℚ ℂ (bu.repr ⟨Y, hY⟩ k) • uC k).1.1 a b
        rw [hWY, h1]
        simpa only [uC, SetLike.val_smul, Matrix.map_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] using hcab
      rw [hZeq, map_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, heq_u k]
    apply hpq; apply hwt_inj; ext j
    have hj := heq_all (bH j)
    simp only [wtLin, Module.Basis.constr_basis] at hj
    exact_mod_cast hj
  rcases exists_rat_avoiding_hyperplanes _ hw_ne with ⟨qm, hqm⟩
  let Y₀ : tQ := ∑ k, qm (eu k) • bu k
  let Y₀C : tC := ∑ k, (qm (eu k) : ℂ) • uC k
  have hY₀C_mat : Y₀C.1.1 = Y₀.1.1.map (algebraMap ℚ ℂ) := by
    have h1 : Y₀C.1.1 = ∑ k, (qm (eu k) : ℂ) • (uC k).1.1 := by
      have ht : Y₀C.1 = ∑ k, (qm (eu k) : ℂ) • (uC k).1 := AddSubmonoidClass.coe_finsetSum _ _
      rw [ht]; exact AddSubmonoidClass.coe_finsetSum _ _
    have h2 : Y₀.1.1 = ∑ k, qm (eu k) • (bu k).1.1 := by
      have ht : Y₀.1 = ∑ k, qm (eu k) • (bu k).1 := AddSubmonoidClass.coe_finsetSum _ _
      rw [ht]; exact AddSubmonoidClass.coe_finsetSum _ _
    rw [h1, h2]; ext a b
    simp only [uC, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_sum, map_mul, eq_ratCast]
  let μ : Fin s → ℂ := fun p => wtLin p Y₀C
  have hμ_inj : Function.Injective μ := by
    intro p q hpq
    by_contra hne
    have hsub : μ p - μ q = 0 := sub_eq_zero.mpr hpq
    have hcalc : μ p - μ q = ∑ k, (qm k : ℂ) *
        (wtLin p (uC (eu.symm k)) - wtLin q (uC (eu.symm k))) := by
      simp only [μ, Y₀C, map_sum, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
      refine (Equiv.sum_comp eu.symm
        (fun x : IU => (qm (eu x) : ℂ) * (wtLin p (uC x) - wtLin q (uC x)))).symm.trans ?_
      exact Finset.sum_congr rfl fun k _ => by rw [eu.apply_symm_apply]
    rw [hcalc] at hsub
    exact hqm (ep ⟨(p, q), hne⟩) (by simpa using hsub)
  -- Galois splitting field L ⊆ ℂ of Y₀.1.1.charpoly over ℚ!
  let cp : Polynomial ℚ := Y₀.1.1.charpoly
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (cp.rootSet ℂ)
  have hcp_ne : cp ≠ 0 := (Matrix.charpoly_monic Y₀.1.1).ne_zero
  have : Polynomial.IsSplittingField ℚ L cp :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L cp
  have : Normal ℚ L := Normal.of_isSplittingField cp
  have hgalL : IsGalois ℚ L := {}
  -- Each eigenvalue μ p lies in L!
  have hμ_mem : ∀ p : Fin s, μ p ∈ L := by
    intro p
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet_of_ne hcp_ne]
    rcases hwt_ne p with ⟨v, hvne, hv⟩
    have hYv : Y₀C.1.1.mulVec v = μ p • v := hwtLin_act Y₀C p v hv
    have hdet0 : (Matrix.scalar (Fin (2 * A.g)) (μ p) - Y₀C.1.1).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hvne, by
        simp [Matrix.sub_mulVec, Matrix.scalar_apply, hYv]⟩
    have hcpC : Y₀C.1.1.charpoly = cp.map (algebraMap ℚ ℂ) := by
      rw [hY₀C_mat]; exact Matrix.charpoly_map Y₀.1.1 (algebraMap ℚ ℂ)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hcpC, Matrix.eval_charpoly]
    exact hdet0
  let μL : Fin s → L := fun p => ⟨μ p, hμ_mem p⟩
  have hμL_inj : Function.Injective μL := fun p q h => hμ_inj (congrArg Subtype.val h)
  rcases @exists_zero_weight_of_galois_norm A hg h1 r s H
    (fun j => (bH j).1.2) wt hwt_ne hwt_span Y₀.1.1 Y₀C.1.1 hY₀C_mat
    L _ _ _ hgalL L.val μL hμL_inj (fun p v hv => hwtLin_act Y₀C p v hv) with ⟨p₀, hwt0⟩
  -- Now v₀ ∈ V_{p₀} \ {0} is killed by every Y ∈ tQ, so Y.1.det = 0!
  rcases hwt_ne p₀ with ⟨v₀, hv₀_ne, hv₀⟩
  intro Y hY
  let YC : tC :=
    ⟨⟨Y.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) Y.2⟩,
      Submodule.subset_span ⟨Y, hY, rfl⟩⟩
  have hYv₀ : YC.1.1.mulVec v₀ = 0 := by
    rw [hwtLin_act YC p₀ v₀ hv₀]
    have hwl : wtLin p₀ YC = 0 := by
      have : wtLin p₀ = 0 := bH.ext fun j => by simp [wtLin, hwt0 j]
      rw [this]; rfl
    rw [hwl, zero_smul]
  have hdetC : (Y.1.map (algebraMap ℚ ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₀, hv₀_ne, hYv₀⟩
  have hmd : (Y.1.map (algebraMap ℚ ℂ)).det = algebraMap ℚ ℂ Y.1.det :=
    (RingHom.map_det (algebraMap ℚ ℂ) Y.1).symm
  exact (algebraMap ℚ ℂ).injective (by rw [map_zero, ← hmd]; exact hdetC)

/-- Every regular element of a finite-dimensional `ℚ`-Lie algebra has a Cartan Engel subalgebra,
so Zariski density of regular elements implies `∀ Z ∈ mtCommLie A ℂ, Z.det = 0`. -/

lemma det_eq_zero_on_mtCommLie (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    (h1 : ∀ g ∈ mumfordTateDerivedPts A ℚ, ∃ v : H1Rat A, v ≠ 0 ∧ g.1.mulVec v = v) :
    ∀ Z ∈ mtCommLie A ℂ, Z.det = 0 := by
  classical
  let hQ := mtCommLie A ℚ
  let m := Module.finrank ℚ hQ
  let b : Module.Basis (Fin m) ℚ hQ := Module.finBasis ℚ hQ
  let adLin : hQ →ₗ[ℚ] Module.End ℚ hQ :=
    { toFun := fun x => LieModule.toEnd ℚ hQ hQ x
      map_add' := fun x y => by ext z p q; exact congrArg (fun w : hQ => w.1 p q) (add_lie x y z)
      map_smul' := fun r x => by
        ext z p q; exact congrArg (fun w : hQ => w.1 p q) (smul_lie r x z) }
  let Preg : MvPolynomial (Fin m) ℚ :=
    (LinearMap.polyCharpoly adLin b).coeff (LinearMap.nilRank adLin)
  have hPreg_ne : Preg ≠ 0 := LinearMap.polyCharpoly_coeff_nilRank_ne_zero adLin b
  let matPoly : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) (MvPolynomial (Fin m) ℚ) :=
    fun i j => ∑ k : Fin m, MvPolynomial.C ((b k).1 i j) * MvPolynomial.X k
  let Pdet : MvPolynomial (Fin m) ℚ := matPoly.det
  have hprod_zero : MvPolynomial.map (algebraMap ℚ ℂ) (Preg * Pdet) = 0 := by
    refine mvPoly_eq_zero_of_eval_rat_zero m _ fun q => ?_
    have hev : MvPolynomial.eval (fun k => (q k : ℂ))
        (MvPolynomial.map (algebraMap ℚ ℂ) (Preg * Pdet)) =
        algebraMap ℚ ℂ (MvPolynomial.eval q Preg * MvPolynomial.eval q Pdet) := by
      rw [MvPolynomial.eval_map, ← map_mul]
      change MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun k => algebraMap ℚ ℂ (q k)) (Preg * Pdet) =
        algebraMap ℚ ℂ (MvPolynomial.eval₂ (RingHom.id ℚ) q (Preg * Pdet))
      exact (MvPolynomial.hom_eval₂ (Preg * Pdet) (RingHom.id ℚ) (algebraMap ℚ ℂ) q).symm
    rw [hev]
    by_cases hreg : MvPolynomial.eval q Preg = 0
    · rw [hreg, zero_mul, map_zero]
    · let Y : hQ := ∑ k : Fin m, q k • b k
      have hfn : (b.repr Y : Fin m → ℚ) = q := by
        ext k
        simp only [Y, map_sum, map_smul, b.repr_self, Finsupp.coe_finsetSum,
          Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hYnilreg : LinearMap.IsNilRegular adLin Y := by
        rw [LinearMap.isNilRegular_iff_coeff_polyCharpoly_nilRank_ne_zero adLin b Y]
        change MvPolynomial.eval (b.repr Y : Fin m → ℚ) Preg ≠ 0
        rwa [hfn]
      have hcard : Module.finrank ℚ hQ ≤ Cardinal.mk ℚ :=
        (Cardinal.natCast_le_aleph0).trans (Cardinal.infinite_iff.mp inferInstance)
      have hcart : (LieSubalgebra.engel ℚ Y).IsCartanSubalgebra := by
        refine ⟨LieSubalgebra.isNilpotent_of_forall_le_engel _ fun y hy => ?_,
          LieSubalgebra.normalizer_engel ℚ Y⟩
        let Ex : {E : LieSubalgebra ℚ hQ | ∃ z ∈ LieSubalgebra.engel ℚ Y,
            LieSubalgebra.engel ℚ z = E} :=
          ⟨LieSubalgebra.engel ℚ Y, Y, LieSubalgebra.self_mem_engel ℚ Y, rfl⟩
        have hbot : IsBot Ex := by
          refine LieAlgebra.engel_isBot_of_isMin hcard (LieSubalgebra.engel ℚ Y) Ex le_rfl ?_
          rintro ⟨_, z, _, rfl⟩ hzY
          have hle : Module.finrank ℚ (LieSubalgebra.engel ℚ Y) ≤
              Module.finrank ℚ (LieSubalgebra.engel ℚ z) := by
            have hYeq : Module.finrank ℚ (LieSubalgebra.engel ℚ Y) = LieAlgebra.rank ℚ hQ :=
              (LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℚ Y).mp hYnilreg
            rw [hYeq]; exact LieAlgebra.rank_le_finrank_engel ℚ z
          have heq : LieSubalgebra.engel ℚ z = LieSubalgebra.engel ℚ Y :=
            LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hzY hle)
          exact heq.ge
        exact @hbot ⟨LieSubalgebra.engel ℚ y, y, hy, rfl⟩
      have hYdet : Y.1.det = 0 :=
        det_eq_zero_on_cartan A hg h1 _ hcart Y (LieSubalgebra.self_mem_engel ℚ Y)
      have hev_det : MvPolynomial.eval q Pdet = Y.1.det := by
        refine (RingHom.map_det
          (MvPolynomial.eval q : MvPolynomial (Fin m) ℚ →+* ℚ) matPoly).trans ?_
        congr 1; ext i j
        have hYv : Y.1 = ∑ k : Fin m, q k • (b k).1 := AddSubmonoidClass.coe_finsetSum _ _
        rw [hYv]
        change MvPolynomial.eval q (matPoly i j) = (∑ k : Fin m, q k • (b k).1) i j
        simp only [matPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hev_det, hYdet, mul_zero, map_zero]
  have hprodQ : Preg * Pdet = 0 :=
    MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by simpa using hprod_zero)
  have hPdet0 : Pdet = 0 := (mul_eq_zero.mp hprodQ).resolve_left hPreg_ne
  intro Z hZ
  let bC := mtCommLieBasisMap A b ℂ
  let z : mtCommLie A ℂ := ⟨Z, hZ⟩
  let c : Fin m → ℂ := fun k => bC.repr z k
  have hZeq : Z = ((MvPolynomial.eval c).mapMatrix
      (matPoly.map (MvPolynomial.map (algebraMap ℚ ℂ)))) := by
    have hz := (bC.sum_repr z).symm
    ext i j
    have hval : ∀ k, (bC k).1 = (b k).1.map (algebraMap ℚ ℂ) := fun k => by
      change (mtCommLieBasisMap A b ℂ k).1 = _; unfold mtCommLieBasisMap; rw [Module.Basis.mk_apply]
    have h1 : Z = (∑ k, bC.repr z k • bC k).1 := congrArg Subtype.val hz
    rw [AddSubmonoidClass.coe_finsetSum] at h1
    rw [h1]
    simp only [SetLike.val_smul, hval, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul]
    change ∑ k, c k * algebraMap ℚ ℂ ((b k).1 i j) =
      MvPolynomial.eval c (MvPolynomial.map (algebraMap ℚ ℂ) (matPoly i j))
    simp only [matPoly, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hZeq, ← RingHom.map_det]
  have hmdet : (matPoly.map (MvPolynomial.map (algebraMap ℚ ℂ))).det =
      MvPolynomial.map (algebraMap ℚ ℂ) Pdet :=
    (RingHom.map_det (MvPolynomial.map (algebraMap ℚ ℂ)) matPoly).symm
  rw [hmdet, hPdet0, map_zero, map_zero]

/-! ### Part 4: Trivial-subspace descent, `Aut(ℂ)` transitivity, and `{0, 1}`-weight disproof -/

/-- Any rational vector killed by `mtCommLie A ℚ` is fixed by `mumfordTateDerivedPts A ℚ`. -/
lemma mtCommLie_inv_fixed_by_mtDer (A : AbelianVarietyOverNumberField) (hg : 0 < A.g) :
    let W₀ : Submodule ℚ (Fin (2 * A.g) → ℚ) :=
      { carrier := {v | ∀ Y ∈ mtCommLie A ℚ, Y.mulVec v = 0}
        zero_mem' := fun _ _ => by simp
        add_mem' := fun {a b} ha hb Y hY => by rw [Matrix.mulVec_add, ha Y hY, hb Y hY, add_zero]
        smul_mem' := fun c {a} ha Y hY => by rw [Matrix.mulVec_smul, ha Y hY, smul_zero] }
    ∀ v₀ ∈ W₀, ∀ g ∈ mumfordTateDerivedPts A ℚ, g.1.mulVec v₀ = v₀ := by
  classical
  intro W₀
  have hW₀_mtLie : ∀ X ∈ mtLie A ℚ, ∀ w ∈ W₀, X.mulVec w ∈ W₀ := by
    intro X hX w hw Y hY
    have hY' : Y ∈ mtLie A ℚ := by
      have hYs : Y ∈ (mtCommLie A ℚ).toSubmodule := hY
      refine Submodule.span_induction (p := fun U _ => U ∈ mtLie A ℚ)
        (fun _ hU => by rcases hU with ⟨a, ha, b, hb, rfl⟩; exact (mtLie A ℚ).lie_mem ha hb)
        (mtLie A ℚ).zero_mem (fun _ _ _ _ => (mtLie A ℚ).add_mem)
        (fun c _ _ => (mtLie A ℚ).smul_mem c) hYs
    have hbr : ⁅Y, X⁆ ∈ mtCommLie A ℚ := Submodule.subset_span ⟨Y, hY', X, hX, rfl⟩
    have h0 : (Y * X - X * Y).mulVec w = 0 := hw ⁅Y, X⁆ hbr
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hw Y hY, Matrix.mulVec_zero, sub_zero] at h0
    exact h0
  let k := Module.finrank ℚ W₀
  let bw : Module.Basis (Fin k) ℚ W₀ := Module.finBasis ℚ W₀
  -- Extend bw to dual functionals φ_i : (ℚ^{2g}) →ₗ[ℚ] ℚ with φ_i (bw j) = δ_{ij},
  -- and let Ann = {ψ : (ℚ^{2g}) →ₗ[ℚ] ℚ | ∀ w ∈ W₀, ψ w = 0}!
  have hbw_li : LinearIndependent ℚ (fun i : Fin k => (bw i : Fin (2 * A.g) → ℚ)) :=
    bw.linearIndependent.map' W₀.subtype W₀.ker_subtype
  have hdual_ext : ∀ i : Fin k, ∃ φ : (Fin (2 * A.g) → ℚ) →ₗ[ℚ] ℚ,
      ∀ j : Fin k, φ (bw j) = if i = j then 1 else 0 := by
    intro i
    rcases Submodule.exists_isCompl W₀ with ⟨W₁, hcompl⟩
    let f₀ : W₀ →ₗ[ℚ] ℚ := bw.constr ℚ (fun j => if i = j then (1 : ℚ) else 0)
    refine ⟨W₀.subtype.coprod W₁.subtype |> fun _ =>
      f₀.comp (W₀.projectionOnto W₁ hcompl), fun j => ?_⟩
    change f₀ ((W₀.projectionOnto W₁ hcompl) (bw j : Fin (2 * A.g) → ℚ)) = _
    rw [W₀.projectionOnto_apply_left hcompl (bw j),
      show f₀ (bw j) = if i = j then (1 : ℚ) else 0 from bw.constr_basis ℚ _ j]
  choose φd hφd using hdual_ext
  let Ann : Set ((Fin (2 * A.g) → ℚ) →ₗ[ℚ] ℚ) := {ψ | ∀ w ∈ W₀, ψ w = 0}
  let linVec : ∀ {R : Type} [CommRing R] [Algebra ℚ R],
      ((Fin (2 * A.g) → ℚ) →ₗ[ℚ] ℚ) → (Fin (2 * A.g) → R) → R :=
    fun {R} _ _ ψ v => ∑ a, algebraMap ℚ R (ψ (Pi.single a 1)) * v a
  have hlinVec_rat : ∀ (ψ : (Fin (2 * A.g) → ℚ) →ₗ[ℚ] ℚ) (w : Fin (2 * A.g) → ℚ)
      (R : Type) [CommRing R] [Algebra ℚ R],
      linVec (R := R) ψ (fun a => algebraMap ℚ R (w a)) = algebraMap ℚ R (ψ w) := by
    intro ψ w R _ _
    simp only [linVec, ← map_mul, ← map_sum]
    congr 1
    conv_rhs => rw [show w = ∑ a, w a • Pi.single a (1 : ℚ) by ext b; simp [Pi.single_apply]]
    simp [map_sum, map_smul, smul_eq_mul, mul_comm]
  let W₀R : ∀ (R : Type) [CommRing R] [Algebra ℚ R], Set (Fin (2 * A.g) → R) :=
    fun R _ _ => {v | ∀ ψ ∈ Ann, linVec ψ v = 0}
  have hW₀R_decomp : ∀ {R : Type} [CommRing R] [Algebra ℚ R] {v : Fin (2 * A.g) → R},
      v ∈ W₀R R → v = ∑ i : Fin k, linVec (φd i) v •
        (fun a => algebraMap ℚ R ((bw i).1 a)) := by
    intro R _ _ v hv
    ext a
    let ψ : (Fin (2 * A.g) → ℚ) →ₗ[ℚ] ℚ :=
      LinearMap.proj a - ∑ i : Fin k, (bw i).1 a • φd i
    have hψ : ψ ∈ Ann := by
      intro w hw
      have hwsum := (bw.sum_repr ⟨w, hw⟩).symm
      have hwa : ∀ b, w b = ∑ j, bw.repr ⟨w, hw⟩ j * (bw j).1 b := fun b => by
        have hc := congrArg Subtype.val hwsum; rw [AddSubmonoidClass.coe_finsetSum] at hc
        simpa only [SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun hc b
      have hφw : ∀ i, φd i w = bw.repr ⟨w, hw⟩ i := by
        intro i
        have hweq : w = ∑ j, bw.repr ⟨w, hw⟩ j • (bw j).1 := by
          ext b; simp [hwa b]
        conv_lhs => rw [hweq]
        rw [map_sum]; simp [map_smul, hφd, smul_eq_mul]
      simp only [ψ, LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, hφw, smul_eq_mul]
      rw [hwa a, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h0 := hv ψ hψ
    have hexp : linVec ψ v = v a -
        ∑ i : Fin k, linVec (φd i) v * algebraMap ℚ R ((bw i).1 a) := by
      simp only [linVec, ψ, LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      · simp [Pi.single_apply]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hexp, sub_eq_zero] at h0
    simpa [smul_eq_mul] using h0
  -- Restriction matrix resMat M ∈ M_k(R) for any M ∈ M_{2g}(R):
  let resMat : ∀ {R : Type} [CommRing R] [Algebra ℚ R],
      Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R → Matrix (Fin k) (Fin k) R :=
    fun M i j => linVec (φd i) (M.mulVec (fun b => algebraMap ℚ _ ((bw j).1 b)))
  let PresW₀ : ∀ {R : Type} [CommRing R] [Algebra ℚ R],
      Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R → Prop :=
    fun {R} _ _ M => ∀ j : Fin k, M.mulVec (fun b => algebraMap ℚ R ((bw j).1 b)) ∈ W₀R R
  have hpres_all : ∀ {R : Type} [CommRing R] [Algebra ℚ R]
      {M : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R},
      PresW₀ M → ∀ v ∈ W₀R R, M.mulVec v ∈ W₀R R := by
    intro R _ _ M hM v hv ψ hψ
    conv_lhs => rw [hW₀R_decomp hv]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, linVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hpull : ∑ a, algebraMap ℚ R (ψ (Pi.single a 1)) *
        (linVec (φd i) v * M.mulVec (fun b => algebraMap ℚ R ((bw i).1 b)) a) =
        linVec (φd i) v * linVec ψ (M.mulVec (fun b => algebraMap ℚ R ((bw i).1 b))) := by
      simp only [linVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [hpull, hM i ψ hψ, mul_zero]
  have hresMat_mul : ∀ {R : Type} [CommRing R] [Algebra ℚ R]
      {M₁ M₂ : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R},
      PresW₀ M₂ → resMat (M₁ * M₂) = resMat M₁ * resMat M₂ := by
    intro R _ _ M₁ M₂ hM₂
    ext i j
    change linVec (φd i) ((M₁ * M₂).mulVec _) =
      ∑ r : Fin k, resMat M₁ i r * resMat M₂ r j
    rw [← Matrix.mulVec_mulVec]
    conv_lhs => rw [hW₀R_decomp (hM₂ j)]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, linVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    set c₂ : R := resMat M₂ r j
    change ∑ a, algebraMap ℚ R (φd i (Pi.single a 1)) *
        (c₂ * (M₁.mulVec (fun b => algebraMap ℚ R ((bw r).1 b))) a) =
      (∑ a, algebraMap ℚ R (φd i (Pi.single a 1)) *
        (M₁.mulVec (fun b => algebraMap ℚ R ((bw r).1 b))) a) * c₂
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hresMat_one : ∀ (R : Type) [CommRing R] [Algebra ℚ R],
      resMat (1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R) = 1 := by
    intro R _ _
    ext i j
    simp only [resMat, Matrix.one_mulVec, hlinVec_rat, hφd, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  -- Polynomials representing M i j and M⁻¹ i j = dInv * (adjugate M) i j in ℚ[GLVar]:
  let varMat : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) (MvPolynomial (GLVar (2 * A.g)) ℚ) :=
    fun a b => MvPolynomial.X (some (a, b))
  let invVarMat : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) (MvPolynomial (GLVar (2 * A.g)) ℚ) :=
    fun a b => MvPolynomial.X none * varMat.adjugate a b
  have heval_varMat : ∀ {R : Type} [CommRing R] [Algebra ℚ R]
      (g : GeneralLinearGroup (Fin (2 * A.g)) R) a b,
      evalGL g (varMat a b) = g.1 a b := fun _ _ _ => by simp [varMat, evalGL, evalGLCoord]
  have heval_invVarMat : ∀ {R : Type} [CommRing R] [Algebra ℚ R]
      (g : GeneralLinearGroup (Fin (2 * A.g)) R) a b,
      evalGL g (invVarMat a b) = g.inv a b := by
    intro R _ _ g a b
    let evHom : MvPolynomial (GLVar (2 * A.g)) ℚ →+* R :=
      MvPolynomial.eval₂Hom (algebraMap ℚ R)
        (fun v => Option.casesOn v g.inv.det (fun ij => g.1 ij.1 ij.2))
    have hmapM : evHom.mapMatrix varMat = g.1 := by
      ext p q; exact MvPolynomial.eval₂_X (algebraMap ℚ R) _ (some (p, q))
    have hadj : evHom (varMat.adjugate a b) = g.1.adjugate a b := by
      have := congrFun (congrFun (RingHom.map_adjugate evHom varMat) a) b
      rw [hmapM] at this; exact this
    change evHom (MvPolynomial.X none * varMat.adjugate a b) = g.inv a b
    rw [map_mul, hadj]
    have hxn : evHom (MvPolynomial.X none) = g.inv.det :=
      MvPolynomial.eval₂_X (algebraMap ℚ R) _ none
    rw [hxn]
    have hmul : g.inv = g.inv.det • g.1.adjugate := by
      have h1 : g.1 * (g.inv.det • g.1.adjugate) = 1 := by
        rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, ← Matrix.det_mul,
          g.inv_val, Matrix.det_one, one_smul]
      have h2 := congrArg (g.inv * ·) h1
      rw [← mul_assoc, g.inv_val, one_mul, mul_one] at h2
      exact h2.symm
    conv_rhs => rw [hmul]
    rw [Matrix.smul_apply, smul_eq_mul]
  let stabPoly : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) (MvPolynomial (GLVar (2 * A.g)) ℚ) →
      ((Fin (2 * A.g) → ℚ) →ₗ[ℚ] ℚ) → Fin k → MvPolynomial (GLVar (2 * A.g)) ℚ :=
    fun M ψ j => ∑ a, MvPolynomial.C (ψ (Pi.single a 1)) *
      ∑ b, M a b * MvPolynomial.C ((bw j).1 b)
  let S_stab : Set (MvPolynomial (GLVar (2 * A.g)) ℚ) :=
    {P | ∃ ψ ∈ Ann, ∃ j : Fin k, P = stabPoly varMat ψ j ∨ P = stabPoly invVarMat ψ j}
  have hmem_stab : ∀ (R : Type) [CommRing R] [Algebra ℚ R]
      (g : GeneralLinearGroup (Fin (2 * A.g)) R),
      g ∈ glZeroLocus R S_stab ↔ PresW₀ g.1 ∧ PresW₀ g.inv := by
    intro R _ _ g
    have hev1 : ∀ ψ j, evalGL g (stabPoly varMat ψ j) =
        linVec ψ (g.1.mulVec (fun b => algebraMap ℚ R ((bw j).1 b))) := by
      intro ψ j
      simp only [stabPoly, evalGL, evalGLCoord, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
      exact Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun b _ =>
        congrArg (· * _) (heval_varMat g a b))
    have hev2 : ∀ ψ j, evalGL g (stabPoly invVarMat ψ j) =
        linVec ψ (g.inv.mulVec (fun b => algebraMap ℚ R ((bw j).1 b))) := by
      intro ψ j
      simp only [stabPoly, evalGL, evalGLCoord, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
      exact Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun b _ =>
        congrArg (· * _) (heval_invVarMat g a b))
    constructor
    · intro hgS
      refine ⟨fun j ψ hψ => ?_, fun j ψ hψ => ?_⟩
      · rw [← hev1]; exact hgS _ ⟨ψ, hψ, j, Or.inl rfl⟩
      · rw [← hev2]; exact hgS _ ⟨ψ, hψ, j, Or.inr rfl⟩
    · rintro ⟨h1, h2⟩ _ ⟨ψ, hψ, j, rfl | rfl⟩
      · rw [hev1]; exact h1 j ψ hψ
      · rw [hev2]; exact h2 j ψ hψ
  -- General subgroup S_comm(𝒯) = S_stab ∪ {resMat g * T = T * resMat g | T ∈ 𝒯}:
  let resPoly : Fin k → Fin k → MvPolynomial (GLVar (2 * A.g)) ℚ :=
    fun i j => stabPoly varMat (φd i) j
  let commPoly : Matrix (Fin k) (Fin k) ℚ → Fin k → Fin k →
      MvPolynomial (GLVar (2 * A.g)) ℚ :=
    fun T i j => (∑ r, resPoly i r * MvPolynomial.C (T r j)) -
      (∑ r, MvPolynomial.C (T i r) * resPoly r j)
  let S_comm : Set (Matrix (Fin k) (Fin k) ℚ) → Set (MvPolynomial (GLVar (2 * A.g)) ℚ) :=
    fun 𝒯 => S_stab ∪ {P | ∃ T ∈ 𝒯, ∃ i j : Fin k, P = commPoly T i j}
  have hmem_comm : ∀ (𝒯 : Set (Matrix (Fin k) (Fin k) ℚ))
      (R : Type) [CommRing R] [Algebra ℚ R] (g : GeneralLinearGroup (Fin (2 * A.g)) R),
      g ∈ glZeroLocus R (S_comm 𝒯) ↔
        (PresW₀ g.1 ∧ PresW₀ g.inv) ∧
        ∀ T ∈ 𝒯, resMat g.1 * T.map (algebraMap ℚ R) =
          T.map (algebraMap ℚ R) * resMat g.1 := by
    intro 𝒯 R _ _ g
    have hev_res : ∀ i j, evalGL g (resPoly i j) = resMat g.1 i j := by
      intro i j
      simp only [resPoly, stabPoly, evalGL, evalGLCoord, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
      exact Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun b _ =>
        congrArg (· * _) (heval_varMat g a b))
    have hev_comm : ∀ T i j, evalGL g (commPoly T i j) =
        (resMat g.1 * T.map (algebraMap ℚ R) - T.map (algebraMap ℚ R) * resMat g.1) i j := by
      intro T i j
      simp only [commPoly, evalGL, evalGLCoord, MvPolynomial.eval₂_sub,
        MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
      congr 1
      · exact Finset.sum_congr rfl fun r _ => congrArg (· * _) (hev_res i r)
      · exact Finset.sum_congr rfl fun r _ => congrArg (_ * ·) (hev_res r j)
    constructor
    · intro hgS
      refine ⟨(hmem_stab R g).mp (fun P hP => hgS P (Or.inl hP)), fun T hT => ?_⟩
      ext i j
      exact sub_eq_zero.mp (by
        rw [← Matrix.sub_apply, ← hev_comm T i j]; exact hgS _ (Or.inr ⟨T, hT, i, j, rfl⟩))
    · rintro ⟨hstab, hcm⟩ P (hP | ⟨T, hT, i, j, rfl⟩)
      · exact (hmem_stab R g).mpr hstab P hP
      · rw [hev_comm, hcm T hT, sub_self]; rfl
  have hS_comm_grp : ∀ 𝒯, IsRatAlgSubgroup (2 * A.g) (S_comm 𝒯) := by
    intro 𝒯 R _ _
    have h1_pres : PresW₀ (1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R) := by
      intro j ψ hψ
      rw [Matrix.one_mulVec, hlinVec_rat, hψ _ (bw j).2, map_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [hmem_comm]
      exact ⟨⟨h1_pres, h1_pres⟩, fun T _ => by
        change resMat (1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) R) * _ = _ * resMat 1
        rw [hresMat_one R, one_mul, mul_one]⟩
    · intro g₁ hg₁ g₂ hg₂
      rw [hmem_comm] at hg₁ hg₂ ⊢
      refine ⟨⟨fun j => by
          change (g₁.1 * g₂.1).mulVec _ ∈ _
          rw [← Matrix.mulVec_mulVec]
          exact hpres_all hg₁.1.1 _ (hg₂.1.1 j),
        fun j => by
          change (g₂.inv * g₁.inv).mulVec _ ∈ _
          rw [← Matrix.mulVec_mulVec]
          exact hpres_all hg₂.1.2 _ (hg₁.1.2 j)⟩, fun T hT => ?_⟩
      change resMat (g₁.1 * g₂.1) * _ = _ * resMat (g₁.1 * g₂.1)
      rw [hresMat_mul hg₂.1.1, mul_assoc, hg₂.2 T hT, ← mul_assoc, hg₁.2 T hT, mul_assoc]
    · intro g hg
      rw [hmem_comm] at hg ⊢
      refine ⟨⟨hg.1.2, hg.1.1⟩, fun T hT => ?_⟩
      have hmul1 : resMat g.inv * resMat g.1 = 1 := by
        rw [← hresMat_mul hg.1.1, g.inv_val, hresMat_one]
      have hmul2 : resMat g.1 * resMat g.inv = 1 := by
        rw [← hresMat_mul hg.1.2, g.val_inv, hresMat_one]
      calc
        resMat g.inv * T.map (algebraMap ℚ R)
          = resMat g.inv * T.map (algebraMap ℚ R) * (resMat g.1 * resMat g.inv) := by
            rw [hmul2, mul_one]
        _ = resMat g.inv * (T.map (algebraMap ℚ R) * resMat g.1) * resMat g.inv := by
            simp [mul_assoc]
        _ = (resMat g.inv * resMat g.1) * T.map (algebraMap ℚ R) * resMat g.inv := by
            rw [← hg.2 T hT]; simp [mul_assoc]
        _ = T.map (algebraMap ℚ R) * resMat g.inv := by rw [hmul1, one_mul]
  -- Check PresW₀ X for all X ∈ mtLie A ℝ, and resMat (hodgeC A) = resMat Zc!
  have hpres_mtLie_rat : ∀ X ∈ mtLie A ℚ, PresW₀ X := by
    intro X hX j ψ hψ
    have hmem : X.mulVec (bw j).1 ∈ W₀ := hW₀_mtLie X hX _ (bw j).2
    have heq : (fun b => algebraMap ℚ ℚ ((bw j).1 b)) = (bw j).1 := rfl
    rw [heq]
    have hl := hlinVec_rat ψ (X.mulVec (bw j).1) ℚ
    simpa using hl.trans (by simp [hψ _ hmem])
  have hpres_mtLie_real : ∀ X ∈ mtLie A ℝ, PresW₀ X := by
    intro X hX
    have hsp := algGrpLie_eq_span_rat (containsDeligneTorus_mtDefSet A).1 ℝ X hX
    refine Submodule.span_induction (p := fun U _ => PresW₀ U) ?_
      (fun j ψ _ => by simp [linVec])
      (fun U V _ _ hU hV j ψ hψ => by
        have hlin : linVec ψ ((U + V).mulVec (fun b => algebraMap ℚ ℝ ((bw j).1 b))) =
            linVec ψ (U.mulVec (fun b => algebraMap ℚ ℝ ((bw j).1 b))) +
            linVec ψ (V.mulVec (fun b => algebraMap ℚ ℝ ((bw j).1 b))) := by
          simp only [Matrix.add_mulVec, linVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hlin, hU j ψ hψ, hV j ψ hψ, add_zero])
      (fun c U _ hU j ψ hψ => by
        have : linVec ψ ((c • U).mulVec (fun b => algebraMap ℚ ℝ ((bw j).1 b))) =
            c * linVec ψ (U.mulVec (fun b => algebraMap ℚ ℝ ((bw j).1 b))) := by
          simp only [Matrix.smul_mulVec, linVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [this, hU j ψ hψ, mul_zero]) hsp
    rintro _ ⟨X₀, hX₀, rfl⟩ j ψ hψ
    have hmv : (X₀.map (algebraMap ℚ ℝ)).mulVec (fun b => algebraMap ℚ ℝ ((bw j).1 b)) =
        fun a => algebraMap ℚ ℝ ((X₀.mulVec (bw j).1) a) := by
      ext a; simp [Matrix.mulVec, dotProduct]
    rw [hmv, hlinVec_rat, hψ _ (hW₀_mtLie X₀ hX₀ _ (bw j).2), map_zero]
  have hpres_deligne : ∀ z : ℂ, PresW₀ (deligneTorusMat A z) := by
    intro z j ψ hψ
    rw [deligneTorusMat_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    have hlin_sub : ∀ (c₁ c₂ : ℝ) (u₁ u₂ : Fin (2 * A.g) → ℝ),
        linVec ψ (c₁ • u₁ - c₂ • u₂) = c₁ * linVec ψ u₁ - c₂ * linVec ψ u₂ := by
      intro c₁ c₂ u₁ u₂
      simp only [linVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun a _ => by ring
    rw [hlin_sub, hlinVec_rat, hψ _ (bw j).2, map_zero,
      hpres_mtLie_real _ (hodgeC_mem_mtLie_real A) j ψ hψ]
    ring
  rcases mtLie_decomp_real A hg (hodgeC_mem_mtLie_real A) with
    ⟨Zc, hZc_mem, Xh, hXh_mem, hC_eq, hZc_cent, _⟩
  have hres_Xh : resMat Xh = 0 := by
    have hsp : Xh ∈ (mtCommLie A ℝ).toSubmodule := hXh_mem
    rw [mtCommLie_eq_span_rat A ℝ] at hsp
    have hkill : ∀ U ∈ Submodule.span ℝ
        ((fun Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ => Z.map (algebraMap ℚ ℝ)) ''
          (mtCommLie A ℚ : Set (Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ))),
        ∀ j : Fin k, U.mulVec (fun b => algebraMap ℚ ℝ ((bw j).1 b)) = 0 := by
      intro U hU
      refine Submodule.span_induction ?_
        (fun _ => Matrix.zero_mulVec _)
        (fun _ _ _ _ ha hb j => by rw [Matrix.add_mulVec, ha j, hb j, add_zero])
        (fun c _ _ ha j => by rw [Matrix.smul_mulVec, ha j, smul_zero]) hU
      rintro _ ⟨Y₀, hY₀, rfl⟩ j
      ext a
      have ha := congrFun ((bw j).2 Y₀ hY₀) a
      simpa [Matrix.mulVec, dotProduct] using congrArg (algebraMap ℚ ℝ) ha
    ext i j
    change linVec (φd i) (Xh.mulVec (fun b => algebraMap ℚ ℝ ((bw j).1 b))) = 0
    rw [hkill Xh hsp j]; simp [linVec]
  have hres_add : ∀ M₁ M₂ : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ,
      resMat (M₁ + M₂) = resMat M₁ + resMat M₂ := by
    intro M₁ M₂; ext i j
    change linVec (φd i) ((M₁ + M₂).mulVec _) =
      linVec (φd i) (M₁.mulVec _) + linVec (φd i) (M₂.mulVec _)
    simp only [Matrix.add_mulVec, linVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hres_smul : ∀ (c : ℝ) (M : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ),
      resMat (c • M) = c • resMat M := by
    intro c M; ext i j
    change linVec (φd i) ((c • M).mulVec _) = c * linVec (φd i) (M.mulVec _)
    simp only [Matrix.smul_mulVec, linVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hres_C : resMat (hodgeC A) = resMat Zc := by
    rw [hC_eq, hres_add, hres_Xh, add_zero]
  have hres_rat_map : ∀ X₀ : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ,
      resMat (X₀.map (algebraMap ℚ ℝ)) = (resMat X₀).map (algebraMap ℚ ℝ) := by
    intro X₀; ext i j
    change linVec (φd i) ((X₀.map (algebraMap ℚ ℝ)).mulVec _) =
      algebraMap ℚ ℝ (linVec (φd i) (X₀.mulVec _))
    simp [linVec, Matrix.mulVec, dotProduct]
  -- Step 1: 𝒵 = {T ∈ M_k(ℚ) | ∀ X ∈ mtLie A ℚ, resMat X * T = T * resMat X}:
  let 𝒵 : Set (Matrix (Fin k) (Fin k) ℚ) :=
    {T | ∀ X ∈ mtLie A ℚ, resMat X * T = T * resMat X}
  have hT_comm_Zc : ∀ T ∈ 𝒵,
      resMat Zc * T.map (algebraMap ℚ ℝ) = T.map (algebraMap ℚ ℝ) * resMat Zc := by
    intro T hT
    have hsp := algGrpLie_eq_span_rat (containsDeligneTorus_mtDefSet A).1 ℝ Zc hZc_mem
    refine Submodule.span_induction
      (p := fun U _ => resMat U * T.map (algebraMap ℚ ℝ) =
        T.map (algebraMap ℚ ℝ) * resMat U) ?_
      (by
        have h0 : resMat (0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) = 0 := by
          ext i j; simp [resMat, linVec]
        simp [h0])
      (fun _ _ _ _ ha hb => by rw [hres_add, add_mul, mul_add, ha, hb])
      (fun c _ _ ha => by rw [hres_smul, smul_mul_assoc, mul_smul_comm, ha]) hsp
    rintro _ ⟨X₀, hX₀, rfl⟩
    rw [hres_rat_map, ← Matrix.map_mul, hT X₀ hX₀, Matrix.map_mul]
  have hcontains_comm : ∀ 𝒯 : Set (Matrix (Fin k) (Fin k) ℚ),
      (∀ T ∈ 𝒯, resMat Zc * T.map (algebraMap ℚ ℝ) = T.map (algebraMap ℚ ℝ) * resMat Zc) →
      ContainsDeligneTorus A (S_comm 𝒯) := by
    intro 𝒯 h𝒯
    refine ⟨hS_comm_grp 𝒯, fun z g hz hgz => ?_⟩
    rw [hmem_comm]
    have hginv : g.inv = deligneTorusMat A z⁻¹ := by
      have : g = deligneTorusGL A hz := Units.ext hgz
      rw [this]; rfl
    refine ⟨⟨hgz ▸ hpres_deligne z, hginv ▸ hpres_deligne z⁻¹⟩, fun T hT => ?_⟩
    have hres_dz : resMat g.1 = (z⁻¹).re • 1 - (z⁻¹).im • resMat Zc := by
      rw [hgz, deligneTorusMat_eq, sub_eq_add_neg,
        show -((z⁻¹).im • hodgeC A) = (-(z⁻¹).im) • hodgeC A by simp,
        hres_add, hres_smul, hres_smul, hresMat_one ℝ, hres_C, neg_smul, ← sub_eq_add_neg]
    rw [hres_dz]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h𝒯 T hT]
  have h𝒵_dt : ContainsDeligneTorus A (S_comm 𝒵) := hcontains_comm 𝒵 hT_comm_Zc
  -- Components of resMat Zc in a ℚ-basis of ℝ all lie in 𝒵!
  let bR := Module.Basis.ofVectorSpace ℚ ℝ
  let Tcomp : _ → Matrix (Fin k) (Fin k) ℚ := fun α i j => bR.repr (resMat Zc i j) α
  have hTcomp_mem : ∀ α, Tcomp α ∈ 𝒵 := by
    intro α X hX
    have hcommR : resMat (X.map (algebraMap ℚ ℝ)) * resMat Zc =
        resMat Zc * resMat (X.map (algebraMap ℚ ℝ)) := by
      have hXR : X.map (algebraMap ℚ ℝ) ∈ mtLie A ℝ :=
        algGrpLie_map (containsDeligneTorus_mtDefSet A).1 (Algebra.ofId ℚ ℝ) hX
      have h0 := sub_eq_zero.mp (hZc_cent _ hXR)
      rw [← hresMat_mul (hpres_mtLie_real Zc hZc_mem), ← h0,
        hresMat_mul (hpres_mtLie_real _ hXR)]
    rw [hres_rat_map] at hcommR
    ext i j
    have hij := congrArg (fun r => bR.repr r α) (congrFun (congrFun hcommR i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum] at hij
    have hsc1 : ∀ (q : ℚ) (r : ℝ), algebraMap ℚ ℝ q * r = q • r :=
      fun q r => (Algebra.smul_def q r).symm
    have hsc2 : ∀ (r : ℝ) (q : ℚ), r * algebraMap ℚ ℝ q = q • r :=
      fun r q => by rw [mul_comm, Algebra.smul_def]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at hij
    simp only [Tcomp]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans
      (hij.trans (Finset.sum_congr rfl fun r _ => ?_))
    · rw [hsc1, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    · rw [hsc2, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  -- Step 2: 𝒜 = {ℚ-components of resMat a.1 | a ∈ MT(A)(ℂ)}; every A' ∈ 𝒜 commutes with resMat Zc!
  let bC := Module.Basis.ofVectorSpace ℚ ℂ
  let Acomp : GeneralLinearGroup (Fin (2 * A.g)) ℂ → _ → Matrix (Fin k) (Fin k) ℚ :=
    fun a β i j => bC.repr (resMat a.1 i j) β
  let 𝒜 : Set (Matrix (Fin k) (Fin k) ℚ) :=
    {M | ∃ a ∈ mumfordTatePts A ℂ, ∃ β, M = Acomp a β}
  have h𝒜_comm_Zc : ∀ M ∈ 𝒜,
      resMat Zc * M.map (algebraMap ℚ ℝ) = M.map (algebraMap ℚ ℝ) * resMat Zc := by
    rintro _ ⟨a, ha, β, rfl⟩
    have ha𝒵 := (hmem_comm 𝒵 ℂ a).mp (ha _ h𝒵_dt)
    have hcomm_α : ∀ α, Acomp a β * Tcomp α = Tcomp α * Acomp a β := by
      intro α
      have hc := ha𝒵.2 (Tcomp α) (hTcomp_mem α)
      ext i j
      have hij := congrArg (fun c => bC.repr c β) (congrFun (congrFun hc i) j)
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum] at hij
      have hsc1 : ∀ (c : ℂ) (q : ℚ), c * algebraMap ℚ ℂ q = q • c :=
        fun c q => by rw [mul_comm, Algebra.smul_def]
      have hsc2 : ∀ (q : ℚ) (c : ℂ), algebraMap ℚ ℂ q * c = q • c :=
        fun q c => (Algebra.smul_def q c).symm
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at hij
      simp only [Acomp]
      refine (Finset.sum_congr rfl fun r _ => ?_).trans
        (hij.trans (Finset.sum_congr rfl fun r _ => ?_))
      · rw [hsc1, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      · rw [hsc2, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    -- Reassemble resMat Zc = ∑_{α ∈ s} bR α • (Tcomp α)_ℝ!
    let s := Finset.univ.biUnion fun i : Fin k =>
      Finset.univ.biUnion fun j : Fin k => (bR.repr (resMat Zc i j)).support
    have hZc_sum : resMat Zc = ∑ α ∈ s, bR α • (Tcomp α).map (algebraMap ℚ ℝ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      have hs := bR.linearCombination_repr (resMat Zc i j)
      rw [Finsupp.linearCombination_apply] at hs
      change (bR.repr (resMat Zc i j)).sum (fun α c => c • bR α) = resMat Zc i j at hs
      rw [← hs, Finsupp.sum]
      have hsub : (bR.repr (resMat Zc i j)).support ⊆ s := fun α hα =>
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hα⟩⟩
      refine (Finset.sum_subset hsub fun α _ hα => by
        rw [Finsupp.notMem_support_iff.mp hα, zero_smul]).trans ?_
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Algebra.smul_def, mul_comm]
    rw [hZc_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← Matrix.map_mul, ← hcomm_α α, Matrix.map_mul]
  have h𝒜_dt : ContainsDeligneTorus A (S_comm 𝒜) := hcontains_comm 𝒜 h𝒜_comm_Zc
  -- Therefore resMat a.1 and resMat b.1 commute for ALL a, b ∈ MT(A)(ℂ)!
  have hmt_ab : ∀ a ∈ mumfordTatePts A ℂ, ∀ b ∈ mumfordTatePts A ℂ,
      resMat (a * b * a⁻¹ * b⁻¹).1 = 1 ∧ PresW₀ (a * b * a⁻¹ * b⁻¹).1 := by
    intro a ha b hb
    have haS := (hmem_comm 𝒜 ℂ a).mp (ha _ h𝒜_dt)
    have hbS := (hmem_comm 𝒜 ℂ b).mp (hb _ h𝒜_dt)
    have hba : resMat b.1 * resMat a.1 = resMat a.1 * resMat b.1 := by
      let s := Finset.univ.biUnion fun i : Fin k =>
        Finset.univ.biUnion fun j : Fin k => (bC.repr (resMat a.1 i j)).support
      have ha_sum : resMat a.1 = ∑ β ∈ s, bC β • (Acomp a β).map (algebraMap ℚ ℂ) := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        have hs := bC.linearCombination_repr (resMat a.1 i j)
        rw [Finsupp.linearCombination_apply] at hs
        change (bC.repr (resMat a.1 i j)).sum (fun β c => c • bC β) = resMat a.1 i j at hs
        rw [← hs, Finsupp.sum]
        have hsub : (bC.repr (resMat a.1 i j)).support ⊆ s := fun β hβ =>
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hβ⟩⟩
        refine (Finset.sum_subset hsub fun β _ hβ => by
          rw [Finsupp.notMem_support_iff.mp hβ, zero_smul]).trans ?_
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Algebra.smul_def, mul_comm]
      rw [ha_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, hbS.2 _ ⟨a, ha, β, rfl⟩]
    have hcommS := ((hS_comm_grp 𝒜 ℂ).2.1 _
      ((hS_comm_grp 𝒜 ℂ).2.1 _ ((hS_comm_grp 𝒜 ℂ).2.1 _ (ha _ h𝒜_dt) _ (hb _ h𝒜_dt))
        _ ((hS_comm_grp 𝒜 ℂ).2.2 _ (ha _ h𝒜_dt)))
      _ ((hS_comm_grp 𝒜 ℂ).2.2 _ (hb _ h𝒜_dt)))
    have hpres_c := ((hmem_comm 𝒜 ℂ _).mp hcommS).1.1
    refine ⟨?_, hpres_c⟩
    change resMat (a.1 * b.1 * a.inv * b.inv) = 1
    rw [hresMat_mul (M₁ := a.1 * b.1 * a.inv) (M₂ := b.inv) hbS.1.2,
      hresMat_mul (M₁ := a.1 * b.1) (M₂ := a.inv) haS.1.2,
      hresMat_mul (M₁ := a.1) (M₂ := b.1) hbS.1.1, ← hba]
    have hbinv : resMat b.1 * resMat b.inv = 1 := by
      rw [← hresMat_mul hbS.1.2, b.val_inv, hresMat_one]
    have hainv : resMat a.1 * resMat a.inv = 1 := by
      rw [← hresMat_mul haS.1.2, a.val_inv, hresMat_one]
    rw [mul_assoc (resMat b.1) (resMat a.1) (resMat a.inv), hainv, mul_one, hbinv]
  -- Step 3: For any v₀ ∈ W₀, S_fix(v₀) = {g.1.mulVec v₀ = v₀} contains MT commutators!
  intro v₀ hv₀
  let S_fix : Set (MvPolynomial (GLVar (2 * A.g)) ℚ) :=
    {P | ∃ a : Fin (2 * A.g), P = (∑ b, varMat a b * MvPolynomial.C (v₀ b)) -
      MvPolynomial.C (v₀ a)}
  have hmem_fix : ∀ (R : Type) [CommRing R] [Algebra ℚ R]
      (g : GeneralLinearGroup (Fin (2 * A.g)) R),
      g ∈ glZeroLocus R S_fix ↔
        g.1.mulVec (fun b => algebraMap ℚ R (v₀ b)) = fun b => algebraMap ℚ R (v₀ b) := by
    intro R _ _ g
    have hev : ∀ a, evalGL g ((∑ b, varMat a b * MvPolynomial.C (v₀ b)) -
        MvPolynomial.C (v₀ a)) =
        g.1.mulVec (fun b => algebraMap ℚ R (v₀ b)) a - algebraMap ℚ R (v₀ a) := by
      intro a
      simp [varMat, evalGL, evalGLCoord, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, Matrix.mulVec, dotProduct]
    constructor
    · intro hgS; ext a; exact sub_eq_zero.mp (by rw [← hev]; exact hgS _ ⟨a, rfl⟩)
    · rintro hfix _ ⟨a, rfl⟩; rw [hev, congrFun hfix a, sub_self]
  have hfix_mc : ContainsMTCommutators A S_fix := by
    constructor
    · intro R _ _
      refine ⟨by rw [hmem_fix]; simp, ?_, ?_⟩
      · intro g₁ hg₁ g₂ hg₂
        rw [hmem_fix] at hg₁ hg₂ ⊢
        change (g₁.1 * g₂.1).mulVec _ = _
        rw [← Matrix.mulVec_mulVec, hg₂, hg₁]
      · intro g hg
        rw [hmem_fix] at hg ⊢
        have := congrArg g.inv.mulVec hg
        rw [Matrix.mulVec_mulVec, g.inv_val, Matrix.one_mulVec] at this
        exact this.symm
    · intro a ha b hb
      rw [hmem_fix]
      rcases hmt_ab a ha b hb with ⟨hres1, hpres1⟩
      have hfix_bw : ∀ j : Fin k,
          (a * b * a⁻¹ * b⁻¹).1.mulVec (fun c => algebraMap ℚ ℂ ((bw j).1 c)) =
            fun c => algebraMap ℚ ℂ ((bw j).1 c) := by
        intro j
        rw [hW₀R_decomp (hpres1 j)]
        have hcoef : ∀ i : Fin k,
            linVec (φd i) ((a * b * a⁻¹ * b⁻¹).1.mulVec
              (fun c => algebraMap ℚ ℂ ((bw j).1 c))) = if i = j then 1 else 0 := by
          intro i
          change resMat (a * b * a⁻¹ * b⁻¹).1 i j = _
          rw [hres1]; simp [Matrix.one_apply]
        simp_rw [hcoef]; simp
      have hv₀_sum := (bw.sum_repr ⟨v₀, hv₀⟩).symm
      have hv₀C : (fun c => algebraMap ℚ ℂ (v₀ c)) =
          ∑ j : Fin k, algebraMap ℚ ℂ (bw.repr ⟨v₀, hv₀⟩ j) •
            (fun c => algebraMap ℚ ℂ ((bw j).1 c)) := by
        ext c
        have hc0 := congrArg Subtype.val hv₀_sum
        rw [AddSubmonoidClass.coe_finsetSum] at hc0
        have hc := congrArg (algebraMap ℚ ℂ) (congrFun hc0 c)
        simpa only [SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          map_sum, map_mul] using hc
      rw [hv₀C, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, hfix_bw j]
  intro g hg
  simpa using (hmem_fix ℚ g).mp (hg S_fix hfix_mc)

lemma no_nonzero_mtCommLie_fixed_complex (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    (h2 : ¬ ∃ v : H1Rat A, v ≠ 0 ∧ ∀ g ∈ mumfordTateDerivedPts A ℚ, g.1.mulVec v = v)
    {v : Fin (2 * A.g) → ℂ} (hv : ∀ Z ∈ mtCommLie A ℂ, Z.mulVec v = 0) :
    v = 0 := by
  let bC := Module.Basis.ofVectorSpace ℚ ℂ
  have hcomp0 : ∀ α, (fun a => bC.repr (v a) α) = (0 : Fin (2 * A.g) → ℚ) := by
    intro α
    let vQ : Fin (2 * A.g) → ℚ := fun a => bC.repr (v a) α
    have hvQ_inv : ∀ Y ∈ mtCommLie A ℚ, Y.mulVec vQ = 0 := by
      intro Y hY
      have h0 := hv (Y.map (algebraMap ℚ ℂ)) (mtCommLie_map A (Algebra.ofId ℚ ℂ) hY)
      ext a
      have ha := congrArg (fun c => bC.repr c α) (congrFun h0 a)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply,
        map_zero, Finsupp.zero_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at ha
      simp only [Matrix.mulVec, dotProduct, vQ, Pi.zero_apply]
      rw [← ha]; refine (Finset.sum_congr rfl fun j _ => ?_).symm
      have h1 : algebraMap ℚ ℂ (Y a j) * v j = Y a j • v j := (Algebra.smul_def _ _).symm
      rw [h1, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_contra hne
    exact h2 ⟨vQ, hne, mtCommLie_inv_fixed_by_mtDer A hg vQ hvQ_inv⟩
  ext a
  exact bC.repr.injective (by ext α; simpa using congrFun (hcomp0 α) a)

/-! ### Link 3b: Orthogonal irreducible `h_ℂ`-submodule with singular action -/

def IsHInv (A : AbelianVarietyOverNumberField)
    (W : Submodule ℂ (Fin (2 * A.g) → ℂ)) : Prop :=
  ∀ Z ∈ mtCommLie A ℂ, ∀ w ∈ W, Z.mulVec w ∈ W

def IsHIrred (A : AbelianVarietyOverNumberField)
    (W : Submodule ℂ (Fin (2 * A.g) → ℂ)) : Prop :=
  W ≠ ⊥ ∧ IsHInv A W ∧
    ∀ U : Submodule ℂ (Fin (2 * A.g) → ℂ), U ≤ W → IsHInv A U → U = ⊥ ∨ U = W

lemma innerBC_add_right (A : AbelianVarietyOverNumberField)
    (u v₁ v₂ : Fin (2 * A.g) → ℂ) :
    innerBC A u (v₁ + v₂) = innerBC A u v₁ + innerBC A u v₂ := by
  simp [innerBC, Matrix.mulVec_add, dotProduct_add]

lemma innerBC_smul_right (A : AbelianVarietyOverNumberField)
    (c : ℂ) (u v : Fin (2 * A.g) → ℂ) :
    innerBC A u (c • v) = c * innerBC A u v := by
  simp [innerBC, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma innerBC_onb (A : AbelianVarietyOverNumberField) :
    ∀ (k : ℕ) (W : Submodule ℂ (Fin (2 * A.g) → ℂ)),
      Module.finrank ℂ W = k →
      ∃ e : Fin k → (Fin (2 * A.g) → ℂ),
        (∀ i, e i ∈ W) ∧
        (∀ i j, innerBC A (e i) (e j) = if i = j then 1 else 0) ∧
        ∀ w ∈ W, w = ∑ i : Fin k, innerBC A (e i) w • e i := by
  intro k
  induction k with
  | zero =>
    intro W hW
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun w hw => ?_⟩
    rw [hbot] at hw; simp [show w = 0 from hw]
  | succ k ih =>
    intro W hW
    have hne : W ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hW; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v₀, hv₀W, hv₀⟩
    rcases innerBC_self_pos A hv₀ with ⟨hpos, him0⟩
    let c : ℂ := (((Real.sqrt (innerBC A v₀ v₀).re)⁻¹ : ℝ) : ℂ)
    let u := c • v₀
    have huW : u ∈ W := W.smul_mem c hv₀W
    have huu : innerBC A u u = 1 := by
      have hvv : innerBC A v₀ v₀ = ((innerBC A v₀ v₀).re : ℂ) :=
        Complex.ext rfl him0
      unfold u
      rw [innerBC_smul_right, innerBC_comm_conj, innerBC_smul_right]
      simp only [c, map_mul, Complex.star_def, Complex.conj_ofReal]
      have hvv' : (starRingEnd ℂ) (innerBC A v₀ v₀) = ((innerBC A v₀ v₀).re : ℂ) := by
        conv_lhs => rw [hvv]
        exact Complex.conj_ofReal _
      rw [hvv']
      exact_mod_cast (by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (le_of_lt hpos),
          inv_mul_cancel₀ (ne_of_gt hpos)] :
        (Real.sqrt (innerBC A v₀ v₀).re)⁻¹ *
          ((Real.sqrt (innerBC A v₀ v₀).re)⁻¹ * (innerBC A v₀ v₀).re) = 1)
    let φ : W →ₗ[ℂ] ℂ :=
      { toFun := fun w => innerBC A u w.1
        map_add' := fun a b => innerBC_add_right A u a.1 b.1
        map_smul' := fun r a => innerBC_smul_right A r u a.1 }
    let W' : Submodule ℂ (Fin (2 * A.g) → ℂ) :=
      Submodule.map W.subtype (LinearMap.ker φ)
    have hdimW' : Module.finrank ℂ W' = k := by
      have heq := (Submodule.equivMapOfInjective W.subtype Subtype.val_injective
        (LinearMap.ker φ)).finrank_eq
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hrng : Module.finrank ℂ (LinearMap.range φ) = 1 := by
        have htop : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun r _ =>
          ⟨r • ⟨u, huW⟩, by simp [φ, innerBC_smul_right, huu]⟩
        rw [htop, finrank_top, Module.finrank_self]
      have hker_eq : Module.finrank ℂ W' = Module.finrank ℂ (LinearMap.ker φ) :=
        LinearEquiv.finrank_eq
          (LinearEquiv.ofBijective
            ((W.subtype.comp (LinearMap.ker φ).subtype).codRestrict W'
              fun z => ⟨z.1, z.2, rfl⟩)
            ⟨fun z₁ z₂ h => Subtype.ext (Subtype.ext (congrArg (fun w : W' => w.1) h)),
             fun ⟨_, w, hw, hwe⟩ => ⟨⟨w, hw⟩, Subtype.ext hwe⟩⟩).symm
      omega
    rcases ih W' hdimW' with ⟨e', he'W, he'orth, he'sum⟩
    refine ⟨Fin.cases u e', ?_, ?_, ?_⟩
    · intro i; refine Fin.cases huW (fun j => ?_) i
      rcases he'W j with ⟨w, _, hw⟩
      change e' j ∈ W; have hwe : (w : Fin (2 * A.g) → ℂ) = e' j := hw; rw [← hwe]; exact w.2
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (by simp [huu]) (fun j' => ?_) j
        simp only [(Fin.succ_ne_zero _).symm, ↓reduceIte, Fin.cases_zero, Fin.cases_succ]
        rcases he'W j' with ⟨w, hw, hwe⟩
        have h1 : (w : Fin (2 * A.g) → ℂ) = e' j' := hwe; rw [← h1]; exact hw
      · refine Fin.cases ?_ (fun j' => by simpa [Fin.succ_inj] using he'orth i' j') j
        simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.cases_zero, Fin.cases_succ]
        rw [innerBC_comm_conj]
        rcases he'W i' with ⟨w, hw, hwe⟩
        have hw0 : innerBC A u (e' i') = 0 := by
          have h1 : (w : Fin (2 * A.g) → ℂ) = e' i' := hwe; rw [← h1]; exact hw
        change (starRingEnd ℂ) (innerBC A u (e' i')) = 0; rw [hw0, map_zero]
    · intro w hw
      have hw' : w - innerBC A u w • u ∈ W' :=
        ⟨⟨w - innerBC A u w • u, W.sub_mem hw (W.smul_mem _ huW)⟩,
          by change innerBC A u (w - innerBC A u w • u) = 0
             rw [sub_eq_add_neg, innerBC_add_right,
               show -(innerBC A u w • u) = (-innerBC A u w) • u by simp,
               innerBC_smul_right, huu, mul_one, add_neg_cancel], rfl⟩
      have hs := he'sum _ hw'
      have horth_u : ∀ j, innerBC A (e' j) (w - innerBC A u w • u) = innerBC A (e' j) w := by
        intro j
        rw [sub_eq_add_neg, innerBC_add_right,
          show -(innerBC A u w • u) = (-innerBC A u w) • u by simp,
          innerBC_smul_right, innerBC_comm_conj]
        rcases he'W j with ⟨z, hz, hze⟩
        have hz0 : innerBC A (e' j) u = 0 := by
          rw [innerBC_comm_conj]
          have h1 : (z : Fin (2 * A.g) → ℂ) = e' j := hze
          have h2 : innerBC A u z.1 = 0 := hz
          rw [← h1, h2, star_zero]
        rw [hz0, mul_zero, add_zero]
      simp_rw [horth_u] at hs
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [← hs]; abel

noncomputable def orthSub (A : AbelianVarietyOverNumberField)
    (V U : Submodule ℂ (Fin (2 * A.g) → ℂ)) :
    Submodule ℂ (Fin (2 * A.g) → ℂ) where
  carrier := {v | v ∈ V ∧ ∀ u ∈ U, innerBC A u v = 0}
  zero_mem' := ⟨V.zero_mem, fun u _ => by simp [innerBC]⟩
  add_mem' := fun ha hb => ⟨V.add_mem ha.1 hb.1,
    fun u hu => by rw [innerBC_add_right, ha.2 u hu, hb.2 u hu, add_zero]⟩
  smul_mem' := fun c _ ha => ⟨V.smul_mem c ha.1,
    fun u hu => by rw [innerBC_smul_right, ha.2 u hu, mul_zero]⟩

lemma orthSub_split (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {V U : Submodule ℂ (Fin (2 * A.g) → ℂ)} (hUV : U ≤ V)
    (hV : IsHInv A V) (hU : IsHInv A U) :
    IsHInv A (orthSub A V U) ∧ Disjoint U (orthSub A V U) ∧
      U ⊔ orthSub A V U = V := by
  refine ⟨?_, ?_, ?_⟩
  · intro Z hZ v ⟨hvV, hvU⟩
    refine ⟨hV Z hZ v hvV, fun u hu => ?_⟩
    rw [innerBC_comm_conj, innerBC_adjBC]
    have h0 := hvU _ (hU _ (adjBC_closed_mtCommLie A hg hZ) u hu)
    rw [innerBC_comm_conj] at h0; exact h0
  · rw [Submodule.disjoint_def]
    intro v hvU ⟨_, hvo⟩
    by_contra hne
    have h0 := hvo v hvU
    have hp := (innerBC_self_pos A hne).1
    rw [h0] at hp; simp at hp
  · apply le_antisymm (sup_le hUV fun _ (hv : _ ∧ _) => hv.1)
    intro v hv
    rcases innerBC_onb A (Module.finrank ℂ U) U rfl with ⟨e, heU, heorth, hesum⟩
    let p := ∑ i, innerBC A (e i) v • e i
    have hpU : p ∈ U := U.sum_mem fun i _ => U.smul_mem _ (heU i)
    have hq : v - p ∈ orthSub A V U := by
      refine ⟨V.sub_mem hv (hUV hpU), fun u hu => ?_⟩
      have hei : ∀ j, innerBC A (e j) (v - p) = 0 := by
        intro j
        have hjp : innerBC A (e j) p = innerBC A (e j) v := by
          simp only [p, innerBC, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
            dotProduct_smul, smul_eq_mul]
          change ∑ i, innerBC A (e i) v * innerBC A (e j) (e i) = innerBC A (e j) v
          simp [heorth]
        rw [sub_eq_add_neg, innerBC_add_right,
          show -p = (-1 : ℂ) • p by simp, innerBC_smul_right, hjp]
        ring
      rw [hesum u hu]
      have : ∀ (m : ℕ) (cs : Fin m → ℂ) (us : Fin m → Fin (2 * A.g) → ℂ),
          (∀ j, innerBC A (us j) (v - p) = 0) →
          innerBC A (∑ j, cs j • us j) (v - p) = 0 := by
        intro m cs us hus
        rw [innerBC_comm_conj]
        have hsum : innerBC A (v - p) (∑ j, cs j • us j) =
            ∑ j, cs j * star (innerBC A (us j) (v - p)) := by
          simp only [innerBC, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
            dotProduct_smul, smul_eq_mul]
          exact Finset.sum_congr rfl fun j _ => congrArg _ (innerBC_comm_conj A _ _)
        rw [hsum]; simp [hus]
      exact this _ _ _ hei
    have hv_eq : v = p + (v - p) := by abel
    rw [hv_eq]
    exact Submodule.add_mem_sup hpU hq

lemma exists_irred_singular (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    (hdet : ∀ Z ∈ mtCommLie A ℂ, Z.det = 0) :
    ∃ W : Submodule ℂ (Fin (2 * A.g) → ℂ), IsHIrred A W ∧
      ∀ Z ∈ mtCommLie A ℂ, ∀ hZW : ∀ w ∈ W, Z.mulVec w ∈ W,
        LinearMap.det ((Matrix.toLin' Z).restrict hZW) = 0 := by
  classical
  -- Prove for every nonzero h_ℂ-invariant V with ∀ Z ∈ h_ℂ, det(Z|_V) = 0!
  let m := Module.finrank ℂ (mtCommLie A ℂ)
  let bL : Module.Basis (Fin m) ℂ (mtCommLie A ℂ) := Module.finBasis ℂ (mtCommLie A ℂ)
  have hdet_split : ∀ (V U₁ U₂ : Submodule ℂ (Fin (2 * A.g) → ℂ)),
      IsHInv A V → IsHInv A U₁ → IsHInv A U₂ →
      Disjoint U₁ U₂ → U₁ ⊔ U₂ = V →
      (∀ Z ∈ mtCommLie A ℂ, ∀ hZV : ∀ v ∈ V, Z.mulVec v ∈ V,
        LinearMap.det ((Matrix.toLin' Z).restrict hZV) = 0) →
      (∀ Z ∈ mtCommLie A ℂ, ∀ hZ1 : ∀ v ∈ U₁, Z.mulVec v ∈ U₁,
        LinearMap.det ((Matrix.toLin' Z).restrict hZ1) = 0) ∨
      (∀ Z ∈ mtCommLie A ℂ, ∀ hZ2 : ∀ v ∈ U₂, Z.mulVec v ∈ U₂,
        LinearMap.det ((Matrix.toLin' Z).restrict hZ2) = 0) := by
    intro V U₁ U₂ hV hU₁ hU₂ hdisj hsup hVdet
    let polyDet : ∀ (W : Submodule ℂ (Fin (2 * A.g) → ℂ)), IsHInv A W →
        MvPolynomial (Fin m) ℂ := fun W hW =>
      let bW := Module.finBasis ℂ W
      (Matrix.of fun i j => ∑ k : Fin m,
        MvPolynomial.C
          (bW.repr ((Matrix.toLin' (bL k).1).restrict (hW (bL k).1 (bL k).2) (bW j)) i) *
          MvPolynomial.X k).det
    have heval_polyDet : ∀ (W : Submodule ℂ (Fin (2 * A.g) → ℂ)) (hW : IsHInv A W)
        (c : Fin m → ℂ),
        MvPolynomial.eval c (polyDet W hW) =
          LinearMap.det ((Matrix.toLin' (∑ k, c k • bL k).1).restrict
            (hW _ (∑ k, c k • bL k).2)) := by
      intro W hW c
      let bW := Module.finBasis ℂ W
      rw [← LinearMap.det_toMatrix bW]
      refine (RingHom.map_det (MvPolynomial.eval c : MvPolynomial (Fin m) ℂ →+* ℂ) _).trans ?_
      congr 1; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        LinearMap.toMatrix_apply, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hlin : ((Matrix.toLin' (∑ k, c k • bL k).1).restrict
          (hW _ (∑ k, c k • bL k).2)) (bW j) =
          ∑ k, c k • ((Matrix.toLin' (bL k).1).restrict (hW _ (bL k).2)) (bW j) := by
        apply Subtype.ext; ext p
        change ((∑ k, c k • bL k).1.mulVec (bW j).1) p =
          (∑ k, c k • ((Matrix.toLin' (bL k).1).restrict (hW _ (bL k).2)) (bW j)).1 p
        rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, Matrix.sum_mulVec]
        simp only [SetLike.val_smul, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply]
        exact Finset.sum_congr rfl fun k _ => rfl
      rw [hlin, map_sum]
      simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    -- Show det(Z|_V) = det(Z|_{U₁}) * det(Z|_{U₂}) via block-diagonal basis of U₁ ⊕ U₂ ≅ V!
    have hmul_det : ∀ (Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) (hZ : Z ∈ mtCommLie A ℂ),
        LinearMap.det ((Matrix.toLin' Z).restrict (hU₁ Z hZ)) *
        LinearMap.det ((Matrix.toLin' Z).restrict (hU₂ Z hZ)) =
        LinearMap.det ((Matrix.toLin' Z).restrict (hV Z hZ)) := by
      intro Z hZ
      let d₁ := Module.finrank ℂ U₁
      let d₂ := Module.finrank ℂ U₂
      let b₁ : Module.Basis (Fin d₁) ℂ U₁ := Module.finBasis ℂ U₁
      let b₂ : Module.Basis (Fin d₂) ℂ U₂ := Module.finBasis ℂ U₂
      have hu1V : U₁ ≤ V := hsup ▸ le_sup_left
      have hu2V : U₂ ≤ V := hsup ▸ le_sup_right
      let v : Fin d₁ ⊕ Fin d₂ → V :=
        Sum.elim (fun i => ⟨(b₁ i).1, hu1V (b₁ i).2⟩) (fun j => ⟨(b₂ j).1, hu2V (b₂ j).2⟩)
      have hv_li : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fintype.sum_sum_type] at hg
        have hval := congrArg Subtype.val hg
        simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, v,
          Sum.elim_inl, Sum.elim_inr, Submodule.coe_zero] at hval
        have hs1 : ∑ i, g (Sum.inl i) • (b₁ i).1 ∈ U₁ :=
          U₁.sum_mem fun i _ => U₁.smul_mem _ (b₁ i).2
        have hs2 : -(∑ i, g (Sum.inl i) • (b₁ i).1) ∈ U₂ := by
          rw [neg_eq_of_add_eq_zero_right hval]
          exact U₂.sum_mem fun j _ => U₂.smul_mem _ (b₂ j).2
        have h10 : ∑ i, g (Sum.inl i) • b₁ i = 0 := Subtype.ext (by
          have h1mem : ∑ i, g (Sum.inl i) • (b₁ i).1 ∈ U₁ :=
            U₁.sum_mem fun i _ => U₁.smul_mem _ (b₁ i).2
          have hneg0 := Submodule.disjoint_def.mp hdisj _ (U₁.neg_mem h1mem) hs2
          rw [AddSubmonoidClass.coe_finsetSum]; exact neg_eq_zero.mp hneg0)
        have h20 : ∑ j, g (Sum.inr j) • b₂ j = 0 := Subtype.ext (by
          have hc1 := congrArg Subtype.val h10; rw [AddSubmonoidClass.coe_finsetSum] at hc1
          rw [AddSubmonoidClass.coe_finsetSum]
          have hc1' : ∑ i, g (Sum.inl i) • (b₁ i).1 = 0 := hc1
          rw [hc1', zero_add] at hval; exact hval)
        rintro (i | j)
        · exact Fintype.linearIndependent_iff.mp b₁.linearIndependent _ h10 i
        · exact Fintype.linearIndependent_iff.mp b₂.linearIndependent _ h20 j
      have hdimV : Fintype.card (Fin d₁ ⊕ Fin d₂) = Module.finrank ℂ V := by
        have hs := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
        rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hs
        simp [d₁, d₂, hs]
      let _ := hdimV
      let bV : Module.Basis (Fin d₁ ⊕ Fin d₂) ℂ V := Module.Basis.mk hv_li (by
        rintro ⟨x, hx⟩ _
        have hx' : x ∈ U₁ ⊔ U₂ := hsup.symm ▸ hx
        rcases Submodule.mem_sup.mp hx' with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        have heqx : (⟨x₁ + x₂, hx⟩ : V) = ∑ i, b₁.repr ⟨x₁, hx₁⟩ i • v (Sum.inl i) +
            ∑ j, b₂.repr ⟨x₂, hx₂⟩ j • v (Sum.inr j) := by
          apply Subtype.ext
          have hc1 : x₁ = ∑ i, b₁.repr ⟨x₁, hx₁⟩ i • (b₁ i).1 := by
            have h := congrArg Subtype.val (b₁.sum_repr ⟨x₁, hx₁⟩).symm
            rwa [AddSubmonoidClass.coe_finsetSum] at h
          have hc2 : x₂ = ∑ j, b₂.repr ⟨x₂, hx₂⟩ j • (b₂ j).1 := by
            have h := congrArg Subtype.val (b₂.sum_repr ⟨x₂, hx₂⟩).symm
            rwa [AddSubmonoidClass.coe_finsetSum] at h
          simp only [Submodule.coe_add, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
            v, Sum.elim_inl, Sum.elim_inr]
          rw [← hc1, ← hc2]
        rw [heqx]
        exact Submodule.add_mem _
          (Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
          (Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)))
      have hbV_eq : ∀ x, bV x = v x := fun x => Module.Basis.mk_apply hv_li _ x
      let M₁ := LinearMap.toMatrix b₁ b₁ ((Matrix.toLin' Z).restrict (hU₁ Z hZ))
      let M₂ := LinearMap.toMatrix b₂ b₂ ((Matrix.toLin' Z).restrict (hU₂ Z hZ))
      have hblk : LinearMap.toMatrix bV bV ((Matrix.toLin' Z).restrict (hV Z hZ)) =
          Matrix.fromBlocks M₁ 0 0 M₂ := by
        ext p q
        have hcol : ∀ q, ((Matrix.toLin' Z).restrict (hV Z hZ)) (bV q) =
            ∑ p, Matrix.fromBlocks M₁ 0 0 M₂ p q • bV p := by
          rintro (j₁ | j₂)
          · rw [Fintype.sum_sum_type]
            simp only [hbV_eq, v, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
              add_zero]
            apply Subtype.ext
            have hs := congrArg Subtype.val
              (b₁.sum_repr (((Matrix.toLin' Z).restrict (hU₁ Z hZ)) (b₁ j₁))).symm
            rw [AddSubmonoidClass.coe_finsetSum] at hs
            rw [AddSubmonoidClass.coe_finsetSum]
            refine hs.trans (Finset.sum_congr rfl fun i₁ _ => ?_)
            simp only [M₁, SetLike.val_smul, LinearMap.toMatrix_apply]
          · rw [Fintype.sum_sum_type]
            simp only [hbV_eq, v, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
              zero_add]
            apply Subtype.ext
            have hs := congrArg Subtype.val
              (b₂.sum_repr (((Matrix.toLin' Z).restrict (hU₂ Z hZ)) (b₂ j₂))).symm
            rw [AddSubmonoidClass.coe_finsetSum] at hs
            rw [AddSubmonoidClass.coe_finsetSum]
            refine hs.trans (Finset.sum_congr rfl fun i₂ _ => ?_)
            simp only [M₂, SetLike.val_smul, LinearMap.toMatrix_apply]
        have := congrArg (fun w => bV.repr w p) (hcol q)
        rw [map_sum] at this
        simpa only [LinearMap.toMatrix_apply, map_smul, bV.repr_self, Finsupp.coe_finsetSum,
          Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using this
      rw [← LinearMap.det_toMatrix b₁, ← LinearMap.det_toMatrix b₂,
        ← LinearMap.det_toMatrix bV, hblk, Matrix.det_fromBlocks_zero₂₁]
    have hprod0 : polyDet U₁ hU₁ * polyDet U₂ hU₂ = 0 := by
      refine mvPoly_eq_zero_of_eval_rat_zero m _ fun q => ?_
      rw [map_mul, heval_polyDet, heval_polyDet, hmul_det _ (∑ k, (q k : ℂ) • bL k).2]
      exact hVdet _ (∑ k, (q k : ℂ) • bL k).2 _
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · left; intro Z hZ _
      let z : mtCommLie A ℂ := ⟨Z, hZ⟩
      have hsum : (∑ k, bL.repr z k • bL k).1 = Z := congrArg Subtype.val (bL.sum_repr z)
      have hev := heval_polyDet U₁ hU₁ (fun k => bL.repr z k)
      rw [h1, map_zero] at hev
      have hre : (Matrix.toLin' (∑ k, bL.repr z k • bL k).1).restrict
          (hU₁ _ (∑ k, bL.repr z k • bL k).2) = (Matrix.toLin' Z).restrict ‹_› := by
        ext ⟨w, _⟩ i; change ((∑ k, bL.repr z k • bL k).1.mulVec w) i = (Z.mulVec w) i; rw [hsum]
      rw [← hre]; exact hev.symm
    · right; intro Z hZ _
      let z : mtCommLie A ℂ := ⟨Z, hZ⟩
      have hsum : (∑ k, bL.repr z k • bL k).1 = Z := congrArg Subtype.val (bL.sum_repr z)
      have hev := heval_polyDet U₂ hU₂ (fun k => bL.repr z k)
      rw [h2, map_zero] at hev
      have hre : (Matrix.toLin' (∑ k, bL.repr z k • bL k).1).restrict
          (hU₂ _ (∑ k, bL.repr z k • bL k).2) = (Matrix.toLin' Z).restrict ‹_› := by
        ext ⟨w, _⟩ i; change ((∑ k, bL.repr z k • bL k).1.mulVec w) i = (Z.mulVec w) i; rw [hsum]
      rw [← hre]; exact hev.symm
  have hind : ∀ (d : ℕ) (V : Submodule ℂ (Fin (2 * A.g) → ℂ)),
      Module.finrank ℂ V = d → 0 < d → IsHInv A V →
      (∀ Z ∈ mtCommLie A ℂ, ∀ hZV : ∀ v ∈ V, Z.mulVec v ∈ V,
        LinearMap.det ((Matrix.toLin' Z).restrict hZV) = 0) →
      ∃ W ≤ V, IsHIrred A W ∧
        ∀ Z ∈ mtCommLie A ℂ, ∀ hZW : ∀ w ∈ W, Z.mulVec w ∈ W,
          LinearMap.det ((Matrix.toLin' Z).restrict hZW) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro V hd hdpos hV hVdet
      have hVne : V ≠ ⊥ := fun hb => by rw [hb, finrank_bot] at hd; omega
      by_cases hirr : IsHIrred A V
      · exact ⟨V, le_rfl, hirr, hVdet⟩
      · have hex : ∃ U : Submodule ℂ (Fin (2 * A.g) → ℂ),
            U ≤ V ∧ IsHInv A U ∧ U ≠ ⊥ ∧ U ≠ V := by
          unfold IsHIrred at hirr
          push Not at hirr
          exact hirr hVne hV
        rcases hex with ⟨U, hUV, hU, hUne, hUneV⟩
        rcases orthSub_split A hg hUV hV hU with ⟨hUo, hdisj, hsup⟩
        have hdim_sum : Module.finrank ℂ U + Module.finrank ℂ (orthSub A V U) = d := by
          have hs := Submodule.finrank_sup_add_finrank_inf_eq U (orthSub A V U)
          rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, hd] at hs; exact hs.symm
        have hUpos : 0 < Module.finrank ℂ U :=
          (by have := Submodule.nontrivial_iff_ne_bot.mpr hUne; exact Module.finrank_pos)
        have hUlt : Module.finrank ℂ U < d := by
          rw [← hd]; exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hUV hUneV)
        have hUopos : 0 < Module.finrank ℂ (orthSub A V U) := by omega
        rcases hdet_split V U (orthSub A V U) hV hU hUo hdisj hsup hVdet with h1 | h2
        · rcases ih _ hUlt U rfl hUpos hU h1 with ⟨W, hWU, hWirr, hWdet⟩
          exact ⟨W, hWU.trans hUV, hWirr, hWdet⟩
        · rcases ih _ (by omega) (orthSub A V U) rfl hUopos hUo h2 with ⟨W, hWU, hWirr, hWdet⟩
          exact ⟨W, hWU.trans (fun _ h => h.1), hWirr, hWdet⟩
  have htop_det : ∀ Z ∈ mtCommLie A ℂ, ∀ hZT : ∀ v ∈ (⊤ : Submodule ℂ (Fin (2 * A.g) → ℂ)),
      Z.mulVec v ∈ ⊤, LinearMap.det ((Matrix.toLin' Z).restrict hZT) = 0 := by
    intro Z hZ hZT
    let e : (⊤ : Submodule ℂ (Fin (2 * A.g) → ℂ)) ≃ₗ[ℂ] (Fin (2 * A.g) → ℂ) :=
      Submodule.topEquiv
    let b := (Pi.basisFun ℂ (Fin (2 * A.g))).map e.symm
    rw [← LinearMap.det_toMatrix b]
    have hmat : LinearMap.toMatrix b b ((Matrix.toLin' Z).restrict hZT) = Z := by
      ext i j
      simp only [LinearMap.toMatrix_apply, b, e, Module.Basis.map_apply,
        Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
        Pi.basisFun_apply, Pi.basisFun_repr]
      change (Z.mulVec (Pi.single j (1 : ℂ))) i = Z i j
      rw [Matrix.mulVec_single_one]; rfl
    rw [hmat]; exact hdet Z hZ
  have hdim_top : Module.finrank ℂ (⊤ : Submodule ℂ (Fin (2 * A.g) → ℂ)) = 2 * A.g := by
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
  rcases hind (2 * A.g) ⊤ hdim_top (by omega) (fun _ _ _ _ => Submodule.mem_top) htop_det
    with ⟨W, _, hWirr, hWdet⟩
  exact ⟨W, hWirr, hWdet⟩

/-! ### Link 4: Simple ideal decomposition of Killing Lie algebras and `adjBC` stability -/

lemma simple_ideals_decomp {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L] :
    ∃ (q : ℕ) (I : Fin q → LieIdeal K L),
      (∀ j, IsAtom (I j)) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → I j₁ ⊓ I j₂ = ⊥) ∧
      (∀ x : L, ∃ y : Fin q → L, (∀ j, y j ∈ I j) ∧ x = ∑ j, y j) ∧
      (∀ y : Fin q → L, (∀ j, y j ∈ I j) → ∑ j, y j = 0 → ∀ j, y j = 0) := by
  have hind : ∀ (d : ℕ) (J : LieIdeal K L), Module.finrank K J = d →
      ∃ (q : ℕ) (I : Fin q → LieIdeal K L),
        (∀ j, I j ≤ J) ∧ (∀ j, IsAtom (I j)) ∧
        (∀ x ∈ J, ∃ y : Fin q → L, (∀ j, y j ∈ I j) ∧ x = ∑ j, y j) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro J hd
      by_cases hd0 : d = 0
      · subst hd0
        have hbot : J = ⊥ := by
          have h0 : Module.finrank K J.toSubmodule = 0 := hd
          exact LieSubmodule.toSubmodule_injective (Submodule.finrank_eq_zero.mp h0)
        refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
          fun x hx => ⟨Fin.elim0, fun j => Fin.elim0 j, by rw [hbot] at hx; simpa using hx⟩⟩
      have hJne : J ≠ ⊥ := fun hb => by
        rw [hb] at hd
        have : Module.finrank K (⊥ : Submodule K L) = d := hd
        rw [finrank_bot] at this; omega
      by_cases hatom : IsAtom J
      · refine ⟨1, fun _ => J, fun _ => le_rfl, fun _ => hatom,
          fun x hx => ⟨fun _ => x, fun _ => hx, by simp⟩⟩
      · have hex : ∃ J₁ : LieIdeal K L, J₁ < J ∧ J₁ ≠ ⊥ := by
          rw [isAtom_iff_le_of_ge] at hatom
          push Not at hatom
          rcases hatom hJne with ⟨J₁, hJ₁ne, hJ₁le, hne⟩
          exact ⟨J₁, lt_of_le_of_ne hJ₁le (fun h => hne (h ▸ le_rfl)), hJ₁ne⟩
        rcases hex with ⟨J₁, hJ₁lt, hJ₁ne⟩
        let J₁c := LieIdeal.killingCompl K L J₁
        have hcpl : IsCompl J₁ J₁c := LieIdeal.isCompl_killingCompl J₁
        let J₂ : LieIdeal K L := J ⊓ J₁c
        have hsup : J₁ ⊔ J₂ = J := by
          apply le_antisymm (sup_le hJ₁lt.le inf_le_left)
          intro x hx
          have htop : x ∈ J₁.toSubmodule ⊔ J₁c.toSubmodule := by
            rw [← LieSubmodule.sup_toSubmodule, hcpl.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp htop with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
          have hx₂J : x₂ ∈ J := by
            have : x₁ + x₂ - x₁ ∈ J := J.sub_mem hx (hJ₁lt.le hx₁)
            simpa using this
          exact Submodule.mem_sup.mpr ⟨x₁, hx₁, x₂, ⟨hx₂J, hx₂⟩, rfl⟩
        have hdisj : J₁ ⊓ J₂ = ⊥ := by
          rw [eq_bot_iff]; intro x ⟨hx₁, _, hx₁c⟩
          have : x ∈ J₁ ⊓ J₁c := ⟨hx₁, hx₁c⟩
          rwa [hcpl.inf_eq_bot] at this
        have hlt1 : Module.finrank K J₁ < d := by
          rw [← hd]
          exact Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne hJ₁lt.le fun h => hJ₁lt.ne (LieSubmodule.toSubmodule_injective h))
        have hlt2 : Module.finrank K J₂ < d := by
          have hs := Submodule.finrank_sup_add_finrank_inf_eq J₁.toSubmodule J₂.toSubmodule
          have hsp : J₁.toSubmodule ⊔ J₂.toSubmodule = J.toSubmodule :=
            congrArg LieSubmodule.toSubmodule hsup
          have hin : J₁.toSubmodule ⊓ J₂.toSubmodule = ⊥ :=
            congrArg LieSubmodule.toSubmodule hdisj
          rw [hsp, hin, finrank_bot, add_zero] at hs
          have h1pos : 0 < Module.finrank K J₁.toSubmodule := by
            have : Nontrivial J₁.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr fun h =>
              hJ₁ne (LieSubmodule.toSubmodule_injective h)
            exact Module.finrank_pos
          change Module.finrank K J₂.toSubmodule < d
          change Module.finrank K J.toSubmodule = d at hd
          omega
        rcases ih _ hlt1 J₁ rfl with ⟨q₁, I₁, hI₁le, hI₁at, hI₁sum⟩
        rcases ih _ hlt2 J₂ rfl with ⟨q₂, I₂, hI₂le, hI₂at, hI₂sum⟩
        refine ⟨q₁ + q₂, Fin.append I₁ I₂,
          fun j => Fin.addCases (motive := fun j => Fin.append I₁ I₂ j ≤ J)
            (fun i => by rw [Fin.append_left]; exact (hI₁le i).trans hJ₁lt.le)
            (fun i => by rw [Fin.append_right]; exact (hI₂le i).trans inf_le_left) j,
          fun j => Fin.addCases (motive := fun j => IsAtom (Fin.append I₁ I₂ j))
            (fun i => by rw [Fin.append_left]; exact hI₁at i)
            (fun i => by rw [Fin.append_right]; exact hI₂at i) j,
          fun x hx => ?_⟩
        have hx' : x ∈ J₁.toSubmodule ⊔ J₂.toSubmodule := by
          rw [← LieSubmodule.sup_toSubmodule, hsup]; exact hx
        rcases Submodule.mem_sup.mp hx' with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rcases hI₁sum x₁ hx₁ with ⟨y₁, hy₁, rfl⟩
        rcases hI₂sum x₂ hx₂ with ⟨y₂, hy₂, rfl⟩
        refine ⟨Fin.append y₁ y₂,
          fun j => Fin.addCases (motive := fun j => Fin.append y₁ y₂ j ∈ Fin.append I₁ I₂ j)
            (fun i => by rw [Fin.append_left, Fin.append_left]; exact hy₁ i)
            (fun i => by rw [Fin.append_right, Fin.append_right]; exact hy₂ i) j,
          by rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩
  rcases hind (Module.finrank K (⊤ : LieIdeal K L)) ⊤ rfl with ⟨q, I, _, hIat, hIsum⟩
  classical
  let S : Finset (LieIdeal K L) := Finset.univ.image I
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let I' : Fin S.card → LieIdeal K L := fun k => (eS k).1
  have hI'at : ∀ k, IsAtom (I' k) := by
    intro k
    rcases Finset.mem_image.mp (eS k).2 with ⟨j, _, hj⟩
    rw [show I' k = I j from hj.symm]; exact hIat j
  have hI'disj : ∀ k₁ k₂, k₁ ≠ k₂ → I' k₁ ⊓ I' k₂ = ⊥ := by
    intro k₁ k₂ hne
    have hneI : I' k₁ ≠ I' k₂ := fun h => hne (eS.injective (Subtype.ext h))
    by_contra hnb
    have hle1 : I' k₁ ⊓ I' k₂ = I' k₁ :=
      ((hI'at k₁).le_iff.mp inf_le_left).resolve_left hnb
    have hle2 : I' k₁ ⊓ I' k₂ = I' k₂ :=
      ((hI'at k₂).le_iff.mp inf_le_right).resolve_left hnb
    exact hneI (hle1.symm.trans hle2)
  have hI'comm : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ a ∈ I' k₁, ∀ b ∈ I' k₂, ⁅a, b⁆ = 0 := by
    intro k₁ k₂ hne a ha b hb
    have hmem : ⁅a, b⁆ ∈ I' k₁ ⊓ I' k₂ :=
      ⟨by rw [← lie_skew]; exact (I' k₁).neg_mem ((I' k₁).lie_mem ha), (I' k₂).lie_mem hb⟩
    rw [hI'disj k₁ k₂ hne] at hmem; exact hmem
  have hI'cent : ∀ k, ∀ a ∈ I' k, (∀ b ∈ I' k, ⁅b, a⁆ = 0) → a = 0 := by
    intro k a ha hcent
    have hmemL : a ∈ LieAlgebra.center K L := by
      rw [LieModule.mem_maxTrivSubmodule]; intro x
      rcases hIsum x (LieSubmodule.mem_top x) with ⟨y, hy, rfl⟩
      rw [sum_lie]; refine Finset.sum_eq_zero fun j _ => ?_
      let kj : Fin S.card := eS.symm ⟨I j, Finset.mem_image_of_mem I (Finset.mem_univ j)⟩
      have hkj : y j ∈ I' kj := by
        have heq : I' kj = I j := congrArg Subtype.val (eS.apply_symm_apply _)
        rw [heq]; exact hy j
      by_cases hjk : kj = k
      · rw [hjk] at hkj; exact hcent (y j) hkj
      · have hm : ⁅y j, a⁆ ∈ I' kj ⊓ I' k :=
          ⟨by rw [← lie_skew]; exact (I' kj).neg_mem ((I' kj).lie_mem hkj), (I' k).lie_mem ha⟩
        rw [hI'disj kj k hjk] at hm; exact hm
    have hkc : a ∈ (LieIdeal.killingCompl K L ⊤ : Submodule K L) := by
      rw [LieIdeal.coe_killingCompl_top, LinearMap.mem_ker]
      ext w
      have had0 : LieModule.toEnd K L L a = 0 := by
        ext u; have hu : ⁅u, a⁆ = 0 := hmemL u
        change ⁅a, u⁆ = 0; rw [← lie_skew, hu, neg_zero]
      change LinearMap.trace K L ((LieModule.toEnd K L L a) * (LieModule.toEnd K L L w)) = 0
      rw [had0, zero_mul, map_zero]
    rw [LieAlgebra.IsKilling.killingCompl_top_eq_bot] at hkc; exact hkc
  refine ⟨S.card, I', hI'at, hI'disj, ?_, ?_⟩
  · intro x
    rcases hIsum x (LieSubmodule.mem_top x) with ⟨y, hy, rfl⟩
    let idx : Fin q → Fin S.card := fun j =>
      eS.symm ⟨I j, Finset.mem_image_of_mem I (Finset.mem_univ j)⟩
    refine ⟨fun k => ∑ j ∈ Finset.univ.filter (fun j => idx j = k), y j, ?_, ?_⟩
    · intro k
      refine (I' k).sum_mem fun j hj => ?_
      have hk : idx j = k := (Finset.mem_filter.mp hj).2
      have hIj : I j = I' k := by
        have := congrArg (fun t => (eS t).1) hk
        simpa [idx, I'] using this
      rw [← hIj]; exact hy j
    · symm; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) y
  · intro y hy hsum k
    apply hI'cent k (y k) (hy k)
    intro b hb
    have h0 : ⁅b, ∑ j, y j⁆ = 0 := by rw [hsum, lie_zero]
    rw [lie_sum, Finset.sum_eq_single k] at h0
    · exact h0
    · intro j _ hjk; exact hI'comm k j hjk.symm b hb (y j) (hy j)
    · intro hk; exact absurd (Finset.mem_univ k) hk

lemma atom_ideal_eq_comm {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    {I : LieIdeal K L} (hI : IsAtom I) :
    (I : Submodule K L) ≤ Submodule.span K {z : L | ∃ a ∈ I, ∃ b ∈ I, ⁅a, b⁆ = z} := by
  let J : LieIdeal K L :=
    { toSubmodule := Submodule.span K {z : L | ∃ a ∈ I, ∃ b ∈ I, ⁅a, b⁆ = z}
      lie_mem := by
        intro x y hy
        refine Submodule.span_induction (p := fun y _ => ⁅x, y⁆ ∈ Submodule.span K _) ?_
          (by simp)
          (fun _ _ _ _ ha hb => by rw [lie_add]; exact Submodule.add_mem _ ha hb)
          (fun c _ _ ha => by rw [lie_smul]; exact Submodule.smul_mem _ c ha) hy
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have hjac : ⁅x, ⁅a, b⁆⁆ = ⁅⁅x, a⁆, b⁆ + ⁅a, ⁅x, b⁆⁆ := by
          rw [leibniz_lie]
        rw [hjac]
        exact Submodule.add_mem _
          (Submodule.subset_span ⟨⁅x, a⁆, I.lie_mem ha, b, hb, rfl⟩)
          (Submodule.subset_span ⟨a, ha, ⁅x, b⁆, I.lie_mem hb, rfl⟩) }
  have hJI : J ≤ I := by
    change J.toSubmodule ≤ I.toSubmodule
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, _, hb, rfl⟩; exact I.lie_mem hb
  have hJne : J ≠ ⊥ := by
    intro hbot
    have : IsLieAbelian I := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (by
      have : ⁅a, b⁆ ∈ J := Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
      rw [hbot] at this; exact this)⟩
    exact hI.1 (LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian I)
  have heq : J = I := (hI.le_iff.mp hJI).resolve_left hJne
  intro x hx; have hxJ : x ∈ J := heq.symm ▸ hx; exact hxJ

lemma atom_ideal_adjBC_closed (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {I : LieIdeal ℂ (mtCommLie A ℂ)} (hI : IsAtom I)
    {Z : mtCommLie A ℂ} (hZ : Z ∈ I) :
    (⟨adjBC A Z.1, adjBC_closed_mtCommLie A hg Z.2⟩ : mtCommLie A ℂ) ∈ I := by
  let L := mtCommLie A ℂ
  have : LieAlgebra.IsKilling ℂ L := isKilling_mtCommLie A hg ℂ
  let θ : L → L := fun W => ⟨-adjBC A W.1, L.neg_mem (adjBC_closed_mtCommLie A hg W.2)⟩
  have hθ_invol : ∀ W, θ (θ W) = W := by
    intro W; apply Subtype.ext
    change -adjBC A (-adjBC A W.1) = W.1
    have hsm : adjBC A (-adjBC A W.1) = -adjBC A (adjBC A W.1) := by
      simpa using adjBC_smul A (-1) (adjBC A W.1)
    rw [hsm, neg_neg]
    unfold adjBC
    have hinvH : (polarBCInv A).conjTranspose = polarBCInv A := by
      have h := congrArg Matrix.conjTranspose (polarBC_mul_inv A)
      rw [Matrix.conjTranspose_mul, polarBC_hermitian, Matrix.conjTranspose_one] at h
      have h2 := congrArg (· * polarBCInv A) h
      rw [mul_assoc, polarBC_mul_inv, mul_one, one_mul] at h2; exact h2
    calc polarBCInv A * (polarBCInv A * W.1.conjTranspose * polarBC A).conjTranspose * polarBC A
        = (polarBCInv A * polarBC A) * W.1 * (polarBCInv A * polarBC A) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            polarBC_hermitian, hinvH, mul_assoc]
      _ = W.1 := by rw [polarBCInv_mul, one_mul, mul_one]
  have hθ_lie : ∀ U V : L, θ ⁅U, V⁆ = ⁅θ U, θ V⁆ := by
    intro U V; apply Subtype.ext
    change -adjBC A (U.1 * V.1 - V.1 * U.1) =
      (-adjBC A U.1) * (-adjBC A V.1) - (-adjBC A V.1) * (-adjBC A U.1)
    rw [show U.1 * V.1 - V.1 * U.1 = U.1 * V.1 + (-1 : ℂ) • (V.1 * U.1) by
      simp [sub_eq_add_neg], adjBC_add, adjBC_smul, adjBC_mul, adjBC_mul]
    simp [sub_eq_add_neg]
  let θI : LieIdeal ℂ L :=
    { carrier := {W | θ W ∈ I}
      zero_mem' := by
        have h0 : θ 0 = 0 := Subtype.ext (by change -adjBC A 0 = 0; simp [adjBC])
        change θ 0 ∈ I; rw [h0]; exact I.zero_mem
      add_mem' := fun {a b} ha hb => by
        have h0 : θ (a + b) = θ a + θ b := Subtype.ext (by
          change -adjBC A (a.1 + b.1) = -adjBC A a.1 + -adjBC A b.1
          rw [adjBC_add, neg_add])
        change θ (a + b) ∈ I; rw [h0]; exact I.add_mem ha hb
      smul_mem' := fun c {a} ha => by
        have h0 : θ (c • a) = star c • θ a := Subtype.ext (by
          change -adjBC A (c • a.1) = star c • (-adjBC A a.1)
          rw [adjBC_smul, smul_neg])
        change θ (c • a) ∈ I; rw [h0]; exact I.smul_mem _ ha
      lie_mem := fun {x y} hy => by
        change θ ⁅x, y⁆ ∈ I; rw [hθ_lie]; exact I.lie_mem hy }
  have hIJ : I ⊓ θI ≠ ⊥ := by
    intro hbot
    rcases Submodule.exists_mem_ne_zero_of_ne_bot
      (show I.toSubmodule ≠ ⊥ from fun h => hI.1 (LieSubmodule.toSubmodule_injective h))
      with ⟨W, hWI, hWne⟩
    have hθW : θ W ∈ θI := by change θ (θ W) ∈ I; rw [hθ_invol]; exact hWI
    have hcomm : ∀ V ∈ I, ⁅V, θ W⁆ = 0 := fun V hVI => by
      have hm : ⁅V, θ W⁆ ∈ I ⊓ θI :=
        ⟨by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hVI), θI.lie_mem hθW⟩
      rw [hbot] at hm; exact hm
    have htr0 : ∀ X ∈ Submodule.span ℂ {z : L | ∃ a ∈ I, ∃ b ∈ I, ⁅a, b⁆ = z},
        (X.1 * adjBC A W.1).trace = 0 := fun X hX =>
      Submodule.span_induction (p := fun X _ => (X.1 * adjBC A W.1).trace = 0)
        (by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          have hbW : b.1 * adjBC A W.1 = adjBC A W.1 * b.1 := by
            have := congrArg Subtype.val (hcomm b hb)
            change b.1 * (-adjBC A W.1) - (-adjBC A W.1) * b.1 = 0 at this
            simp only [mul_neg, neg_mul, sub_neg_eq_add] at this
            exact eq_of_sub_eq_zero (by
              have h2 := congrArg Neg.neg this
              simpa [sub_eq_add_neg, add_comm] using h2)
          change ((a.1 * b.1 - b.1 * a.1) * adjBC A W.1).trace = 0
          rw [sub_mul, Matrix.trace_sub, mul_assoc, hbW, ← mul_assoc,
            Matrix.trace_mul_comm (a.1 * adjBC A W.1) b.1, ← mul_assoc, sub_self])
        (by simp)
        (fun u v _ _ ha hb => by
          change ((u.1 + v.1) * adjBC A W.1).trace = 0
          rw [add_mul, Matrix.trace_add, ha, hb, add_zero])
        (fun c u _ ha => by
          change ((c • u.1) * adjBC A W.1).trace = 0
          rw [smul_mul_assoc, Matrix.trace_smul, ha, smul_zero]) hX
    have h0 := htr0 W (atom_ideal_eq_comm hI hWI)
    have hpos := trace_mul_adjBC_re_pos A (show W.1 ≠ 0 from fun h => hWne (Subtype.ext h))
    rw [h0] at hpos; simp at hpos
  have heq : I ⊓ θI = I := (hI.le_iff.mp inf_le_left).resolve_left hIJ
  have hmem : Z ∈ θI := (heq ▸ hZ).2
  have hneg : -θ Z ∈ I := I.neg_mem hmem
  convert hneg using 1
  apply Subtype.ext; change adjBC A Z.1 = -(-adjBC A Z.1); simp

/-! ### Link 5: `ℂ^{Aut(ℂ)} = ℚ` and `Aut(ℂ)` transitivity on simple factors of `s_{i₀} ⊗ ℂ` -/

lemma complex_fixed_by_ringAut_eq_rat (z : ℂ) (hz : ∀ τ : ℂ ≃+* ℂ, τ z = z) :
    ∃ q : ℚ, (q : ℂ) = z := by
  by_cases halg : IsAlgebraic ℚ z
  · -- Algebraic case: if z ∉ ℚ, minpoly ℚ z has a distinct conjugate root z' ∈ ℂ;
    -- lift σ : ℚ⟮z⟯ ≃ₐ[ℚ] ℚ⟮z'⟯ to τ : ℂ ≃+* ℂ via transcendence bases of equal cardinality #ℂ!
    by_contra hnot
    push Not at hnot
    let p := minpoly ℚ z
    have hint : IsIntegral ℚ z := halg.isIntegral
    have hirr : Irreducible p := minpoly.irreducible hint
    have hmon : p.Monic := minpoly.monic hint
    have hdeg_ge : 2 ≤ p.natDegree := by
      have hpos : 0 < p.natDegree := minpoly.natDegree_pos hint
      by_contra hlt
      have hd1 : p.natDegree = 1 := by omega
      have hlead : p.coeff 1 = 1 := by
        have hm := minpoly.monic hint
        rwa [Polynomial.Monic.def, Polynomial.leadingCoeff, hd1] at hm
      have hp1 : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one hd1.le
      have hev : Polynomial.aeval z p = 0 := minpoly.aeval ℚ z
      rw [hp1, hlead] at hev
      simp only [map_add, map_one, Polynomial.aeval_X, Polynomial.aeval_C, one_mul] at hev
      exact hnot (-p.coeff 0) (by
        have h1 : z = -(algebraMap ℚ ℂ (p.coeff 0)) := eq_neg_of_add_eq_zero_left hev
        simpa using h1.symm)
    -- p.map (ℚ → ℂ) is separable of degree ≥ 2, so has a root z' ≠ z in ℂ!
    have hex_conj : ∃ z' : ℂ, z' ≠ z ∧ Polynomial.aeval z' p = 0 := by
      let pC := p.map (algebraMap ℚ ℂ)
      have hsep : pC.Separable := hirr.separable.map
      have hroot_z : Polynomial.IsRoot pC z := by
        rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
        exact minpoly.aeval ℚ z
      rcases Polynomial.dvd_iff_isRoot.mpr hroot_z with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 => by
        simp [h0] at hq
        exact hmon.ne_zero (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective
          (by simpa [pC] using hq))
      have hq_deg : 0 < q.natDegree := by
        have hd := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
          Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hq_ne,
          Polynomial.natDegree_X_sub_C] at hd
        omega
      have hq_dne : q.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hq_ne]; exact_mod_cast ne_of_gt hq_deg
      obtain ⟨z', hz'⟩ := IsAlgClosed.exists_root q hq_dne
      have hpz' : Polynomial.aeval z' p = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        change Polynomial.eval z' pC = 0
        rw [hq, Polynomial.eval_mul, show Polynomial.eval z' q = 0 from hz', mul_zero]
      have hne : z' ≠ z := by
        intro heq; subst heq
        have hsq : (Polynomial.X - Polynomial.C z') ^ 2 ∣ pC := by
          rw [sq, hq]
          exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.mpr hz')
        exact Polynomial.not_isUnit_X_sub_C z'
          (hsep.squarefree (Polynomial.X - Polynomial.C z') (by simpa [sq] using hsq))
      exact ⟨z', hne, hpz'⟩
    rcases hex_conj with ⟨z', hz'ne, hpz'⟩
    have hpz'_min : minpoly ℚ z' = p := by
      refine Eq.symm (minpoly.eq_of_irreducible_of_monic hirr hpz' hmon)
    let E₁ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z}
    let E₂ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z'}
    -- Construct σ : E₁ ≃ₐ[ℚ] E₂ sending z ↦ z' directly via AdjoinRoot p!
    let e₁ := IntermediateField.adjoinRootEquivAdjoin ℚ hint
    have hint' : IsIntegral ℚ z' := ⟨p, hmon, by simpa [Polynomial.aeval_def] using hpz'⟩
    let e₂ := IntermediateField.adjoinRootEquivAdjoin ℚ hint'
    let mid : AdjoinRoot (minpoly ℚ z) ≃ₐ[ℚ] AdjoinRoot (minpoly ℚ z') :=
      AlgEquiv.ofAlgHom
        (AdjoinRoot.liftAlgHom (minpoly ℚ z) (Algebra.ofId ℚ _) (AdjoinRoot.root (minpoly ℚ z'))
          (by
            change Polynomial.aeval (AdjoinRoot.root (minpoly ℚ z')) p = 0
            rw [← hpz'_min, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]))
        (AdjoinRoot.liftAlgHom (minpoly ℚ z') (Algebra.ofId ℚ _) (AdjoinRoot.root (minpoly ℚ z))
          (by
            change Polynomial.aeval (AdjoinRoot.root (minpoly ℚ z)) (minpoly ℚ z') = 0
            rw [hpz'_min]; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]))
        (AdjoinRoot.algHom_ext (by simp))
        (AdjoinRoot.algHom_ext (by simp))
    let σ : E₁ ≃ₐ[ℚ] E₂ := e₁.symm.trans (mid.trans e₂)
    have hσz : (σ ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩ : ℂ) = z' := by
      have h1 : e₁ (AdjoinRoot.root (minpoly ℚ z)) =
          ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩ :=
        IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ hint
      have h2 : e₂ (AdjoinRoot.root (minpoly ℚ z')) =
          ⟨z', IntermediateField.mem_adjoin_simple_self ℚ z'⟩ :=
        IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ hint'
      have h1' : e₁.symm ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩ =
          AdjoinRoot.root (minpoly ℚ z) := by rw [← h1, AlgEquiv.symm_apply_apply]
      change (e₂ (mid (e₁.symm _)) : ℂ) = z'
      rw [h1']; simp [mid, h2]
    -- Lift σ : E₁ ≃ₐ[ℚ] E₂ to τ : ℂ ≃+* ℂ via equipotent transcendence bases + IsAlgClosure!
    have : FiniteDimensional ℚ E₁ := IntermediateField.adjoin.finiteDimensional hint
    have : FiniteDimensional ℚ E₂ := IntermediateField.adjoin.finiteDimensional hint'
    have hcard_C : Cardinal.aleph0 < Cardinal.mk ℂ := by
      rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
    have hcard_E1 : Cardinal.mk E₁ ≤ Cardinal.aleph0 := by
      have : Countable E₁ :=
        (Module.Basis.ofVectorSpace ℚ E₁).equivFun.toEquiv.countable_iff.mpr inferInstance
      exact Cardinal.mk_le_aleph0
    have hcard_E2 : Cardinal.mk E₂ ≤ Cardinal.aleph0 := by
      have : Countable E₂ :=
        (Module.Basis.ofVectorSpace ℚ E₂).equivFun.toEquiv.countable_iff.mpr inferInstance
      exact Cardinal.mk_le_aleph0
    rcases exists_isTranscendenceBasis E₁ ℂ with ⟨s₁, hs₁⟩
    rcases exists_isTranscendenceBasis E₂ ℂ with ⟨s₂, hs₂⟩
    have hcs1 : Cardinal.mk s₁ = Cardinal.mk ℂ :=
      (Cardinal.lift_inj.mp (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt
        _ hs₁ hcard_E1 hcard_C)).symm
    have hcs2 : Cardinal.mk s₂ = Cardinal.mk ℂ :=
      (Cardinal.lift_inj.mp (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt
        _ hs₂ hcard_E2 hcard_C)).symm
    rcases Cardinal.eq.mp (hcs1.trans hcs2.symm) with ⟨es⟩
    let : IsAlgClosure (Algebra.adjoin E₁ (Set.range ((↑) : s₁ → ℂ))) ℂ :=
      IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs₁
    let : IsAlgClosure (Algebra.adjoin E₂ (Set.range ((↑) : s₂ → ℂ))) ℂ :=
      IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs₂
    let polyMap : MvPolynomial s₁ E₁ ≃+* MvPolynomial s₂ E₂ :=
      RingEquiv.ofBijective
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ.toRingHom)
          (fun x => MvPolynomial.X (es x)))
        (by
          let inv := MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ.symm.toRingHom)
            (fun y => MvPolynomial.X (es.symm y))
          have hli : inv.comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ.toRingHom)
              (fun x => MvPolynomial.X (es x))) = RingHom.id _ :=
            MvPolynomial.ringHom_ext (fun r => by simp [inv]) (fun x => by simp [inv])
          have hri : (MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ.toRingHom)
              (fun x => MvPolynomial.X (es x))).comp inv = RingHom.id _ :=
            MvPolynomial.ringHom_ext (fun r => by simp [inv]) (fun y => by simp [inv])
          exact ⟨fun a b h => by
              have ha := RingHom.congr_fun hli a; have hb := RingHom.congr_fun hli b
              change inv _ = a at ha; change inv _ = b at hb
              rw [← ha, ← hb, h],
            fun b => ⟨inv b, RingHom.congr_fun hri b⟩⟩)
    let baseEq : Algebra.adjoin E₁ (Set.range ((↑) : s₁ → ℂ)) ≃+*
        Algebra.adjoin E₂ (Set.range ((↑) : s₂ → ℂ)) :=
      hs₁.1.aevalEquiv.symm.toRingEquiv.trans (polyMap.trans hs₂.1.aevalEquiv.toRingEquiv)
    let τ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ baseEq
    have hτz : τ z = z' := by
      let zE : E₁ := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
      let zA : Algebra.adjoin E₁ (Set.range ((↑) : s₁ → ℂ)) := algebraMap E₁ _ zE
      have hcomm := IsAlgClosure.equivOfEquiv_algebraMap (L := ℂ) (M := ℂ) baseEq zA
      have hbase : (baseEq zA : ℂ) = z' := by
        have h1 : hs₁.1.aevalEquiv (MvPolynomial.C zE) = zA := Subtype.ext (by simp [zA])
        have h1' : hs₁.1.aevalEquiv.symm zA = MvPolynomial.C zE := by
          rw [← h1, AlgEquiv.symm_apply_apply]
        have h2 : polyMap (MvPolynomial.C zE) = MvPolynomial.C (σ zE) := by simp [polyMap]
        have h3 : (hs₂.1.aevalEquiv (MvPolynomial.C (σ zE)) : ℂ) = (σ zE : ℂ) := by simp
        change (hs₂.1.aevalEquiv (polyMap (hs₁.1.aevalEquiv.symm zA)) : ℂ) = z'
        rw [h1', h2, h3]; exact hσz
      exact hcomm.trans hbase
    exact hz'ne ((hz τ).symm.trans hτz).symm
  · -- Transcendental case: send z ↦ z + 1 on a transcendence basis containing z!
    exfalso
    have htr : Transcendental ℚ z := halg
    have hsingle : AlgebraicIndepOn ℚ id ({z} : Set ℂ) := by
      rw [AlgebraicIndepOn, algebraicIndependent_iff]
      intro p hp
      let ueq : ({z} : Set ℂ) ≃ PUnit.{1} :=
        { toFun := fun _ => PUnit.unit
          invFun := fun _ => ⟨z, rfl⟩
          left_inv := fun ⟨w, hw⟩ => Subtype.ext (show z = w from (show w = z from hw).symm)
          right_inv := fun _ => rfl }
      let e1 : MvPolynomial ({z} : Set ℂ) ℚ ≃ₐ[ℚ] Polynomial ℚ :=
        (MvPolynomial.renameEquiv ℚ ueq).trans (MvPolynomial.uniqueAlgEquiv ℚ PUnit.{1})
      apply e1.injective; rw [map_zero]
      by_contra hne
      refine htr ⟨e1 p, hne, ?_⟩
      have hev : (Polynomial.aeval z).comp e1.toAlgHom =
          MvPolynomial.aeval (fun x : ({z} : Set ℂ) => id x.1) :=
        MvPolynomial.algHom_ext fun ⟨w, hw⟩ => by
          cases hw; simp [e1]
      exact (AlgHom.congr_fun hev p).trans hp
    rcases exists_isTranscendenceBasis_superset hsingle with ⟨s, hzs, hs⟩
    have hz_in : z ∈ s := hzs rfl
    let f : s → ℂ := fun x => if x.1 = z then z + 1 else x.1
    have hf_ai : AlgebraicIndependent ℚ f := by
      rw [algebraicIndependent_iff]
      intro P hP
      let shift : MvPolynomial s ℚ →ₐ[ℚ] MvPolynomial s ℚ :=
        MvPolynomial.aeval (fun x : s =>
          if x.1 = z then MvPolynomial.X x + 1 else MvPolynomial.X x)
      let unshift : MvPolynomial s ℚ →ₐ[ℚ] MvPolynomial s ℚ :=
        MvPolynomial.aeval (fun x : s =>
          if x.1 = z then MvPolynomial.X x - 1 else MvPolynomial.X x)
      have hcomp : unshift (shift P) = P := by
        have hid : unshift.comp shift = AlgHom.id ℚ _ :=
          MvPolynomial.algHom_ext fun x => by
            by_cases hx : x.1 = z <;> simp [shift, unshift, hx]
        exact AlgHom.congr_fun hid P
      have hev : MvPolynomial.aeval ((↑) : s → ℂ) (shift P) = 0 := by
        have h1 : (MvPolynomial.aeval ((↑) : s → ℂ)).comp shift = MvPolynomial.aeval f :=
          MvPolynomial.algHom_ext fun x => by
            by_cases hx : x.1 = z <;> simp [shift, f, hx]
        rw [← AlgHom.congr_fun h1 P] at hP; exact hP
      have hsp0 := algebraicIndependent_iff.mp hs.1 (shift P) hev
      rw [← hcomp, hsp0, map_zero]
    have hf_tb : IsTranscendenceBasis ℚ f := by
      rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
      refine ⟨hf_ai, ?_⟩
      have hadj_eq : Algebra.adjoin ℚ (Set.range f) =
          Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ)) := by
        apply le_antisymm
        · rw [Algebra.adjoin_le_iff]
          rintro _ ⟨x, rfl⟩
          by_cases hx : x.1 = z
          · simp only [f, hx, ↓reduceIte]
            exact Subalgebra.add_mem _ (Algebra.subset_adjoin ⟨⟨z, hz_in⟩, rfl⟩)
              (Subalgebra.one_mem _)
          · simp only [f, hx, ↓reduceIte]
            exact Algebra.subset_adjoin ⟨x, rfl⟩
        · rw [Algebra.adjoin_le_iff]
          rintro _ ⟨x, rfl⟩
          by_cases hx : x.1 = z
          · have h1 : z + 1 ∈ Algebra.adjoin ℚ (Set.range f) :=
              Algebra.subset_adjoin ⟨⟨z, hz_in⟩, by simp [f]⟩
            have h2 : (z + 1) - 1 ∈ Algebra.adjoin ℚ (Set.range f) :=
              Subalgebra.sub_mem _ h1 (Subalgebra.one_mem _)
            rw [hx]; simpa using h2
          · exact Algebra.subset_adjoin ⟨x, by simp [f, hx]⟩
      rw [hadj_eq]; exact hs.isAlgebraic
    let : IsAlgClosure (Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ))) ℂ :=
      IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
    let : IsAlgClosure (Algebra.adjoin ℚ (Set.range f)) ℂ :=
      IsAlgClosed.isAlgClosure_of_transcendence_basis _ hf_tb
    let baseEq : Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ)) ≃+*
        Algebra.adjoin ℚ (Set.range f) :=
      hs.1.aevalEquiv.symm.toRingEquiv.trans hf_tb.1.aevalEquiv.toRingEquiv
    let τ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ baseEq
    have hτz : τ z = z + 1 := by
      let zA : Algebra.adjoin ℚ (Set.range ((↑) : s → ℂ)) :=
        ⟨z, Algebra.subset_adjoin ⟨⟨z, hz_in⟩, rfl⟩⟩
      have hcomm := IsAlgClosure.equivOfEquiv_algebraMap (L := ℂ) (M := ℂ) baseEq zA
      have hx1 : hs.1.aevalEquiv (MvPolynomial.X ⟨z, hz_in⟩) = zA := by
        apply Subtype.ext; simp [zA]
      have hx1' : hs.1.aevalEquiv.symm zA = MvPolynomial.X ⟨z, hz_in⟩ := by
        rw [← hx1, AlgEquiv.symm_apply_apply]
      have hbase : (baseEq zA : ℂ) = z + 1 := by
        simp [baseEq, hx1', f]
      exact hcomm.trans hbase
    have heq := (hz τ).symm.trans hτz
    exact one_ne_zero (add_eq_left.mp heq.symm)

lemma ringAut_fixes_rat (τ : ℂ ≃+* ℂ) (q : ℚ) : τ (q : ℂ) = (q : ℂ) :=
  map_ratCast τ q

lemma mtCommLie_ringAut (A : AbelianVarietyOverNumberField) (τ : ℂ ≃+* ℂ)
    {Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ} (hZ : Z ∈ mtCommLie A ℂ) :
    Z.map τ.toRingHom ∈ mtCommLie A ℂ := by
  have hsp : Z ∈ (mtCommLie A ℂ).toSubmodule := hZ
  rw [mtCommLie_eq_span_rat A ℂ] at hsp
  refine Submodule.span_induction (p := fun W _ => W.map τ.toRingHom ∈ mtCommLie A ℂ) ?_
    (by
      have : (0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ).map τ.toRingHom = 0 := by ext a b; simp
      rw [this]; exact (mtCommLie A ℂ).zero_mem)
    (fun a b _ _ ha hb => by
      have hm : (a + b).map τ.toRingHom = a.map τ.toRingHom + b.map τ.toRingHom := by
        ext p q; simp
      rw [hm]; exact (mtCommLie A ℂ).add_mem ha hb)
    (fun c a _ ha => by
      have : (c • a).map τ.toRingHom = τ c • a.map τ.toRingHom := by ext p q; simp
      rw [this]; exact (mtCommLie A ℂ).smul_mem _ ha) hsp
  rintro _ ⟨Y, hY, rfl⟩
  have hfix : (Y.map (algebraMap ℚ ℂ)).map τ.toRingHom = Y.map (algebraMap ℚ ℂ) := by
    ext p q; simp
  rw [hfix]; exact mtCommLie_map A (Algebra.ofId ℚ ℂ) hY

noncomputable def idealBaseChange (A : AbelianVarietyOverNumberField)
    (sQ : LieIdeal ℚ (mtCommLie A ℚ)) : LieIdeal ℂ (mtCommLie A ℂ) where
  toSubmodule := Submodule.span ℂ
    {Z : mtCommLie A ℂ | ∃ Y ∈ sQ, Z.1 = Y.1.map (algebraMap ℚ ℂ)}
  lie_mem := by
    intro X Z hZ
    have hXs : X.1 ∈ (mtCommLie A ℂ).toSubmodule := X.2
    rw [mtCommLie_eq_span_rat A ℂ] at hXs
    refine Submodule.span_induction
      (p := fun U _ => ∀ hU : U ∈ mtCommLie A ℂ,
        ⁅(⟨U, hU⟩ : mtCommLie A ℂ), Z⁆ ∈ Submodule.span ℂ _)
      ?_ (fun _ => by
        have : (⟨0, (mtCommLie A ℂ).zero_mem⟩ : mtCommLie A ℂ) = 0 := rfl
        rw [this, zero_lie]; exact Submodule.zero_mem _)
      (fun u v hus hvs hu hv huv => by
        have hu' : u ∈ mtCommLie A ℂ := by
          change u ∈ (mtCommLie A ℂ).toSubmodule; rwa [mtCommLie_eq_span_rat A ℂ]
        have hv' : v ∈ mtCommLie A ℂ := by
          change v ∈ (mtCommLie A ℂ).toSubmodule; rwa [mtCommLie_eq_span_rat A ℂ]
        have : (⟨u + v, huv⟩ : mtCommLie A ℂ) = ⟨u, hu'⟩ + ⟨v, hv'⟩ := rfl
        rw [this, add_lie]; exact Submodule.add_mem _ (hu hu') (hv hv'))
      (fun c u hus hu hcu => by
        have hu' : u ∈ mtCommLie A ℂ := by
          change u ∈ (mtCommLie A ℂ).toSubmodule; rwa [mtCommLie_eq_span_rat A ℂ]
        have : (⟨c • u, hcu⟩ : mtCommLie A ℂ) = c • ⟨u, hu'⟩ := rfl
        rw [this, smul_lie]; exact Submodule.smul_mem _ c (hu hu')) hXs X.2
    rintro _ ⟨X₀, hX₀, rfl⟩ hX₀C
    refine Submodule.span_induction
      (p := fun Z _ => ⁅(⟨X₀.map (algebraMap ℚ ℂ), hX₀C⟩ : mtCommLie A ℂ), Z⁆ ∈
        Submodule.span ℂ _)
      ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [lie_add]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha => by rw [lie_smul]; exact Submodule.smul_mem _ c ha) hZ
    rintro Z ⟨Y₀, hY₀, hZY₀⟩
    refine Submodule.subset_span ⟨⁅⟨X₀, hX₀⟩, Y₀⁆, sQ.lie_mem hY₀, ?_⟩
    change X₀.map (algebraMap ℚ ℂ) * Z.1 - Z.1 * X₀.map (algebraMap ℚ ℂ) =
      (X₀ * Y₀.1 - Y₀.1 * X₀).map (algebraMap ℚ ℂ)
    rw [hZY₀]; ext a b; simp [Matrix.mul_apply]

noncomputable def idealRingAut (A : AbelianVarietyOverNumberField) (τ : ℂ ≃+* ℂ)
    (I : LieIdeal ℂ (mtCommLie A ℂ)) : LieIdeal ℂ (mtCommLie A ℂ) where
  carrier := {Z | ⟨Z.1.map τ.symm.toRingHom, mtCommLie_ringAut A τ.symm Z.2⟩ ∈ I}
  zero_mem' := by
    have h0 : (⟨(0 : mtCommLie A ℂ).1.map τ.symm.toRingHom,
        mtCommLie_ringAut A τ.symm (0 : mtCommLie A ℂ).2⟩ : mtCommLie A ℂ) = 0 := by
      apply Subtype.ext; ext a b; simp
    change (⟨(0 : mtCommLie A ℂ).1.map τ.symm.toRingHom, _⟩ : mtCommLie A ℂ) ∈ I
    rw [h0]; exact I.zero_mem
  add_mem' := fun {a b} ha hb => by
    have h0 : (⟨(a + b).1.map τ.symm.toRingHom,
        mtCommLie_ringAut A τ.symm (a + b).2⟩ : mtCommLie A ℂ) =
        ⟨a.1.map τ.symm.toRingHom, mtCommLie_ringAut A τ.symm a.2⟩ +
        ⟨b.1.map τ.symm.toRingHom, mtCommLie_ringAut A τ.symm b.2⟩ := by
      apply Subtype.ext; ext p q; simp
    change (⟨(a + b).1.map τ.symm.toRingHom, _⟩ : mtCommLie A ℂ) ∈ I
    rw [h0]; exact I.add_mem ha hb
  smul_mem' := fun c {a} ha => by
    have h0 : (⟨(c • a).1.map τ.symm.toRingHom,
        mtCommLie_ringAut A τ.symm (c • a).2⟩ : mtCommLie A ℂ) =
        τ.symm c • ⟨a.1.map τ.symm.toRingHom, mtCommLie_ringAut A τ.symm a.2⟩ := by
      apply Subtype.ext; ext p q; simp
    change (⟨(c • a).1.map τ.symm.toRingHom, _⟩ : mtCommLie A ℂ) ∈ I
    rw [h0]; exact I.smul_mem (τ.symm c) ha
  lie_mem := fun {x y} hy => by
    have h0 : (⟨⁅x, y⁆.1.map τ.symm.toRingHom,
        mtCommLie_ringAut A τ.symm ⁅x, y⁆.2⟩ : mtCommLie A ℂ) =
        ⁅(⟨x.1.map τ.symm.toRingHom, mtCommLie_ringAut A τ.symm x.2⟩ : mtCommLie A ℂ),
         ⟨y.1.map τ.symm.toRingHom, mtCommLie_ringAut A τ.symm y.2⟩⁆ := by
      apply Subtype.ext; ext p q; simp [Ring.lie_def, Matrix.mul_apply]
    change (⟨⁅x, y⁆.1.map τ.symm.toRingHom, _⟩ : mtCommLie A ℂ) ∈ I
    rw [h0]; exact I.lie_mem hy

lemma ringAut_transitive_on_simple_factors (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {sQ : LieIdeal ℚ (mtCommLie A ℚ)} (hsQ : IsAtom sQ)
    {q : ℕ} {hI : Fin q → LieIdeal ℂ (mtCommLie A ℂ)}
    (hhI_at : ∀ j, IsAtom (hI j))
    (hhI_disj : ∀ j₁ j₂, j₁ ≠ j₂ → hI j₁ ⊓ hI j₂ = ⊥)
    {j₀ j₁ : Fin q}
    (hj₀ : hI j₀ ≤ idealBaseChange A sQ) (hj₁ : hI j₁ ≤ idealBaseChange A sQ) :
    ∃ τ : ℂ ≃+* ℂ, idealRingAut A τ (hI j₀) = hI j₁ := by
  classical
  have : LieAlgebra.IsKilling ℚ (mtCommLie A ℚ) := isKilling_mtCommLie A hg ℚ
  have : LieAlgebra.IsKilling ℂ (mtCommLie A ℂ) := isKilling_mtCommLie A hg ℂ
  -- Note idealRingAut A τ preserves idealBaseChange A sQ and preserves IsAtom!
  have haut_le : ∀ τ : ℂ ≃+* ℂ, idealRingAut A τ (hI j₀) ≤ idealBaseChange A sQ := by
    intro τ Z hZ
    have hmem : (⟨Z.1.map τ.symm.toRingHom, mtCommLie_ringAut A τ.symm Z.2⟩ : mtCommLie A ℂ) ∈
        (idealBaseChange A sQ).toSubmodule := hj₀ hZ
    have hmap : ∀ W ∈ (idealBaseChange A sQ).toSubmodule,
        (⟨W.1.map τ.toRingHom, mtCommLie_ringAut A τ W.2⟩ : mtCommLie A ℂ) ∈
          (idealBaseChange A sQ).toSubmodule := fun W hW =>
      Submodule.span_induction
        (p := fun W _ => (⟨W.1.map τ.toRingHom, mtCommLie_ringAut A τ W.2⟩ : mtCommLie A ℂ) ∈ _)
        (fun W hW0 => by
          rcases hW0 with ⟨Y, hY, hWY⟩
          refine Submodule.subset_span ⟨Y, hY, ?_⟩
          change W.1.map τ.toRingHom = Y.1.map (algebraMap ℚ ℂ)
          rw [hWY]; ext a b; simp)
        (by
          have h0 : (⟨(0 : mtCommLie A ℂ).1.map τ.toRingHom,
              mtCommLie_ringAut A τ (0 : mtCommLie A ℂ).2⟩ : mtCommLie A ℂ) = 0 := by
            apply Subtype.ext; ext a b; simp
          rw [h0]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by
          have h0 : (⟨(a + b).1.map τ.toRingHom,
              mtCommLie_ringAut A τ (a + b).2⟩ : mtCommLie A ℂ) =
              ⟨a.1.map τ.toRingHom, mtCommLie_ringAut A τ a.2⟩ +
              ⟨b.1.map τ.toRingHom, mtCommLie_ringAut A τ b.2⟩ := by
            apply Subtype.ext; ext p r; simp
          rw [h0]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by
          have h0 : (⟨(c • a).1.map τ.toRingHom,
              mtCommLie_ringAut A τ (c • a).2⟩ : mtCommLie A ℂ) =
              τ c • ⟨a.1.map τ.toRingHom, mtCommLie_ringAut A τ a.2⟩ := by
            apply Subtype.ext; ext p r; simp
          rw [h0]; exact Submodule.smul_mem _ (τ c) ha) hW
    have hZeq : Z = ⟨(Z.1.map τ.symm.toRingHom).map τ.toRingHom,
        mtCommLie_ringAut A τ (mtCommLie_ringAut A τ.symm Z.2)⟩ := by
      apply Subtype.ext; ext a b; simp
    rw [hZeq]; exact hmap _ hmem
  -- Let U = ⨆ τ, idealRingAut A τ (hI j₀) ≤ idealBaseChange A sQ (a nonzero Aut(ℂ)-stable ideal)!
  let U : LieIdeal ℂ (mtCommLie A ℂ) := ⨆ τ : ℂ ≃+* ℂ, idealRingAut A τ (hI j₀)
  have hU_le : U ≤ idealBaseChange A sQ := iSup_le haut_le
  have hU_ne : U ≠ ⊥ := by
    intro hbot
    have h1 : idealRingAut A (RingEquiv.refl ℂ) (hI j₀) ≤ U :=
      le_iSup (fun τ => idealRingAut A τ (hI j₀)) (RingEquiv.refl ℂ)
    rw [hbot, le_bot_iff] at h1
    apply (hhI_at j₀).1
    rw [eq_bot_iff]; intro Z hZ
    have : Z ∈ idealRingAut A (RingEquiv.refl ℂ) (hI j₀) := by
      have h0 : (⟨Z.1.map (RingEquiv.refl ℂ).symm.toRingHom,
          mtCommLie_ringAut A (RingEquiv.refl ℂ).symm Z.2⟩ : mtCommLie A ℂ) = Z := by
        apply Subtype.ext; ext a b; simp
      change (⟨Z.1.map (RingEquiv.refl ℂ).symm.toRingHom, _⟩ : mtCommLie A ℂ) ∈ hI j₀
      rwa [h0]
    rw [h1] at this; exact this
  have hU_aut : ∀ (σ : ℂ ≃+* ℂ) (Z : mtCommLie A ℂ), Z ∈ U →
      (⟨Z.1.map σ.toRingHom, mtCommLie_ringAut A σ Z.2⟩ : mtCommLie A ℂ) ∈ U := by
    intro σ Z hZ
    have hle : U ≤ idealRingAut A σ.symm U := by
      refine iSup_le fun τ W hW => ?_
      have hmem : (⟨W.1.map σ.toRingHom, mtCommLie_ringAut A σ W.2⟩ : mtCommLie A ℂ) ∈
          idealRingAut A (τ.trans σ) (hI j₀) := by
        have h0 : (⟨(W.1.map σ.toRingHom).map (τ.trans σ).symm.toRingHom,
            mtCommLie_ringAut A (τ.trans σ).symm (mtCommLie_ringAut A σ W.2)⟩ :
            mtCommLie A ℂ) = ⟨W.1.map τ.symm.toRingHom, mtCommLie_ringAut A τ.symm W.2⟩ := by
          apply Subtype.ext; ext a b; simp
        change (⟨(W.1.map σ.toRingHom).map (τ.trans σ).symm.toRingHom, _⟩ : mtCommLie A ℂ) ∈ hI j₀
        rw [h0]; exact hW
      exact le_iSup (fun ρ => idealRingAut A ρ (hI j₀)) (τ.trans σ) hmem
    have hz0 : Z ∈ idealRingAut A σ.symm U := hle hZ
    have h0 : (⟨Z.1.map σ.toRingHom, mtCommLie_ringAut A σ Z.2⟩ : mtCommLie A ℂ) =
        ⟨Z.1.map σ.symm.symm.toRingHom, mtCommLie_ringAut A σ.symm.symm Z.2⟩ := by
      apply Subtype.ext; ext a b; simp
    rw [h0]; exact hz0
  -- Minimal-support Galois descent: U contains a nonzero rational element of sQ!
  let d := Module.finrank ℚ sQ
  let bs : Module.Basis (Fin d) ℚ sQ := Module.finBasis ℚ sQ
  let bsC : Fin d → mtCommLie A ℂ := fun k =>
    ⟨(bs k).1.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) (bs k).1.2⟩
  have hbc_span : ∀ Z ∈ idealBaseChange A sQ, ∃ c : Fin d → ℂ, Z = ∑ k, c k • bsC k := by
    intro Z hZ
    refine Submodule.span_induction
      (p := fun Z _ => ∃ c : Fin d → ℂ, Z = ∑ k, c k • bsC k) ?_
      ⟨0, by simp⟩
      (fun _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ => ⟨c₁ + c₂, by
        rw [hc₁, hc₂, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => (add_smul _ _ _).symm⟩)
      (fun r _ _ ⟨c, hc⟩ => ⟨fun k => r * c k, by
        rw [hc, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => (mul_smul _ _ _).symm⟩) hZ
    rintro Z ⟨Y, hY, hZY⟩
    refine ⟨fun k => algebraMap ℚ ℂ (bs.repr ⟨Y, hY⟩ k), ?_⟩
    apply Subtype.ext; rw [hZY]
    have h1 : Y.1 = ∑ k, bs.repr ⟨Y, hY⟩ k • (bs k).1.1 := by
      have hs1 := congrArg (fun w : sQ => w.1) (bs.sum_repr ⟨Y, hY⟩).symm
      rw [AddSubmonoidClass.coe_finsetSum] at hs1
      have hs2 := congrArg Subtype.val hs1
      rwa [AddSubmonoidClass.coe_finsetSum] at hs2
    change Y.1.map (algebraMap ℚ ℂ) = (∑ k, algebraMap ℚ ℂ (bs.repr ⟨Y, hY⟩ k) • bsC k).1
    rw [h1, AddSubmonoidClass.coe_finsetSum]
    ext a b
    simp only [SetLike.val_smul, bsC, Matrix.map_apply, Matrix.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
  have hex_rat : ∃ Y ∈ sQ, Y ≠ 0 ∧
      (⟨Y.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) Y.2⟩ :
        mtCommLie A ℂ) ∈ U := by
    have hex_supp : ∀ (sz : ℕ) (Z : mtCommLie A ℂ) (c : Fin d → ℂ),
        Z ∈ U → Z ≠ 0 → Z = ∑ k, c k • bsC k →
        (Finset.univ.filter (fun k => c k ≠ 0)).card = sz →
        ∃ Y ∈ sQ, Y ≠ 0 ∧
          (⟨Y.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) Y.2⟩ :
            mtCommLie A ℂ) ∈ U := by
      intro sz
      induction sz using Nat.strong_induction_on with
      | h sz ih =>
        intro Z c hZU hZne hZc hcard
        have hex_k : ∃ k₀ : Fin d, c k₀ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hZne (by rw [hZc]; simp [hall])
        rcases hex_k with ⟨k₀, hk₀⟩
        let c' : Fin d → ℂ := fun k => (c k₀)⁻¹ * c k
        let Z' : mtCommLie A ℂ := (c k₀)⁻¹ • Z
        have hZ'U : Z' ∈ U := U.smul_mem _ hZU
        have hZ'c : Z' = ∑ k, c' k • bsC k := by
          simp only [Z', c', hZc, Finset.smul_sum, mul_smul]
        have hc'k₀ : c' k₀ = 1 := inv_mul_cancel₀ hk₀
        by_cases hall_fix : ∀ (σ : ℂ ≃+* ℂ) (k : Fin d), σ (c' k) = c' k
        · have hrat : ∀ k, ∃ qk : ℚ, (qk : ℂ) = c' k :=
            fun k => complex_fixed_by_ringAut_eq_rat (c' k) (fun σ => hall_fix σ k)
          choose qk hqk using hrat
          let Y : sQ := ∑ k, qk k • bs k
          have hYne : Y.1 ≠ 0 := by
            intro h0
            have hY0 : Y = 0 := Subtype.ext h0
            have hk := congrArg (fun w => bs.repr w k₀) hY0
            have hq0 : qk k₀ = 0 := by
              simpa only [Y, map_sum, map_smul, bs.repr_self, map_zero, Finsupp.coe_finsetSum,
                Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply,
                Finsupp.zero_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hk
            have : (1 : ℂ) = 0 := by rw [← hc'k₀, ← hqk k₀, hq0]; simp
            exact one_ne_zero this
          refine ⟨Y.1, Y.2, hYne, ?_⟩
          have heq : (⟨Y.1.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) Y.1.2⟩ :
              mtCommLie A ℂ) = Z' := by
            rw [hZ'c]; apply Subtype.ext
            have hYv : Y.1.1 = ∑ k, qk k • (bs k).1.1 := by
              have h1 : Y.1 = ∑ k, qk k • (bs k).1 := AddSubmonoidClass.coe_finsetSum _ _
              rw [h1]; exact AddSubmonoidClass.coe_finsetSum _ _
            change Y.1.1.map (algebraMap ℚ ℂ) = (∑ k, c' k • bsC k).1
            rw [hYv, AddSubmonoidClass.coe_finsetSum]; ext a b
            simp only [SetLike.val_smul, bsC, ← hqk, Matrix.map_apply, Matrix.sum_apply, map_sum]
            exact Finset.sum_congr rfl fun k _ => by
              simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]; rfl
          rw [heq]; exact hZ'U
        · push Not at hall_fix
          rcases hall_fix with ⟨σ, k₁, hk₁⟩
          let Z'' : mtCommLie A ℂ :=
            ⟨Z'.1.map σ.toRingHom, mtCommLie_ringAut A σ Z'.2⟩ - Z'
          let c'' : Fin d → ℂ := fun k => σ (c' k) - c' k
          have hZ''U : Z'' ∈ U := U.sub_mem (hU_aut σ Z' hZ'U) hZ'U
          have hZ''c : Z'' = ∑ k, c'' k • bsC k := by
            apply Subtype.ext
            have h1 := congrArg Subtype.val hZ'c
            ext a b
            simp [Z'', c'', h1, bsC, AddSubmonoidClass.coe_finsetSum,
              SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply, sub_mul]
          by_cases hZ''0 : Z'' = 0
          · -- Note bsC is ℂ-linearly independent, so Z'' ≠ 0!
            exfalso
            have hbsC_li : LinearIndependent ℂ bsC := by
              rw [Fintype.linearIndependent_iff]
              intro g hg
              let bR := Module.Basis.ofVectorSpace ℚ ℂ
              have hcomp : ∀ α k, bR.repr (g k) α = 0 := by
                intro α
                have hrel : ∑ k, bR.repr (g k) α • bs k = 0 := by
                  apply Subtype.ext; apply Subtype.ext; ext a b
                  have hab := congrArg (fun w : mtCommLie A ℂ => bR.repr (w.1 a b) α) hg
                  simp only [bsC, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
                    Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
                    ZeroMemClass.coe_zero, Matrix.zero_apply, map_zero, Finsupp.zero_apply,
                    map_sum] at hab
                  have hab' : ∑ k, bR.repr (g k) α * (bs k).1.1 a b = 0 := by
                    simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at hab
                    rw [← hab]; refine Finset.sum_congr rfl fun k _ => ?_
                    have hs : g k * algebraMap ℚ ℂ ((bs k).1.1 a b) = (bs k).1.1 a b • g k := by
                      rw [mul_comm, Algebra.smul_def]
                    rw [hs, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                      mul_comm]
                  have h1 : (∑ k, bR.repr (g k) α • bs k).1.1 =
                      ∑ k, bR.repr (g k) α • (bs k).1.1 := by
                    have ht : (∑ k, bR.repr (g k) α • bs k).1 =
                        ∑ k, bR.repr (g k) α • (bs k).1 := AddSubmonoidClass.coe_finsetSum _ _
                    rw [ht]; exact AddSubmonoidClass.coe_finsetSum _ _
                  change (∑ k, bR.repr (g k) α • bs k).1.1 a b = 0; rw [h1]
                  simpa only [SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
                    using hab'
                exact Fintype.linearIndependent_iff.mp bs.linearIndependent _ hrel
              intro k
              exact bR.repr.injective (by ext α; simp [hcomp α k])
            rw [hZ''c] at hZ''0
            exact hk₁ (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hbsC_li c'' hZ''0 k₁))
          · have hssub : Finset.univ.filter (fun k => c'' k ≠ 0) ⊂
                Finset.univ.filter (fun k => c k ≠ 0) := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩, ?_⟩
                simp [c'', hc'k₀]
              · intro k hk
                have hk' : c'' k ≠ 0 := (Finset.mem_filter.mp hk).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hk' ?_⟩
                simp [c'', c', h0]
            exact ih _ (hcard ▸ Finset.card_lt_card hssub) Z'' c'' hZ''U hZ''0 hZ''c rfl
    rcases Submodule.exists_mem_ne_zero_of_ne_bot
      (show U.toSubmodule ≠ ⊥ from fun h => hU_ne (LieSubmodule.toSubmodule_injective h))
      with ⟨Z₀, hZ₀U, hZ₀ne⟩
    rcases hbc_span Z₀ (hU_le hZ₀U) with ⟨c₀, hc₀⟩
    exact hex_supp _ Z₀ c₀ hZ₀U hZ₀ne hc₀ rfl
  -- Hence UQ = {Y ∈ mtCommLie A ℚ | Y_ℂ ∈ U} is a nonzero ideal ≤ sQ, so sQ ≤ UQ, so U = sQ_ℂ!
  let UQ : LieIdeal ℚ (mtCommLie A ℚ) :=
    { carrier := {Y | (⟨Y.1.map (algebraMap ℚ ℂ),
        mtCommLie_map A (Algebra.ofId ℚ ℂ) Y.2⟩ : mtCommLie A ℂ) ∈ U}
      zero_mem' := by
        have h0 : (⟨(0 : mtCommLie A ℚ).1.map (algebraMap ℚ ℂ),
            mtCommLie_map A (Algebra.ofId ℚ ℂ) (0 : mtCommLie A ℚ).2⟩ : mtCommLie A ℂ) = 0 := by
          apply Subtype.ext; ext a b; simp
        change (⟨(0 : mtCommLie A ℚ).1.map (algebraMap ℚ ℂ), _⟩ : mtCommLie A ℂ) ∈ U
        rw [h0]; exact U.zero_mem
      add_mem' := fun {a b} ha hb => by
        have h0 : (⟨(a + b).1.map (algebraMap ℚ ℂ),
            mtCommLie_map A (Algebra.ofId ℚ ℂ) (a + b).2⟩ : mtCommLie A ℂ) =
            ⟨a.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) a.2⟩ +
            ⟨b.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) b.2⟩ := by
          apply Subtype.ext; ext p r; simp
        change (⟨(a + b).1.map (algebraMap ℚ ℂ), _⟩ : mtCommLie A ℂ) ∈ U
        rw [h0]; exact U.add_mem ha hb
      smul_mem' := fun c {a} ha => by
        have h0 : (⟨(c • a).1.map (algebraMap ℚ ℂ),
            mtCommLie_map A (Algebra.ofId ℚ ℂ) (c • a).2⟩ : mtCommLie A ℂ) =
            algebraMap ℚ ℂ c •
              ⟨a.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) a.2⟩ := by
          apply Subtype.ext; ext p r
          change algebraMap ℚ ℂ (c * a.1 p r) = algebraMap ℚ ℂ c * algebraMap ℚ ℂ (a.1 p r)
          exact map_mul _ _ _
        change (⟨(c • a).1.map (algebraMap ℚ ℂ), _⟩ : mtCommLie A ℂ) ∈ U
        rw [h0]; exact U.smul_mem _ ha
      lie_mem := fun {x y} hy => by
        have h0 : (⟨⁅x, y⁆.1.map (algebraMap ℚ ℂ),
            mtCommLie_map A (Algebra.ofId ℚ ℂ) ⁅x, y⁆.2⟩ : mtCommLie A ℂ) =
            ⁅(⟨x.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) x.2⟩ :
              mtCommLie A ℂ),
             ⟨y.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) y.2⟩⁆ := by
          apply Subtype.ext; ext p r; simp [Ring.lie_def, Matrix.mul_apply]
        change (⟨⁅x, y⁆.1.map (algebraMap ℚ ℂ), _⟩ : mtCommLie A ℂ) ∈ U
        rw [h0]; exact U.lie_mem hy }
  rcases hex_rat with ⟨Y₀, hY₀s, hY₀ne, hY₀U⟩
  have hsinf : sQ ⊓ UQ ≠ ⊥ := fun hbot => hY₀ne (by
    have : Y₀ ∈ sQ ⊓ UQ := ⟨hY₀s, hY₀U⟩; rw [hbot] at this; exact this)
  have hsQ_le : sQ ≤ UQ := by
    have heq : sQ ⊓ UQ = sQ := (hsQ.le_iff.mp inf_le_left).resolve_left hsinf
    rw [← heq]; exact inf_le_right
  have hbc_le_U : idealBaseChange A sQ ≤ U := by
    change (idealBaseChange A sQ).toSubmodule ≤ U.toSubmodule
    refine Submodule.span_le.mpr ?_
    rintro Z ⟨Y, hY, hZY⟩
    have heq : Z = ⟨Y.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) Y.2⟩ :=
      Subtype.ext hZY
    rw [heq]; exact hsQ_le hY
  -- Now hI j₁ ≤ U = ⨆ τ, idealRingAut A τ (hI j₀); if idealRingAut A τ (hI j₀) ≠ hI j₁ for all τ,
  -- then hI j₁ commutes with every idealRingAut A τ (hI j₀), hence with U, hence is abelian!
  have haut_atom : ∀ τ : ℂ ≃+* ℂ, IsAtom (idealRingAut A τ (hI j₀)) := by
    intro τ
    rw [isAtom_iff_le_of_ge]
    refine ⟨?_, fun J hJne hJle => ?_⟩
    · intro hbot
      apply (hhI_at j₀).1
      rw [eq_bot_iff]; intro Z hZ
      have hm : (⟨Z.1.map τ.toRingHom, mtCommLie_ringAut A τ Z.2⟩ : mtCommLie A ℂ) ∈
          idealRingAut A τ (hI j₀) := by
        change (⟨(Z.1.map τ.toRingHom).map τ.symm.toRingHom, _⟩ : mtCommLie A ℂ) ∈ hI j₀
        convert hZ using 1; apply Subtype.ext; ext a b; simp
      rw [hbot] at hm
      have h0 : Z.1.map τ.toRingHom = 0 := congrArg Subtype.val hm
      apply Subtype.ext; ext a b
      exact τ.injective (by simpa using congrFun (congrFun h0 a) b)
    · have hJ'le : idealRingAut A τ.symm J ≤ hI j₀ := by
        intro Z hZ
        have hZ' : (⟨Z.1.map τ.toRingHom, mtCommLie_ringAut A τ Z.2⟩ : mtCommLie A ℂ) ∈ J := by
          have h0 : (⟨Z.1.map τ.toRingHom, mtCommLie_ringAut A τ Z.2⟩ : mtCommLie A ℂ) =
              ⟨Z.1.map τ.symm.symm.toRingHom, mtCommLie_ringAut A τ.symm.symm Z.2⟩ := by
            apply Subtype.ext; ext a b; simp
          rw [h0]; exact hZ
        have hm : (⟨(Z.1.map τ.toRingHom).map τ.symm.toRingHom, _⟩ : mtCommLie A ℂ) ∈ hI j₀ :=
          hJle hZ'
        have h0 : (⟨(Z.1.map τ.toRingHom).map τ.symm.toRingHom,
            mtCommLie_ringAut A τ.symm (mtCommLie_ringAut A τ Z.2)⟩ : mtCommLie A ℂ) = Z := by
          apply Subtype.ext; ext a b; simp
        rwa [h0] at hm
      have hJ'ne : idealRingAut A τ.symm J ≠ ⊥ := by
        intro hb; apply hJne; rw [eq_bot_iff]; intro Z hZ
        have hm : (⟨Z.1.map τ.symm.toRingHom, mtCommLie_ringAut A τ.symm Z.2⟩ :
            mtCommLie A ℂ) ∈ idealRingAut A τ.symm J := by
          have h0 : (⟨(Z.1.map τ.symm.toRingHom).map τ.symm.symm.toRingHom,
              mtCommLie_ringAut A τ.symm.symm (mtCommLie_ringAut A τ.symm Z.2)⟩ :
              mtCommLie A ℂ) = Z := by apply Subtype.ext; ext a b; simp
          change (⟨(Z.1.map τ.symm.toRingHom).map τ.symm.symm.toRingHom, _⟩ :
            mtCommLie A ℂ) ∈ J
          rwa [h0]
        rw [hb] at hm
        have h0 : Z.1.map τ.symm.toRingHom = 0 := congrArg Subtype.val hm
        apply Subtype.ext; ext a b
        exact τ.symm.injective (by simpa using congrFun (congrFun h0 a) b)
      have heq : idealRingAut A τ.symm J = hI j₀ :=
        ((hhI_at j₀).le_iff.mp hJ'le).resolve_left hJ'ne
      intro Z hZ
      have hm : (⟨Z.1.map τ.symm.toRingHom, mtCommLie_ringAut A τ.symm Z.2⟩ :
          mtCommLie A ℂ) ∈ idealRingAut A τ.symm J := by rw [heq]; exact hZ
      have h0 : (⟨(Z.1.map τ.symm.toRingHom).map τ.symm.symm.toRingHom,
          mtCommLie_ringAut A τ.symm.symm (mtCommLie_ringAut A τ.symm Z.2)⟩ :
          mtCommLie A ℂ) = Z := by apply Subtype.ext; ext a b; simp
      change (⟨(Z.1.map τ.symm.toRingHom).map τ.symm.symm.toRingHom, _⟩ : mtCommLie A ℂ) ∈ J at hm
      rwa [h0] at hm
  let _ := hhI_disj
  by_contra hno
  push Not at hno
  have hcomm_U : ∀ a ∈ hI j₁, ∀ b ∈ U, ⁅a, b⁆ = 0 := by
    intro a ha
    have hker : U ≤
        ({ carrier := {b | ⁅a, b⁆ = 0}
           zero_mem' := lie_zero a
           add_mem' := fun {x y} h1 h2 => by change ⁅a, x + y⁆ = 0; rw [lie_add, h1, h2, add_zero]
           smul_mem' := fun c {x} h1 => by change ⁅a, c • x⁆ = 0; rw [lie_smul, h1, smul_zero] } :
          Submodule ℂ (mtCommLie A ℂ)) := by
      change U.toSubmodule ≤ _
      have hsup_sub : U.toSubmodule = ⨆ τ : ℂ ≃+* ℂ, (idealRingAut A τ (hI j₀)).toSubmodule :=
        LieSubmodule.iSup_toSubmodule _
      rw [hsup_sub]
      refine iSup_le fun τ b hb => ?_
      have hinf : hI j₁ ⊓ idealRingAut A τ (hI j₀) = ⊥ := by
        by_contra hnb
        have h1 := ((hhI_at j₁).le_iff.mp inf_le_left).resolve_left hnb
        have h2 := ((haut_atom τ).le_iff.mp inf_le_right).resolve_left hnb
        exact hno τ (h2.symm.trans h1)
      have hm : ⁅a, b⁆ ∈ hI j₁ ⊓ idealRingAut A τ (hI j₀) :=
        ⟨by rw [← lie_skew]; exact (hI j₁).neg_mem ((hI j₁).lie_mem ha),
          (idealRingAut A τ (hI j₀)).lie_mem hb⟩
      rw [hinf] at hm; exact hm
    exact fun b hb => hker hb
  have : IsLieAbelian (hI j₁) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ =>
    Subtype.ext (hcomm_U a ha b (hbc_le_U (hj₁ hb)))⟩
  exact (hhI_at j₁).1 (LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian (hI j₁))

/-! ### Link 6: Hermitian spectral diagonalization, `{0, 1}` Hodge weights, and contradiction -/

/-- Real-eigenvalue spectral basis for a `B_ℂ`-self-adjoint matrix on an invariant subspace. -/
lemma adjBC_self_spectral (A : AbelianVarietyOverNumberField)
    {X : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ} (hX : adjBC A X = X) :
    ∀ (d : ℕ) (V : Submodule ℂ (Fin (2 * A.g) → ℂ)),
      Module.finrank ℂ V = d → (∀ v ∈ V, X.mulVec v ∈ V) →
      ∃ (e : Module.Basis (Fin d) ℂ V) (ev : Fin d → ℝ),
        ∀ i : Fin d, X.mulVec (e i).1 = (ev i : ℂ) • (e i).1 := by
  intro d
  induction d with
  | zero =>
    intro V hV _
    refine ⟨Module.finBasis ℂ V |> fun b => b.reindex (Fintype.equivFinOfCardEq (by simp [hV])),
      Fin.elim0, fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro V hV hXV
    have hdpos : 0 < Module.finrank ℂ V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hdpos
    rcases exists_eigenvector_complex ((Matrix.toLin' X).restrict hXV) with ⟨μ, u, hune, hXu⟩
    have hXu' : X.mulVec u.1 = μ • u.1 := congrArg Subtype.val hXu
    have hu1_ne : u.1 ≠ 0 := fun h => hune (Subtype.ext h)
    have hμ_im : μ.im = 0 := by
      have h1 : innerBC A u.1 (X.mulVec u.1) = μ * innerBC A u.1 u.1 := by
        rw [hXu', innerBC_smul_right]
      have h2 : innerBC A (X.mulVec u.1) u.1 = star μ * innerBC A u.1 u.1 := by
        rw [innerBC_comm_conj, hXu', innerBC_smul_right, star_mul', ← innerBC_comm_conj, mul_comm]
      have h3 : innerBC A (X.mulVec u.1) u.1 = innerBC A u.1 (X.mulVec u.1) := by
        rw [innerBC_adjBC, hX]
      rw [h1, h2] at h3
      have h4 : (star μ - μ) * innerBC A u.1 u.1 = 0 := by rw [sub_mul, h3, sub_self]
      rcases innerBC_self_pos A hu1_ne with ⟨hpos, _⟩
      have hne : innerBC A u.1 u.1 ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
      have h5 : star μ = μ := sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hne)
      have him := congrArg Complex.im h5
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl hμ_im
    let V' : Submodule ℂ (Fin (2 * A.g) → ℂ) := orthSub A V (Submodule.span ℂ {u.1})
    have hV'_inv : ∀ v ∈ V', X.mulVec v ∈ V' := by
      rintro v ⟨hvV, hvo⟩
      refine ⟨hXV v hvV, fun w hw => ?_⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
      rw [innerBC_comm_conj, innerBC_adjBC, hX]
      have h0 : innerBC A (X.mulVec (r • u.1)) v = 0 := by
        rw [Matrix.mulVec_smul, hXu', hμ_eq]
        exact hvo _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      rw [innerBC_comm_conj] at h0; exact h0
    have hdisj : Disjoint (Submodule.span ℂ {u.1}) V' := by
      rw [Submodule.disjoint_def]
      intro w hwu ⟨_, hwo⟩
      by_contra hne
      have h0 := hwo w hwu
      have hp := (innerBC_self_pos A hne).1
      rw [h0] at hp; simp at hp
    have hsup : Submodule.span ℂ {u.1} ⊔ V' = V := by
      apply le_antisymm (sup_le
        ((Submodule.span_singleton_le_iff_mem u.1 V).mpr u.2) fun _ (h : _ ∧ _) => h.1)
      intro v hv
      rcases innerBC_self_pos A hu1_ne with ⟨hpos, _⟩
      have hne : innerBC A u.1 u.1 ≠ 0 := fun h0 => by rw [h0] at hpos; simp at hpos
      let c := innerBC A u.1 v * (innerBC A u.1 u.1)⁻¹
      have hdiff : v - c • u.1 ∈ V' := by
        refine ⟨V.sub_mem hv (V.smul_mem c u.2), fun w hw => ?_⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
        have hu0 : innerBC A u.1 (v - c • u.1) = 0 := by
          rw [sub_eq_add_neg, innerBC_add_right, show -(c • u.1) = (-c) • u.1 by simp,
            innerBC_smul_right]
          simp [c, mul_assoc, inv_mul_cancel₀ hne]
        rw [innerBC_comm_conj, innerBC_smul_right, star_mul', ← innerBC_comm_conj, hu0, mul_zero]
      have hveq : v = c • u.1 + (v - c • u.1) := by abel
      rw [hveq]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.subset_span rfl)) hdiff
    have hdimV' : Module.finrank ℂ V' = d := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {u.1}) V'
      rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu1_ne, hV] at hs
      omega
    rcases ih V' hdimV' hV'_inv with ⟨e', ev', he'⟩
    let vec : Fin (d + 1) → V := Fin.cases u (fun j => ⟨(e' j).1, (e' j).2.1⟩)
    have hli : LinearIndependent ℂ vec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_succ] at hg
      have hval := congrArg Subtype.val hg
      simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, vec,
        Fin.cases_zero, Fin.cases_succ, Submodule.coe_zero] at hval
      have h1 : g 0 • u.1 ∈ Submodule.span ℂ {u.1} :=
        Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have h2 : -(g 0 • u.1) ∈ V' := by
        rw [neg_eq_of_add_eq_zero_right hval]
        exact V'.sum_mem fun j _ => V'.smul_mem _ (e' j).2
      have hg0u : g 0 • u.1 = 0 :=
        neg_eq_zero.mp (Submodule.disjoint_def.mp hdisj _ (Submodule.neg_mem _ h1) h2)
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg0u).resolve_right hu1_ne
      rw [hg0, zero_smul, zero_add] at hval
      have hrest : ∑ j : Fin d, g j.succ • e' j = 0 :=
        Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hval)
      intro i
      exact Fin.cases hg0
        (fun j => Fintype.linearIndependent_iff.mp e'.linearIndependent _ hrest j) i
    let b : Module.Basis (Fin (d + 1)) ℂ V :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV])
    refine ⟨b, Fin.cases μ.re ev', fun i => ?_⟩
    have hbi : b i = vec i := by simp [b]
    rw [hbi]
    exact Fin.cases (by simpa [vec, ← hμ_eq] using hXu') (fun j => he' j) i

/-- Simultaneous real spectral basis for commuting `B_ℂ`-self-adjoint matrices on `V`. -/
lemma simul_adjBC_spectral (A : AbelianVarietyOverNumberField) :
    ∀ (q : ℕ) (x : Fin q → Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ),
      (∀ j, adjBC A (x j) = x j) →
      (∀ j₁ j₂, x j₁ * x j₂ = x j₂ * x j₁) →
      ∀ (V : Submodule ℂ (Fin (2 * A.g) → ℂ)),
        (∀ j, ∀ v ∈ V, (x j).mulVec v ∈ V) →
        ∃ (e : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V)
          (ev : Fin (Module.finrank ℂ V) → Fin q → ℝ),
          ∀ i j, (x j).mulVec (e i).1 = (ev i j : ℂ) • (e i).1 := by
  intro q
  induction q with
  | zero =>
    intro _ _ _ V _
    exact ⟨Module.finBasis ℂ V, fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j⟩
  | succ q ih =>
    intro x hadj hcomm V hinv
    classical
    rcases adjBC_self_spectral A (hadj 0) (Module.finrank ℂ V) V rfl (hinv 0) with ⟨e0, ev0, he0⟩
    -- Partition into distinct eigenspaces of x 0 on V; each is preserved by x 1..x q!
    let S : Finset ℝ := Finset.univ.image ev0
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let eigV : Fin S.card → Submodule ℂ (Fin (2 * A.g) → ℂ) := fun a =>
      { carrier := {v | v ∈ V ∧ (x 0).mulVec v = ((eS a).1 : ℂ) • v}
        zero_mem' := ⟨V.zero_mem, by simp⟩
        add_mem' := fun h1 h2 => ⟨V.add_mem h1.1 h2.1,
          by rw [Matrix.mulVec_add, h1.2, h2.2, smul_add]⟩
        smul_mem' := fun c _ h1 => ⟨V.smul_mem c h1.1,
          by rw [Matrix.mulVec_smul, h1.2, smul_comm]⟩ }
    have heig_inv : ∀ a (j : Fin q), ∀ v ∈ eigV a, (x j.succ).mulVec v ∈ eigV a := by
      intro a j v ⟨hvV, hv0⟩
      refine ⟨hinv j.succ v hvV, ?_⟩
      rw [Matrix.mulVec_mulVec, hcomm 0 j.succ, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_smul]
    have hih := fun a => ih (fun j => x j.succ) (fun j => hadj j.succ)
      (fun j₁ j₂ => hcomm j₁.succ j₂.succ) (eigV a) (heig_inv a)
    choose ea eva heva using hih
    -- Distinct eigenvalues of a B_ℂ-self-adjoint operator are B_ℂ-orthogonal!
    have horth : ∀ a₁ a₂, a₁ ≠ a₂ → ∀ v₁ ∈ eigV a₁, ∀ v₂ ∈ eigV a₂,
        innerBC A v₁ v₂ = 0 := by
      intro a₁ a₂ hne v₁ ⟨_, h1⟩ v₂ ⟨_, h2⟩
      have heq := innerBC_adjBC A (x 0) v₁ v₂
      rw [hadj 0, h1, h2, innerBC_smul_right, innerBC_comm_conj, innerBC_smul_right,
        star_mul', ← innerBC_comm_conj] at heq
      have hcs : star ((eS a₁).1 : ℂ) = ((eS a₁).1 : ℂ) := Complex.conj_ofReal _
      rw [hcs] at heq
      have hsub : (((eS a₁).1 : ℂ) - ((eS a₂).1 : ℂ)) * innerBC A v₁ v₂ = 0 := by
        rw [sub_mul, heq, sub_self]
      have hneC : ((eS a₁).1 : ℂ) - ((eS a₂).1 : ℂ) ≠ 0 := sub_ne_zero.mpr fun h =>
        hne (eS.injective (Subtype.ext (by exact_mod_cast h)))
      exact (mul_eq_zero.mp hsub).resolve_left hneC
    let Idx := Σ a : Fin S.card, Fin (Module.finrank ℂ (eigV a))
    let vec : Idx → V := fun ai => ⟨(ea ai.1 ai.2).1, (ea ai.1 ai.2).2.1⟩
    have hli : LinearIndependent ℂ vec := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hval := congrArg Subtype.val hg
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] at hval
      rw [Fintype.sum_sigma] at hval
      have ha0 : ∀ a, ∑ i, g ⟨a, i⟩ • (ea a i).1 = 0 := by
        intro a
        let ua := ∑ i, g ⟨a, i⟩ • (ea a i).1
        have hua : ua ∈ eigV a := (eigV a).sum_mem fun i _ => (eigV a).smul_mem _ (ea a i).2
        have hself : innerBC A ua ua = 0 := by
          have h0 := congrArg (innerBC A ua) hval
          have hsum : innerBC A ua (∑ b, ∑ i, g ⟨b, i⟩ • (ea b i).1) =
              ∑ b, innerBC A ua (∑ i, g ⟨b, i⟩ • (ea b i).1) := by
            simp [innerBC, Matrix.mulVec_sum, dotProduct_sum]
          have hzero0 : innerBC A ua 0 = 0 := by simp [innerBC]
          rw [hsum, hzero0, Finset.sum_eq_single a] at h0
          · exact h0
          · intro b _ hba
            exact horth a b hba.symm ua hua _
              ((eigV b).sum_mem fun i _ => (eigV b).smul_mem _ (ea b i).2)
          · intro h; exact absurd (Finset.mem_univ a) h
        by_contra hne
        have hp := (innerBC_self_pos A hne).1
        rw [hself] at hp; simp at hp
      rintro ⟨a, i⟩
      exact Fintype.linearIndependent_iff.mp (ea a).linearIndependent
        (fun i => g ⟨a, i⟩) (Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact ha0 a)) i
    have hspan : (⊤ : Submodule ℂ V) ≤ Submodule.span ℂ (Set.range vec) := by
      intro v _
      rw [← e0.sum_repr v]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      let a : Fin S.card := eS.symm ⟨ev0 k, Finset.mem_image_of_mem ev0 (Finset.mem_univ k)⟩
      have hmem : (e0 k).1 ∈ eigV a := ⟨(e0 k).2, by
        have : (eS a).1 = ev0 k := by simp [a]
        rw [this]; exact he0 k⟩
      have hsum := ((ea a).sum_repr ⟨(e0 k).1, hmem⟩).symm
      have hveq : e0 k = ∑ i, (ea a).repr ⟨(e0 k).1, hmem⟩ i • vec ⟨a, i⟩ := by
        apply Subtype.ext
        have hs := congrArg Subtype.val hsum; rw [AddSubmonoidClass.coe_finsetSum] at hs
        rw [AddSubmonoidClass.coe_finsetSum]; exact hs
      rw [hveq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, i⟩, rfl⟩)
    let bIdx : Module.Basis Idx ℂ V := Module.Basis.mk hli hspan
    have hcard : Fintype.card Idx = Module.finrank ℂ V :=
      (Module.finrank_eq_card_basis bIdx).symm
    let eIdx : Idx ≃ Fin (Module.finrank ℂ V) := Fintype.equivFinOfCardEq hcard
    refine ⟨bIdx.reindex eIdx,
      fun i j => Fin.cases (eS (eIdx.symm i).1).1 (eva (eIdx.symm i).1 (eIdx.symm i).2) j,
      fun i j => ?_⟩
    have hbi : (bIdx.reindex eIdx i).1 = (vec (eIdx.symm i)).1 := by simp [bIdx]
    rw [hbi]
    refine Fin.cases ?_ (fun j' => heva (eIdx.symm i).1 (eIdx.symm i).2 j') j
    exact (ea (eIdx.symm i).1 (eIdx.symm i).2).2.2

/-- Core Hodge-eigenvalue zero-weight vanishing lemma on a single simple ideal `hI j₁` of
`mtCommLie A ℂ`: if `D = z₀ + ∑ j, x j` has eigenvalues in `{0, 1}` with `z₀` and `x j`
`adjBC`-self-adjoint, `z₀` commuting with `mtCommLie A ℂ`, `x j ∈ hI j`, and `W'` is an
irreducible `mtCommLie A ℂ`-module with `det(Z|_{W'}) = 0` for all `Z` on which `hI j₁`
acts nontrivially, then `x j₁ = 0`. -/
private lemma hodge_simple_piece_eq_zero (A : AbelianVarietyOverNumberField) (hg : 0 < A.g)
    {q : ℕ} {hI : Fin q → LieIdeal ℂ (mtCommLie A ℂ)}
    (hhI_at : ∀ j, IsAtom (hI j))
    (hhI_disj : ∀ j₁ j₂, j₁ ≠ j₂ → hI j₁ ⊓ hI j₂ = ⊥)
    (hhI_sum : ∀ Z : mtCommLie A ℂ, ∃ xs : Fin q → mtCommLie A ℂ,
      (∀ j, xs j ∈ hI j) ∧ Z = ∑ j, xs j)
    (hhI_comm : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ a ∈ hI j₁, ∀ b ∈ hI j₂, ⁅a, b⁆ = 0)
    {D z₀ : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ}
    (hD_eig01 : ∀ (μ : ℂ) (v : Fin (2 * A.g) → ℂ), v ≠ 0 → D.mulVec v = μ • v →
      μ = 0 ∨ μ = 1)
    (hz₀_adj : adjBC A z₀ = z₀)
    (hz₀_comm : ∀ Z ∈ mtCommLie A ℂ, z₀ * Z = Z * z₀)
    {x : Fin q → mtCommLie A ℂ}
    (hx_mem : ∀ j, x j ∈ hI j)
    (hx_adj : ∀ j, adjBC A (x j).1 = (x j).1)
    (hx_comm : ∀ j₁ j₂, (x j₁).1 * (x j₂).1 = (x j₂).1 * (x j₁).1)
    (hD_eq : D = z₀ + (∑ j, x j).1)
    (j₁ : Fin q)
    {W' : Submodule ℂ (Fin (2 * A.g) → ℂ)}
    (hW'_irr : IsHIrred A W')
    (hW'_nontriv : ∃ Z ∈ hI j₁, ∃ w ∈ W', Z.1.mulVec w ≠ 0)
    (hW'_det : ∀ Z ∈ mtCommLie A ℂ, ∀ (hZW' : ∀ w ∈ W', Z.mulVec w ∈ W'),
      LinearMap.det ((Matrix.toLin' Z).restrict hZW') = 0) :
    x j₁ = 0 := by
  -- Schur projection onto an eigenspace of z₀ (so z₀ acts by a scalar c on W'' ≅_{h_ℂ} W')!
  rcases adjBC_self_spectral A hz₀_adj (2 * A.g) ⊤
    (by rw [finrank_top, Module.finrank_pi, Fintype.card_fin])
    (fun _ _ => Submodule.mem_top) with ⟨ez, evz, hez⟩
  -- Pick i_z such that the i_z-th coordinate of some w ∈ W' is nonzero, giving c = evz i_z!
  rcases hW'_nontriv with ⟨Z₁, hZ₁, w₁, hw₁W', hZ₁w₁⟩
  have hex_iz : ∃ iz : Fin (2 * A.g), ez.repr ⟨w₁, Submodule.mem_top⟩ iz ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : (⟨w₁, Submodule.mem_top⟩ : (⊤ : Submodule ℂ (Fin (2 * A.g) → ℂ))) = 0 :=
      ez.repr.injective (by ext i; simp [hall i])
    exact hZ₁w₁ (by rw [show w₁ = 0 from congrArg Subtype.val h0, Matrix.mulVec_zero])
  rcases hex_iz with ⟨iz, hiz_ne⟩
  let c₀ : ℂ := (evz iz : ℂ)
  let projC : (Fin (2 * A.g) → ℂ) →ₗ[ℂ] (Fin (2 * A.g) → ℂ) :=
    { toFun := fun v =>
        ∑ i ∈ Finset.univ.filter (fun i => (evz i : ℂ) = c₀),
          ez.repr ⟨v, Submodule.mem_top⟩ i • (ez i).1
      map_add' := fun u v => by
        have : (⟨u + v, Submodule.mem_top⟩ : (⊤ : Submodule ℂ _)) =
            ⟨u, Submodule.mem_top⟩ + ⟨v, Submodule.mem_top⟩ := rfl
        simp only [this, map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        have : (⟨r • v, Submodule.mem_top⟩ : (⊤ : Submodule ℂ _)) =
            r • ⟨v, Submodule.mem_top⟩ := rfl
        simp only [this, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }
  have hprojC_z₀ : ∀ v, z₀.mulVec (projC v) = c₀ • projC v := by
    intro v
    simp only [projC, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_sum,
      Matrix.mulVec_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hez i, (Finset.mem_filter.mp hi).2, smul_comm]
  -- Realize projC as a Lagrange polynomial in z₀, so it commutes with all of mtCommLie A ℂ!
  let S_ev : Finset ℂ := Finset.univ.image (fun i => (evz i : ℂ))
  let Plag : Polynomial ℂ := ∏ μ ∈ S_ev.erase c₀,
    Polynomial.C ((c₀ - μ)⁻¹) * (Polynomial.X - Polynomial.C μ)
  have hprojC_eq : ∀ v, projC v = (Polynomial.aeval z₀ Plag).mulVec v := by
    have hact_ei : ∀ i : Fin (2 * A.g),
        (Polynomial.aeval z₀ Plag).mulVec (ez i).1 =
          (if (evz i : ℂ) = c₀ then (1 : ℂ) else 0) • (ez i).1 := by
      intro i
      have hpoly : ∀ Q : Polynomial ℂ,
          (Polynomial.aeval z₀ Q).mulVec (ez i).1 =
            Polynomial.eval (evz i : ℂ) Q • (ez i).1 := by
        intro Q; induction Q using Polynomial.induction_on' with
        | add a b iha ihb =>
          rw [map_add, Matrix.add_mulVec, iha, ihb, Polynomial.eval_add, add_smul]
        | monomial d r =>
          simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec,
            mul_smul]
          congr 1; induction d with
          | zero => simp
          | succ d ihd =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ihd, Matrix.mulVec_smul, hez i,
              smul_smul, ← pow_succ]
      rw [hpoly Plag, Polynomial.eval_prod]
      congr 1
      by_cases hic : (evz i : ℂ) = c₀
      · rw [if_pos hic, hic]
        exact Finset.prod_eq_one fun μ hμ => by
          simp [inv_mul_cancel₀ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm)]
      · rw [if_neg hic]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr
          ⟨hic, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (by simp)
    intro v
    have hv : v = ∑ i, ez.repr ⟨v, Submodule.mem_top⟩ i • (ez i).1 := by
      have hc := congrArg Subtype.val (ez.sum_repr ⟨v, Submodule.mem_top⟩).symm
      rwa [AddSubmonoidClass.coe_finsetSum] at hc
    conv_rhs => rw [hv]
    rw [Matrix.mulVec_sum]
    change ∑ x ∈ Finset.univ.filter (fun i => (evz i : ℂ) = c₀),
        ez.repr ⟨v, Submodule.mem_top⟩ x • (ez x).1 = _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hact_ei]
    by_cases hi : (evz i : ℂ) = c₀ <;> simp [hi]
  have hprojC_intertwine : ∀ Z ∈ mtCommLie A ℂ, ∀ v,
      projC (Z.mulVec v) = Z.mulVec (projC v) := by
    intro Z hZ v
    rw [hprojC_eq, hprojC_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    refine Polynomial.induction_on' Plag
      (fun p q hp hq => by simp only [map_add, mul_add, add_mul, hp, hq])
      (fun k c => ?_)
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, mul_smul_comm, one_mul]
    exact congrArg (c • ·) ((Commute.pow_left (hz₀_comm Z hZ) k).eq)
  have hprojC_w₁_ne : projC w₁ ≠ 0 := by
    intro h0
    have htop0 : ∑ i ∈ Finset.univ.filter (fun i => (evz i : ℂ) = c₀),
        ez.repr ⟨w₁, Submodule.mem_top⟩ i • ez i = 0 :=
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact h0)
    have hiz := congrArg (fun u => ez.repr u iz) htop0
    simp only [map_sum, map_smul, ez.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finset.sum_apply'] at hiz
    have hmem : iz ∈ Finset.univ.filter (fun i => (evz i : ℂ) = c₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [Finset.sum_eq_single iz (fun i _ hi => by simp [Ne.symm hi])
      (fun h => absurd hmem h)] at hiz
    simp at hiz; exact hiz_ne hiz
  -- Kernel of projC on W' is an h_ℂ-submodule ≠ W', hence ⊥, so projC : W' ≃ₗ[ℂ] W''!
  let kerP : Submodule ℂ (Fin (2 * A.g) → ℂ) :=
    { carrier := {w | w ∈ W' ∧ projC w = 0}
      zero_mem' := ⟨W'.zero_mem, map_zero projC⟩
      add_mem' := fun h1 h2 => ⟨W'.add_mem h1.1 h2.1, by rw [map_add, h1.2, h2.2, add_zero]⟩
      smul_mem' := fun r {w} h1 => ⟨W'.smul_mem r h1.1, by
        change projC (r • w) = 0; rw [map_smul, h1.2, smul_zero]⟩ }
  have hkerP_bot : kerP = ⊥ :=
    (hW'_irr.2.2 kerP (fun _ h => h.1) (fun Z hZ w ⟨hw, hp⟩ =>
      ⟨hW'_irr.2.1 Z hZ w hw,
        by rw [hprojC_intertwine Z hZ, hp, Matrix.mulVec_zero]⟩)).resolve_right
      fun htop => hprojC_w₁_ne ((htop.symm ▸ hw₁W' : w₁ ∈ kerP).2)
  let W'' : Submodule ℂ (Fin (2 * A.g) → ℂ) := Submodule.map projC W'
  have hproj_inj : ∀ w ∈ W', projC w = 0 → w = 0 := fun w hw hp => by
    have : w ∈ kerP := ⟨hw, hp⟩; rwa [hkerP_bot] at this
  let eW : W' ≃ₗ[ℂ] W'' := LinearEquiv.ofBijective
    { toFun := fun w => ⟨projC w.1, ⟨w.1, w.2, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (map_add projC a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul projC r a.1) }
    ⟨fun a b h => Subtype.ext (sub_eq_zero.mp (hproj_inj (a.1 - b.1) (W'.sub_mem a.2 b.2)
        (by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val h)))),
      by rintro ⟨_, w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩⟩
  have hW''_inv : IsHInv A W'' := by
    rintro Z hZ _ ⟨w, hw, rfl⟩
    exact ⟨Z.mulVec w, hW'_irr.2.1 Z hZ w hw, hprojC_intertwine Z hZ w⟩
  have hW''_irr : IsHIrred A W'' := by
    refine ⟨fun hb => hprojC_w₁_ne (by
        have : projC w₁ ∈ W'' := ⟨w₁, hw₁W', rfl⟩; rwa [hb] at this),
      hW''_inv, fun U hUW'' hU => ?_⟩
    let U' : Submodule ℂ (Fin (2 * A.g) → ℂ) :=
      { carrier := {w | w ∈ W' ∧ projC w ∈ U}
        zero_mem' := ⟨W'.zero_mem, by rw [map_zero]; exact U.zero_mem⟩
        add_mem' := fun h1 h2 => ⟨W'.add_mem h1.1 h2.1, by rw [map_add]; exact U.add_mem h1.2 h2.2⟩
        smul_mem' := fun r {w} h1 => ⟨W'.smul_mem r h1.1, by
          change projC (r • w) ∈ U; rw [map_smul]; exact U.smul_mem r h1.2⟩ }
    rcases hW'_irr.2.2 U' (fun _ h => h.1) (fun Z hZ w ⟨hw, hp⟩ =>
      ⟨hW'_irr.2.1 Z hZ w hw, by rw [hprojC_intertwine Z hZ]; exact hU Z hZ _ hp⟩) with hb | ht
    · left; rw [eq_bot_iff]; intro y hy
      rcases hUW'' hy with ⟨w, hw, rfl⟩
      have : w ∈ U' := ⟨hw, hy⟩; rw [hb] at this
      simp [show w = 0 from this]
    · right; apply le_antisymm hUW''
      rintro _ ⟨w, hw, rfl⟩
      exact (ht.symm ▸ hw : w ∈ U').2
  have hW''_nontriv : Z₁.1.mulVec (projC w₁) ≠ 0 := by
    rw [← hprojC_intertwine Z₁.1 Z₁.2]
    exact fun h0 => hZ₁w₁ (hproj_inj _ (hW'_irr.2.1 Z₁.1 Z₁.2 w₁ hw₁W') h0)
  have hW''_det : ∀ (Z : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) (hZ : Z ∈ mtCommLie A ℂ),
      LinearMap.det ((Matrix.toLin' Z).restrict (hW''_inv Z hZ)) = 0 := by
    intro Z hZ
    let fW' := (Matrix.toLin' Z).restrict (hW'_irr.2.1 Z hZ)
    let bW' := Module.finBasis ℂ W'
    let bW'' := bW'.map eW
    have hmat : LinearMap.toMatrix bW'' bW'' ((Matrix.toLin' Z).restrict (hW''_inv Z hZ)) =
        LinearMap.toMatrix bW' bW' fW' := by
      ext i j
      have h1 : ((Matrix.toLin' Z).restrict (hW''_inv Z hZ)) (eW (bW' j)) = eW (fW' (bW' j)) :=
        Subtype.ext (hprojC_intertwine Z hZ (bW' j).1).symm
      simp only [LinearMap.toMatrix_apply, bW'', Module.Basis.map_apply, h1,
        Module.Basis.map_repr, LinearEquiv.trans_apply, eW.symm_apply_apply]
    rw [← LinearMap.det_toMatrix bW'', hmat, LinearMap.det_toMatrix bW', hW'_det Z hZ]
  have hW''_z₀ : ∀ w ∈ W'', z₀.mulVec w = c₀ • w := by
    rintro _ ⟨w, _, rfl⟩; exact hprojC_z₀ w
  -- Simultaneously diagonalize {x j} on W'' to find e₀ ∈ W'' \ {0} killed by all x j!
  rcases simul_adjBC_spectral A q (fun j => (x j).1) hx_adj hx_comm W''
    (fun j w hw => hW''_inv (x j).1 (x j).2 w hw) with ⟨bW, evW, hevW⟩
  have hex_e0 : ∃ i0, ∀ j : Fin q, evW i0 j = 0 := by
    by_contra hall; push Not at hall
    have hnz : ∀ i, (fun j => (evW i j : ℂ)) ≠ 0 := fun i h0 => by
      rcases hall i with ⟨j, hj⟩
      exact hj (Complex.ofReal_injective (by simpa using congrFun h0 j))
    rcases exists_rat_avoiding_hyperplanes (fun i j => (evW i j : ℂ)) hnz with ⟨rq, hrq⟩
    let Z : mtCommLie A ℂ := ∑ j, (rq j : ℂ) • x j
    have hZdet := hW''_det Z.1 Z.2
    rw [← LinearMap.det_toMatrix bW] at hZdet
    have hdiag : LinearMap.toMatrix bW bW ((Matrix.toLin' Z.1).restrict (hW''_inv Z.1 Z.2)) =
        Matrix.diagonal (fun i => ∑ j, (rq j : ℂ) * (evW i j : ℂ)) := by
      ext a b
      have hact : ((Matrix.toLin' Z.1).restrict (hW''_inv Z.1 Z.2)) (bW b) =
          (∑ j, (rq j : ℂ) * (evW b j : ℂ)) • bW b := by
        apply Subtype.ext
        have hZm : Z.1 = ∑ j, (rq j : ℂ) • (x j).1 := AddSubmonoidClass.coe_finsetSum _ _
        change Z.1.mulVec (bW b).1 = (∑ j, (rq j : ℂ) * (evW b j : ℂ)) • (bW b).1
        rw [hZm, Matrix.sum_mulVec, Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ => by
          rw [Matrix.smul_mulVec, hevW b j, smul_smul]
      have := congrArg (fun u => bW.repr u a) hact
      simp only [LinearMap.toMatrix_apply, map_smul, bW.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one, Matrix.diagonal_apply, Finsupp.single_apply] at this ⊢
      rw [this]
      by_cases h : b = a
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hdiag, Matrix.det_diagonal] at hZdet
    rcases Finset.prod_eq_zero_iff.mp hZdet with ⟨i, _, hi⟩
    exact hrq i hi
  rcases hex_e0 with ⟨i0, hi0⟩
  let e₀ := (bW i0).1
  have he₀_mem : e₀ ∈ W'' := (bW i0).2
  have he₀_ne : e₀ ≠ 0 := fun h0 => bW.ne_zero i0 (Subtype.ext h0)
  have hXsum_mat : (∑ j, x j).1 = ∑ j, (x j).1 :=
    AddSubmonoidClass.coe_finsetSum _ _
  have hDe₀ : D.mulVec e₀ = c₀ • e₀ := by
    rw [hD_eq, hXsum_mat, Matrix.add_mulVec, hW''_z₀ e₀ he₀_mem, Matrix.sum_mulVec]
    have h0 : ∑ j : Fin q, (x j).1.mulVec e₀ = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [e₀, hevW i0 j, hi0 j]
    rw [h0, add_zero]
  have hc₀_01 : c₀ = 0 ∨ c₀ = 1 := hD_eig01 c₀ e₀ he₀_ne hDe₀
  -- Form K = {w ∈ W'' | ∀ j ≠ j₁, (x j) w = 0}: nonzero, h_{j₁}-invariant, trace(x j₁|_K) = 0!
  let K : Submodule ℂ (Fin (2 * A.g) → ℂ) :=
    { carrier := {w | w ∈ W'' ∧ ∀ j : Fin q, j ≠ j₁ → (x j).1.mulVec w = 0}
      zero_mem' := ⟨W''.zero_mem, fun _ _ => by simp⟩
      add_mem' := fun h1 h2 => ⟨W''.add_mem h1.1 h2.1,
        fun j hj => by rw [Matrix.mulVec_add, h1.2 j hj, h2.2 j hj, add_zero]⟩
      smul_mem' := fun r _ h1 => ⟨W''.smul_mem r h1.1,
        fun j hj => by rw [Matrix.mulVec_smul, h1.2 j hj, smul_zero]⟩ }
  have he₀_K : e₀ ∈ K := ⟨he₀_mem, fun j _ => by simp [e₀, hevW i0 j, hi0 j]⟩
  have hK_inv : ∀ Y ∈ hI j₁, ∀ w ∈ K, Y.1.mulVec w ∈ K := by
    intro Y hY w ⟨hwW, hwk⟩
    refine ⟨hW''_inv Y.1 Y.2 w hwW, fun j hj => ?_⟩
    have hcm : (x j).1 * Y.1 = Y.1 * (x j).1 :=
      sub_eq_zero.mp (congrArg Subtype.val (hhI_comm j j₁ hj (x j) (hx_mem j) Y hY))
    rw [Matrix.mulVec_mulVec, hcm, ← Matrix.mulVec_mulVec, hwk j hj, Matrix.mulVec_zero]
  rcases adjBC_self_spectral A (hx_adj j₁) (Module.finrank ℂ K) K rfl
    (hK_inv (x j₁) (hx_mem j₁)) with ⟨bK, evK, hevK⟩
  have hevK_01 : ∀ a, c₀ + (evK a : ℂ) = 0 ∨ c₀ + (evK a : ℂ) = 1 := by
    intro a
    have ha_ne : (bK a).1 ≠ 0 := fun h0 => bK.ne_zero a (Subtype.ext h0)
    apply hD_eig01 _ (bK a).1 ha_ne
    rw [hD_eq, hXsum_mat, Matrix.add_mulVec, hW''_z₀ _ (bK a).2.1, Matrix.sum_mulVec,
      Finset.sum_eq_single j₁ (fun j _ hj => (bK a).2.2 j hj)
        (fun h => absurd (Finset.mem_univ j₁) h),
      hevK a, ← add_smul]
  have htrK : ∑ a, evK a = 0 := by
    have htrC : LinearMap.trace ℂ K
        ((Matrix.toLin' (x j₁).1).restrict (hK_inv (x j₁) (hx_mem j₁))) = 0 := by
      have := isKilling_mtCommLie A hg ℂ
      have hsp := atom_ideal_eq_comm (hhI_at j₁) (hx_mem j₁)
      refine Submodule.span_induction
        (p := fun Y _ => ∀ hY : Y ∈ hI j₁,
          LinearMap.trace ℂ K ((Matrix.toLin' Y.1).restrict (hK_inv Y hY)) = 0)
        ?_ (fun _ => by
          have h0 : (Matrix.toLin' (0 : mtCommLie A ℂ).1).restrict
              (hK_inv 0 (hI j₁).zero_mem) = 0 := by ext ⟨w, _⟩ a; simp
          rw [h0, map_zero])
        (fun u v hus hvs hu hv huv => by
          have hle : Submodule.span ℂ {z : mtCommLie A ℂ |
              ∃ a ∈ hI j₁, ∃ b ∈ hI j₁, ⁅a, b⁆ = z} ≤ (hI j₁).toSubmodule :=
            Submodule.span_le.mpr fun _ ⟨_, _, _, hb, h⟩ => h ▸ (hI j₁).lie_mem hb
          have hu' : u ∈ hI j₁ := hle hus
          have hv' : v ∈ hI j₁ := hle hvs
          have hadd : (Matrix.toLin' (u + v).1).restrict (hK_inv (u + v) huv) =
              (Matrix.toLin' u.1).restrict (hK_inv u hu') +
              (Matrix.toLin' v.1).restrict (hK_inv v hv') := by
            ext ⟨w, _⟩ a; exact congrFun (Matrix.add_mulVec u.1 v.1 w) a
          rw [hadd, map_add, hu hu', hv hv', add_zero])
        (fun r u hus hu hru => by
          have hle : Submodule.span ℂ {z : mtCommLie A ℂ |
              ∃ a ∈ hI j₁, ∃ b ∈ hI j₁, ⁅a, b⁆ = z} ≤ (hI j₁).toSubmodule :=
            Submodule.span_le.mpr fun _ ⟨_, _, _, hb, h⟩ => h ▸ (hI j₁).lie_mem hb
          have hu' : u ∈ hI j₁ := hle hus
          have hsm : (Matrix.toLin' (r • u).1).restrict (hK_inv (r • u) hru) =
              r • (Matrix.toLin' u.1).restrict (hK_inv u hu') := by
            ext ⟨w, _⟩ a; exact congrFun (Matrix.smul_mulVec r u.1 w) a
          rw [hsm, map_smul, hu hu', smul_zero]) hsp (hx_mem j₁)
      rintro _ ⟨u, hu, v, hv, rfl⟩ huv
      let Tu := (Matrix.toLin' u.1).restrict (hK_inv u hu)
      let Tv := (Matrix.toLin' v.1).restrict (hK_inv v hv)
      have hbr : (Matrix.toLin' ⁅u, v⁆.1).restrict (hK_inv ⁅u, v⁆ huv) =
          Tu * Tv - Tv * Tu := by
        ext ⟨w, _⟩ a
        change ((u.1 * v.1 - v.1 * u.1).mulVec w) a =
          (u.1.mulVec (v.1.mulVec w) - v.1.mulVec (u.1.mulVec w)) a
        rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [hbr, map_sub (LinearMap.trace ℂ K), LinearMap.trace_mul_comm ℂ Tu Tv, sub_self]
    rw [LinearMap.trace_eq_matrix_trace ℂ bK] at htrC
    have hdiag : ∀ a, LinearMap.toMatrix bK bK
        ((Matrix.toLin' (x j₁).1).restrict (hK_inv (x j₁) (hx_mem j₁))) a a =
        (evK a : ℂ) := by
      intro a
      have hact : ((Matrix.toLin' (x j₁).1).restrict (hK_inv (x j₁) (hx_mem j₁))) (bK a) =
          (evK a : ℂ) • bK a := Subtype.ext (hevK a)
      rw [LinearMap.toMatrix_apply, hact, map_smul, bK.repr_self, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.single_eq_same]
    simp only [Matrix.trace, Matrix.diag, hdiag] at htrC
    exact_mod_cast htrC
  have hevK_zero : ∀ a, evK a = 0 := by
    rcases hc₀_01 with hc | hc
    · have hnn : ∀ a, 0 ≤ evK a := fun a => by
        rcases hevK_01 a with h | h <;>
          (rw [hc, zero_add] at h; have hr := congrArg Complex.re h; simp at hr; linarith)
      exact fun a => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp htrK a
        (Finset.mem_univ a)
    · have hnp : ∀ a, 0 ≤ -evK a := fun a => by
        rcases hevK_01 a with h | h
        · rw [hc] at h; have hr := congrArg Complex.re h; simp at hr; linarith
        · rw [hc] at h; have hr := congrArg Complex.re h; simp at hr; linarith
      have hnsum : ∑ a, -evK a = 0 := by rw [Finset.sum_neg_distrib, htrK, neg_zero]
      exact fun a => neg_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnp i)).mp hnsum a (Finset.mem_univ a))
  have hxj₁_K : ∀ w ∈ K, (x j₁).1.mulVec w = 0 := by
    intro w hw
    have hs := (bK.sum_repr ⟨w, hw⟩).symm
    have hweq : w = ∑ a, bK.repr ⟨w, hw⟩ a • (bK a).1 := by
      have hc := congrArg Subtype.val hs; rwa [AddSubmonoidClass.coe_finsetSum] at hc
    rw [hweq, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun a _ => by
      rw [Matrix.mulVec_smul, hevK a, hevK_zero a]; simp
  -- Kernel of hI j₁ → End(K) is a Lie ideal of mtCommLie A ℂ inside the atom hI j₁!
  let annK : LieIdeal ℂ (mtCommLie A ℂ) :=
    { carrier := {Y | Y ∈ hI j₁ ∧ ∀ w ∈ K, Y.1.mulVec w = 0}
      zero_mem' := ⟨(hI j₁).zero_mem, fun _ _ => by simp⟩
      add_mem' := fun {a b} h1 h2 => ⟨(hI j₁).add_mem h1.1 h2.1,
        fun w hw => by
          change (a.1 + b.1).mulVec w = 0
          rw [Matrix.add_mulVec, h1.2 w hw, h2.2 w hw, add_zero]⟩
      smul_mem' := fun r {a} h1 => ⟨(hI j₁).smul_mem r h1.1,
        fun w hw => by
          change (r • a.1).mulVec w = 0
          rw [Matrix.smul_mulVec, h1.2 w hw, smul_zero]⟩
      lie_mem := fun {u v} hv => ⟨(hI j₁).lie_mem hv.1, fun w hw => by
        rcases hhI_sum u with ⟨us, hus, rfl⟩
        rw [sum_lie, AddSubmonoidClass.coe_finsetSum, Matrix.sum_mulVec]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hjj : j = j₁
        · subst hjj
          change ((us j).1 * v.1 - v.1 * (us j).1).mulVec w = 0
          rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            hv.2 w hw, Matrix.mulVec_zero, hv.2 _ (hK_inv (us j) (hus j) w hw), sub_self]
        · have hm : ⁅us j, v⁆ ∈ hI j ⊓ hI j₁ :=
            ⟨by rw [← lie_skew]; exact (hI j).neg_mem ((hI j).lie_mem (hus j)),
             (hI j₁).lie_mem hv.1⟩
          rw [hhI_disj j j₁ hjj] at hm
          rw [show ⁅us j, v⁆ = 0 from hm]; simp⟩ }
  have hannK_le : annK ≤ hI j₁ := fun _ h => h.1
  have hannK_bot : annK = ⊥ := by
    rcases (hhI_at j₁).le_iff.mp hannK_le with hb | ht
    · exact hb
    · exfalso
      let fixW : Submodule ℂ (Fin (2 * A.g) → ℂ) :=
        { carrier := {w | w ∈ W'' ∧ ∀ Y ∈ hI j₁, Y.1.mulVec w = 0}
          zero_mem' := ⟨W''.zero_mem, fun _ _ => by simp⟩
          add_mem' := fun h1 h2 => ⟨W''.add_mem h1.1 h2.1,
            fun Y hY => by rw [Matrix.mulVec_add, h1.2 Y hY, h2.2 Y hY, add_zero]⟩
          smul_mem' := fun r _ h1 => ⟨W''.smul_mem r h1.1,
            fun Y hY => by rw [Matrix.mulVec_smul, h1.2 Y hY, smul_zero]⟩ }
      have hfix_inv : IsHInv A fixW := by
        intro Z hZ w ⟨hwW, hwf⟩
        refine ⟨hW''_inv Z hZ w hwW, fun Y hY => ?_⟩
        have hbr : ⁅(⟨Z, hZ⟩ : mtCommLie A ℂ), Y⁆ ∈ hI j₁ := (hI j₁).lie_mem hY
        have h0 := hwf _ hbr
        change (Z * Y.1 - Y.1 * Z).mulVec w = 0 at h0
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hwf Y hY, Matrix.mulVec_zero, zero_sub, neg_eq_zero] at h0
        exact h0
      have he₀_fix : e₀ ∈ fixW := ⟨he₀_mem, fun Y hY => by
        have hm : Y ∈ annK := ht.symm ▸ hY
        exact hm.2 e₀ he₀_K⟩
      have hfix_ne : fixW ≠ ⊥ := fun hb => he₀_ne (by rwa [hb] at he₀_fix)
      have hfix_eq : fixW = W'' :=
        (hW''_irr.2.2 fixW (fun _ (h : _ ∧ _) => h.1) hfix_inv).resolve_left hfix_ne
      have hw1_fix : projC w₁ ∈ fixW := hfix_eq.symm ▸ ⟨w₁, hw₁W', rfl⟩
      exact hW''_nontriv (hw1_fix.2 Z₁ hZ₁)
  have hxj₁_ann : x j₁ ∈ annK := ⟨hx_mem j₁, hxj₁_K⟩
  rwa [hannK_bot] at hxj₁_ann

/-- Main disproof of MathOverflow 62460! -/
lemma not_exists_mt_fixed_without_trivial (A : AbelianVarietyOverNumberField)
    (h1 : ∀ g ∈ mumfordTateDerivedPts A ℚ, ∃ v : H1Rat A, v ≠ 0 ∧ g.1.mulVec v = v)
    (h2 : ¬ ∃ v : H1Rat A, v ≠ 0 ∧ ∀ g ∈ mumfordTateDerivedPts A ℚ, g.1.mulVec v = v) :
    False := by
  -- Case A.g = 0: 1 ∈ MT^der(ℚ) has no nonzero fixed vector in ℚ^0!
  by_cases hg0 : A.g = 0
  · have h1mem : (1 : GeneralLinearGroup (Fin (2 * A.g)) ℚ) ∈ mumfordTateDerivedPts A ℚ :=
      fun S hS => (hS.1 ℚ).1
    rcases h1 1 h1mem with ⟨v, hv, _⟩
    exact hv (funext fun i => absurd i.2 (by simp [hg0]))
  have hg : 0 < A.g := Nat.pos_of_ne_zero hg0
  classical
  have : LieAlgebra.IsKilling ℚ (mtCommLie A ℚ) := isKilling_mtCommLie A hg ℚ
  have : LieAlgebra.IsKilling ℂ (mtCommLie A ℂ) := isKilling_mtCommLie A hg ℂ
  -- Step 1: Every Z ∈ mtCommLie A ℂ has det Z = 0 (rational torus Galois norm + regularity)!
  have hdet0 : ∀ Z ∈ mtCommLie A ℂ, Z.det = 0 := det_eq_zero_on_mtCommLie A hg h1
  -- Step 2: Find an irreducible h_ℂ-submodule W₀ ⊆ ℂ^{2g} on which every Z ∈ h_ℂ has det 0!
  rcases exists_irred_singular A hg hdet0 with ⟨W₀, hW₀_irr, hW₀_det⟩
  -- W₀ carries a nontrivial action of h_ℂ (since (ℂ^{2g})^{h_ℂ} = 0 by h2)!
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hW₀_irr.1 with ⟨w₀, hw₀W, hw₀_ne⟩
  have hW₀_nontriv : ∃ Z ∈ mtCommLie A ℂ, Z.mulVec w₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hw₀_ne (no_nonzero_mtCommLie_fixed_complex A hg h2 hall)
  -- Step 3: Decompose h_ℚ and h_ℂ into simple ideals!
  rcases simple_ideals_decomp (K := ℚ) (L := mtCommLie A ℚ) with
    ⟨p, sI, hsI_at, _, hsI_sum, _⟩
  rcases simple_ideals_decomp (K := ℂ) (L := mtCommLie A ℂ) with
    ⟨q, hI, hhI_at, hhI_disj, hhI_sum, hhI_uniq⟩
  have hhI_comm : ∀ j₁ j₂, j₁ ≠ j₂ → ∀ a ∈ hI j₁, ∀ b ∈ hI j₂, ⁅a, b⁆ = 0 := by
    intro j₁ j₂ hne a ha b hb
    have hm : ⁅a, b⁆ ∈ hI j₁ ⊓ hI j₂ :=
      ⟨by rw [← lie_skew]; exact (hI j₁).neg_mem ((hI j₁).lie_mem ha), (hI j₂).lie_mem hb⟩
    rw [hhI_disj j₁ j₂ hne] at hm; exact hm
  -- Pick j₀ : Fin q with hI j₀ acting nontrivially on W₀!
  have hex_j₀ : ∃ j₀ : Fin q, ∃ Z ∈ hI j₀, ∃ w ∈ W₀, Z.1.mulVec w ≠ 0 := by
    rcases hW₀_nontriv with ⟨Z, hZ, hZw⟩
    rcases hhI_sum ⟨Z, hZ⟩ with ⟨y, hy, hZy⟩
    by_contra hall; push Not at hall
    apply hZw
    have hZmat : Z = ∑ j, (y j).1 := by
      simpa [AddSubmonoidClass.coe_finsetSum] using congrArg Subtype.val hZy
    rw [hZmat, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun j _ => hall j (y j) (hy j) w₀ hw₀W
  rcases hex_j₀ with ⟨j₀, Z₀, hZ₀, w₀', hw₀'W, hZ₀w⟩
  -- Pick i₀ : Fin p with hI j₀ ≤ idealBaseChange A (sI i₀)!
  have hex_i₀ : ∃ i₀ : Fin p, hI j₀ ≤ idealBaseChange A (sI i₀) := by
    by_contra hall; push Not at hall
    have hcomm_i : ∀ i : Fin p, ∀ a ∈ hI j₀, ∀ b ∈ idealBaseChange A (sI i), ⁅a, b⁆ = 0 := by
      intro i a ha b hb
      have hinf : hI j₀ ⊓ idealBaseChange A (sI i) = ⊥ := by
        by_contra hnb
        have heq := ((hhI_at j₀).le_iff.mp inf_le_left).resolve_left hnb
        exact hall i (heq ▸ inf_le_right)
      have hm : ⁅a, b⁆ ∈ hI j₀ ⊓ idealBaseChange A (sI i) :=
        ⟨by rw [← lie_skew]; exact (hI j₀).neg_mem ((hI j₀).lie_mem ha),
          (idealBaseChange A (sI i)).lie_mem hb⟩
      rw [hinf] at hm; exact hm
    have hcomm_all : ∀ a ∈ hI j₀, ∀ b : mtCommLie A ℂ, ⁅a, b⁆ = 0 := by
      intro a ha b
      have hbs : b.1 ∈ (mtCommLie A ℂ).toSubmodule := b.2
      rw [mtCommLie_eq_span_rat A ℂ] at hbs
      have hkill : ∀ U ∈ Submodule.span ℂ
          ((fun Y : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ => Y.map (algebraMap ℚ ℂ)) ''
            (mtCommLie A ℚ : Set (Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℚ))),
          ⁅a.1, U⁆ = 0 := fun U hU =>
        Submodule.span_induction (p := fun U _ => ⁅a.1, U⁆ = 0)
          (by
            rintro _ ⟨Y, (hY : Y ∈ mtCommLie A ℚ), rfl⟩
            rcases hsI_sum ⟨Y, hY⟩ with ⟨ys, hys, hYsum⟩
            have hYm : Y.map (algebraMap ℚ ℂ) = ∑ i, (ys i).1.map (algebraMap ℚ ℂ) := by
              have hc := congrArg Subtype.val hYsum
              rw [AddSubmonoidClass.coe_finsetSum] at hc
              ext r s
              simpa only [Matrix.map_apply, Matrix.sum_apply, map_sum] using
                congrArg (algebraMap ℚ ℂ) (congrFun (congrFun hc r) s)
            change ⁅a.1, Y.map (algebraMap ℚ ℂ)⁆ = 0
            rw [hYm, lie_sum]
            refine Finset.sum_eq_zero fun i _ => ?_
            let yiC : mtCommLie A ℂ :=
              ⟨(ys i).1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) (ys i).2⟩
            exact congrArg Subtype.val
              (hcomm_i i a ha yiC (Submodule.subset_span ⟨ys i, hys i, rfl⟩)))
          (lie_zero _)
          (fun _ _ _ _ h1 h2 => by rw [lie_add, h1, h2, add_zero])
          (fun c _ _ h1 => by rw [lie_smul, h1, smul_zero]) hU
      exact Subtype.ext (hkill b.1 hbs)
    have : IsLieAbelian (hI j₀) := ⟨fun ⟨a, ha⟩ ⟨b, _⟩ => Subtype.ext (hcomm_all a ha b)⟩
    exact (hhI_at j₀).1 (LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian (hI j₀))
  rcases hex_i₀ with ⟨i₀, hji₀⟩
  -- Step 4: Decompose the Hodge projector D = (1/2)(1 + I • C_ℂ) = z₀ + ∑_j x_j!
  rcases mtLie_decomp_real A hg (hodgeC_mem_mtLie_real A) with
    ⟨Zc, hZc_mem, Xh, hXh_mem, hC_eq, hZc_cent, hskew_imp⟩
  rcases hskew_imp (by rw [adjB_hodgeC, neg_neg]) with ⟨hZc_skew, hXh_skew⟩
  let rToC : ℝ →ₐ[ℚ] ℂ := { toRingHom := Complex.ofRealHom, commutes' := fun _ => rfl }
  let CC : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ := (hodgeC A).map Complex.ofRealHom
  let ZcC : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ := Zc.map Complex.ofRealHom
  let XhC : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ := Xh.map Complex.ofRealHom
  let D : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ :=
    (2⁻¹ : ℂ) • (1 + Complex.I • CC)
  let z₀ : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ :=
    (2⁻¹ : ℂ) • (1 + Complex.I • ZcC)
  let Xtot : mtCommLie A ℂ :=
    ⟨((2⁻¹ : ℂ) * Complex.I) • XhC,
      (mtCommLie A ℂ).smul_mem _ (mtCommLie_map A rToC hXh_mem)⟩
  have hD_eq : D = z₀ + Xtot.1 := by
    have hCC : CC = ZcC + XhC := by ext a b; simp [CC, ZcC, XhC, hC_eq]
    simp only [D, z₀, Xtot, hCC, smul_add, smul_smul, add_assoc]
  have hD_idem : D * D = D := by
    have hCC_sq : CC * CC = -1 := by
      rw [← Matrix.map_mul, hodgeC_sq]
      ext a b; by_cases h : a = b <;> simp [h]
    have hIC_sq : (Complex.I • CC) * (Complex.I • CC) = 1 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, hCC_sq, smul_neg,
        neg_one_smul, neg_neg]
    have hsq : (1 + Complex.I • CC) * (1 + Complex.I • CC) = (2 : ℂ) • (1 + Complex.I • CC) := by
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hIC_sq, two_smul]
      abel
    change ((2⁻¹ : ℂ) • (1 + Complex.I • CC)) * ((2⁻¹ : ℂ) • (1 + Complex.I • CC)) =
      (2⁻¹ : ℂ) • (1 + Complex.I • CC)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq, smul_smul]
    norm_num
  have hD_eig01 : ∀ (μ : ℂ) (v : Fin (2 * A.g) → ℂ), v ≠ 0 → D.mulVec v = μ • v →
      μ = 0 ∨ μ = 1 := by
    intro μ v hv hDv
    have h2 : (D * D).mulVec v = (μ * μ) • v := by
      rw [← Matrix.mulVec_mulVec, hDv, Matrix.mulVec_smul, hDv, smul_smul]
    rw [hD_idem, hDv] at h2
    have h0 : (μ * (μ - 1)) • v = 0 := by
      have := sub_eq_zero.mpr h2.symm
      rw [← sub_smul] at this; convert this using 2; ring
    rcases mul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hadj_real_skew : ∀ M : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ,
      M = -adjB A M → adjBC A (Complex.I • M.map Complex.ofRealHom) =
        Complex.I • M.map Complex.ofRealHom := by
    intro M hM
    rw [adjBC_smul]
    have hre : (fun a b => (M.map Complex.ofRealHom a b).re) = M := by ext a b; simp
    have him : (fun a b => (M.map Complex.ofRealHom a b).im) =
        (0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) := by ext a b; simp
    have hadj0 : adjB A (0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) = 0 := by simp [adjB]
    rw [adjBC_re_im, hre, him, hadj0]
    have h0m : (0 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ).map Complex.ofRealHom = 0 := by
      ext a b; simp
    have hadjM : adjB A M = -M := by nth_rw 1 [hM]; rw [show adjB A (-adjB A M) = -adjB A (adjB A M)
      by simpa using adjB_smul A (-1) (adjB A M), adjB_invol]
    have hnegm : (-M).map Complex.ofRealHom = -(M.map Complex.ofRealHom) := by
      ext a b; simp
    rw [h0m, smul_zero, sub_zero, hadjM, hnegm, smul_neg]
    simp
  have hz₀_adj : adjBC A z₀ = z₀ := by
    have h1 : adjBC A 1 = 1 := by simp [adjBC, polarBCInv_mul]
    rw [show z₀ = (2⁻¹ : ℂ) • (1 + Complex.I • ZcC) from rfl, adjBC_smul, adjBC_add, h1,
      hadj_real_skew Zc hZc_skew]
    congr 1; simp
  have hz₀_comm : ∀ Z ∈ mtCommLie A ℂ, z₀ * Z = Z * z₀ := by
    intro Z hZ
    have hZc_comm_rat : ∀ Y ∈ mtCommLie A ℚ,
        ZcC * Y.map (algebraMap ℚ ℂ) = Y.map (algebraMap ℚ ℂ) * ZcC := by
      intro Y hY
      have hYR : Y.map (algebraMap ℚ ℝ) ∈ mtLie A ℝ :=
        mtCommLie_le_mtLie A ℝ (mtCommLie_map A (Algebra.ofId ℚ ℝ) hY)
      have h0 := sub_eq_zero.mp (hZc_cent _ hYR)
      have hm := congrArg (fun M : Matrix _ _ ℝ => M.map Complex.ofRealHom) h0
      rw [Matrix.map_mul, Matrix.map_mul] at hm
      convert hm using 2 <;> (ext a b; simp)
    have hZc_comm : ZcC * Z = Z * ZcC := by
      have hsp : Z ∈ (mtCommLie A ℂ).toSubmodule := hZ
      rw [mtCommLie_eq_span_rat A ℂ] at hsp
      exact Submodule.span_induction (p := fun U _ => ZcC * U = U * ZcC)
        (by rintro _ ⟨Y, hY, rfl⟩; exact hZc_comm_rat Y hY)
        (by simp)
        (fun _ _ _ _ ha hb => by rw [mul_add, add_mul, ha, hb])
        (fun c _ _ ha => by rw [mul_smul_comm, smul_mul_assoc, ha]) hsp
    simp [z₀, add_mul, mul_add, hZc_comm]
  have hXtot_adj : adjBC A Xtot.1 = Xtot.1 := by
    have hxval : Xtot.1 = (2⁻¹ : ℂ) • (Complex.I • XhC) := by simp [Xtot, smul_smul]
    rw [hxval, adjBC_smul, hadj_real_skew Xh hXh_skew]
    congr 1; simp
  rcases hhI_sum Xtot with ⟨x, hx_mem, hXtot_sum⟩
  have hx_adj : ∀ j : Fin q, adjBC A (x j).1 = (x j).1 := by
    intro j
    let d_vec : Fin q → mtCommLie A ℂ := fun l =>
      ⟨adjBC A (x l).1, adjBC_closed_mtCommLie A hg (x l).2⟩ - x l
    have hd_mem : ∀ l, d_vec l ∈ hI l := fun l =>
      (hI l).sub_mem (atom_ideal_adjBC_closed A hg (hhI_at l) (hx_mem l)) (hx_mem l)
    have hd_sum : ∑ l, d_vec l = 0 := by
      apply Subtype.ext
      have h1 := congrArg (fun u : mtCommLie A ℂ => adjBC A u.1) hXtot_sum
      have hadj_sum : ∀ (s : Finset (Fin q)),
          adjBC A (∑ l ∈ s, (x l).1) = ∑ l ∈ s, adjBC A (x l).1 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [adjBC]
        | @insert a s ha ih => rw [Finset.sum_insert ha, adjBC_add, ih, Finset.sum_insert ha]
      simp only [AddSubmonoidClass.coe_finsetSum] at h1
      rw [hXtot_adj, hadj_sum] at h1
      simp only [d_vec, AddSubmonoidClass.coe_finsetSum, AddSubgroupClass.coe_sub,
        Finset.sum_sub_distrib, ← h1]
      have h2 := congrArg Subtype.val hXtot_sum
      simp only [AddSubmonoidClass.coe_finsetSum] at h2
      rw [← h2, sub_self]; rfl
    exact sub_eq_zero.mp (congrArg Subtype.val (hhI_uniq d_vec hd_mem hd_sum j))
  have hx_comm : ∀ j₁ j₂ : Fin q, (x j₁).1 * (x j₂).1 = (x j₂).1 * (x j₁).1 := by
    intro j₁ j₂
    by_cases h : j₁ = j₂
    · rw [h]
    · exact sub_eq_zero.mp (congrArg Subtype.val
        (hhI_comm j₁ j₂ h (x j₁) (hx_mem j₁) (x j₂) (hx_mem j₂)))
  -- Step 5: Show x j₁ = 0 for EVERY j₁ with hI j₁ ≤ idealBaseChange A (sI i₀)!
  have hx_zero : ∀ j₁ : Fin q, hI j₁ ≤ idealBaseChange A (sI i₀) → x j₁ = 0 := by
    intro j₁ hj₁
    rcases ringAut_transitive_on_simple_factors A hg (hsI_at i₀) hhI_at hhI_disj hji₀ hj₁
      with ⟨τ, hτ⟩
    -- Transport W₀ by τ to an irreducible W' with hI j₁ nontrivial and det(Z|_{W'}) = 0.
    let vecAut : (ℂ ≃+* ℂ) → (Fin (2 * A.g) → ℂ) → (Fin (2 * A.g) → ℂ) :=
      fun σ v a => σ (v a)
    have hvecAut_mulVec : ∀ (σ : ℂ ≃+* ℂ) (M : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℂ) v,
        vecAut σ (M.mulVec v) = (M.map σ.toRingHom).mulVec (vecAut σ v) := by
      intro σ M v; ext a; simp [vecAut, Matrix.mulVec, dotProduct]
    let subAut : (ℂ ≃+* ℂ) → Submodule ℂ (Fin (2 * A.g) → ℂ) →
        Submodule ℂ (Fin (2 * A.g) → ℂ) := fun σ W =>
      { carrier := {v | vecAut σ.symm v ∈ W}
        zero_mem' := by
          have h0 : vecAut σ.symm 0 = 0 := by ext a; simp [vecAut]
          change vecAut σ.symm 0 ∈ W; rw [h0]; exact W.zero_mem
        add_mem' := fun {a b} ha hb => by
          have h0 : vecAut σ.symm (a + b) = vecAut σ.symm a + vecAut σ.symm b := by
            ext r; simp [vecAut]
          change vecAut σ.symm (a + b) ∈ W; rw [h0]; exact W.add_mem ha hb
        smul_mem' := fun c {a} ha => by
          have h0 : vecAut σ.symm (c • a) = σ.symm c • vecAut σ.symm a := by
            ext r; simp [vecAut]
          change vecAut σ.symm (c • a) ∈ W; rw [h0]; exact W.smul_mem _ ha }
    let W' := subAut τ W₀
    have hsubAut_inv : ∀ σ W, IsHInv A W → IsHInv A (subAut σ W) := by
      intro σ W hW Z hZ v hv
      change vecAut σ.symm (Z.mulVec v) ∈ W
      rw [hvecAut_mulVec]
      exact hW _ (mtCommLie_ringAut A σ.symm hZ) _ hv
    have hW'_irr : IsHIrred A W' := by
      refine ⟨?_, hsubAut_inv τ W₀ hW₀_irr.2.1, fun U hUW' hU => ?_⟩
      · intro hbot
        apply hw₀_ne
        have hm : vecAut τ w₀ ∈ W' := by
          change vecAut τ.symm (vecAut τ w₀) ∈ W₀
          convert hw₀W; ext a; simp [vecAut]
        rw [hbot] at hm
        ext a; exact τ.injective (by simpa [vecAut] using congrFun hm a)
      · have hU'le : subAut τ.symm U ≤ W₀ := by
          intro v hv; have hm : vecAut τ v ∈ U := hv
          have hm' : vecAut τ.symm (vecAut τ v) ∈ W₀ := hUW' hm
          have hvv : vecAut τ.symm (vecAut τ v) = v := by ext a; simp [vecAut]
          rwa [hvv] at hm'
        rcases hW₀_irr.2.2 (subAut τ.symm U) hU'le (hsubAut_inv τ.symm U hU) with hb | ht
        · left; rw [eq_bot_iff]; intro v hv
          have hm : vecAut τ.symm v ∈ subAut τ.symm U := by
            change vecAut τ (vecAut τ.symm v) ∈ U; convert hv; ext a; simp [vecAut]
          rw [hb] at hm; ext a; exact τ.symm.injective (by simpa [vecAut] using congrFun hm a)
        · right; apply le_antisymm hUW'; intro v hv
          have hm : vecAut τ.symm v ∈ subAut τ.symm U := by rw [ht]; exact hv
          change vecAut τ (vecAut τ.symm v) ∈ U at hm
          convert hm; ext a; simp [vecAut]
    have hW'_nontriv : ∃ Z ∈ hI j₁, ∃ w ∈ W', Z.1.mulVec w ≠ 0 := by
      let Z₁ : mtCommLie A ℂ := ⟨Z₀.1.map τ.toRingHom, mtCommLie_ringAut A τ Z₀.2⟩
      have hZ₁ : Z₁ ∈ hI j₁ := by
        rw [← hτ]; change (⟨Z₁.1.map τ.symm.toRingHom, _⟩ : mtCommLie A ℂ) ∈ hI j₀
        convert hZ₀ using 1; apply Subtype.ext; ext a b; simp [Z₁]
      refine ⟨Z₁, hZ₁, vecAut τ w₀', by
        change vecAut τ.symm (vecAut τ w₀') ∈ W₀; convert hw₀'W; ext a; simp [vecAut], ?_⟩
      intro h0
      apply hZ₀w
      have := hvecAut_mulVec τ Z₀.1 w₀'
      change vecAut τ (Z₀.1.mulVec w₀') = Z₁.1.mulVec (vecAut τ w₀') at this
      rw [h0] at this
      ext a; exact τ.injective (by simpa [vecAut] using congrFun this a)
    have hW'_det : ∀ Z ∈ mtCommLie A ℂ, ∀ hZW' : ∀ w ∈ W', Z.mulVec w ∈ W',
        LinearMap.det ((Matrix.toLin' Z).restrict hZW') = 0 := by
      intro Z hZ hZW'
      let b0 := Module.finBasis ℂ W₀
      let vec' : _ → W' := fun i => ⟨vecAut τ (b0 i).1, by
        change vecAut τ.symm (vecAut τ (b0 i).1) ∈ W₀; convert (b0 i).2; ext a; simp [vecAut]⟩
      have hli' : LinearIndependent ℂ vec' := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hrel : ∑ i, τ.symm (g i) • b0 i = 0 := by
          apply Subtype.ext; ext a
          have ha := congrArg (fun u : W' => τ.symm (u.1 a)) hg
          simpa [vec', vecAut, Submodule.coe_sum, Submodule.coe_smul] using ha
        intro i
        exact τ.symm.injective (by
          simpa using Fintype.linearIndependent_iff.mp b0.linearIndependent _ hrel i)
      have hsp' : (⊤ : Submodule ℂ W') ≤ Submodule.span ℂ (Set.range vec') := by
        rintro ⟨v, hv⟩ _
        have hsum := (b0.sum_repr ⟨vecAut τ.symm v, hv⟩).symm
        have hveq : (⟨v, hv⟩ : W') = ∑ i, τ (b0.repr ⟨vecAut τ.symm v, hv⟩ i) • vec' i := by
          apply Subtype.ext; ext a
          have h1 : (vecAut τ.symm v) a =
              (∑ i, b0.repr ⟨vecAut τ.symm v, hv⟩ i • (b0 i).1) a := by
            have hc := congrArg Subtype.val hsum; rw [AddSubmonoidClass.coe_finsetSum] at hc
            exact congrFun hc a
          have ha := congrArg τ h1
          simp only [vecAut, τ.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, map_sum, map_mul] at ha
          rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; exact ha
        rw [hveq]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      let b' := Module.Basis.mk hli' hsp'
      let Zs := Z.map τ.symm.toRingHom
      have hZs : Zs ∈ mtCommLie A ℂ := mtCommLie_ringAut A τ.symm hZ
      have hmat : LinearMap.toMatrix b' b' ((Matrix.toLin' Z).restrict hZW') =
          (LinearMap.toMatrix b0 b0
            ((Matrix.toLin' Zs).restrict (hW₀_irr.2.1 Zs hZs))).map τ.toRingHom := by
        ext i j
        have hcol : ((Matrix.toLin' Z).restrict hZW') (b' j) =
            ∑ r, τ (b0.repr (((Matrix.toLin' Zs).restrict (hW₀_irr.2.1 Zs hZs)) (b0 j)) r) •
              b' r := by
          apply Subtype.ext
          have hs := (b0.sum_repr
            (((Matrix.toLin' Zs).restrict (hW₀_irr.2.1 Zs hZs)) (b0 j))).symm
          have hmv : vecAut τ (Zs.mulVec (b0 j).1) = Z.mulVec (vecAut τ (b0 j).1) := by
            rw [hvecAut_mulVec]; congr 1; ext a b; simp [Zs]
          ext a
          have h1 : (Zs.mulVec (b0 j).1) a =
              ∑ k, b0.repr (((Matrix.toLin' Zs).restrict (hW₀_irr.2.1 Zs hZs)) (b0 j)) k *
                (b0 k).1 a := by
            have hc := congrArg Subtype.val hs; rw [AddSubmonoidClass.coe_finsetSum] at hc
            have hca : (Zs.mulVec (b0 j).1) a =
                (∑ k, b0.repr (((Matrix.toLin' Zs).restrict (hW₀_irr.2.1 Zs hZs)) (b0 j)) k •
                  (b0 k).1) a := congrFun hc a
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hca
          have ha := congrArg τ h1
          rw [map_sum] at ha
          have hlhs : τ ((Zs.mulVec (b0 j).1) a) = (Z.mulVec (b' j).1) a := by
            have hc := congrFun hmv a; simpa [b', vec', vecAut] using hc
          change (Z.mulVec (b' j).1) a = _
          rw [← hlhs, ha, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun k _ => by simp [b', vec', vecAut]
        have := congrArg (fun u => b'.repr u i) hcol
        simpa [LinearMap.toMatrix_apply, b'.repr_self, Finsupp.single_apply] using this
      have hdet_map : ((LinearMap.toMatrix b0 b0
          ((Matrix.toLin' Zs).restrict (hW₀_irr.2.1 Zs hZs))).map τ.toRingHom).det =
          τ (LinearMap.toMatrix b0 b0
            ((Matrix.toLin' Zs).restrict (hW₀_irr.2.1 Zs hZs))).det :=
        (RingHom.map_det τ.toRingHom _).symm
      rw [← LinearMap.det_toMatrix b', hmat, hdet_map,
        LinearMap.det_toMatrix b0, hW₀_det Zs hZs, map_zero]
    exact hodge_simple_piece_eq_zero A hg hhI_at hhI_disj hhI_sum hhI_comm
      hD_eig01 hz₀_adj hz₀_comm hx_mem hx_adj hx_comm
      (by rw [hD_eq, hXtot_sum]) j₁ hW'_irr hW'_nontriv hW'_det
  -- Step 6: Every Y ∈ sI i₀ commutes with Xtot, hence with hodgeC A, hence with h(ℂˣ),
  -- so C_{GL}(Y) contains MT(A), so sI i₀ is abelian — contradiction!
  have hsI_comm_C : ∀ Y ∈ sI i₀,
      hodgeC A * Y.1.map (algebraMap ℚ ℝ) = Y.1.map (algebraMap ℚ ℝ) * hodgeC A := by
    intro Y hY
    let YC : mtCommLie A ℂ :=
      ⟨Y.1.map (algebraMap ℚ ℂ), mtCommLie_map A (Algebra.ofId ℚ ℂ) Y.2⟩
    have hYC_bc : YC ∈ idealBaseChange A (sI i₀) := Submodule.subset_span ⟨Y, hY, rfl⟩
    have hcomm_xj : ∀ j : Fin q, ⁅x j, YC⁆ = 0 := by
      intro j
      by_cases hj : hI j ≤ idealBaseChange A (sI i₀)
      · rw [hx_zero j hj, zero_lie]
      · have hinf : hI j ⊓ idealBaseChange A (sI i₀) = ⊥ := by
          by_contra hnb
          exact hj (((hhI_at j).le_iff.mp inf_le_left).resolve_left hnb ▸ inf_le_right)
        have hm : ⁅x j, YC⁆ ∈ hI j ⊓ idealBaseChange A (sI i₀) :=
          ⟨by rw [← lie_skew]; exact (hI j).neg_mem ((hI j).lie_mem (hx_mem j)),
            (idealBaseChange A (sI i₀)).lie_mem hYC_bc⟩
        rw [hinf] at hm; exact hm
    have hcomm_Xtot : Xtot.1 * YC.1 - YC.1 * Xtot.1 = 0 := by
      have hxsum : Xtot.1 = ∑ j, (x j).1 := by
        rw [hXtot_sum]; exact AddSubmonoidClass.coe_finsetSum _ _
      rw [hxsum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun j _ => congrArg Subtype.val (hcomm_xj j)
    have hcomm_XhC : XhC * YC.1 = YC.1 * XhC := by
      have h0 : ((2⁻¹ : ℂ) * Complex.I) • (XhC * YC.1 - YC.1 * XhC) = 0 := by
        have := hcomm_Xtot
        change ((2⁻¹ : ℂ) * Complex.I) • XhC * YC.1 -
          YC.1 * (((2⁻¹ : ℂ) * Complex.I) • XhC) = 0 at this
        simpa [smul_mul_assoc, mul_smul_comm, smul_sub] using this
      have hc_ne : (2⁻¹ : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (inv_ne_zero (two_ne_zero' ℂ)) Complex.I_ne_zero
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hc_ne)
    have hcomm_Xh : Xh * Y.1.map (algebraMap ℚ ℝ) = Y.1.map (algebraMap ℚ ℝ) * Xh := by
      ext a b; apply Complex.ofReal_injective
      have hab := congrFun (congrFun hcomm_XhC a) b
      have hcast : ∀ r : ℚ, algebraMap ℚ ℂ r = ((algebraMap ℚ ℝ r : ℝ) : ℂ) := fun _ => rfl
      simpa only [XhC, YC, Matrix.mul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        hcast, Complex.ofReal_sum, Complex.ofReal_mul] using hab
    have hcomm_Zc : Zc * Y.1.map (algebraMap ℚ ℝ) = Y.1.map (algebraMap ℚ ℝ) * Zc :=
      sub_eq_zero.mp (hZc_cent _
        (mtCommLie_le_mtLie A ℝ (mtCommLie_map A (Algebra.ofId ℚ ℝ) Y.2)))
    rw [hC_eq, add_mul, mul_add, hcomm_Zc, hcomm_Xh]
  have hsI_ab : IsLieAbelian (sI i₀) := by
    refine ⟨fun ⟨Y₁, hY₁⟩ ⟨Y₂, hY₂⟩ => Subtype.ext (Subtype.ext ?_)⟩
    -- Centralizer C_{GL}(Y₂.1) is a ℚ-algebraic subgroup containing h(ℂˣ)!
    let S_cent : Set (MvPolynomial (GLVar (2 * A.g)) ℚ) :=
      {P | ∃ a b : Fin (2 * A.g),
        P = (∑ r, MvPolynomial.X (some (a, r)) * MvPolynomial.C (Y₂.1 r b)) -
            (∑ r, MvPolynomial.C (Y₂.1 a r) * MvPolynomial.X (some (r, b)))}
    have hmem_cent : ∀ (R : Type) [CommRing R] [Algebra ℚ R]
        (g : GeneralLinearGroup (Fin (2 * A.g)) R),
        g ∈ glZeroLocus R S_cent ↔
          g.1 * Y₂.1.map (algebraMap ℚ R) = Y₂.1.map (algebraMap ℚ R) * g.1 := by
      intro R _ _ g
      have hev : ∀ a b, evalGL g
          ((∑ r, MvPolynomial.X (some (a, r)) * MvPolynomial.C (Y₂.1 r b)) -
           (∑ r, MvPolynomial.C (Y₂.1 a r) * MvPolynomial.X (some (r, b)))) =
          (g.1 * Y₂.1.map (algebraMap ℚ R) - Y₂.1.map (algebraMap ℚ R) * g.1) a b := by
        intro a b
        simp [evalGL, evalGLCoord, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
          MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X,
          Matrix.mul_apply]
      constructor
      · intro hgS; ext a b
        exact sub_eq_zero.mp (by rw [← Matrix.sub_apply, ← hev]; exact hgS _ ⟨a, b, rfl⟩)
      · rintro hcm _ ⟨a, b, rfl⟩; rw [hev, hcm, sub_self]; rfl
    have hcent_dt : ContainsDeligneTorus A S_cent := by
      constructor
      · intro R _ _
        refine ⟨by rw [hmem_cent]; simp, ?_, ?_⟩
        · intro g₁ hg₁ g₂ hg₂
          rw [hmem_cent] at hg₁ hg₂ ⊢
          change g₁.1 * g₂.1 * _ = _ * (g₁.1 * g₂.1)
          rw [mul_assoc, hg₂, ← mul_assoc, hg₁, mul_assoc]
        · intro g hg
          rw [hmem_cent] at hg ⊢
          calc
            g.inv * Y₂.1.map (algebraMap ℚ R)
              = g.inv * (Y₂.1.map (algebraMap ℚ R) * g.1) * g.inv := by
                simp [mul_assoc]
            _ = (g.inv * g.1) * Y₂.1.map (algebraMap ℚ R) * g.inv := by
                rw [← hg]; simp
            _ = Y₂.1.map (algebraMap ℚ R) * g.inv := by rw [g.inv_val, one_mul]
      · intro z g _ hgz
        rw [hmem_cent, hgz, deligneTorusMat_eq]
        simp [sub_mul, mul_sub, hsI_comm_C Y₂ hY₂]
    have hY₁_mt : Y₁.1 ∈ mtLie A ℚ := mtCommLie_le_mtLie A ℚ Y₁.2
    have hY₁D : onePlusEps Y₁.1 ∈ glZeroLocus (DualR ℚ) (mtDefSet A) :=
      (mem_glZeroLocus_onePlusEps_iff (containsDeligneTorus_mtDefSet A).1 Y₁.1).mpr hY₁_mt
    rw [glZeroLocus_mtDefSet] at hY₁D
    have hcm := (hmem_cent (DualR ℚ) (onePlusEps Y₁.1)).mp (hY₁D S_cent hcent_dt)
    have hmapD : Y₂.1.map (algebraMap ℚ (DualR ℚ)) = dualMat Y₂.1 0 := by
      rfl
    change dualMat 1 Y₁.1 * Y₂.1.map (algebraMap ℚ (DualR ℚ)) =
      Y₂.1.map (algebraMap ℚ (DualR ℚ)) * dualMat 1 Y₁.1 at hcm
    rw [hmapD, dualMat_mul, dualMat_mul] at hcm
    have heq : Y₁.1 * Y₂.1 = Y₂.1 * Y₁.1 := by
      ext a b
      have := congrArg DualR.snd (congrFun (congrFun hcm a) b)
      simpa [dualMat] using this
    change Y₁.1 * Y₂.1 - Y₂.1 * Y₁.1 = 0
    exact sub_eq_zero.mpr heq
  exact (hsI_at i₀).1 (LieAlgebra.IsKilling.ideal_eq_bot_of_isLieAbelian (sI i₀))

end OMA.P_mo_62460

/-- Disproof of MathOverflow 62460: for no abelian variety `A` over a number field
can every element of `[MT(A), MT(A)]` fix a nonzero element of `H^1(A)` without
`H^1(A)` containing a nonzero `[MT(A), MT(A)]`-invariant element. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62460.main) := by
  rintro ⟨A, h1, h2⟩
  exact OMA.P_mo_62460.not_exists_mt_fixed_without_trivial A h1 h2
