import OMAStatements.S_mo_36195
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Matrix

namespace Mo36195Proof
noncomputable section
open Complex (I exp normSq normSq_nonneg normSq_pos normSq_conj normSq_apply normSq_eq_norm_sq
  normSq_ofReal normSq_mul normSq_one ofReal_zero ofReal_one ofReal_mul ofReal_add ofReal_neg
  ofReal_div ofReal_inv ofReal_sum conj_ofReal mul_conj exp_add continuous_exp continuous_normSq)
open Real (pi_pos pi_ne_zero sqrt sqrt_nonneg sqrt_pos sqrt_sq sqrt_mul mul_self_sqrt sq_sqrt sin
  cos continuous_sin continuous_cos sin_sq_add_cos_sq cos_sq_add_sin_sq)
open Finset (univ Icc mem_Icc mem_erase sum_const_zero sum_add_distrib sum_sub_distrib sum_comm
  sum_bij mul_sum sum_mul)
open Matrix (fromBlocks conjTranspose conjTranspose_apply mulVec mulVec_mulVec mulVec_add
  mulVec_smul mulVec_zero one_mulVec mul_nonsing_inv nonsing_inv_mul cons_val_zero cons_val_one
  cons_val det_fin_three det_mul det_one)
open Prod (fst snd)
open Sum (map_inl map_inr)
private abbrev M_ (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
private abbrev Q_ (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev TS := @TopologicalSpace
private abbrev CS := @CompactSpace
private abbrev uI := unitInterval
private abbrev fP {m n : ℕ} : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
private abbrev fS {m n : ℕ} : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
private abbrev pSj {m n : ℕ} := (@finProdFinEquiv m n).surjective
private abbrev sSj {m n : ℕ} := (@finSumFinEquiv m n).surjective
private abbrev pSa {m n : ℕ} := (@finProdFinEquiv m n).symm_apply_apply
private abbrev sSa {m n : ℕ} := (@finSumFinEquiv m n).symm_apply_apply
private abbrev cK := @continuous_const
private abbrev c1_ := @continuous_fst
private abbrev c2_ := @continuous_snd
private abbrev cAA := @continuous_apply_apply
private abbrev cAp := @continuous_apply
private abbrev cMt := @continuous_matrix
private abbrev cSv := @continuous_subtype_val
private abbrev cSM := @Continuous.subtype_mk
private abbrev cOR := @Complex.continuous_ofReal
private abbrev cSq := @Real.continuous_sqrt
private abbrev oNz := @Complex.ofReal_ne_zero
private abbrev mA := @Matrix.mul_assoc
private abbrev mSm := @Matrix.mul_smul
private abbrev smM := @Matrix.smul_mul
private abbrev mAp := @Matrix.mul_apply
private abbrev oAp := @Matrix.one_apply
private abbrev zAp := @Matrix.zero_apply
private abbrev aAp := @Matrix.add_apply
private abbrev sAp := @Matrix.sub_apply
private abbrev nAp := @Matrix.neg_apply
private abbrev smA := @Matrix.smul_apply
private abbrev suA := @Matrix.sum_apply
private abbrev rAp := @Matrix.reindex_apply
private abbrev bAp := @Matrix.submatrix_apply
private abbrev fB1 := @Matrix.fromBlocks_apply₁₁
private abbrev fB2 := @Matrix.fromBlocks_apply₁₂
private abbrev fB3 := @Matrix.fromBlocks_apply₂₁
private abbrev fB4 := @Matrix.fromBlocks_apply₂₂
private abbrev iUd := @Matrix.isUnit_iff_isUnit_det
private abbrev mZ := @Matrix.mul_zero
private abbrev zM := @Matrix.zero_mul
private abbrev mO := @Matrix.mul_one
private abbrev oM := @Matrix.one_mul
private abbrev mSu := @Matrix.mul_sum
private abbrev suM := @Matrix.sum_mul
private abbrev mU := @Finset.mem_univ
private abbrev sCg := @Finset.sum_congr
private abbrev s1_ := @Finset.sum_eq_single
private abbrev s0_ := @Finset.sum_eq_zero
private abbrev sPT := @Fintype.sum_prod_type
private abbrev sST := @Fintype.sum_sum_type
private abbrev sU2 := @Fin.sum_univ_two
private abbrev sU3 := @Fin.sum_univ_three
private abbrev iCM := @intervalIntegral.integral_const_mul
private abbrev iMC := @intervalIntegral.integral_mul_const
private abbrev iCg := @intervalIntegral.integral_congr
private abbrev iFS := @intervalIntegral.integral_finsetSum
private abbrev iAd := @intervalIntegral.integral_add
private abbrev iSb := @intervalIntegral.integral_sub
private abbrev sEM := @smul_eq_mul
private abbrev iUE := @isUnit_iff_exists
private abbrev eSA := @Equiv.symm_apply_apply
private abbrev fEl := @False.elim
private abbrev sEx := @Subtype.ext
private abbrev rSt := @RCLike.star_def
private abbrev sR_ := @Set.range
private abbrev sUn := @Set.univ
private abbrev sMU := @Set.mem_univ
structure a1 (X : Type) [TS X] (n : ℕ) where
 mt : C(X, Q_ n)
 im : ∀ x : X, mt x * mt x = mt x
lemma a1.ext {X : Type} [TS X] {n : ℕ} {P Q : a1 X n}
 (h : ∀ x i j, P.mt x i j = Q.mt x i j) : P = Q := by
 cases P; cases Q; simp only [mk.injEq]; ext x i j; exact h x i j
def a2 {X : Type} [TS X] {m n : ℕ} (P : a1 X m) (Q : a1 X n) : Prop :=
 ∃ (u : C(X, M_ m n)) (v : C(X, M_ n m)), (∀ x, u x * v x = P.mt x) ∧
   (∀ x, v x * u x = Q.mt x) ∧
   (∀ x, P.mt x * u x = u x) ∧
   (∀ x, u x * Q.mt x = u x) ∧
   (∀ x, Q.mt x * v x = v x) ∧
   (∀ x, v x * P.mt x = v x)
lemma a2.uv {X : Type} [TS X] {m n : ℕ} {P : a1 X m} {Q : a1 X n}
 (u : C(X, M_ m n)) (v : C(X, M_ n m))
 (huv : ∀ x, u x * v x = P.mt x) (hvu : ∀ x, v x * u x = Q.mt x) : a2 P Q := by
 refine ⟨⟨fun x => P.mt x * u x * Q.mt x, by fun_prop⟩,
  ⟨fun x => Q.mt x * v x * P.mt x, by fun_prop⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro x
   calc P.mt x * u x * Q.mt x * (Q.mt x * v x * P.mt x)
         = P.mt x * u x * (Q.mt x * Q.mt x) * v x * P.mt x := by simp only [mA]
    _ = P.mt x * u x * (v x * u x) * v x * P.mt x := by rw [Q.im, ← hvu]
    _ = P.mt x * (u x * v x) * (u x * v x) * P.mt x := by simp only [mA]
    _ = P.mt x := by simp only [huv, P.im]
 · intro x
   calc Q.mt x * v x * P.mt x * (P.mt x * u x * Q.mt x)
         = Q.mt x * v x * (P.mt x * P.mt x) * u x * Q.mt x := by simp only [mA]
    _ = Q.mt x * v x * (u x * v x) * u x * Q.mt x := by rw [P.im, ← huv]
    _ = Q.mt x * (v x * u x) * (v x * u x) * Q.mt x := by simp only [mA]
    _ = Q.mt x := by simp only [hvu, Q.im]
 · intro x; change P.mt x * (P.mt x * u x * Q.mt x) = P.mt x * u x * Q.mt x
   rw [← mA, ← mA, P.im]
 · intro x; change P.mt x * u x * Q.mt x * Q.mt x = P.mt x * u x * Q.mt x
   rw [mA, Q.im]
 · intro x; change Q.mt x * (Q.mt x * v x * P.mt x) = Q.mt x * v x * P.mt x
   rw [← mA, ← mA, Q.im]
 · intro x; change Q.mt x * v x * P.mt x * P.mt x = Q.mt x * v x * P.mt x
   rw [mA, P.im]
lemma a2.refl {X : Type} [TS X] {n : ℕ} (P : a1 X n) : a2 P P :=
 ⟨P.mt, P.mt, P.im, P.im, P.im, P.im, P.im, P.im⟩
lemma a2.symm {X : Type} [TS X] {m n : ℕ} {P : a1 X m} {Q : a1 X n} (h : a2 P Q) : a2 Q P := by
 rcases h with ⟨u, v, h1, h2, h3, h4, h5, h6⟩; exact ⟨v, u, h2, h1, h5, h6, h3, h4⟩
lemma a2.trans {X : Type} [TS X] {l m n : ℕ} {P : a1 X l} {Q : a1 X m} {R : a1 X n}
 (h1 : a2 P Q) (h2 : a2 Q R) : a2 P R := by
 rcases h1 with ⟨u1, v1, uv1, vu1, _, uq1, _, _⟩; rcases h2 with ⟨u2, v2, uv2, vu2, _, _, _, vp2⟩
 refine a2.uv ⟨fun x => u1 x * u2 x, by fun_prop⟩
  ⟨fun x => v2 x * v1 x, by fun_prop⟩ (fun x => ?_) (fun x => ?_)
 · calc u1 x * u2 x * (v2 x * v1 x) = u1 x * (u2 x * v2 x) * v1 x := by
         simp only [mA]
    _ = P.mt x := by rw [uv2, uq1, uv1]
 · calc v2 x * v1 x * (u1 x * u2 x) = v2 x * (v1 x * u1 x) * u2 x := by
         simp only [mA]
    _ = R.mt x := by rw [vu1, vp2, vu2]
def a1.reindex {X : Type} [TS X] {m n : ℕ} (e : Fin m ≃ Fin n) (P : a1 X m) : a1 X n where
 mt := ⟨fun x => Matrix.reindex e e (P.mt x),
  cMt fun i j => (cAA (e.symm i) (e.symm j)).comp P.mt.2⟩
 im x := by
  ext i j; simp only [mAp, rAp]
  rw [← e.sum_comp]; simpa [mAp] using congrFun (congrFun (P.im x) (e.symm i)) (e.symm j)
lemma a1.equiv_reindex {X : Type} [TS X] {m n : ℕ} (e : Fin m ≃ Fin n)
 (P : a1 X m) : a2 P (P.reindex e) := by
 refine a2.uv
  ⟨fun x i j => P.mt x i (e.symm j), cMt fun i j => (cAA i (e.symm j)).comp P.mt.2⟩
  ⟨fun x i j => P.mt x (e.symm i) j, cMt fun i j => (cAA (e.symm i) j).comp P.mt.2⟩
  (fun x => by
   ext i j; change (∑ k, P.mt x i (e.symm k) * P.mt x (e.symm k) j) = P.mt x i j; rw [← e.sum_comp]
   simpa [mAp, e.symm_apply_apply] using congrFun (congrFun (P.im x) i) j)
  (fun x => by
   ext i j; change (∑ k, P.mt x (e.symm i) k * P.mt x k (e.symm j)) = P.mt x (e.symm i) (e.symm j)
   simpa [mAp] using congrFun (congrFun (P.im x) (e.symm i)) (e.symm j))
def a1.zero (X : Type) [TS X] (n : ℕ) : a1 X n where
 mt := ⟨fun _ => 0, cK⟩
 im _ := mul_zero 0
def a1.id (X : Type) [TS X] (n : ℕ) : a1 X n where
 mt := ⟨fun _ => 1, cK⟩
 im _ := mul_one 1
lemma a1.zero_equiv {X : Type} [TS X] (m n : ℕ) : a2 (a1.zero X m) (a1.zero X n) :=
 a2.uv ⟨fun _ => 0, cK⟩ ⟨fun _ => 0, cK⟩
  (fun _ => by ext i j; simp [a1.zero]) (fun _ => by ext i j; simp [a1.zero])
def a1.pb {X Y : Type} [TS X] [TS Y] {n : ℕ} (f : C(Y, X)) (P : a1 X n) : a1 Y n where
 mt := P.mt.comp f
 im y := P.im (f y)
def a0 {m n m' n' : ℕ} (A : M_ m m') (B : M_ m n') (C : M_ n m') (D : M_ n n') :
 M_ (m + n) (m' + n') :=
 Matrix.reindex fS fS (fromBlocks A B C D)
lemma a8 {X : Type} [TS X] {m n m' n' : ℕ} {A : X → M_ m m'} {B : X → M_ m n'}
 {C : X → M_ n m'} {D : X → M_ n n'}
 (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) :
 Continuous (fun x => a0 (A x) (B x) (C x) (D x)) := by
 refine cMt fun i j => ?_
 simp only [a0, rAp, bAp]
 cases fS.symm i <;> cases fS.symm j <;> simp only [
  fB1, fB2,
  fB3, fB4]
 · exact (cAA _ _).comp hA
 · exact (cAA _ _).comp hB
 · exact (cAA _ _).comp hC
 · exact (cAA _ _).comp hD
lemma a5 {m n m' n' m'' n'' : ℕ} (A₁ : M_ m m') (B₁ : M_ m n') (C₁ : M_ n m') (D₁ : M_ n n')
 (A₂ : M_ m' m'') (B₂ : M_ m' n'')
 (C₂ : M_ n' m'') (D₂ : M_ n' n'') :
 a0 A₁ B₁ C₁ D₁ * a0 A₂ B₂ C₂ D₂ =
  a0 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
   (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
 unfold a0; rw [← Matrix.fromBlocks_multiply]; ext i j
 change (∑ k, fromBlocks A₁ B₁ C₁ D₁ (fS.symm i) (fS.symm k) *
  fromBlocks A₂ B₂ C₂ D₂ (fS.symm k) (fS.symm j)) =
  (fromBlocks A₁ B₁ C₁ D₁ * fromBlocks A₂ B₂ C₂ D₂) (fS.symm i) (fS.symm j)
 rw [← fS.sum_comp, mAp]; exact sCg rfl fun k _ => by simp only [sSa]
def a1.ds {X : Type} [TS X] {m n : ℕ} (P : a1 X m) (Q : a1 X n) : a1 X (m + n) where
 mt := ⟨fun x => a0 (P.mt x) 0 0 (Q.mt x), a8 P.mt.2 cK cK Q.mt.2⟩
 im x := by simp [a5, P.im x, Q.im x]
def a7 {m n m' n' : ℕ} (A : M_ m m') (B : M_ n n') : M_ (m * n) (m' * n') :=
 Matrix.reindex fP fP (Matrix.kroneckerMap (· * ·) A B)
lemma e6 {X : Type} [TS X] {m n m' n' : ℕ} {A : X → M_ m m'} {B : X → M_ n n'}
 (hA : Continuous A) (hB : Continuous B) :
 Continuous (fun x => a7 (A x) (B x)) := by
 refine cMt fun i j => ?_
 simp only [a7, rAp, bAp, Matrix.kroneckerMap_apply]
 exact ((cAA _ _).comp hA).mul ((cAA _ _).comp hB)
lemma j5 {m n m' n' m'' n'' : ℕ} (A₁ : M_ m m') (B₁ : M_ n n') (A₂ : M_ m' m'') (B₂ : M_ n' n'') :
 a7 A₁ B₁ * a7 A₂ B₂ = a7 (A₁ * A₂) (B₁ * B₂) := by
 ext i j
 change (∑ k, (A₁ (fP.symm i).1 (fP.symm k).1 * B₁ (fP.symm i).2 (fP.symm k).2) *
  (A₂ (fP.symm k).1 (fP.symm j).1 * B₂ (fP.symm k).2 (fP.symm j).2)) =
  (A₁ * A₂) (fP.symm i).1 (fP.symm j).1 * (B₁ * B₂) (fP.symm i).2 (fP.symm j).2
 rw [← fP.sum_comp, sPT, mAp, mAp, sum_mul]
 exact sCg rfl fun k₁ _ => by
  rw [mul_sum]; exact sCg rfl fun k₂ _ => by
   simp only [pSa]; ring
def a1.tn {X : Type} [TS X] {m n : ℕ} (P : a1 X m) (Q : a1 X n) : a1 X (m * n) where
 mt := ⟨fun x => a7 (P.mt x) (Q.mt x), e6 P.mt.2 Q.mt.2⟩
 im x := by simp [j5, P.im x, Q.im x]
def i2 (X : Type) [TS X] : Setoid (Σ n : ℕ, a1 X n) where
 r a b := a2 a.2 b.2
 iseqv := ⟨fun a => a2.refl a.2, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
def g9 (X : Type) [TS X] : Type := Quotient (i2 X)
lemma a2.ds {X : Type} [TS X] {m₁ m₂ n₁ n₂ : ℕ}
 {P₁ : a1 X m₁} {P₂ : a1 X m₂} {Q₁ : a1 X n₁} {Q₂ : a1 X n₂}
 (hP : a2 P₁ P₂) (hQ : a2 Q₁ Q₂) :
 a2 (P₁.ds Q₁) (P₂.ds Q₂) := by
 rcases hP with ⟨uP, vP, uvP, vuP, _, _, _, _⟩; rcases hQ with ⟨uQ, vQ, uvQ, vuQ, _, _, _, _⟩
 exact a2.uv
  ⟨fun x => a0 (uP x) 0 0 (uQ x), a8 uP.2 cK cK uQ.2⟩
  ⟨fun x => a0 (vP x) 0 0 (vQ x), a8 vP.2 cK cK vQ.2⟩
  (fun x => by simp [a1.ds, a5, uvP x, uvQ x])
  (fun x => by simp [a1.ds, a5, vuP x, vuQ x])
lemma a2.dsum_comm {X : Type} [TS X] {m n : ℕ} (P : a1 X m) (Q : a1 X n) : a2 (P.ds Q) (Q.ds P) :=
 a2.uv
  ⟨fun x => a0 0 (P.mt x) (Q.mt x) 0, a8 cK P.mt.2 Q.mt.2 cK⟩
  ⟨fun x => a0 0 (Q.mt x) (P.mt x) 0, a8 cK Q.mt.2 P.mt.2 cK⟩
  (fun x => by simp [a1.ds, a5, P.im x, Q.im x])
  (fun x => by simp [a1.ds, a5, P.im x, Q.im x])
lemma a2.dsum_assoc {X : Type} [TS X] {l m n : ℕ} (P : a1 X l) (Q : a1 X m) (R : a1 X n) :
 a2 ((P.ds Q).ds R) (P.ds (Q.ds R)) := by
 let e : Fin (l + m + n) ≃ Fin (l + (m + n)) := fS.symm.trans
   (((Equiv.sumCongr fS.symm (Equiv.refl (Fin n))).trans (Equiv.sumAssoc _ _ _)).trans
    ((Equiv.sumCongr (Equiv.refl (Fin l)) fS).trans fS))
 have heq : ((P.ds Q).ds R).reindex e = P.ds (Q.ds R) := by
  apply a1.ext; intro x i j
  obtain ⟨i₁ | i₂, rfl⟩ := sSj i <;>
   obtain ⟨j₁ | j₂, rfl⟩ := sSj j
  · dsimp only [a1.reindex, a1.ds, a0, e]; simp [Equiv.sumAssoc]
  · obtain ⟨j₂ | j₃, rfl⟩ := sSj j₂ <;>
     (dsimp only [a1.reindex, a1.ds, a0, e]; simp [Equiv.sumAssoc])
  · obtain ⟨i₂ | i₃, rfl⟩ := sSj i₂ <;>
     (dsimp only [a1.reindex, a1.ds, a0, e]; simp [Equiv.sumAssoc])
  · obtain ⟨i₂ | i₃, rfl⟩ := sSj i₂ <;>
     obtain ⟨j₂ | j₃, rfl⟩ := sSj j₂ <;>
     (dsimp only [a1.reindex, a1.ds, a0, e]; simp [Equiv.sumAssoc])
 rw [← heq]; exact a1.equiv_reindex e _
lemma a2.dsum_zero {X : Type} [TS X] {m n : ℕ} (P : a1 X m) : a2 (P.ds (a1.zero X n)) P := by
 let ufn : X → M_ (m + n) m := fun x i j =>
  match fS.symm i with
  | Sum.inl i₁ => P.mt x i₁ j
  | Sum.inr _ => 0
 let vfn : X → M_ m (m + n) := fun x i j =>
  match fS.symm j with
  | Sum.inl j₁ => P.mt x i j₁
  | Sum.inr _ => 0
 exact a2.uv
  ⟨ufn, cMt fun i j => by
    dsimp only [ufn]; cases fS.symm i
    · exact (cAA _ j).comp P.mt.2
    · exact cK⟩
  ⟨vfn, cMt fun i j => by
    dsimp only [vfn]; cases fS.symm j
    · exact (cAA i _).comp P.mt.2
    · exact cK⟩
  (fun x => by
   ext i j; change (∑ k, ufn x i k * vfn x k j) = a0 (P.mt x) 0 0 (0 : Q_ n) i j
   obtain ⟨i₁ | i₂, rfl⟩ := sSj i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := sSj j <;>
    simp only [ufn, vfn, a0, rAp, bAp, sSa, fB1, fB2, fB3, fB4, zAp,
     mul_zero, zero_mul, sum_const_zero]
   rw [← mAp, P.im x])
  (fun x => by
   ext i j; rw [mAp, ← fS.sum_comp, sST]
   refine Eq.trans ?_ (by simpa [mAp] using congrFun (congrFun (P.im x) i) j)
   have h1 : ∀ a : Fin m, (match fS.symm (fS (Sum.inl a : Fin m ⊕ Fin n)) with
     | Sum.inl j₁ => P.mt x i j₁ | Sum.inr _ => 0) *
    (match fS.symm (fS (Sum.inl a : Fin m ⊕ Fin n)) with
     | Sum.inl i₁ => P.mt x i₁ j | Sum.inr _ => 0) = P.mt x i a * P.mt x a j :=
    fun a => by rw [sSa]
   have h2 : ∀ b : Fin n, (match fS.symm (fS (Sum.inr b : Fin m ⊕ Fin n)) with
     | Sum.inl j₁ => P.mt x i j₁ | Sum.inr _ => 0) *
    (match fS.symm (fS (Sum.inr b : Fin m ⊕ Fin n)) with
     | Sum.inl i₁ => P.mt x i₁ j | Sum.inr _ => 0) = 0 :=
    fun b => by rw [sSa]; ring
   exact (congrArg₂ (· + ·) (sCg rfl fun a _ => h1 a) (sCg rfl fun b _ => h2 b)).trans (by simp))
lemma a2.tn {X : Type} [TS X] {m₁ m₂ n₁ n₂ : ℕ}
 {P₁ : a1 X m₁} {P₂ : a1 X m₂} {Q₁ : a1 X n₁} {Q₂ : a1 X n₂}
 (hP : a2 P₁ P₂) (hQ : a2 Q₁ Q₂) :
 a2 (P₁.tn Q₁) (P₂.tn Q₂) := by
 rcases hP with ⟨uP, vP, uvP, vuP, _, _, _, _⟩; rcases hQ with ⟨uQ, vQ, uvQ, vuQ, _, _, _, _⟩
 exact a2.uv
  ⟨fun x => a7 (uP x) (uQ x), e6 uP.2 uQ.2⟩
  ⟨fun x => a7 (vP x) (vQ x), e6 vP.2 vQ.2⟩
  (fun x => by simp [a1.tn, j5, uvP x, uvQ x])
  (fun x => by simp [a1.tn, j5, vuP x, vuQ x])
lemma a2.tensor_comm {X : Type} [TS X] {m n : ℕ}
 (P : a1 X m) (Q : a1 X n) : a2 (P.tn Q) (Q.tn P) := by
 let e : Fin (m * n) ≃ Fin (n * m) := fP.symm.trans ((Equiv.prodComm _ _).trans fP)
 have heq : (P.tn Q).reindex e = Q.tn P := by
  apply a1.ext; intro x i j
  simp [a1.reindex, a1.tn, a7, e, mul_comm]
 rw [← heq]; exact a1.equiv_reindex e _
lemma a2.tensor_assoc {X : Type} [TS X] {l m n : ℕ} (P : a1 X l) (Q : a1 X m) (R : a1 X n) :
 a2 ((P.tn Q).tn R) (P.tn (Q.tn R)) := by
 let e : Fin (l * m * n) ≃ Fin (l * (m * n)) := fP.symm.trans
   (((Equiv.prodCongr fP.symm (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans
    ((Equiv.prodCongr (Equiv.refl _) fP).trans fP))
 have heq : ((P.tn Q).tn R).reindex e = P.tn (Q.tn R) := by
  apply a1.ext; intro x i j
  simp [a1.reindex, a1.tn, a7, e, mul_assoc]
 rw [← heq]; exact a1.equiv_reindex e _
lemma a2.tensor_one {X : Type} [TS X] {m : ℕ} (P : a1 X m) : a2 (P.tn (a1.id X 1)) P := by
 let e : Fin (m * 1) ≃ Fin m := fP.symm.trans (Equiv.prodUnique (Fin m) (Fin 1))
 have heq : (P.tn (a1.id X 1)).reindex e = P := by
  apply a1.ext; intro x i j
  change a7 (P.mt x) (1 : Q_ 1) (e.symm i) (e.symm j) = P.mt x i j; simp [e, a7]
 conv_rhs => rw [← heq]
 exact a1.equiv_reindex e _
lemma a2.tensor_zero {X : Type} [TS X] {m : ℕ} (P : a1 X m) :
 a2 (P.tn (a1.zero X 0)) (a1.zero X 0) :=
 a2.uv ⟨fun _ => 0, cK⟩ ⟨fun _ => 0, cK⟩
  (fun _ => by ext i; exact Fin.elim0 (fP.symm i).2)
  (fun _ => by ext i j; simp [a1.zero])
lemma a2.tensor_dsum {X : Type} [TS X] {l m n : ℕ} (P : a1 X l) (Q : a1 X m) (R : a1 X n) :
 a2 (P.tn (Q.ds R)) ((P.tn Q).ds (P.tn R)) := by
 let e : Fin (l * (m + n)) ≃ Fin (l * m + l * n) := fP.symm.trans
   (((Equiv.prodCongr (Equiv.refl _) fS.symm).trans (Equiv.prodSumDistrib _ _ _)).trans
    ((Equiv.sumCongr fP fP).trans fS))
 have heq : (P.tn (Q.ds R)).reindex e = (P.tn Q).ds (P.tn R) := by
  apply a1.ext; intro x i j
  obtain ⟨i₁ | i₂, rfl⟩ := sSj i <;>
   obtain ⟨j₁ | j₂, rfl⟩ := sSj j
  · obtain ⟨⟨a, b⟩, rfl⟩ := pSj i₁
    obtain ⟨⟨c, d⟩, rfl⟩ := pSj j₁; simp [a1.reindex, a1.tn, a1.ds, a7, a0, e]
  · obtain ⟨⟨a, b⟩, rfl⟩ := pSj i₁
    obtain ⟨⟨c, d⟩, rfl⟩ := pSj j₂; simp [a1.reindex, a1.tn, a1.ds, a7, a0, e]
  · obtain ⟨⟨a, b⟩, rfl⟩ := pSj i₂
    obtain ⟨⟨c, d⟩, rfl⟩ := pSj j₁; simp [a1.reindex, a1.tn, a1.ds, a7, a0, e]
  · obtain ⟨⟨a, b⟩, rfl⟩ := pSj i₂
    obtain ⟨⟨c, d⟩, rfl⟩ := pSj j₂; simp [a1.reindex, a1.tn, a1.ds, a7, a0, e]
 rw [← heq]; exact a1.equiv_reindex e _
private instance instZeroIdemMon (X : Type) [TS X] : Zero (g9 X) := ⟨Quotient.mk _ ⟨0, a1.zero X 0⟩⟩
private instance instAddIdemMon (X : Type) [TS X] : Add (g9 X) :=
 ⟨Quotient.lift₂ (fun a b => Quotient.mk (i2 X) ⟨_, a.2.ds b.2⟩)
   fun _ _ _ _ h1 h2 => Quotient.sound (h1.ds h2)⟩
private instance instCommSemiringIdemMon (X : Type) [TS X] : CommSemiring (g9 X) where
 zero := 0
 add := (· + ·)
 add_assoc a b c := Quotient.inductionOn₃ a b c fun a b c =>
  Quotient.sound (a2.dsum_assoc a.2 b.2 c.2)
 zero_add a := Quotient.inductionOn a fun a =>
  Quotient.sound ((a2.dsum_comm _ _).trans (a2.dsum_zero a.2))
 add_zero a := Quotient.inductionOn a fun a => Quotient.sound (a2.dsum_zero a.2)
 add_comm a b := Quotient.inductionOn₂ a b fun a b => Quotient.sound (a2.dsum_comm a.2 b.2)
 nsmul := nsmulRec
 one := Quotient.mk _ ⟨1, a1.id X 1⟩
 mul := Quotient.lift₂ (fun a b => Quotient.mk (i2 X) ⟨_, a.2.tn b.2⟩)
  fun _ _ _ _ h1 h2 => Quotient.sound (h1.tn h2)
 mul_assoc a b c := Quotient.inductionOn₃ a b c fun a b c =>
  Quotient.sound (a2.tensor_assoc a.2 b.2 c.2)
 one_mul a := Quotient.inductionOn a fun a =>
  Quotient.sound ((a2.tensor_comm _ _).trans (a2.tensor_one a.2))
 mul_one a := Quotient.inductionOn a fun a => Quotient.sound (a2.tensor_one a.2)
 mul_comm a b := Quotient.inductionOn₂ a b fun a b => Quotient.sound (a2.tensor_comm a.2 b.2)
 zero_mul a := Quotient.inductionOn a fun a =>
  Quotient.sound ((a2.tensor_comm _ _).trans (a2.tensor_zero a.2))
 mul_zero a := Quotient.inductionOn a fun a => Quotient.sound (a2.tensor_zero a.2)
 left_distrib a b c := Quotient.inductionOn₃ a b c fun a b c =>
  Quotient.sound (a2.tensor_dsum a.2 b.2 c.2)
 right_distrib a b c := Quotient.inductionOn₃ a b c fun a b c =>
  Quotient.sound ((a2.tensor_comm _ _).trans
   ((a2.tensor_dsum c.2 a.2 b.2).trans ((a2.tensor_comm c.2 a.2).ds (a2.tensor_comm c.2 b.2))))
def v3 (X : Type) [TS X] : Setoid (g9 X × g9 X) where
 r p q := ∃ c : g9 X, p.1 + q.2 + c = q.1 + p.2 + c
 iseqv :=
  { refl := fun _ => ⟨0, rfl⟩
    symm := fun ⟨c, hc⟩ => ⟨c, hc.symm⟩
    trans := fun {p q r} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
     ⟨q.2 + c₁ + c₂, by
       calc p.1 + r.2 + (q.2 + c₁ + c₂) = (p.1 + q.2 + c₁) + r.2 + c₂ := by ring
        _ = q.1 + p.2 + c₁ + r.2 + c₂ := by rw [h₁]
        _ = (q.1 + r.2 + c₂) + p.2 + c₁ := by ring
        _ = (r.1 + q.2 + c₂) + p.2 + c₁ := by rw [h₂]
        _ = r.1 + p.2 + (q.2 + c₁ + c₂) := by ring⟩ }
def K0 (X : Type) [TS X] : Type := Quotient (v3 X)
private instance instZeroK0 (X : Type) [TS X] : Zero (K0 X) := ⟨Quotient.mk _ (0, 0)⟩
private instance instAddK0 (X : Type) [TS X] : Add (K0 X) :=
 ⟨Quotient.lift₂ (fun p q => Quotient.mk (v3 X) (p.1 + q.1, p.2 + q.2))
   fun p₁ q₁ p₂ q₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => Quotient.sound ⟨c₁ + c₂, by
    calc (p₁.1 + q₁.1) + (p₂.2 + q₂.2) + (c₁ + c₂)
          = (p₁.1 + p₂.2 + c₁) + (q₁.1 + q₂.2 + c₂) := by ring
     _ = (p₂.1 + p₁.2 + c₁) + (q₂.1 + q₁.2 + c₂) := by rw [h₁, h₂]
     _ = (p₂.1 + q₂.1) + (p₁.2 + q₁.2) + (c₁ + c₂) := by ring⟩⟩
private instance instNegK0 (X : Type) [TS X] : Neg (K0 X) :=
 ⟨Quotient.lift (fun p => Quotient.mk (v3 X) (p.2, p.1))
   fun p q ⟨c, h⟩ => Quotient.sound ⟨c, by
    calc p.2 + q.1 + c = q.1 + p.2 + c := by ring
     _ = p.1 + q.2 + c := h.symm
     _ = q.2 + p.1 + c := by ring⟩⟩
private instance instCommRingK0 (X : Type) [TS X] : CommRing (K0 X) where
 zero := 0
 add := (· + ·)
 neg := Neg.neg
 add_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound ⟨0, by ring⟩
 zero_add a := Quotient.inductionOn a fun _ => Quotient.sound ⟨0, by ring⟩
 add_zero a := Quotient.inductionOn a fun _ => Quotient.sound ⟨0, by ring⟩
 add_comm a b := Quotient.inductionOn₂ a b fun _ _ => Quotient.sound ⟨0, by ring⟩
 neg_add_cancel a := Quotient.inductionOn a fun _ => Quotient.sound ⟨0, by ring⟩
 nsmul := nsmulRec
 zsmul := zsmulRec
 one := Quotient.mk _ (1, 0)
 mul := Quotient.lift₂
  (fun p q => Quotient.mk (v3 X) (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1))
  fun p₁ q₁ p₂ q₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => Quotient.sound
   ⟨c₁ * (q₁.1 + q₁.2) + (p₂.1 + p₂.2) * c₂ +
      (p₂.1 * q₁.2 + p₂.2 * q₁.1 + p₂.1 * q₁.1 + p₂.2 * q₁.2), by
     have h1' := h₁.symm; have h2' := h₂.symm
     calc (p₁.1 * q₁.1 + p₁.2 * q₁.2) + (p₂.1 * q₂.2 + p₂.2 * q₂.1) +
           (c₁ * (q₁.1 + q₁.2) + (p₂.1 + p₂.2) * c₂ +
            (p₂.1 * q₁.2 + p₂.2 * q₁.1 + p₂.1 * q₁.1 + p₂.2 * q₁.2))
           = (p₁.1 + p₂.2 + c₁) * q₁.1 + (p₂.1 + p₁.2 + c₁) * q₁.2 +
            p₂.1 * (q₁.1 + q₂.2 + c₂) + p₂.2 * (q₂.1 + q₁.2 + c₂) := by ring
      _ = (p₂.1 + p₁.2 + c₁) * q₁.1 + (p₁.1 + p₂.2 + c₁) * q₁.2 +
       p₂.1 * (q₂.1 + q₁.2 + c₂) + p₂.2 * (q₁.1 + q₂.2 + c₂) :=
       congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
         (congrArg₂ (· + ·) (congrArg (· * q₁.1) h₁) (congrArg (· * q₁.2) h1'))
         (congrArg (p₂.1 * ·) h₂))
        (congrArg (p₂.2 * ·) h2')
      _ = (p₂.1 * q₂.1 + p₂.2 * q₂.2) + (p₁.1 * q₁.2 + p₁.2 * q₁.1) +
       (c₁ * (q₁.1 + q₁.2) + (p₂.1 + p₂.2) * c₂ +
        (p₂.1 * q₁.2 + p₂.2 * q₁.1 + p₂.1 * q₁.1 + p₂.2 * q₁.2)) := by ring⟩
 mul_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound ⟨0, by ring⟩
 one_mul a := Quotient.inductionOn a fun _ => Quotient.sound ⟨0, by ring⟩
 mul_one a := Quotient.inductionOn a fun _ => Quotient.sound ⟨0, by ring⟩
 mul_comm a b := Quotient.inductionOn₂ a b fun _ _ => Quotient.sound ⟨0, by ring⟩
 zero_mul a := Quotient.inductionOn a fun _ => Quotient.sound ⟨0, by ring⟩
 mul_zero a := Quotient.inductionOn a fun _ => Quotient.sound ⟨0, by ring⟩
 left_distrib a b c := Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound ⟨0, by ring⟩
 right_distrib a b c := Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound ⟨0, by ring⟩
def a1.k {X : Type} [TS X] {n : ℕ} (P : a1 X n) : K0 X :=
 Quotient.mk (v3 X) (Quotient.mk (i2 X) ⟨n, P⟩, 0)
lemma a2.ke {X : Type} [TS X] {m n : ℕ} {P : a1 X m} {Q : a1 X n} (h : a2 P Q) : P.k = Q.k := by
 unfold a1.k; exact congrArg (fun z => Quotient.mk (v3 X) (z, 0)) (Quotient.sound h)
lemma a1.k0_dsum {X : Type} [TS X] {m n : ℕ} (P : a1 X m) (Q : a1 X n) : (P.ds Q).k = P.k + Q.k :=
 Quotient.sound ⟨(0 : g9 X), by
  let a : g9 X := Quotient.mk (i2 X) ⟨m + n, P.ds Q⟩; let b : g9 X := Quotient.mk (i2 X) ⟨m, P⟩
  let c : g9 X := Quotient.mk (i2 X) ⟨n, Q⟩; let z : g9 X := 0
  change a + (z + z) + z = (b + c) + z + z; have hbc : b + c = a := rfl
  simp only [z, hbc, add_zero]⟩
lemma a1.k0_tensor {X : Type} [TS X] {m n : ℕ} (P : a1 X m) (Q : a1 X n) : (P.tn Q).k = P.k * Q.k :=
 Quotient.sound ⟨(0 : g9 X), by
  let pq : g9 X := Quotient.mk (i2 X) ⟨m * n, P.tn Q⟩; let p : g9 X := Quotient.mk (i2 X) ⟨m, P⟩
  let q : g9 X := Quotient.mk (i2 X) ⟨n, Q⟩; let z : g9 X := 0
  change pq + (p * z + z * q) + z = (p * q + z * z) + z + z; have hpq : p * q = pq := rfl
  simp only [z, hpq, mul_zero, zero_mul, add_zero]⟩
lemma a1.k0_zero {X : Type} [TS X] (n : ℕ) : (a1.zero X n).k = 0 := (a1.zero_equiv n 0).ke
lemma a1.k0_id_one {X : Type} [TS X] : (a1.id X 1).k = 1 := rfl
lemma a1.k0_id {X : Type} [TS X] : ∀ n : ℕ, (a1.id X n).k = (n : K0 X)
 | 0 => by rw [Nat.cast_zero]; exact (a1.zero_equiv 0 0).symm.trans (a2.uv ⟨fun _ => 0,
            cK⟩ ⟨fun _ => 0,
            cK⟩ (fun _ => by ext i; exact Fin.elim0 i) (fun _ =>
            by ext i; exact Fin.elim0 i)) |>.symm.ke
 | n + 1 => by
   have h : a1.id X (n + 1) = (a1.id X n).ds (a1.id X 1) := by
    apply a1.ext; intro x i j
    obtain ⟨i₁ | i₂, rfl⟩ := sSj i <;>
     obtain ⟨j₁ | j₂, rfl⟩ := sSj j <;>
     simp [a1.id, a1.ds, a0, oAp]
   rw [h, a1.k0_dsum, a1.k0_id n, a1.k0_id_one, Nat.cast_succ]
def K0.lift {X : Type} [TS X] {G : Type} [AddCommGroup G] (f : g9 X →+ G) : K0 X →+ G where
 toFun := Quotient.lift (fun p => f p.1 - f p.2) fun p q ⟨c, hc⟩ => by
  have h := congrArg f hc; rw [f.map_add, f.map_add, f.map_add, f.map_add] at h
  have h' : f p.1 + f q.2 + f c = f q.1 + f p.2 + f c := h
  have h'' : f p.1 + f q.2 = f q.1 + f p.2 := add_right_cancel h'
  calc f p.1 - f p.2 = f p.1 + f q.2 - (f p.2 + f q.2) := by abel
   _ = f q.1 + f p.2 - (f p.2 + f q.2) := by rw [h'']
   _ = f q.1 - f q.2 := by abel
 map_zero' := sub_self (f 0)
 map_add' a b := Quotient.inductionOn₂ a b fun p q => by
  change f (p.1 + q.1) - f (p.2 + q.2) = (f p.1 - f p.2) + (f q.1 - f q.2)
  rw [f.map_add, f.map_add]; abel
lemma K0.lift_k0 {X : Type} [TS X] {G : Type} [AddCommGroup G]
 (f : g9 X →+ G) {n : ℕ} (P : a1 X n) :
 K0.lift f P.k = f (Quotient.mk (i2 X) ⟨n, P⟩) := by
 change f _ - f 0 = f _; simp
def K0.mp {X Y : Type} [TS X] [TS Y] (f : C(Y, X)) : K0 X →+* K0 Y := let m : g9 X →+* g9 Y :=
  { toFun := Quotient.lift (fun a => Quotient.mk (i2 Y) ⟨a.1, a.2.pb f⟩)
     fun _ _ ⟨u, v, h1, h2, h3, h4, h5, h6⟩ => Quotient.sound
      ⟨u.comp f, v.comp f, fun y => h1 (f y), fun y => h2 (f y), fun y => h3 (f y),
        fun y => h4 (f y), fun y => h5 (f y), fun y => h6 (f y)⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun a b => Quotient.inductionOn₂ a b fun _ _ => rfl
    map_mul' := fun a b => Quotient.inductionOn₂ a b fun _ _ => rfl }
 { toFun := Quotient.lift (fun p => Quotient.mk (v3 Y) (m p.1, m p.2))
    fun _ _ ⟨c, hc⟩ => Quotient.sound ⟨m c, by
     have h := congrArg m hc; rwa [m.map_add, m.map_add, m.map_add, m.map_add] at h⟩
   map_zero' := rfl
   map_one' := rfl
   map_add' := fun a b => Quotient.inductionOn₂ a b fun p q =>
    Quotient.sound ⟨0, by simp only [m.map_add, add_zero]⟩
   map_mul' := fun a b => Quotient.inductionOn₂ a b fun p q =>
    Quotient.sound ⟨0, by simp only [m.map_add, m.map_mul, add_zero]⟩ }
lemma K0.map_k0 {X Y : Type} [TS X] [TS Y] (f : C(Y, X))
 {n : ℕ} (P : a1 X n) : K0.mp f P.k = (P.pb f).k := rfl
lemma K0.map_id {X : Type} [TS X] (a : K0 X) : K0.mp (ContinuousMap.id X) a = a :=
 Quotient.inductionOn a fun ⟨p, q⟩ => Quotient.inductionOn₂ p q fun ⟨_, _⟩ ⟨_, _⟩ => rfl
lemma K0.map_comp {X Y Z : Type} [TS X] [TS Y] [TS Z] (f : C(Y, X)) (g : C(Z, Y)) (a : K0 X) :
 K0.mp (f.comp g) a = K0.mp g (K0.mp f a) :=
 Quotient.inductionOn a fun ⟨p, q⟩ => Quotient.inductionOn₂ p q fun ⟨_, _⟩ ⟨_, _⟩ => rfl
lemma K0.exists_sub {X : Type} [TS X] (a : K0 X) :
 ∃ (m n : ℕ) (P : a1 X m) (Q : a1 X n), a = P.k - Q.k :=
 Quotient.inductionOn a fun ⟨p, q⟩ =>
  Quotient.inductionOn₂ p q fun ⟨m, P⟩ ⟨n, Q⟩ =>
   ⟨m, n, P, Q, Quotient.sound ⟨0, by
     let pm : g9 X := Quotient.mk (i2 X) ⟨m, P⟩; let qm : g9 X := Quotient.mk (i2 X) ⟨n, Q⟩
     show pm + (0 + qm) + 0 = (pm + 0) + qm + 0
     simp only [add_zero, zero_add]⟩⟩
lemma u3 {n : ℕ} (A B : Q_ n) (h : A * B = 1) : IsUnit A := (iUd A).mpr (isUnit_iff_exists_inv.mpr
  ⟨B.det, by rw [← det_mul, h, det_one]⟩)
lemma i0 {X : Type} [TS X] {a b c : ℕ} {f : X → M_ a b} {g : X → M_ b c}
 (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x * g x) :=
 cMt fun i j => by
  simp only [mAp]
  exact continuous_finsetSum _ fun k _ => ((cAA i k).comp hf).mul ((cAA k j).comp hg)
def b6 (m : ℕ) : Q_ (m * m) := Matrix.reindex fP fP fun p q : Fin m × Fin m =>
  if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
lemma A9 (m : ℕ) : b6 m * b6 m = 1 := by
 ext i j; obtain ⟨⟨i₁, i₂⟩, rfl⟩ := pSj i
 obtain ⟨⟨j₁, j₂⟩, rfl⟩ := pSj j; rw [mAp, ← fP.sum_comp, oAp]
 have hiff : fP (i₁, i₂) = fP (j₁, j₂) ↔ i₁ = j₁ ∧ i₂ = j₂ := by
  rw [fP.injective.eq_iff, Prod.mk.injEq]
 rw [if_congr hiff rfl rfl]
 have hfl : ∀ a b c d : Fin m, b6 m (fP (a, b)) (fP (c, d)) =
  if a = d ∧ b = c then 1 else 0 := fun a b c d => by
  unfold b6
  change (if (fP.symm (fP (a, b))).1 = (fP.symm (fP (c, d))).2 ∧ (fP.symm (fP (a, b))).2 =
   (fP.symm (fP (c, d))).1 then (1 : ℂ) else 0) = _
  rw [pSa, pSa]
 have hsum : (∑ x : Fin m × Fin m, b6 m (fP (i₁, i₂)) (fP x) * b6 m (fP x) (fP (j₁, j₂))) =
  ∑ x : Fin m × Fin m, (if i₁ = x.2 ∧ i₂ = x.1 then (1 : ℂ) else 0) *
   (if x.1 = j₂ ∧ x.2 = j₁ then 1 else 0) :=
  sCg rfl fun ⟨a, b⟩ _ => by rw [hfl, hfl]
 rw [hsum, s1_ (i₂, i₁)]
 · by_cases h : i₁ = j₁ ∧ i₂ = j₂
   · rcases h with ⟨rfl, rfl⟩; simp
   · have h' : ¬ (i₂ = j₂ ∧ i₁ = j₁) := fun ⟨a, b⟩ => h ⟨b, a⟩; simp [h, h']
 · rintro ⟨k₁, k₂⟩ _ hne
   by_cases h : i₁ = k₂ ∧ i₂ = k₁
   · exact fEl (hne (Prod.ext h.2.symm h.1.symm))
   · simp [h]
 · intro h; exact fEl (h (mU _))
lemma q8 {m n : ℕ} (A : M_ m n) : a7 A A * b6 n = b6 m * a7 A A := by
 ext i j; simp only [a7, b6, mAp, rAp, bAp, Matrix.kroneckerMap_apply]; rw [← fP.sum_comp]
 conv_rhs => rw [← fP.sum_comp]
 simp only [pSa]; rcases hsi : fP.symm i with ⟨i₁, i₂⟩; rcases hsj : fP.symm j with ⟨j₁, j₂⟩
 have hL : (∑ x : Fin n × Fin n, A i₁ x.1 * A i₂ x.2 *
  (if x.1 = j₂ ∧ x.2 = j₁ then (1 : ℂ) else 0)) = A i₁ j₂ * A i₂ j₁ := by
  rw [s1_ (j₂, j₁)]
  · simp
  · rintro ⟨a, b⟩ _ hne
    by_cases h : a = j₂ ∧ b = j₁
    · exact fEl (hne (Prod.ext h.1 h.2))
    · simp [h]
  · intro h; exact fEl (h (mU _))
 have hR : (∑ x : Fin m × Fin m, (if i₁ = x.2 ∧ i₂ = x.1 then (1 : ℂ) else 0) *
  (A x.1 j₁ * A x.2 j₂)) = A i₂ j₁ * A i₁ j₂ := by
  rw [s1_ (i₂, i₁)]
  · simp
  · rintro ⟨a, b⟩ _ hne
    by_cases h : i₁ = b ∧ i₂ = a
    · exact fEl (hne (Prod.ext h.2.symm h.1.symm))
    · simp [h]
  · intro h; exact fEl (h (mU _))
 have hi : i = fP (i₁, i₂) := (fP.eq_symm_apply.mp hsi.symm).symm
 have hj : j = fP (j₁, j₂) := (fP.eq_symm_apply.mp hsj.symm).symm; subst hi hj
 have hfl : ∀ {k : ℕ} (p q : Fin k × Fin k), b6 k (fP p) (fP q) =
   if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := fun p q => by
  change (if (fP.symm (fP p)).1 = (fP.symm (fP q)).2 ∧ (fP.symm (fP p)).2 =
   (fP.symm (fP q)).1 then (1 : ℂ) else 0) = _
  rw [pSa, pSa]
 have hc1 : ∀ a b, A i₁ a * A i₂ b * b6 n (fP (a, b)) (fP (j₁, j₂)) =
  A i₁ a * A i₂ b * if a = j₂ ∧ b = j₁ then 1 else 0 :=
  fun a b => by rw [hfl (a, b) (j₁, j₂)]
 have hc2 : ∀ a b, b6 m (fP (i₁, i₂)) (fP (a, b)) *
  (A a j₁ * A b j₂) = (if i₁ = b ∧ i₂ = a then 1 else 0) * (A a j₁ * A b j₂) :=
  fun a b => by rw [hfl (i₁, i₂) (a, b)]
 exact ((sCg rfl fun ⟨a, b⟩ _ => hc1 a b).trans hL).trans
  ((mul_comm _ _).trans ((sCg rfl fun ⟨a, b⟩ _ => hc2 a b).trans hR).symm)
def a1.aq {X : Type} [TS X] {m : ℕ} (P : a1 X m) : a1 X (m * m) where
 mt := ⟨fun x => (2⁻¹ : ℂ) • (a7 (P.mt x) (P.mt x) * (1 - b6 m)),
  cMt fun i j => by
   simp only [smA, sEM, mAp]
   exact cK.mul (continuous_finsetSum _ fun k _ => ((cAA i k).comp (e6 P.mt.2 P.mt.2)).mul cK)⟩
 im x := by
  have hP : a7 (P.mt x) (P.mt x) * a7 (P.mt x) (P.mt x) = a7 (P.mt x) (P.mt x) := by rw [j5, P.im x]
  have hC := q8 (P.mt x)
  have hF : (1 - b6 m) * (1 - b6 m) = (2 : ℂ) • (1 - b6 m) := by
   simp only [mul_sub, sub_mul, mul_one, one_mul, A9, two_smul]; abel
  change ((2⁻¹ : ℂ) • (a7 (P.mt x) (P.mt x) * (1 - b6 m))) *
   ((2⁻¹ : ℂ) • (a7 (P.mt x) (P.mt x) * (1 - b6 m))) =
   (2⁻¹ : ℂ) • (a7 (P.mt x) (P.mt x) * (1 - b6 m))
  rw [smM, mSm, smul_smul]
  have hmid : a7 (P.mt x) (P.mt x) * (1 - b6 m) * (a7 (P.mt x) (P.mt x) * (1 - b6 m)) =
   (2 : ℂ) • (a7 (P.mt x) (P.mt x) * (1 - b6 m)) := by
   have hcomm : (1 - b6 m) * a7 (P.mt x) (P.mt x) =
    a7 (P.mt x) (P.mt x) * (1 - b6 m) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hC]
   calc a7 (P.mt x) (P.mt x) * (1 - b6 m) *
         (a7 (P.mt x) (P.mt x) * (1 - b6 m))
         = a7 (P.mt x) (P.mt x) * ((1 - b6 m) * a7 (P.mt x) (P.mt x)) *
          (1 - b6 m) := by simp only [mA]
    _ = (a7 (P.mt x) (P.mt x) * a7 (P.mt x) (P.mt x)) *
     ((1 - b6 m) * (1 - b6 m)) := by
     rw [hcomm]; simp only [mA]
    _ = (2 : ℂ) • (a7 (P.mt x) (P.mt x) * (1 - b6 m)) := by
     rw [hP, hF, mSm]
  rw [hmid, smul_smul]; congr 1; norm_num
lemma a2.aq {X : Type} [TS X] {m n : ℕ} {P : a1 X m} {Q : a1 X n} (h : a2 P Q) : a2 P.aq Q.aq := by
 rcases h with ⟨u, v, huv, hvu, _, _, _, _⟩
 refine a2.uv
  ⟨fun x => (2⁻¹ : ℂ) • (a7 (u x) (u x) * (1 - b6 n)),
    cMt fun i j => by
     simp only [smA, sEM, mAp]
     exact cK.mul (continuous_finsetSum _ fun k _ => ((cAA i k).comp (e6 u.2 u.2)).mul cK)⟩
  ⟨fun x => (2⁻¹ : ℂ) • (a7 (v x) (v x) * (1 - b6 m)),
    cMt fun i j => by
     simp only [smA, sEM, mAp]
     exact cK.mul (continuous_finsetSum _ fun k _ => ((cAA i k).comp (e6 v.2 v.2)).mul cK)⟩
  (fun x => ?_) (fun x => ?_)
 · have hcomm : (1 - b6 n) * a7 (v x) (v x) =
    a7 (v x) (v x) * (1 - b6 m) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, oM, mO, q8]
   have hF : (1 - b6 m) * (1 - b6 m) = (2 : ℂ) • (1 - b6 m) := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, A9, two_smul]; abel
   change ((2⁻¹ : ℂ) • (a7 (u x) (u x) * (1 - b6 n))) *
    ((2⁻¹ : ℂ) • (a7 (v x) (v x) * (1 - b6 m))) =
    (2⁻¹ : ℂ) • (a7 (P.mt x) (P.mt x) * (1 - b6 m))
   rw [smM, mSm, smul_smul]
   have : a7 (u x) (u x) * (1 - b6 n) * (a7 (v x) (v x) * (1 - b6 m)) =
    (2 : ℂ) • (a7 (P.mt x) (P.mt x) * (1 - b6 m)) := by
    calc a7 (u x) (u x) * (1 - b6 n) * (a7 (v x) (v x) * (1 - b6 m))
          = (a7 (u x) (u x) * a7 (v x) (v x)) *
           ((1 - b6 m) * (1 - b6 m)) := by
           calc a7 (u x) (u x) * (1 - b6 n) * (a7 (v x) (v x) * (1 - b6 m))
                 = a7 (u x) (u x) * ((1 - b6 n) * a7 (v x) (v x)) * (1 - b6 m) := by simp only [mA]
            _ = _ := by rw [hcomm]; simp only [mA]
     _ = (2 : ℂ) • (a7 (P.mt x) (P.mt x) * (1 - b6 m)) := by
      rw [j5, huv x, hF, mSm]
   rw [this, smul_smul]; congr 1; norm_num
 · have hcomm : (1 - b6 m) * a7 (u x) (u x) =
    a7 (u x) (u x) * (1 - b6 n) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, oM, mO, q8]
   have hF : (1 - b6 n) * (1 - b6 n) = (2 : ℂ) • (1 - b6 n) := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, A9, two_smul]; abel
   change ((2⁻¹ : ℂ) • (a7 (v x) (v x) * (1 - b6 m))) *
    ((2⁻¹ : ℂ) • (a7 (u x) (u x) * (1 - b6 n))) =
    (2⁻¹ : ℂ) • (a7 (Q.mt x) (Q.mt x) * (1 - b6 n))
   rw [smM, mSm, smul_smul]
   have : a7 (v x) (v x) * (1 - b6 m) * (a7 (u x) (u x) * (1 - b6 n)) =
    (2 : ℂ) • (a7 (Q.mt x) (Q.mt x) * (1 - b6 n)) := by
    calc a7 (v x) (v x) * (1 - b6 m) * (a7 (u x) (u x) * (1 - b6 n))
          = (a7 (v x) (v x) * a7 (u x) (u x)) *
           ((1 - b6 n) * (1 - b6 n)) := by
           calc a7 (v x) (v x) * (1 - b6 m) * (a7 (u x) (u x) * (1 - b6 n))
                 = a7 (v x) (v x) * ((1 - b6 m) * a7 (u x) (u x)) * (1 - b6 n) := by simp only [mA]
            _ = _ := by rw [hcomm]; simp only [mA]
     _ = (2 : ℂ) • (a7 (Q.mt x) (Q.mt x) * (1 - b6 n)) := by
      rw [j5, hvu x, hF, mSm]
   rw [this, smul_smul]; congr 1; norm_num
lemma s8 {X : Type} [TS X] {k : ℕ} (R : a1 X k) (x : X) (a b c d : Fin k) :
 R.aq.mt x (fP (a, b)) (fP (c, d)) =
  (2⁻¹ : ℂ) * (R.mt x a c * R.mt x b d - R.mt x a d * R.mt x b c) := by
 change ((2⁻¹ : ℂ) • (a7 (R.mt x) (R.mt x) * (1 - b6 k))) (fP (a, b)) (fP (c, d)) = _
 rw [smA, sEM, Matrix.mul_sub, mO, sAp]; congr 2
 · simp [a7]
 · rw [mAp, ← fP.sum_comp]
   rw [s1_ (d, c)]
   · have hf0 : b6 k (fP (d, c)) (fP (c, d)) = 1 := by
      change (if (fP.symm (fP (d, c))).1 = (fP.symm (fP (c, d))).2 ∧ (fP.symm (fP (d, c))).2 =
       (fP.symm (fP (c, d))).1 then (1 : ℂ) else 0) = 1
      simp only [pSa, and_self, ↓reduceIte]
     rw [hf0, mul_one]; simp [a7]
   · rintro ⟨p, q⟩ _ hne
     have hf0 : b6 k (fP (p, q)) (fP (c, d)) = 0 := by
      change (if (fP.symm (fP (p, q))).1 = (fP.symm (fP (c, d))).2 ∧ (fP.symm (fP (p, q))).2 =
       (fP.symm (fP (c, d))).1 then (1 : ℂ) else 0) = 0
      simp only [pSa]; exact if_neg fun h : p = d ∧ q = c => hne (Prod.ext h.1 h.2)
     rw [hf0, mul_zero]
   · intro h; exact fEl (h (mU _))
lemma a1.altSq_dsum {X : Type} [TS X] {m n : ℕ} (P : a1 X m) (Q : a1 X n) :
 a2 (P.ds Q).aq ((P.aq.ds Q.aq).ds (P.tn Q)) := by
 let eIn : ((Fin m ⊕ Fin n) × (Fin m ⊕ Fin n)) ≃ Fin ((m + n) * (m + n)) :=
  (Equiv.prodCongr fS fS).trans fP
 let eOut : ((Fin m × Fin m) ⊕ (Fin n × Fin n)) ⊕ (Fin m × Fin n) ≃ Fin (m * m + n * n + m * n) :=
  (Equiv.sumCongr
   ((Equiv.sumCongr fP fP).trans fS)
   fP).trans fS
 let u0 : X → ((Fin m ⊕ Fin n) × (Fin m ⊕ Fin n)) →
  (((Fin m × Fin m) ⊕ (Fin n × Fin n)) ⊕ (Fin m × Fin n)) → ℂ
  | x, (Sum.inl a, Sum.inl b), Sum.inl (Sum.inl (c, d)) =>
     P.aq.mt x (fP (a, b)) (fP (c, d))
  | x, (Sum.inr a, Sum.inr b), Sum.inl (Sum.inr (c, d)) =>
     Q.aq.mt x (fP (a, b)) (fP (c, d))
  | x, (Sum.inl a, Sum.inr b), Sum.inr (c, d) => (2⁻¹ : ℂ) * (P.mt x a c * Q.mt x b d)
  | x, (Sum.inr b, Sum.inl a), Sum.inr (c, d) => -((2⁻¹ : ℂ) * (P.mt x a c * Q.mt x b d))
  | _, _, _ => 0
 let v0 : X → (((Fin m × Fin m) ⊕ (Fin n × Fin n)) ⊕ (Fin m × Fin n)) →
  ((Fin m ⊕ Fin n) × (Fin m ⊕ Fin n)) → ℂ
  | x, Sum.inl (Sum.inl (a, b)), (Sum.inl c, Sum.inl d) =>
     P.aq.mt x (fP (a, b)) (fP (c, d))
  | x, Sum.inl (Sum.inr (a, b)), (Sum.inr c, Sum.inr d) =>
     Q.aq.mt x (fP (a, b)) (fP (c, d))
  | x, Sum.inr (a, b), (Sum.inl c, Sum.inr d) => P.mt x a c * Q.mt x b d
  | x, Sum.inr (a, b), (Sum.inr d, Sum.inl c) => -(P.mt x a c * Q.mt x b d)
  | _, _, _ => 0
 have hu : Continuous (fun x i j => u0 x (eIn.symm i) (eOut.symm j)) := by
  refine cMt fun i j => ?_
  rcases eIn.symm i with ⟨a | a, b | b⟩ <;>
   rcases eOut.symm j with (⟨c, d⟩ | ⟨c, d⟩) | ⟨c, d⟩ <;> dsimp only [u0] <;> fun_prop
 have hv : Continuous (fun x i j => v0 x (eOut.symm i) (eIn.symm j)) := by
  refine cMt fun i j => ?_
  rcases eOut.symm i with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩ <;>
   rcases eIn.symm j with ⟨c | c, d | d⟩ <;> dsimp only [v0] <;> fun_prop
 have prodSum : ∀ {p q : ℕ} (A : a1 X p) (B : a1 X q) (x : X) (a c : Fin p) (b d : Fin q),
  (∑ x₁ : Fin p, ∑ x₂ : Fin q, (A.mt x a x₁ * B.mt x b x₂) *
   (A.mt x x₁ c * B.mt x x₂ d)) = A.mt x a c * B.mt x b d := by
  intro p q A B x a c b d
  have hA : (∑ x₁, A.mt x a x₁ * A.mt x x₁ c) = A.mt x a c := by
   simpa [mAp] using congrFun (congrFun (A.im x) a) c
  have hB : (∑ x₂, B.mt x b x₂ * B.mt x x₂ d) = B.mt x b d := by
   simpa [mAp] using congrFun (congrFun (B.im x) b) d
  rw [← hA, ← hB, sum_mul]
  exact sCg rfl fun x₁ _ => by
   rw [mul_sum]; exact sCg rfl fun x₂ _ => by ring
 have altIdem : ∀ {k : ℕ} (R : a1 X k) (x : X) (a b c d : Fin k), (∑ p : Fin k, ∑ q : Fin k,
   R.aq.mt x (fP (a, b)) (fP (p, q)) * R.aq.mt x (fP (p, q)) (fP (c, d))) =
   R.aq.mt x (fP (a, b)) (fP (c, d)) := by
  intro k R x a b c d; have h := congrFun (congrFun (R.aq.im x) (fP (a, b))) (fP (c, d))
  rw [mAp, ← fP.sum_comp, sPT] at h; exact h
 have dsumEntry : ∀ (x : X) (s t : Fin m ⊕ Fin n), (P.ds Q).mt x (fS s) (fS t) =
   fromBlocks (P.mt x) 0 0 (Q.mt x) s t := fun _ _ _ => by
  simp [a1.ds, a0]
 refine a2.uv ⟨_, hu⟩ ⟨_, hv⟩ (fun x => ?_) (fun x => ?_)
 · refine Matrix.ext fun i' j' => ?_
   obtain ⟨⟨s₁, s₂⟩, rfl⟩ := eIn.surjective i'; obtain ⟨⟨t₁, t₂⟩, rfl⟩ := eIn.surjective j'
   change (∑ k, u0 x (eIn.symm (eIn (s₁, s₂))) (eOut.symm k) *
    v0 x (eOut.symm k) (eIn.symm (eIn (t₁, t₂)))) =
    (P.ds Q).aq.mt x (fP (fS s₁, fS s₂)) (fP (fS t₁, fS t₂))
   rw [eIn.symm_apply_apply, eIn.symm_apply_apply, ← eOut.sum_comp, s8,
    dsumEntry, dsumEntry, dsumEntry, dsumEntry]
   simp only [eOut.symm_apply_apply, sST, sPT]; have hps := prodSum P Q x
   have hps' : ∀ (a c : Fin m) (b d : Fin n),
    (∑ x₁, ∑ x₂, P.mt x a x₁ * Q.mt x b x₂ * (P.mt x x₁ c * Q.mt x x₂ d)) =
     P.mt x a c * Q.mt x b d := hps
   have hps2 : ∀ (b d : Fin n) (a c : Fin m),
    (∑ x₁, ∑ x₂, P.mt x a x₁ * Q.mt x b x₂ * (P.mt x x₁ c * Q.mt x x₂ d)) =
     Q.mt x b d * P.mt x a c := fun b d a c => (hps a c b d).trans (mul_comm _ _)
   have h1 : ∀ (a c : Fin m) (b d : Fin n),
    (∑ x₁, ∑ x₂, (2⁻¹ : ℂ) * (P.mt x a x₁ * Q.mt x b x₂) * (P.mt x x₁ c * Q.mt x x₂ d)) =
     (2⁻¹ : ℂ) * (P.mt x a c * Q.mt x b d) := fun a c b d => by
    rw [← hps' a c b d, mul_sum]
    exact sCg rfl fun x₁ _ => by
     rw [mul_sum]; exact sCg rfl fun x₂ _ => by ring
   have h2 : ∀ (a d : Fin m) (b c : Fin n),
    (∑ x₁, ∑ x₂, (2⁻¹ : ℂ) * (P.mt x a x₁ * Q.mt x b x₂) * -(P.mt x x₁ d * Q.mt x x₂ c)) =
     (2⁻¹ : ℂ) * -(P.mt x a d * Q.mt x b c) := fun a d b c => by
    rw [mul_neg, ← h1 a d b c, ← Finset.sum_neg_distrib]
    exact sCg rfl fun x₁ _ => by
     rw [← Finset.sum_neg_distrib]; exact sCg rfl fun x₂ _ => by ring
   have h3 : ∀ (a : Fin n) (b c : Fin m) (d : Fin n),
    (∑ x₁, ∑ x₂, -((2⁻¹ : ℂ) * (P.mt x b x₁ * Q.mt x a x₂)) *
     (P.mt x x₁ c * Q.mt x x₂ d)) =
     (2⁻¹ : ℂ) * -(Q.mt x a d * P.mt x b c) := fun a b c d => by
    rw [mul_comm (Q.mt x a d), mul_neg, ← h1 b c a d, ← Finset.sum_neg_distrib]
    exact sCg rfl fun x₁ _ => by
     rw [← Finset.sum_neg_distrib]; exact sCg rfl fun x₂ _ => by ring
   have h4 : ∀ (a c : Fin n) (b d : Fin m),
    (∑ x₁, ∑ x₂, -((2⁻¹ : ℂ) * (P.mt x b x₁ * Q.mt x a x₂)) *
     -(P.mt x x₁ d * Q.mt x x₂ c)) =
     (2⁻¹ : ℂ) * (Q.mt x a c * P.mt x b d) := fun a c b d => by
    rw [mul_comm (Q.mt x a c), ← h1 b d a c]; exact sCg rfl fun x₁ _ => sCg rfl fun x₂ _ => by ring
   rcases s₁ with a | a <;> rcases s₂ with b | b <;>
    rcases t₁ with c | c <;> rcases t₂ with d | d <;>
    simp only [u0, v0, fB1, fB2, fB3, fB4, zAp,
     mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self,
     sum_const_zero]
   · exact (altIdem P x a b c d).trans (s8 P x a b c d)
   · exact h1 a c b d
   · exact h2 a d b c
   · exact h3 a b c d
   · exact h4 a c b d
   · exact (altIdem Q x a b c d).trans (s8 Q x a b c d)
 · refine Matrix.ext fun i' j' => ?_
   obtain ⟨s, rfl⟩ := eOut.surjective i'; obtain ⟨t, rfl⟩ := eOut.surjective j'
   change (∑ k, v0 x (eOut.symm (eOut s)) (eIn.symm k) * u0 x (eIn.symm k) (eOut.symm (eOut t))) =
    ((P.aq.ds Q.aq).ds (P.tn Q)).mt x (eOut s) (eOut t)
   rw [eOut.symm_apply_apply, eOut.symm_apply_apply, ← eIn.sum_comp]
   simp only [eIn.symm_apply_apply, sPT, sST]; have hps := prodSum P Q x
   have hR0 : ∀ s' t', ((P.aq.ds Q.aq).ds (P.tn Q)).mt x (eOut s') (eOut t') =
    match s', t' with
    | Sum.inl (Sum.inl p), Sum.inl (Sum.inl q) =>
       P.aq.mt x (fP p) (fP q)
    | Sum.inl (Sum.inr p), Sum.inl (Sum.inr q) =>
       Q.aq.mt x (fP p) (fP q)
    | Sum.inr p, Sum.inr q => P.mt x p.1 q.1 * Q.mt x p.2 q.2
    | _, _ => 0 := by
    rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) ((⟨c, d⟩ | ⟨c, d⟩) | ⟨c, d⟩) <;>
     simp [eOut, a1.ds, a1.tn, a0, a7]
   rw [hR0]
   rcases s with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩ <;>
    rcases t with (⟨c, d⟩ | ⟨c, d⟩) | ⟨c, d⟩
   · simp only [v0, u0, mul_zero, add_zero, sum_const_zero]
     exact altIdem P x a b c d
   · simp [v0, u0]
   · simp [v0, u0]
   · simp [v0, u0]
   · simp only [v0, u0, mul_zero, zero_add, sum_const_zero]
     exact altIdem Q x a b c d
   · simp [v0, u0]
   · simp [v0, u0]
   · simp [v0, u0]
   · dsimp only [u0, v0]
     simp only [mul_zero, add_zero, zero_add, sum_const_zero, mul_neg, neg_mul, neg_neg]
     have e1 : (∑ x₁, ∑ x₂, P.mt x a x₁ * Q.mt x b x₂ * ((2⁻¹ : ℂ) * (P.mt x x₁ c * Q.mt x x₂ d))) =
      (2⁻¹ : ℂ) * (P.mt x a c * Q.mt x b d) := by
      rw [← hps a c b d, mul_sum]
      exact sCg rfl fun x₁ _ => by
       rw [mul_sum]; exact sCg rfl fun x₂ _ => by ring
     have e2 : (∑ x₁, ∑ x₂, (2⁻¹ : ℂ) * (P.mt x a x₂ * Q.mt x b x₁) * (P.mt x x₂ c * Q.mt x x₁ d)) =
      (2⁻¹ : ℂ) * (P.mt x a c * Q.mt x b d) := by
      rw [sum_comm, ← e1]; exact sCg rfl fun x₁ _ => sCg rfl fun x₂ _ => by ring
     have e1' : (∑ x₁, ∑ x₂, (2⁻¹ : ℂ) * (P.mt x a x₁ * Q.mt x b x₂) *
      (P.mt x x₁ c * Q.mt x x₂ d)) =
      (2⁻¹ : ℂ) * (P.mt x a c * Q.mt x b d) := by
      rw [← e1]; exact sCg rfl fun x₁ _ => sCg rfl fun x₂ _ => by ring
     have e1a : (∑ x₁, ∑ x₂, P.mt x a x₁ * Q.mt x b x₂ *
      ((2⁻¹ : ℂ) * (P.mt x x₁ c * Q.mt x x₂ d))) =
      (2⁻¹ : ℂ) * (P.mt x a c * Q.mt x b d) :=
      (sCg rfl fun _ _ => sCg rfl fun _ _ => by ring).trans e1'
     have e2a : (∑ x₂, ∑ x₁, P.mt x a x₁ * Q.mt x b x₂ *
      ((2⁻¹ : ℂ) * (P.mt x x₁ c * Q.mt x x₂ d))) =
      (2⁻¹ : ℂ) * (P.mt x a c * Q.mt x b d) := by
      rw [sum_comm]; exact e1a
     rw [e1a, e2a]; ring
def H0 (X : Type) [TS X] : g9 X →+ K0 X where
 toFun := Quotient.lift (fun a => a.2.k * a.2.k - 2 * a.2.aq.k) fun a b h => by rw [h.ke, h.aq.ke]
 map_zero' := by
  change (a1.zero X 0).k * (a1.zero X 0).k - 2 * (a1.zero X 0).aq.k = 0
  have hz : (a1.zero X 0).aq = a1.zero X 0 := a1.ext fun _ i _ => Fin.elim0 i
  rw [hz, a1.k0_zero]; ring
 map_add' a b := Quotient.inductionOn₂ a b fun a b => by
  change (a.2.ds b.2).k * (a.2.ds b.2).k - 2 * (a.2.ds b.2).aq.k =
   (a.2.k * a.2.k - 2 * a.2.aq.k) + (b.2.k * b.2.k - 2 * b.2.aq.k)
  rw [(a1.altSq_dsum a.2 b.2).ke, a1.k0_dsum, a1.k0_dsum, a1.k0_dsum, a1.k0_tensor]; ring
def r6 (X : Type) [TS X] : K0 X →+ K0 X := K0.lift (H0 X)
lemma G9 {X : Type} [TS X] {n : ℕ} (P : a1 X n) : r6 X P.k = P.k * P.k - 2 * P.aq.k :=
 K0.lift_k0 (H0 X) P
lemma a1.altSq_eq_zero_of_rank_le_one {X : Type} [TS X] {n : ℕ} (P : a1 X n)
 (hrk : ∀ x : X, ∃ a b : Fin n → ℂ, ∀ i j, P.mt x i j = a i * b j) :
 P.aq = a1.zero X (n * n) := a1.ext fun x i j => by
 obtain ⟨a, b, hab⟩ := hrk x; obtain ⟨⟨i₁, i₂⟩, rfl⟩ := pSj i
 obtain ⟨⟨j₁, j₂⟩, rfl⟩ := pSj j; rw [s8, hab, hab, hab, hab]; change (2⁻¹ : ℂ) * _ = 0; ring
lemma f8 {X : Type} [TS X] {n : ℕ} (P : a1 X n)
 (hrk : ∀ x : X, ∃ a b : Fin n → ℂ, ∀ i j, P.mt x i j = a i * b j) :
 r6 X P.k = P.k * P.k := by
 rw [G9, P.altSq_eq_zero_of_rank_le_one hrk, a1.k0_zero]; ring
section Homotopy
def a9 {m n : ℕ} (A : M_ m n) : ℝ := ∑ i, ∑ j, ‖A i j‖
lemma g1 {m n : ℕ} (A : M_ m n) : 0 ≤ a9 A :=
 Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
lemma x9 {m n : ℕ} : a9 (0 : M_ m n) = 0 := by
 simp [a9]
lemma g5 {X : Type} [TS X] {m n : ℕ} {f : X → M_ m n} (hf : Continuous f) :
 Continuous (fun x => a9 (f x)) := by
 unfold a9; fun_prop
lemma D7 {m n : ℕ} (A B : M_ m n) : a9 (A + B) ≤ a9 A + a9 B := by
 unfold a9; rw [← sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_
 rw [← sum_add_distrib]; exact Finset.sum_le_sum fun j _ => norm_add_le (A i j) (B i j)
lemma z0 {m n : ℕ} (A B : M_ m n) : a9 (A - B) ≤ a9 A + a9 B := by
 unfold a9; rw [← sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_
 rw [← sum_add_distrib]; exact Finset.sum_le_sum fun j _ => norm_sub_le (A i j) (B i j)
lemma q4 {m n : ℕ} (c : ℂ) (A : M_ m n) : a9 (c • A) = ‖c‖ * a9 A := by
 unfold a9; simp only [smA, sEM, norm_mul, ← mul_sum]
lemma F6 {m n : ℕ} (A : M_ m n) (i : Fin m) (j : Fin n) : ‖A i j‖ ≤ a9 A := by
 calc ‖A i j‖ ≤ ∑ k, ‖A i k‖ :=
       Finset.single_le_sum (fun k _ => norm_nonneg (A i k)) (mU j)
  _ ≤ a9 A :=
   Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun k _ => norm_nonneg (A r k)) (mU i)
lemma y1 {m n : ℕ} (A : M_ m n) (v : Fin n → ℂ) : (∑ i, ‖A.mulVec v i‖) ≤ a9 A * (∑ j, ‖v j‖) := by
 calc ∑ i, ‖A.mulVec v i‖
       ≤ ∑ i, ∑ j, ‖A i j‖ * ‖v j‖ := Finset.sum_le_sum fun i _ => by
        simpa only [mulVec, dotProduct, norm_mul] using norm_sum_le univ (fun j => A i j * v j)
  _ = ∑ j, (∑ i, ‖A i j‖) * ‖v j‖ := by
   rw [sum_comm]; simp only [sum_mul]
  _ ≤ ∑ j, a9 A * ‖v j‖ := Finset.sum_le_sum fun j _ => by
   refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
   unfold a9
   exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun k _ => norm_nonneg (A i k)) (mU j)
  _ = a9 A * (∑ j, ‖v j‖) := by rw [← mul_sum]
lemma n9 {l m n : ℕ} (A : M_ l m) (B : M_ m n) : a9 (A * B) ≤ a9 A * a9 B := by
 unfold a9; rw [sum_comm]
 calc ∑ j, ∑ i, ‖(A * B) i j‖
       = ∑ j, ∑ i, ‖A.mulVec (fun k => B k j) i‖ := rfl
  _ ≤ ∑ j, (∑ i, ∑ k, ‖A i k‖) * (∑ k, ‖B k j‖) :=
   Finset.sum_le_sum fun j _ => y1 A (fun k => B k j)
  _ = (∑ i, ∑ k, ‖A i k‖) * (∑ k, ∑ j, ‖B k j‖) := by
   rw [← mul_sum, sum_comm (f := fun k j => ‖B k j‖)]
lemma i7 {n : ℕ} {M : Q_ n} (hinj : ∀ v : Fin n → ℂ, M.mulVec v = 0 → v = 0) : IsUnit M := by
 refine (iUd M).mpr (isUnit_iff_ne_zero.mpr fun hd => ?_)
 obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd; exact hvne (hinj v hv0)
lemma k6 {n : ℕ} {A : Q_ n} (h : a9 A < 1) : IsUnit (1 - A) := by
 refine i7 fun v hv => ?_
 have hav : A.mulVec v = v := by
  rw [Matrix.sub_mulVec, one_mulVec, sub_eq_zero] at hv; exact hv.symm
 have hle := y1 A v; rw [hav] at hle
 have hsum_nn : 0 ≤ ∑ j, ‖v j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
 have hsum0 : ∑ j, ‖v j‖ = 0 := by
  by_contra hne
  have hpos : 0 < ∑ j, ‖v j‖ := lt_of_le_of_ne hsum_nn (Ne.symm hne)
  linarith [mul_lt_of_lt_one_left hpos h]
 ext j
 exact norm_eq_zero.mp (le_antisymm
  ((Finset.single_le_sum (fun k _ => norm_nonneg (v k)) (mU j)).trans hsum0.le)
  (norm_nonneg _))
lemma g8 {n : ℕ} {M E : Q_ n} (hM : IsUnit M) (hE : a9 (M⁻¹ * E) < 1) : IsUnit (M + E) := by
 have hd := (iUd M).mp hM
 have heq : M + E = M * (1 - -(M⁻¹ * E)) := by
  rw [sub_neg_eq_add, mul_add, mul_one, ← mA, mul_nonsing_inv _ hd, one_mul]
 rw [heq]
 have hneg : a9 (-(M⁻¹ * E)) = a9 (M⁻¹ * E) := by
  simp only [a9, nAp, norm_neg]
 exact hM.mul (k6 (hneg.trans_lt hE))
lemma n3 {X : Type} [TS X] {n : ℕ} {f : X → Q_ n} (hf : Continuous f) :
 Continuous (fun x => (f x).det) := by
 simp only [Matrix.det_apply']
 exact continuous_finsetSum _ fun σ _ => cK.mul (continuous_finsetProd _ fun i _ => by fun_prop)
lemma v7 {X : Type} [TS X] {n : ℕ} {f : X → Q_ n} (hf : Continuous f) :
 Continuous (fun x => (f x).adjugate) := by
 refine continuous_pi fun i => continuous_pi fun j => ?_
 simp only [Matrix.adjugate_apply]; refine n3 (continuous_pi fun r => continuous_pi fun c => ?_)
 simp only [Matrix.updateRow_apply]; split_ifs <;> fun_prop
lemma e0 {X : Type} [TS X] {n : ℕ} {f : X → Q_ n} (hf : Continuous f) (hu : ∀ x, IsUnit (f x)) :
 Continuous (fun x => (f x)⁻¹) := by
 have hne : ∀ x, (f x).det ≠ 0 := fun x => ((iUd _).mp (hu x)).ne_zero
 have heq : (fun x => (f x)⁻¹) = fun x => ((f x).det)⁻¹ • (f x).adjugate := by
  ext x i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']
 rw [heq]; exact ((n3 hf).inv₀ hne).smul (v7 hf)
lemma a2.of_close {X : Type} [TS X] {n : ℕ} (P Q : a1 X n)
 (hclose : ∀ x : X, a9 (P.mt x - Q.mt x) < 1) : a2 P Q := by
 let U : X → Q_ n := fun x => P.mt x * Q.mt x + (1 - P.mt x) * (1 - Q.mt x)
 let W : X → Q_ n := fun x => Q.mt x * P.mt x + (1 - Q.mt x) * (1 - P.mt x)
 have hU : Continuous U := by fun_prop
 have hUW : ∀ x, U x * W x = 1 - (P.mt x - Q.mt x) * (P.mt x - Q.mt x) := by
  intro x; have hP := P.im x
  have hQ := Q.im x; have h3 : Q.mt x * (1 - Q.mt x) = 0 := by rw [mul_sub, mul_one, hQ, sub_self]
  have h4 : (1 - Q.mt x) * Q.mt x = 0 := by rw [sub_mul, one_mul, hQ, sub_self]
  have t1 : P.mt x * Q.mt x * (Q.mt x * P.mt x) = P.mt x * Q.mt x * P.mt x := by
   simp only [mA]; rw [← mA (Q.mt x), hQ]
  have t2 : P.mt x * Q.mt x * ((1 - Q.mt x) * (1 - P.mt x)) = 0 := by
   rw [mA (P.mt x), ← mA (Q.mt x), h3, zero_mul, mul_zero]
  have t3 : (1 - P.mt x) * (1 - Q.mt x) * (Q.mt x * P.mt x) = 0 := by
   rw [mA (1 - P.mt x), ← mA (1 - Q.mt x), h4, zero_mul, mul_zero]
  have t4 : (1 - P.mt x) * (1 - Q.mt x) * ((1 - Q.mt x) * (1 - P.mt x)) =
   (1 - P.mt x) * (1 - Q.mt x) * (1 - P.mt x) := by
   have h1Q : (1 - Q.mt x) * (1 - Q.mt x) = 1 - Q.mt x := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, hQ]; abel
   rw [mA (1 - P.mt x), ← mA (1 - Q.mt x), h1Q, mA]
  dsimp only [U, W]; rw [add_mul, mul_add, mul_add, t1, t2, t3, t4, add_zero, zero_add]
  simp only [sub_mul, mul_sub, one_mul, mul_one, hP, hQ]; abel
 have hUnitR : ∀ x, IsUnit (1 - (P.mt x - Q.mt x) * (P.mt x - Q.mt x)) := by
  intro x; refine k6 ?_
  calc a9 ((P.mt x - Q.mt x) * (P.mt x - Q.mt x))
        ≤ a9 (P.mt x - Q.mt x) * a9 (P.mt x - Q.mt x) := n9 _ _
   _ < 1 * 1 := mul_lt_mul'' (hclose x) (hclose x) (g1 _) (g1 _)
   _ = 1 := one_mul 1
 have hUnitU : ∀ x, IsUnit (U x) := fun x =>
  (iUd _).mpr <| by
   have hd := (iUd _).mp (hUnitR x); rw [← hUW x, det_mul] at hd; exact isUnit_of_mul_isUnit_left hd
 have hInvU : ∀ x, U x * (U x)⁻¹ = 1 ∧ (U x)⁻¹ * U x = 1 := fun x => by
  have hd := (iUd _).mp (hUnitU x); exact ⟨mul_nonsing_inv _ hd, nonsing_inv_mul _ hd⟩
 have hInter : ∀ x, U x * Q.mt x = P.mt x * U x := by
  intro x; dsimp only [U]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mA, P.im x, Q.im x]
  rw [← mA (P.mt x) (P.mt x), P.im x]; abel
 refine a2.uv
  ⟨fun x => P.mt x * U x * Q.mt x, by fun_prop⟩
  ⟨fun x => Q.mt x * (U x)⁻¹ * P.mt x, (Q.mt.2.mul (e0 hU hUnitU)).mul P.mt.2⟩
  (fun x => ?_) (fun x => ?_)
 · have hUQ : U x * Q.mt x * (U x)⁻¹ = P.mt x := by
    rw [hInter x, mA, (hInvU x).1, mul_one]
   change P.mt x * U x * Q.mt x * (Q.mt x * (U x)⁻¹ * P.mt x) = P.mt x
   have hQQ : P.mt x * U x * Q.mt x * (Q.mt x * (U x)⁻¹ * P.mt x) =
    P.mt x * (U x * Q.mt x * (U x)⁻¹) * P.mt x := by
    simp only [mA]; rw [← mA (Q.mt x), Q.im x]
   rw [hQQ, hUQ, P.im x, P.im x]
 · have hQU : (U x)⁻¹ * P.mt x * U x = Q.mt x := by
    rw [mA, ← hInter x, ← mA, (hInvU x).2, one_mul]
   change Q.mt x * (U x)⁻¹ * P.mt x * (P.mt x * U x * Q.mt x) = Q.mt x
   have hPP : Q.mt x * (U x)⁻¹ * P.mt x * (P.mt x * U x * Q.mt x) =
    Q.mt x * ((U x)⁻¹ * P.mt x * U x) * Q.mt x := by
    simp only [mA]; rw [← mA (P.mt x), P.im x]
   rw [hPP, hQU, Q.im x, Q.im x]
lemma a2.of_homotopy {X : Type} [TS X] [CS X] {n : ℕ} (H : a1 (uI × X) n) :
 a2 (H.pb ⟨fun x => (0, x), by fun_prop⟩)
  (H.pb ⟨fun x => (1, x), by fun_prop⟩) := by
 by_cases hne : IsEmpty X
 · exact a2.of_close _ _ fun x => hne.elim x
 rw [not_isEmpty_iff] at hne
 have hcont : ∀ t : uI, ∃ δ : ℝ, 0 < δ ∧ ∀ s : uI, dist s t < δ →
   ∀ x : X, a9 (H.mt (s, x) - H.mt (t, x)) < 1 / 2 := by
  intro t
  have huc : ∀ x : X, ∃ (U : Set uI) (V : Set X), IsOpen U ∧ t ∈ U ∧ IsOpen V ∧ x ∈ V ∧
    ∀ s ∈ U, ∀ y ∈ V, a9 (H.mt (s, y) - H.mt (t, y)) < 1 / 2 := by
   intro x; have hc : Continuous (fun p : uI × X => a9 (H.mt p - H.mt (t, p.2))) := g5 (by fun_prop)
   have hopen : IsOpen { p : uI × X | a9 (H.mt p - H.mt (t, p.2)) < 1 / 2 } := isOpen_lt hc cK
   have hmem : (t, x) ∈ { p : uI × X | a9 (H.mt p - H.mt (t, p.2)) < 1 / 2 } := by
    change a9 (H.mt (t, x) - H.mt (t, x)) < 1 / 2; rw [sub_self, x9]; norm_num
   rcases isOpen_prod_iff.mp hopen t x hmem with ⟨U, V, hU, hV, htU, hxV, hsub⟩
   exact ⟨U, V, hU, htU, hV, hxV, fun s hs y hy => hsub (Set.mk_mem_prod hs hy)⟩
  choose U V hU htU hV hxV hsub using huc
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hV
   fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩
  have hUinter : IsOpen (⋂ x ∈ F, U x) := isOpen_biInter_finset fun x _ => hU x
  have htinter : t ∈ ⋂ x ∈ F, U x := Set.mem_iInter₂.mpr fun x _ => htU x
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUinter t htinter; refine ⟨δ, hδ, fun s hs y => ?_⟩
  obtain ⟨x, hxF, hyV⟩ := Set.mem_iUnion₂.mp (hF (sMU y))
  exact hsub x s (Set.mem_iInter₂.mp (hball hs) x hxF) y hyV
 choose δ hδ hbound using hcont
 obtain ⟨G, hG⟩ := isCompact_univ.elim_finite_subcover
  (fun t : uI => Metric.ball t (δ t / 2))
  (fun _ => Metric.isOpen_ball) fun t _ =>
   Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (half_pos (hδ t))⟩
 have hGne : G.Nonempty := by
  obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.mp (hG (sMU (0 : uI))); exact ⟨t, ht⟩
 let η : ℝ := G.inf' hGne (fun t => δ t / 2)
 have hη : 0 < η := (Finset.lt_inf'_iff hGne).mpr fun t _ => half_pos (hδ t)
 obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
 let tSlice : ℕ → uI := fun k =>
  ⟨min ((k : ℝ) / ((N : ℝ) + 1)) 1, ⟨by positivity, min_le_right _ _⟩⟩
 let slice : ℕ → a1 X n := fun k => H.pb ⟨fun x => (tSlice k, x), by fun_prop⟩
 have hstep : ∀ k : ℕ, a2 (slice k) (slice (k + 1)) := by
  intro k; refine a2.of_close _ _ fun x => ?_
  let s1 : uI := tSlice k; let s2 : uI := tSlice (k + 1)
  obtain ⟨t, htG, hs1⟩ := Set.mem_iUnion₂.mp (hG (sMU s1))
  have hηle : η ≤ δ t / 2 := Finset.inf'_le (fun s => δ s / 2) htG
  have hds : dist s2 s1 < η := by
   have hle : |s2.1 - s1.1| ≤ 1 / ((N : ℝ) + 1) := by
    have h0 : s1.1 ≤ s2.1 := min_le_min_right 1
     (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity))
    rw [abs_of_nonneg (sub_nonneg.mpr h0)]
    have h1 : s2.1 ≤ s1.1 + 1 / ((N : ℝ) + 1) := by
     rcases le_total ((k : ℝ) / ((N : ℝ) + 1)) 1 with hk | hk
     · calc min (((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1
             ≤ ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) := min_le_left _ _
        _ = min ((k : ℝ) / ((N : ℝ) + 1)) 1 + 1 / ((N : ℝ) + 1) := by
         rw [min_eq_left hk]; push_cast; ring
     · calc min (((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1 ≤ 1 := min_le_right _ _
        _ = min ((k : ℝ) / ((N : ℝ) + 1)) 1 := (min_eq_right hk).symm
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    linarith
   exact lt_of_le_of_lt hle hN
  have hs1' : dist s1 t < δ t := lt_trans hs1 (half_lt_self (hδ t))
  have hs2' : dist s2 t < δ t := by
   calc dist s2 t ≤ dist s2 s1 + dist s1 t := dist_triangle _ _ _
    _ < η + δ t / 2 := add_lt_add hds hs1
    _ ≤ δ t / 2 + δ t / 2 := add_le_add_left hηle _
    _ = δ t := add_halves _
  calc a9 (H.mt (s1, x) - H.mt (s2, x))
        = a9 ((H.mt (s1, x) - H.mt (t, x)) - (H.mt (s2, x) - H.mt (t, x))) := by
         congr 1; abel
   _ ≤ a9 (H.mt (s1, x) - H.mt (t, x)) + a9 (H.mt (s2, x) - H.mt (t, x)) := z0 _ _
   _ < 1 / 2 + 1 / 2 := add_lt_add (hbound t s1 hs1' x) (hbound t s2 hs2' x)
   _ = 1 := by norm_num
 have hchain : ∀ k : ℕ, a2 (slice 0) (slice k) := by
  intro k; induction k with
  | zero => exact a2.refl _
  | succ k ih => exact ih.trans (hstep k)
 have ht0 : tSlice 0 = 0 := sEx (by simp [tSlice])
 have ht1 : tSlice (N + 1) = 1 := sEx (by
  change min (((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) 1 = 1
  have hdiv : ((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = 1 := by
   push_cast; exact div_self (by positivity)
  rw [hdiv, min_self])
 have h0 : slice 0 = H.pb ⟨fun x => (0, x), by fun_prop⟩ := by
  dsimp only [slice]; rw [ht0]
 have h1 : slice (N + 1) = H.pb ⟨fun x => (1, x), by fun_prop⟩ := by
  dsimp only [slice]; rw [ht1]
 rw [← h0, ← h1]; exact hchain (N + 1)
end Homotopy
lemma K0.eh {X : Type} [TS X] [CS X] {n : ℕ} (H : a1 (uI × X) n) :
 (H.pb ⟨fun x => (0, x), by fun_prop⟩).k = (H.pb ⟨fun x => (1, x), by fun_prop⟩).k :=
 (a2.of_homotopy H).ke
def a1.compl {X : Type} [TS X] {n : ℕ} (P : a1 X n) : a1 X n where
 mt := ⟨fun x => 1 - P.mt x, by fun_prop⟩
 im x := by
  change (1 - P.mt x) * (1 - P.mt x) = 1 - P.mt x
  simp only [mul_sub, sub_mul, mul_one, one_mul, P.im x]; abel
lemma a1.dsum_compl_equiv {X : Type} [TS X] {n : ℕ} (P : a1 X n) :
 a2 (P.ds P.compl) (a1.id X n) := by
 have h01 : ∀ x, P.mt x * (1 - P.mt x) = 0 := fun x => by
  rw [mul_sub, mul_one, P.im x, sub_self]
 have h10 : ∀ x, (1 - P.mt x) * P.mt x = 0 := fun x => by
  rw [sub_mul, one_mul, P.im x, sub_self]
 have h11 : ∀ x, (1 - P.mt x) * (1 - P.mt x) = 1 - P.mt x := P.compl.im
 let ufn : X → M_ (n + n) n := fun x i j =>
  Sum.casesOn (fS.symm i) (fun i₁ => P.mt x i₁ j) (fun i₂ => (1 - P.mt x) i₂ j)
 let vfn : X → M_ n (n + n) := fun x i j =>
  Sum.casesOn (fS.symm j) (fun j₁ => P.mt x i j₁) (fun j₂ => (1 - P.mt x) i j₂)
 refine a2.uv
  ⟨ufn, cMt fun i j => by
    dsimp only [ufn]; cases fS.symm i
    · exact (cAA _ _).comp P.mt.2
    · exact (cAA _ _).comp P.compl.mt.2⟩
  ⟨vfn, cMt fun i j => by
    dsimp only [vfn]; cases fS.symm j
    · exact (cAA _ _).comp P.mt.2
    · exact (cAA _ _).comp P.compl.mt.2⟩
  (fun x => by
   ext i j; change (ufn x * vfn x) i j = a0 (P.mt x) 0 0 (1 - P.mt x) i j; rw [mAp]
   obtain ⟨i₁ | i₂, rfl⟩ := sSj i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := sSj j <;>
    (simp only [ufn, vfn, a0, rAp, bAp, sSa, fB1, fB2, fB3, fB4]
     rw [← mAp]
     simp only [P.im x, h01 x, h10 x, h11 x]))
  (fun x => by
   ext i j; change (∑ k, vfn x i k * ufn x k j) = (1 : Q_ n) i j
   rw [← fS.sum_comp, sST]; simp only [ufn, vfn, sSa, ← mAp, P.im x, h11 x]
   rw [← aAp, add_sub_cancel])
lemma a1.add_orthog_equiv {X : Type} [TS X] {n : ℕ} (Q R : a1 X n)
 (hQR : ∀ x, Q.mt x * R.mt x = 0) (hRQ : ∀ x, R.mt x * Q.mt x = 0) :
 a2 ⟨⟨fun x => Q.mt x + R.mt x, by fun_prop⟩, fun x => by
  change (Q.mt x + R.mt x) * (Q.mt x + R.mt x) = Q.mt x + R.mt x
  simp only [add_mul, mul_add, Q.im x, R.im x, hQR x, hRQ x, add_zero, zero_add]⟩
  (Q.ds R) := by
 let ufn : X → M_ n (n + n) := fun x i j =>
  Sum.casesOn (fS.symm j) (fun j₁ => Q.mt x i j₁) (fun j₂ => R.mt x i j₂)
 let vfn : X → M_ (n + n) n := fun x i j =>
  Sum.casesOn (fS.symm i) (fun i₁ => Q.mt x i₁ j) (fun i₂ => R.mt x i₂ j)
 refine a2.uv
  ⟨ufn, cMt fun i j => by
    dsimp only [ufn]; cases fS.symm j
    · exact (cAA _ _).comp Q.mt.2
    · exact (cAA _ _).comp R.mt.2⟩
  ⟨vfn, cMt fun i j => by
    dsimp only [vfn]; cases fS.symm i
    · exact (cAA _ _).comp Q.mt.2
    · exact (cAA _ _).comp R.mt.2⟩
  (fun x => by
   ext i j; change (∑ k, ufn x i k * vfn x k j) = Q.mt x i j + R.mt x i j; rw [← fS.sum_comp, sST]
   simp only [ufn, vfn, sSa, ← mAp, Q.im x, R.im x])
  (fun x => by
   ext i j; change (vfn x * ufn x) i j = a0 (Q.mt x) 0 0 (R.mt x) i j; rw [mAp]
   obtain ⟨i₁ | i₂, rfl⟩ := sSj i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := sSj j <;>
    (simp only [ufn, vfn, a0, rAp, bAp, sSa, fB1, fB2, fB3, fB4]
     rw [← mAp]
     simp only [Q.im x, R.im x, hQR x, hRQ x]))
abbrev S2 : Type := { p : ℂ × ℝ // normSq p.1 + p.2 ^ 2 = 1 }
private instance instCompactS2 : CompactSpace S2 := by
 refine isCompact_iff_compactSpace.mp ?_
 refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) cK) ?_
 refine isBounded_iff_forall_norm_le.mpr ⟨2, fun p hp => ?_⟩
 change normSq p.1 + p.2 ^ 2 = 1 at hp
 have h1 : ‖p.1‖ ≤ 1 := by
  have hsq : ‖p.1‖ ^ 2 ≤ 1 := by rw [← normSq_eq_norm_sq]; nlinarith [sq_nonneg p.2]
  nlinarith [norm_nonneg p.1]
 have h2 : ‖p.2‖ ≤ 1 := by
  rw [Real.norm_eq_abs]; have : p.2 ^ 2 ≤ 1 := by nlinarith [normSq_nonneg p.1]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
 rw [Prod.norm_def]; exact (max_le h1 h2).trans (by norm_num)
abbrev S1 : Type := { u : ℂ // normSq u = 1 }
private instance instCompactS1 : CompactSpace S1 := by
 refine isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : ℂ) (1 : ℝ)).of_isClosed_subset
   (isClosed_eq continuous_normSq cK) fun u hu => ?_)
 change normSq u = 1 at hu; rw [Metric.mem_closedBall, dist_zero_right]
 have : ‖u‖ ^ 2 = 1 := by rw [← normSq_eq_norm_sq, hu]
 nlinarith [norm_nonneg u]
lemma A8 (u : S1) : ‖u.1‖ = 1 := by
 have : ‖u.1‖ ^ 2 = 1 := by rw [← normSq_eq_norm_sq, u.2]
 nlinarith [norm_nonneg u.1]
lemma j4 (u : S1) : star u.1 * u.1 = 1 := by
 rw [rSt, mul_comm, mul_conj, u.2, ofReal_one]
lemma h9 (u : S1) : u.1 * star u.1 = 1 := by rw [mul_comm, j4 u]
abbrev k8 : Type := { w : ℂ // normSq w ≤ 1 }
private instance instCompactDisk : CompactSpace k8 := by
 refine isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : ℂ) (1 : ℝ)).of_isClosed_subset
   (isClosed_le continuous_normSq cK) fun w hw => ?_)
 change normSq w ≤ 1 at hw; rw [Metric.mem_closedBall, dist_zero_right]
 have : ‖w‖ ^ 2 ≤ 1 := by rw [← normSq_eq_norm_sq]; exact hw
 nlinarith [norm_nonneg w]
def E0 : S2 := ⟨(0, -1), by simp⟩
def c6 : S2 := ⟨(0, 1), by simp⟩
def x6 : S2 := ⟨(1, 0), by simp⟩
def ofC (z : ℂ) : S2 := let r := normSq z
 ⟨(2 * z / ((1 + r : ℝ) : ℂ), (r - 1) / (1 + r)), by
   have hpos : (0 : ℝ) < 1 + r := by linarith [normSq_nonneg z]
   simp only [map_div₀, map_mul, Complex.normSq_ofNat, normSq_ofReal]; have hr : normSq z = r := rfl
   rw [hr]; field_simp; ring⟩
lemma i4 : Continuous ofC := by
 refine cSM (Continuous.prodMk ?_ ?_) _
 · refine (cK.mul continuous_id).div (by fun_prop) fun z => ?_
   exact oNz.mpr (by linarith [normSq_nonneg z])
 · exact (Continuous.sub continuous_normSq cK).div (by fun_prop)
    fun z => by linarith [normSq_nonneg z]
def f7 (p : S2) : S2 := ⟨(star p.1.1, -p.1.2), by simpa [rSt, normSq_conj] using p.2⟩
lemma r8 : Continuous f7 := cSM (by fun_prop) _
lemma H8 : ofC 0 = E0 := by apply sEx; apply Prod.ext <;> simp [ofC, E0]
lemma I2 : ofC 1 = x6 := by apply sEx; apply Prod.ext <;> (simp [ofC, x6]; try norm_num)
lemma B8 (u : S1) : ofC u.1 = ⟨(u.1, 0), by simp [u.2]⟩ := by
 apply sEx; apply Prod.ext
 · simp only [ofC, u.2]; push_cast; ring
 · simp only [ofC, u.2]; norm_num
lemma k9 (u : S1) : f7 (ofC (star u.1)) = ⟨(u.1, 0), by simp [u.2]⟩ := by
 have hu : normSq (star u.1) = 1 := by
  rw [rSt, normSq_conj, u.2]
 rw [B8 ⟨star u.1, hu⟩]; apply sEx; simp [f7]
def toC (p : S2) : ℂ := p.1.1 / ((1 - p.1.2 : ℝ) : ℂ)
lemma w2 (p : S2) : p.1.2 ≤ 1 := by
 have : p.1.2 ^ 2 ≤ 1 := by linarith [p.2, normSq_nonneg p.1.1]
 nlinarith
lemma p9 (p : S2) : -1 ≤ p.1.2 := by
 have : p.1.2 ^ 2 ≤ 1 := by linarith [p.2, normSq_nonneg p.1.1]
 nlinarith
lemma k5 (p : S2) : p = c6 ↔ p.1.2 = 1 := by
 constructor
 · rintro rfl; rfl
 · intro ht
   apply sEx; apply Prod.ext
   · have h0 : normSq p.1.1 = 0 := by linarith [p.2, show p.1.2 ^ 2 = 1 by rw [ht]; norm_num]
     exact Complex.normSq_eq_zero.mp h0
   · exact ht
lemma D6 (p : S2) : p = E0 ↔ p.1.2 = -1 := by
 constructor
 · rintro rfl; rfl
 · intro ht
   apply sEx; apply Prod.ext
   · have h0 : normSq p.1.1 = 0 := by linarith [p.2, show p.1.2 ^ 2 = 1 by rw [ht]; norm_num]
     exact Complex.normSq_eq_zero.mp h0
   · exact ht
lemma H4 (z : ℂ) : toC (ofC z) = z := by
 have hpos : (0 : ℝ) < 1 + normSq z := by linarith [normSq_nonneg z]
 have hne : ((1 + normSq z : ℝ) : ℂ) ≠ 0 := oNz.mpr hpos.ne'
 have h1 : (1 - (ofC z).1.2 : ℝ) = 2 / (1 + normSq z) := by
  dsimp only [ofC]; field_simp; ring
 unfold toC; rw [h1]; dsimp only [ofC]; rw [ofReal_div, Complex.ofReal_ofNat]; field_simp
lemma z7 {p : S2} (hp : p ≠ c6) : ofC (toC p) = p := by
 have ht1 : p.1.2 ≠ 1 := mt (k5 p).mpr hp
 have hpos : 0 < 1 - p.1.2 := sub_pos.mpr (lt_of_le_of_ne (w2 p) ht1)
 have hns : normSq (toC p) = (1 + p.1.2) / (1 - p.1.2) := by
  have hz : normSq p.1.1 = 1 - p.1.2 ^ 2 := by linarith [p.2]
  simp only [toC, map_div₀, normSq_ofReal, hz]; field_simp; ring
 have h1r : 1 + normSq (toC p) = 2 / (1 - p.1.2) := by rw [hns]; field_simp; ring
 have hr1 : normSq (toC p) - 1 = 2 * p.1.2 / (1 - p.1.2) := by rw [hns]; field_simp; ring
 have hne : ((1 - p.1.2 : ℝ) : ℂ) ≠ 0 := oNz.mpr hpos.ne'; apply sEx; apply Prod.ext
 · dsimp only [ofC]; rw [h1r]; unfold toC
   rw [ofReal_div, Complex.ofReal_ofNat]; field_simp
 · dsimp only [ofC]; rw [h1r, hr1]; field_simp
lemma v9 {p : S2} (ht : p.1.2 ≤ 0) : normSq (toC p) ≤ 1 := by
 have hz : normSq p.1.1 = 1 - p.1.2 ^ 2 := by linarith [p.2]
 have hpos : 0 < 1 - p.1.2 := by linarith
 simp only [toC, map_div₀, normSq_ofReal, hz]
 have hpos2 : 0 < (1 - p.1.2) * (1 - p.1.2) := mul_pos hpos hpos; rw [div_le_one hpos2]; nlinarith
def b7 : a1 S2 2 where
 mt := ⟨fun p => (2⁻¹ : ℂ) •
  !![((1 - p.1.2 : ℝ) : ℂ), p.1.1; star p.1.1, ((1 + p.1.2 : ℝ) : ℂ)], by
  refine cMt fun i j => cK.mul ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop⟩
 im p := by
  have hzz : p.1.1 * star p.1.1 = ((1 - p.1.2 ^ 2 : ℝ) : ℂ) := by
   rw [rSt, mul_conj, show normSq p.1.1 = 1 - p.1.2 ^ 2 by linarith [p.2]]
  have hzz' : star p.1.1 * p.1.1 = ((1 - p.1.2 ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hzz]
  ext i j
  have h1 : (2⁻¹ : ℂ) * ((1 - p.1.2 : ℝ) : ℂ) * ((2⁻¹ : ℂ) * ((1 - p.1.2 : ℝ) : ℂ)) +
   (2⁻¹ : ℂ) * p.1.1 * ((2⁻¹ : ℂ) * star p.1.1) = (2⁻¹ : ℂ) * ((1 - p.1.2 : ℝ) : ℂ) := by
   have : p.1.1 * star p.1.1 = 1 - (p.1.2 : ℂ) ^ 2 := by push_cast at hzz; exact hzz
   push_cast; linear_combination (4⁻¹ : ℂ) * this
  have h4 : (2⁻¹ : ℂ) * star p.1.1 * ((2⁻¹ : ℂ) * p.1.1) +
   (2⁻¹ : ℂ) * ((1 + p.1.2 : ℝ) : ℂ) * ((2⁻¹ : ℂ) * ((1 + p.1.2 : ℝ) : ℂ)) =
   (2⁻¹ : ℂ) * ((1 + p.1.2 : ℝ) : ℂ) := by
   have : star p.1.1 * p.1.1 = 1 - (p.1.2 : ℂ) ^ 2 := by push_cast at hzz'; exact hzz'
   push_cast; linear_combination (4⁻¹ : ℂ) * this
  fin_cases i <;> fin_cases j <;> simp [mAp]
  · push_cast at h1 ⊢; exact h1
  · ring
  · ring
  · push_cast at h4 ⊢; exact h4
def xS2 : K0 S2 := b7.k - 1
def q0 : a1 S2 2 := b7.compl
lemma r0 : b7.k + q0.k = 2 := by
 unfold q0; rw [← a1.k0_dsum, b7.dsum_compl_equiv.ke, a1.k0_id]; norm_cast
lemma r2 : a2 (b7.tn q0) (a1.id S2 1) := by
 let ψ : Fin 4 → ℂ := ![0, 1, -1, 0]; let Q := b7.tn q0
 let u : C(S2, M_ 4 1) := ⟨fun p i _ => ∑ k : Fin 4, Q.mt p i k * ψ k, by fun_prop⟩
 let v : C(S2, M_ 1 4) := ⟨fun p _ j => ∑ k : Fin 4, ψ k * Q.mt p k j, by fun_prop⟩
 have hQ : ∀ p (a b c d : Fin 2), Q.mt p (fP (a, b)) (fP (c, d)) =
   b7.mt p a c * (1 - b7.mt p) b d := fun _ _ _ _ _ => by
  simp [Q, q0, a1.compl, a1.tn, a7]
 have hzz : ∀ p : S2, p.1.1 * star p.1.1 = ((1 - p.1.2 ^ 2 : ℝ) : ℂ) := fun p => by
  rw [rSt, mul_conj, show normSq p.1.1 = 1 - p.1.2 ^ 2 by linarith [p.2]]
 have hzz' : ∀ p : S2, star p.1.1 * p.1.1 = ((1 - p.1.2 ^ 2 : ℝ) : ℂ) := fun p => by
  rw [mul_comm, hzz p]
 have hmid : ∀ p : S2, (∑ r : Fin 4, ψ r * ∑ s : Fin 4, Q.mt p r s * ψ s) = 1 := by
  intro p
  simp only [Fin.sum_univ_four, Fin.isValue, ψ, cons_val_zero, cons_val_one,
   cons_val, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_one_mul,
   mul_neg]
  change Q.mt p (fP (0, 1)) (fP (0, 1)) + -Q.mt p (fP (0, 1)) (fP (1, 0)) +
   -(Q.mt p (fP (1, 0)) (fP (0, 1)) + -Q.mt p (fP (1, 0)) (fP (1, 0))) = 1
  have hm : ∀ a b : Fin 2, b7.mt p a b = (2⁻¹ : ℂ) *
   (if a = 0 then (if b = 0 then ((1 - p.1.2 : ℝ) : ℂ) else p.1.1)
    else (if b = 0 then star p.1.1 else ((1 + p.1.2 : ℝ) : ℂ))) := fun a b => by
   fin_cases a <;> fin_cases b <;> rfl
  simp only [hQ, sAp, oAp, hm, Fin.isValue, ↓reduceIte,
   show (1 : Fin 2) ≠ 0 by omega, show (0 : Fin 2) ≠ 1 by omega]
  calc (2⁻¹ : ℂ) * ((1 - p.1.2 : ℝ) : ℂ) * (1 - 2⁻¹ * ((1 + p.1.2 : ℝ) : ℂ)) +
        -(2⁻¹ * p.1.1 * (0 - 2⁻¹ * star p.1.1)) +
        -(2⁻¹ * star p.1.1 * (0 - 2⁻¹ * p.1.1) +
         -(2⁻¹ * ((1 + p.1.2 : ℝ) : ℂ) * (1 - 2⁻¹ * ((1 - p.1.2 : ℝ) : ℂ))))
        = (2⁻¹ : ℂ) + (2⁻¹ : ℂ) * ((p.1.2 : ℂ) ^ 2) + (4⁻¹ : ℂ) * (p.1.1 * star p.1.1) +
         (4⁻¹ : ℂ) * (star p.1.1 * p.1.1) := by push_cast; ring
   _ = 1 := by rw [hzz p, hzz' p]; push_cast; ring
 refine a2.uv u v (fun p => ?_) (fun p => ?_)
 · have hRow : ∀ a b : Fin 2, (∑ k : Fin 4, Q.mt p (fP (a, b)) k * ψ k) =
     (2⁻¹ : ℂ) *
      (if a = 0 then (if b = 0 then -p.1.1 else ((1 - p.1.2 : ℝ) : ℂ))
       else (if b = 0 then -((1 + p.1.2 : ℝ) : ℂ) else star p.1.1)) := by
    intro a b
    simp only [Fin.sum_univ_four, Fin.isValue, ψ, cons_val_zero, cons_val_one,
     cons_val, mul_zero, add_zero, zero_add, mul_one, mul_neg]
    change Q.mt p (fP (a, b)) (fP (0, 1)) + -Q.mt p (fP (a, b)) (fP (1, 0)) = _
    have hm : ∀ x y : Fin 2, b7.mt p x y = (2⁻¹ : ℂ) *
     (if x = 0 then (if y = 0 then ((1 - p.1.2 : ℝ) : ℂ) else p.1.1)
      else (if y = 0 then star p.1.1 else ((1 + p.1.2 : ℝ) : ℂ))) := fun x y => by
     fin_cases x <;> fin_cases y <;> simp [b7]
    have hz : p.1.1 * star p.1.1 = 1 - (p.1.2 : ℂ) ^ 2 := by
     have := hzz p; push_cast at this; exact this
    fin_cases a <;> fin_cases b <;>
     (have hz' : star p.1.1 * p.1.1 = 1 - (p.1.2 : ℂ) ^ 2 := by rw [mul_comm, hz]
      simp only [hQ, sAp, oAp, hm, Fin.isValue, ↓reduceIte]; push_cast; try ring_nf
      try rw [show p.1.1 * star p.1.1 * (1 / 4 : ℂ) = (1 - (p.1.2 : ℂ) ^ 2) * (1 / 4) by rw [hz]]
      try rw [show star p.1.1 * p.1.1 * (-1 / 4 : ℂ) = (1 - (p.1.2 : ℂ) ^ 2) * (-1 / 4) by rw [hz']]
      try ring)
   have hCol : ∀ c d : Fin 2, (∑ k : Fin 4, ψ k * Q.mt p k (fP (c, d))) = (2⁻¹ : ℂ) *
      (if c = 0 then (if d = 0 then -star p.1.1 else ((1 - p.1.2 : ℝ) : ℂ))
       else (if d = 0 then -((1 + p.1.2 : ℝ) : ℂ) else p.1.1)) := by
    intro c d
    simp only [Fin.sum_univ_four, Fin.isValue, ψ, cons_val_zero, cons_val_one,
     cons_val, zero_mul, add_zero, zero_add, one_mul, neg_one_mul]
    change Q.mt p (fP (0, 1)) (fP (c, d)) + -Q.mt p (fP (1, 0)) (fP (c, d)) = _
    have hm : ∀ x y : Fin 2, b7.mt p x y = (2⁻¹ : ℂ) *
     (if x = 0 then (if y = 0 then ((1 - p.1.2 : ℝ) : ℂ) else p.1.1)
      else (if y = 0 then star p.1.1 else ((1 + p.1.2 : ℝ) : ℂ))) := fun x y => by
     fin_cases x <;> fin_cases y <;> simp [b7]
    have hz : p.1.1 * star p.1.1 = 1 - (p.1.2 : ℂ) ^ 2 := by
     have := hzz p; push_cast at this; exact this
    fin_cases c <;> fin_cases d <;>
     (have hz' : star p.1.1 * p.1.1 = 1 - (p.1.2 : ℂ) ^ 2 := by rw [mul_comm, hz]
      simp only [hQ, sAp, oAp, hm, Fin.isValue, ↓reduceIte]; push_cast; try ring_nf
      try rw [show p.1.1 * star p.1.1 * (-1 / 4 : ℂ) = (1 - (p.1.2 : ℂ) ^ 2) * (-1 / 4) by rw [hz]]
      try rw [show star p.1.1 * p.1.1 * (1 / 4 : ℂ) = (1 - (p.1.2 : ℂ) ^ 2) * (1 / 4) by rw [hz']]
      try ring)
   ext i j; obtain ⟨⟨a, b⟩, rfl⟩ := pSj i; obtain ⟨⟨c, d⟩, rfl⟩ := pSj j
   change (∑ r : Fin 1, u p (fP (a, b)) r * v p r (fP (c, d))) = Q.mt p (fP (a, b)) (fP (c, d))
   rw [Fin.sum_univ_one]
   change (∑ k, Q.mt p (fP (a, b)) k * ψ k) * (∑ k, ψ k * Q.mt p k (fP (c, d))) = _
   rw [hRow a b, hCol c d, hQ]
   have hm : ∀ x y : Fin 2, b7.mt p x y = (2⁻¹ : ℂ) *
    (if x = 0 then (if y = 0 then ((1 - p.1.2 : ℝ) : ℂ) else p.1.1)
     else (if y = 0 then star p.1.1 else ((1 + p.1.2 : ℝ) : ℂ))) := fun x y => by
    fin_cases x <;> fin_cases y <;> rfl
   have hz1 := hzz p; push_cast at hz1
   fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (simp only [sAp, oAp, hm, Fin.isValue, ↓reduceIte
     ]
     push_cast; have hz1' : star p.1.1 * p.1.1 = 1 - (p.1.2 : ℂ) ^ 2 := by rw [mul_comm, hz1]
     try ring_nf
     try rw [show p.1.1 * star p.1.1 * (1 / 4 : ℂ) = (1 - (p.1.2 : ℂ) ^ 2) * (1 / 4) by rw [hz1]]
     try rw [show p.1.1 * star p.1.1 * (-1 / 4 : ℂ) = (1 - (p.1.2 : ℂ) ^ 2) * (-1 / 4) by rw [hz1]]
     try rw [show star p.1.1 * p.1.1 * (1 / 4 : ℂ) = (1 - (p.1.2 : ℂ) ^ 2) * (1 / 4) by rw [hz1']]
     try rw [show star p.1.1 * p.1.1 * (-1 / 4 : ℂ) = (1 - (p.1.2 : ℂ) ^ 2) * (-1 / 4) by rw [hz1']]
     try ring)
 · ext i j; fin_cases i; fin_cases j
   change (∑ k : Fin 4, v p 0 k * u p k 0) = 1
   have : (∑ k : Fin 4, v p 0 k * u p k 0) =
    ∑ r : Fin 4, ψ r * ∑ s : Fin 4, Q.mt p r s * ψ s := by
    change (∑ k, (∑ r, ψ r * Q.mt p r k) * (∑ s, Q.mt p k s * ψ s)) = _; have hQQ := Q.im p
    calc ∑ k, (∑ r, ψ r * Q.mt p r k) * (∑ s, Q.mt p k s * ψ s)
          = ∑ r, ψ r * ∑ s, (∑ k, Q.mt p r k * Q.mt p k s) * ψ s := by
           calc ∑ k, (∑ r, ψ r * Q.mt p r k) * (∑ s, Q.mt p k s * ψ s)
                 = ∑ k, ∑ r, ψ r * (Q.mt p r k * ∑ s, Q.mt p k s * ψ s) :=
                  sCg rfl fun k _ => by
                   rw [sum_mul]; exact sCg rfl fun r _ => by ring
            _ = ∑ r, ∑ k, ψ r * (Q.mt p r k * ∑ s, Q.mt p k s * ψ s) := sum_comm
            _ = ∑ r, ψ r * ∑ s, (∑ k, Q.mt p r k * Q.mt p k s) * ψ s :=
             sCg rfl fun r _ => by
              rw [← mul_sum]; congr 1
              simp_rw [mul_sum, sum_mul]
              rw [sum_comm]; exact sCg rfl fun s _ => sCg rfl fun k _ => by ring
     _ = ∑ r, ψ r * ∑ s, Q.mt p r s * ψ s := by
      simp only [← mAp, hQQ]
   rw [this, hmid p]
lemma G6 : xS2 * xS2 = 0 := by
 have h1 : q0.k = 2 - b7.k := eq_sub_of_add_eq' r0
 have h2 : b7.k * q0.k = 1 := by
  rw [← a1.k0_tensor, r2.ke, a1.k0_id_one]
 rw [h1] at h2; unfold xS2
 calc (b7.k - 1) * (b7.k - 1)
       = 1 - b7.k * (2 - b7.k) := by ring
  _ = 0 := by rw [h2, sub_self]
lemma C3 : b7.k = 1 + xS2 := by unfold xS2; ring
lemma H5 : q0.k = 1 - xS2 := by
 have h1 : q0.k = 2 - b7.k := eq_sub_of_add_eq' r0; rw [h1, C3]; ring
lemma o2 : ∀ p : S2, ∃ a b : Fin 2 → ℂ, ∀ i j, b7.mt p i j = a i * b j := by
 intro p; by_cases hp : p = c6
 · subst hp
   refine ⟨![0, 1], ![0, 1], fun i j => ?_⟩
   fin_cases i <;> fin_cases j <;> (change (2⁻¹ : ℂ) * _ = _; simp [c6]; try norm_num)
 · have ht1 : p.1.2 ≠ 1 := mt (k5 p).mpr hp
   have hpos : 0 < (1 - p.1.2) / 2 := by
    have : p.1.2 < 1 := lt_of_le_of_ne (w2 p) ht1; linarith
   let r : ℝ := sqrt ((1 - p.1.2) / 2); have hr : 0 < r := sqrt_pos.mpr hpos
   have hr2 : r * r = (1 - p.1.2) / 2 := mul_self_sqrt hpos.le
   have hrc : (r : ℂ) ≠ 0 := oNz.mpr hr.ne'
   refine ⟨![(r : ℂ), star p.1.1 / (2 * (r : ℂ))], ![(r : ℂ), p.1.1 / (2 * (r : ℂ))], fun i j => ?_⟩
   have hzz : star p.1.1 * p.1.1 = ((1 - p.1.2 ^ 2 : ℝ) : ℂ) := by
    rw [rSt, mul_comm, mul_conj, show normSq p.1.1 = 1 - p.1.2 ^ 2 by linarith [p.2]]
   have hrc2 : (r : ℂ) * (r : ℂ) = (((1 - p.1.2) / 2 : ℝ) : ℂ) := by exact_mod_cast hr2
   have hm : ∀ x y : Fin 2, b7.mt p x y = (2⁻¹ : ℂ) *
    (if x = 0 then (if y = 0 then ((1 - p.1.2 : ℝ) : ℂ) else p.1.1)
     else (if y = 0 then star p.1.1 else ((1 + p.1.2 : ℝ) : ℂ))) := fun x y => by
    fin_cases x <;> fin_cases y <;> rfl
   fin_cases i <;> fin_cases j <;>
    (rw [hm]; simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
     show (1 : Fin 2) ≠ 0 by omega,
     cons_val_zero, cons_val_one])
   · rw [hrc2]; push_cast; ring
   · field_simp
   · field_simp
   · field_simp
     rw [hzz, show (r : ℂ) ^ 2 = (r : ℂ) * (r : ℂ) by ring, hrc2]
     push_cast; ring
lemma t0 : a2 (b7.pb ⟨fun _ : Unit => c6, cK⟩) (a1.id Unit 1) := by
 refine a2.uv
  ⟨fun _ i _ => if i = 0 then 0 else 1, cK⟩
  ⟨fun _ _ j => if j = 0 then 0 else 1, cK⟩
  (fun _ => by
   ext i j
   have hL : (∑ _ : Fin 1, (if i = 0 then (0 : ℂ) else 1) * (if j = 0 then 0 else 1)) =
    (if i = 0 then 0 else 1) * (if j = 0 then 0 else 1) := by simp
   have hR : b7.mt c6 i j =
    (if i = 0 then (0 : ℂ) else 1) * (if j = 0 then 0 else 1) := by
    fin_cases i <;> fin_cases j <;> (change (2⁻¹ : ℂ) * _ = _; simp [c6]; try norm_num)
   exact hL.trans hR.symm)
  (fun _ => by
   ext i j; fin_cases i; fin_cases j
   change (∑ k : Fin 2, (if k = 0 then (0 : ℂ) else 1) * (if k = 0 then 0 else 1)) = 1
   simp)
lemma A6 {X : Type} [TS X] : K0.mp ⟨fun _ : X => c6, cK⟩ xS2 = 0 := by
 have hcomp : (⟨fun _ : X => c6, cK⟩ : C(X, S2)) =
  (⟨fun _ : Unit => c6, cK⟩ : C(Unit, S2)).comp ⟨fun _ : X => (), cK⟩ := rfl
 have hu : K0.mp ⟨fun _ : Unit => c6, cK⟩ xS2 = 0 := by
  unfold xS2; rw [map_sub, map_one, K0.map_k0, t0.ke, a1.k0_id_one, sub_self]
 unfold xS2 at hu ⊢; rw [map_sub, map_one, K0.map_k0]
 have hp : b7.pb ⟨fun _ : X => c6, cK⟩ =
  (b7.pb ⟨fun _ : Unit => c6, cK⟩).pb ⟨fun _ : X => (), cK⟩ := rfl
 rw [hp, ← K0.map_k0, t0.ke, K0.map_k0]; change (a1.id X 1).k - 1 = 0; rw [a1.k0_id_one, sub_self]
structure a4 {X : Type} [TS X] {n : ℕ} (P : a1 X n)
 (f : C(X × S1, Q_ n)) : Prop where
 left : ∀ x u, P.mt x * f (x, u) = f (x, u)
 right : ∀ x u, f (x, u) * P.mt x = f (x, u)
 unit : ∀ x u, IsUnit (f (x, u) + (1 - P.mt x))
def a4.ci {X : Type} [TS X] {n : ℕ} {P : a1 X n} {f : C(X × S1, Q_ n)} (hf : a4 P f) :
 C(X × S1, Q_ n) :=
 ⟨fun q => P.mt q.1 * (f q + (1 - P.mt q.1))⁻¹ * P.mt q.1, ((P.mt.2.comp c1_).mul
    (e0 (f.2.add (cK.sub (P.mt.2.comp c1_))) fun q => hf.unit q.1 q.2)).mul
    (P.mt.2.comp c1_)⟩
lemma a4.cp {X : Type} [TS X] {n : ℕ} {P : a1 X n}
 {f : C(X × S1, Q_ n)} (hf : a4 P f) (x : X) (u : S1) :
 P.mt x * hf.ci (x, u) = hf.ci (x, u) ∧
  hf.ci (x, u) * P.mt x = hf.ci (x, u) ∧
  f (x, u) * hf.ci (x, u) = P.mt x ∧
  hf.ci (x, u) * f (x, u) = P.mt x := by
 let M := f (x, u) + (1 - P.mt x); have hd := (iUd M).mp (hf.unit x u)
 have hMi : M * M⁻¹ = 1 := mul_nonsing_inv M hd; have hiM : M⁻¹ * M = 1 := nonsing_inv_mul M hd
 have hPM : P.mt x * M = f (x, u) := by
  dsimp only [M]; rw [mul_add, hf.left, mul_sub, mul_one, P.im x, sub_self, add_zero]
 have hMP : M * P.mt x = f (x, u) := by
  dsimp only [M]; rw [add_mul, hf.right, sub_mul, one_mul, P.im x, sub_self, add_zero]
 have h1 : P.mt x * hf.ci (x, u) = hf.ci (x, u) := by
  change P.mt x * (P.mt x * M⁻¹ * P.mt x) = P.mt x * M⁻¹ * P.mt x; rw [← mA, ← mA, P.im x]
 have h2 : hf.ci (x, u) * P.mt x = hf.ci (x, u) := by
  change P.mt x * M⁻¹ * P.mt x * P.mt x = P.mt x * M⁻¹ * P.mt x; rw [mA, P.im x]
 have hcomm : P.mt x * M = M * P.mt x := hPM.trans hMP.symm
 have hicomm : M⁻¹ * P.mt x = P.mt x * M⁻¹ := by
  calc M⁻¹ * P.mt x = M⁻¹ * (P.mt x * M) * M⁻¹ := by
        rw [mA, mA, hMi, mul_one]
   _ = (M⁻¹ * M) * P.mt x * M⁻¹ := by rw [hcomm]; simp only [mA]
   _ = P.mt x * M⁻¹ := by rw [hiM, one_mul]
 refine ⟨h1, h2, ?_, ?_⟩
 · change f (x, u) * (P.mt x * M⁻¹ * P.mt x) = P.mt x
   calc f (x, u) * (P.mt x * M⁻¹ * P.mt x)
         = (f (x, u) * P.mt x) * M⁻¹ * P.mt x := by simp only [mA]
    _ = P.mt x * (M * M⁻¹) * P.mt x := by rw [hf.right, ← hPM]; simp only [mA]
    _ = P.mt x := by rw [hMi, mul_one, P.im x]
 · change P.mt x * M⁻¹ * P.mt x * f (x, u) = P.mt x
   calc P.mt x * M⁻¹ * P.mt x * f (x, u)
         = P.mt x * M⁻¹ * (P.mt x * f (x, u)) := by simp only [mA]
    _ = P.mt x * (M⁻¹ * M) * P.mt x := by rw [hf.left, ← hMP]; simp only [mA]
    _ = P.mt x := by rw [hiM, mul_one, P.im x]
def n4 (p : S2) (hp : p.1.1 ≠ 0) : S1 :=
 ⟨p.1.1 / (‖p.1.1‖ : ℂ), by
   have hn : 0 < ‖p.1.1‖ := norm_pos_iff.mpr hp; rw [map_div₀, normSq_ofReal, normSq_eq_norm_sq]
   have hne2 : ‖p.1.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn.ne'
   field_simp⟩
lemma G8 (t : ℝ) : 0 ≤ max 0 (min 1 (t + 1 / 2)) ∧ max 0 (min 1 (t + 1 / 2)) ≤ 1 :=
 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
def d4 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) (q : X × S2) :
 Q_ (n + n) :=
 let s : ℝ := max 0 (min 1 (q.2.1.2 + 1 / 2)); let c : ℝ := sqrt (s * (1 - s))
 if h : q.2.1.1 = 0 then
  a0 (((1 - s : ℝ) : ℂ) • P.mt q.1) 0 0 ((s : ℂ) • P.mt q.1)
 else
  let u := n4 q.2 h
  a0 (((1 - s : ℝ) : ℂ) • P.mt q.1) ((c : ℂ) • hf.ci (q.1, u))
   ((c : ℂ) • f (q.1, u)) ((s : ℂ) • P.mt q.1)
lemma u4 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) (q : X × S2)
 (ht : q.2.1.2 ≤ -1 / 2) :
 d4 P f hf q = a0 (P.mt q.1) 0 0 0 := by
 have hs : max 0 (min 1 (q.2.1.2 + 2⁻¹)) = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
 unfold d4; dsimp only []; split_ifs <;> simp [one_div, hs]
lemma u6 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) (q : X × S2)
 (ht : 1 / 2 ≤ q.2.1.2) :
 d4 P f hf q = a0 0 0 0 (P.mt q.1) := by
 have hs : max 0 (min 1 (q.2.1.2 + 2⁻¹)) = 1 := by
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
 unfold d4; dsimp only []; split_ifs <;> simp [one_div, hs]
lemma p4 {p : S2} (h : |p.1.2| < 1) : p.1.1 ≠ 0 := by
 intro h0; have h1 : p.1.2 ^ 2 = 1 := by simpa [h0] using p.2
 have : p.1.2 ^ 2 < 1 := by nlinarith [abs_lt.mp h]
 linarith
lemma y7 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) :
 Continuous (d4 P f hf) := by
 rw [continuous_iff_continuousAt]; intro q; by_cases h1 : q.2.1.2 < -1 / 2
 · have hev : d4 P f hf =ᶠ[nhds q] fun r => a0 (P.mt r.1) 0 0 0 :=
    Filter.eventually_of_mem
     ((isOpen_lt (by fun_prop : Continuous fun r : X × S2 => r.2.1.2) cK).mem_nhds h1)
     fun r hr => u4 P f hf r (le_of_lt hr)
   exact ContinuousAt.congr (a8 (P.mt.2.comp c1_) cK cK cK).continuousAt hev.symm
 · by_cases h2 : 1 / 2 < q.2.1.2
   · have hev : d4 P f hf =ᶠ[nhds q] fun r => a0 0 0 0 (P.mt r.1) :=
      Filter.eventually_of_mem
       ((isOpen_lt cK (by fun_prop : Continuous fun r : X × S2 => r.2.1.2)).mem_nhds h2)
       fun r hr => u6 P f hf r (le_of_lt hr)
     exact ContinuousAt.congr (a8 cK cK cK (P.mt.2.comp c1_)).continuousAt hev.symm
   · let U : Set (X × S2) := { r | |r.2.1.2| < 3 / 4 }
     have hUopen : IsOpen U := isOpen_lt (by fun_prop : Continuous fun r : X × S2 => |r.2.1.2|) cK
     have hqU : q ∈ U := by
      change |q.2.1.2| < 3 / 4; rw [abs_lt]; constructor <;> linarith
     have hneU : ∀ r : U, r.1.2.1.1 ≠ 0 := fun r => p4 (lt_trans r.2 (by norm_num))
     have huCont : Continuous (fun r : U => n4 r.1.2 (hneU r)) := by
      refine cSM ?_ _
      refine Continuous.div (by fun_prop) (by fun_prop) fun r =>
       oNz.mpr (norm_ne_zero_iff.mpr (hneU r))
     have hsCont : Continuous (fun r : U => max (0 : ℝ) (min 1 (r.1.2.1.2 + 1 / 2))) := by
      fun_prop
     have hcCont : Continuous (fun r : U => sqrt (max 0 (min 1 (r.1.2.1.2 + 1 / 2)) *
       (1 - max 0 (min 1 (r.1.2.1.2 + 1 / 2))))) :=
      cSq.comp (hsCont.mul (cK.sub hsCont))
     have hrestr : Continuous (fun r : U => d4 P f hf r.1) := by
      have heq : (fun r : U => d4 P f hf r.1) = fun r : U =>
       let s := max (0 : ℝ) (min 1 (r.1.2.1.2 + 1 / 2)); let c := sqrt (s * (1 - s))
       let u := n4 r.1.2 (hneU r)
       a0 (((1 - s : ℝ) : ℂ) • P.mt r.1.1) ((c : ℂ) • hf.ci (r.1.1, u))
        ((c : ℂ) • f (r.1.1, u)) ((s : ℂ) • P.mt r.1.1) := by
       ext r i j; unfold d4; simp [hneU r]
      rw [heq]; refine a8 ?_ ?_ ?_ ?_
      · exact (cOR.comp (cK.sub hsCont)).smul (P.mt.2.comp (c1_.comp cSv))
      · exact (cOR.comp hcCont).smul (hf.ci.2.comp ((c1_.comp cSv).prodMk huCont))
      · exact (cOR.comp hcCont).smul (f.2.comp ((c1_.comp cSv).prodMk huCont))
      · exact (cOR.comp hsCont).smul (P.mt.2.comp (c1_.comp cSv))
     exact (continuousOn_iff_continuous_domRestrict.mpr hrestr).continuousAt (hUopen.mem_nhds hqU)
def b4 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) :
 a1 (X × S2) (n + n) where
 mt := ⟨d4 P f hf, y7 P f hf⟩
 im q := by
  let s : ℝ := max 0 (min 1 (q.2.1.2 + 1 / 2)); have hs : 0 ≤ s ∧ s ≤ 1 := G8 q.2.1.2
  have hcsq : ((sqrt (s * (1 - s)) : ℝ) : ℂ) * ((sqrt (s * (1 - s)) : ℝ) : ℂ) =
   ((s * (1 - s) : ℝ) : ℂ) := by
   exact_mod_cast mul_self_sqrt (mul_nonneg hs.1 (sub_nonneg.mpr hs.2))
  change d4 P f hf q * d4 P f hf q = d4 P f hf q; unfold d4; dsimp only []; split_ifs with h
  · have h0 : s = 0 ∨ s = 1 := by
     have ht : q.2.1.2 ^ 2 = 1 := by simpa [h] using q.2.2
     rcases sq_eq_one_iff.mp ht with ht1 | ht1
     · right; dsimp only [s]; rw [ht1, min_eq_left (by norm_num), max_eq_right (by norm_num)]
     · left; dsimp only [s]; rw [ht1]; exact max_eq_left ((min_le_right _ _).trans (by norm_num))
    rcases h0 with hs0 | hs1
    · simp [a5, P.im q.1, show max 0 (min 1 (q.2.1.2 + 2⁻¹)) = 0 by simpa [s, one_div] using hs0]
    · simp [a5, P.im q.1, show max 0 (min 1 (q.2.1.2 + 2⁻¹)) = 1 by simpa [s, one_div] using hs1]
  · obtain ⟨hgL, hgR, hfg, hgf⟩ := hf.cp q.1 (n4 q.2 h)
    rw [a5]
    simp only [smM, mSm, smul_smul, P.im q.1, hf.left, hf.right, hgL, hgR, hfg, hgf, ← add_smul]
    congr 1
    · congr 1; rw [hcsq]; push_cast; ring
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
    · congr 1; rw [hcsq]; push_cast; ring
lemma p5 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) (F : C((uI × X) × S1, Q_ n))
 (hF : a4 (P.pb ⟨snd, c2_⟩) F) :
 (b4 P ⟨fun q => F ((0, q.1), q.2), by fun_prop⟩
  ⟨fun x u => hF.left (0, x) u, fun x u => hF.right (0, x) u, fun x u => hF.unit (0, x) u⟩).k =
 (b4 P ⟨fun q => F ((1, q.1), q.2), by fun_prop⟩
  ⟨fun x u => hF.left (1, x) u, fun x u => hF.right (1, x) u,
    fun x u => hF.unit (1, x) u⟩).k := by
 let H : a1 (uI × (X × S2)) (n + n) := (b4 (P.pb ⟨snd, c2_⟩) F hF).pb
   ⟨fun r => ((r.1, r.2.1), r.2.2), by fun_prop⟩
 have h0 : H.pb ⟨fun q => (0, q), by fun_prop⟩ =
  b4 P ⟨fun q => F ((0, q.1), q.2), by fun_prop⟩
   ⟨fun x u => hF.left (0, x) u, fun x u => hF.right (0, x) u,
     fun x u => hF.unit (0, x) u⟩ := by
  apply a1.ext; intro q i j
  change d4 (P.pb ⟨snd, c2_⟩) F hF ((0, q.1), q.2) i j = d4 P _ _ q i j
  unfold d4; split_ifs <;> rfl
 have h1 : H.pb ⟨fun q => (1, q), by fun_prop⟩ =
  b4 P ⟨fun q => F ((1, q.1), q.2), by fun_prop⟩
   ⟨fun x u => hF.left (1, x) u, fun x u => hF.right (1, x) u,
     fun x u => hF.unit (1, x) u⟩ := by
  apply a1.ext; intro q i j
  change d4 (P.pb ⟨snd, c2_⟩) F hF ((1, q.1), q.2) i j = d4 P _ _ q i j
  unfold d4; split_ifs <;> rfl
 rw [← h0, ← h1]; exact K0.eh H
private lemma m0 {p q : ℕ} (A : Q_ p) (B : M_ p q) (C : M_ q p) (D : Q_ q) (s t : Fin p ⊕ Fin q) :
 a0 A B C D (fS s) (fS t) = fromBlocks A B C D s t := by
 simp only [a0, rAp, bAp, sSa]
private lemma I0 {p q : ℕ} (A : Q_ p) (B : M_ p q) (C : M_ q p) (D : Q_ q) (i j : Fin p) :
 a0 A B C D (Fin.castAdd q i) (Fin.castAdd q j) = A i j :=
 m0 A B C D (Sum.inl i) (Sum.inl j)
private lemma I1 {p q : ℕ} (A : Q_ p) (B : M_ p q) (C : M_ q p) (D : Q_ q) (i : Fin p) (j : Fin q) :
 a0 A B C D (Fin.castAdd q i) (Fin.natAdd p j) = B i j :=
 m0 A B C D (Sum.inl i) (Sum.inr j)
private lemma I3 {p q : ℕ} (A : Q_ p) (B : M_ p q) (C : M_ q p) (D : Q_ q) (i : Fin q) (j : Fin p) :
 a0 A B C D (Fin.natAdd p i) (Fin.castAdd q j) = C i j :=
 m0 A B C D (Sum.inr i) (Sum.inl j)
private lemma I4 {p q : ℕ} (A : Q_ p) (B : M_ p q) (C : M_ q p) (D : Q_ q) (i j : Fin q) :
 a0 A B C D (Fin.natAdd p i) (Fin.natAdd p j) = D i j :=
 m0 A B C D (Sum.inr i) (Sum.inr j)
lemma p7 {X : Type} [TS X] {m n : ℕ} (P₁ : a1 X m) (f₁ : C(X × S1, Q_ m)) (hf₁ : a4 P₁ f₁)
 (P₂ : a1 X n) (f₂ : C(X × S1, Q_ n)) (hf₂ : a4 P₂ f₂) :
 (b4 (P₁.ds P₂) ⟨fun q => a0 (f₁ q) 0 0 (f₂ q), a8 f₁.2 cK cK f₂.2⟩
  ⟨fun x u => by simp [a1.ds, a5, hf₁.left, hf₂.left],
    fun x u => by simp [a1.ds, a5, hf₁.right, hf₂.right],
    fun x u => by
     obtain ⟨_, _, fg1, gf1⟩ := hf₁.cp x u; obtain ⟨_, _, fg2, gf2⟩ := hf₂.cp x u
     have h1 : (1 : Q_ (m + n)) = a0 1 0 0 1 := by
      ext i j; simp only [a0, rAp, bAp, oAp, ← fS.symm.injective.eq_iff]
      cases fS.symm i <;> cases fS.symm j <;> simp [oAp]
     let N := a0 (hf₁.ci (x, u) + (1 - P₁.mt x)) 0 0 (hf₂.ci (x, u) + (1 - P₂.mt x))
     refine iUE.mpr ⟨N, ?_, ?_⟩
     · have heq : a0 (f₁ (x, u)) 0 0 (f₂ (x, u)) + (1 - (P₁.ds P₂).mt x) =
        a0 (f₁ (x, u) + (1 - P₁.mt x)) 0 0 (f₂ (x, u) + (1 - P₂.mt x)) := by
        ext i j; simp only [a1.ds, h1, a0, aAp, sAp, rAp, bAp]
        obtain ⟨i₁ | i₂, rfl⟩ := sSj i <;> obtain ⟨j₁ | j₂, rfl⟩ := sSj j <;> simp
       change (a0 (f₁ (x, u)) 0 0 (f₂ (x, u)) + (1 - (P₁.ds P₂).mt x)) * N = 1
       rw [heq]; dsimp only [N]; rw [a5]
       have b1 : (f₁ (x, u) + (1 - P₁.mt x)) * (hf₁.ci (x, u) + (1 - P₁.mt x)) = 1 := by
        have := (hf₁.cp x u).1
        simp only [add_mul, mul_add, fg1, mul_sub, sub_mul, mul_one, one_mul,
         hf₁.right, this, P₁.im x]; abel
       have b2 : (f₂ (x, u) + (1 - P₂.mt x)) * (hf₂.ci (x, u) + (1 - P₂.mt x)) = 1 := by
        have := (hf₂.cp x u).1
        simp only [add_mul, mul_add, fg2, mul_sub, sub_mul, mul_one, one_mul,
         hf₂.right, this, P₂.im x]; abel
       simp [b1, b2, ← h1]
     · have heq : a0 (f₁ (x, u)) 0 0 (f₂ (x, u)) + (1 - (P₁.ds P₂).mt x) =
        a0 (f₁ (x, u) + (1 - P₁.mt x)) 0 0 (f₂ (x, u) + (1 - P₂.mt x)) := by
        ext i j; simp only [a1.ds, h1, a0, aAp, sAp, rAp, bAp]
        obtain ⟨i₁ | i₂, rfl⟩ := sSj i <;> obtain ⟨j₁ | j₂, rfl⟩ := sSj j <;> simp
       change N * (a0 (f₁ (x, u)) 0 0 (f₂ (x, u)) + (1 - (P₁.ds P₂).mt x)) = 1
       rw [heq]; dsimp only [N]; rw [a5]
       have b1 : (hf₁.ci (x, u) + (1 - P₁.mt x)) * (f₁ (x, u) + (1 - P₁.mt x)) = 1 := by
        have := (hf₁.cp x u).2.1
        simp only [add_mul, mul_add, gf1, mul_sub, sub_mul, mul_one, one_mul,
         hf₁.left, this, P₁.im x]; abel
       have b2 : (hf₂.ci (x, u) + (1 - P₂.mt x)) * (f₂ (x, u) + (1 - P₂.mt x)) = 1 := by
        have := (hf₂.cp x u).2.1
        simp only [add_mul, mul_add, gf2, mul_sub, sub_mul, mul_one, one_mul,
         hf₂.left, this, P₂.im x]; abel
       simp [b1, b2, ← h1]⟩).k =
  (b4 P₁ f₁ hf₁).k + (b4 P₂ f₂ hf₂).k := by
 let eSum : (Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n) ≃ (Fin m ⊕ Fin m) ⊕ (Fin n ⊕ Fin n) :=
  Equiv.sumSumSumComm (Fin m) (Fin n) (Fin m) (Fin n)
 let e : Fin ((m + n) + (m + n)) ≃ Fin ((m + m) + (n + n)) := fS.symm.trans
   (((Equiv.sumCongr fS.symm fS.symm).trans eSum).trans ((Equiv.sumCongr fS fS).trans fS))
 rw [← a1.k0_dsum]; refine ((a1.equiv_reindex e _).trans ?_).ke
 suffices heq : (b4 (P₁.ds P₂) _ _).reindex e =
  (b4 P₁ f₁ hf₁).ds (b4 P₂ f₂ hf₂) by rw [heq]; exact a2.refl _
 have hcinv : ∀ (x : X) (u : S1) (hf12 : a4 (P₁.ds P₂)
  ⟨fun q => a0 (f₁ q) 0 0 (f₂ q), a8 f₁.2 cK cK f₂.2⟩),
  hf12.ci (x, u) = a0 (hf₁.ci (x, u)) 0 0 (hf₂.ci (x, u)) := by
  intro x u hf12; obtain ⟨gL1, _, _, gf1⟩ := hf₁.cp x u
  obtain ⟨gL2, _, _, gf2⟩ := hf₂.cp x u; obtain ⟨_, gR12, fg12, _⟩ := hf12.cp x u
  calc hf12.ci (x, u)
        = (P₁.ds P₂).mt x * hf12.ci (x, u) := (hf12.cp x u).1.symm
   _ = (a0 (hf₁.ci (x, u)) 0 0 (hf₂.ci (x, u)) *
    a0 (f₁ (x, u)) 0 0 (f₂ (x, u))) * hf12.ci (x, u) := by
    simp [a1.ds, a5, gf1, gf2]
   _ = a0 (hf₁.ci (x, u)) 0 0 (hf₂.ci (x, u)) * (P₁.ds P₂).mt x := by
    rw [mA]; exact congrArg _ fg12
   _ = a0 (hf₁.ci (x, u)) 0 0 (hf₂.ci (x, u)) := by
    have h1 := (hf₁.cp x u).2.1; have h2 := (hf₂.cp x u).2.1; simp [a1.ds, a5, h1, h2]
 apply a1.ext; intro q i j
 simp only [a1.reindex, a1.ds, b4]
 change d4 (P₁.ds P₂) _ _ q (e.symm i) (e.symm j) = a0 (d4 P₁ f₁ hf₁ q) 0 0 (d4 P₂ f₂ hf₂ q) i j
 unfold d4; dsimp only []; obtain ⟨si, rfl⟩ := e.surjective i
 obtain ⟨sj, rfl⟩ := e.surjective j; rw [e.symm_apply_apply, e.symm_apply_apply]
 obtain ⟨ti, rfl⟩ := sSj si; obtain ⟨tj, rfl⟩ := sSj sj
 have he : ∀ t, e (fS t) = fS (Sum.map fS fS
   (eSum (Sum.map fS.symm fS.symm t))) := fun t => by
  simp [e]
 have e1 : ∀ x, eSum (Sum.inl (Sum.inl x)) = Sum.inl (Sum.inl x) := fun _ => rfl
 have e2 : ∀ x, eSum (Sum.inl (Sum.inr x)) = Sum.inr (Sum.inl x) := fun _ => rfl
 have e3 : ∀ x, eSum (Sum.inr (Sum.inl x)) = Sum.inl (Sum.inr x) := fun _ => rfl
 have e4 : ∀ x, eSum (Sum.inr (Sum.inr x)) = Sum.inr (Sum.inr x) := fun _ => rfl
 rw [he ti, he tj, m0]; split_ifs with hz
 · rcases ti with i₁ | i₂ <;> rcases tj with j₁ | j₂
   · obtain ⟨a | a, rfl⟩ := sSj i₁ <;>
      obtain ⟨b | b, rfl⟩ := sSj j₁ <;>
      (dsimp only [a1.ds, ContinuousMap.coe_mk, map_inl, map_inr]
       repeat first
        | rw [sSa] | rw [e1] | rw [e2] | rw [e3] | rw [e4]
        | rw [map_inl] | rw [map_inr] | rw [m0]
        | rw [fB1] | rw [fB2] | rw [fB3] | rw [fB4]
        | rw [smA] | rw [zAp] | rw [sEM] | rw [mul_zero])
   · obtain ⟨a | a, rfl⟩ := sSj i₁ <;>
      obtain ⟨b | b, rfl⟩ := sSj j₂ <;>
      (dsimp only [a1.ds, ContinuousMap.coe_mk, map_inl, map_inr]
       repeat first
        | rw [sSa] | rw [e1] | rw [e2] | rw [e3] | rw [e4]
        | rw [map_inl] | rw [map_inr] | rw [m0]
        | rw [fB1] | rw [fB2] | rw [fB3] | rw [fB4]
        | rw [smA] | rw [zAp] | rw [sEM] | rw [mul_zero])
   · obtain ⟨a | a, rfl⟩ := sSj i₂ <;>
      obtain ⟨b | b, rfl⟩ := sSj j₁ <;>
      (dsimp only [a1.ds, ContinuousMap.coe_mk, map_inl, map_inr]
       repeat first
        | rw [sSa] | rw [e1] | rw [e2] | rw [e3] | rw [e4]
        | rw [map_inl] | rw [map_inr] | rw [m0]
        | rw [fB1] | rw [fB2] | rw [fB3] | rw [fB4]
        | rw [smA] | rw [zAp] | rw [sEM] | rw [mul_zero])
   · obtain ⟨a | a, rfl⟩ := sSj i₂ <;>
      obtain ⟨b | b, rfl⟩ := sSj j₂ <;>
      (dsimp only [a1.ds, ContinuousMap.coe_mk, map_inl, map_inr]
       repeat first
        | rw [sSa] | rw [e1] | rw [e2] | rw [e3] | rw [e4]
        | rw [map_inl] | rw [map_inr] | rw [m0]
        | rw [fB1] | rw [fB2] | rw [fB3] | rw [fB4]
        | rw [smA] | rw [zAp] | rw [sEM] | rw [mul_zero])
 · rw [hcinv]
   rcases ti with i₁ | i₂ <;> rcases tj with j₁ | j₂
   · obtain ⟨a | a, rfl⟩ := sSj i₁ <;>
      obtain ⟨b | b, rfl⟩ := sSj j₁ <;>
      (dsimp only [a1.ds, ContinuousMap.coe_mk, map_inl, map_inr]
       repeat first
        | rw [sSa] | rw [e1] | rw [e2] | rw [e3] | rw [e4]
        | rw [map_inl] | rw [map_inr] | rw [m0]
        | rw [fB1] | rw [fB2] | rw [fB3] | rw [fB4]
        | rw [smA] | rw [zAp] | rw [sEM] | rw [mul_zero])
   · obtain ⟨a | a, rfl⟩ := sSj i₁ <;>
      obtain ⟨b | b, rfl⟩ := sSj j₂ <;>
      (dsimp only [a1.ds, ContinuousMap.coe_mk, map_inl, map_inr]
       repeat first
        | rw [sSa] | rw [e1] | rw [e2] | rw [e3] | rw [e4]
        | rw [map_inl] | rw [map_inr] | rw [m0]
        | rw [fB1] | rw [fB2] | rw [fB3] | rw [fB4]
        | rw [smA] | rw [zAp] | rw [sEM] | rw [mul_zero])
   · obtain ⟨a | a, rfl⟩ := sSj i₂ <;>
      obtain ⟨b | b, rfl⟩ := sSj j₁ <;>
      (dsimp only [a1.ds, ContinuousMap.coe_mk, map_inl, map_inr]
       repeat first
        | rw [sSa] | rw [e1] | rw [e2] | rw [e3] | rw [e4]
        | rw [map_inl] | rw [map_inr] | rw [m0]
        | rw [fB1] | rw [fB2] | rw [fB3] | rw [fB4]
        | rw [smA] | rw [zAp] | rw [sEM] | rw [mul_zero])
   · obtain ⟨a | a, rfl⟩ := sSj i₂ <;>
      obtain ⟨b | b, rfl⟩ := sSj j₂ <;>
      (dsimp only [a1.ds, ContinuousMap.coe_mk, map_inl, map_inr]
       repeat first
        | rw [sSa] | rw [e1] | rw [e2] | rw [e3] | rw [e4]
        | rw [map_inl] | rw [map_inr] | rw [m0]
        | rw [fB1] | rw [fB2] | rw [fB3] | rw [fB4]
        | rw [smA] | rw [zAp] | rw [sEM] | rw [mul_zero])
lemma i3 {X : Type} [TS X] {m n : ℕ} (P : a1 X m) (f : C(X × S1, Q_ m)) (hf : a4 P f)
 (Q : a1 X n) (f' : C(X × S1, Q_ n)) (hf' : a4 Q f')
 (u₁ u₂ : C(X, M_ m n)) (v₁ v₂ : C(X, M_ n m))
 (huv₁ : ∀ x, u₁ x * v₁ x = P.mt x) (hvu₁ : ∀ x, v₁ x * u₁ x = Q.mt x)
 (_hu₁L : ∀ x, P.mt x * u₁ x = u₁ x) (hu₁R : ∀ x, u₁ x * Q.mt x = u₁ x)
 (_hv₁L : ∀ x, Q.mt x * v₁ x = v₁ x) (hv₁R : ∀ x, v₁ x * P.mt x = v₁ x)
 (huv₂ : ∀ x, u₂ x * v₂ x = P.mt x) (hvu₂ : ∀ x, v₂ x * u₂ x = Q.mt x)
 (_hu₂L : ∀ x, P.mt x * u₂ x = u₂ x) (hu₂R : ∀ x, u₂ x * Q.mt x = u₂ x)
 (_hv₂L : ∀ x, Q.mt x * v₂ x = v₂ x) (hv₂R : ∀ x, v₂ x * P.mt x = v₂ x)
 (hinter : ∀ x u, f' (x, u) = v₂ x * f (x, u) * u₁ x) :
 a2 (b4 P f hf) (b4 Q f' hf') := by
 have hcinv : ∀ x u, hf'.ci (x, u) = v₁ x * hf.ci (x, u) * u₂ x := fun x u => by
  obtain ⟨gL, gR, _, gf⟩ := hf.cp x u; obtain ⟨g'L, _, f'g', _⟩ := hf'.cp x u
  calc hf'.ci (x, u) = Q.mt x * hf'.ci (x, u) := g'L.symm
   _ = (v₁ x * hf.ci (x, u) * u₂ x) * f' (x, u) * hf'.ci (x, u) := by
    rw [hinter x u]
    have : v₁ x * hf.ci (x, u) * u₂ x * (v₂ x * f (x, u) * u₁ x) = Q.mt x := by
     calc v₁ x * hf.ci (x, u) * u₂ x * (v₂ x * f (x, u) * u₁ x)
           = v₁ x * (hf.ci (x, u) * (u₂ x * v₂ x) * f (x, u)) * u₁ x := by
            simp only [mA]
      _ = v₁ x * P.mt x * u₁ x := by rw [huv₂, gR, gf]
      _ = Q.mt x := by rw [hv₁R, hvu₁]
    rw [this]
   _ = v₁ x * hf.ci (x, u) * u₂ x * Q.mt x := by rw [mA, f'g']
   _ = v₁ x * hf.ci (x, u) * u₂ x := by rw [mA, hu₂R]
 let U : C(X × S2, M_ (m + m) (n + n)) :=
  ⟨fun q => a0 (u₁ q.1) 0 0 (u₂ q.1), a8 (u₁.2.comp c1_) cK cK (u₂.2.comp c1_)⟩
 let V : C(X × S2, M_ (n + n) (m + m)) :=
  ⟨fun q => a0 (v₁ q.1) 0 0 (v₂ q.1), a8 (v₁.2.comp c1_) cK cK (v₂.2.comp c1_)⟩
 have hConj : ∀ q, U q * (b4 Q f' hf').mt q * V q = (b4 P f hf).mt q := by
  intro q; change a0 (u₁ q.1) 0 0 (u₂ q.1) * d4 Q f' hf' q * a0 (v₁ q.1) 0 0 (v₂ q.1) = d4 P f hf q
  unfold d4; dsimp only []; split_ifs with hz
  · rw [a5, a5]
    simp [hu₁R, huv₁, hu₂R, huv₂]
  · obtain ⟨gL, gR, _, _⟩ := hf.cp q.1 (n4 q.2 hz)
    rw [hcinv, hinter, a5, a5]
    have hc1 : u₁ q.1 * (v₁ q.1 * hf.ci (q.1, n4 q.2 hz) * u₂ q.1) * v₂ q.1 =
     hf.ci (q.1, n4 q.2 hz) := by
     calc _ = (u₁ q.1 * v₁ q.1) * hf.ci (q.1, n4 q.2 hz) * (u₂ q.1 * v₂ q.1) := by
           simp only [mA]
      _ = _ := by rw [huv₁, huv₂, gL, gR]
    have hc2 : u₂ q.1 * (v₂ q.1 * f (q.1, n4 q.2 hz) * u₁ q.1) * v₁ q.1 =
     f (q.1, n4 q.2 hz) := by
     calc _ = (u₂ q.1 * v₂ q.1) * f (q.1, n4 q.2 hz) * (u₁ q.1 * v₁ q.1) := by
           simp only [mA]
      _ = _ := by rw [huv₂, huv₁, hf.left, hf.right]
    simp [hc1, hc2, hu₁R, huv₁, hu₂R, huv₂]
 have hConj' : ∀ q, V q * (b4 P f hf).mt q * U q = (b4 Q f' hf').mt q := by
  intro q; change a0 (v₁ q.1) 0 0 (v₂ q.1) * d4 P f hf q * a0 (u₁ q.1) 0 0 (u₂ q.1) = d4 Q f' hf' q
  unfold d4; dsimp only []; split_ifs with hz
  · rw [a5, a5]
    simp [hv₁R, hvu₁, hv₂R, hvu₂]
  · rw [hcinv, hinter, a5, a5]
    simp [hv₁R, hvu₁, hv₂R, hvu₂]
 refine a2.uv
  ⟨fun q => (b4 P f hf).mt q * U q * (b4 Q f' hf').mt q, by fun_prop⟩
  ⟨fun q => (b4 Q f' hf').mt q * V q * (b4 P f hf).mt q, by fun_prop⟩
  (fun q => by
   change (b4 P f hf).mt q * U q * (b4 Q f' hf').mt q *
    ((b4 Q f' hf').mt q * V q * (b4 P f hf).mt q) = (b4 P f hf).mt q
   have : (b4 P f hf).mt q * U q * (b4 Q f' hf').mt q *
    ((b4 Q f' hf').mt q * V q * (b4 P f hf).mt q) =
    (b4 P f hf).mt q * (U q * (b4 Q f' hf').mt q * V q) * (b4 P f hf).mt q := by
    simp only [mA]; rw [← mA ((b4 Q f' hf').mt q), (b4 Q f' hf').im q]
   rw [this, hConj q, (b4 P f hf).im q, (b4 P f hf).im q])
  (fun q => by
   change (b4 Q f' hf').mt q * V q * (b4 P f hf).mt q *
    ((b4 P f hf).mt q * U q * (b4 Q f' hf').mt q) = (b4 Q f' hf').mt q
   have : (b4 Q f' hf').mt q * V q * (b4 P f hf).mt q *
    ((b4 P f hf).mt q * U q * (b4 Q f' hf').mt q) =
    (b4 Q f' hf').mt q * (V q * (b4 P f hf).mt q * U q) * (b4 Q f' hf').mt q := by
    simp only [mA]; rw [← mA ((b4 P f hf).mt q), (b4 P f hf).im q]
   rw [this, hConj' q, (b4 Q f' hf').im q, (b4 Q f' hf').im q])
lemma o1 {A B : Type} [TS A] [TS B]
 {f : A → B} {S T : Set A} (hS : IsClosed S) (hT : IsClosed T) (hST : S ∪ T = sUn)
 (hfS : Continuous (fun a : S => f a.1)) (hfT : Continuous (fun a : T => f a.1)) :
 Continuous f := by
 rw [continuous_iff_isClosed]; intro K hK
 have heq : f ⁻¹' K = Subtype.val '' ((fun a : S => f a.1) ⁻¹' K) ∪
  Subtype.val '' ((fun a : T => f a.1) ⁻¹' K) := by
  ext a; constructor
  · intro ha
    rcases (Set.ext_iff.mp hST a).mpr (sMU a) with haS | haT
    · exact Or.inl ⟨⟨a, haS⟩, ha, rfl⟩
    · exact Or.inr ⟨⟨a, haT⟩, ha, rfl⟩
  · rintro (⟨⟨_, _⟩, ha, rfl⟩ | ⟨⟨_, _⟩, ha, rfl⟩) <;> exact ha
 rw [heq]
 exact (hS.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.preimage hfS)).union
  (hT.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.preimage hfT))
lemma n2 {X : Type} [TS X] [CS X] {m n : ℕ} (Q : a1 (X × S2) m) (P : a1 X n)
 (uP : C(X × k8, M_ m n)) (vP : C(X × k8, M_ n m))
 (hPuv : ∀ x w, uP (x, w) * vP (x, w) = Q.mt (x, ofC w.1))
 (hPvu : ∀ x w, vP (x, w) * uP (x, w) = P.mt x)
 (hPuR : ∀ x w, uP (x, w) * P.mt x = uP (x, w))
 (hPvL : ∀ x w, P.mt x * vP (x, w) = vP (x, w))
 (uM : C(X × k8, M_ m n)) (vM : C(X × k8, M_ n m))
 (hMuv : ∀ x w, uM (x, w) * vM (x, w) = Q.mt (x, f7 (ofC w.1)))
 (hMvu : ∀ x w, vM (x, w) * uM (x, w) = P.mt x)
 (hMuR : ∀ x w, uM (x, w) * P.mt x = uM (x, w))
 (hMvL : ∀ x w, P.mt x * vM (x, w) = vM (x, w)) :
 let f : C(X × S1, Q_ n) :=
  ⟨fun q => vM (q.1, ⟨star q.2.1, by rw [rSt, normSq_conj, q.2.2]⟩) *
    uP (q.1, ⟨q.2.1, q.2.2.le⟩), by fun_prop⟩
 ∃ hf : a4 P f, Q.k = (b4 P f hf).k := by
 intro f; let s1D : S1 → k8 := fun u => ⟨u.1, u.2.le⟩
 let s1Ds : S1 → k8 := fun u => ⟨star u.1, by rw [rSt, normSq_conj, u.2]⟩
 have hfg : ∀ x u, f (x, u) * (vP (x, s1D u) * uM (x, s1Ds u)) = P.mt x := fun x u => by
  change vM (x, s1Ds u) * uP (x, s1D u) * (vP (x, s1D u) * uM (x, s1Ds u)) = P.mt x
  have hq : Q.mt (x, ofC (s1D u).1) = Q.mt (x, f7 (ofC (s1Ds u).1)) := by
   change Q.mt (x, ofC u.1) = Q.mt (x, f7 (ofC (star u.1))); rw [B8, k9]
  calc vM (x, s1Ds u) * uP (x, s1D u) * (vP (x, s1D u) * uM (x, s1Ds u))
        = vM (x, s1Ds u) * (uP (x, s1D u) * vP (x, s1D u)) * uM (x, s1Ds u) := by
         simp only [mA]
   _ = vM (x, s1Ds u) * (uM (x, s1Ds u) * vM (x, s1Ds u)) * uM (x, s1Ds u) := by
    rw [hPuv, hq, ← hMuv]
   _ = P.mt x := by
    rw [← mA, hMvu, mA, hMvu, P.im x]
 have hgf : ∀ x u, (vP (x, s1D u) * uM (x, s1Ds u)) * f (x, u) = P.mt x := fun x u => by
  change vP (x, s1D u) * uM (x, s1Ds u) * (vM (x, s1Ds u) * uP (x, s1D u)) = P.mt x
  have hq : Q.mt (x, f7 (ofC (s1Ds u).1)) = Q.mt (x, ofC (s1D u).1) := by
   change Q.mt (x, f7 (ofC (star u.1))) = Q.mt (x, ofC u.1); rw [B8, k9]
  calc vP (x, s1D u) * uM (x, s1Ds u) * (vM (x, s1Ds u) * uP (x, s1D u))
        = vP (x, s1D u) * (uM (x, s1Ds u) * vM (x, s1Ds u)) * uP (x, s1D u) := by
         simp only [mA]
   _ = vP (x, s1D u) * (uP (x, s1D u) * vP (x, s1D u)) * uP (x, s1D u) := by
    rw [hMuv, hq, ← hPuv]
   _ = P.mt x := by
    rw [← mA, hPvu, mA, hPvu, P.im x]
 have hf : a4 P f :=
  ⟨fun x u => by change P.mt x * (vM (x, s1Ds u) * uP (x, s1D u)) = vM (x, s1Ds u) * uP (x,
                  s1D u); rw [← mA, hMvL],
    fun x u => by change vM (x, s1Ds u) * uP (x, s1D u) * P.mt x = vM (x, s1Ds u) * uP (x,
                   s1D u); rw [mA, hPuR],
    fun x u => by
     let g := vP (x, s1D u) * uM (x, s1Ds u)
     have hgL : P.mt x * g = g := by dsimp only [g]; rw [← mA, hPvL]
     have hgR : g * P.mt x = g := by dsimp only [g]; rw [mA, hMuR]
     have hfL : P.mt x * f (x, u) = f (x, u) := by
      change P.mt x * (vM _ * uP _) = _; rw [← mA, hMvL]; rfl
     have hfR : f (x, u) * P.mt x = f (x, u) := by
      change (vM _ * uP _) * P.mt x = _; rw [mA, hPuR]; rfl
     refine iUE.mpr ⟨g + (1 - P.mt x),
      by change (f (x, u) + (1 - P.mt x)) * (g + (1 - P.mt x)) = 1
         simp only [add_mul, mul_add, show f (x, u) * g = P.mt x from hfg x u, mul_sub,
          sub_mul, mul_one, one_mul, hfR, hgL, P.im x]; abel,
      by change (g + (1 - P.mt x)) * (f (x, u) + (1 - P.mt x)) = 1
         simp only [add_mul, mul_add, show g * f (x, u) = P.mt x from hgf x u, mul_sub,
          sub_mul, mul_one, one_mul, hfL, hgR, P.im x]; abel⟩⟩
 have hcinv : ∀ x u, hf.ci (x, u) = vP (x, s1D u) * uM (x, s1Ds u) := fun x u => by
  obtain ⟨gL, _, fg, _⟩ := hf.cp x u
  calc hf.ci (x, u) = P.mt x * hf.ci (x, u) := gL.symm
   _ = vP (x, s1D u) * uM (x, s1Ds u) * f (x, u) * hf.ci (x, u) := by rw [hgf]
   _ = vP (x, s1D u) * uM (x, s1Ds u) * P.mt x := by rw [mA, fg]
   _ = vP (x, s1D u) * uM (x, s1Ds u) := by rw [mA, hMuR]
 let τfn : ℝ → ℝ := fun t => min 0 (2 * t + 1) + max 0 (2 * t - 1)
 have hτcont : Continuous τfn := by fun_prop
 have hτ_neg : ∀ {t : ℝ}, t ≤ -1 / 2 → τfn t = 2 * t + 1 := fun ht => by
  dsimp only [τfn]; rw [min_eq_right (by linarith), max_eq_left (by linarith), add_zero]
 have hτ_pos : ∀ {t : ℝ}, 1 / 2 ≤ t → τfn t = 2 * t - 1 := fun ht => by
  dsimp only [τfn]; rw [min_eq_left (by linarith), max_eq_right (by linarith), zero_add]
 have hτ_mid : ∀ {t : ℝ}, -1 / 2 ≤ t → t ≤ 1 / 2 → τfn t = 0 := fun h1 h2 => by
  dsimp only [τfn]; rw [min_eq_left (by linarith), max_eq_left (by linarith), add_zero]
 have hτ_one : τfn 1 = 1 := by rw [hτ_pos (by norm_num)]; norm_num
 have hτ_none : τfn (-1) = -1 := by rw [hτ_neg (by norm_num)]; norm_num
 have hτbdd : ∀ p : S2, |τfn p.1.2| ≤ 1 := fun p => by
  have h1 := (p9 p); have h2 := (w2 p); rcases le_total p.1.2 (-1 / 2) with ha | ha
  · rw [hτ_neg ha, abs_le]; constructor <;> linarith
  · rcases le_total (1 / 2) p.1.2 with hb | hb
    · rw [hτ_pos hb, abs_le]; constructor <;> linarith
    · rw [hτ_mid ha hb, abs_zero]; norm_num
 let σ : S2 → S2 := fun p =>
  let t' := τfn p.1.2; let r := if p.1.1 = 0 then (0 : ℝ) else sqrt (max 0 (1 - t' ^ 2)) / ‖p.1.1‖
  ⟨((r : ℂ) * p.1.1, t'), by
    have ht' : 0 ≤ 1 - t' ^ 2 := by have hb := abs_le.mp (hτbdd p); dsimp only [t']; nlinarith
    by_cases hz : p.1.1 = 0
    · have htp : p.1.2 ^ 2 = 1 := by simpa [hz] using p.2
      have ht'1 : t' ^ 2 = 1 := by
       rcases sq_eq_one_iff.mp htp with h | h <;> dsimp only [t'] <;> rw [h] <;> simp [hτ_one,
         hτ_none]
      simp [hz, ht'1]
    · have hnr : normSq (r : ℂ) = (1 - t' ^ 2) / ‖p.1.1‖ ^ 2 := by
       simp only [r, hz, ↓reduceIte, normSq_ofReal, ← sq, div_pow, max_eq_right ht', sq_sqrt ht']
      rw [map_mul, hnr, normSq_eq_norm_sq]
      have hn : ‖p.1.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
      field_simp; ring⟩
 have hσcont : Continuous σ := by
  refine cSM (Continuous.prodMk ?_ (hτcont.comp (by fun_prop))) _
  rw [continuous_iff_continuousAt]; intro p; by_cases hz : p.1.1 ≠ 0
  · have hev : (fun q : S2 => ((if q.1.1 = 0 then (0 : ℝ) else
     sqrt (max 0 (1 - (τfn q.1.2) ^ 2)) / ‖q.1.1‖ : ℝ) : ℂ) * q.1.1) =ᶠ[nhds p]
     fun q : S2 => ((sqrt (max 0 (1 - (τfn q.1.2) ^ 2)) / ‖q.1.1‖ : ℝ) : ℂ) * q.1.1 :=
     Filter.eventually_of_mem
      (IsOpen.mem_nhds (IsOpen.preimage (by fun_prop : Continuous fun q : S2 =>
        q.1.1) (@isOpen_compl_singleton ℂ _ _ 0)) hz)
      fun q (hq : q.1.1 ≠ 0) => by simp [hq]
    refine ContinuousAt.congr ?_ hev.symm
    refine ContinuousAt.mul (cOR.continuousAt.comp ?_)
     (by fun_prop : Continuous fun q : S2 => q.1.1).continuousAt
    exact ContinuousAt.div (cSq.comp (cK.max
      (cK.sub ((hτcont.comp (by fun_prop)).pow 2)))).continuousAt
     (by fun_prop : Continuous fun q : S2 => ‖q.1.1‖).continuousAt (norm_ne_zero_iff.mpr hz)
  · push Not at hz
    have hval0 : ((if p.1.1 = 0 then (0 : ℝ) else
     sqrt (max 0 (1 - (τfn p.1.2) ^ 2)) / ‖p.1.1‖ : ℝ) : ℂ) * p.1.1 = 0 := by simp [hz]
    rw [Metric.continuousAt_iff]; intro ε hε
    have h0 : ContinuousAt (fun q : S2 => sqrt (max 0 (1 - (τfn q.1.2) ^ 2))) p := (cSq.comp (cK.max
      (cK.sub ((hτcont.comp (by fun_prop)).pow 2)))).continuousAt
    have hp0 : sqrt (max 0 (1 - (τfn p.1.2) ^ 2)) = 0 := by
     have htp : p.1.2 ^ 2 = 1 := by simpa [hz] using p.2
     have ht'1 : (τfn p.1.2) ^ 2 = 1 := by
      rcases sq_eq_one_iff.mp htp with h | h <;> rw [h] <;> simp [hτ_one, hτ_none]
     simp [ht'1]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp h0 ε hε; refine ⟨δ, hδ, fun q hq => ?_⟩
    rw [hval0, dist_zero_right]; by_cases hqz : q.1.1 = 0
    · simp [hqz, hε]
    · simp only [hqz, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg
       (div_nonneg (sqrt_nonneg _) (norm_nonneg _)),
       div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hqz)]
      have := hball hq
      have hthis := hball hq
      rw [hp0, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)] at hthis
      exact hthis
 have hQσ : Q.k = (Q.pb ⟨fun q : X × S2 => (q.1, σ q.2), by fun_prop⟩).k := by
  let raw : uI × S2 → ℂ × ℝ := fun r =>
   (((1 - r.1.1 : ℝ) : ℂ) * r.2.1.1 + (r.1.1 : ℂ) * (σ r.2).1.1,
    (1 - r.1.1) * r.2.1.2 + r.1.1 * (σ r.2).1.2)
  have hraw_ne : ∀ r, normSq (raw r).1 + (raw r).2 ^ 2 ≠ 0 := by
   intro ⟨s, p⟩; have hs0 : 0 ≤ s.1 := s.2.1; have hs1 : s.1 ≤ 1 := s.2.2
   intro h0; have hnn1 : 0 ≤ normSq (raw (s, p)).1 := normSq_nonneg _
   have hnn2 : 0 ≤ (raw (s, p)).2 ^ 2 := sq_nonneg _
   have hz0 : (raw (s, p)).1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
   have ht0 : (raw (s, p)).2 = 0 := sq_eq_zero_iff.mp (by linarith); by_cases hpz : p.1.1 = 0
   · have htp : p.1.2 ^ 2 = 1 := by simpa [hpz] using p.2
     rcases sq_eq_one_iff.mp htp with h | h
     · have hσt : (σ p).1.2 = 1 := by change τfn p.1.2 = _; rw [h]; simp [hτ_one]
       change (1 - s.1) * p.1.2 + s.1 * (σ p).1.2 = 0 at ht0; rw [h, hσt] at ht0; linarith
     · have hσt : (σ p).1.2 = -1 := by change τfn p.1.2 = _; rw [h]; simp [hτ_none]
       change (1 - s.1) * p.1.2 + s.1 * (σ p).1.2 = 0 at ht0; rw [h, hσt] at ht0; linarith
   · have hcoeff : (1 - s.1) + s.1 *
      (sqrt (max 0 (1 - (τfn p.1.2) ^ 2)) / ‖p.1.1‖) = 0 := by
      have : (((1 - s.1) + s.1 *
       (sqrt (max 0 (1 - (τfn p.1.2) ^ 2)) / ‖p.1.1‖) : ℝ) : ℂ) * p.1.1 = 0 := by
       simpa [raw, σ, hpz, add_mul, mul_assoc] using hz0
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hpz)
     have hnn : 0 ≤ s.1 * (sqrt (max 0 (1 - (τfn p.1.2) ^ 2)) / ‖p.1.1‖) := by positivity
     have hs_eq : s.1 = 1 := by linarith
     have hsq0 : sqrt (max 0 (1 - (τfn p.1.2) ^ 2)) = 0 := by
      rw [hs_eq] at hcoeff; simp only [sub_self, zero_add, one_mul, div_eq_zero_iff] at hcoeff
      exact hcoeff.resolve_right (norm_ne_zero_iff.mpr hpz)
     change (1 - s.1) * p.1.2 + s.1 * τfn p.1.2 = 0 at ht0
     rw [hs_eq, sub_self, zero_mul, zero_add, one_mul] at ht0; rw [ht0] at hsq0; norm_num at hsq0
  let Hmap : C(uI × S2, S2) :=
   ⟨fun r =>
     let nrm := sqrt (normSq (raw r).1 + (raw r).2 ^ 2)
     ⟨((raw r).1 / (nrm : ℂ), (raw r).2 / nrm), by
       have hnn : 0 ≤ normSq (raw r).1 + (raw r).2 ^ 2 := add_nonneg (normSq_nonneg _) (sq_nonneg _)
       have hpos : 0 < normSq (raw r).1 + (raw r).2 ^ 2 := lt_of_le_of_ne hnn (hraw_ne r).symm
       simp only [nrm, map_div₀, normSq_ofReal, div_pow, mul_self_sqrt hpos.le, sq_sqrt hpos.le]
       rw [← add_div, div_self hpos.ne']⟩, by
     have hrc : Continuous raw := by
      refine Continuous.prodMk ?_ ?_
      · exact ((cOR.comp (by fun_prop)).mul (by fun_prop)).add
         ((cOR.comp (by fun_prop)).mul (c1_.comp (cSv.comp (hσcont.comp c2_))))
      · exact ((by fun_prop : Continuous fun r : uI × S2 => 1 - r.1.1).mul
         (by fun_prop)).add ((by fun_prop : Continuous fun r : uI × S2 => r.1.1).mul
             (c2_.comp (cSv.comp (hσcont.comp c2_))))
     have hnrm : Continuous (fun r => sqrt (normSq (raw r).1 + (raw r).2 ^ 2)) :=
      cSq.comp ((continuous_normSq.comp (c1_.comp hrc)).add ((c2_.comp hrc).pow 2))
     have hnne : ∀ r, sqrt (normSq (raw r).1 + (raw r).2 ^ 2) ≠ 0 := fun r =>
      (sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (normSq_nonneg _) (sq_nonneg _)) (hraw_ne
        r).symm)).ne'
     refine cSM (Continuous.prodMk ?_ ?_) _
     · exact (c1_.comp hrc).div (cOR.comp hnrm) fun r => oNz.mpr (hnne r)
     · exact (c2_.comp hrc).div hnrm hnne⟩
  have hH0 : ∀ p, Hmap (0, p) = p := fun p => by
   apply sEx; dsimp only [Hmap, raw]; simp [p.2]
  have hH1 : ∀ p, Hmap (1, p) = σ p := fun p => by
   apply sEx; dsimp only [Hmap, raw]; simp [(σ p).2]
  let HQ : a1 (uI × (X × S2)) m := Q.pb ⟨fun r => (r.2.1, Hmap (r.1, r.2.2)), by fun_prop⟩
  have h0 : HQ.pb ⟨fun q => (0, q), by fun_prop⟩ = Q := by
   apply a1.ext; intro q i j; simp [HQ, a1.pb, hH0]
  have h1 : HQ.pb ⟨fun q => (1, q), by fun_prop⟩ =
   Q.pb ⟨fun q => (q.1, σ q.2), by fun_prop⟩ := by
   apply a1.ext; intro q i j; simp [HQ, a1.pb, hH1]
  have hk := K0.eh HQ; rwa [h0, h1] at hk
 refine ⟨hf, hQσ.trans ?_⟩
 let dPlus : { p : S2 // p.1.2 ≤ 0 } → k8 := fun p => ⟨toC p.1, v9 p.2⟩
 have hdPlus : Continuous dPlus := cSM
  (Continuous.div (by fun_prop) (by fun_prop) fun p => oNz.mpr (by have := p.2; linarith)) _
 let dMinus : { p : S2 // 0 ≤ p.1.2 } → k8 := fun p =>
  ⟨toC (f7 p.1), v9 (by change -(p.1.1.2) ≤ 0; linarith [p.2])⟩
 have hdMinus : Continuous dMinus := cSM
  (Continuous.div (by fun_prop) (by fun_prop) fun p =>
   oNz.mpr (by change 1 - -(p.1.1.2) ≠ 0; linarith [p.2])) _
 let Vfn : X × S2 → M_ m (n + n) := fun q =>
  let s := max 0 (min 1 (q.2.1.2 + 1 / 2))
  let m1 : M_ m n :=
   if h : (σ q.2).1.2 ≤ 0 then ((sqrt (1 - s) : ℝ) : ℂ) • uP (q.1, dPlus ⟨σ q.2, h⟩)
   else 0
  let m2 : M_ m n :=
   if h : 0 ≤ (σ q.2).1.2 then ((sqrt s : ℝ) : ℂ) • uM (q.1, dMinus ⟨σ q.2, h⟩)
   else 0
  fun i j => match fS.symm j with | Sum.inl j₁ => m1 i j₁ | Sum.inr j₂ => m2 i j₂
 let Ufn : X × S2 → M_ (n + n) m := fun q =>
  let s := max 0 (min 1 (q.2.1.2 + 1 / 2))
  let m1 : M_ n m :=
   if h : (σ q.2).1.2 ≤ 0 then ((sqrt (1 - s) : ℝ) : ℂ) • vP (q.1, dPlus ⟨σ q.2, h⟩)
   else 0
  let m2 : M_ n m :=
   if h : 0 ≤ (σ q.2).1.2 then ((sqrt s : ℝ) : ℂ) • vM (q.1, dMinus ⟨σ q.2, h⟩)
   else 0
  fun i j => match fS.symm i with | Sum.inl i₁ => m1 i₁ j | Sum.inr i₂ => m2 i₂ j
 have hCont1 : ∀ {a b : ℕ} (g : C(X × k8, M_ a b)),
  Continuous (fun q : X × S2 =>
   if h : (σ q.2).1.2 ≤ 0 then
    ((sqrt (1 - max 0 (min 1 (q.2.1.2 + 1 / 2))) : ℝ) : ℂ) • g (q.1, dPlus ⟨σ q.2, h⟩)
   else 0) := by
  intro a b g; let A : Set (X × S2) := { r | r.2.1.2 ≤ 1 / 2 }
  let B : Set (X × S2) := { r | 1 / 2 ≤ r.2.1.2 }
  have hAB : A ∪ B = sUn := Set.eq_univ_of_forall fun r => le_total r.2.1.2 (1 / 2)
  have hA : IsClosed A := isClosed_le (by fun_prop) cK
  have hB : IsClosed B := isClosed_le cK (by fun_prop)
  have hleA : ∀ r : A, (σ r.1.2).1.2 ≤ 0 := fun r => by
   change τfn r.1.2.1.2 ≤ 0; have hr : r.1.2.1.2 ≤ 1 / 2 := r.2
   dsimp only [τfn]; rw [max_eq_left (by linarith), add_zero]; exact min_le_left _ _
  refine o1 hA hB hAB ?_ ?_
  ·
   have heq : (fun r : A =>
    if h : (σ r.1.2).1.2 ≤ 0 then
     ((sqrt (1 - max 0 (min 1 (r.1.2.1.2 + 1 / 2))) : ℝ) : ℂ) • g (r.1.1, dPlus ⟨σ r.1.2, h⟩)
    else 0) = fun r : A =>
    ((sqrt (1 - max 0 (min 1 (r.1.2.1.2 + 1 / 2))) : ℝ) : ℂ) •
     g (r.1.1, dPlus ⟨σ r.1.2, hleA r⟩) := by ext r i j; simp [hleA r]
   rw [heq]
   exact (cOR.comp (cSq.comp (by fun_prop))).smul (g.2.comp ((c1_.comp cSv).prodMk
     (hdPlus.comp (cSM (hσcont.comp (c2_.comp cSv)) _))))
  · have heq : (fun r : B =>
     if h : (σ r.1.2).1.2 ≤ 0 then
      ((sqrt (1 - max 0 (min 1 (r.1.2.1.2 + 1 / 2))) : ℝ) : ℂ) • g (r.1.1, dPlus ⟨σ r.1.2, h⟩)
     else 0) = fun _ => 0 := by
     ext r i j; have hr : 1 / 2 ≤ r.1.2.1.2 := r.2
     have hs1 : max 0 (min 1 (r.1.2.1.2 + 2⁻¹)) = 1 := by
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
     split_ifs <;> simp [one_div, hs1]
    rw [heq]; exact cK
 have hCont2 : ∀ {a b : ℕ} (g : C(X × k8, M_ a b)),
  Continuous (fun q : X × S2 =>
   if h : 0 ≤ (σ q.2).1.2 then
    ((sqrt (max 0 (min 1 (q.2.1.2 + 1 / 2))) : ℝ) : ℂ) • g (q.1, dMinus ⟨σ q.2, h⟩)
   else 0) := by
  intro a b g; let A : Set (X × S2) := { r | r.2.1.2 ≤ -1 / 2 }
  let B : Set (X × S2) := { r | -1 / 2 ≤ r.2.1.2 }
  have hAB : A ∪ B = sUn := Set.eq_univ_of_forall fun r => le_total r.2.1.2 (-1 / 2)
  have hA : IsClosed A := isClosed_le (by fun_prop) cK
  have hB : IsClosed B := isClosed_le cK (by fun_prop)
  have hleB : ∀ r : B, 0 ≤ (σ r.1.2).1.2 := fun r => by
   change 0 ≤ τfn r.1.2.1.2; have hr : -1 / 2 ≤ r.1.2.1.2 := r.2
   dsimp only [τfn]; rw [min_eq_left (by linarith), zero_add]; exact le_max_left _ _
  refine o1 hA hB hAB ?_ ?_
  · have heq : (fun r : A =>
     if h : 0 ≤ (σ r.1.2).1.2 then
      ((sqrt (max 0 (min 1 (r.1.2.1.2 + 1 / 2))) : ℝ) : ℂ) • g (r.1.1, dMinus ⟨σ r.1.2, h⟩)
     else 0) = fun _ => 0 := by
     ext r i j; have hr : r.1.2.1.2 ≤ -1 / 2 := r.2
     have hs0 : max 0 (min 1 (r.1.2.1.2 + 2⁻¹)) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
     split_ifs <;> simp [one_div, hs0]
    rw [heq]; exact cK
  ·
   have heq : (fun r : B =>
    if h : 0 ≤ (σ r.1.2).1.2 then
     ((sqrt (max 0 (min 1 (r.1.2.1.2 + 1 / 2))) : ℝ) : ℂ) • g (r.1.1, dMinus ⟨σ r.1.2, h⟩)
    else 0) = fun r : B =>
    ((sqrt (max 0 (min 1 (r.1.2.1.2 + 1 / 2))) : ℝ) : ℂ) •
     g (r.1.1, dMinus ⟨σ r.1.2, hleB r⟩) := by ext r i j; simp [hleB r]
   rw [heq]
   exact (cOR.comp (cSq.comp (by fun_prop))).smul (g.2.comp ((c1_.comp cSv).prodMk
     (hdMinus.comp (cSM (hσcont.comp (c2_.comp cSv)) _))))
 have hVc : Continuous Vfn := by
  refine cMt fun i j => ?_
  dsimp only [Vfn]; cases fS.symm j
  · exact (cAA i _).comp (hCont1 uP)
  · exact (cAA i _).comp (hCont2 uM)
 have hUc : Continuous Ufn := by
  refine cMt fun i j => ?_
  dsimp only [Ufn]; cases fS.symm i
  · exact (cAA _ j).comp (hCont1 vP)
  · exact (cAA _ j).comp (hCont2 vM)
 refine (a2.uv ⟨Vfn, hVc⟩ ⟨Ufn, hUc⟩ (fun q => ?_) (fun q => ?_)).ke
 · let s := max 0 (min 1 (q.2.1.2 + 1 / 2))
   have hs : 0 ≤ s ∧ s ≤ 1 := G8 q.2.1.2
   have hcs1 : ((sqrt (1 - s) : ℝ) : ℂ) * ((sqrt (1 - s) : ℝ) : ℂ) =
    ((1 - s : ℝ) : ℂ) := by exact_mod_cast mul_self_sqrt (sub_nonneg.mpr hs.2)
   have hcs2 : ((sqrt s : ℝ) : ℂ) * ((sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    exact_mod_cast mul_self_sqrt hs.1
   have hPeq : ∀ h : (σ q.2).1.2 ≤ 0, ofC (dPlus ⟨σ q.2, h⟩).1 = σ q.2 := fun h =>
    z7 fun hinf => by have : (σ q.2).1.2 = 1 := (k5 _).mp hinf; linarith
   have hMeq : ∀ h : 0 ≤ (σ q.2).1.2, f7 (ofC (dMinus ⟨σ q.2, h⟩).1) = σ q.2 := fun h => by
    have hni : f7 (σ q.2) ≠ c6 := fun hinf => by
     have : -(σ q.2).1.2 = 1 := (k5 (f7 (σ q.2))).mp hinf; linarith
    change f7 (ofC (toC (f7 (σ q.2)))) = σ q.2; rw [z7 hni]; apply sEx; simp [f7]
   ext i j; change (∑ k, Vfn q i k * Ufn q k j) = Q.mt (q.1, σ q.2) i j
   rw [← fS.sum_comp, sST]; dsimp only [Vfn, Ufn]
   simp only [sSa, ← mAp]; by_cases h1 : q.2.1.2 ≤ -1 / 2
   · have hs0 : s = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
     have hσ1 : (σ q.2).1.2 ≤ 0 := by change τfn q.2.1.2 ≤ 0; rw [hτ_neg h1]; linarith
     have hs0' : max 0 (min 1 (q.2.1.2 + 2⁻¹)) = 0 := by simpa [s, one_div] using hs0
     rw [dif_pos hσ1]; split_ifs <;> simp [one_div, hs0', hPuv, hPeq]
   · by_cases h2 : 1 / 2 ≤ q.2.1.2
     · have hs1 : s = 1 := by
        dsimp only [s]; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
       have hσ2 : 0 ≤ (σ q.2).1.2 := by
        change 0 ≤ τfn q.2.1.2; rw [hτ_pos h2]; linarith
       have hs1' : max 0 (min 1 (q.2.1.2 + 2⁻¹)) = 1 := by simpa [s, one_div] using hs1
       rw [dif_pos hσ2]; split_ifs <;> simp [one_div, hs1', hMuv, hMeq]
     · have hσ0 : (σ q.2).1.2 = 0 := by
        change τfn q.2.1.2 = 0; exact hτ_mid (le_of_not_ge h1) (le_of_not_ge h2)
       simp only [dif_pos hσ0.le, dif_pos hσ0.ge, smM, mSm, smul_smul, hPuv, hMuv, hPeq, hMeq]
       change ((sqrt (1 - s) : ℂ) * (sqrt (1 - s) : ℂ)) * Q.mt (q.1, σ q.2) i j +
        ((sqrt s : ℂ) * (sqrt s : ℂ)) * Q.mt (q.1, σ q.2) i j = _
       rw [hcs1, hcs2]; push_cast; ring
 · let s := max 0 (min 1 (q.2.1.2 + 1 / 2))
   have hs : 0 ≤ s ∧ s ≤ 1 := G8 q.2.1.2
   have hcs1 : ((sqrt (1 - s) : ℝ) : ℂ) * ((sqrt (1 - s) : ℝ) : ℂ) =
    ((1 - s : ℝ) : ℂ) := by exact_mod_cast mul_self_sqrt (sub_nonneg.mpr hs.2)
   have hcs2 : ((sqrt s : ℝ) : ℂ) * ((sqrt s : ℝ) : ℂ) = (s : ℂ) := by
    exact_mod_cast mul_self_sqrt hs.1
   have hcs12 : ((sqrt (1 - s) : ℝ) : ℂ) * ((sqrt s : ℝ) : ℂ) =
    ((sqrt (s * (1 - s)) : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← sqrt_mul (sub_nonneg.mpr hs.2), mul_comm]
   have hcs21 : ((sqrt s : ℝ) : ℂ) * ((sqrt (1 - s) : ℝ) : ℂ) =
    ((sqrt (s * (1 - s)) : ℝ) : ℂ) := by rw [mul_comm, hcs12]
   ext i j; change (∑ k, Ufn q i k * Vfn q k j) = d4 P f hf q i j; by_cases h1 : q.2.1.2 ≤ -1 / 2
   · rw [u4 P f hf q h1]
     have hs0 : s = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
     have hσ1 : (σ q.2).1.2 ≤ 0 := by change τfn q.2.1.2 ≤ 0; rw [hτ_neg h1]; linarith
     dsimp only [Ufn, Vfn, a0]; simp only [rAp, bAp]
     cases fS.symm i <;> cases fS.symm j <;>
      simp only [← mAp, dif_pos hσ1, fB1, fB2, fB3, fB4]
     all_goals (have hs0' : max 0 (min 1 (q.2.1.2 + 2⁻¹)) = 0 := by simpa [s, one_div] using hs0
                try split_ifs
                first
                | (simp [one_div, hs0', hPvu]; done)
                | (simp [one_div, hs0']; done)
                | (rw [mAp]; try rw [zAp]; refine s0_ fun _ _ => ?_
                   repeat first
                    | rw [zAp] | rw [smA] | rw [sEM] | rw [one_div] | rw [hs0']
                    | rw [sub_self] | rw [Real.sqrt_zero] | rw [Complex.ofReal_zero]
                    | rw [zero_mul] | rw [mul_zero]
                   try simp))
   · by_cases h2 : 1 / 2 ≤ q.2.1.2
     · rw [u6 P f hf q h2]
       have hs1 : s = 1 := by
        dsimp only [s]; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
       have hσ2 : 0 ≤ (σ q.2).1.2 := by
        change 0 ≤ τfn q.2.1.2; rw [hτ_pos h2]; linarith
       dsimp only [Ufn, Vfn, a0]; simp only [rAp, bAp]
       cases fS.symm i <;> cases fS.symm j <;>
        simp only [← mAp, dif_pos hσ2, fB1, fB2, fB3, fB4]
       all_goals (have hs1' : max 0 (min 1 (q.2.1.2 + 2⁻¹)) = 1 := by simpa [s, one_div] using hs1
                  try split_ifs
                  first
                  | (simp [one_div, hs1', hMvu]; done)
                  | (simp [one_div, hs1']; done)
                  | (rw [mAp]; try rw [zAp]; refine s0_ fun _ _ => ?_
                     repeat first
                      | rw [zAp] | rw [smA] | rw [sEM] | rw [one_div] | rw [hs1']
                      | rw [sub_self] | rw [Real.sqrt_zero] | rw [Complex.ofReal_zero]
                      | rw [zero_mul] | rw [mul_zero]
                     try simp))
     · have hne : q.2.1.1 ≠ 0 := p4 (abs_lt.mpr ⟨by linarith, by linarith⟩)
       have hσ0 : (σ q.2).1.2 = 0 := by
        change τfn q.2.1.2 = 0; exact hτ_mid (le_of_not_ge h1) (le_of_not_ge h2)
       have hσ1 : (σ q.2).1.1 = (n4 q.2 hne).1 := by
        simp only [σ, n4, hne, ↓reduceIte]
        have : τfn q.2.1.2 = 0 := hσ0
        rw [this]; simp [div_eq_inv_mul]
       have hdP : dPlus ⟨σ q.2, hσ0.le⟩ = s1D (n4 q.2 hne) := by
        apply sEx; simp [dPlus, toC, hσ0, hσ1, s1D]
       have hdM : dMinus ⟨σ q.2, hσ0.ge⟩ = s1Ds (n4 q.2 hne) := by
        apply sEx; simp [dMinus, toC, f7, hσ0, hσ1, s1Ds]
       unfold d4; rw [dif_neg hne]; dsimp only [Ufn, Vfn, a0]; simp only [rAp, bAp]
       have hfeq : vM (q.1, s1Ds (n4 q.2 hne)) * uP (q.1, s1D (n4 q.2 hne)) =
        f (q.1, n4 q.2 hne) := rfl
       cases fS.symm i <;> cases fS.symm j <;>
        simp only [← mAp, dif_pos hσ0.le, dif_pos hσ0.ge, hdP, hdM,
         smM, mSm, smul_smul, show max 0 (min 1 (q.2.1.2 + 1 / 2)) = s from rfl,
         hcs1, hcs2, hcs12, hcs21, hPvu, hMvu, ← hcinv, hfeq,
         fB1, fB2,
         fB3, fB4]
lemma g6 {X : Type} [TS X] {n : ℕ} (P : a1 X n) : a4 P ⟨fun q => P.mt q.1, P.mt.2.comp c1_⟩ :=
 ⟨fun x _ => P.im x, fun x _ => P.im x, fun x _ => by simp⟩
lemma i8 {X : Type} [TS X] {n : ℕ} (P : a1 X n) :
 a4 P ⟨fun q => star q.2.1 • P.mt q.1, by fun_prop⟩ :=
 ⟨fun x u => by change P.mt x * (star u.1 • P.mt x) = star u.1 • P.mt x; rw [mSm, P.im x],
   fun x u => by change (star u.1 • P.mt x) * P.mt x = star u.1 • P.mt x; rw [smM, P.im x],
   fun x u => iUE.mpr ⟨u.1 • P.mt x + (1 - P.mt x),
    by change (star u.1 • P.mt x + (1 - P.mt x)) * _ = 1
       simp only [add_mul, mul_add, smM, mSm, smul_smul, h9 u, one_smul, mul_sub, sub_mul,
        mul_one, one_mul, smM, mSm, P.im x]; abel,
    by change _ * (star u.1 • P.mt x + (1 - P.mt x)) = 1
       simp only [add_mul, mul_add, smM, mSm, smul_smul, j4 u, one_smul, mul_sub, sub_mul,
        mul_one, one_mul, smM, mSm, P.im x]; abel⟩⟩
lemma q3 {X : Type} [TS X] {n : ℕ} (P : a1 X n) :
 a4 P ⟨fun q => q.2.1 • P.mt q.1, by fun_prop⟩ :=
 ⟨fun x u => by change P.mt x * (u.1 • P.mt x) = u.1 • P.mt x; rw [mSm, P.im x],
   fun x u => by change (u.1 • P.mt x) * P.mt x = u.1 • P.mt x; rw [smM, P.im x],
   fun x u => iUE.mpr ⟨star u.1 • P.mt x + (1 - P.mt x),
    by change (u.1 • P.mt x + (1 - P.mt x)) * _ = 1
       simp only [add_mul, mul_add, smM, mSm, smul_smul, j4 u, one_smul, mul_sub, sub_mul,
        mul_one, one_mul, smM, mSm, P.im x]; abel,
    by change _ * (u.1 • P.mt x + (1 - P.mt x)) = 1
       simp only [add_mul, mul_add, smM, mSm, smul_smul, h9 u, one_smul, mul_sub, sub_mul,
        mul_one, one_mul, smM, mSm, P.im x]; abel⟩⟩
lemma i6 {X : Type} [TS X] {n : ℕ} (P : a1 X n) {f₁ f₂ : C(X × S1, Q_ n)}
 (h₁ : a4 P f₁) (h₂ : a4 P f₂) (h : ∀ q, f₁ q = f₂ q) :
 b4 P f₁ h₁ = b4 P f₂ h₂ := by
 have heq : f₁ = f₂ := ContinuousMap.ext h; subst heq; rfl
lemma t9 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) :
 (b4 P ⟨fun q => P.mt q.1, P.mt.2.comp c1_⟩ (g6 P)).k = K0.mp ⟨fst, c1_⟩ P.k := by
 obtain ⟨hf, heq⟩ := n2
  (P.pb ⟨fst, c1_⟩) P
  ⟨fun q => P.mt q.1, P.mt.2.comp c1_⟩
  ⟨fun q => P.mt q.1, P.mt.2.comp c1_⟩
  (fun x _ => P.im x) (fun x _ => P.im x) (fun x _ => P.im x) (fun x _ => P.im x)
  ⟨fun q => P.mt q.1, P.mt.2.comp c1_⟩
  ⟨fun q => P.mt q.1, P.mt.2.comp c1_⟩
  (fun x _ => P.im x) (fun x _ => P.im x) (fun x _ => P.im x) (fun x _ => P.im x)
 have hcl : ∀ (f₁ f₂ : C(X × S1, Q_ n)) (h₁ : a4 P f₁) (h₂ : a4 P f₂),
  (∀ q, f₁ q = f₂ q) → b4 P f₁ h₁ = b4 P f₂ h₂ := by
  intro f₁ f₂ h₁ h₂ h12
  have : f₁ = f₂ := ContinuousMap.ext h12
  subst this; rfl
 rw [K0.map_k0, heq, hcl _ _ hf (g6 P) fun q => P.im q.1]
def r5 : C(k8, M_ 2 1) :=
 ⟨fun w => ((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![1; star w.1], by
   refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun w => oNz.mpr
    (sqrt_pos.mpr (by linarith [normSq_nonneg w.1])).ne') ?_
   refine cMt fun i j => ?_
   fin_cases j; fin_cases i <;> simp <;> fun_prop⟩
def w9 : C(k8, M_ 1 2) :=
 ⟨fun w => ((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![1, w.1], by
   refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun w => oNz.mpr
    (sqrt_pos.mpr (by linarith [normSq_nonneg w.1])).ne') ?_
   refine cMt fun i j => ?_
   fin_cases i; fin_cases j <;> simp <;> fun_prop⟩
def w5 : C(k8, M_ 2 1) :=
 ⟨fun w => ((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![star w.1; 1], by
   refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun w => oNz.mpr
    (sqrt_pos.mpr (by linarith [normSq_nonneg w.1])).ne') ?_
   refine cMt fun i j => ?_
   fin_cases j; fin_cases i <;> simp <;> fun_prop⟩
def r3 : C(k8, M_ 1 2) :=
 ⟨fun w => ((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![w.1, 1], by
   refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun w => oNz.mpr
    (sqrt_pos.mpr (by linarith [normSq_nonneg w.1])).ne') ?_
   refine cMt fun i j => ?_
   fin_cases i; fin_cases j <;> simp <;> fun_prop⟩
lemma y4 : (∀ w, r5 w * w9 w = b7.mt (ofC w.1)) ∧ (∀ w, w9 w * r5 w = 1) ∧
 (∀ w, w5 w * r3 w = b7.mt (f7 (ofC w.1))) ∧
 (∀ w, r3 w * w5 w = 1) ∧
 (∀ u : S1, r3 ⟨star u.1, by rw [rSt, normSq_conj, u.2]⟩ *
  r5 ⟨u.1, u.2.le⟩ = star u.1 • (1 : Q_ 1)) := by
 have hsq : ∀ z : ℂ, (((sqrt (1 + normSq z) : ℝ) : ℂ)⁻¹) * (((sqrt (1 + normSq z) : ℝ) : ℂ)⁻¹) =
  (((1 + normSq z : ℝ) : ℂ))⁻¹ := fun z => by
  rw [← mul_inv]; congr 1; have hnn : 0 ≤ 1 + normSq z := by linarith [normSq_nonneg z]
  exact_mod_cast mul_self_sqrt hnn
 have hne : ∀ z : ℂ, ((1 + normSq z : ℝ) : ℂ) ≠ 0 := fun z =>
  oNz.mpr (by linarith [normSq_nonneg z])
 have hzz : ∀ z : ℂ, z * star z = ((normSq z : ℝ) : ℂ) := fun z => by
  rw [rSt, mul_conj]
 refine ⟨fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_, fun u => ?_⟩
 · have hc := hne w.1
   change (((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![(1 : ℂ); star w.1]) *
    (((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![(1 : ℂ), w.1]) =
    b7.mt (ofC w.1)
   rw [smM, mSm, smul_smul, hsq w.1]; ext i j
   have hc' : (1 : ℂ) + (normSq w.1 : ℂ) ≠ 0 := by exact_mod_cast hc
   fin_cases i <;> fin_cases j <;>
    simp only [b7, ContinuousMap.coe_mk, ofC, smA, sEM, mAp, Fin.sum_univ_one, Matrix.of_apply,
     Matrix.cons_val_fin_one, Fin.isValue]
   · push_cast; field_simp [hc']; ring
   · push_cast; field_simp [hc']
   · change (((1 + normSq w.1 : ℝ) : ℂ)⁻¹) * (star w.1 * 1) =
      2⁻¹ * star (2 * w.1 / ((1 + normSq w.1 : ℝ) : ℂ))
     rw [star_div₀, star_mul, star_ofNat, rSt, conj_ofReal, ← rSt]; push_cast; field_simp [hc']
   · change (((1 + normSq w.1 : ℝ) : ℂ)⁻¹) * (star w.1 * w.1) =
      2⁻¹ * ((1 + (normSq w.1 - 1) / (1 + normSq w.1) : ℝ) : ℂ)
     rw [mul_comm (star w.1), hzz]; push_cast; field_simp [hc']; ring
 · have hc := hne w.1
   change (((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![(1 : ℂ), w.1]) *
    (((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![(1 : ℂ); star w.1]) = 1
   rw [smM, mSm, smul_smul, hsq w.1]; ext i j; fin_cases i; fin_cases j
   simp only [smA, sEM, mAp, sU2, Matrix.of_apply, cons_val_zero, cons_val_one, Fin.isValue,
    oAp, ↓reduceIte]
   change (((1 + normSq w.1 : ℝ) : ℂ)⁻¹) * (1 * 1 + w.1 * star w.1) = 1
   rw [mul_one, hzz w.1]; push_cast at hc ⊢; exact inv_mul_cancel₀ hc
 · have hc := hne w.1
   change (((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![star w.1; (1 : ℂ)]) *
    (((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![w.1, (1 : ℂ)]) =
    b7.mt (f7 (ofC w.1))
   rw [smM, mSm, smul_smul, hsq w.1]; ext i j
   fin_cases i <;> fin_cases j <;>
    simp only [b7, ContinuousMap.coe_mk, f7, ofC, smA, sEM, mAp, Fin.sum_univ_one,
     Matrix.of_apply, Matrix.cons_val_fin_one, Fin.isValue,
     star_star]
   · have hc' : (1 : ℂ) + (normSq w.1 : ℂ) ≠ 0 := by exact_mod_cast hc
     change (((1 + normSq w.1 : ℝ) : ℂ)⁻¹) * (star w.1 * w.1) =
       2⁻¹ * ((1 - -((normSq w.1 - 1) / (1 + normSq w.1)) : ℝ) : ℂ)
     rw [mul_comm (star w.1), hzz]; push_cast; field_simp [hc']; ring
   · have hc' : (1 : ℂ) + (normSq w.1 : ℂ) ≠ 0 := by exact_mod_cast hc
     change (((1 + normSq w.1 : ℝ) : ℂ)⁻¹) * (star w.1 * 1) =
       2⁻¹ * star (2 * w.1 / ((1 + normSq w.1 : ℝ) : ℂ))
     rw [star_div₀, star_mul, star_ofNat, rSt, conj_ofReal, ← rSt]; push_cast; field_simp [hc']
   · have hc' : (1 : ℂ) + (normSq w.1 : ℂ) ≠ 0 := by exact_mod_cast hc
     push_cast; field_simp [hc']
   · have hc' : (1 : ℂ) + (normSq w.1 : ℂ) ≠ 0 := by exact_mod_cast hc
     push_cast; field_simp [hc']; ring
 · have hc := hne w.1
   change (((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![w.1, (1 : ℂ)]) *
    (((sqrt (1 + normSq w.1) : ℝ) : ℂ)⁻¹ • !![star w.1; (1 : ℂ)]) = 1
   rw [smM, mSm, smul_smul, hsq w.1]; ext i j; fin_cases i; fin_cases j
   simp only [smA, sEM, mAp, sU2, Matrix.of_apply, cons_val_zero, cons_val_one, Fin.isValue,
    oAp, ↓reduceIte]
   change (((1 + normSq w.1 : ℝ) : ℂ)⁻¹) * (w.1 * star w.1 + 1 * 1) = 1
   rw [mul_one, hzz w.1, add_comm ((normSq w.1 : ℝ) : ℂ)]; push_cast at hc ⊢
   exact inv_mul_cancel₀ hc
 · have hns : normSq (star u.1) = 1 := by
    rw [rSt, normSq_conj, u.2]
   change (((sqrt (1 + normSq (star u.1)) : ℝ) : ℂ)⁻¹ • !![star u.1, 1]) *
    (((sqrt (1 + normSq u.1) : ℝ) : ℂ)⁻¹ • !![1; star u.1]) = _
   rw [smM, mSm, smul_smul, hns, u.2]
   have h2 : (((sqrt (1 + 1) : ℝ) : ℂ)⁻¹) * (((sqrt (1 + 1) : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv]; congr 1; exact_mod_cast mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 + 1)
   rw [h2]; ext i j; have hi : i = 0 := Fin.ext (by omega); have hj : j = 0 := Fin.ext (by omega)
   subst hi hj
   simp only [smA, sEM, mAp, sU2, Matrix.of_apply, cons_val_zero, cons_val_one, Fin.isValue,
    oAp, ↓reduceIte]
   ring
lemma E4 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) :
 (b4 P ⟨fun q => star q.2.1 • P.mt q.1, by fun_prop⟩ (i8 P)).k =
  K0.mp ⟨fst, c1_⟩ P.k * K0.mp ⟨snd, c2_⟩ b7.k := by
 obtain ⟨h1, h2, h3, h4, h5⟩ := y4
 let Q : a1 (X × S2) (n * 2) := (P.pb ⟨fst, c1_⟩).tn (b7.pb ⟨snd, c2_⟩)
 let e : Fin (n * 1) ≃ Fin n := fP.symm.trans (Equiv.prodUnique (Fin n) (Fin 1))
 let toCol : Q_ n → M_ 2 1 → M_ (n * 2) n := fun A B => (a7 A B).submatrix id e.symm
 let toRow : Q_ n → M_ 1 2 → M_ n (n * 2) := fun A B => (a7 A B).submatrix e.symm id
 have hCR : ∀ (A₁ A₂ : Q_ n) (B₁ : M_ 2 1)
  (B₂ : M_ 1 2), toCol A₁ B₁ * toRow A₂ B₂ = a7 (A₁ * A₂) (B₁ * B₂) := by
  intro A₁ A₂ B₁ B₂; rw [← j5]; ext i j; simp only [toCol, toRow, mAp, bAp, id_eq]
  rw [← e.sum_comp]; simp only [e.symm_apply_apply]
 have hRC : ∀ (A₁ A₂ : Q_ n) (B₁ : M_ 1 2) (B₂ : M_ 2 1),
  toRow A₁ B₁ * toCol A₂ B₂ = (B₁ * B₂) 0 0 • (A₁ * A₂) := by
  intro A₁ A₂ B₁ B₂; ext i j; change (a7 A₁ B₁ * a7 A₂ B₂) (e.symm i) (e.symm j) = _; rw [j5]
  simp only [a7, e, rAp, bAp, Matrix.kroneckerMap_apply, smA, sEM, Equiv.symm_trans_apply,
   Equiv.symm_symm, pSa]
  change (A₁ * A₂) i j * (B₁ * B₂) 0 0 = _; ring
 have hcCol : ∀ (g : C(k8, M_ 2 1)),
  Continuous (fun q : X × k8 => toCol (P.mt q.1) (g q.2)) := fun g =>
  cMt fun i j => (cAA i (e.symm j)).comp (e6 (P.mt.2.comp c1_) (g.2.comp c2_))
 have hcRow : ∀ (g : C(k8, M_ 1 2)),
  Continuous (fun q : X × k8 => toRow (P.mt q.1) (g q.2)) := fun g =>
  cMt fun i j => (cAA (e.symm i) j).comp (e6 (P.mt.2.comp c1_) (g.2.comp c2_))
 obtain ⟨hf, heq⟩ := n2 Q P
  ⟨fun q => toCol (P.mt q.1) (r5 q.2), hcCol r5⟩
  ⟨fun q => toRow (P.mt q.1) (w9 q.2), hcRow w9⟩
  (fun x w => by change toCol _ _ * toRow _ _ = _; rw [hCR, P.im x, h1]; rfl)
  (fun x w => by change toRow _ _ * toCol _ _ = _; rw [hRC, P.im x, h2]; simp)
  (fun x w => by
   change toCol (P.mt x) _ * P.mt x = toCol (P.mt x) _; ext i j; obtain ⟨⟨i₁, i₂⟩, rfl⟩ := pSj i
   have htc : ∀ (B : M_ 2 1) a b c,
    toCol (P.mt x) B (fP (a, b)) c = P.mt x a c * B b 0 := fun _ _ _ _ => by
    simp [toCol, a7, e]
   rw [mAp]; simp only [htc]
   have hp : (∑ k, P.mt x i₁ k * P.mt x k j) = P.mt x i₁ j := by
    simpa [mAp] using congrFun (congrFun (P.im x) i₁) j
   rw [← hp, sum_mul]; exact sCg rfl fun k _ => by ring)
  (fun x w => by
   change P.mt x * toRow (P.mt x) _ = toRow (P.mt x) _; ext i j; obtain ⟨⟨j₁, j₂⟩, rfl⟩ := pSj j
   have htr : ∀ (B : M_ 1 2) a b c,
    toRow (P.mt x) B a (fP (b, c)) = P.mt x a b * B 0 c := fun _ _ _ _ => by
    simp [toRow, a7, e]
   rw [mAp]; simp only [htr]
   have hp : (∑ k, P.mt x i k * P.mt x k j₁) = P.mt x i j₁ := by
    simpa [mAp] using congrFun (congrFun (P.im x) i) j₁
   rw [← hp, sum_mul]; exact sCg rfl fun k _ => by ring)
  ⟨fun q => toCol (P.mt q.1) (w5 q.2), hcCol w5⟩
  ⟨fun q => toRow (P.mt q.1) (r3 q.2), hcRow r3⟩
  (fun x w => by change toCol _ _ * toRow _ _ = _; rw [hCR, P.im x, h3]; rfl)
  (fun x w => by change toRow _ _ * toCol _ _ = _; rw [hRC, P.im x, h4]; simp)
  (fun x w => by
   change toCol (P.mt x) _ * P.mt x = toCol (P.mt x) _; ext i j; obtain ⟨⟨i₁, i₂⟩, rfl⟩ := pSj i
   have htc : ∀ (B : M_ 2 1) a b c,
    toCol (P.mt x) B (fP (a, b)) c = P.mt x a c * B b 0 := fun _ _ _ _ => by
    simp [toCol, a7, e]
   rw [mAp]; simp only [htc]
   have hp : (∑ k, P.mt x i₁ k * P.mt x k j) = P.mt x i₁ j := by
    simpa [mAp] using congrFun (congrFun (P.im x) i₁) j
   rw [← hp, sum_mul]; exact sCg rfl fun k _ => by ring)
  (fun x w => by
   change P.mt x * toRow (P.mt x) _ = toRow (P.mt x) _; ext i j; obtain ⟨⟨j₁, j₂⟩, rfl⟩ := pSj j
   have htr : ∀ (B : M_ 1 2) a b c,
    toRow (P.mt x) B a (fP (b, c)) = P.mt x a b * B 0 c := fun _ _ _ _ => by
    simp [toRow, a7, e]
   rw [mAp]; simp only [htr]
   have hp : (∑ k, P.mt x i k * P.mt x k j₁) = P.mt x i j₁ := by
    simpa [mAp] using congrFun (congrFun (P.im x) i) j₁
   rw [← hp, sum_mul]; exact sCg rfl fun k _ => by ring)
 have hQ : Q.k = K0.mp ⟨fst, c1_⟩ P.k *
  K0.mp ⟨snd, c2_⟩ b7.k := by
  rw [K0.map_k0, K0.map_k0, ← a1.k0_tensor]
 rw [← hQ, heq]; refine congrArg a1.k (i6 P (i8 P) hf fun ⟨x, u⟩ => ?_)
 symm
 change toRow (P.mt x) (r3 ⟨star u.1, _⟩) * toCol (P.mt x) (r5 ⟨u.1, u.2.le⟩) = star u.1 • P.mt x
 rw [hRC, P.im x, h5 u]; simp
lemma u7 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) :
 let sf : C(X × S1, Q_ n) := ⟨fun q => star q.2.1 • f q, by fun_prop⟩
 have hsf : a4 P sf :=
  ⟨fun x u => by change P.mt x * (star u.1 • f (x, u)) = star u.1 • f (x, u); rw [mSm, hf.left],
    fun x u => by change (star u.1 • f (x, u)) * P.mt x = star u.1 • f (x, u); rw [smM, hf.right],
    fun x u => by
     obtain ⟨gL, gR, fg, gf⟩ := hf.cp x u
     refine iUE.mpr ⟨u.1 • hf.ci (x, u) + (1 - P.mt x), ?_, ?_⟩
     · change (star u.1 • f (x, u) + (1 - P.mt x)) * _ = 1
       simp only [add_mul, mul_add, smM, mSm, smul_smul, h9 u, one_smul, fg,
        mul_sub, sub_mul, mul_one, one_mul, smM, mSm, hf.right,
        gL, P.im x]; abel
     · change _ * (star u.1 • f (x, u) + (1 - P.mt x)) = 1
       simp only [add_mul, mul_add, smM, mSm, smul_smul, j4 u, one_smul, gf,
        mul_sub, sub_mul, mul_one, one_mul, smM, mSm, hf.left,
        gR, P.im x]; abel⟩
 (b4 P sf hsf).k = (b4 P f hf).k + K0.mp ⟨fst, c1_⟩ P.k * K0.mp ⟨snd, c2_⟩ xS2 := by
 intro sf hsf
 let rot : ℝ → X → Q_ (n + n) := fun θ x => a0 ((cos θ : ℂ) • P.mt x) ((-(sin θ : ℝ) : ℂ) • P.mt x)
   ((sin θ : ℂ) • P.mt x) ((cos θ : ℂ) • P.mt x)
 let F : C((uI × X) × S1, Q_ (n + n)) :=
  ⟨fun r =>
    let θ := r.1.1.1 * (Real.pi / 2); let x := r.1.2; let u := r.2
    a0 (f (x, u)) 0 0 (P.mt x) * rot θ x * a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-θ) x, by
    refine i0 (i0 (Continuous.mul ?_ ?_) ?_) ?_
    · exact a8 (f.2.comp ((c2_.comp c1_).prodMk c2_)) cK cK (P.mt.2.comp (c2_.comp c1_))
    · exact a8
       ((by fun_prop : Continuous fun r : (uI × X) × S1 =>
        (cos (r.1.1.1 * (Real.pi / 2)) : ℂ)).smul (P.mt.2.comp (by fun_prop)))
       ((by fun_prop : Continuous fun r : (uI × X) × S1 =>
        (-(sin (r.1.1.1 * (Real.pi / 2)) : ℝ) : ℂ)).smul (P.mt.2.comp (by fun_prop)))
       ((by fun_prop : Continuous fun r : (uI × X) × S1 =>
        (sin (r.1.1.1 * (Real.pi / 2)) : ℂ)).smul (P.mt.2.comp (by fun_prop)))
       ((by fun_prop : Continuous fun r : (uI × X) × S1 =>
        (cos (r.1.1.1 * (Real.pi / 2)) : ℂ)).smul (P.mt.2.comp (by fun_prop)))
    · exact a8 (P.mt.2.comp (by fun_prop)) cK cK
       ((by fun_prop : Continuous fun r : (uI × X) × S1 => star r.2.1).smul
        (P.mt.2.comp (by fun_prop)))
    · exact a8
       ((by fun_prop : Continuous fun r : (uI × X) × S1 =>
        (cos (-(r.1.1.1 * (Real.pi / 2))) : ℂ)).smul (P.mt.2.comp (by fun_prop)))
       ((by fun_prop : Continuous fun r : (uI × X) × S1 =>
        (-(sin (-(r.1.1.1 * (Real.pi / 2))) : ℝ) : ℂ)).smul (P.mt.2.comp (by fun_prop)))
       ((by fun_prop : Continuous fun r : (uI × X) × S1 =>
        (sin (-(r.1.1.1 * (Real.pi / 2))) : ℂ)).smul (P.mt.2.comp (by fun_prop)))
       ((by fun_prop : Continuous fun r : (uI × X) × S1 =>
        (cos (-(r.1.1.1 * (Real.pi / 2))) : ℂ)).smul (P.mt.2.comp (by fun_prop)))⟩
 have hrot : ∀ θ x, rot θ x * rot (-θ) x = (P.ds P).mt x := fun θ x => by
  have hcs : (cos θ : ℂ) ^ 2 + (sin θ : ℂ) ^ 2 = 1 := by
   exact_mod_cast cos_sq_add_sin_sq θ
  dsimp only [rot, a1.ds]; rw [a5]
  simp only [Real.cos_neg, Real.sin_neg, ofReal_neg, neg_neg, smM,
   mSm, smul_smul, P.im x, ← add_smul]
  congr 1
  · rw [show (cos θ : ℂ) * cos θ + -(sin θ : ℂ) * -(sin θ : ℂ) = 1 by
     linear_combination hcs, one_smul]
  · rw [show (sin θ : ℂ) * cos θ + (cos θ : ℂ) * -(sin θ : ℂ) = 0 by ring, zero_smul]
  · rw [show (cos θ : ℂ) * (sin θ : ℂ) + -(sin θ : ℂ) * cos θ = 0 by ring, zero_smul]
  · rw [show (sin θ : ℂ) * sin θ + (cos θ : ℂ) * cos θ = 1 by
     linear_combination hcs, one_smul]
 have hrot' : ∀ θ x, rot (-θ) x * rot θ x = (P.ds P).mt x := fun θ x => by
  simpa using hrot (-θ) x
 have hrotL : ∀ θ x, (P.ds P).mt x * rot θ x = rot θ x := fun θ x => by
  simp [rot, a1.ds, a5, P.im x]
 have hrotR : ∀ θ x, rot θ x * (P.ds P).mt x = rot θ x := fun θ x => by
  simp [rot, a1.ds, a5, P.im x]
 have hF : a4 ((P.ds P).pb ⟨snd, c2_⟩) F := by
  refine ⟨fun ⟨t, x⟩ u => ?_, fun ⟨t, x⟩ u => ?_, fun ⟨t, x⟩ u => ?_⟩
  · let θ := t.1 * (Real.pi / 2)
    change (P.ds P).mt x * (a0 (f (x, u)) 0 0 (P.mt x) * rot θ x *
     a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-θ) x) =
     a0 (f (x, u)) 0 0 (P.mt x) * rot θ x * a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-θ) x
    simp only [← mA]; congr 3; change a0 (P.mt x) 0 0 (P.mt x) * a0 (f (x, u)) 0 0 (P.mt x) = _
    simp [a5, hf.left, P.im x]
  · let θ := t.1 * (Real.pi / 2)
    have hE : F ((t, x), u) = a0 (f (x, u)) 0 0 (P.mt x) * rot θ x *
     a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-θ) x := rfl
    change F ((t, x), u) * (P.ds P).mt x = F ((t, x), u); rw [hE, mA, hrotR]
  · let θ := t.1 * (Real.pi / 2)
    obtain ⟨gL, gR, fg, gf⟩ := hf.cp x u; let Q2 := (P.ds P).mt x
    let G := rot θ x * a0 (P.mt x) 0 0 (u.1 • P.mt x) * rot (-θ) x * a0 (hf.ci (x, u)) 0 0 (P.mt x)
    have hFG : F ((t, x), u) * G = Q2 := by
     dsimp only [F, G, Q2]
     have m1 : a0 (P.mt x) 0 0 (star u.1 • P.mt x) *
      (rot (-θ) x * rot θ x) * a0 (P.mt x) 0 0 (u.1 • P.mt x) = Q2 := by
      rw [hrot']; change _ * a0 (P.mt x) 0 0 (P.mt x) * _ = a0 (P.mt x) 0 0 (P.mt x)
      simp only [a5, mul_zero, zero_mul, add_zero, zero_add, smM, mSm, smul_smul, h9 u, one_smul,
        P.im x]
     have hFE : F ((t, x), u) = a0 (f (x, u)) 0 0 (P.mt x) * rot θ x *
      a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-θ) x := rfl
     rw [hFE]
     calc a0 (f (x, u)) 0 0 (P.mt x) * rot θ x *
           a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-θ) x *
           (rot θ x * a0 (P.mt x) 0 0 (u.1 • P.mt x) * rot (-θ) x * a0 (hf.ci (x, u)) 0 0 (P.mt x))
           = a0 (f (x, u)) 0 0 (P.mt x) * rot θ x *
            (a0 (P.mt x) 0 0 (star u.1 • P.mt x) * (rot (-θ) x * rot θ x) *
             a0 (P.mt x) 0 0 (u.1 • P.mt x)) * rot (-θ) x *
            a0 (hf.ci (x, u)) 0 0 (P.mt x) := by simp only [mA]
      _ = a0 (f (x, u)) 0 0 (P.mt x) * (rot θ x * rot (-θ) x) *
       a0 (hf.ci (x, u)) 0 0 (P.mt x) := by
       rw [m1, mA _ (rot θ x) Q2, hrotR]; simp only [mA]
      _ = Q2 := by
       rw [hrot]; dsimp only [Q2, a1.ds]; simp [ a5, hf.right, fg, P.im x]
    have hGF : G * F ((t, x), u) = Q2 := by
     dsimp only [F, G, Q2]
     have m1 : a0 (hf.ci (x, u)) 0 0 (P.mt x) *
      a0 (f (x, u)) 0 0 (P.mt x) = Q2 := by
      change _ = a0 (P.mt x) 0 0 (P.mt x); simp [a5, gf, P.im x]
     have m2 : a0 (P.mt x) 0 0 (u.1 • P.mt x) * (rot (-θ) x * rot θ x) *
      a0 (P.mt x) 0 0 (star u.1 • P.mt x) = Q2 := by
      rw [hrot']; change _ * a0 (P.mt x) 0 0 (P.mt x) * _ = a0 (P.mt x) 0 0 (P.mt x)
      simp only [a5, mul_zero, zero_mul, add_zero, zero_add, smM, mSm, smul_smul, j4 u, one_smul,
        P.im x]
     have hFE : F ((t, x), u) = a0 (f (x, u)) 0 0 (P.mt x) * rot θ x *
      a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-θ) x := rfl
     rw [hFE]
     calc rot θ x * a0 (P.mt x) 0 0 (u.1 • P.mt x) * rot (-θ) x *
           a0 (hf.ci (x, u)) 0 0 (P.mt x) *
           (a0 (f (x, u)) 0 0 (P.mt x) * rot θ x * a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-θ) x)
           = rot θ x * a0 (P.mt x) 0 0 (u.1 • P.mt x) * rot (-θ) x *
            (a0 (hf.ci (x, u)) 0 0 (P.mt x) * a0 (f (x, u)) 0 0 (P.mt x)) *
            rot θ x * a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-θ) x := by
            simp only [mA]
      _ = rot θ x * (a0 (P.mt x) 0 0 (u.1 • P.mt x) * (rot (-θ) x * rot θ x) *
       a0 (P.mt x) 0 0 (star u.1 • P.mt x)) * rot (-θ) x := by
       rw [m1, mA _ (rot (-θ) x) Q2, hrotR]; simp only [mA]
      _ = Q2 := by rw [m2, hrotR, hrot]
    have hGL : Q2 * G = G := by
     dsimp only [G, Q2]; simp only [← mA, hrotL]
    have hGR : G * Q2 = G := by
     dsimp only [G]; rw [mA]; congr 1; change _ * a0 (P.mt x) 0 0 (P.mt x) = _
     simp [a5, gR, P.im x]
    have hFE : F ((t, x), u) = a0 (f (x, u)) 0 0 (P.mt x) * rot θ x *
     a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-θ) x := rfl
    have hFL : Q2 * F ((t, x), u) = F ((t, x), u) := by
     rw [hFE]; simp only [← mA]; congr 3
     change a0 (P.mt x) 0 0 (P.mt x) * _ = _; simp [a5, hf.left, P.im x]
    have hFR : F ((t, x), u) * Q2 = F ((t, x), u) := by
     rw [hFE, mA, hrotR]
    refine iUE.mpr ⟨G + (1 - Q2), ?_, ?_⟩
    · change (F ((t, x), u) + (1 - Q2)) * (G + (1 - Q2)) = 1
      have hQ2 : Q2 * Q2 = Q2 := (P.ds P).im x
      simp only [add_mul, mul_add, hFG, mul_sub, sub_mul, mul_one, one_mul, hFR, hGL, hQ2]; abel
    · change (G + (1 - Q2)) * (F ((t, x), u) + (1 - Q2)) = 1
      have hQ2 : Q2 * Q2 = Q2 := (P.ds P).im x
      simp only [add_mul, mul_add, hGF, mul_sub, sub_mul, mul_one, one_mul, hFL, hGR, hQ2]; abel
 have hhom := p5 (P.ds P) F hF
 have hL : (b4 (P.ds P) ⟨fun q => F ((0, q.1), q.2), by fun_prop⟩
  ⟨fun x u => hF.left (0, x) u, fun x u => hF.right (0, x) u, fun x u => hF.unit (0, x) u⟩).k =
  (b4 P f hf).k + (b4 P ⟨fun q => star q.2.1 • P.mt q.1, by fun_prop⟩ (i8 P)).k := by
  rw [← p7 P f hf P _ (i8 P)]; refine congrArg a1.k (i6 (P.ds P) _ _ fun ⟨x, u⟩ => ?_)
  change a0 (f (x, u)) 0 0 (P.mt x) * rot (0 * (Real.pi / 2)) x *
   a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-(0 * (Real.pi / 2))) x =
   a0 (f (x, u)) 0 0 (star u.1 • P.mt x)
  simp [rot, a5, hf.right, P.im x]
 have hR : (b4 (P.ds P) ⟨fun q => F ((1, q.1), q.2), by fun_prop⟩
  ⟨fun x u => hF.left (1, x) u, fun x u => hF.right (1, x) u, fun x u => hF.unit (1, x) u⟩).k =
  (b4 P sf hsf).k + (b4 P ⟨fun q => P.mt q.1, P.mt.2.comp c1_⟩ (g6 P)).k := by
  rw [← p7 P sf hsf P _ (g6 P)]; refine congrArg a1.k (i6 (P.ds P) _ _ fun ⟨x, u⟩ => ?_)
  change a0 (f (x, u)) 0 0 (P.mt x) * rot (1 * (Real.pi / 2)) x *
   a0 (P.mt x) 0 0 (star u.1 • P.mt x) * rot (-(1 * (Real.pi / 2))) x =
   a0 (star u.1 • f (x, u)) 0 0 (P.mt x)
  simp [rot, a5, hf.right, P.im x]
 rw [hL, hR, E4, t9, C3, RingHom.map_add, RingHom.map_one, mul_add, mul_one] at hhom
 let c0 : K0 (X × S2) := K0.mp ⟨fst, c1_⟩ P.k
 calc (b4 P sf hsf).k = ((b4 P sf hsf).k + c0) - c0 := by abel
  _ = ((b4 P f hf).k + (c0 + c0 * K0.mp ⟨snd, c2_⟩ xS2)) - c0 := by
   rw [← hhom]
  _ = (b4 P f hf).k + c0 * K0.mp ⟨snd, c2_⟩ xS2 := by abel
lemma G5 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) :
 (b4 P ⟨fun q => q.2.1 • P.mt q.1, by fun_prop⟩ (q3 P)).k =
  K0.mp ⟨fst, c1_⟩ P.k - K0.mp ⟨fst, c1_⟩ P.k * K0.mp ⟨snd, c2_⟩ xS2 := by
 have h := u7 P ⟨fun q => q.2.1 • P.mt q.1, by fun_prop⟩ (q3 P)
 dsimp only [] at h
 have h' : K0.mp ⟨fst, c1_⟩ P.k =
  (b4 P ⟨fun q => q.2.1 • P.mt q.1, by fun_prop⟩ (q3 P)).k +
   K0.mp ⟨fst, c1_⟩ P.k * K0.mp ⟨snd, c2_⟩ xS2 := by
  rw [← h, ← t9]; refine congrArg a1.k (i6 P _ _ fun ⟨x, u⟩ => ?_)
  change P.mt x = star u.1 • (u.1 • P.mt x); rw [smul_smul, j4 u, one_smul]
 exact eq_sub_of_add_eq h'.symm
def a6 (r θ : ℝ) : ℂ := (r : ℂ) * exp ((θ : ℂ) * I)
lemma q7 (r θ : ℝ) : a6 r θ = circleMap 0 r θ := by simp [a6, circleMap]
lemma i9 {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖a6 r θ‖ = r := by
 rw [q7, norm_circleMap_zero, abs_of_nonneg hr]
lemma C5 : Continuous (fun p : ℝ × ℝ => a6 p.1 p.2) := by
 unfold a6; fun_prop
def d3 (θ : ℝ) : S1 := ⟨a6 1 θ, by rw [normSq_eq_norm_sq, i9 (by norm_num) θ]; norm_num⟩
lemma g7 : Continuous d3 := cSM (C5.comp (cK.prodMk continuous_id)) _
lemma H3 (r θ : ℝ) : a6 r (θ + 2 * Real.pi) = a6 r θ := by
 simp only [a6, ofReal_add, add_mul, exp_add]
 have h2 : exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
  simp [Complex.exp_two_pi_mul_I]
 rw [h2, mul_one]
def f2 {m n : ℕ} (f : ℝ → M_ m n) : M_ m n := fun i j => ∫ θ in (0 : ℝ)..2 * Real.pi, f θ i j
lemma w0 {X : Type} [TS X] {m n : ℕ} {f : X → ℝ → M_ m n}
 (hf : Continuous (fun p : X × ℝ => f p.1 p.2)) :
 Continuous (fun x => f2 (f x)) :=
 cMt fun i j =>
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
   (f := fun x θ => f x θ i j) ((cAA i j).comp hf) 0 (2 * Real.pi)
lemma j0 {l m n : ℕ} {f : ℝ → M_ l m} (hf : Continuous f) (C : M_ m n) :
 f2 (fun θ => f θ * C) = f2 f * C := by
 ext i j; simp only [f2, mAp]
 exact (iFS fun k _ => (((cAA i k).comp hf).mul cK).intervalIntegrable _ _).trans
  (sCg rfl fun k _ => iMC (C k j) _)
lemma j2 {l m n : ℕ} (C : M_ l m) {f : ℝ → M_ m n} (hf : Continuous f) :
 f2 (fun θ => C * f θ) = C * f2 f := by
 ext i j; simp only [f2, mAp]
 exact (iFS fun k _ => (cK.mul ((cAA k j).comp hf)).intervalIntegrable _ _).trans
  (sCg rfl fun k _ => iCM (C i k) _)
lemma H6 {m n : ℕ} (c : ℂ) (f : ℝ → M_ m n) : f2 (fun θ => c • f θ) = c • f2 f := by
 ext i j; simp only [f2, smA, sEM]; exact iCM c _
lemma E6 {m n : ℕ} {f : ℝ → M_ m n} (hf : Continuous f) (v : Fin n → ℂ) :
 (f2 f).mulVec v = fun i => ∫ θ in (0 : ℝ)..2 * Real.pi, (f θ).mulVec v i := by
 ext i; simp only [f2, mulVec, dotProduct]
 exact ((iFS fun k _ => (((cAA i k).comp hf).mul cK).intervalIntegrable _ _).trans
  (sCg rfl fun k _ => iMC (v k) _)).symm
lemma B0 {m n : ℕ} {f : ℝ → M_ m n} (hf : Continuous f) :
 a9 (f2 f) ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, a9 (f θ) := by
 unfold a9 f2; have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
 refine le_trans ?_ (iFS fun i _ =>
  (continuous_finsetSum _ fun j _ => ((cAA i j).comp hf).norm).intervalIntegrable _ _).symm.le
 refine Finset.sum_le_sum fun i _ => le_trans ?_ (iFS fun j _ =>
  ((cAA i j).comp hf).norm.intervalIntegrable _ _).symm.le
 exact Finset.sum_le_sum fun j _ => intervalIntegral.norm_integral_le_integral_norm hpi
lemma A4 {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < r) : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
  (∫ θ in (0 : ℝ)..2 * Real.pi, a6 r θ * (a6 r θ - z)⁻¹) = 1 := by
 have _ := hr
 have hci : (∮ w in C(0, r), (w - z)⁻¹) = 2 * (Real.pi : ℂ) * I :=
  circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball, dist_zero_right])
 unfold circleIntegral at hci; simp only [deriv_circleMap, sEM, ← q7] at hci
 have hpull : (∫ θ in (0 : ℝ)..2 * Real.pi, a6 r θ * I * (a6 r θ - z)⁻¹) =
  I * ∫ θ in (0 : ℝ)..2 * Real.pi, a6 r θ * (a6 r θ - z)⁻¹ := by
  rw [← iCM]; exact iCg fun θ _ => by ring
 rw [hpull] at hci
 have hint : (∫ θ in (0 : ℝ)..2 * Real.pi, a6 r θ * (a6 r θ - z)⁻¹) = ((2 * Real.pi : ℝ) : ℂ) :=
  mul_left_cancel₀ Complex.I_ne_zero (by rw [hci]; push_cast; ring)
 rw [hint]; exact inv_mul_cancel₀ (oNz.mpr (by positivity))
lemma y8 {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : r < ‖w‖) : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
  (∫ θ in (0 : ℝ)..2 * Real.pi, a6 r θ * (w - a6 r θ)⁻¹) = 0 := by
 have hdiff : ∀ z : ℂ, ‖z‖ < (r + ‖w‖) / 2 →
  DifferentiableAt ℂ (fun u : ℂ => (u - w)⁻¹) z := fun z hz =>
  (differentiableAt_id.sub (differentiableAt_const w)).inv fun heq => by
   have : z = w := sub_eq_zero.mp heq; rw [this] at hz; linarith
 have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 ((r + ‖w‖) / 2) := fun z hz => by
  rw [Metric.mem_closedBall, dist_zero_right] at hz; rw [Metric.mem_ball, dist_zero_right]; linarith
 have hci : (∮ z in C(0, r), (z - w)⁻¹) = 0 :=
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le Set.countable_empty
   (fun z hz => (hdiff z (by simpa using hsub hz)).continuousAt.continuousWithinAt)
   fun z hz => hdiff z (by simpa using hsub (Metric.ball_subset_closedBall hz.1))
 unfold circleIntegral at hci; simp only [deriv_circleMap, sEM, ← q7] at hci
 have hpull : (∫ θ in (0 : ℝ)..2 * Real.pi, a6 r θ * I * (a6 r θ - w)⁻¹) =
  (-I) * ∫ θ in (0 : ℝ)..2 * Real.pi, a6 r θ * (w - a6 r θ)⁻¹ := by
  rw [← iCM]; refine iCg fun θ _ => ?_
  have : a6 r θ - w = -(w - a6 r θ) := by ring
  rw [this, inv_neg]; ring
 rw [hpull] at hci
 rw [(mul_eq_zero.mp hci).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero), mul_zero]
lemma G1 (j : ℤ) : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
  (∫ θ in (0 : ℝ)..2 * Real.pi, exp ((j : ℂ) * (θ : ℂ) * I)) =
  if j = 0 then 1 else 0 := by
 by_cases hj : j = 0
 · subst hj; have hpi : (Real.pi : ℂ) ≠ 0 := oNz.mpr pi_ne_zero
   simp; field_simp
 · rw [if_neg hj]
   have hjc : (j : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hj) Complex.I_ne_zero
   let F : ℝ → ℂ := fun t => ((j : ℂ) * I)⁻¹ * exp ((j : ℂ) * (t : ℂ) * I)
   have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
    HasDerivAt F (exp ((j : ℂ) * (θ : ℂ) * I)) θ := fun θ _ => by
    have h1 : HasDerivAt (fun t : ℝ => (j : ℂ) * (t : ℂ) * I)
     ((j : ℂ) * I) θ := by
     simpa [mul_assoc] using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (j : ℂ)).mul_const I
    refine (((Complex.hasDerivAt_exp _).comp θ h1).const_mul (((j : ℂ) * I)⁻¹)).congr_deriv ?_
    rw [← mul_assoc, mul_comm (((j : ℂ) * I)⁻¹), mul_assoc, inv_mul_cancel₀ hjc, mul_one]
   have hint : IntervalIntegrable
    (fun θ : ℝ => exp ((j : ℂ) * (θ : ℂ) * I)) MeasureTheory.volume
    0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
   have hper : F (2 * Real.pi) = F 0 := by
    dsimp only [F]; congr 1
    have : (j : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * I =
     (j : ℂ) * (2 * (Real.pi : ℂ) * I) := by push_cast; ring
    rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]; simp
   rw [hper, sub_self, mul_zero]
lemma z9 {r : ℝ} (hr : 1 < r) {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
 (hsub : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ r → z ∈ U) (hg : DifferentiableOn ℂ g U) :
 (∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * g (a6 1 θ)) =
  ∫ θ in (0 : ℝ)..2 * Real.pi, a6 r θ * g (a6 r θ) := by
 have hann :=
  Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
   (c := (0 : ℂ)) (r := 1) (R := r) (s := ∅) (f := fun z => z * g z)
   zero_lt_one hr.le Set.countable_empty
   (fun z hz => (differentiableAt_id.mul (hg.differentiableAt (hU.mem_nhds
    (hsub z (by simpa using hz.2) (by simpa using hz.1))))).continuousAt.continuousWithinAt)
   (fun z hz => differentiableAt_id.mul (hg.differentiableAt (hU.mem_nhds
    (hsub z (le_of_lt (by simpa using hz.1.2)) (le_of_lt (by simpa using hz.1.1))))))
 have hci : ∀ s : ℝ, 0 < s → (∮ z in C((0 : ℂ), s), (z - 0)⁻¹ • (z * g z)) =
  I * ∫ θ in (0 : ℝ)..2 * Real.pi, a6 s θ * g (a6 s θ) := fun s hs => by
  unfold circleIntegral; rw [← iCM]; refine iCg fun θ _ => ?_
  have hcm : circleMap (0 : ℂ) s θ = a6 s θ := by simp [circleMap, a6]
  have hne : a6 s θ ≠ 0 := norm_ne_zero_iff.mp (by rw [i9 hs.le]; exact hs.ne')
  simp only [deriv_circleMap, hcm, sub_zero, sEM]
  rw [← mul_assoc (a6 s θ)⁻¹, inv_mul_cancel₀ hne, one_mul]; ring
 rw [hci r (by linarith), hci 1 zero_lt_one] at hann
 exact mul_left_cancel₀ Complex.I_ne_zero hann.symm
structure d5 {X : Type} [TS X] {n : ℕ} (P : a1 X n)
 (A B : C(X, Q_ n)) : Prop where
 aL : ∀ x, P.mt x * A x = A x
 aR : ∀ x, A x * P.mt x = A x
 bL : ∀ x, P.mt x * B x = B x
 bR : ∀ x, B x * P.mt x = B x
 unit : ∀ x (u : S1), IsUnit (u.1 • A x + B x + (1 - P.mt x))
def c1 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (A B : C(X, Q_ n)) (x : X) (z : ℂ) : Q_ n :=
 z • A x + B x + (1 - P.mt x)
lemma d5.toCornerLoop {X : Type} [TS X] {n : ℕ} {P : a1 X n} {A B : C(X, Q_ n)} (h : d5 P A B) :
 a4 P ⟨fun q => q.2.1 • A q.1 + B q.1, by fun_prop⟩ :=
 ⟨fun x u => by
   change P.mt x * (u.1 • A x + B x) = u.1 • A x + B x; rw [mul_add, mSm, h.aL, h.bL],
   fun x u => by
    change (u.1 • A x + B x) * P.mt x = u.1 • A x + B x; rw [add_mul, smM, h.aR, h.bR],
   h.unit⟩
lemma E8 {X : Type} [TS X] {n : ℕ} (P : a1 X n)
 (A B : C(X, Q_ n)) (x : X) {z : ℂ} (hu : IsUnit (c1 P A B x z))
 (i j : Fin n) :
 DifferentiableAt ℂ (fun w => ((c1 P A B x w)⁻¹ * A x) i j) z := by
 have hent : ∀ a b, DifferentiableAt ℂ (fun w => c1 P A B x w a b) z := fun a b => by
  unfold c1; simp only [aAp, smA, sEM]
  exact ((differentiableAt_id.mul_const _).add (differentiableAt_const _)).add
   (differentiableAt_const _)
 have hdet : ∀ {m : ℕ} (M : ℂ → Q_ m),
  (∀ a b, DifferentiableAt ℂ (fun w => M w a b) z) →
  DifferentiableAt ℂ (fun w => (M w).det) z := fun {m} M hM => by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ => (by
    have hp : DifferentiableAt ℂ (fun w => ∏ k : Fin m, M w (σ k) k) z :=
     DifferentiableAt.fun_finsetProd fun k _ => hM (σ k) k
    exact hp.const_mul _)
 have hadj : ∀ a b, DifferentiableAt ℂ (fun w => (c1 P A B x w).adjugate a b) z := by
  intro a b; simp only [Matrix.adjugate_apply]; refine hdet _ fun r c => ?_
  simp only [Matrix.updateRow_apply]; split_ifs
  · exact differentiableAt_const _
  · exact hent r c
 have hne : (c1 P A B x z).det ≠ 0 := ((iUd _).mp hu).ne_zero
 have hinv : ∀ a b, DifferentiableAt ℂ (fun w => (c1 P A B x w)⁻¹ a b) z := fun a b => by
  have heq : (fun w => (c1 P A B x w)⁻¹ a b) =
   fun w => ((c1 P A B x w).det)⁻¹ * (c1 P A B x w).adjugate a b := by
   ext w; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]; exact ((hdet _ hent).inv hne).mul (hadj a b)
 simp only [mAp]; exact DifferentiableAt.fun_sum fun k _ => (hinv i k).mul_const (A x k j)
lemma w1 {X : Type} [TS X] {n : ℕ} {P : a1 X n} {A B : C(X, Q_ n)} (h : d5 P A B) (x : X) (z : ℂ) :
 P.mt x * c1 P A B x z = z • A x + B x ∧
 c1 P A B x z * P.mt x = z • A x + B x ∧
 (IsUnit (c1 P A B x z) → P.mt x * (c1 P A B x z)⁻¹ = (c1 P A B x z)⁻¹ * P.mt x) := by
 have h1 : P.mt x * c1 P A B x z = z • A x + B x := by
  unfold c1; rw [mul_add, mul_add, mSm, h.aL, h.bL, mul_sub, mul_one, P.im x, sub_self, add_zero]
 have h2 : c1 P A B x z * P.mt x = z • A x + B x := by
  unfold c1; rw [add_mul, add_mul, smM, h.aR, h.bR, sub_mul, one_mul, P.im x, sub_self, add_zero]
 refine ⟨h1, h2, fun hu => ?_⟩
 have hd := (iUd _).mp hu
 calc P.mt x * (c1 P A B x z)⁻¹
       = ((c1 P A B x z)⁻¹ * c1 P A B x z) * P.mt x * (c1 P A B x z)⁻¹ := by
        rw [nonsing_inv_mul _ hd, one_mul]
  _ = (c1 P A B x z)⁻¹ * (P.mt x * (c1 P A B x z * (c1 P A B x z)⁻¹)) := by
   rw [mA (c1 P A B x z)⁻¹, h2, ← h1]; simp only [mA]
  _ = (c1 P A B x z)⁻¹ * P.mt x := by rw [mul_nonsing_inv _ hd, mul_one]
def d2 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (A B : C(X, Q_ n)) (x : X) : Q_ n :=
 ((2 * Real.pi : ℝ) : ℂ)⁻¹ • f2 (fun θ => a6 1 θ • ((c1 P A B x (a6 1 θ))⁻¹ * A x))
def d9 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (A B : C(X, Q_ n)) (h : d5 P A B) : a1 X n where
 mt := ⟨d2 P A B, by
  have hL : Continuous (fun p : X × ℝ => c1 P A B p.1 (a6 1 p.2)) := by
   unfold c1 a6; fun_prop
  have hinv : Continuous (fun p : X × ℝ => (c1 P A B p.1 (a6 1 p.2))⁻¹) :=
   e0 hL fun p => h.unit p.1 (d3 p.2)
  have hint : Continuous (fun p : X × ℝ => a6 1 p.2 • ((c1 P A B p.1 (a6 1 p.2))⁻¹ * A p.1)) :=
   (by unfold a6; fun_prop : Continuous fun p : X × ℝ => a6 1 p.2).smul (hinv.mul (A.2.comp c1_))
  exact (cK : Continuous fun _ : X => ((2 * Real.pi : ℝ) : ℂ)⁻¹).smul
   (w0 (f := fun x θ => a6 1 θ • ((c1 P A B x (a6 1 θ))⁻¹ * A x)) hint)⟩
 im x := by
  let U : Set ℂ := { z | IsUnit (c1 P A B x z) }
  have hUopen : IsOpen U := by
   have heq : U = (fun z : ℂ => (c1 P A B x z).det) ⁻¹' {(0 : ℂ)}ᶜ := by
    ext z; exact (iUd _).trans isUnit_iff_ne_zero
   rw [heq]; exact IsOpen.preimage (n3 (by unfold c1; fun_prop)) (@isOpen_compl_singleton ℂ _ _ 0)
  have hrad : ∀ u : S1, ∃ δ : ℝ, 0 < δ ∧ Metric.ball u.1 δ ⊆ U := fun u =>
   Metric.isOpen_iff.mp hUopen u.1 (h.unit x u)
  choose δ hδ hball using hrad
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
   (fun u : S1 => Metric.ball u (δ u / 2))
   (fun _ => Metric.isOpen_ball) fun u _ =>
    Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (half_pos (hδ u))⟩
  have hFne : F.Nonempty := by
   obtain ⟨u, hu, _⟩ := Set.mem_iUnion₂.mp (hF (sMU (d3 0))); exact ⟨u, hu⟩
  let η : ℝ := min (1 / 2) (F.inf' hFne fun u => δ u / 2)
  have hη : 0 < η := lt_min (by norm_num) ((Finset.lt_inf'_iff hFne).mpr fun u _ => half_pos (hδ u))
  let r : ℝ := 1 + η / 2; have hr : 1 < r := by dsimp only [r]; linarith
  have hann : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ r → z ∈ U := by
   intro z hz1 hzr; have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
   let uz : S1 := ⟨z / (‖z‖ : ℂ), by
    have hn2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hzne)
    rw [map_div₀, normSq_ofReal, normSq_eq_norm_sq]; field_simp⟩
   obtain ⟨u, huF, huz⟩ := Set.mem_iUnion₂.mp (hF (sMU uz))
   have hηu : η ≤ δ u / 2 := (min_le_right _ _).trans (Finset.inf'_le (fun v => δ v / 2) huF)
   refine hball u (Metric.mem_ball.mpr ?_)
   have hdz : dist z uz.1 < η := by
    rw [dist_eq_norm]
    have : z - z / (‖z‖ : ℂ) = (((‖z‖ - 1) / ‖z‖ : ℝ) : ℂ) * z := by
     have hc : (‖z‖ : ℂ) ≠ 0 := oNz.mpr (norm_ne_zero_iff.mpr hzne); push_cast; field_simp
    rw [this, norm_mul, Complex.norm_real,
     Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg z)),
     div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hzne)]
    dsimp only [r] at hzr; linarith
   calc dist z u.1 ≤ dist z uz.1 + dist uz.1 u.1 := dist_triangle _ _ _
    _ < η + δ u / 2 := add_lt_add hdz huz
    _ ≤ δ u / 2 + δ u / 2 := add_le_add_left hηu _
    _ = δ u := add_halves _
  let K : ℂ → Q_ n := fun z => (c1 P A B x z)⁻¹ * A x
  have hKcont : ∀ {s : ℝ}, 1 ≤ s → s ≤ r → Continuous (fun θ : ℝ => K (a6 s θ)) := by
   intro s hs1 hsr
   exact (e0 ((((by unfold a6; fun_prop : Continuous (a6 _)).smul cK).add cK).add cK) fun θ =>
    hann _ (by rw [i9 (by linarith)]; exact hs1) (by rw [i9 (by linarith)]; exact hsr)).mul cK
  have hshift : d2 P A B x =
   ((2 * Real.pi : ℝ) : ℂ)⁻¹ • f2 (fun φ => a6 r φ • K (a6 r φ)) := by
   ext i j; simp only [d2, f2, smA, sEM]; congr 1
   exact z9 hr hUopen hann fun z hz => (E8 P A B x hz i j).differentiableWithinAt
  have hres : ∀ z w : ℂ, z ∈ U → w ∈ U → w - z ≠ 0 →
   K z * K w = (w - z)⁻¹ • (K z - K w) := by
   intro z w hz hw hwz; have hdz := (iUd _).mp hz; have hdw := (iUd _).mp hw
   have hsub : c1 P A B x w - c1 P A B x z = (w - z) • A x := by
    unfold c1; rw [sub_smul]; abel
   have hdiff : (c1 P A B x z)⁻¹ - (c1 P A B x w)⁻¹ =
    (w - z) • ((c1 P A B x z)⁻¹ * A x * (c1 P A B x w)⁻¹) := by
    calc (c1 P A B x z)⁻¹ - (c1 P A B x w)⁻¹
          = (c1 P A B x z)⁻¹ * (c1 P A B x w - c1 P A B x z) * (c1 P A B x w)⁻¹ := by
           rw [mul_sub, sub_mul, mA, mul_nonsing_inv _ hdw, nonsing_inv_mul _ hdz, one_mul, mul_one]
     _ = _ := by rw [hsub, mSm, smM]
   dsimp only [K]; rw [← sub_mul, hdiff, smM, smul_smul, inv_mul_cancel₀ hwz, one_smul]
   simp only [mA]
  have hwz : ∀ θ φ : ℝ, a6 r φ - a6 1 θ ≠ 0 := fun θ φ heq => by
   have := congrArg norm (sub_eq_zero.mp heq)
   rw [i9 (by linarith), i9 (by norm_num)] at this; linarith
  have hc1 : Continuous (fun θ : ℝ => a6 1 θ • K (a6 1 θ)) :=
   (by unfold a6; fun_prop : Continuous (a6 1)).smul (hKcont le_rfl hr.le)
  have hcr : Continuous (fun φ : ℝ => a6 r φ • K (a6 r φ)) :=
   (by unfold a6; fun_prop : Continuous (a6 r)).smul (hKcont hr.le le_rfl)
  change d2 P A B x * d2 P A B x = d2 P A B x
  conv_lhs => arg 2; rw [hshift]
  dsimp only [d2]; rw [smM, mSm, ← j0 hc1]
  have hstep1 : f2 (fun θ => (a6 1 θ • K (a6 1 θ)) *
   f2 (fun φ => a6 r φ • K (a6 r φ))) =
   f2 (fun θ => f2 (fun φ =>
    (a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹) • (K (a6 1 θ) - K (a6 r φ)))) := by
   congr 1; ext θ; rw [← j2 _ hcr]; congr 1; ext φ
   rw [smM, mSm, smul_smul, hres _ _ (hann _ (by rw [i9 (by norm_num)])
     (by rw [i9 (by norm_num)]; exact hr.le))
     (hann _ (by rw [i9 (by linarith)]; exact hr.le)
      (by rw [i9 (by linarith)])) (hwz θ φ), smul_smul, mul_assoc]
  rw [hstep1]; ext i j; simp only [f2, smA, sAp, sEM]
  have hker : Continuous (fun p : ℝ × ℝ => a6 1 p.1 * a6 r p.2 * (a6 r p.2 - a6 1 p.1)⁻¹) :=
   ((by unfold a6; fun_prop : Continuous fun p : ℝ × ℝ => a6 1 p.1).mul
    (by unfold a6; fun_prop : Continuous fun p : ℝ × ℝ => a6 r p.2)).mul
    (Continuous.inv₀ (by unfold a6; fun_prop) fun p => hwz p.1 p.2)
  have hf1 : Continuous (fun p : ℝ × ℝ =>
   a6 1 p.1 * a6 r p.2 * (a6 r p.2 - a6 1 p.1)⁻¹ * K (a6 1 p.1) i j) :=
   hker.mul (((cAA i j).comp (hKcont le_rfl hr.le)).comp c1_)
  have hf2 : Continuous (fun p : ℝ × ℝ =>
   a6 1 p.1 * a6 r p.2 * (a6 r p.2 - a6 1 p.1)⁻¹ * K (a6 r p.2) i j) :=
   hker.mul (((cAA i j).comp (hKcont hr.le le_rfl)).comp c2_)
  have hsub1 : (fun θ => ∫ φ in (0 : ℝ)..2 * Real.pi,
   a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * (K (a6 1 θ) i j - K (a6 r φ) i j)) =
   fun θ => (∫ φ in (0 : ℝ)..2 * Real.pi, a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 1 θ) i j) -
    (∫ φ in (0 : ℝ)..2 * Real.pi,
     a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 r φ) i j) := by
   ext θ; simp only [mul_sub]
   exact iSb ((hf1.comp (cK.prodMk continuous_id)).intervalIntegrable _ _)
    ((hf2.comp (cK.prodMk continuous_id)).intervalIntegrable _ _)
  have hi1 : IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..2 * Real.pi,
   a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 1 θ) i j)
   MeasureTheory.volume 0 (2 * Real.pi) :=
   (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun θ φ => a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 1 θ) i j)
    hf1 _ _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => ∫ φ in (0 : ℝ)..2 * Real.pi,
   a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 r φ) i j)
   MeasureTheory.volume 0 (2 * Real.pi) :=
   (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun θ φ => a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 r φ) i j)
    hf2 _ _).intervalIntegrable _ _
  have hswap : (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi,
   a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 r φ) i j) =
   ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi,
    a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 r φ) i j := by
   have h2p : (0 : ℝ) ≤ 2 * Real.pi := by positivity
   simp only [intervalIntegral.integral_of_le h2p]
   have hsub : Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆
    Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
   let g2 : ℝ × ℝ → ℂ := fun p => a6 1 p.1 * a6 r p.2 * (a6 r p.2 - a6 1 p.1)⁻¹ * K (a6 r p.2) i j
   have hgm : MeasureTheory.IntegrableOn g2
    (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
    ((show Continuous g2 from hf2).continuousOn.integrableOn_compact
     (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
   have hint : MeasureTheory.Integrable g2
    ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
     (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rwa [MeasureTheory.Measure.prod_restrict]
   exact MeasureTheory.integral_integral_swap hint
  rw [hsub1, iSb hi1 hi2, hswap, mul_sub]
  have ht1 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi,
    a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 1 θ) i j) =
   ∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * K (a6 1 θ) i j := by
   rw [← iCM]; refine iCg fun θ _ => ?_
   have : (∫ φ in (0 : ℝ)..2 * Real.pi, a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 1 θ) i j) =
    (a6 1 θ * K (a6 1 θ) i j) * ∫ φ in (0 : ℝ)..2 * Real.pi, a6 r φ * (a6 r φ - a6 1 θ)⁻¹ := by
    rw [← iCM]; exact iCg fun φ _ => by ring
   rw [this]
   have hc := A4 (by linarith : 0 < r) (by rw [i9 (by norm_num)]; exact hr : ‖a6 1 θ‖ < r)
   rw [← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc, hc, mul_one]
  have ht2 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi,
    a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 r φ) i j) = 0 := by
   rw [← iCM]; refine (iCg fun φ _ => ?_).trans intervalIntegral.integral_zero
   have : (∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * a6 r φ * (a6 r φ - a6 1 θ)⁻¹ * K (a6 r φ) i j) =
    (a6 r φ * K (a6 r φ) i j) * ∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * (a6 r φ - a6 1 θ)⁻¹ := by
    rw [← iCM]; exact iCg fun θ _ => by ring
   rw [this]
   have hc := y8 (by norm_num : (0 : ℝ) < 1) (by rw [i9 (by linarith)]; exact hr : 1 < ‖a6 r φ‖)
   rw [← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc, hc, mul_zero]
  rw [ht1, ht2, sub_zero]
lemma y9 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (A B : C(X, Q_ n)) (h : d5 P A B) (x : X) :
 P.mt x * (d9 P A B h).mt x = (d9 P A B h).mt x ∧
 (d9 P A B h).mt x * P.mt x = (d9 P A B h).mt x := by
 have hc : Continuous (fun θ : ℝ => a6 1 θ • ((c1 P A B x (a6 1 θ))⁻¹ * A x)) :=
  (by unfold a6; fun_prop : Continuous (a6 1)).smul
      ((e0 ((((by unfold a6; fun_prop : Continuous (a6 _)).smul cK).add cK).add cK) fun θ =>
       (h.unit x (d3 θ) : IsUnit (c1 P A B x (a6 1 θ)))).mul cK)
 constructor
 · change P.mt x * d2 P A B x = d2 P A B x; unfold d2
   rw [mSm, ← j2 _ hc]; congr 2; funext θ
   rw [mSm, ← mA, (w1 h x (a6 1 θ)).2.2 (h.unit x (d3 θ)), mA, h.aL]
 · change d2 P A B x * P.mt x = d2 P A B x; unfold d2
   rw [smM, ← j0 hc]; congr 2; funext θ
   rw [smM, mA, h.aR]
lemma B5 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) (A B : C(X, Q_ n)) (h : d5 P A B) :
 (b4 P ⟨fun q => q.2.1 • A q.1 + B q.1, by fun_prop⟩ h.toCornerLoop).k =
  K0.mp ⟨fst, c1_⟩ P.k - K0.mp ⟨fst, c1_⟩ (d9 P A B h).k * K0.mp ⟨snd, c2_⟩ xS2 := by
 let Q₁ : a1 X n := d9 P A B h
 let Q₂ : X → Q_ n := fun x => ((2 * Real.pi : ℝ) : ℂ)⁻¹ •
   f2 (fun θ => a6 1 θ • (A x * (c1 P A B x (a6 1 θ))⁻¹))
 have hcL : ∀ x, Continuous (fun θ : ℝ => (c1 P A B x (a6 1 θ))⁻¹) := fun x =>
  e0 ((((by unfold a6; fun_prop : Continuous (a6 _)).smul cK).add cK).add cK) fun θ =>
    (h.unit x (d3 θ) : IsUnit (c1 P A B x (a6 1 θ)))
 have hcE1 : Continuous (a6 1) := by unfold a6; fun_prop
 have hAQ : ∀ x, A x * Q₁.mt x = Q₂ x * A x := fun x => by
  change A x * d2 P A B x = Q₂ x * A x; dsimp only [d2, Q₂]
  rw [mSm, smM,
   ← j2 (A x) (f := fun θ => a6 1 θ • ((c1 P A B x (a6 1 θ))⁻¹ * A x)) (hcE1.smul ((hcL x).mul cK)),
   ← j0 (f := fun θ => a6 1 θ • (A x * (c1 P A B x (a6 1 θ))⁻¹)) (hcE1.smul (cK.mul (hcL x))) (A x)]
  congr 2; ext θ; rw [mSm, smM, mA]
 have hBQ : ∀ x, B x * Q₁.mt x = Q₂ x * B x := fun x => by
  change B x * d2 P A B x = Q₂ x * B x; dsimp only [d2, Q₂]
  rw [mSm, smM,
   ← j2 (B x) (f := fun θ => a6 1 θ • ((c1 P A B x (a6 1 θ))⁻¹ * A x)) (hcE1.smul ((hcL x).mul cK)),
   ← j0 (f := fun θ => a6 1 θ • (A x * (c1 P A B x (a6 1 θ))⁻¹)) (hcE1.smul (cK.mul (hcL x))) (B x)]
  congr 2; ext θ; rw [mSm, smM]
  have hd : IsUnit (c1 P A B x (a6 1 θ)).det := (iUd _).mp (h.unit x (d3 θ))
  have e1 : B x = P.mt x * c1 P A B x (a6 1 θ) - a6 1 θ • A x := by
   rw [(w1 h x _).1]; abel
  have e2 : B x = c1 P A B x (a6 1 θ) * P.mt x - a6 1 θ • A x := by
   rw [(w1 h x _).2.1]; abel
  have hBL : B x * (c1 P A B x (a6 1 θ))⁻¹ * A x =
   A x - a6 1 θ • (A x * (c1 P A B x (a6 1 θ))⁻¹ * A x) := by
   conv_lhs => arg 1; arg 1; rw [e1]
   rw [sub_mul, sub_mul, mA (P.mt x), mul_nonsing_inv _ hd, mul_one, h.aL, smM, smM]
  have hLB : A x * (c1 P A B x (a6 1 θ))⁻¹ * B x =
   A x - a6 1 θ • (A x * (c1 P A B x (a6 1 θ))⁻¹ * A x) := by
   conv_lhs => arg 2; rw [e2]
   rw [mul_sub, mA (A x), ← mA _ (c1 P A B x _), nonsing_inv_mul _ hd, one_mul, h.aR, mSm]
  rw [← mA, hBL, ← hLB]
 let F : C((uI × X) × S1, Q_ n) :=
  ⟨fun r => (r.2.1 • A r.1.2 + (r.1.1.1 : ℂ) • B r.1.2) * Q₁.mt r.1.2 +
     ((r.1.1.1 : ℂ) • (r.2.1 • A r.1.2) + B r.1.2) * (P.mt r.1.2 - Q₁.mt r.1.2),
    by fun_prop⟩
 have hQ1c := y9 P A B h
 have hF : a4 (P.pb ⟨snd, c2_⟩) F := by
  refine ⟨fun ⟨t, x⟩ u => ?_, fun ⟨t, x⟩ u => ?_, fun ⟨t, x⟩ u => ?_⟩
  · change P.mt x * ((u.1 • A x + (t.1 : ℂ) • B x) * Q₁.mt x +
     ((t.1 : ℂ) • (u.1 • A x) + B x) * (P.mt x - Q₁.mt x)) = F ((t, x), u)
    simp only [mul_add, ← mA, mSm, h.aL, h.bL]; rfl
  · change ((u.1 • A x + (t.1 : ℂ) • B x) * Q₁.mt x +
     ((t.1 : ℂ) • (u.1 • A x) + B x) * (P.mt x - Q₁.mt x)) * P.mt x = F ((t, x), u)
    have hpq : (P.mt x - Q₁.mt x) * P.mt x = P.mt x - Q₁.mt x := by
     rw [sub_mul, P.im x, (hQ1c x).2]
    rw [add_mul, mA, (hQ1c x).2, mA, hpq]; rfl
  · refine i7 fun v hv => ?_
    change ((u.1 • A x + (t.1 : ℂ) • B x) * Q₁.mt x +
     ((t.1 : ℂ) • (u.1 • A x) + B x) * (P.mt x - Q₁.mt x) + (1 - P.mt x)).mulVec v = 0 at hv
    have hperp : (1 - P.mt x).mulVec v = 0 := by
     have hp := congrArg (1 - P.mt x).mulVec hv; simp only [mulVec_zero, Matrix.add_mulVec] at hp
     have z1 : (1 - P.mt x) * ((u.1 • A x + (t.1 : ℂ) • B x) * Q₁.mt x) = 0 := by
      simp only [sub_mul, one_mul, mul_add, ← mA, mSm, h.aL, h.bL]; abel
     have z2 : (1 - P.mt x) * (((t.1 : ℂ) • (u.1 • A x) + B x) * (P.mt x - Q₁.mt x)) = 0 := by
      simp only [sub_mul, one_mul, mul_add, ← mA, mSm, h.aL, h.bL]; abel
     rw [mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, z1, z2, Matrix.zero_mulVec, add_zero, zero_add] at hp
     rwa [show (1 - P.mt x) * (1 - P.mt x) = 1 - P.mt x from P.compl.im x] at hp
    rw [Matrix.add_mulVec, hperp, add_zero] at hv; by_cases ht1 : t.1 = 1
    · have hsum : (u.1 • A x + (t.1 : ℂ) • B x) * Q₁.mt x +
       ((t.1 : ℂ) • (u.1 • A x) + B x) * (P.mt x - Q₁.mt x) = u.1 • A x + B x := by
       rw [ht1]; simp only [ofReal_one, one_smul, mul_sub, add_mul, smM, h.aR, h.bR]; abel
      rw [hsum] at hv
      have hLv : (c1 P A B x u.1).mulVec v = 0 := by
       unfold c1; rw [Matrix.add_mulVec, hv, hperp, add_zero]
      have hd : IsUnit (c1 P A B x u.1).det := (iUd _).mp (h.unit x u)
      have h0 := congrArg (c1 P A B x u.1)⁻¹.mulVec hLv
      rwa [mulVec_zero, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec] at h0
    · have htlt : t.1 < 1 := lt_of_le_of_ne t.2.2 ht1
      have hPv : (P.mt x).mulVec v = v := by
       rw [Matrix.sub_mulVec, one_mulVec, sub_eq_zero] at hperp; exact hperp.symm
      let v₁ := (Q₁.mt x).mulVec v; let v₀ := (P.mt x - Q₁.mt x).mulVec v
      have hQ2_1 : Q₂ x * (u.1 • A x + (t.1 : ℂ) • B x) * Q₁.mt x =
       (u.1 • A x + (t.1 : ℂ) • B x) * Q₁.mt x := by
       simp only [mul_add, add_mul, mSm, smM, mA, ← hAQ x, ← hBQ x, Q₁.im x]
      have hQ2_0 : Q₂ x * ((t.1 : ℂ) • (u.1 • A x) + B x) * (P.mt x - Q₁.mt x) = 0 := by
       have hqp : Q₁.mt x * (P.mt x - Q₁.mt x) = 0 := by
        rw [mul_sub, (hQ1c x).2, Q₁.im x, sub_self]
       simp only [mul_add, add_mul, mSm, smM, mA,
        ← hAQ x, ← hBQ x, hqp, mul_zero, smul_zero, add_zero]
      have hv1_eq : (u.1 • A x + (t.1 : ℂ) • B x).mulVec v₁ = 0 := by
       have hq := congrArg (Q₂ x).mulVec hv
       rw [mulVec_zero, Matrix.add_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec] at hq
       have hq1 : (Q₂ x * ((u.1 • A x + (t.1 : ℂ) • B x) * Q₁.mt x)).mulVec v =
        (u.1 • A x + (t.1 : ℂ) • B x).mulVec v₁ := by
        rw [← mA, hQ2_1, mulVec_mulVec]
       have hq2 : (Q₂ x * (((t.1 : ℂ) • (u.1 • A x) + B x) * (P.mt x - Q₁.mt x))).mulVec v =
        0 := by
        rw [← mA, hQ2_0, Matrix.zero_mulVec]
       rwa [hq1, hq2, add_zero] at hq
      have hv0_eq : ((t.1 : ℂ) • (u.1 • A x) + B x).mulVec v₀ = 0 := by
       rw [Matrix.add_mulVec] at hv
       have h1 : ((u.1 • A x + (t.1 : ℂ) • B x) * Q₁.mt x).mulVec v = 0 := by
        rw [← mulVec_mulVec]; exact hv1_eq
       rw [h1, zero_add, ← mulVec_mulVec] at hv; exact hv
      have hPv1 : (P.mt x).mulVec v₁ = v₁ := by
       dsimp only [v₁]; rw [mulVec_mulVec, (hQ1c x).1]
      have hPv0 : (P.mt x).mulVec v₀ = v₀ := by
       dsimp only [v₀]; rw [mulVec_mulVec, mul_sub, P.im x, (hQ1c x).1]
      have hQ1v1 : (Q₁.mt x).mulVec v₁ = v₁ := by
       dsimp only [v₁]; rw [mulVec_mulVec, Q₁.im x]
      have hQ1v0 : (Q₁.mt x).mulVec v₀ = 0 := by
       dsimp only [v₀]; rw [mulVec_mulVec, mul_sub, (hQ1c x).2, Q₁.im x, sub_self,
        Matrix.zero_mulVec]
      have hcK : Continuous (fun θ : ℝ => a6 1 θ • ((c1 P A B x (a6 1 θ))⁻¹ * A x)) :=
       hcE1.smul ((hcL x).mul cK)
      have hQ1app : ∀ w : Fin n → ℂ, (Q₁.mt x).mulVec w = fun i =>
       ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        a6 1 θ * ((c1 P A B x (a6 1 θ))⁻¹.mulVec ((A x).mulVec w) i) := by
       intro w; ext i
       change (((2 * Real.pi : ℝ) : ℂ)⁻¹ • f2
        (fun θ => a6 1 θ • ((c1 P A B x (a6 1 θ))⁻¹ * A x))).mulVec w i = _
       rw [Matrix.smul_mulVec]; simp only [Pi.smul_apply, sEM, E6 hcK]
       congr 1; exact iCg fun θ _ => by
        simp [Matrix.smul_mulVec, mulVec_mulVec]
      have hv1_zero : v₁ = 0 := by
       by_cases ht0 : t.1 = 0
       · rw [ht0, ofReal_zero, zero_smul, add_zero, Matrix.smul_mulVec] at hv1_eq
         have hu0 : u.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [A8 u]; norm_num)
         have hAv : (A x).mulVec v₁ = 0 := (smul_eq_zero.mp hv1_eq).resolve_left hu0
         rw [← hQ1v1, hQ1app v₁]; ext i; simp [hAv]
       · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
         have htc : (t.1 : ℂ) ≠ 0 := oNz.mpr ht0; let α : ℂ := u.1 / (t.1 : ℂ)
         have hα : 1 < ‖α‖ := by
          simp only [α, norm_div, A8 u, Complex.norm_real, Real.norm_of_nonneg t.2.1]
          exact (one_lt_div htpos).mpr htlt
         have hBv : (B x).mulVec v₁ = (-α) • (A x).mulVec v₁ := by
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at hv1_eq
          have he := eq_neg_of_add_eq_zero_right hv1_eq; ext i; have hi := congrFun he i
          simp only [Pi.smul_apply, Pi.neg_apply, sEM, α] at hi ⊢; field_simp; linear_combination hi
         have hrel : ∀ θ : ℝ, (c1 P A B x (a6 1 θ))⁻¹.mulVec ((A x).mulVec v₁) =
          (-(α - a6 1 θ)⁻¹) • v₁ := by
          intro θ; have hd : IsUnit (c1 P A B x (a6 1 θ)).det := (iUd _).mp (h.unit x (d3 θ))
          have hne : a6 1 θ - α ≠ 0 := fun heq => by
           have := congrArg norm (sub_eq_zero.mp heq)
           rw [i9 (by norm_num)] at this; linarith
          have h1p : (1 - P.mt x).mulVec v₁ = 0 := by
           rw [Matrix.sub_mulVec, one_mulVec, hPv1, sub_self]
          have hL1 : (c1 P A B x (a6 1 θ)).mulVec v₁ = (a6 1 θ - α) • (A x).mulVec v₁ := by
           unfold c1
           rw [Matrix.add_mulVec, h1p, add_zero, Matrix.add_mulVec, Matrix.smul_mulVec,
            hBv, sub_smul, neg_smul]; abel
          have hi := congrArg (c1 P A B x (a6 1 θ))⁻¹.mulVec hL1
          rw [mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec, mulVec_smul] at hi
          have hinv : (a6 1 θ - α)⁻¹ = -(α - a6 1 θ)⁻¹ := by
           rw [show a6 1 θ - α = -(α - a6 1 θ) by ring, inv_neg]
          rw [← hinv]
          simpa [smul_smul, inv_mul_cancel₀ hne] using congrArg ((a6 1 θ - α)⁻¹ • ·) hi.symm
         rw [← hQ1v1, hQ1app v₁]; ext i; simp only [hrel, Pi.smul_apply, sEM, Pi.zero_apply]
         have hp : (∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * (-(α - a6 1 θ)⁻¹ * v₁ i)) =
          (-v₁ i) * ∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * (α - a6 1 θ)⁻¹ := by
          rw [← iCM]; exact iCg fun θ _ => by ring
         rw [hp]
         calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
               ((-v₁ i) * ∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * (α - a6 1 θ)⁻¹)
               = (-v₁ i) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
                ∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * (α - a6 1 θ)⁻¹) := by ring
          _ = 0 := by rw [y8 (by norm_num) hα, mul_zero]
      have hv0_zero : v₀ = 0 := by
       let β : ℂ := (t.1 : ℂ) * u.1
       have hβ : ‖β‖ < 1 := by
        simp only [β, norm_mul, A8 u, mul_one, Complex.norm_real,
         Real.norm_of_nonneg t.2.1]; exact htlt
       have hBv : (B x).mulVec v₀ = (-β) • (A x).mulVec v₀ := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul] at hv0_eq
        exact (eq_neg_of_add_eq_zero_right hv0_eq).trans (by simp [β, neg_smul])
       have hrel : ∀ θ : ℝ, (c1 P A B x (a6 1 θ))⁻¹.mulVec ((A x).mulVec v₀) =
        (a6 1 θ - β)⁻¹ • v₀ := by
        intro θ; have hd : IsUnit (c1 P A B x (a6 1 θ)).det := (iUd _).mp (h.unit x (d3 θ))
        have hne : a6 1 θ - β ≠ 0 := fun heq => by
         have := congrArg norm (sub_eq_zero.mp heq)
         rw [i9 (by norm_num)] at this; linarith
        have h1p : (1 - P.mt x).mulVec v₀ = 0 := by
         rw [Matrix.sub_mulVec, one_mulVec, hPv0, sub_self]
        have hL0 : (c1 P A B x (a6 1 θ)).mulVec v₀ = (a6 1 θ - β) • (A x).mulVec v₀ := by
         unfold c1
         rw [Matrix.add_mulVec, h1p, add_zero, Matrix.add_mulVec, Matrix.smul_mulVec,
          hBv, sub_smul, neg_smul]; abel
        have hi := congrArg (c1 P A B x (a6 1 θ))⁻¹.mulVec hL0
        rw [mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec, mulVec_smul] at hi
        simpa [smul_smul, inv_mul_cancel₀ hne] using congrArg ((a6 1 θ - β)⁻¹ • ·) hi.symm
       ext i; have h0i := congrFun (hQ1v0.symm.trans (hQ1app v₀)) i
       simp only [hrel, Pi.smul_apply, sEM, Pi.zero_apply] at h0i
       have hp : (∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * ((a6 1 θ - β)⁻¹ * v₀ i)) =
        v₀ i * ∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * (a6 1 θ - β)⁻¹ := by
        rw [← iCM]; exact iCg fun θ _ => by ring
       rw [hp] at h0i
       calc v₀ i = v₀ i * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
             ∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * (a6 1 θ - β)⁻¹) := by
             rw [A4 (by norm_num) hβ, mul_one]
        _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
         (v₀ i * ∫ θ in (0 : ℝ)..2 * Real.pi, a6 1 θ * (a6 1 θ - β)⁻¹) := by ring
        _ = 0 := h0i.symm
      calc v = (P.mt x).mulVec v := hPv.symm
       _ = v₁ + v₀ := by dsimp only [v₁, v₀]; rw [Matrix.sub_mulVec]; abel
       _ = 0 := by rw [hv1_zero, hv0_zero, add_zero]
 have hhom := p5 P F hF
 have hF1 : (b4 P ⟨fun q => F ((1, q.1), q.2), by fun_prop⟩
  ⟨fun x u => hF.left (1, x) u, fun x u => hF.right (1, x) u, fun x u => hF.unit (1, x) u⟩).k =
  (b4 P ⟨fun q => q.2.1 • A q.1 + B q.1, by fun_prop⟩ h.toCornerLoop).k :=
  congrArg a1.k (i6 P _ _ fun ⟨x, u⟩ => by
   change (u.1 • A x + ((1 : ℝ) : ℂ) • B x) * Q₁.mt x +
    (((1 : ℝ) : ℂ) • (u.1 • A x) + B x) * (P.mt x - Q₁.mt x) = u.1 • A x + B x
   simp only [ofReal_one, one_smul, mul_sub, add_mul, smM, h.aR, h.bR]; abel)
 let R₁ : a1 X n :=
  ⟨⟨fun x => P.mt x - Q₁.mt x, by fun_prop⟩, fun x => by
    change (P.mt x - Q₁.mt x) * (P.mt x - Q₁.mt x) = P.mt x - Q₁.mt x
    rw [sub_mul, mul_sub, mul_sub, P.im x, Q₁.im x, (hQ1c x).1, (hQ1c x).2]; abel⟩
 have hR1c : ∀ x, P.mt x * R₁.mt x = R₁.mt x ∧ R₁.mt x * P.mt x = R₁.mt x := fun x =>
  ⟨by change P.mt x * (P.mt x - Q₁.mt x) = P.mt x - Q₁.mt x; rw [mul_sub, P.im x, (hQ1c x).1],
    by change (P.mt x - Q₁.mt x) * P.mt x = P.mt x - Q₁.mt x; rw [sub_mul, P.im x, (hQ1c x).2]⟩
 have hQR : ∀ x, Q₁.mt x * R₁.mt x = 0 := fun x => by
  change Q₁.mt x * (P.mt x - Q₁.mt x) = 0; rw [mul_sub, (hQ1c x).2, Q₁.im x, sub_self]
 have hRQ : ∀ x, R₁.mt x * Q₁.mt x = 0 := fun x => by
  change (P.mt x - Q₁.mt x) * Q₁.mt x = 0; rw [sub_mul, (hQ1c x).1, Q₁.im x, sub_self]
 have hPadd : P.k = Q₁.k + R₁.k := by
  rw [← a1.k0_dsum]; refine (a2.trans ?_ (a1.add_orthog_equiv Q₁ R₁ hQR hRQ)).ke
  suffices heq : P = ⟨⟨fun x => Q₁.mt x + R₁.mt x, by fun_prop⟩, _⟩ by
   rw [heq]; exact a2.refl _
  apply a1.ext; intro x i j; change P.mt x i j = Q₁.mt x i j + (P.mt x i j - Q₁.mt x i j); ring
 let s1One : S1 := ⟨1, by simp⟩
 have hF0 : a4 P ⟨fun q => F ((0, q.1), q.2), by fun_prop⟩ :=
  ⟨fun x u => hF.left (0, x) u, fun x u => hF.right (0, x) u, fun x u => hF.unit (0, x) u⟩
 let cMat : C(X, Q_ n) := ⟨fun x => F ((0, x), s1One), by fun_prop⟩
 let dMat : C(X, Q_ n) := ⟨fun x => hF0.ci (x, s1One), by fun_prop⟩
 let fSplit : C(X × S1, Q_ n) := ⟨fun q => q.2.1 • Q₁.mt q.1 + R₁.mt q.1, by fun_prop⟩
 have hfSplit : a4 P fSplit :=
  ⟨fun x u => by
    change P.mt x * (u.1 • Q₁.mt x + R₁.mt x) = u.1 • Q₁.mt x + R₁.mt x
    rw [mul_add, mSm, (hQ1c x).1, (hR1c x).1],
    fun x u => by
     change (u.1 • Q₁.mt x + R₁.mt x) * P.mt x = u.1 • Q₁.mt x + R₁.mt x
     rw [add_mul, smM, (hQ1c x).2, (hR1c x).2],
    fun x u => by
     have hsum : Q₁.mt x + R₁.mt x = P.mt x := by
      change Q₁.mt x + (P.mt x - Q₁.mt x) = P.mt x; abel
     refine iUE.mpr ⟨star u.1 • Q₁.mt x + R₁.mt x + (1 - P.mt x), ?_, ?_⟩
     · change (u.1 • Q₁.mt x + R₁.mt x + (1 - P.mt x)) *
        (star u.1 • Q₁.mt x + R₁.mt x + (1 - P.mt x)) = 1
       simp only [add_mul, mul_add, smM, mSm, smul_smul, j4 u, one_smul,
        Q₁.im x, R₁.im x, hQR x, hRQ x, smul_zero, mul_sub, sub_mul, mul_one,
        one_mul, (hR1c x).1, (hR1c x).2, P.im x]
       simp only [← hsum, add_mul, mul_add, Q₁.im x, hQR x, hRQ x, add_zero, zero_add]; abel
     · change (star u.1 • Q₁.mt x + R₁.mt x + (1 - P.mt x)) *
        (u.1 • Q₁.mt x + R₁.mt x + (1 - P.mt x)) = 1
       simp only [add_mul, mul_add, smM, mSm, smul_smul, h9 u, one_smul,
        Q₁.im x, R₁.im x, hQR x, hRQ x, smul_zero, mul_sub, sub_mul, mul_one,
        one_mul, (hR1c x).1, (hR1c x).2, P.im x]
       simp only [← hsum, add_mul, mul_add, Q₁.im x, hQR x, hRQ x, add_zero, zero_add]; abel⟩
 have hF0_eq : (b4 P ⟨fun q => F ((0, q.1), q.2), by fun_prop⟩ hF0).k =
  (b4 P fSplit hfSplit).k :=
  (i3 P _ hF0 P fSplit hfSplit P.mt cMat P.mt dMat
   P.im P.im P.im P.im P.im P.im
   (fun x => (hF0.cp x s1One).2.2.1) (fun x => (hF0.cp x s1One).2.2.2)
   (fun x => hF0.left x s1One) (fun x => hF0.right x s1One)
   (fun x => (hF0.cp x s1One).1) (fun x => (hF0.cp x s1One).2.1)
   fun x u => by
    have hcf : cMat x * fSplit (x, u) = F ((0, x), u) := by
     change (((1 : ℂ) • A x + ((0 : ℝ) : ℂ) • B x) * Q₁.mt x +
      (((0 : ℝ) : ℂ) • ((1 : ℂ) • A x) + B x) * R₁.mt x) *
      (u.1 • Q₁.mt x + R₁.mt x) =
      (u.1 • A x + ((0 : ℝ) : ℂ) • B x) * Q₁.mt x + (((0 : ℝ) : ℂ) • (u.1 • A x) + B x) * R₁.mt x
     simp only [ofReal_zero, one_smul, zero_smul, add_zero, zero_add, add_mul,
      mul_add, mSm, smM, mA, Q₁.im x, R₁.im x,
      hQR x, hRQ x, mul_zero, smul_zero]
    calc fSplit (x, u) = P.mt x * fSplit (x, u) := (hfSplit.left x u).symm
     _ = dMat x * (cMat x * fSplit (x, u)) := by
      rw [← mA]; congr 1; exact ((hF0.cp x s1One).2.2.2).symm
     _ = dMat x * F ((0, x), u) * P.mt x := by
      rw [hcf, mA]; congr 1; exact (hF0.right x u : F ((0, x), u) * P.mt x = F ((0, x), u)).symm).ke
 have hSplit_eq : (b4 P fSplit hfSplit).k =
  (b4 Q₁ ⟨fun q => q.2.1 • Q₁.mt q.1, by fun_prop⟩ (q3 Q₁)).k +
  (b4 R₁ ⟨fun q => R₁.mt q.1, R₁.mt.2.comp c1_⟩ (g6 R₁)).k := by
  rw [← p7]
  let ufn : X → M_ n (n + n) := fun x i j =>
   Sum.casesOn (fS.symm j) (fun j₁ => Q₁.mt x i j₁) (fun j₂ => R₁.mt x i j₂)
  let vfn : X → M_ (n + n) n := fun x i j =>
   Sum.casesOn (fS.symm i) (fun i₁ => Q₁.mt x i₁ j) (fun i₂ => R₁.mt x i₂ j)
  have huc : Continuous ufn := cMt fun i j => by
   dsimp only [ufn]; cases fS.symm j
   · exact (cAA _ _).comp Q₁.mt.2
   · exact (cAA _ _).comp R₁.mt.2
  have hvc : Continuous vfn := cMt fun i j => by
   dsimp only [vfn]; cases fS.symm i
   · exact (cAA _ _).comp Q₁.mt.2
   · exact (cAA _ _).comp R₁.mt.2
  have huv : ∀ x, ufn x * vfn x = P.mt x := fun x => by
   ext i j; rw [mAp, ← fS.sum_comp, sST]; simp only [ufn, vfn, sSa, ← mAp, Q₁.im x, R₁.im x]
   change Q₁.mt x i j + (P.mt x i j - Q₁.mt x i j) = P.mt x i j; ring
  have hvu : ∀ x, vfn x * ufn x = (Q₁.ds R₁).mt x := fun x => by
   ext i j; rw [mAp]
   obtain ⟨i₁ | i₂, rfl⟩ := sSj i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := sSj j <;>
    (change _ = a0 (Q₁.mt x) 0 0 (R₁.mt x) _ _
     simp only [ufn, vfn, a0, rAp, bAp, sSa, fB1, fB2, fB3, fB4]
     first
     | exact congrFun (congrFun (Q₁.im x) i₁) j₁
     | exact congrFun (congrFun (hQR x) i₁) j₂
     | exact congrFun (congrFun (hRQ x) i₂) j₁
     | exact congrFun (congrFun (R₁.im x) i₂) j₂)
  have huL : ∀ x, P.mt x * ufn x = ufn x := fun x => by
   ext i j; obtain ⟨j₁ | j₂, rfl⟩ := sSj j
   · rw [mAp]; simp only [ufn, sSa]; exact congrFun (congrFun (hQ1c x).1 i) j₁
   · rw [mAp]; simp only [ufn, sSa]; exact congrFun (congrFun (hR1c x).1 i) j₂
  have huR : ∀ x, ufn x * (Q₁.ds R₁).mt x = ufn x := fun x => by
   rw [← hvu, ← mA, huv, huL]
  have hvR : ∀ x, vfn x * P.mt x = vfn x := fun x => by
   ext i j; obtain ⟨i₁ | i₂, rfl⟩ := sSj i
   · rw [mAp]; simp only [vfn, sSa]; exact congrFun (congrFun (hQ1c x).2 i₁) j
   · rw [mAp]; simp only [vfn, sSa]; exact congrFun (congrFun (hR1c x).2 i₂) j
  have hvL : ∀ x, (Q₁.ds R₁).mt x * vfn x = vfn x := fun x => by
   rw [← hvu, mA, huv, hvR]
  refine (i3 P fSplit hfSplit (Q₁.ds R₁) _ _ ⟨ufn, huc⟩ ⟨ufn, huc⟩ ⟨vfn, hvc⟩ ⟨vfn, hvc⟩
   huv hvu huL huR hvL hvR huv hvu huL huR hvL hvR fun x u => ?_).ke
  have hv1 : vfn x * fSplit (x, u) = fun r c => Sum.casesOn (fS.symm r)
   (fun r₁ => (u.1 • Q₁.mt x) r₁ c) (fun r₂ => R₁.mt x r₂ c) := by
   ext r c; obtain ⟨r₁ | r₂, rfl⟩ := sSj r
   · rw [mAp]; simp only [vfn, sSa]
     exact congr_fun (congr_fun (show Q₁.mt x * (u.1 • Q₁.mt x + R₁.mt x) =
      u.1 • Q₁.mt x by rw [mul_add, mSm, Q₁.im x, hQR x, add_zero]) r₁) c
   · rw [mAp]; simp only [vfn, sSa]
     exact congr_fun (congr_fun (show R₁.mt x * (u.1 • Q₁.mt x + R₁.mt x) =
      R₁.mt x by rw [mul_add, mSm, R₁.im x, hRQ x, smul_zero, zero_add]) r₂) c
  change a0 (u.1 • Q₁.mt x) 0 0 (R₁.mt x) = vfn x * fSplit (x, u) * ufn x; rw [hv1]; ext a b
  obtain ⟨a₁ | a₂, rfl⟩ := sSj a <;>
   obtain ⟨b₁ | b₂, rfl⟩ := sSj b <;>
   (change a0 (u.1 • Q₁.mt x) 0 0 (R₁.mt x) _ _ = ∑ k : Fin n, _ * ufn x k _
    simp only [ufn, a0, rAp, bAp, sSa, fB1, fB2, fB3, fB4, zAp, smA, sEM, mul_assoc, ← mul_sum]
    first
    | (congr 1; exact (congrFun (congrFun (Q₁.im x) a₁) b₁).symm)
    | exact (mul_eq_zero_of_right _ (congrFun (congrFun (hQR x) a₁) b₂)).symm
    | exact (congrFun (congrFun (hRQ x) a₂) b₁).symm
    | exact (congrFun (congrFun (R₁.im x) a₂) b₂).symm)
 rw [hF1, hF0_eq, hSplit_eq, G5, t9] at hhom; rw [← hhom, hPadd, RingHom.map_add]; abel
lemma o5 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) (A B : C(uI × X, Q_ n))
 (h : d5 (P.pb ⟨snd, c2_⟩) A B) :
 (d9 P ⟨fun x => A (0, x), by fun_prop⟩ ⟨fun x => B (0, x), by fun_prop⟩
  ⟨fun x => h.aL (0, x), fun x => h.aR (0, x), fun x => h.bL (0, x), fun x => h.bR (0, x),
    fun x u => h.unit (0, x) u⟩).k =
 (d9 P ⟨fun x => A (1, x), by fun_prop⟩ ⟨fun x => B (1, x), by fun_prop⟩
  ⟨fun x => h.aL (1, x), fun x => h.aR (1, x), fun x => h.bL (1, x), fun x => h.bR (1, x),
    fun x u => h.unit (1, x) u⟩).k := by
 let H := d9 (P.pb ⟨snd, c2_⟩) A B h; have hk := K0.eh H
 have h0 : H.pb ⟨fun x => (0, x), by fun_prop⟩ =
  d9 P ⟨fun x => A (0, x), by fun_prop⟩ ⟨fun x => B (0, x), by fun_prop⟩
   ⟨fun x => h.aL (0, x), fun x => h.aR (0, x), fun x => h.bL (0, x), fun x => h.bR (0, x),
     fun x u => h.unit (0, x) u⟩ := a1.ext fun _ _ _ => rfl
 have h1 : H.pb ⟨fun x => (1, x), by fun_prop⟩ =
  d9 P ⟨fun x => A (1, x), by fun_prop⟩ ⟨fun x => B (1, x), by fun_prop⟩
   ⟨fun x => h.aL (1, x), fun x => h.aR (1, x), fun x => h.bL (1, x), fun x => h.bR (1, x),
     fun x u => h.unit (1, x) u⟩ := a1.ext fun _ _ _ => rfl
 rwa [h0, h1] at hk
lemma t7 {X : Type} [TS X] {m n : ℕ} (P₁ : a1 X m) (A₁ B₁ : C(X, Q_ m)) (h₁ : d5 P₁ A₁ B₁)
 (P₂ : a1 X n) (A₂ B₂ : C(X, Q_ n)) (h₂ : d5 P₂ A₂ B₂)
 (h12 : d5 (P₁.ds P₂)
  ⟨fun x => a0 (A₁ x) 0 0 (A₂ x), a8 A₁.2 cK cK A₂.2⟩
  ⟨fun x => a0 (B₁ x) 0 0 (B₂ x), a8 B₁.2 cK cK B₂.2⟩) :
 (d9 (P₁.ds P₂) _ _ h12).k = (d9 P₁ A₁ B₁ h₁).k + (d9 P₂ A₂ B₂ h₂).k := by
 rw [← a1.k0_dsum]; congr 1; apply a1.ext; intro x i j
 let A12 : C(X, Q_ (m + n)) := ⟨fun y => a0 (A₁ y) 0 0 (A₂ y), a8 A₁.2 cK cK A₂.2⟩
 let B12 : C(X, Q_ (m + n)) := ⟨fun y => a0 (B₁ y) 0 0 (B₂ y), a8 B₁.2 cK cK B₂.2⟩
 have hinv : ∀ θ : ℝ, (c1 (P₁.ds P₂) A12 B12 x (a6 1 θ))⁻¹ =
  a0 ((c1 P₁ A₁ B₁ x (a6 1 θ))⁻¹) 0 0 ((c1 P₂ A₂ B₂ x (a6 1 θ))⁻¹) := by
  intro θ; have hd1 : IsUnit (c1 P₁ A₁ B₁ x (a6 1 θ)).det := (iUd _).mp (h₁.unit x (d3 θ))
  have hd2 : IsUnit (c1 P₂ A₂ B₂ x (a6 1 θ)).det := (iUd _).mp (h₂.unit x (d3 θ))
  have hd12 : IsUnit (c1 (P₁.ds P₂) A12 B12 x (a6 1 θ)).det := (iUd _).mp (h12.unit x (d3 θ))
  have hL12 : c1 (P₁.ds P₂) A12 B12 x (a6 1 θ) =
   a0 (c1 P₁ A₁ B₁ x (a6 1 θ)) 0 0 (c1 P₂ A₂ B₂ x (a6 1 θ)) := by
   ext a b; obtain ⟨a | a, rfl⟩ := sSj a <;>
    obtain ⟨b | b, rfl⟩ := sSj b <;>
    (simp [c1, A12, B12, a1.ds, a0, oAp, Fin.ext_iff]; try omega)
  have hmul : c1 (P₁.ds P₂) A12 B12 x (a6 1 θ) *
   a0 ((c1 P₁ A₁ B₁ x (a6 1 θ))⁻¹) 0 0 ((c1 P₂ A₂ B₂ x (a6 1 θ))⁻¹) = 1 := by
   rw [hL12, a5]; simp only [mul_nonsing_inv _ hd1, mul_nonsing_inv _ hd2]
   ext a b; obtain ⟨a | a, rfl⟩ := sSj a <;>
    obtain ⟨b | b, rfl⟩ := sSj b <;> (simp [a0, oAp, Fin.ext_iff]; try omega)
  calc (c1 (P₁.ds P₂) A12 B12 x (a6 1 θ))⁻¹
        = (c1 (P₁.ds P₂) A12 B12 x (a6 1 θ))⁻¹ *
         (c1 (P₁.ds P₂) A12 B12 x (a6 1 θ) * _) := by rw [hmul, mul_one]
   _ = _ := by rw [← mA, nonsing_inv_mul _ hd12, one_mul]
 have hprod : ∀ θ : ℝ, a6 1 θ • ((c1 (P₁.ds P₂) A12 B12 x (a6 1 θ))⁻¹ * A12 x) =
  a0 (a6 1 θ • ((c1 P₁ A₁ B₁ x (a6 1 θ))⁻¹ * A₁ x)) 0 0
   (a6 1 θ • ((c1 P₂ A₂ B₂ x (a6 1 θ))⁻¹ * A₂ x)) := fun θ => by
  rw [hinv θ]; change a6 1 θ • (_ * a0 (A₁ x) 0 0 (A₂ x)) = _; rw [a5]; ext a b
  obtain ⟨a | a, rfl⟩ := sSj a <;>
   obtain ⟨b | b, rfl⟩ := sSj b <;> simp [a0]
 change d2 (P₁.ds P₂) A12 B12 x i j = a0 (d2 P₁ A₁ B₁ x) 0 0 (d2 P₂ A₂ B₂ x) i j
 obtain ⟨i | i, rfl⟩ := sSj i <;>
  obtain ⟨j | j, rfl⟩ := sSj j <;>
  simp [d2, f2, hprod, a0]
lemma h8 {X : Type} [TS X] {m n : ℕ} (P : a1 X m) (A B : C(X, Q_ m)) (h : d5 P A B)
 (Q : a1 X n) (A' B' : C(X, Q_ n)) (h' : d5 Q A' B')
 (u₁ u₂ : C(X, M_ m n)) (v₁ v₂ : C(X, M_ n m))
 (huv₁ : ∀ x, u₁ x * v₁ x = P.mt x) (_hvu₁ : ∀ x, v₁ x * u₁ x = Q.mt x)
 (hv₁L : ∀ x, Q.mt x * v₁ x = v₁ x)
 (huv₂ : ∀ x, u₂ x * v₂ x = P.mt x) (hvu₂ : ∀ x, v₂ x * u₂ x = Q.mt x)
 (hv₂R : ∀ x, v₂ x * P.mt x = v₂ x)
 (hA : ∀ x, A' x = v₂ x * A x * u₁ x) (hB : ∀ x, B' x = v₂ x * B x * u₁ x) :
 (d9 P A B h).k = (d9 Q A' B' h').k := by
 have hrel : ∀ x, (d9 Q A' B' h').mt x = v₁ x * (d9 P A B h).mt x * u₁ x := by
  intro x
  have hc : Continuous (fun θ : ℝ => a6 1 θ • ((c1 P A B x (a6 1 θ))⁻¹ * A x)) :=
   (by unfold a6; fun_prop : Continuous (a6 1)).smul
       ((e0 ((((by unfold a6; fun_prop : Continuous (a6 _)).smul cK).add cK).add cK) fun θ =>
        (h.unit x (d3 θ) : IsUnit (c1 P A B x (a6 1 θ)))).mul cK)
  change d2 Q A' B' x = v₁ x * d2 P A B x * u₁ x; unfold d2
  rw [mSm, smM, ← j2 (v₁ x) hc,
   ← j0 (f := fun θ => v₁ x * (a6 1 θ • ((c1 P A B x (a6 1 θ))⁻¹ * A x))) (i0 cK hc) (u₁ x)]
  congr 2; funext θ; rw [mSm, smM]; congr 1
  have hd : IsUnit (c1 P A B x (a6 1 θ)).det := (iUd _).mp (h.unit x (d3 θ))
  have hd' : IsUnit (c1 Q A' B' x (a6 1 θ)).det := (iUd _).mp (h'.unit x (d3 θ))
  have h1 : c1 Q A' B' x (a6 1 θ) * v₁ x = v₂ x * (P.mt x * c1 P A B x (a6 1 θ)) := by
   rw [(w1 h x _).1]; unfold c1
   rw [Matrix.add_mul, Matrix.sub_mul, oM, hv₁L, sub_self, add_zero, Matrix.add_mul, smM, hA, hB]
   calc a6 1 θ • (v₂ x * A x * u₁ x * v₁ x) + v₂ x * B x * u₁ x * v₁ x
         = a6 1 θ • (v₂ x * A x * (u₁ x * v₁ x)) + v₂ x * B x * (u₁ x * v₁ x) := by
          simp only [mA]
    _ = v₂ x * (a6 1 θ • A x + B x) := by
     rw [huv₁, mA (v₂ x), h.aR, mA (v₂ x), h.bR, Matrix.mul_add, mSm]
  have hinter : c1 Q A' B' x (a6 1 θ) * (v₁ x * (c1 P A B x (a6 1 θ))⁻¹ * u₂ x) =
   Q.mt x := by
   calc c1 Q A' B' x (a6 1 θ) * (v₁ x * (c1 P A B x (a6 1 θ))⁻¹ * u₂ x)
         = (c1 Q A' B' x (a6 1 θ) * v₁ x) * (c1 P A B x (a6 1 θ))⁻¹ * u₂ x := by
          simp only [mA]
    _ = v₂ x * (P.mt x * (c1 P A B x (a6 1 θ) * (c1 P A B x (a6 1 θ))⁻¹)) * u₂ x := by
     rw [h1]; simp only [mA]
    _ = Q.mt x := by rw [mul_nonsing_inv _ hd, mul_one, hv₂R, hvu₂]
  have hinv : (c1 Q A' B' x (a6 1 θ))⁻¹ * Q.mt x =
   v₁ x * (c1 P A B x (a6 1 θ))⁻¹ * u₂ x := by
   rw [← hinter, ← mA, nonsing_inv_mul _ hd', one_mul]
  rw [← h'.aL x, ← mA, hinv, hA x]
  calc v₁ x * (c1 P A B x (a6 1 θ))⁻¹ * u₂ x * (v₂ x * A x * u₁ x)
        = v₁ x * (c1 P A B x (a6 1 θ))⁻¹ * ((u₂ x * v₂ x) * A x) * u₁ x := by
         simp only [mA]
   _ = v₁ x * ((c1 P A B x (a6 1 θ))⁻¹ * A x) * u₁ x := by
    rw [huv₂, h.aL]; simp only [mA]
 have hQc := y9 P A B h
 exact (a2.uv
  ⟨fun x => (d9 P A B h).mt x * u₁ x, by fun_prop⟩
  ⟨fun x => v₁ x * (d9 P A B h).mt x, by fun_prop⟩
  (fun x => by
   change (d9 P A B h).mt x * u₁ x * (v₁ x * (d9 P A B h).mt x) = _
   calc (d9 P A B h).mt x * u₁ x * (v₁ x * (d9 P A B h).mt x)
         = (d9 P A B h).mt x * (u₁ x * v₁ x) * (d9 P A B h).mt x := by
          simp only [mA]
    _ = _ := by rw [huv₁, (hQc x).2, (d9 P A B h).im x])
  (fun x => by
   change v₁ x * (d9 P A B h).mt x * ((d9 P A B h).mt x * u₁ x) = _; rw [hrel x]; simp only [mA]
   rw [← mA ((d9 P A B h).mt x), (d9 P A B h).im x])).ke
lemma C6 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (B : C(X, Q_ n)) (h : d5 P ⟨fun _ => 0, cK⟩ B) :
 (d9 P ⟨fun _ => 0, cK⟩ B h).k = 0 := by
 have heq : d9 P ⟨fun _ => 0, cK⟩ B h = a1.zero X n :=
  a1.ext fun x i j => by
   change d2 P ⟨fun _ => 0, cK⟩ B x i j = 0; simp [d2, f2]
 rw [heq, a1.k0_zero]
lemma B6 {X : Type} [TS X] {n : ℕ} (P : a1 X n)
 (h : d5 P ⟨fun x => -P.mt x, by fun_prop⟩ ⟨fun _ => 0, cK⟩) :
 (d9 P ⟨fun x => -P.mt x, by fun_prop⟩ ⟨fun _ => 0, cK⟩ h).k = P.k := by
 congr 1; apply a1.ext; intro x i j
 have hterm : ∀ θ : ℝ, a6 1 θ • ((c1 P ⟨fun y => -P.mt y, by fun_prop⟩
  ⟨fun _ => 0, cK⟩ x (a6 1 θ))⁻¹ * (-P.mt x)) = P.mt x := by
  intro θ; have hz : a6 1 θ ≠ 0 := norm_ne_zero_iff.mp (by rw [i9 (by norm_num)]; norm_num)
  have hL : c1 P ⟨fun y => -P.mt y, by fun_prop⟩ ⟨fun _ => 0, cK⟩ x (a6 1 θ) *
   (-(a6 1 θ)⁻¹ • P.mt x + (1 - P.mt x)) = 1 := by
   change (a6 1 θ • (-P.mt x) + 0 + (1 - P.mt x)) * (-(a6 1 θ)⁻¹ • P.mt x + (1 - P.mt x)) = 1
   simp only [add_zero, smul_neg, neg_smul, add_mul, mul_add, neg_mul, mul_neg,
    smM, mSm, smul_smul, inv_mul_cancel₀ hz,
    one_smul, mul_sub, sub_mul, mul_one, one_mul, P.im x]; abel
  have hd : IsUnit (c1 P ⟨fun y => -P.mt y, by fun_prop⟩
   ⟨fun _ => 0, cK⟩ x (a6 1 θ)).det :=
   (iUd _).mp (h.unit x (d3 θ))
  have hinv : (c1 P ⟨fun y => -P.mt y, by fun_prop⟩
   ⟨fun _ => 0, cK⟩ x (a6 1 θ))⁻¹ =
   -(a6 1 θ)⁻¹ • P.mt x + (1 - P.mt x) := by
   calc _ = _ * (c1 P _ _ x (a6 1 θ) * _) := by rw [hL, mul_one]
    _ = _ := by rw [← mA, nonsing_inv_mul _ hd, one_mul]
  rw [hinv, add_mul, mul_neg, mul_neg, sub_mul, one_mul, P.im x, sub_self, neg_zero, add_zero,
   neg_smul, neg_mul, neg_neg, smM, P.im x, smul_smul, mul_inv_cancel₀ hz, one_smul]
 change d2 P ⟨fun y => -P.mt y, by fun_prop⟩ ⟨fun _ => 0, cK⟩ x i j = P.mt x i j
 have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := oNz.mpr (by positivity); simp only [d2, f2, smA, sEM]
 have hti : ∀ θ, a6 1 θ * (((c1 P ⟨fun y => -P.mt y, by fun_prop⟩
  ⟨fun _ => 0, cK⟩ x (a6 1 θ))⁻¹ * (-P.mt x)) i j) = P.mt x i j :=
  fun θ => congr_fun (congr_fun (hterm θ) i) j
 dsimp only [ContinuousMap.coe_mk]; simp_rw [hti]
 rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← mul_assoc,
  inv_mul_cancel₀ hpi, one_mul]
def b3 {X : Type} [TS X] {n : ℕ} (d : ℕ) (c : Fin (d + 1) → C(X, Q_ n)) (x : X) (z : ℂ) : Q_ n :=
 ∑ k : Fin (d + 1), (z ^ (k : ℕ)) • c k x
lemma l3 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) (c : Fin (d + 1) → C(X, Q_ n))
 (hc : ∀ k x, P.mt x * c k x = c k x) (x : X) (z : ℂ) :
 P.mt x * b3 d c x z = b3 d c x z := by
 simp only [b3, mul_sum, mSm, hc]
lemma l0 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) (c : Fin (d + 1) → C(X, Q_ n))
 (hc : ∀ k x, c k x * P.mt x = c k x) (x : X) (z : ℂ) :
 b3 d c x z * P.mt x = b3 d c x z := by
 simp only [b3, sum_mul, smM, hc]
structure c9 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n)
 (c : Fin (d + 1) → C(X, Q_ n)) : Prop where
 cL : ∀ k x, P.mt x * c k x = c k x
 cR : ∀ k x, c k x * P.mt x = c k x
 unit : ∀ x (u : S1), IsUnit (b3 d c x u.1 + (1 - P.mt x))
lemma c9.toCornerLoop {X : Type} [TS X] {n : ℕ} {d : ℕ} {P : a1 X n}
 {c : Fin (d + 1) → C(X, Q_ n)} (h : c9 d P c) :
 a4 P ⟨fun q => b3 d c q.1 q.2.1, by unfold b3; fun_prop⟩ :=
 ⟨fun x u => by
   change P.mt x * b3 d c x u.1 = b3 d c x u.1; simp only [b3, mul_sum, mSm, h.cL],
   fun x u => by
    change b3 d c x u.1 * P.mt x = b3 d c x u.1; simp only [b3, sum_mul, smM, h.cR],
   h.unit⟩
def c4 {m n : ℕ} (B : Fin m → Fin m → Q_ n) : Q_ (m * n) :=
 fun a b => B (fP.symm a).1 (fP.symm b).1 (fP.symm a).2 (fP.symm b).2
lemma e5 {m n : ℕ} (B₁ B₂ : Fin m → Fin m → Q_ n) :
 c4 B₁ * c4 B₂ = c4 (fun i j => ∑ k : Fin m, B₁ i k * B₂ k j) := by
 ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b; rw [mAp, ← fP.sum_comp, sPT]
 simp only [c4, pSa, suA, mAp]
lemma A7 {m n : ℕ} (B₁ B₂ : Fin m → Fin m → Q_ n) :
 c4 B₁ + c4 B₂ = c4 (fun i j => B₁ i j + B₂ i j) := by ext a b; simp [c4]
lemma D4 {m n : ℕ} (B₁ B₂ : Fin m → Fin m → Q_ n) :
 c4 B₁ - c4 B₂ = c4 (fun i j => B₁ i j - B₂ i j) := by ext a b; simp [c4]
lemma F9 {m n : ℕ} (z : ℂ) (B : Fin m → Fin m → Q_ n) :
 z • c4 B = c4 (fun i j => z • B i j) := by ext a b; simp [c4]
lemma j8 {m n : ℕ} : (1 : Q_ (m * n)) = c4 (fun i j => if i = j then 1 else 0) := by
 ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b; by_cases h : i = j
 · subst h; by_cases hr : r = s <;> simp [c4, oAp, hr]
 · simp [c4, h, show fP (i, r) ≠ fP (j, s) from fun he => h (congr_arg fst (fP.injective he))]
lemma f1 {X : Type} [TS X] {m n : ℕ} {B : X → Fin m → Fin m → Q_ n}
 (hB : ∀ i j, Continuous (fun x => B x i j)) :
 Continuous (fun x => c4 (B x)) :=
 cMt fun a b => (cAA (fP.symm a).2 (fP.symm b).2).comp (hB (fP.symm a).1 (fP.symm b).1)
def a3 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) : a1 X ((d + 1) * n) := (a1.id X (d + 1)).tn P
lemma b5 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) (x : X) :
 (a3 d P).mt x = c4 (fun i j => if i = j then P.mt x else 0) := by
 ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a
 obtain ⟨⟨j, s⟩, rfl⟩ := pSj b; by_cases h : i = j <;> simp [a3, a1.tn, a1.id, a7, c4, h]
lemma G4 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) :
 (a3 d P).k = ((d + 1 : ℕ) : K0 X) * P.k := by
 unfold a3; rw [a1.k0_tensor, a1.k0_id]
def c8 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) : C(X, Q_ ((d + 1) * n)) :=
 ⟨fun x => c4 fun i j => if i.1 = j.1 + 1 then -P.mt x else 0,
   f1 fun i j => by
    by_cases h : i.1 = j.1 + 1 <;> simp only [h, ↓reduceIte]
    · exact P.mt.2.neg
    · exact cK⟩
def c5 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) (c : Fin (d + 1) → C(X, Q_ n)) :
 C(X, Q_ ((d + 1) * n)) :=
 ⟨fun x => c4 fun i j => if i.1 = 0 then c j x else if i = j then P.mt x else 0,
   f1 fun i j => by
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceIte]; fun_prop
    · by_cases hij : i = j
      · subst hij; simp only [h0, ↓reduceIte]; exact P.mt.2
      · simp only [h0, hij, ↓reduceIte]; exact cK⟩
def m8 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) (x : X) (z : ℂ) : Q_ ((d + 1) * n) :=
 c4 fun i j => if j.1 ≤ i.1 then (z ^ (i.1 - j.1)) • P.mt x else 0
def l8 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) (x : X) (z : ℂ) : Q_ ((d + 1) * n) :=
 c4 fun i j => if i = j then P.mt x else if i.1 = j.1 + 1 then (-z) • P.mt x else 0
def f5 {X : Type} [TS X] {n : ℕ} (d : ℕ)
 (c : Fin (d + 1) → C(X, Q_ n)) (j : Fin (d + 1)) (x : X) (z : ℂ) :
 Q_ n :=
 ∑ k : Fin (d + 1), if j.1 ≤ k.1 then (z ^ (k.1 - j.1)) • c k x else 0
def k7 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n)
 (c : Fin (d + 1) → C(X, Q_ n)) (x : X) (z : ℂ) :
 Q_ ((d + 1) * n) :=
 c4 fun i j => if i = j then P.mt x else if i.1 = 0 then -f5 d c j x z else 0
def m6 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n)
 (c : Fin (d + 1) → C(X, Q_ n)) (x : X) (z : ℂ) :
 Q_ ((d + 1) * n) :=
 c4 fun i j => if i = j then P.mt x else if i.1 = 0 then f5 d c j x z else 0
lemma r4 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) (c : Fin (d + 1) → C(X, Q_ n))
 (hcL : ∀ k x, P.mt x * c k x = c k x) (hcR : ∀ k x, c k x * P.mt x = c k x)
 (x : X) (z : ℂ) :
 m8 d P x z * l8 d P x z = (a3 d P).mt x ∧
 l8 d P x z * m8 d P x z = (a3 d P).mt x ∧
 k7 d P c x z * m6 d P c x z = (a3 d P).mt x ∧
 m6 d P c x z * k7 d P c x z = (a3 d P).mt x ∧
 k7 d P c x z * (z • c8 d P x + c5 d P c x) * m8 d P x z =
  c4 fun i j =>
   if i = j then (if i.1 = 0 then b3 d c x z else P.mt x) else 0 := by
 have hRR : m8 d P x z * l8 d P x z = (a3 d P).mt x := by
  rw [b5]; unfold m8 l8; rw [e5]; congr 1; funext i j
  by_cases hij : i = j
  · subst hij; rw [s1_ i]
    · simp [P.im x]
    · intro k _ hki
      by_cases hk : k.1 ≤ i.1
      · have : k.1 < i.1 := lt_of_le_of_ne hk (Fin.val_ne_of_ne hki)
        simp [hk, hki, show ¬ k.1 = i.1 + 1 by omega]
      · simp [hk]
    · intro hf; exact fEl (hf (mU _))
  · rw [if_neg hij]
    by_cases hle : j.1 ≤ i.1
    · have hlt : j.1 < i.1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne hij).symm
      let j1 : Fin (d + 1) := ⟨j.1 + 1, by omega⟩
      have hne : j ≠ j1 := Fin.ne_of_val_ne (by change j.1 ≠ j.1 + 1; omega)
      rw [← Finset.add_sum_erase _ _ (mU j),
       ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mU j1⟩)]
      have hrest : ∑ k ∈ (univ.erase j).erase j1,
       (if k.1 ≤ i.1 then (z ^ (i.1 - k.1)) • P.mt x else 0) *
       (if k = j then P.mt x else if k.1 = j.1 + 1 then (-z) • P.mt x else 0) = 0 :=
       s0_ fun k hk => by
        have hk1 : k ≠ j1 := (mem_erase.mp hk).1
        have hk0 : k ≠ j := (mem_erase.mp (mem_erase.mp hk).2).1
        simp [hk0, show ¬ k.1 = j.1 + 1 from fun he => hk1 (Fin.ext he)]
      have hsub : i.1 - j.1 = (i.1 - (j.1 + 1)) + 1 := by omega
      rw [hrest, add_zero]
      simp only [hle, ↓reduceIte, hne.symm, show j1.1 = j.1 + 1 from rfl, smM, mSm, P.im x]
      have hle1 : j.1 + 1 ≤ i.1 := by omega
      simp only [hle1, ↓reduceIte, neg_smul, neg_mul, smM, smul_smul, P.im x, hsub, pow_succ]
      rw [mul_comm z]; abel
    · refine s0_ fun k _ => ?_
      by_cases hk : k.1 ≤ i.1
      · simp [hk, show k ≠ j from Fin.ne_of_val_ne (by omega), show ¬ k.1 = j.1 + 1 by omega]
      · simp [hk]
 have hRR' : l8 d P x z * m8 d P x z = (a3 d P).mt x := by
  rw [b5]; unfold m8 l8; rw [e5]; congr 1; funext i j
  by_cases hi0 : i.1 = 0
  · rw [s1_ i]
    · by_cases hij : i = j
      · subst hij; simp [P.im x]
      · simp [hij, show ¬ j.1 ≤ i.1 by have := Fin.val_ne_of_ne hij; omega]
    · intro k _ hki; simp [hki.symm, show ¬ i.1 = k.1 + 1 by omega]
    · intro hf; exact fEl (hf (mU _))
  · let im : Fin (d + 1) := ⟨i.1 - 1, by omega⟩
    have hne : i ≠ im := Fin.ne_of_val_ne (by change i.1 ≠ i.1 - 1; omega)
    rw [← Finset.add_sum_erase _ _ (mU i),
     ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mU im⟩)]
    have hrest : ∑ k ∈ (univ.erase i).erase im,
     (if i = k then P.mt x else if i.1 = k.1 + 1 then (-z) • P.mt x else 0) *
     (if j.1 ≤ k.1 then (z ^ (k.1 - j.1)) • P.mt x else 0) = 0 :=
     s0_ fun k hk => by
      have hk1 : k ≠ im := (mem_erase.mp hk).1
      have hk0 : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [hk0.symm, show ¬ i.1 = k.1 + 1 from fun he =>
       hk1 (Fin.ext (by change k.1 = i.1 - 1; omega))]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hne, show i.1 = im.1 + 1 by change i.1 = i.1 - 1 + 1; omega]
    by_cases hij : i = j
    · subst hij
      simp [show ¬ i.1 ≤ im.1 by change ¬ i.1 ≤ i.1 - 1; omega,
       show i.1 ≤ im.1 + 1 by change i.1 ≤ i.1 - 1 + 1; omega,
       show im.1 + 1 - i.1 = 0 by change i.1 - 1 + 1 - i.1 = 0; omega, P.im x]
    · rw [if_neg hij]
      by_cases hle : j.1 ≤ i.1
      · have hlt : j.1 < i.1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne hij).symm
        have hle' : j.1 ≤ im.1 := by change j.1 ≤ i.1 - 1; omega
        have hsub : i.1 - j.1 = (im.1 - j.1) + 1 := by change i.1 - j.1 = i.1 - 1 - j.1 + 1; omega
        have hle1 : j.1 ≤ im.1 + 1 := by change j.1 ≤ i.1 - 1 + 1; omega
        have hsub1 : im.1 + 1 - j.1 = (im.1 - j.1) + 1 := by change i.1 - 1 + 1 - j.1 = _; omega
        simp only [hle', hle1, ↓reduceIte, neg_smul, neg_mul,
         mSm, smM, smul_smul, P.im x, hsub1, pow_succ]
        try rw [mul_comm z (z ^ (im.1 - j.1))]
        abel
      · simp [show ¬ j.1 ≤ im.1 by change ¬ j.1 ≤ i.1 - 1; omega,
         show ¬ j.1 ≤ im.1 + 1 by change ¬ j.1 ≤ i.1 - 1 + 1; omega]
 have htL : ∀ j, P.mt x * f5 d c j x z = f5 d c j x z := fun j => by
  unfold f5; rw [mul_sum]; refine sCg rfl fun k _ => ?_
  split_ifs <;> simp [hcL]
 have htR : ∀ j, f5 d c j x z * P.mt x = f5 d c j x z := fun j => by
  unfold f5; rw [sum_mul]; refine sCg rfl fun k _ => ?_
  split_ifs <;> simp [hcR]
 have hEE : k7 d P c x z * m6 d P c x z = (a3 d P).mt x := by
  rw [b5]; dsimp only [k7, m6]; rw [e5]; congr 1; funext i j
  by_cases hij : i = j
  · subst hij; rw [s1_ i]; · simp [P.im x]
    · intro k _ hki; by_cases hk0 : k.1 = 0
      · have hi0 : i.1 ≠ 0 := fun hi0 => hki (Fin.ext (hk0.trans hi0.symm))
        simp [hki, Ne.symm hki, hk0, hi0]
      · simp [hki, Ne.symm hki, hk0]
    · intro hf; exact fEl (hf (mU _))
  · rw [if_neg hij]; by_cases hi0 : i.1 = 0
    · rw [← Finset.add_sum_erase _ _ (mU i),
       ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hij, mU j⟩)]
      have hrest : ∑ k ∈ (univ.erase i).erase j,
       (if i = k then P.mt x else if i.1 = 0 then -f5 d c k x z else 0) *
       (if k = j then P.mt x else if k.1 = 0 then f5 d c j x z else 0) = 0 :=
       s0_ fun k hk => by
        have hkj := (mem_erase.mp hk).1; have hki := (mem_erase.mp (mem_erase.mp hk).2).1
        simp [hki.symm, hkj, show k.1 ≠ 0 from fun h0 => hki (Fin.ext (h0.trans hi0.symm))]
      rw [hrest, add_zero]; simp [hij, hi0, htL, htR]
    · refine s0_ fun k _ => ?_
      by_cases hki : i = k
      · subst hki; simp [hij, hi0]
      · by_cases hk0 : k.1 = 0 <;> simp [hki, hi0, hk0]
 have hEE' : m6 d P c x z * k7 d P c x z = (a3 d P).mt x := by
  rw [b5]; dsimp only [k7, m6]; rw [e5]; congr 1; funext i j
  by_cases hij : i = j
  · subst hij; rw [s1_ i]; · simp [P.im x]
    · intro k _ hki; by_cases hk0 : k.1 = 0
      · have hi0 : i.1 ≠ 0 := fun hi0 => hki (Fin.ext (hk0.trans hi0.symm))
        simp [hki, Ne.symm hki, hk0, hi0]
      · simp [hki, Ne.symm hki, hk0]
    · intro hf; exact fEl (hf (mU _))
  · rw [if_neg hij]; by_cases hi0 : i.1 = 0
    · rw [← Finset.add_sum_erase _ _ (mU i),
       ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hij, mU j⟩)]
      have hrest : ∑ k ∈ (univ.erase i).erase j,
       (if i = k then P.mt x else if i.1 = 0 then f5 d c k x z else 0) *
       (if k = j then P.mt x else if k.1 = 0 then -f5 d c j x z else 0) = 0 :=
       s0_ fun k hk => by
        have hkj := (mem_erase.mp hk).1; have hki := (mem_erase.mp (mem_erase.mp hk).2).1
        simp [hki.symm, hkj, show k.1 ≠ 0 from fun h0 => hki (Fin.ext (h0.trans hi0.symm))]
      rw [hrest, add_zero]; simp [hij, hi0, htL, htR]
    · refine s0_ fun k _ => ?_
      by_cases hki : i = k
      · subst hki; simp [hij, hi0]
      · by_cases hk0 : k.1 = 0 <;> simp [hki, hi0, hk0]
 refine ⟨hRR, hRR', hEE, hEE', ?_⟩
 have hMR : (z • c8 d P x + c5 d P c x) * m8 d P x z =
  c4 fun i j => if i.1 = 0 then f5 d c j x z else if i = j then P.mt x else 0 := by
  change (z • c4 _ + c4 _) * c4 _ = _; rw [F9, A7, e5]; congr 1; funext i j
  by_cases hi0 : i.1 = 0
  · simp only [hi0, show ∀ k : Fin (d + 1), ¬ (0 : ℕ) = k.1 + 1 by omega, ↓reduceIte,
     smul_zero, zero_add, f5]
    exact sCg rfl fun k _ => by split_ifs <;> simp [hcR]
  · simp only [hi0, ↓reduceIte]
    have hterm : ∀ k : Fin (d + 1),
     z • (if i.1 = k.1 + 1 then -P.mt x else 0) + (if i = k then P.mt x else 0) =
      (if i = k then P.mt x else if i.1 = k.1 + 1 then (-z) • P.mt x else 0) := fun k => by
     by_cases hik : i = k
     · subst hik; simp
     · by_cases h1 : i.1 = k.1 + 1 <;> simp [hik, h1, neg_smul]
    simp_rw [hterm]; ext r s
    have he := congrFun (congrFun hRR' (fP (i, r))) (fP (j, s))
    rw [b5] at he; unfold l8 m8 at he; rw [e5] at he; simpa only [c4, pSa] using he
 rw [mA, hMR]; dsimp only [k7]; rw [e5]; congr 1; funext i j
 by_cases hi0 : i.1 = 0
 · by_cases hij : i = j
   · subst hij; rw [s1_ i]
     · simp only [hi0, ↓reduceIte, f5, b3, Nat.zero_le, Nat.sub_zero, mSu, mSm, hcL]
     · intro k _ hki
       simp [hki.symm, hki, show k.1 ≠ 0 from fun h0 => hki (Fin.ext (h0.trans hi0.symm))]
     · intro hf; exact fEl (hf (mU _))
   · have hj0 : j.1 ≠ 0 := fun h0 => hij (Fin.ext (hi0.trans h0.symm))
     rw [← Finset.add_sum_erase _ _ (mU i),
      ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hij, mU j⟩)]
     have hrest : ∑ k ∈ (univ.erase i).erase j,
      (if i = k then P.mt x else if i.1 = 0 then -f5 d c k x z else 0) *
      (if k.1 = 0 then f5 d c j x z else if k = j then P.mt x else 0) = 0 :=
      s0_ fun k hk => by
       have hkj := (mem_erase.mp hk).1; have hki := (mem_erase.mp (mem_erase.mp hk).2).1
       simp [hki.symm, hkj, show k.1 ≠ 0 from fun h0 => hki (Fin.ext (h0.trans hi0.symm))]
     rw [hrest, add_zero]; simp [hi0, hj0, hij, htL, htR]
 · rw [s1_ i]
   · by_cases hij : i = j
     · subst hij; simp [hi0, P.im x]
     · simp [hi0, hij]
   · intro k _ hki; simp [hki.symm, hi0]
   · intro hf; exact fEl (hf (mU _))
lemma f4 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) (c : Fin (d + 1) → C(X, Q_ n))
 (hcL : ∀ k x, P.mt x * c k x = c k x) (hcR : ∀ k x, c k x * P.mt x = c k x)
 (x : X) (z : ℂ) :
 let Q := (a3 d P).mt x
 (Q * k7 d P c x z = k7 d P c x z ∧ k7 d P c x z * Q = k7 d P c x z) ∧
 (Q * m6 d P c x z = m6 d P c x z ∧ m6 d P c x z * Q = m6 d P c x z) ∧
 (Q * m8 d P x z = m8 d P x z ∧ m8 d P x z * Q = m8 d P x z) ∧
 (Q * l8 d P x z = l8 d P x z ∧ l8 d P x z * Q = l8 d P x z) := by
 have htL : ∀ j, P.mt x * f5 d c j x z = f5 d c j x z := fun j => by
  unfold f5; rw [mul_sum]; exact sCg rfl fun k _ => by split_ifs <;> simp [hcL]
 have htR : ∀ j, f5 d c j x z * P.mt x = f5 d c j x z := fun j => by
  unfold f5; rw [sum_mul]; exact sCg rfl fun k _ => by split_ifs <;> simp [hcR]
 refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
  (rw [b5]; dsimp only [k7, m6, m8, l8]; rw [e5]; congr 1; funext i j)
 · rw [s1_ i]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x, htL])
   · intro k _ h; simp [h.symm]
   · intro h; exact fEl (h (mU _))
 · rw [s1_ j]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x, htR])
   · intro k _ h; simp [h]
   · intro h; exact fEl (h (mU _))
 · rw [s1_ i]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x, htL])
   · intro k _ h; simp [h.symm]
   · intro h; exact fEl (h (mU _))
 · rw [s1_ j]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x, htR])
   · intro k _ h; simp [h]
   · intro h; exact fEl (h (mU _))
 · rw [s1_ i]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x])
   · intro k _ h; simp [h.symm]
   · intro h; exact fEl (h (mU _))
 · rw [s1_ j]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x])
   · intro k _ h; simp [h]
   · intro h; exact fEl (h (mU _))
 · rw [s1_ i]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x])
   · intro k _ h; simp [h.symm]
   · intro h; exact fEl (h (mU _))
 · rw [s1_ j]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x])
   · intro k _ h; simp [h]
   · intro h; exact fEl (h (mU _))
lemma s7 {N : ℕ} {Q A B : Q_ N} (hQ : Q * Q = Q) (hAB : A * B = Q) (hBA : B * A = Q)
 (hAL : Q * A = A) (hAR : A * Q = A) (hBL : Q * B = B) (hBR : B * Q = B) :
 IsUnit (A + (1 - Q)) :=
 iUE.mpr ⟨B + (1 - Q),
  by simp only [add_mul, mul_add, hAB, mul_sub, sub_mul, mul_one, one_mul, hAR, hBL, hQ]; abel,
  by simp only [add_mul, mul_add, hBA, mul_sub, sub_mul, mul_one, one_mul, hAL, hBR, hQ]; abel⟩
lemma f0 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n)
 (c : Fin (d + 1) → C(X, Q_ n)) (h : c9 d P c) :
 d5 (a3 d P) (c8 d P) (c5 d P c) := by
 have haL : ∀ x, (a3 d P).mt x * c8 d P x = c8 d P x := fun x => by
  rw [b5]; try dsimp only [c8, c5, ContinuousMap.coe_mk]
  try dsimp only [S, ContinuousMap.coe_mk]
  rw [e5]; congr 1; funext i j
  rw [s1_ i]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x])
  · intro k _ hki; simp [hki.symm]
  · intro hf; exact fEl (hf (mU _))
 have haR : ∀ x, c8 d P x * (a3 d P).mt x = c8 d P x := fun x => by
  rw [b5]; try dsimp only [c8, c5, ContinuousMap.coe_mk]
  try dsimp only [S, ContinuousMap.coe_mk]
  rw [e5]; congr 1; funext i j
  rw [s1_ j]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x])
  · intro k _ hkj; simp [hkj]
  · intro hf; exact fEl (hf (mU _))
 have hbL : ∀ x, (a3 d P).mt x * c5 d P c x = c5 d P c x := fun x => by
  rw [b5]; try dsimp only [c8, c5, ContinuousMap.coe_mk]
  try dsimp only [S, ContinuousMap.coe_mk]
  rw [e5]; congr 1; funext i j
  rw [s1_ i]; · (simp only [↓reduceIte]; split_ifs <;> simp [h.cL, P.im x])
  · intro k _ hki; simp [hki.symm]
  · intro hf; exact fEl (hf (mU _))
 have hbR : ∀ x, c5 d P c x * (a3 d P).mt x = c5 d P c x := fun x => by
  rw [b5]; try dsimp only [c8, c5, ContinuousMap.coe_mk]
  try dsimp only [S, ContinuousMap.coe_mk]
  rw [e5]; congr 1; funext i j
  rw [s1_ j]; · (simp only [↓reduceIte]; split_ifs <;> simp [h.cR, P.im x])
  · intro k _ hkj; simp [hkj]
  · intro hf; exact fEl (hf (mU _))
 refine ⟨haL, haR, hbL, hbR, fun x u => ?_⟩
 obtain ⟨_, _, _, _, helim⟩ := r4 d P c h.cL h.cR x u.1
 obtain ⟨⟨_, hER⟩, _, ⟨hRL, _⟩, _⟩ := f4 d P c h.cL h.cR x u.1
 let Q : Q_ ((d + 1) * n) := (a3 d P).mt x; have hQ : Q * Q = Q := (a3 d P).im x
 let M : Q_ ((d + 1) * n) := u.1 • c8 d P x + c5 d P c x
 have hmulQ : ∀ A B : Q_ ((d + 1) * n),
  A * Q = A → Q * B = B → (A + (1 - Q)) * (B + (1 - Q)) = A * B + (1 - Q) := fun A B hA hB => by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
   mO, oM, hA, hB, hQ]; abel
 have hML : Q * M = M := by change Q * (_ + _) = _; rw [Matrix.mul_add, mSm, haL, hbL]
 have hMR : M * Q = M := by change (_ + _) * Q = _; rw [Matrix.add_mul, smM, haR, hbR]
 have hEMR : k7 d P c x u.1 * M * Q = k7 d P c x u.1 * M := by rw [mA, hMR]
 have hprod : (k7 d P c x u.1 + (1 - Q)) * (M + (1 - Q)) * (m8 d P x u.1 + (1 - Q)) =
  c4 (fun i j : Fin (d + 1) =>
   if i = j then (if i.1 = 0 then b3 d c x u.1 + (1 - P.mt x) else 1) else 0) := by
  have s1 := hmulQ _ _ hER hML; have s2 := hmulQ _ _ hEMR hRL
  rw [s1, s2, helim]; dsimp only [Q]; rw [b5, j8, D4, A7]
  congr 1; funext i j
  by_cases hij : i = j <;> [ (subst hij; by_cases hi0 : i.1 = 0 <;> simp [hi0]); simp [hij] ]
 have hDu : IsUnit (c4 fun i j : Fin (d + 1) =>
  if i = j then (if i.1 = 0 then b3 d c x u.1 + (1 - P.mt x) else 1) else 0) := by
  have hd0 := (iUd _).mp (h.unit x u)
  refine u3 _ (c4 fun i j : Fin (d + 1) =>
   if i = j then (if i.1 = 0 then (b3 d c x u.1 + (1 - P.mt x))⁻¹ else 1) else 0) ?_
  rw [e5, j8]; congr 1; funext i j; rw [s1_ i]
  · by_cases hij : i = j
    · subst hij; split_ifs <;> simp [mul_nonsing_inv _ hd0]
    · simp [hij]
  · intro k _ hki; simp [hki.symm]
  · intro hf; exact fEl (hf (mU _))
 rw [← hprod] at hDu; have hd := (iUd _).mp hDu; rw [det_mul, det_mul] at hd
 exact (iUd _).mpr (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hd))
def c2 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n)
 (c : Fin (d + 1) → C(X, Q_ n)) (h : c9 d P c) : K0 X :=
 (d9 (a3 d P) (c8 d P) (c5 d P c) (f0 d P c h)).k
lemma j6 {X : Type} [TS X] {N M : ℕ} (R : a1 X N) (Q : a1 X M) (e : Fin N ≃ Fin M)
 (hQe : ∀ x a b, Q.mt x (e a) (e b) = R.mt x a b) :
 let u : C(X, M_ N M) := ⟨fun x a b => Q.mt x (e a) b, cMt fun a b => (cAA (e a) b).comp Q.mt.2⟩
 let v : C(X, M_ M N) := ⟨fun x a b => Q.mt x a (e b), cMt fun a b => (cAA a (e b)).comp Q.mt.2⟩
 (∀ x, u x * v x = R.mt x) ∧ (∀ x, v x * u x = Q.mt x) ∧
 (∀ x, R.mt x * u x = u x) ∧ (∀ x, u x * Q.mt x = u x) ∧
 (∀ x, Q.mt x * v x = v x) ∧ (∀ x, v x * R.mt x = v x) ∧
 (∀ (x : X) (A : Q_ M) (B : Q_ N),
  (∀ a b, A (e a) (e b) = B a b) → Q.mt x * A = A → A * Q.mt x = A →
  A = v x * B * u x) := by
 intro u v
 have hvu : ∀ x, v x * u x = Q.mt x := fun x => by
  ext a b; rw [mAp, ← e.symm.sum_comp]
  refine (sCg rfl fun k _ => ?_).trans (by simpa [mAp] using congrFun (congrFun (Q.im x) a) b)
  change Q.mt x a (e (e.symm k)) * Q.mt x (e (e.symm k)) b = _; simp
 have huv : ∀ x, u x * v x = R.mt x := fun x => by
  ext a b; change (Q.mt x * Q.mt x) (e a) (e b) = R.mt x a b; rw [Q.im x, hQe]
 have huR : ∀ x, u x * Q.mt x = u x := fun x => by
  ext a b; change (Q.mt x * Q.mt x) (e a) b = Q.mt x (e a) b; rw [Q.im x]
 have huL : ∀ x, R.mt x * u x = u x := fun x => by rw [← huv, mA, hvu, huR]
 have hvL : ∀ x, Q.mt x * v x = v x := fun x => by
  ext a b; change (Q.mt x * Q.mt x) a (e b) = Q.mt x a (e b); rw [Q.im x]
 have hvR : ∀ x, v x * R.mt x = v x := fun x => by rw [← huv, ← mA, hvu, hvL]
 refine ⟨huv, hvu, huL, huR, hvL, hvR, fun x A B hAB hAL hAR => ?_⟩
 ext a b; have hQAQ : (Q.mt x * A * Q.mt x) a b = A a b := by rw [hAL, hAR]
 rw [← hQAQ]; symm; simp only [mAp, ← e.symm.sum_comp]
 refine sCg rfl fun k₂ _ => congrArg₂ (· * ·) (sCg rfl fun k₁ _ => ?_) ?_
 · change Q.mt x a (e (e.symm k₁)) * B (e.symm k₁) (e.symm k₂) = _
   rw [← hAB, e.apply_symm_apply, e.apply_symm_apply]
 · change Q.mt x (e (e.symm k₂)) b = Q.mt x k₂ b; rw [e.apply_symm_apply]
def m4 (d n : ℕ) : Fin ((d + 2) * n) ≃ Fin ((d + 1) * n + n) := fP.symm.trans
  (((Equiv.prodCongr (fS (m := d + 1) (n := 1)).symm (Equiv.refl _)).trans
   (Equiv.sumProdDistrib _ _ _)).trans
   ((Equiv.sumCongr fP (Equiv.uniqueProd (Fin n) (Fin 1))).trans fS))
def r9 (d n : ℕ) : Fin ((d + 2) * n) ≃ Fin (n + (d + 1) * n) :=
 let fs : Fin (d + 2) ≃ Fin 1 ⊕ Fin (d + 1) :=
  { toFun := Fin.cases (Sum.inl 0) Sum.inr
    invFun := Sum.elim (fun _ => 0) Fin.succ
    left_inv := fun i => Fin.cases rfl (fun _ => rfl) i
    right_inv := fun s => by
     cases s with
     | inl a => have : a = 0 := Fin.ext (by omega); subst this; rfl
     | inr b => rfl }
 fP.symm.trans
  (((Equiv.prodCongr fs (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)).trans
   ((Equiv.sumCongr (Equiv.uniqueProd (Fin n) (Fin 1)) fP).trans fS))
lemma n0 {X : Type} [TS X] {n : ℕ} (d : ℕ) (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) :
 a4 (a3 d P)
  ⟨fun q => c4 fun i j : Fin (d + 1) =>
    if i = j then (if i.1 = 0 then f q else P.mt q.1) else 0,
    f1 fun i j => by
     by_cases hij : i = j
     · subst hij; by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceIte]
       · exact f.2
       · exact P.mt.2.comp c1_
     · simp only [hij, ↓reduceIte]; exact cK⟩ := by
 refine ⟨fun x s => ?_, fun x s => ?_, fun x s => ?_⟩
 · rw [b5]; try dsimp only [c8, c5, ContinuousMap.coe_mk]
   try dsimp only [S, ContinuousMap.coe_mk]
   rw [e5]; congr 1; funext i j
   rw [s1_ i]; · (simp only [↓reduceIte]; split_ifs <;> simp [hf.left, P.im x])
   · intro k _ hki; simp [hki.symm]
   · intro h0; exact fEl (h0 (mU _))
 · rw [b5]; try dsimp only [c8, c5, ContinuousMap.coe_mk]
   try dsimp only [S, ContinuousMap.coe_mk]
   rw [e5]; congr 1; funext i j
   rw [s1_ j]; · (simp only [↓reduceIte]; split_ifs <;> simp [hf.right, P.im x])
   · intro k _ hkj; simp [hkj]
   · intro h0; exact fEl (h0 (mU _))
 · have hd0 := (iUd _).mp (hf.unit x s)
   have heq : (c4 fun i j : Fin (d + 1) =>
    if i = j then (if i.1 = 0 then f (x, s) else P.mt x) else 0) +
    (1 - (a3 d P).mt x) =
    c4 fun i j : Fin (d + 1) =>
     if i = j then (if i.1 = 0 then f (x, s) + (1 - P.mt x) else 1) else 0 := by
    rw [b5, j8, D4, A7]; congr 1; funext i j
    by_cases hij : i = j <;> [ (subst hij; by_cases hi0 : i.1 = 0 <;> simp [hi0]); simp [hij] ]
   change IsUnit (c4 _ + (1 - (a3 d P).mt x)); rw [heq]
   refine u3 _ (c4 fun i j : Fin (d + 1) =>
    if i = j then (if i.1 = 0 then (f (x, s) + (1 - P.mt x))⁻¹ else 1) else 0) ?_
   rw [e5, j8]; congr 1; funext i j; rw [s1_ i]
   · by_cases hij : i = j
     · subst hij; split_ifs <;> simp [mul_nonsing_inv _ hd0]
     · simp [hij]
   · intro k _ hki; simp [hki.symm]
   · intro h0; exact fEl (h0 (mU _))
lemma v6 {X : Type} [TS X] [CS X] {n : ℕ} :
 ∀ (d : ℕ) (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f), (b4 (a3 d P) _ (n0 d P f hf)).k =
   (b4 P f hf).k + (d : K0 (X × S2)) * K0.mp ⟨fst, c1_⟩ P.k
 | 0, P, f, hf => by
   simp only [Nat.cast_zero, zero_mul, add_zero]
   let e : Fin (1 * n) ≃ Fin n := fP.symm.trans (Equiv.uniqueProd (Fin n) (Fin 1))
   obtain ⟨huv, hvu, huL, huR, hvL, hvR, hconj⟩ := j6 (a3 0 P) P e
    fun x a b => by
     obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
     fin_cases i; fin_cases j; simp [b5, c4, e]
   exact (i3 (a3 0 P) _ (n0 0 P f hf) P f hf _ _ _ _
    huv hvu huL huR hvL hvR huv hvu huL huR hvL hvR fun x s =>
     hconj x (f (x, s)) _ (fun a b => by
      obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, t⟩, rfl⟩ := pSj b
      fin_cases i; fin_cases j; simp [c4, e]) (hf.left x s) (hf.right x s)).ke
 | d + 1, P, f, hf => by
   let e := m4 d n; let Q := (a3 d P).ds P
   obtain ⟨huv, hvu, huL, huR, hvL, hvR, hconj⟩ := j6 (a3 (d + 1) P) Q e
    fun x a b => by
     obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
     obtain ⟨i₁ | i₂, rfl⟩ := (fS (m := d + 1) (n := 1)).surjective i <;>
      obtain ⟨j₁ | j₂, rfl⟩ := (fS (m := d + 1) (n := 1)).surjective j <;>
      (try (fin_cases i₂; fin_cases j₂)) <;>
      (simp only [Q, a1.ds, a0, b5, c4, e, m4,
       ContinuousMap.coe_mk, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
       Equiv.refl_apply, Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right,
       Equiv.sumCongr_apply, map_inl, map_inr, Equiv.uniqueProd_apply,
       rAp, bAp, sSa,
       pSa, fB1,
       fB2, fB3, fB4,
       zAp, fS.apply_eq_iff_eq, Sum.inl.injEq,
       reduceCtorEq, ↓reduceIte])
   have hstep : (b4 (a3 (d + 1) P) _ (n0 (d + 1) P f hf)).k = (b4 (a3 d P) _ (n0 d P f hf)).k +
    (b4 P ⟨fun q => P.mt q.1, P.mt.2.comp c1_⟩ (g6 P)).k := by
    rw [← p7]
    exact (i3 (a3 (d + 1) P) _ _ Q _ _ _ _ _ _
     huv hvu huL huR hvL hvR huv hvu huL huR hvL hvR fun x s =>
      hconj x _ _ (fun a b => by
       obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, t⟩, rfl⟩ := pSj b
       obtain ⟨i₁ | i₂, rfl⟩ := (fS (m := d + 1) (n := 1)).surjective i <;>
        obtain ⟨j₁ | j₂, rfl⟩ := (fS (m := d + 1) (n := 1)).surjective j <;>
        (try fin_cases i₂) <;> (try fin_cases j₂) <;>
        (have hc0 : ∀ k : Fin (d + 1), Fin.castAdd 1 k = 0 ↔ k = 0 := fun k =>
         ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by subst h; rfl⟩
         have hn0 : Fin.natAdd (d + 1) (0 : Fin 1) ≠ 0 :=
          Fin.ne_of_val_ne (by simp [Fin.val_natAdd])
         have hcn : ∀ k : Fin (d + 1), Fin.castAdd 1 k ≠ Fin.natAdd (d + 1) 0 ∧
          Fin.natAdd (d + 1) (0 : Fin 1) ≠ Fin.castAdd 1 k := fun k =>
          ⟨Fin.ne_of_val_ne (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega),
            Fin.ne_of_val_ne (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)⟩
         have hbk : ∀ {k : ℕ} (F : Fin k → Fin k → Q_ n) p q,
          c4 F (fP p) (fP q) = F p.1 q.1 p.2 q.2 :=
          fun _ _ _ => by simp [c4]
         dsimp only [e, m4, a0]
         simp
         repeat rw [hbk]
         try dsimp only
         try rw [if_neg hn0]
         try (by_cases hij : i₁ = j₁
              · subst hij; by_cases hi0 : i₁ = 0 <;> simp [hi0, hc0]
              · simp [hij, Fin.castAdd_inj])
         try simp [hcn]))
       (by have hL := (n0 d P f hf).left x s
           dsimp only [ContinuousMap.coe_mk] at hL; dsimp only [Q, a1.ds, ContinuousMap.coe_mk]
           rw [a5, hL, P.im x]; simp)
       (by have hR := (n0 d P f hf).right x s
           dsimp only [ContinuousMap.coe_mk] at hR; dsimp only [Q, a1.ds, ContinuousMap.coe_mk]
           rw [a5, hR, P.im x]; simp)).ke
   rw [hstep, v6 d P f hf, t9, Nat.cast_succ]; ring
lemma A5 {X : Type} [TS X] [CS X] {n : ℕ} (d : ℕ) (P : a1 X n) (c : Fin (d + 1) → C(X, Q_ n))
 (h : c9 d P c) :
 (b4 P ⟨fun q => b3 d c q.1 q.2.1, by unfold b3; fun_prop⟩
  h.toCornerLoop).k =
  K0.mp ⟨fst, c1_⟩ P.k - K0.mp ⟨fst, c1_⟩ (c2 d P c h) * K0.mp ⟨snd, c2_⟩ xS2 := by
 have hp := f0 d P c h; have hlin := B5 (a3 d P) (c8 d P) (c5 d P c) hp
 have hcE : Continuous (fun r : (uI × X) × S1 => k7 d P c r.1.2 ((r.1.1.1 : ℂ) * r.2.1)) :=
  f1 fun i j => by
   by_cases hij : i = j
   · simp only [hij, ↓reduceIte]; exact P.mt.2.comp (c2_.comp c1_)
   · by_cases hi0 : i.1 = 0
     · simp only [hij, hi0, ↓reduceIte, f5]
       refine Continuous.neg (continuous_finsetSum _ fun k _ => ?_)
       by_cases hjk : j.1 ≤ k.1 <;> simp only [hjk, ↓reduceIte]
       · exact (by fun_prop : Continuous fun r : (uI × X) × S1 =>
          ((r.1.1.1 : ℂ) * r.2.1) ^ (k.1 - j.1)).smul ((c k).2.comp (by fun_prop))
       · exact cK
     · simp only [hij, hi0, ↓reduceIte]; exact cK
 have hcR : Continuous (fun r : (uI × X) × S1 => m8 d P r.1.2 ((r.1.1.1 : ℂ) * r.2.1)) :=
  f1 fun i j => by
   by_cases hji : j.1 ≤ i.1 <;> simp only [hji, ↓reduceIte]
   · exact (by fun_prop : Continuous fun r : (uI × X) × S1 =>
      ((r.1.1.1 : ℂ) * r.2.1) ^ (i.1 - j.1)).smul (P.mt.2.comp (by fun_prop))
   · exact cK
 let F : C((uI × X) × S1, Q_ ((d + 1) * n)) :=
  ⟨fun r => k7 d P c r.1.2 ((r.1.1.1 : ℂ) * r.2.1) *
     (r.2.1 • c8 d P r.1.2 + c5 d P c r.1.2) *
     m8 d P r.1.2 ((r.1.1.1 : ℂ) * r.2.1),
    (hcE.mul (((by fun_prop : Continuous fun r : (uI × X) × S1 => r.2.1).smul
     ((c8 d P).2.comp (by fun_prop))).add ((c5 d P c).2.comp (by fun_prop)))).mul hcR⟩
 have hF : a4 ((a3 d P).pb ⟨snd, c2_⟩) F := by
  refine ⟨fun ⟨t, x⟩ u => ?_, fun ⟨t, x⟩ u => ?_, fun ⟨t, x⟩ u => ?_⟩
  · obtain ⟨⟨hEL, _⟩, _, _, _⟩ := f4 d P c h.cL h.cR x ((t.1 : ℂ) * u.1)
    have hFE : F ((t, x), u) = k7 d P c x ((t.1 : ℂ) * u.1) *
     (u.1 • c8 d P x + c5 d P c x) * m8 d P x ((t.1 : ℂ) * u.1) := rfl
    change (a3 d P).mt x * F ((t, x), u) = F ((t, x), u); rw [hFE, ← mA, ← mA, hEL]
  · obtain ⟨_, _, ⟨_, hRRq⟩, _⟩ := f4 d P c h.cL h.cR x ((t.1 : ℂ) * u.1)
    have hFE : F ((t, x), u) = k7 d P c x ((t.1 : ℂ) * u.1) *
     (u.1 • c8 d P x + c5 d P c x) * m8 d P x ((t.1 : ℂ) * u.1) := rfl
    change F ((t, x), u) * (a3 d P).mt x = F ((t, x), u); rw [hFE, mA, hRRq]
  · let z := (t.1 : ℂ) * u.1
    let Q := (a3 d P).mt x; have hQ : Q * Q = Q := (a3 d P).im x
    obtain ⟨hRR, hRR', hEE, hEE', _⟩ := r4 d P c h.cL h.cR x z
    obtain ⟨⟨hEL, hER⟩, ⟨hEiL, hEiR⟩, ⟨hRL, hRRq⟩, ⟨hRiL, hRiR⟩⟩ := f4 d P c h.cL h.cR x z
    have hML := hp.toCornerLoop.left x u
    have hMR : (u.1 • c8 d P x + c5 d P c x) * Q = u.1 • c8 d P x + c5 d P c x :=
     hp.toCornerLoop.right x u
    have hEMR : k7 d P c x z * (u.1 • c8 d P x + c5 d P c x) * Q =
     k7 d P c x z * (u.1 • c8 d P x + c5 d P c x) := by
     rw [mA, hMR]
    have hE : F ((t, x), u) + (1 - Q) =
     (k7 d P c x z + (1 - Q)) * ((u.1 • c8 d P x + c5 d P c x) + (1 - Q)) *
      (m8 d P x z + (1 - Q)) := by
     change k7 d P c x z * (u.1 • c8 d P x + c5 d P c x) * m8 d P x z + (1 - Q) = _
     have hmulQ : ∀ A B : Q_ ((d + 1) * n),
      A * Q = A → Q * B = B → (A + (1 - Q)) * (B + (1 - Q)) = A * B + (1 - Q) :=
      fun A B hA hB => by
       simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
        mO, oM, hA, hB, hQ]; abel
     rw [hmulQ (k7 d P c x z) (u.1 • c8 d P x + c5 d P c x) hER hML, hmulQ _ _ hEMR hRL]
    change IsUnit (F ((t, x), u) + (1 - Q)); rw [hE]
    exact ((s7 hQ hEE hEE' hEL hER hEiL hEiR).mul (hp.unit x u)).mul
     (s7 hQ hRR hRR' hRL hRRq hRiL hRiR)
 have hhom := p5 (a3 d P) F hF; let s1One : S1 := ⟨1, by simp⟩
 have ht0 : (b4 (a3 d P) ⟨fun q => F ((0, q.1), q.2), by fun_prop⟩
  ⟨fun x u => hF.left (0, x) u, fun x u => hF.right (0, x) u, fun x u => hF.unit (0, x) u⟩).k =
  (b4 (a3 d P) ⟨fun q => q.2.1 • c8 d P q.1 + c5 d P c q.1, by fun_prop⟩
   hp.toCornerLoop).k := by
  symm
  let z0map : C(X, (uI × X) × S1) :=
   ⟨fun x => ((0, x), s1One), ((cK.prodMk continuous_id).prodMk cK)⟩
  have hcR0 : Continuous fun x : X => m8 d P x 0 := by
   have : (fun x : X => m8 d P x 0) = (fun r : (uI × X) × S1 =>
    m8 d P r.1.2 ((r.1.1.1 : ℂ) * r.2.1)) ∘ z0map := by funext x; simp [z0map]
   rw [this]; exact hcR.comp z0map.2
  have hcRi0 : Continuous fun x : X => l8 d P x 0 :=
   f1 fun i j => by
    by_cases h1 : i = j <;> simp only [h1, ↓reduceIte]
    · exact P.mt.2
    · by_cases h2 : i.1 = j.1 + 1 <;> simp only [h2, ↓reduceIte, neg_zero, zero_smul] <;>
       exact cK
  have hcE0 : Continuous fun x : X => k7 d P c x 0 := by
   have : (fun x : X => k7 d P c x 0) = (fun r : (uI × X) × S1 =>
    k7 d P c r.1.2 ((r.1.1.1 : ℂ) * r.2.1)) ∘ z0map := by funext x; simp [z0map]
   rw [this]; exact hcE.comp z0map.2
  have hcEi0 : Continuous fun x : X => m6 d P c x 0 :=
   f1 fun i j => by
    by_cases h1 : i = j <;> simp only [h1, ↓reduceIte]
    · exact P.mt.2
    · by_cases h2 : i.1 = 0 <;> simp only [h2, ↓reduceIte]
      · unfold f5; refine continuous_finsetSum _ fun k _ => ?_
        by_cases hjk : j.1 ≤ k.1 <;> simp only [hjk, ↓reduceIte]
        · exact (cK : Continuous fun _ : X => ((0 : ℂ) ^ (k.1 - j.1))).smul (c k).2
        · exact cK
      · exact cK
  exact (i3 (a3 d P) _ hp.toCornerLoop (a3 d P) _ _
   ⟨fun x => m8 d P x 0, hcR0⟩ ⟨fun x => m6 d P c x 0, hcEi0⟩
   ⟨fun x => l8 d P x 0, hcRi0⟩ ⟨fun x => k7 d P c x 0, hcE0⟩
   (fun x => (r4 d P c h.cL h.cR x 0).1)
   (fun x => (r4 d P c h.cL h.cR x 0).2.1)
   (fun x => (f4 d P c h.cL h.cR x 0).2.2.1.1)
   (fun x => (f4 d P c h.cL h.cR x 0).2.2.1.2)
   (fun x => (f4 d P c h.cL h.cR x 0).2.2.2.1)
   (fun x => (f4 d P c h.cL h.cR x 0).2.2.2.2)
   (fun x => (r4 d P c h.cL h.cR x 0).2.2.2.1)
   (fun x => (r4 d P c h.cL h.cR x 0).2.2.1)
   (fun x => (f4 d P c h.cL h.cR x 0).2.1.1)
   (fun x => (f4 d P c h.cL h.cR x 0).2.1.2)
   (fun x => (f4 d P c h.cL h.cR x 0).1.1)
   (fun x => (f4 d P c h.cL h.cR x 0).1.2)
   (fun x u => by change F ((0, x), u) = _; simp [F])).ke
 have ht1 : (b4 (a3 d P) ⟨fun q => F ((1, q.1), q.2), by fun_prop⟩
  ⟨fun x u => hF.left (1, x) u, fun x u => hF.right (1, x) u, fun x u => hF.unit (1, x) u⟩).k =
  (b4 P _ h.toCornerLoop).k + (d : K0 (X × S2)) * K0.mp ⟨fst, c1_⟩ P.k := by
  rw [← v6 d P _ h.toCornerLoop]
  exact congrArg a1.k (i6 (a3 d P) _ _ fun ⟨x, u⟩ => by
   change k7 d P c x (((1 : ℝ) : ℂ) * u.1) * _ * m8 d P x (((1 : ℝ) : ℂ) * u.1) = _
   simpa using (r4 d P c h.cL h.cR x u.1).2.2.2.2)
 rw [ht0, ht1, hlin, G4, RingHom.map_mul, map_natCast, Nat.cast_succ] at hhom; unfold c2
 let dP := (d : K0 (X × S2)) * K0.mp ⟨fst, c1_⟩ P.k
 calc (b4 P _ h.toCornerLoop).k = ((b4 P _ h.toCornerLoop).k + dP) - dP := by abel
  _ = _ := by rw [← hhom]; dsimp only [dP]; ring
def l6 {X : Type} [TS X] {n : ℕ} (d : ℕ) (c : Fin (d + 1) → C(X, Q_ n)) :
 Fin (d + 2) → C(X, Q_ n) :=
 fun k => if hk : k.1 < d + 1 then c ⟨k.1, hk⟩ else ⟨fun _ => 0, cK⟩
lemma F3 {X : Type} [TS X] {n : ℕ} (d : ℕ) (c : Fin (d + 1) → C(X, Q_ n)) (x : X) (z : ℂ) :
 b3 (d + 1) (l6 d c) x z = b3 d c x z := by
 simp only [b3, Fin.sum_univ_castSucc, l6, Fin.val_castSucc, Fin.is_lt,
  ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false]
 change _ + _ • (0 : Q_ n) = _; simp
lemma F1 {X : Type} [TS X] [CS X] {n : ℕ} (d : ℕ)
 (P : a1 X n) (c : Fin (d + 1) → C(X, Q_ n)) (h : c9 d P c)
 (hpad : c9 (d + 1) P (l6 d c)) :
 c2 (d + 1) P (l6 d c) hpad = c2 d P c h := by
 let A_t : C(uI × X, Q_ ((d + 2) * n)) :=
  ⟨fun r => c4 fun i j : Fin (d + 2) =>
    if i.1 = j.1 + 1 then
     (if i.1 = d + 1 then (r.1.1 : ℂ) • (-P.mt r.2) else -P.mt r.2) else 0,
    f1 fun i j => by
     by_cases h1 : i.1 = j.1 + 1
     · by_cases h2 : j.1 + 1 = d + 1 <;> simp only [h1, h2, ↓reduceIte] <;> fun_prop
     · simp only [h1, ↓reduceIte]; exact cK⟩
 let B_t : C(uI × X, _) := (c5 (d + 1) P (l6 d c)).comp ⟨snd, c2_⟩; have hp0 := f0 d P c h
 have hp1 := f0 (d + 1) P (l6 d c) hpad
 have hpen : d5 ((a3 (d + 1) P).pb ⟨snd, c2_⟩) A_t B_t := by
  refine ⟨fun ⟨t, x⟩ => ?_, fun ⟨t, x⟩ => ?_, fun ⟨_, x⟩ => hp1.bL x, fun ⟨_, x⟩ => hp1.bR x,
   fun ⟨t, x⟩ u => i7 fun v hv => ?_⟩
  · show (a3 (d + 1) P).mt x * A_t (t, x) = A_t (t, x); dsimp only [A_t, ContinuousMap.coe_mk]
    rw [b5, e5]; congr 1; funext i j; rw [s1_ i]
    · simp only [↓reduceIte]; split_ifs <;> simp [P.im x]
    · intro k _ hki; simp [hki.symm]
    · intro hf; exact fEl (hf (mU _))
  · show A_t (t, x) * (a3 (d + 1) P).mt x = A_t (t, x); dsimp only [A_t, ContinuousMap.coe_mk]
    rw [b5, e5]; congr 1; funext i j; rw [s1_ j]
    · simp only [↓reduceIte]; split_ifs <;> simp [P.im x]
    · intro k _ hkj; simp [hkj]
    · intro hf; exact fEl (hf (mU _))
  · let M := u.1 • A_t (t, x) + B_t (t, x) + (1 - (a3 (d + 1) P).mt x)
    change M.mulVec v = 0 at hv
    let vTop : Fin ((d + 1) * n) → ℂ := fun a => v (fP (Fin.castSucc (fP.symm a).1, (fP.symm a).2))
    have hTop : (c1 (a3 d P) (c8 d P) (c5 d P c) x u.1).mulVec vTop = 0 := by
     ext a; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; have hi := congrFun hv (fP (Fin.castSucc i, r))
     simp only [mulVec, dotProduct, Pi.zero_apply, ← fP.sum_comp, sPT] at hi ⊢
     have hsum_hi : (∑ j : Fin (d + 2), ∑ s : Fin n, M (fP (i.castSucc, r)) (fP (j, s)) *
       v (fP (j, s))) = 0 := hi
     rw [Fin.sum_univ_castSucc] at hsum_hi
     have hlast : ∑ s : Fin n, M (fP (Fin.castSucc i, r)) (fP (Fin.last (d + 1), s)) *
       v (fP (Fin.last (d + 1), s)) = 0 :=
      s0_ fun s _ => by
       have hM0 : M (fP (Fin.castSucc i, r))
        (fP (Fin.last (d + 1), s)) = 0 := by
        have h3 : l6 d c (Fin.last (d + 1)) x r s = 0 := by simp [l6]
        dsimp only [M, A_t, B_t, c5]; rw [b5, j8]; simp only [aAp, sAp, smA, c4]
        by_cases hi0 : i.castSucc = 0 <;>
         simp [c4, hi0, h3, Fin.castSucc_ne_last i, show ¬ i.1 = d + 1 + 1 by omega]
       rw [hM0, zero_mul]
     rw [hlast, add_zero] at hsum_hi; rw [← hsum_hi]
     refine sCg rfl fun j _ => sCg rfl fun s _ => ?_
     congr 1
     · dsimp only [M, A_t, B_t, c5, c8, c1, l6]
       rw [b5, b5, j8, j8]; have hjl : j.1 ≤ d := Nat.lt_succ_iff.mp j.is_lt
       have hci : i.castSucc = 0 ↔ i = 0 :=
        ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by subst h; rfl⟩
       simp [c4, Fin.val_castSucc, Fin.castSucc_inj, hci, hjl, show i.1 ≠ d + 1 by omega]
     · dsimp only [vTop]; rw [pSa]
    have hd0 := (iUd _).mp (hp0.unit x u)
    have hvTop0 : vTop = 0 := by
     have h0 := congrArg (c1 (a3 d P) (c8 d P) (c5 d P c) x u.1)⁻¹.mulVec hTop
     have hinvL : (c1 (a3 d P) (c8 d P) (c5 d P c) x u.1)⁻¹ *
       c1 (a3 d P) (c8 d P) (c5 d P c) x u.1 = 1 := nonsing_inv_mul _ hd0
     rwa [mulVec_zero, mulVec_mulVec, hinvL, one_mulVec] at h0
    have hv_lt : ∀ (j : Fin (d + 1)) (s : Fin n),
     v (fP (Fin.castSucc j, s)) = 0 := fun j s => by
     have h0 := congrFun hvTop0 (fP (j, s)); dsimp only [vTop, Pi.zero_apply] at h0; rwa [pSa] at h0
    ext a; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; refine Fin.lastCases ?_ (fun j => hv_lt j r) i
    have hi := congrFun hv (fP (Fin.last (d + 1), r))
    simp only [mulVec, dotProduct, Pi.zero_apply, ← fP.sum_comp,
     sPT, Fin.sum_univ_castSucc, hv_lt, mul_zero, sum_const_zero,
     zero_add] at hi
    have hdiag : ∀ s : Fin n, M (fP (Fin.last (d + 1), r)) (fP (Fin.last (d + 1), s)) =
      if r = s then 1 else 0 := fun s => by
     dsimp only [M, A_t, B_t, c5]; rw [b5, j8]; simp [c4, oAp]
    simpa [hdiag] using hi
 have hhom := o5 (a3 (d + 1) P) A_t B_t hpen
 have hA1c : (⟨fun x => A_t (1, x), by fun_prop⟩ : C(X, _)) = c8 (d + 1) P := by
  apply ContinuousMap.ext; intro x; dsimp only [A_t, c8, ContinuousMap.coe_mk]
  congr 1; funext i j; by_cases h1 : i.1 = j.1 + 1 <;> (try split_ifs) <;> simp
 have hB1c : (⟨fun x => B_t (1, x), by fun_prop⟩ : C(X, _)) = c5 (d + 1) P (l6 d c) := by
  apply ContinuousMap.ext; intro x; rfl
 have h1eq : d9 (a3 (d + 1) P) ⟨fun x => A_t (1, x), by fun_prop⟩
  ⟨fun x => B_t (1, x), by fun_prop⟩
  ⟨fun x => hpen.aL (1, x), fun x => hpen.aR (1, x), fun x => hpen.bL (1, x),
    fun x => hpen.bR (1, x), fun x u => hpen.unit (1, x) u⟩ =
  d9 (a3 (d + 1) P) (c8 (d + 1) P) (c5 (d + 1) P (l6 d c)) hp1 := by
  have hcongr : ∀ (A₁ A₂ B₁ B₂ : C(X, Q_ ((d + 2) * n))) (h₁ : d5 (a3 (d + 1) P) A₁ B₁)
   (h₂ : d5 (a3 (d + 1) P) A₂ B₂),
   A₁ = A₂ → B₁ = B₂ →
   d9 (a3 (d + 1) P) A₁ B₁ h₁ = d9 (a3 (d + 1) P) A₂ B₂ h₂ := by
   rintro A₁ _ B₁ _ h₁ h₂ rfl rfl; rfl
  exact hcongr _ _ _ _ _ _ hA1c hB1c
 rw [h1eq] at hhom; unfold c2; rw [← hhom]; let e := m4 d n; let Q := (a3 d P).ds P
 obtain ⟨huv, hvu, _, _, hvL, hvR, hconj⟩ := j6 (a3 (d + 1) P) Q e
  fun x a b => by
   obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   obtain ⟨i₁ | i₂, rfl⟩ := (fS (m := d + 1) (n := 1)).surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := (fS (m := d + 1) (n := 1)).surjective j <;>
    (try (fin_cases i₂; fin_cases j₂)) <;>
    simp only [Q, a1.ds, a0, b5, c4, e, m4,
     ContinuousMap.coe_mk, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
     Equiv.refl_apply, Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right,
     Equiv.sumCongr_apply, map_inl, map_inr, Equiv.uniqueProd_apply,
     rAp, bAp, sSa,
     pSa, fB1, fB2,
     fB3, fB4, zAp,
     fS.apply_eq_iff_eq, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
 have hP0 : d5 P ⟨fun _ => 0, cK⟩ P.mt :=
  ⟨fun _ => mul_zero _, fun _ => zero_mul _, P.im, P.im, fun x _ => by simp⟩
 have hAd_pen : d5 Q
  ⟨fun x => a0 (c8 d P x) 0 0 0, a8 (c8 d P).2 cK cK cK⟩
  ⟨fun x => a0 (c5 d P c x) 0 0 (P.mt x), a8 (c5 d P c).2 cK cK P.mt.2⟩ :=
  ⟨fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, hp0.aL],
    fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, hp0.aR],
    fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, hp0.bL, P.im x],
    fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, hp0.bR, P.im x],
    fun x s => by
     have hd0 := (iUd _).mp (hp0.unit x s)
     refine u3 _ (a0 ((c1 (a3 d P) (c8 d P) (c5 d P c) x s.1)⁻¹) 0 0 1) ?_
     have heq : s.1 • a0 (c8 d P x) 0 0 (0 : Q_ n) + a0 (c5 d P c x) 0 0 (P.mt x) + (1 - Q.mt x) =
      a0 (c1 (a3 d P) (c8 d P) (c5 d P c) x s.1) 0 0 1 := by
      ext a b; obtain ⟨a | a, rfl⟩ := sSj a <;>
       obtain ⟨b | b, rfl⟩ := sSj b <;>
       (simp [Q, a1.ds, a0, c1, oAp, Fin.ext_iff]; try omega)
     change (s.1 • a0 _ 0 0 _ + a0 _ 0 0 _ + (1 - Q.mt x)) * _ = 1; rw [heq, a5]
     have hinv0 : c1 (a3 d P) (c8 d P) (c5 d P c) x s.1 *
      (c1 (a3 d P) (c8 d P) (c5 d P c) x s.1)⁻¹ = 1 := mul_nonsing_inv _ hd0
     rw [hinv0]; simp only [mul_one]
     ext a b; obtain ⟨a | a, rfl⟩ := sSj a <;>
      obtain ⟨b | b, rfl⟩ := sSj b <;> (simp [a0, oAp, Fin.ext_iff]; try omega)⟩
 rw [h8 (a3 (d + 1) P) _ _ _ Q _ _ hAd_pen _ _ _ _ huv hvu hvL huv hvu hvR
  (fun x => hconj x _ _ (fun a b => by
   obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   obtain ⟨i₁ | i₂, rfl⟩ := (fS (m := d + 1) (n := 1)).surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := (fS (m := d + 1) (n := 1)).surjective j <;>
    (try fin_cases i₂) <;> (try fin_cases j₂) <;>
    simp [A_t, c8, a0, c4, e, m4, Fin.val_castAdd, Fin.val_natAdd,
     show ∀ k : Fin (d + 1), k.1 ≠ d + 1 ∧ ¬ k.1 = d + 1 + 1 by omega])
   (hAd_pen.aL x) (hAd_pen.aR x))
  (fun x => hconj x _ _ (fun a b => by
   obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   obtain ⟨i₁ | i₂, rfl⟩ := (fS (m := d + 1) (n := 1)).surjective i <;>
    obtain ⟨j₁ | j₂, rfl⟩ := (fS (m := d + 1) (n := 1)).surjective j <;>
    (try fin_cases i₂) <;> (try fin_cases j₂) <;>
    (have hc0 : ∀ k : Fin (d + 1), Fin.castAdd 1 k = 0 ↔ k = 0 := fun k =>
     ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by subst h; rfl⟩
     have hn0 : Fin.natAdd (d + 1) (0 : Fin 1) ≠ 0 := Fin.ne_of_val_ne (by simp [Fin.val_natAdd])
     have hcn : ∀ k : Fin (d + 1), Fin.castAdd 1 k ≠ Fin.natAdd (d + 1) 0 ∧
      Fin.natAdd (d + 1) (0 : Fin 1) ≠ Fin.castAdd 1 k := fun k =>
      ⟨Fin.ne_of_val_ne (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega),
        Fin.ne_of_val_ne (by simp [Fin.val_castAdd, Fin.val_natAdd]; omega)⟩
     have hle : ∀ k : Fin (d + 1), k.1 ≤ d := fun k => Nat.lt_succ_iff.mp k.is_lt
     have hbk : ∀ {k : ℕ} (F : Fin k → Fin k → Q_ n) p q, c4 F (fP p) (fP q) = F p.1 q.1 p.2 q.2 :=
      fun _ _ _ => by simp [c4]
     dsimp only [B_t, c5, l6, a0, e, m4]
     simp; repeat rw [hbk]; dsimp only
     have hnd : ¬ (Fin.natAdd (d + 1) (0 : Fin 1)).1 ≤ d := by rw [Fin.val_natAdd]; omega
     repeat first
      | rw [if_neg hn0] | rw [if_neg (hcn _).1] | rw [if_neg (hcn _).2] | rw [if_pos rfl]
      | rw [dif_pos (show (Fin.castAdd 1 j₁).1 ≤ d from Nat.lt_succ_iff.mp j₁.2)]
      | rw [dif_neg hnd]
     try (by_cases hci : i₁ = 0
          · subst hci
            repeat first
             | rw [if_pos rfl] | rw [dif_neg hnd]
             | rw [if_pos (rfl : Fin.castAdd 1 (0 : Fin (d + 1)) = 0)]
             | rw [dif_pos (show (Fin.castAdd 1 j₁).1 ≤ d from Nat.lt_succ_iff.mp j₁.2)]
            rfl
          · rw [if_neg (mt (hc0 i₁).mp hci)]; try rw [if_neg hci]
            try rw [if_neg (hcn i₁).1]
            try (by_cases hcj : i₁ = j₁
                 · rw [if_pos hcj, if_pos (congrArg (Fin.castAdd 1) hcj)]
                 · rw [if_neg hcj, if_neg (mt Fin.castAdd_inj.mp hcj)]))
     try split_ifs
     all_goals try rfl))
   (hAd_pen.bL x) (hAd_pen.bR x))]
 exact (t7 (a3 d P) _ _ hp0 P ⟨fun _ => 0, cK⟩ P.mt hP0 hAd_pen).trans (by rw [C6, add_zero])
def k1 {X : Type} [TS X] {n : ℕ} (d : ℕ) (c : Fin (d + 1) → C(X, Q_ n)) :
 Fin (d + 2) → C(X, Q_ n) :=
 fun k => if hk : k.1 = 0 then ⟨fun _ => 0, cK⟩ else c ⟨k.1 - 1, by omega⟩
lemma D5 {X : Type} [TS X] {n : ℕ} (d : ℕ) (c : Fin (d + 1) → C(X, Q_ n)) (x : X) (z : ℂ) :
 b3 (d + 1) (k1 d c) x z = z • b3 d c x z := by
 simp only [b3, Fin.sum_univ_succ, k1, Fin.val_zero, ↓reduceDIte,
  Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel, Fin.eta,
  pow_succ']
 simp only [ContinuousMap.coe_mk, smul_zero, zero_add, smul_add, Finset.smul_sum, smul_smul]
lemma E3 {X : Type} [TS X] [CS X] {n : ℕ} (d : ℕ)
 (P : a1 X n) (c : Fin (d + 1) → C(X, Q_ n)) (h : c9 d P c)
 (hsh : c9 (d + 1) P (k1 d c)) :
 c2 (d + 1) P (k1 d c) hsh = c2 d P c h + P.k := by
 have hp0 := f0 d P c h; have hp1 := f0 (d + 1) P (k1 d c) hsh
 let σ : Fin (d + 2) ≃ Fin (d + 2) := Equiv.swap 0 1
 let S : C(X, Q_ ((d + 2) * n)) :=
  ⟨fun x => c4 fun i j => if σ i = j then P.mt x else 0,
    f1 fun i j => by
     by_cases hij : σ i = j <;> simp only [hij, ↓reduceIte]
     · fun_prop
     · exact cK⟩
 have hSS : ∀ x, S x * S x = (a3 (d + 1) P).mt x := fun x => by
  rw [b5]; try dsimp only [c8, c5, ContinuousMap.coe_mk]
  try dsimp only [S, ContinuousMap.coe_mk]
  rw [e5]; congr 1; funext i j
  rw [s1_ (σ i)]
  · have hss : σ (σ i) = i := Equiv.swap_apply_self 0 1 i
    by_cases hij : i = j
    · subst hij; simp [hss, P.im x]
    · simp [hss, hij]
  · intro k _ hk; simp [hk.symm]
  · intro hf; exact fEl (hf (mU _))
 have hSL : ∀ x, (a3 (d + 1) P).mt x * S x = S x := fun x => by
  rw [b5]; try dsimp only [c8, c5, ContinuousMap.coe_mk]
  try dsimp only [S, ContinuousMap.coe_mk]
  rw [e5]; congr 1; funext i j
  rw [s1_ i]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x])
  · intro k _ hki; simp [hki.symm]
  · intro hf; exact fEl (hf (mU _))
 have hSR : ∀ x, S x * (a3 (d + 1) P).mt x = S x := fun x => by
  rw [b5]; try dsimp only [c8, c5, ContinuousMap.coe_mk]
  try dsimp only [S, ContinuousMap.coe_mk]
  rw [e5]; congr 1; funext i j
  rw [s1_ j]; · (simp only [↓reduceIte]; split_ifs <;> simp [P.im x])
  · intro k _ hkj; simp [hkj]
  · intro hf; exact fEl (hf (mU _))
 let A' : C(X, Q_ ((d + 2) * n)) :=
  ⟨fun x => c4 fun i j : Fin (d + 2) =>
    if (i.1 = 0 ∧ j.1 = 0) ∨ (2 ≤ i.1 ∧ i.1 = j.1 + 1) then -P.mt x else 0,
    f1 fun i j => by
     by_cases hij : (i.1 = 0 ∧ j.1 = 0) ∨ (2 ≤ i.1 ∧ i.1 = j.1 + 1) <;>
      simp only [hij, ↓reduceIte]
     · exact P.mt.2.neg
     · exact cK⟩
 let B_t : C(uI × X, Q_ ((d + 2) * n)) :=
  ⟨fun r => c4 fun i j : Fin (d + 2) =>
    if i.1 = 0 then (if j.1 = 1 then (r.1.1 : ℂ) • P.mt r.2 else 0)
    else if i.1 = 1 then (if hj : j.1 = 0 then 0 else c ⟨j.1 - 1, by omega⟩ r.2)
    else if i = j then P.mt r.2 else 0,
    f1 fun i j => by
     by_cases hi0 : i.1 = 0
     · by_cases hj1 : j.1 = 1 <;> simp only [hi0, hj1, ↓reduceIte] <;> fun_prop
     · by_cases hi1 : i.1 = 1
       · by_cases hj0 : j.1 = 0 <;> simp only [hi1, hj0, ↓reduceIte, ↓reduceDIte]
         · exact cK
         · exact (c ⟨j.1 - 1, by omega⟩).2.comp c2_
       · by_cases hij : i = j
         · subst hij; simp only [hi0, hi1, ↓reduceIte]; exact P.mt.2.comp c2_
         · simp only [hi0, hi1, hij, ↓reduceIte]; exact cK⟩
 have hv1 : (1 : Fin (d + 2)).1 = 1 := rfl
 have hSA : ∀ x, A' x = S x * c8 (d + 1) P x * (a3 (d + 1) P).mt x := fun x => by
  rw [mA, hp1.aR]; dsimp only [A', S, c8, ContinuousMap.coe_mk]; rw [e5]; congr 1; funext i j
  rw [s1_ (σ i)]
  · simp only [↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; simp [σ, P.im x]
    · by_cases hi1 : i = 1
      · subst hi1; simp [σ]
      · have hs : σ i = i := Equiv.swap_apply_of_ne_of_ne hi0 hi1
        have h0v : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
        have h1v : i.1 ≠ 1 := fun h => hi1 (Fin.ext h); have hge : 2 ≤ i.1 := by omega
        rw [hs]; by_cases h1 : i.1 = j.1 + 1
        · have hj1 : 1 ≤ j.1 := by omega
          simp [h1, hj1, P.im x]
        · simp [h1, hi0]
  · intro k _ hk; simp [hk.symm]
  · intro hf; exact fEl (hf (mU _))
 have hSB : ∀ x, B_t (1, x) = S x * c5 (d + 1) P (k1 d c) x *
  (a3 (d + 1) P).mt x := fun x => by
  rw [mA, hp1.bR]; dsimp only [B_t, S, c5, ContinuousMap.coe_mk]; rw [e5]; congr 1; funext i j
  rw [s1_ (σ i)]
  · simp only [↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; rw [show σ 0 = 1 by simp [σ]]
      by_cases hj1 : j = 1
      · subst hj1; simp [P.im x]
      · simp [Ne.symm hj1, show j.1 ≠ 1 from fun he => hj1 (Fin.ext he)]
    · by_cases hi1 : i = 1
      · subst hi1; rw [show σ 1 = 0 by simp [σ]]
        by_cases hj0 : j.1 = 0 <;> simp [k1, hj0, h.cL]
      · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        have h0v : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
        have h1v : i.1 ≠ 1 := fun h => hi1 (Fin.ext h); by_cases hij : i = j
        · subst hij; simp [h0v, h1v, P.im x]
        · simp [h0v, h1v, hij]
  · intro k _ hk; simp [hk.symm]
  · intro hf; exact fEl (hf (mU _))
 have hpen : d5 ((a3 (d + 1) P).pb ⟨snd, c2_⟩)
  (A'.comp ⟨snd, c2_⟩) B_t := by
  refine ⟨fun ⟨_, x⟩ => by
   show (a3 (d + 1) P).mt x * A' x = A' x
   rw [hSA, ← mA, ← mA, hSL],
   fun ⟨_, x⟩ => by
    show A' x * (a3 (d + 1) P).mt x = A' x
    rw [hSA, mA, (a3 (d + 1) P).im x],
   fun ⟨t, x⟩ => ?_, fun ⟨t, x⟩ => ?_,
   fun ⟨t, x⟩ u => i7 fun v hv => ?_⟩
  · show (a3 (d + 1) P).mt x * B_t (t, x) = B_t (t, x); dsimp only [B_t, ContinuousMap.coe_mk]
    rw [b5, e5]; congr 1; funext i j; rw [s1_ i]
    · simp only [↓reduceIte]; split_ifs <;> simp [P.im x, h.cL]
    · intro k _ hki; simp [hki.symm]
    · intro hf; exact fEl (hf (mU _))
  · show B_t (t, x) * (a3 (d + 1) P).mt x = B_t (t, x); dsimp only [B_t, ContinuousMap.coe_mk]
    rw [b5, e5]; congr 1; funext i j; rw [s1_ j]
    · simp only [↓reduceIte]; split_ifs <;> simp [P.im x, h.cR]
    · intro k _ hkj; simp [hkj]
    · intro hf; exact fEl (hf (mU _))
  · let M := u.1 • A' x + B_t (t, x) + (1 - (a3 (d + 1) P).mt x)
    change M.mulVec v = 0 at hv
    let vBot : Fin ((d + 1) * n) → ℂ := fun a => v (fP (Fin.succ (fP.symm a).1, (fP.symm a).2))
    have hBot : (c1 (a3 d P) (c8 d P) (c5 d P c) x u.1).mulVec vBot = 0 := by
     ext a; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; have hi := congrFun hv (fP (Fin.succ i, r))
     simp only [mulVec, dotProduct, Pi.zero_apply, ← fP.sum_comp, sPT] at hi ⊢
     have hsum_hi : (∑ j : Fin (d + 2), ∑ s : Fin n, M (fP (i.succ, r)) (fP (j, s)) *
       v (fP (j, s))) = 0 := hi
     rw [Fin.sum_univ_succ] at hsum_hi
     have hfirst : ∑ s : Fin n, M (fP (Fin.succ i, r)) (fP (0, s)) *
       v (fP (0, s)) = 0 :=
      s0_ fun s _ => by
       have hM0 : M (fP (Fin.succ i, r)) (fP (0, s)) = 0 := by
        dsimp only [M, A', B_t, c8, c5]; rw [b5, j8]; by_cases hi0 : i = 0
        · subst hi0; simp [c4]
        · have h0v : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          simp [c4, h0v]
       rw [hM0, zero_mul]
     rw [hfirst, zero_add] at hsum_hi; rw [← hsum_hi]
     refine sCg rfl fun j _ => sCg rfl fun s _ => ?_
     congr 1
     · dsimp only [M, A', B_t, c8, c5, c1]
       rw [b5, b5, j8, j8]; have h1 : (1 ≤ i.1 ∧ i.1 = j.1 + 1) ↔ i.1 = j.1 + 1 := by omega
       have h2 : (2 ≤ i.1 + 1 ∧ i.1 = j.1 + 1) ↔ i.1 = j.1 + 1 := by omega
       have h3 : (i.1 + 1 = 1) ↔ i = 0 :=
        ⟨fun h => Fin.ext (show i.1 = 0 by omega), fun h => by subst h; rfl⟩
       by_cases hq : i.1 = j.1 + 1
       · have hi0 : i ≠ 0 := fun h => by subst h; simp at hq
         have hij : i ≠ j := fun h => by subst h; omega
         simp [c4, hq, hi0, hij]
       · by_cases hi0 : i = 0
         · subst hi0
           have h1s : (1 : Fin (d + 2)) = j.succ ↔ (0 : Fin (d + 1)) = j :=
            ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega),
              fun h => by subst h; rfl⟩
           simp [c4, h1s]
         · simp [c4, hq, hi0]
     · dsimp only [vBot]; rw [pSa]
    have hd0 := (iUd _).mp (hp0.unit x u)
    have hvBot0 : vBot = 0 := by
     have h0 := congrArg (c1 (a3 d P) (c8 d P) (c5 d P c) x u.1)⁻¹.mulVec hBot
     have hinvL : (c1 (a3 d P) (c8 d P) (c5 d P c) x u.1)⁻¹ *
       c1 (a3 d P) (c8 d P) (c5 d P c) x u.1 = 1 := nonsing_inv_mul _ hd0
     rwa [mulVec_zero, mulVec_mulVec, hinvL, one_mulVec] at h0
    have hv_gt : ∀ (j : Fin (d + 1)) (s : Fin n),
     v (fP (Fin.succ j, s)) = 0 := fun j s => by
     have h0 := congrFun hvBot0 (fP (j, s)); dsimp only [vBot, Pi.zero_apply] at h0; rwa [pSa] at h0
    have hv0 : (fun s => v (fP (0, s))) = 0 := by
     let w : Fin n → ℂ := fun s => v (fP (0, s))
     have hw : (u.1 • (-P.mt x) + (1 - P.mt x)).mulVec w = 0 := by
      ext r; have hi := congrFun hv (fP (0, r))
      simp only [mulVec, dotProduct, Pi.zero_apply, ← fP.sum_comp,
       sPT, Fin.sum_univ_succ, hv_gt, mul_zero, sum_const_zero,
       add_zero] at hi
      change (∑ s, (u.1 • -P.mt x + (1 - P.mt x)) r s * w s) = 0
      rw [← hi]; refine sCg rfl fun s _ => congrArg₂ (· * ·) ?_ rfl
      dsimp only [M, A', B_t]; rw [b5, j8]; simp [c4, oAp]
     have hinv : (star u.1 • (-P.mt x) + (1 - P.mt x)) *
      (u.1 • (-P.mt x) + (1 - P.mt x)) = 1 := by
      have hsu : star u.1 * u.1 = 1 := by
       rw [mul_comm, rSt, mul_conj, u.2, ofReal_one]
      have h1 : (star u.1 • -P.mt x) * (u.1 • -P.mt x) = P.mt x := by
       rw [smul_neg, smul_neg, neg_mul, mul_neg, neg_neg, smM, mSm,
        P.im x, smul_smul, hsu, one_smul]
      have h2 : (star u.1 • -P.mt x) * (1 - P.mt x) = 0 := by
       rw [smul_neg, neg_mul, smM, mul_sub, mul_one, P.im x, sub_self, smul_zero, neg_zero]
      have h3 : (1 - P.mt x) * (u.1 • -P.mt x) = 0 := by
       rw [smul_neg, mul_neg, mSm, sub_mul, one_mul, P.im x, sub_self, smul_zero, neg_zero]
      have h4 : (1 - P.mt x) * (1 - P.mt x) = 1 - P.mt x := by
       rw [mul_sub, mul_one, sub_mul, one_mul, P.im x, sub_self, sub_zero]
      rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, add_zero, zero_add, add_sub_cancel]
     have h0 := congrArg (star u.1 • (-P.mt x) + (1 - P.mt x)).mulVec hw
     rwa [mulVec_zero, mulVec_mulVec, hinv, one_mulVec] at h0
    ext a; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; exact Fin.cases (congrFun hv0 r) (fun j => hv_gt j r) i
 have hswap : c2 (d + 1) P (k1 d c) hsh =
  (d9 (a3 (d + 1) P) A' ⟨fun x => B_t (1, x), by fun_prop⟩
   ⟨fun x => hpen.aL (1, x), fun x => hpen.aR (1, x), fun x => hpen.bL (1, x),
     fun x => hpen.bR (1, x), fun x u => hpen.unit (1, x) u⟩).k :=
  h8 (a3 (d + 1) P) _ _ hp1 (a3 (d + 1) P) _ _ _
   (a3 (d + 1) P).mt S (a3 (d + 1) P).mt S
   (a3 (d + 1) P).im (a3 (d + 1) P).im (a3 (d + 1) P).im
   hSS hSS hSR hSA hSB
 have hhomS := (o5 (a3 (d + 1) P) (A'.comp ⟨snd, c2_⟩) B_t hpen).symm
 rw [hswap]; refine hhomS.trans ?_
 let e := r9 d n; let Q := P.ds (a3 d P)
 obtain ⟨huv, hvu, _, _, hvL, hvR, hconj⟩ := j6 (a3 (d + 1) P) Q e
  fun x a b => by
   obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b; rw [b5]
   refine Fin.cases ?_ (fun _ => ?_) i <;> refine Fin.cases ?_ (fun _ => ?_) j <;>
    (dsimp only [Q, a1.ds, e, r9, ContinuousMap.coe_mk]
     try rw [b5]
     simp [a0, c4, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm])
 have hmP : d5 P ⟨fun x => -P.mt x, by fun_prop⟩ ⟨fun _ => 0, cK⟩ :=
  ⟨fun x => by change P.mt x * (-P.mt x) = -P.mt x; rw [mul_neg, P.im x],
    fun x => by change (-P.mt x) * P.mt x = -P.mt x; rw [neg_mul, P.im x],
    fun _ => mul_zero _, fun _ => zero_mul _,
    fun x s => u3 _ (star s.1 • (-P.mt x) + (1 - P.mt x)) (by
     change (s.1 • (-P.mt x) + 0 + (1 - P.mt x)) * _ = 1
     have h1 : (s.1 • -P.mt x) * (star s.1 • -P.mt x) = P.mt x := by
      rw [smul_neg, smul_neg, neg_mul, mul_neg, neg_neg, smM, mSm,
       P.im x, smul_smul, h9 s, one_smul]
     have h2 : (s.1 • -P.mt x) * (1 - P.mt x) = 0 := by
      rw [smul_neg, neg_mul, smM, mul_sub, mul_one, P.im x, sub_self, smul_zero, neg_zero]
     have h3 : (1 - P.mt x) * (star s.1 • -P.mt x) = 0 := by
      rw [smul_neg, mul_neg, mSm, sub_mul, one_mul, P.im x, sub_self, smul_zero, neg_zero]
     have h4 : (1 - P.mt x) * (1 - P.mt x) = 1 - P.mt x := by
      rw [mul_sub, mul_one, sub_mul, one_mul, P.im x, sub_self, sub_zero]
     rw [add_zero, add_mul, mul_add, mul_add, h1, h2, h3, h4, add_zero, zero_add, add_sub_cancel])⟩
 have hAd_pen : d5 Q
  ⟨fun x => a0 (-P.mt x) 0 0 (c8 d P x), a8 P.mt.2.neg cK cK (c8 d P).2⟩
  ⟨fun x => a0 0 0 0 (c5 d P c x), a8 cK cK cK (c5 d P c).2⟩ :=
  ⟨fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, P.im x, hp0.aL],
    fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, P.im x, hp0.aR],
    fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, hp0.bL],
    fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, hp0.bR],
    fun x s => by
     have hdm := (iUd _).mp (hmP.unit x s); have hd0 := (iUd _).mp (hp0.unit x s)
     refine u3 _
      (a0 ((c1 P ⟨fun y => -P.mt y, by fun_prop⟩
       ⟨fun _ => 0, cK⟩ x s.1)⁻¹) 0 0
       ((c1 (a3 d P) (c8 d P) (c5 d P c) x s.1)⁻¹)) ?_
     have heq : s.1 • a0 (-P.mt x) 0 0 (c8 d P x) + a0 (0 : Q_ n) 0 0 (c5 d P c x) + (1 - Q.mt x) =
      a0 (c1 P ⟨fun y => -P.mt y, by fun_prop⟩ ⟨fun _ => 0, cK⟩ x s.1)
       0 0 (c1 (a3 d P) (c8 d P) (c5 d P c) x s.1) := by
      ext a b; obtain ⟨a | a, rfl⟩ := sSj a <;>
       obtain ⟨b | b, rfl⟩ := sSj b <;>
       (simp [Q, a1.ds, a0, c1, oAp, Fin.ext_iff]; try omega)
     change (s.1 • a0 _ 0 0 _ + a0 _ 0 0 _ + (1 - Q.mt x)) * _ = 1
     have him : c1 P ⟨fun x => -P.mt x, by fun_prop⟩ ⟨fun _ => 0, cK⟩ x s.1 *
      (c1 P ⟨fun x => -P.mt x, by fun_prop⟩ ⟨fun _ => 0, cK⟩ x s.1)⁻¹ = 1 :=
      mul_nonsing_inv _ hdm
     have hi0 : c1 (a3 d P) (c8 d P) (c5 d P c) x s.1 *
      (c1 (a3 d P) (c8 d P) (c5 d P c) x s.1)⁻¹ = 1 :=
      mul_nonsing_inv _ hd0
     rw [heq, a5, him, hi0]; simp only [mZ, zM, add_zero]
     ext a b; obtain ⟨a | a, rfl⟩ := sSj a <;>
      obtain ⟨b | b, rfl⟩ := sSj b <;> (simp [a0, oAp, Fin.ext_iff]; try omega)⟩
 rw [h8 (a3 (d + 1) P) _ _ _ Q _ _ hAd_pen _ _ _ _ huv hvu hvL huv hvu hvR
  (fun x => hconj x _ _ (fun a b => by
   obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   refine Fin.cases ?_ (fun i₁ => ?_) i <;> refine Fin.cases ?_ (fun j₁ => ?_) j <;>
    (have hbk : ∀ {k : ℕ} (F : Fin k → Fin k → Q_ n) p q, c4 F (fP p) (fP q) = F p.1 q.1 p.2 q.2 :=
     fun _ _ _ => by simp [c4]
     dsimp only [A', c8, a0, e, r9]
     simp
     repeat rw [hbk]
     try dsimp only
     try (rw [if_pos (Or.inl ⟨rfl, rfl⟩)]; rfl)
     try (rw [if_neg (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                         · first | exact Fin.succ_ne_zero _ h1 | exact Fin.succ_ne_zero _ h2
                         · simp only [Fin.val_zero, Fin.val_succ] at h1 h2; omega)]; rfl)
     try (have hiff : (i₁.succ = 0 ∧ j₁.succ = 0 ∨
           2 ≤ i₁.succ.1 ∧ i₁.succ.1 = j₁.succ.1 + 1) ↔ i₁.1 = j₁.1 + 1 := by
           simp only [Fin.succ_ne_zero, false_and, false_or, Fin.val_succ]; omega
          by_cases hq : i₁.1 = j₁.1 + 1
          · rw [if_pos hq, if_pos (hiff.mpr hq)]
          · rw [if_neg hq, if_neg (mt hiff.mp hq)])))
   (hAd_pen.aL x) (hAd_pen.aR x))
  (fun x => hconj x _ _ (fun a b => by
   obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   refine Fin.cases ?_ (fun i₁ => ?_) i <;> refine Fin.cases ?_ (fun j₁ => ?_) j <;>
    simp [B_t, c5, a0, c4, e, r9, Fin.val_succ])
   (hAd_pen.bL x) (hAd_pen.bR x))]
 refine (t7 P ⟨fun x => -P.mt x, by fun_prop⟩ ⟨fun _ => 0, cK⟩ hmP
  (a3 d P) (c8 d P) (c5 d P c) hp0 hAd_pen).trans ?_
 rw [B6 P hmP, add_comm]; rfl
lemma v8 {X : Type} [TS X] [CS X] {n : ℕ} (d : ℕ) (P : a1 X n) (c : Fin (d + 1) → C(uI × X, Q_ n))
 (h : c9 d (P.pb ⟨snd, c2_⟩) c) :
 c2 d P (fun k => ⟨fun x => c k (0, x), by fun_prop⟩)
  ⟨fun k x => h.cL k (0, x), fun k x => h.cR k (0, x), fun x u => h.unit (0, x) u⟩ =
 c2 d P (fun k => ⟨fun x => c k (1, x), by fun_prop⟩)
  ⟨fun k x => h.cL k (1, x), fun k x => h.cR k (1, x), fun x u => h.unit (1, x) u⟩ :=
 o5 (a3 d P)
  (c8 d (P.pb ⟨snd, c2_⟩))
  (c5 d (P.pb ⟨snd, c2_⟩) c)
  (f0 d (P.pb ⟨snd, c2_⟩) c h)
lemma E5 {X : Type} [TS X] {m n : ℕ} (d : ℕ)
 (P₁ : a1 X m) (c₁ : Fin (d + 1) → C(X, Q_ m)) (h₁ : c9 d P₁ c₁)
 (P₂ : a1 X n) (c₂ : Fin (d + 1) → C(X, Q_ n)) (h₂ : c9 d P₂ c₂)
 (h12 : c9 d (P₁.ds P₂) (fun k =>
  ⟨fun x => a0 (c₁ k x) 0 0 (c₂ k x), a8 (c₁ k).2 cK cK (c₂ k).2⟩)) :
 c2 d (P₁.ds P₂) _ h12 = c2 d P₁ c₁ h₁ + c2 d P₂ c₂ h₂ := by
 let e : Fin ((d + 1) * (m + n)) ≃ Fin ((d + 1) * m + (d + 1) * n) := fP.symm.trans
   (((Equiv.prodCongr (Equiv.refl _) fS.symm).trans
    (Equiv.prodSumDistrib _ _ _)).trans
    ((Equiv.sumCongr fP fP).trans fS))
 let Q := (a3 d P₁).ds (a3 d P₂)
 obtain ⟨huv, hvu, _, _, hvL, hvR, hconj⟩ := j6 (a3 d (P₁.ds P₂)) Q e
  fun x a b => by
   obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   obtain ⟨r | r, rfl⟩ := sSj r <;>
    obtain ⟨s | s, rfl⟩ := sSj s <;>
    (by_cases hij : i = j <;> simp [Q, a1.ds, a0, b5, c4, e, hij])
 have hp1 := f0 d P₁ c₁ h₁; have hp2 := f0 d P₂ c₂ h₂
 have hpen : d5 Q
  ⟨fun x => a0 (c8 d P₁ x) 0 0 (c8 d P₂ x), a8 (c8 d P₁).2 cK cK (c8 d P₂).2⟩
  ⟨fun x => a0 (c5 d P₁ c₁ x) 0 0 (c5 d P₂ c₂ x), a8 (c5 d P₁ c₁).2 cK cK (c5 d P₂ c₂).2⟩ :=
  ⟨fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, hp1.aL, hp2.aL],
    fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, hp1.aR, hp2.aR],
    fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, hp1.bL, hp2.bL],
    fun x => by change a0 _ 0 0 _ * a0 _ 0 0 _ = _; simp [a5, hp1.bR, hp2.bR],
    fun x s => by
     have hd1 := (iUd _).mp (hp1.unit x s); have hd2 := (iUd _).mp (hp2.unit x s)
     refine u3 _ (a0 ((c1 (a3 d P₁) (c8 d P₁) (c5 d P₁ c₁) x s.1)⁻¹) 0 0
      ((c1 (a3 d P₂) (c8 d P₂) (c5 d P₂ c₂) x s.1)⁻¹)) ?_
     have heq : s.1 • a0 (c8 d P₁ x) 0 0 (c8 d P₂ x) +
      a0 (c5 d P₁ c₁ x) 0 0 (c5 d P₂ c₂ x) + (1 - Q.mt x) =
      a0 (c1 (a3 d P₁) (c8 d P₁) (c5 d P₁ c₁) x s.1) 0 0
       (c1 (a3 d P₂) (c8 d P₂) (c5 d P₂ c₂) x s.1) := by
      ext a b; obtain ⟨a | a, rfl⟩ := sSj a <;>
       obtain ⟨b | b, rfl⟩ := sSj b <;>
       (simp [Q, a1.ds, a0, c1, oAp, Fin.ext_iff]; try omega)
     change (s.1 • a0 _ 0 0 _ + a0 _ 0 0 _ + (1 - Q.mt x)) * _ = 1; rw [heq, a5]
     have hi1 : c1 (a3 d P₁) (c8 d P₁) (c5 d P₁ c₁) x s.1 *
      (c1 (a3 d P₁) (c8 d P₁) (c5 d P₁ c₁) x s.1)⁻¹ = 1 := mul_nonsing_inv _ hd1
     have hi2 : c1 (a3 d P₂) (c8 d P₂) (c5 d P₂ c₂) x s.1 *
      (c1 (a3 d P₂) (c8 d P₂) (c5 d P₂ c₂) x s.1)⁻¹ = 1 := mul_nonsing_inv _ hd2
     rw [hi1, hi2]; simp only [mZ, zM, add_zero]
     ext a b; obtain ⟨a | a, rfl⟩ := sSj a <;>
      obtain ⟨b | b, rfl⟩ := sSj b <;> (simp [a0, oAp, Fin.ext_iff]; try omega)⟩
 unfold c2
 rw [h8 (a3 d (P₁.ds P₂)) _ _ _ Q _ _ hpen _ _ _ _ huv hvu hvL huv hvu hvR
  (fun x => hconj x _ _ (fun a b => by
   obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   obtain ⟨r | r, rfl⟩ := sSj r <;>
    obtain ⟨s | s, rfl⟩ := sSj s <;>
    (by_cases h1 : i.1 = j.1 + 1 <;> simp [c8, a1.ds, a0, c4, e, h1]))
   (hpen.aL x) (hpen.aR x))
  (fun x => hconj x _ _ (fun a b => by
   obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   obtain ⟨r | r, rfl⟩ := sSj r <;>
    obtain ⟨s | s, rfl⟩ := sSj s <;>
    (by_cases h0 : i = 0
     · subst h0; simp [c5, a1.ds, a0, c4, e]
     · have h0v : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
       by_cases hij : i = j
       · subst hij; simp [c5, a1.ds, a0, c4, e, h0]
       · simp [c5, a1.ds, a0, c4, e, h0, hij]))
   (hpen.bL x) (hpen.bR x))]
 exact t7 (a3 d P₁) _ _ hp1 (a3 d P₂) _ _ hp2 hpen
lemma y6 {X : Type} [TS X] {m n : ℕ} (d : ℕ)
 (P : a1 X m) (c : Fin (d + 1) → C(X, Q_ m)) (h : c9 d P c)
 (Q : a1 X n) (c' : Fin (d + 1) → C(X, Q_ n)) (h' : c9 d Q c')
 (u₁ u₂ : C(X, M_ m n)) (v₁ v₂ : C(X, M_ n m))
 (huv₁ : ∀ x, u₁ x * v₁ x = P.mt x) (hvu₁ : ∀ x, v₁ x * u₁ x = Q.mt x)
 (hv₁L : ∀ x, Q.mt x * v₁ x = v₁ x) (hv₁R : ∀ x, v₁ x * P.mt x = v₁ x)
 (huv₂ : ∀ x, u₂ x * v₂ x = P.mt x) (hvu₂ : ∀ x, v₂ x * u₂ x = Q.mt x)
 (hv₂R : ∀ x, v₂ x * P.mt x = v₂ x)
 (hc : ∀ k x, c' k x = v₂ x * c k x * u₁ x) :
 c2 d P c h = c2 d Q c' h' := by
 have hv₂L : ∀ x, Q.mt x * v₂ x = v₂ x := fun x => by
  rw [← hvu₂ x, mA, huv₂ x, hv₂R x]
 let fU₂ : X → Fin (d + 1) → Fin (d + 1) → M_ m n := fun x i j =>
  if i = j then (if i.1 = 0 then u₂ x else u₁ x) else 0
 let fV₂ : X → Fin (d + 1) → Fin (d + 1) → M_ n m := fun x i j =>
  if i = j then (if i.1 = 0 then v₂ x else v₁ x) else 0
 let fU₁ : X → Fin (d + 1) → Fin (d + 1) → M_ m n := fun x i j => if i = j then u₁ x else 0
 let fV₁ : X → Fin (d + 1) → Fin (d + 1) → M_ n m := fun x i j => if i = j then v₁ x else 0
 let blkR : ∀ {p q : ℕ}, (Fin (d + 1) → Fin (d + 1) → M_ p q) →
  M_ ((d + 1) * p) ((d + 1) * q) := fun B a b =>
  B (fP.symm a).1 (fP.symm b).1 (fP.symm a).2 (fP.symm b).2
 have hcRect : ∀ {p q : ℕ} (F : X → Fin (d + 1) → Fin (d + 1) → M_ p q),
  (∀ i j, Continuous fun x => F x i j) → Continuous (fun x => blkR (F x)) := fun F hF =>
  cMt fun a b => (cAA (fP.symm a).2 (fP.symm b).2).comp (hF (fP.symm a).1 (fP.symm b).1)
 have hblkR_mul : ∀ (p q t : ℕ) (F : Fin (d + 1) → Fin (d + 1) → M_ p q)
  (G : Fin (d + 1) → Fin (d + 1) → M_ q t),
  blkR F * blkR G = blkR (fun i j => ∑ k, F i k * G k j) := fun _ q _ F G => by
  ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
  have hl : (blkR F * blkR G) (fP (i, r)) (fP (j, s)) =
   ∑ k : Fin (d + 1), ∑ l : Fin q, F i k r l * G k j l s := by
   rw [mAp, ← fP.sum_comp, sPT]; simp only [blkR, pSa]
  have hr : blkR (fun i' j' => ∑ k, F i' k * G k j') (fP (i, r))
   (fP (j, s)) = ∑ k : Fin (d + 1), ∑ l : Fin q, F i k r l * G k j l s := by
   simp only [blkR, pSa, suA, mAp]
  exact hl.trans hr.symm
 have hblkR_eq : ∀ {p : ℕ} (F : Fin (d + 1) → Fin (d + 1) → Q_ p), c4 F = blkR F := fun _ => rfl
 let U₁ : C(X, M_ ((d + 1) * m) ((d + 1) * n)) :=
  ⟨fun x => blkR (fU₁ x), hcRect fU₁ fun i j => by
    dsimp only [fU₁]; by_cases h : i = j <;> simp only [h, ↓reduceIte]
    · exact u₁.2
    · exact cK⟩
 let V₁ : C(X, M_ ((d + 1) * n) ((d + 1) * m)) :=
  ⟨fun x => blkR (fV₁ x), hcRect fV₁ fun i j => by
    dsimp only [fV₁]; by_cases h : i = j <;> simp only [h, ↓reduceIte]
    · exact v₁.2
    · exact cK⟩
 let U₂ : C(X, M_ ((d + 1) * m) ((d + 1) * n)) :=
  ⟨fun x => blkR (fU₂ x), hcRect fU₂ fun i j => by
    dsimp only [fU₂]; by_cases hij : i = j <;> simp only [hij, ↓reduceIte]
    · subst hij; by_cases h0 : i.1 = 0
      · rw [show (fun x => if i.1 = 0 then u₂ x else u₁ x) = u₂ from funext fun _ => if_pos h0]
        exact u₂.2
      · rw [show (fun x => if i.1 = 0 then u₂ x else u₁ x) = u₁ from funext fun _ => if_neg h0]
        exact u₁.2
    · exact cK⟩
 let V₂ : C(X, M_ ((d + 1) * n) ((d + 1) * m)) :=
  ⟨fun x => blkR (fV₂ x), hcRect fV₂ fun i j => by
    dsimp only [fV₂]; by_cases hij : i = j <;> simp only [hij, ↓reduceIte]
    · subst hij; by_cases h0 : i.1 = 0
      · rw [show (fun x => if i.1 = 0 then v₂ x else v₁ x) = v₂ from funext fun _ => if_pos h0]
        exact v₂.2
      · rw [show (fun x => if i.1 = 0 then v₂ x else v₁ x) = v₁ from funext fun _ => if_neg h0]
        exact v₁.2
    · exact cK⟩
 exact h8 (a3 d P) (c8 d P) (c5 d P c) (f0 d P c h) (a3 d Q) (c8 d Q) (c5 d Q c')
  (f0 d Q c' h') U₁ U₂ V₁ V₂
  (fun x => by
   dsimp only [U₁, V₁, ContinuousMap.coe_mk]; try rw [b5]; simp only [hblkR_eq, hblkR_mul]
   ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   dsimp only [blkR]; simp only [pSa]; refine congrFun (congrFun (?_ : (_ : M_ _ _) = _) r) s
   try dsimp only [fU₁, fV₁, fU₂, fV₂]
   rw [s1_ i]
   · by_cases hij : i = j <;> simp [hij, huv₁ x]
   · intro k _ hk; simp [Ne.symm hk]
   · intro hf; exact fEl (hf (mU _)))
  (fun x => by
   dsimp only [U₁, V₁, ContinuousMap.coe_mk]; try rw [b5]; simp only [hblkR_eq, hblkR_mul]
   ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   dsimp only [blkR]; simp only [pSa]; refine congrFun (congrFun (?_ : (_ : M_ _ _) = _) r) s
   try dsimp only [fU₁, fV₁, fU₂, fV₂]
   rw [s1_ i]
   · by_cases hij : i = j <;> simp [hij, hvu₁ x]
   · intro k _ hk; simp [Ne.symm hk]
   · intro hf; exact fEl (hf (mU _)))
  (fun x => by
   dsimp only [V₁, ContinuousMap.coe_mk]; try rw [b5]; simp only [hblkR_eq, hblkR_mul]
   ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   dsimp only [blkR]; simp only [pSa]; refine congrFun (congrFun (?_ : (_ : M_ _ _) = _) r) s
   try dsimp only [fU₁, fV₁, fU₂, fV₂]
   rw [s1_ i]
   · by_cases hij : i = j <;> simp [hij, hv₁L x]
   · intro k _ hk; simp [Ne.symm hk]
   · intro hf; exact fEl (hf (mU _)))
  (fun x => by
   dsimp only [U₂, V₂, fU₂, fV₂, ContinuousMap.coe_mk]; try rw [b5]; simp only [hblkR_eq, hblkR_mul]
   ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   dsimp only [blkR]; simp only [pSa]; refine congrFun (congrFun (?_ : (_ : M_ _ _) = _) r) s
   rw [Finset.sum_eq_single i]
   · by_cases hij : i = j
     · subst hij; by_cases h0 : i.1 = 0
       · simp only [↓reduceIte, h0]; exact huv₂ x
       · simp only [↓reduceIte, h0]; exact huv₁ x
     · simp [hij]
   · intro k _ hk; simp [Ne.symm hk]
   · intro hf; exact fEl (hf (mU _)))
  (fun x => by
   dsimp only [U₂, V₂, fU₂, fV₂, ContinuousMap.coe_mk]; try rw [b5]; simp only [hblkR_eq, hblkR_mul]
   ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   dsimp only [blkR]; simp only [pSa]; refine congrFun (congrFun (?_ : (_ : M_ _ _) = _) r) s
   rw [Finset.sum_eq_single i]
   · by_cases hij : i = j
     · subst hij; by_cases h0 : i.1 = 0
       · simp only [↓reduceIte, h0]; exact hvu₂ x
       · simp only [↓reduceIte, h0]; exact hvu₁ x
     · simp [hij]
   · intro k _ hk; simp [Ne.symm hk]
   · intro hf; exact fEl (hf (mU _)))
  (fun x => by
   dsimp only [V₂, fV₂, ContinuousMap.coe_mk]; try rw [b5]; simp only [hblkR_eq, hblkR_mul]
   ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   dsimp only [blkR]; simp only [pSa]; refine congrFun (congrFun (?_ : (_ : M_ _ _) = _) r) s
   rw [Finset.sum_eq_single i]
   · by_cases hij : i = j
     · subst hij; by_cases h0 : i.1 = 0
       · simp only [↓reduceIte, h0]; exact hv₂R x
       · simp only [↓reduceIte, h0]; exact hv₁R x
     · simp [hij]
   · intro k _ hk; simp [Ne.symm hk]
   · intro hf; exact fEl (hf (mU _)))
  (fun x => by
   dsimp only [U₁, V₂, fV₂, c8, ContinuousMap.coe_mk]; try dsimp only [c8, c5]
   try dsimp only [c8, c5, U₁, V₁, U₂, V₂, ContinuousMap.coe_mk]
   try rw [b5]
   simp only [hblkR_eq, hblkR_mul]
   ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   dsimp only [blkR]; simp only [pSa]; refine congrFun (congrFun (?_ : (_ : M_ _ _) = _) r) s
   try dsimp only [fU₁, fV₁, fU₂, fV₂]; rw [s1_ j]
   · simp only [↓reduceIte]; rw [s1_ i]
     · by_cases h1 : i.1 = j.1 + 1
       · simp only [↓reduceIte, h1, Nat.add_one_ne_zero]
         rw [Matrix.mul_neg, Matrix.neg_mul, hv₁R x, hvu₁ x]
       · simp [h1]
     · intro k _ hk; simp [Ne.symm hk]
     · intro hf; exact fEl (hf (mU _))
   · intro k _ hk; simp [hk]
   · intro hf; exact fEl (hf (mU _)))
  (fun x => by
   dsimp only [U₁, V₂, fV₂, c5, ContinuousMap.coe_mk]; try dsimp only [c8, c5]
   try dsimp only [c8, c5, U₁, V₁, U₂, V₂, ContinuousMap.coe_mk]
   try rw [b5]
   simp only [hblkR_eq, hblkR_mul]
   ext a b; obtain ⟨⟨i, r⟩, rfl⟩ := pSj a; obtain ⟨⟨j, s⟩, rfl⟩ := pSj b
   dsimp only [blkR]; simp only [pSa]; refine congrFun (congrFun (?_ : (_ : M_ _ _) = _) r) s
   try dsimp only [fU₁, fV₁, fU₂, fV₂]; rw [s1_ j]
   · simp only [↓reduceIte]; rw [s1_ i]
     · by_cases h0 : i.1 = 0
       · simp [h0, hc]
       · by_cases hij : i = j
         · subst hij; simp only [h0, ↓reduceIte, hv₁R x, hvu₁ x]
         · simp [h0, hij]
     · intro k _ hk; simp [Ne.symm hk]
     · intro hf; exact fEl (hf (mU _))
   · intro k _ hk; simp [hk]
   · intro hf; exact fEl (hf (mU _)))
lemma C2 {X : Type} [TS X] {n : ℕ} (P : a1 X n)
 (h : c9 0 P (fun _ => P.mt)) : c2 0 P (fun _ => P.mt) h = 0 := by
 unfold c2
 have heq : d9 (a3 0 P) (c8 0 P) (c5 0 P fun _ => P.mt)
  (f0 0 P _ h) = a1.zero X (1 * n) := a1.ext fun x a b => by
  have hA0 : c8 0 P x = 0 := by
   ext p q; obtain ⟨⟨i, _⟩, rfl⟩ := pSj p; obtain ⟨⟨j, _⟩, rfl⟩ := pSj q
   have hi : i = 0 := Fin.ext (by omega); have hj : j = 0 := Fin.ext (by omega)
   subst hi hj; simp [c8, c4]
  change d2 (a3 0 P) (c8 0 P) (c5 0 P fun _ => P.mt) x a b = 0; simp [d2, f2, hA0]
 rw [heq, a1.k0_zero]
def z3 {X : Type} [TS X] {n d₁ d₂ : ℕ} (hd : d₁ = d₂) (c : Fin (d₁ + 1) → C(X, Q_ n)) :
 Fin (d₂ + 1) → C(X, Q_ n) :=
 fun k => c (k.cast (by omega))
lemma s0 {X : Type} [TS X] {n d₁ d₂ : ℕ} (hd : d₁ = d₂)
 (c : Fin (d₁ + 1) → C(X, Q_ n)) (x : X) (z : ℂ) :
 b3 d₂ (z3 hd c) x z = b3 d₁ c x z := by subst hd; rfl
lemma A1 {X : Type} [TS X] {n d₁ d₂ : ℕ} (hd : d₁ = d₂) (P : a1 X n) (c : Fin (d₁ + 1) → C(X, Q_ n))
 (h₁ : c9 d₁ P c) (h₂ : c9 d₂ P (z3 hd c)) :
 c2 d₂ P (z3 hd c) h₂ = c2 d₁ P c h₁ := by subst hd; rfl
def l9 {X : Type} [TS X] {n : ℕ} : (k d : ℕ) → (Fin (d + 1) → C(X, Q_ n)) →
  Fin (d + k + 1) → C(X, Q_ n)
 | 0, _, c => c
 | k + 1, d, c => l6 (d + k) (l9 k d c)
lemma w8 {X : Type} [TS X] {n : ℕ} (k d : ℕ) (c : Fin (d + 1) → C(X, Q_ n)) (x : X) (z : ℂ) :
 b3 (d + k) (l9 k d c) x z = b3 d c x z := by
 induction k with
 | zero => rfl
 | succ k ih => change b3 ((d + k) + 1) (l6 (d + k) (l9 k d c)) x z = _; rw [F3, ih]
lemma t5 {X : Type} [TS X] {n : ℕ} (k d : ℕ) (P : a1 X n) {c : Fin (d + 1) → C(X, Q_ n)}
 (hL : ∀ i x, P.mt x * c i x = c i x) (i : Fin (d + k + 1)) (x : X) :
 P.mt x * l9 k d c i x = l9 k d c i x := by
 induction k with
 | zero => exact hL i x
 | succ k ih =>
   simp only [l9, l6]; split_ifs with hi
   · exact ih ⟨i.1, hi⟩
   · exact mul_zero _
lemma s9 {X : Type} [TS X] {n : ℕ} (k d : ℕ) (P : a1 X n) {c : Fin (d + 1) → C(X, Q_ n)}
 (hR : ∀ i x, c i x * P.mt x = c i x) (i : Fin (d + k + 1)) (x : X) :
 l9 k d c i x * P.mt x = l9 k d c i x := by
 induction k with
 | zero => exact hR i x
 | succ k ih =>
   simp only [l9, l6]; split_ifs with hi
   · exact ih ⟨i.1, hi⟩
   · exact zero_mul _
lemma A2 {X : Type} [TS X] [CS X] {n : ℕ} (k d : ℕ)
 (P : a1 X n) (c : Fin (d + 1) → C(X, Q_ n)) (h : c9 d P c) :
 c2 (d + k) P (l9 k d c)
  ⟨t5 k d P h.cL, s9 k d P h.cR, fun x u => by rw [w8]; exact h.unit x u⟩ =
  c2 d P c h := by
 induction k with
 | zero => rfl
 | succ k ih => rw [← ih]; exact F1 (d + k) P (l9 k d c) _ _
def g4 {X : Type} [TS X] {n : ℕ} : (k d : ℕ) → (Fin (d + 1) → C(X, Q_ n)) →
  Fin (d + k + 1) → C(X, Q_ n)
 | 0, _, c => c
 | k + 1, d, c => k1 (d + k) (g4 k d c)
lemma j7 {X : Type} [TS X] {n : ℕ} (k d : ℕ) (c : Fin (d + 1) → C(X, Q_ n)) (x : X) (z : ℂ) :
 b3 (d + k) (g4 k d c) x z = z ^ k • b3 d c x z := by
 induction k with
 | zero => simp only [pow_zero, one_smul]; rfl
 | succ k ih =>
   change b3 ((d + k) + 1) (k1 (d + k) (g4 k d c)) x z = _; rw [D5, ih, smul_smul, pow_succ']
lemma l5 {X : Type} [TS X] {n : ℕ} (k d : ℕ) (P : a1 X n) {c : Fin (d + 1) → C(X, Q_ n)}
 (hL : ∀ i x, P.mt x * c i x = c i x) (i : Fin (d + k + 1)) (x : X) :
 P.mt x * g4 k d c i x = g4 k d c i x := by
 induction k with
 | zero => exact hL i x
 | succ k ih =>
   simp only [g4, k1]; split_ifs with hi
   · exact mul_zero _
   · exact ih ⟨i.1 - 1, by omega⟩
lemma l4 {X : Type} [TS X] {n : ℕ} (k d : ℕ) (P : a1 X n) {c : Fin (d + 1) → C(X, Q_ n)}
 (hR : ∀ i x, c i x * P.mt x = c i x) (i : Fin (d + k + 1)) (x : X) :
 g4 k d c i x * P.mt x = g4 k d c i x := by
 induction k with
 | zero => exact hR i x
 | succ k ih =>
   simp only [g4, k1]; split_ifs with hi
   · exact zero_mul _
   · exact ih ⟨i.1 - 1, by omega⟩
lemma g3 {n : ℕ} (P : Q_ n) (hP : P * P = P)
 (u : S1) (k : ℕ) (A : Q_ n) (hL : P * A = A) (_ : A * P = A)
 (hA : IsUnit (A + (1 - P))) : IsUnit (u.1 ^ k • A + (1 - P)) := by
 have hu : IsUnit (u.1 ^ k • P + (1 - P)) := iUE.mpr ⟨star u.1 ^ k • P + (1 - P),
   by
    have h1 : u.1 ^ k * star u.1 ^ k = 1 := by rw [← mul_pow, h9 u, one_pow]
    have h2 : star u.1 ^ k * u.1 ^ k = 1 := by rw [← mul_pow, j4 u, one_pow]
    simp only [add_mul, mul_add, smM, mSm, smul_smul, h2, one_smul,
     mul_sub, sub_mul, mul_one, one_mul, hP]; abel,
   by
    have h1 : u.1 ^ k * star u.1 ^ k = 1 := by rw [← mul_pow, h9 u, one_pow]
    have h2 : star u.1 ^ k * u.1 ^ k = 1 := by rw [← mul_pow, j4 u, one_pow]
    simp only [add_mul, mul_add, smM, mSm, smul_smul, h1, one_smul,
     mul_sub, sub_mul, mul_one, one_mul, hP]; abel⟩
 have hfac : u.1 ^ k • A + (1 - P) = (u.1 ^ k • P + (1 - P)) * (A + (1 - P)) := by
  simp only [add_mul, mul_add, smM, mul_sub, sub_mul, mul_one, one_mul, hL, hP]; abel
 rw [hfac]; exact hu.mul hA
lemma y3 {X : Type} [TS X] [CS X] {n : ℕ} (k d : ℕ)
 (P : a1 X n) (c : Fin (d + 1) → C(X, Q_ n)) (h : c9 d P c) :
 c2 (d + k) P (g4 k d c)
  ⟨l5 k d P h.cL, l4 k d P h.cR, fun x u => by
    rw [j7]
    exact g3 (P.mt x) (P.im x) u k _ (l3 d P c h.cL x u.1) (l0 d P c h.cR x u.1) (h.unit x u)⟩ =
  c2 d P c h + (k : ℤ) • P.k := by
 induction k with
 | zero => simp only [Nat.cast_zero, zero_zsmul, add_zero]; rfl
 | succ k ih =>
   have hs := E3 (d + k) P (g4 k d c)
    ⟨l5 k d P h.cL, l4 k d P h.cR, fun x u => by
      rw [j7]
      exact g3 (P.mt x) (P.im x) u k _ (l3 d P c h.cL x u.1) (l0 d P c h.cR x u.1) (h.unit x u)⟩
    ⟨l5 (k + 1) d P h.cL, l4 (k + 1) d P h.cR, fun x u => by
      change IsUnit (b3 (d + (k + 1)) (g4 (k + 1) d c) x u.1 + (1 - P.mt x))
      rw [j7 (k + 1) d c x u.1]
      exact g3 (P.mt x) (P.im x) u (k + 1) _
       (l3 d P c h.cL x u.1) (l0 d P c h.cR x u.1) (h.unit x u)⟩
   change c2 (d + k + 1) P (k1 (d + k) (g4 k d c)) _ = _
   rw [hs, ih, Nat.cast_succ, add_zsmul, one_zsmul, add_assoc]
lemma t8 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f)
 (r₁ d₁ : ℕ) (c₁ : Fin (d₁ + 1) → C(X, Q_ n)) (hc₁ : c9 d₁ P c₁)
 (h₁ : ∀ x u, a9 ((f (x, u) + (1 - P.mt x))⁻¹ * (star u.1 ^ r₁ • b3 d₁ c₁ x u.1 - f (x, u))) < 1)
 (r₂ d₂ : ℕ) (c₂ : Fin (d₂ + 1) → C(X, Q_ n)) (hc₂ : c9 d₂ P c₂)
 (h₂ : ∀ x u, a9 ((f (x, u) + (1 - P.mt x))⁻¹ * (star u.1 ^ r₂ • b3 d₂ c₂ x u.1 - f (x, u))) < 1) :
 c2 d₁ P c₁ hc₁ - (r₁ : ℤ) • P.k = c2 d₂ P c₂ hc₂ - (r₂ : ℤ) • P.k := by
 let N := d₁ + d₂ + r₁ + r₂; have hd₁ : d₁ + r₂ + (d₂ + r₁) = N := by omega
 have hd₂ : d₂ + r₁ + (d₁ + r₂) = N := by omega
 let b₁ := z3 hd₁ (l9 (d₂ + r₁) (d₁ + r₂) (g4 r₂ d₁ c₁))
 let b₂ := z3 hd₂ (l9 (d₁ + r₂) (d₂ + r₁) (g4 r₁ d₂ c₂))
 have hb₁L : ∀ k x, P.mt x * b₁ k x = b₁ k x := fun k x => t5 _ _ P (l5 _ _ P hc₁.cL) _ x
 have hb₁R : ∀ k x, b₁ k x * P.mt x = b₁ k x := fun k x => s9 _ _ P (l4 _ _ P hc₁.cR) _ x
 have hb₂L : ∀ k x, P.mt x * b₂ k x = b₂ k x := fun k x => t5 _ _ P (l5 _ _ P hc₂.cL) _ x
 have hb₂R : ∀ k x, b₂ k x * P.mt x = b₂ k x := fun k x => s9 _ _ P (l4 _ _ P hc₂.cR) _ x
 have hev₁ : ∀ x (u : S1), b3 N b₁ x u.1 =
  u.1 ^ (r₁ + r₂) • (star u.1 ^ r₁ • b3 d₁ c₁ x u.1) := fun x u => by
  have h1 : u.1 ^ (r₁ + r₂) * star u.1 ^ r₁ = u.1 ^ r₂ := by
   rw [pow_add, mul_comm (u.1 ^ r₁), mul_assoc, ← mul_pow, h9 u, one_pow, mul_one]
  rw [s0, w8, j7, smul_smul, h1]
 have hev₂ : ∀ x (u : S1), b3 N b₂ x u.1 =
  u.1 ^ (r₁ + r₂) • (star u.1 ^ r₂ • b3 d₂ c₂ x u.1) := fun x u => by
  have h1 : u.1 ^ (r₁ + r₂) * star u.1 ^ r₂ = u.1 ^ r₁ := by
   rw [pow_add, mul_assoc, ← mul_pow, h9 u, one_pow, mul_one]
  rw [s0, w8, j7, smul_smul, h1]
 let C : Fin (N + 1) → C(uI × X, Q_ n) := fun k =>
  ⟨fun p => ((1 - p.1.1 : ℝ) : ℂ) • b₁ k p.2 + (p.1.1 : ℂ) • b₂ k p.2, by fun_prop⟩
 have hC : c9 N (P.pb ⟨snd, c2_⟩) C := by
  refine ⟨fun k p => ?_, fun k p => ?_, fun p u => ?_⟩
  · change P.mt p.2 * (((1 - p.1.1 : ℝ) : ℂ) • b₁ k p.2 + (p.1.1 : ℂ) • b₂ k p.2) = _
    rw [mul_add, mSm, mSm, hb₁L, hb₂L]; rfl
  · change (((1 - p.1.1 : ℝ) : ℂ) • b₁ k p.2 + (p.1.1 : ℂ) • b₂ k p.2) * P.mt p.2 = _
    rw [add_mul, smM, smM, hb₁R, hb₂R]; rfl
  · let t := p.1.1; let x := p.2
    let g₁ := star u.1 ^ r₁ • b3 d₁ c₁ x u.1; let g₂ := star u.1 ^ r₂ • b3 d₂ c₂ x u.1
    let g := ((1 - t : ℝ) : ℂ) • g₁ + (t : ℂ) • g₂
    have hev : b3 N C p u.1 = u.1 ^ (r₁ + r₂) • g := by
     simp only [b3, C, ContinuousMap.coe_mk, smul_add, sum_add_distrib]
     have hs1 : (∑ k : Fin (N + 1), u.1 ^ k.1 • ((1 - t : ℝ) : ℂ) • b₁ k x) =
      ((1 - t : ℝ) : ℂ) • b3 N b₁ x u.1 := by
      rw [b3, Finset.smul_sum]; refine sCg rfl fun k _ => ?_
      rw [smul_comm]
     have hs2 : (∑ k : Fin (N + 1), u.1 ^ k.1 • (t : ℂ) • b₂ k x) =
      (t : ℂ) • b3 N b₂ x u.1 := by
      rw [b3, Finset.smul_sum]; refine sCg rfl fun k _ => ?_
      rw [smul_comm]
     rw [hs1, hs2, hev₁, hev₂]; dsimp only [g, g₁, g₂]
     simp only [smul_add, smul_smul]; congr 2 <;> ring
    have hgL : P.mt x * g = g := by
     dsimp only [g, g₁, g₂]; rw [mul_add, mSm, mSm, mSm, mSm, l3 d₁ P c₁ hc₁.cL, l3 d₂ P c₂ hc₂.cL]
    have hgR : g * P.mt x = g := by
     dsimp only [g, g₁, g₂]; rw [add_mul, smM, smM, smM, smM, l0 d₁ P c₁ hc₁.cR, l0 d₂ P c₂ hc₂.cR]
    have hgu : IsUnit (g + (1 - P.mt x)) := by
     have hrew : g + (1 - P.mt x) = (f (x, u) + (1 - P.mt x)) +
      (((1 - t : ℝ) : ℂ) • (g₁ - f (x, u)) + (t : ℂ) • (g₂ - f (x, u))) := by
      have h1t : ((1 - t : ℝ) : ℂ) + (t : ℂ) = 1 := by push_cast; ring
      simp only [g, smul_sub]; rw [show f (x, u) + (1 - P.mt x) +
       (((1 - t : ℝ) : ℂ) • g₁ - ((1 - t : ℝ) : ℂ) • f (x, u) +
        ((t : ℂ) • g₂ - (t : ℂ) • f (x, u))) =
       (((1 - t : ℝ) : ℂ) • g₁ + (t : ℂ) • g₂) + (1 - P.mt x) +
        (1 - (((1 - t : ℝ) : ℂ) + (t : ℂ))) • f (x, u) by
       simp only [sub_smul, add_smul, one_smul]; abel]
      rw [h1t, sub_self, zero_smul, add_zero]
     rw [hrew]; refine g8 (hf.unit x u) ?_
     rw [mul_add, mSm, mSm]; have ht0 : 0 ≤ t := p.1.2.1
     have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr p.1.2.2
     have hn1 : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht1]
     have hn2 : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
     calc a9 _ ≤ a9 (((1 - t : ℝ) : ℂ) • ((f (x, u) + (1 - P.mt x))⁻¹ *
           (g₁ - f (x, u)))) +
           a9 ((t : ℂ) • ((f (x, u) + (1 - P.mt x))⁻¹ * (g₂ - f (x, u)))) :=
           D7 _ _
      _ = (1 - t) * a9 ((f (x, u) + (1 - P.mt x))⁻¹ * (g₁ - f (x, u))) +
       t * a9 ((f (x, u) + (1 - P.mt x))⁻¹ * (g₂ - f (x, u))) := by
       rw [q4, q4, hn1, hn2]
      _ < 1 := by
       by_cases htz : t = 0
       · rw [htz]; linarith [h₁ x u]
       · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
         nlinarith [h₁ x u, h₂ x u]
    change IsUnit (b3 N C p u.1 + (1 - P.mt x))
    rw [hev]; exact g3 (P.mt x) (P.im x) u (r₁ + r₂) g hgL hgR hgu
 have hhom := v8 N P C hC
 have hc0 : (fun k => (⟨fun x => C k (0, x), by fun_prop⟩ : C(X, Q_ n))) =
  b₁ := funext fun k => ContinuousMap.ext fun x => by simp [C]
 have hc1 : (fun k => (⟨fun x => C k (1, x), by fun_prop⟩ : C(X, Q_ n))) =
  b₂ := funext fun k => ContinuousMap.ext fun x => by simp [C]
 have hb1u : ∀ x (u : S1), IsUnit (b3 N b₁ x u.1 + (1 - P.mt x)) := fun x u => by
  have he : b3 N b₁ x u.1 = b3 N C (0, x) u.1 := by simp [b3, C]
  rw [he]; exact hC.unit (0, x) u
 have hb2u : ∀ x (u : S1), IsUnit (b3 N b₂ x u.1 + (1 - P.mt x)) := fun x u => by
  have he : b3 N b₂ x u.1 = b3 N C (1, x) u.1 := by simp [b3, C]
  rw [he]; exact hC.unit (1, x) u
 have hp1 : c2 N P (fun k => ⟨fun x => C k (0, x), by fun_prop⟩)
  ⟨fun k x => hC.cL k (0, x), fun k x => hC.cR k (0, x), fun x u => hC.unit (0, x) u⟩ =
  c2 d₁ P c₁ hc₁ + (r₂ : ℤ) • P.k := by
  have : c2 N P (fun k => ⟨fun x => C k (0, x), by fun_prop⟩)
   ⟨fun k x => hC.cL k (0, x), fun k x => hC.cR k (0, x), fun x u => hC.unit (0, x) u⟩ =
   c2 N P b₁ ⟨hb₁L, hb₁R, hb1u⟩ := by
   have hcongr : ∀ (e₁ e₂ : Fin (N + 1) → C(X, Q_ n)) (h₁ : c9 N P e₁) (h₂ : c9 N P e₂),
    e₁ = e₂ → c2 N P e₁ h₁ = c2 N P e₂ h₂ := by
    rintro e₁ _ h₁ h₂ rfl; rfl
   refine hcongr _ _ _ _ (by funext k; apply ContinuousMap.ext; intro x; ext a b; simp [C])
  have hsh : c9 (d₁ + r₂) P (g4 r₂ d₁ c₁) :=
   ⟨l5 _ _ P hc₁.cL, l4 _ _ P hc₁.cR, fun x u => by
     rw [j7]
     exact g3 (P.mt x) (P.im x) u r₂ _ (l3 d₁ P c₁ hc₁.cL x u.1) (l0 d₁ P c₁ hc₁.cR x u.1)
      (hc₁.unit x u)⟩
  rw [this, A1 hd₁ _ _ ⟨t5 _ _ P hsh.cL,
   s9 _ _ P hsh.cR, fun x u => by
    rw [← s0 hd₁]; exact hb1u x u⟩,
   A2 _ _ P _ hsh, y3]
 have hp2 : c2 N P (fun k => ⟨fun x => C k (1, x), by fun_prop⟩)
  ⟨fun k x => hC.cL k (1, x), fun k x => hC.cR k (1, x), fun x u => hC.unit (1, x) u⟩ =
  c2 d₂ P c₂ hc₂ + (r₁ : ℤ) • P.k := by
  have : c2 N P (fun k => ⟨fun x => C k (1, x), by fun_prop⟩)
   ⟨fun k x => hC.cL k (1, x), fun k x => hC.cR k (1, x), fun x u => hC.unit (1, x) u⟩ =
   c2 N P b₂ ⟨hb₂L, hb₂R, hb2u⟩ := by
   have hcongr : ∀ (e₁ e₂ : Fin (N + 1) → C(X, Q_ n)) (h₁ : c9 N P e₁) (h₂ : c9 N P e₂),
    e₁ = e₂ → c2 N P e₁ h₁ = c2 N P e₂ h₂ := by
    rintro e₁ _ h₁ h₂ rfl; rfl
   refine hcongr _ _ _ _ (by funext k; apply ContinuousMap.ext; intro x; ext a b; simp [C])
  have hsh : c9 (d₂ + r₁) P (g4 r₁ d₂ c₂) :=
   ⟨l5 _ _ P hc₂.cL, l4 _ _ P hc₂.cR, fun x u => by
     rw [j7]
     exact g3 (P.mt x) (P.im x) u r₁ _ (l3 d₂ P c₂ hc₂.cL x u.1) (l0 d₂ P c₂ hc₂.cR x u.1)
      (hc₂.unit x u)⟩
  rw [this, A1 hd₂ _ _ ⟨t5 _ _ P hsh.cL,
   s9 _ _ P hsh.cR, fun x u => by
    rw [← s0 hd₂]; exact hb2u x u⟩,
   A2 _ _ P _ hsh, y3]
 rw [hp1, hp2] at hhom
 have : c2 d₁ P c₁ hc₁ - (r₁ : ℤ) • P.k - (c2 d₂ P c₂ hc₂ - (r₂ : ℤ) • P.k) =
  (c2 d₁ P c₁ hc₁ + (r₂ : ℤ) • P.k) - (c2 d₂ P c₂ hc₂ + (r₁ : ℤ) • P.k) := by
  abel
 exact sub_eq_zero.mp (by rw [this, hhom, sub_self])
def m5 (m : ℕ) (φ : ℝ) : ℂ := ∑ r ∈ Finset.range (m + 1), exp ((r : ℂ) * (φ : ℂ) * I)
def i1 (m : ℕ) (φ : ℝ) : ℝ := ((m : ℝ) + 1)⁻¹ * normSq (m5 m φ)
lemma o9 (m : ℕ) (φ : ℝ) : 0 ≤ i1 m φ :=
 mul_nonneg (inv_nonneg.mpr (by positivity)) (normSq_nonneg _)
lemma l1 (m : ℕ) : Continuous (i1 m) := by
 unfold i1 m5; exact cK.mul (continuous_normSq.comp (continuous_finsetSum _ fun r _ => by fun_prop))
lemma s5 (m : ℕ) (φ : ℝ) : (i1 m φ : ℂ) = ∑ j ∈ Icc (-(m : ℤ)) (m : ℤ),
  ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) * exp ((j : ℂ) * (φ : ℂ) * I) := by
 have hstar : ∀ r : ℕ, star (exp ((r : ℂ) * (φ : ℂ) * I)) =
  exp (-(r : ℂ) * (φ : ℂ) * I) := fun r => by
  rw [rSt, ← Complex.exp_conj]; congr 1; simp [conj_ofReal, Complex.conj_I]
 have hds : normSq (m5 m φ) = ∑ j ∈ Icc (-(m : ℤ)) (m : ℤ),
  (((m + 1 - j.natAbs : ℕ) : ℂ)) * exp ((j : ℂ) * (φ : ℂ) * I) := by
  rw [← mul_conj, ← rSt]
  induction m with
  | zero => simp [m5]
  | succ m ih =>
    have hsplit : m5 (m + 1) φ = m5 m φ +
     exp (((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I) := by
     simp [m5, Finset.sum_range_succ]
    rw [hsplit, star_add, hstar (m + 1), add_mul, mul_add, mul_add, ih]
    have hexp : ∀ a b : ℤ, exp ((a : ℂ) * (φ : ℂ) * I) * exp ((b : ℂ) * (φ : ℂ) * I) =
     exp (((a + b : ℤ) : ℂ) * (φ : ℂ) * I) := fun a b => by
     rw [← exp_add]; congr 1; push_cast; ring
    have ht1 : m5 m φ * exp (-((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I) =
     ∑ j ∈ Icc (-((m + 1 : ℕ) : ℤ)) (-1 : ℤ),
      exp ((j : ℂ) * (φ : ℂ) * I) := by
     rw [m5, sum_mul]
     refine sum_bij (fun (r : ℕ) _ => (r : ℤ) - ((m + 1 : ℕ) : ℤ))
      (fun r hr => mem_Icc.mpr ⟨by omega, by simp at hr; omega⟩)
      (fun r₁ _ r₂ _ h => by omega)
      (fun j hj => ⟨(j + (m + 1 : ℕ)).toNat, Finset.mem_range.mpr (by rw [mem_Icc] at hj; omega),
       by rw [mem_Icc] at hj; omega⟩)
      (fun r _ => ?_)
     have := hexp r (-((m + 1 : ℕ) : ℤ))
     simpa [sub_eq_add_neg] using this
    have ht2 : exp (((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I) * star (m5 m φ) =
     ∑ j ∈ Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ),
      exp ((j : ℂ) * (φ : ℂ) * I) := by
     rw [m5, star_sum, mul_sum]
     refine sum_bij (fun (r : ℕ) _ => ((m + 1 : ℕ) : ℤ) - (r : ℤ))
      (fun r hr => mem_Icc.mpr ⟨by simp at hr; omega, by omega⟩)
      (fun r₁ _ r₂ _ h => by omega)
      (fun j hj => ⟨((m + 1 : ℕ) - j).toNat, Finset.mem_range.mpr (by rw [mem_Icc] at hj; omega),
       by rw [mem_Icc] at hj; omega⟩)
      (fun r _ => ?_)
     rw [hstar r]; have := hexp ((m + 1 : ℕ) : ℤ) (-(r : ℤ))
     simpa [sub_eq_add_neg] using this
    have ht3 : exp (((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I) * exp (-((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I) =
     exp ((0 : ℂ) * (φ : ℂ) * I) := by
     rw [← exp_add]; congr 1; ring
    rw [ht1, ht2, ht3]; let S := Icc (-((m : ℕ) : ℤ) - 1) (((m : ℕ) : ℤ) + 1)
    have hsub0 : Icc (-(m : ℤ)) (m : ℤ) ⊆ S := fun j hj => by
     simp only [S, mem_Icc] at hj ⊢; omega
    have hsub1 : Icc (-((m + 1 : ℕ) : ℤ)) (-1 : ℤ) ⊆ S := fun j hj => by
     simp only [S, mem_Icc] at hj ⊢; omega
    have hsub2 : Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) ⊆ S := fun j hj => by
     simp only [S, mem_Icc] at hj ⊢; omega
    have h0S : (0 : ℤ) ∈ S := by simp only [S, mem_Icc]; omega
    have hS : Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) = S := by
     ext j; simp only [S, mem_Icc]; push_cast; omega
    have h0ext : (∑ j ∈ Icc (-(m : ℤ)) (m : ℤ),
     ((m + 1 - j.natAbs : ℕ) : ℂ) * exp ((j : ℂ) * (φ : ℂ) * I)) =
     ∑ j ∈ S, ((m + 1 - j.natAbs : ℕ) : ℂ) * exp ((j : ℂ) * (φ : ℂ) * I) :=
     Finset.sum_subset hsub0 fun j hj hnj => by
      simp only [S, mem_Icc] at hj hnj; have hmz : m + 1 - j.natAbs = 0 := by omega
      rw [hmz, Nat.cast_zero, zero_mul]
    rw [h0ext, show ∑ j ∈ Icc (-((m + 1 : ℕ) : ℤ)) (-1 : ℤ), exp ((j : ℂ) * (φ : ℂ) * I) =
      ∑ j ∈ S, if j < 0 then exp ((j : ℂ) * (φ : ℂ) * I) else 0 by
      rw [← Finset.sum_filter]; congr 1; ext j
      simp only [S, Finset.mem_filter, mem_Icc]; push_cast; omega,
     show ∑ j ∈ Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ), exp ((j : ℂ) * (φ : ℂ) * I) =
      ∑ j ∈ S, if 0 < j then exp ((j : ℂ) * (φ : ℂ) * I) else 0 by
      rw [← Finset.sum_filter]; congr 1; ext j
      simp only [S, Finset.mem_filter, mem_Icc]; push_cast; omega,
     show exp ((0 : ℂ) * (φ : ℂ) * I) =
      ∑ j ∈ S, if j = 0 then exp ((j : ℂ) * (φ : ℂ) * I) else 0 by
      simp [h0S],
     hS, add_assoc, ← sum_add_distrib, ← sum_add_distrib,
     ← sum_add_distrib]
    refine sCg rfl fun j hj => ?_
    simp only [S, mem_Icc] at hj; have hja : j.natAbs ≤ m + 1 := by omega
    have hadd : ((m + 1 + 1 - j.natAbs : ℕ) : ℂ) = ((m + 1 - j.natAbs : ℕ) : ℂ) + 1 := by
     have : m + 1 + 1 - j.natAbs = (m + 1 - j.natAbs) + 1 := by omega
     rw [this, Nat.cast_succ]
    rw [hadd, add_one_mul]; rcases lt_trichotomy j 0 with hlt | rfl | hgt
    · simp [hlt, show ¬(0 < j) by omega, show j ≠ 0 by omega]
    · simp
    · simp [hgt, show ¬(j < 0) by omega, show j ≠ 0 by omega]
 have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
 have hmc : (((m : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := oNz.mpr hm; unfold i1
 rw [ofReal_mul, ofReal_inv, hds, mul_sum]; refine sCg rfl fun j hj => ?_
 rw [← mul_assoc]; congr 1; rw [mem_Icc] at hj; have hle : j.natAbs ≤ m + 1 := by omega
 have hnat : ((m + 1 - j.natAbs : ℕ) : ℝ) = (m : ℝ) + 1 - (j.natAbs : ℝ) := by
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
 have hreal : ((m : ℝ) + 1)⁻¹ * ((m + 1 - j.natAbs : ℕ) : ℝ) =
  1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) := by rw [hnat]; field_simp
 exact_mod_cast hreal
lemma y2 (m : ℕ) : (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..2 * Real.pi, i1 m φ) = 1 := by
 have hc : (((2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..2 * Real.pi, i1 m φ) : ℝ) : ℂ) = 1 := by
  rw [ofReal_mul, ofReal_inv, ← intervalIntegral.integral_ofReal]
  simp_rw [s5 m]
  have hintj : ∀ j : ℤ, IntervalIntegrable (fun φ : ℝ =>
   ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
    exp ((j : ℂ) * (φ : ℂ) * I)) MeasureTheory.volume 0 (2 * Real.pi) :=
   fun j => (cK.mul (by fun_prop)).intervalIntegrable _ _
  rw [iFS fun j _ => hintj j, mul_sum]
  have hterm : ∀ j : ℤ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
   (∫ φ in (0 : ℝ)..2 * Real.pi, ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
    exp ((j : ℂ) * (φ : ℂ) * I)) = if j = 0 then 1 else 0 := fun j => by
   rw [iCM, ← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc, G1 j]
   by_cases hj : j = 0 <;> simp [hj]
  simp_rw [hterm]
  have h0 : (0 : ℤ) ∈ Icc (-(m : ℤ)) (m : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  simp [h0]
 exact Complex.ofReal_injective (by simpa using hc)
lemma D1 (m : ℕ) {δ φ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi)
 (h1 : δ ≤ φ) (h2 : φ ≤ 2 * Real.pi - δ) :
 i1 m φ ≤ (((m : ℝ) + 1) * sin (δ / 2) ^ 2)⁻¹ := by
 have hgeom : (exp ((φ : ℂ) * I) - 1) * m5 m φ =
  exp (((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I) - 1 := by
  induction m with
  | zero => simp [m5]
  | succ m ih =>
    have : m5 (m + 1) φ = m5 m φ +
     exp (((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I) := by
     simp [m5, Finset.sum_range_succ]
    rw [this, mul_add, ih, sub_mul, one_mul, ← exp_add]
    have he : (φ : ℂ) * I + ((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I =
     ((m + 1 + 1 : ℕ) : ℂ) * (φ : ℂ) * I := by push_cast; ring
    rw [he]; ring
 have hsin_pos : 0 < sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
 have hsin_le : sin (δ / 2) ≤ sin (φ / 2) := by
  by_cases hle : φ / 2 ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith)
  · rw [← Real.sin_pi_sub (φ / 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
 have hden : 4 * sin (δ / 2) ^ 2 ≤ normSq (exp ((φ : ℂ) * I) - 1) := by
  have hns : normSq (exp ((φ : ℂ) * I) - 1) =
   4 * sin (φ / 2) ^ 2 := by
   rw [Complex.exp_mul_I, normSq_apply]
   simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
   have hc2 : cos φ = 1 - 2 * sin (φ / 2) ^ 2 := by
    have := Real.cos_two_mul' (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at this
    linarith [sin_sq_add_cos_sq (φ / 2)]
   have hsc := sin_sq_add_cos_sq φ; nlinarith
  rw [hns]; nlinarith
 have hnum : normSq
  (exp (((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I) - 1) ≤ 4 := by
  rw [normSq_eq_norm_sq]
  have hn : ‖exp (((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I) - 1‖ ≤ 2 := by
   calc ‖exp (((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I) - 1‖
         ≤ ‖exp (((((m + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I)‖ + ‖(1 : ℂ)‖ := by
          simpa [mul_assoc] using norm_sub_le (exp (((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I)) 1
    _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  nlinarith [norm_nonneg (exp (((m + 1 : ℕ) : ℂ) * (φ : ℂ) * I) - 1)]
 have hmul : normSq (exp ((φ : ℂ) * I) - 1) *
  normSq (m5 m φ) ≤ 4 := by
  rw [← normSq_mul, hgeom]; exact hnum
 have hds_le : normSq (m5 m φ) ≤ (sin (δ / 2) ^ 2)⁻¹ := by
  have hsp : 0 < sin (δ / 2) ^ 2 := sq_pos_of_pos hsin_pos; rw [← one_div, le_div_iff₀ hsp]
  have := mul_le_mul_of_nonneg_right hden (normSq_nonneg (m5 m φ))
  linarith
 unfold i1; rw [mul_inv]; exact mul_le_mul_of_nonneg_left hds_le (inv_nonneg.mpr (by positivity))
lemma G3 (u : S1) : ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, d3 θ = u := by
 refine ⟨Complex.arg u.1, ⟨(Complex.neg_pi_lt_arg u.1).le, Complex.arg_le_pi u.1⟩, sEx ?_⟩
 have hn : ‖u.1‖ = 1 := by
  nlinarith [norm_nonneg u.1, normSq_eq_norm_sq u.1, u.2]
 have h := Complex.norm_mul_exp_arg_mul_I u.1; rw [hn, ofReal_one, one_mul] at h
 simpa [d3, a6] using h
def r1 {X : Type} [TS X] {n : ℕ} (f : C(X × S1, Q_ n)) (j : ℤ) : C(X, Q_ n) :=
 ⟨fun x => ((2 * Real.pi : ℝ) : ℂ)⁻¹ • f2 (fun θ =>
    exp (-(j : ℂ) * (θ : ℂ) * I) • f (x, d3 θ)),
   by
    have hci : Continuous fun p : X × ℝ => exp (-(j : ℂ) * (p.2 : ℂ) * I) • f (p.1, d3 p.2) :=
     Continuous.smul (by fun_prop : Continuous fun p : X × ℝ =>
      exp (-(j : ℂ) * (p.2 : ℂ) * I))
      (f.continuous.comp (c1_.prodMk (g7.comp c2_)))
    exact Continuous.smul (cK : Continuous fun _ : X => ((2 * Real.pi : ℝ) : ℂ)⁻¹)
     (w0 (f := fun x θ => exp (-(j : ℂ) * (θ : ℂ) * I) • f (x, d3 θ)) hci)⟩
def c7 {X : Type} [TS X] {n : ℕ} (f : C(X × S1, Q_ n)) (m : ℕ) :
 Fin (2 * m + 1) → C(X, Q_ n) := fun k =>
 let j : ℤ := (k.1 : ℤ) - (m : ℤ)
 ⟨fun x => ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) • r1 f j x, by fun_prop⟩
lemma x7 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) (m : ℕ)
 (k : Fin (2 * m + 1)) (x : X) :
 P.mt x * c7 f m k x = c7 f m k x := by
 simp only [c7, r1, ContinuousMap.coe_mk, mSm]; congr 2
 have hci : Continuous fun θ : ℝ =>
  exp (-((((k.1 : ℤ) - (m : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * I) • f (x, d3 θ) :=
  Continuous.smul (continuous_exp.comp ((cK.mul cOR).mul cK)) (f.continuous.comp ((cK : Continuous
    fun _ : ℝ => x).prodMk g7))
 rw [← j2 (P.mt x) hci]; congr 1; ext θ; rw [mSm, hf.left]
lemma x8 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) (m : ℕ)
 (k : Fin (2 * m + 1)) (x : X) :
 c7 f m k x * P.mt x = c7 f m k x := by
 simp only [c7, r1, ContinuousMap.coe_mk, smM]; congr 2
 have hci : Continuous fun θ : ℝ =>
  exp (-((((k.1 : ℤ) - (m : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * I) • f (x, d3 θ) :=
  Continuous.smul (continuous_exp.comp ((cK.mul cOR).mul cK)) (f.continuous.comp ((cK : Continuous
    fun _ : ℝ => x).prodMk g7))
 rw [← j0 hci (P.mt x)]; congr 1; ext θ; rw [smM, hf.right]
def b9 {X : Type} [TS X] {n : ℕ} (f : C(X × S1, Q_ n)) (m : ℕ) (x : X) (u : S1) : Q_ n :=
 star u.1 ^ m • b3 (2 * m) (c7 f m) x u.1
lemma C9 {X : Type} [TS X] {n : ℕ} (f : C(X × S1, Q_ n)) (m : ℕ) (x : X) (θ : ℝ) :
 b9 f m x (d3 θ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ • f2 (fun φ => (i1 m φ : ℂ) • f (x, d3 (θ - φ))) := by
 have hs1 : ∀ r : ℕ, (d3 θ).1 ^ r = exp ((r : ℂ) * (θ : ℂ) * I) := fun r => by
  simp only [d3, a6, ofReal_one, one_mul, ← Complex.exp_nat_mul]; congr 1; ring
 have hst : star (d3 θ).1 ^ m = exp (-(m : ℂ) * (θ : ℂ) * I) := by
  rw [← star_pow, hs1 m, rSt, ← Complex.exp_conj]; congr 1; simp [conj_ofReal, Complex.conj_I]
 have hper : ∀ a b, Function.Periodic
  (fun ψ : ℝ => (i1 m (θ - ψ) : ℂ) * f (x, d3 ψ) a b) (2 * Real.pi) := fun a b ψ => by
  have hs : d3 (ψ + 2 * Real.pi) = d3 ψ := sEx (by
   simp only [d3, a6, ofReal_one, one_mul, ofReal_add, add_mul, exp_add]
   have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * ↑Real.pi * I := by push_cast; ring
   rw [this, Complex.exp_two_pi_mul_I, mul_one])
  have hfK : (i1 m (θ - (ψ + 2 * Real.pi)) : ℂ) = (i1 m (θ - ψ) : ℂ) := by
   rw [s5, s5]; refine sCg rfl fun j _ => ?_
   congr 1
   have : (j : ℂ) * ((θ - (ψ + 2 * Real.pi) : ℝ) : ℂ) * I = (j : ℂ) * ((θ - ψ : ℝ) : ℂ) * I +
     ((-j : ℤ) : ℂ) * (2 * ↑Real.pi * I) := by push_cast; ring
   rw [this, exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  dsimp only; rw [hs, hfK]
 ext a b; simp only [b9, b3, c7, r1, ContinuousMap.coe_mk, f2, smA, sEM, hst, hs1]
 have hlhs : exp (-(m : ℂ) * (θ : ℂ) * I) * (∑ k : Fin (2 * m + 1), exp ((k.1 : ℂ) * (θ : ℂ) * I) *
   (((1 - (((k.1 : ℤ) - (m : ℤ)).natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
     ∫ ψ in (0 : ℝ)..2 * Real.pi, exp (-(((k.1 : ℤ) - (m : ℤ)) : ℂ) * (ψ : ℂ) * I) *
       f (x, d3 ψ) a b))) =
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∑ j ∈ Icc (-(m : ℤ)) (m : ℤ), ∫ ψ in (0 : ℝ)..2 * Real.pi,
    ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
     exp ((j : ℂ) * ((θ - ψ : ℝ) : ℂ) * I) * f (x, d3 ψ) a b := by
  rw [mul_sum, mul_sum]
  refine sum_bij (fun (k : Fin (2 * m + 1)) _ => (k.1 : ℤ) - (m : ℤ))
   (fun k _ => mem_Icc.mpr ⟨by omega, by omega⟩)
   (fun k₁ _ k₂ _ h => Fin.ext (by omega))
   (fun j hj => ⟨⟨(j + (m : ℤ)).toNat, by rw [mem_Icc] at hj; omega⟩, mU _,
    by dsimp only; rw [mem_Icc] at hj; omega⟩)
   (fun k _ => ?_)
  let j : ℤ := (k.1 : ℤ) - (m : ℤ); let w : ℂ := ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ)
  have hjcast : (j : ℂ) = (k.1 : ℂ) - (m : ℂ) := by simp [j]
  change exp (-(m : ℂ) * (θ : ℂ) * I) * (exp ((k.1 : ℂ) * (θ : ℂ) * I) *
    (w * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ψ in (0 : ℝ)..2 * Real.pi,
     exp (-((k.1 : ℂ) - (m : ℂ)) * (ψ : ℂ) * I) * f (x, d3 ψ) a b))) = _
  rw [← hjcast]
  calc exp (-(m : ℂ) * (θ : ℂ) * I) *
        (exp ((k.1 : ℂ) * (θ : ℂ) * I) *
         (w * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ψ in (0 : ℝ)..2 * Real.pi,
          exp (-(j : ℂ) * (ψ : ℂ) * I) * f (x, d3 ψ) a b)))
        = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((w * exp ((j : ℂ) * (θ : ℂ) * I)) *
         ∫ ψ in (0 : ℝ)..2 * Real.pi,
          exp (-(j : ℂ) * (ψ : ℂ) * I) * f (x, d3 ψ) a b) := by
         have he : exp (-(m : ℂ) * (θ : ℂ) * I) * exp ((k.1 : ℂ) * (θ : ℂ) * I) =
          exp ((j : ℂ) * (θ : ℂ) * I) := by
          rw [← exp_add]; congr 1; rw [hjcast]; ring
         rw [← mul_assoc, he]; ring
   _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ψ in (0 : ℝ)..2 * Real.pi,
    w * exp ((j : ℂ) * ((θ - ψ : ℝ) : ℂ) * I) * f (x, d3 ψ) a b := by
    rw [← iCM]; refine congrArg _ (iCg fun ψ _ => ?_)
    rw [mul_assoc, ← mul_assoc (exp _), ← exp_add]
    have : (j : ℂ) * (θ : ℂ) * I + -(j : ℂ) * (ψ : ℂ) * I =
     (j : ℂ) * ((θ - ψ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]; ring
 simp only [suA, smA, sEM, f2]
 have hlhs0 : exp (-(m : ℂ) * (θ : ℂ) * I) * (∑ k : Fin (2 * m + 1), exp ((k.1 : ℂ) * (θ : ℂ) * I) *
   (((1 - (((k.1 : ℤ) - (m : ℤ)).natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ψ in (0 : ℝ)..2 * Real.pi,
     exp (-(((k.1 : ℤ) - (m : ℤ) : ℤ) : ℂ) * (ψ : ℂ) * I) * f (x, d3 ψ) a b))) =
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∑ j ∈ Icc (-(m : ℤ)) (m : ℤ), ∫ ψ in (0 : ℝ)..2 * Real.pi,
    ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
     exp ((j : ℂ) * ((θ - ψ : ℝ) : ℂ) * I) * f (x, d3 ψ) a b :=
  (congrArg (_ * ·) (sCg rfl fun k _ => by
   simp only [Int.cast_sub, Int.cast_natCast])).trans hlhs
 refine hlhs0.trans ?_; congr 1
 have hcf : Continuous fun ψ : ℝ => f (x, d3 ψ) a b :=
  (cAA a b).comp (f.continuous.comp (cK.prodMk g7))
 have hcexp : ∀ j : ℤ, Continuous fun ψ : ℝ => ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
   exp ((j : ℂ) * ((θ - ψ : ℝ) : ℂ) * I) := fun j =>
  cK.mul (continuous_exp.comp ((cK.mul (cOR.comp (cK.sub continuous_id))).mul cK))
 have hint : (∑ j ∈ Icc (-(m : ℤ)) (m : ℤ), ∫ ψ in (0 : ℝ)..2 * Real.pi,
  ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
   exp ((j : ℂ) * ((θ - ψ : ℝ) : ℂ) * I) * f (x, d3 ψ) a b) =
  ∫ ψ in (0 : ℝ)..2 * Real.pi, ∑ j ∈ Icc (-(m : ℤ)) (m : ℤ),
   ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
    exp ((j : ℂ) * ((θ - ψ : ℝ) : ℂ) * I) * f (x, d3 ψ) a b :=
  (iFS fun j _ => ((hcexp j).mul hcf).intervalIntegrable _ _).symm
 rw [hint]
 have hker : (∫ ψ in (0 : ℝ)..2 * Real.pi, ∑ j ∈ Icc (-(m : ℤ)) (m : ℤ),
  ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
   exp ((j : ℂ) * ((θ - ψ : ℝ) : ℂ) * I) * f (x, d3 ψ) a b) =
  ∫ ψ in (0 : ℝ)..2 * Real.pi, (i1 m (θ - ψ) : ℂ) * f (x, d3 ψ) a b :=
  iCg fun ψ _ => by rw [← sum_mul, ← s5]
 rw [hker]
 have hsub := intervalIntegral.integral_comp_sub_left
  (fun ψ : ℝ => (i1 m (θ - ψ) : ℂ) * f (x, d3 ψ) a b) θ (a := 0) (b := 2 * Real.pi)
 have hshift := (hper a b).intervalIntegral_add_eq (θ - 2 * Real.pi) 0
 simp only [sub_add_cancel, zero_add, sub_zero] at hsub hshift
 rw [← hshift, ← hsub]; congr 1; funext φ; ring_nf
lemma v5 {X : Type} [TS X] [CS X] {n : ℕ} (f : C(X × S1, Q_ n)) {ε : ℝ} (hε : 0 < ε) :
 ∃ m : ℕ, ∀ x u, a9 (b9 f m x u - f (x, u)) < ε := by
 by_cases hne : Nonempty X
 swap
 · exact ⟨0, fun x => fEl (hne ⟨x⟩)⟩
 have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ q : X × S1, a9 (f q) ≤ M := by
  have hc : IsCompact (sR_ fun q : X × S1 => a9 (f q)) :=
   isCompact_range (f := fun q : X × S1 => a9 (f q)) (g5 f.continuous)
  obtain ⟨q₀⟩ : Nonempty (X × S1) := ⟨⟨Classical.choice hne, d3 0⟩⟩
  exact ⟨sSup (sR_ fun q => a9 (f q)), le_trans (g1 (f q₀)) (le_csSup hc.bddAbove ⟨q₀, rfl⟩),
   fun q => le_csSup hc.bddAbove ⟨q, rfl⟩⟩
 obtain ⟨M, hM0, hMle⟩ := hM
 have hδ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi / 2 ∧
  ∀ (x : X) (θ : ℝ), θ ∈ Set.Icc (-Real.pi) Real.pi → ∀ φ : ℝ, |φ| ≤ δ →
   a9 (f (x, d3 (θ - φ)) - f (x, d3 θ)) ≤ ε / 2 := by
  let g : (X × ℝ) × ℝ → ℝ := fun p => a9 (f (p.1.1, d3 (p.1.2 - p.2)) - f (p.1.1, d3 p.1.2))
  have hg1 : Continuous fun p : (X × ℝ) × ℝ => f (p.1.1, d3 (p.1.2 - p.2)) :=
   f.continuous.comp ((c1_.comp c1_).prodMk (g7.comp ((c2_.comp c1_).sub c2_)))
  have hg2 : Continuous fun p : (X × ℝ) × ℝ => f (p.1.1, d3 p.1.2) :=
   f.continuous.comp ((c1_.comp c1_).prodMk (g7.comp (c2_.comp c1_)))
  have hg : Continuous g := g5 (hg1.sub hg2)
  have hloc : ∀ p : X × ℝ, ∃ (U : Set X) (η : ℝ), IsOpen U ∧ p.1 ∈ U ∧ 0 < η ∧
   ∀ x ∈ U, ∀ θ : ℝ, |θ - p.2| < η → ∀ φ : ℝ, |φ| < η → g ((x, θ), φ) < ε / 2 := fun p => by
   have h0 : g (p, 0) < ε / 2 := by simp [g, sub_self, x9]; linarith
   obtain ⟨W, V, hW, hV, hpW, h0V, hWV⟩ :=
    isOpen_prod_iff.mp (hg.isOpen_preimage _ (isOpen_Iio (a := ε / 2))) p 0 h0
   obtain ⟨U, T, hU, hT, hpU, hpT, hUT⟩ := isOpen_prod_iff.mp hW p.1 p.2 hpW
   obtain ⟨η₁, hη₁, hb₁⟩ := Metric.isOpen_iff.mp hT p.2 hpT
   obtain ⟨η₂, hη₂, hb₂⟩ := Metric.isOpen_iff.mp hV 0 h0V
   refine ⟨U, min η₁ η₂ / 2, hU, hpU, by positivity, fun x hx θ hθ φ hφ =>
    hWV ⟨hUT ⟨hx, hb₁ (by rw [Metric.mem_ball, Real.dist_eq]; linarith [min_le_left η₁ η₂])⟩,
     hb₂ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [min_le_right η₁ η₂])⟩⟩
  choose U η hUo hpU hη hUη using hloc
  have hK : IsCompact ((sUn : Set X) ×ˢ Set.Icc (-Real.pi) Real.pi) :=
   isCompact_univ.prod isCompact_Icc
  obtain ⟨G, hG⟩ := hK.elim_finite_subcover
   (fun p : X × ℝ => U p ×ˢ Metric.ball p.2 (η p / 2))
   (fun p => (hUo p).prod Metric.isOpen_ball)
   (fun p _ => Set.mem_iUnion.mpr ⟨p, hpU p, Metric.mem_ball_self (by linarith [hη p])⟩)
  obtain ⟨x₀⟩ := hne
  have hGne : G.Nonempty := by
   have hm := hG (show (x₀, (0 : ℝ)) ∈ (sUn : Set X) ×ˢ Set.Icc (-Real.pi) Real.pi from
    ⟨sMU x₀, by linarith [pi_pos], by linarith [pi_pos]⟩)
   simp only [Set.mem_iUnion] at hm; obtain ⟨p, hp, _⟩ := hm; exact ⟨p, hp⟩
  let δ₀ := G.inf' hGne fun p => η p / 4
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hGne).mpr fun p _ => by linarith [hη p]
  refine ⟨min (Real.pi / 2) δ₀, lt_min (by positivity) hδ₀, min_le_left _ _, fun x θ hθ φ hφ => ?_⟩
  have hm := hG (show (x, θ) ∈ (sUn : Set X) ×ˢ Set.Icc (-Real.pi) Real.pi from ⟨sMU x, hθ⟩)
  simp only [Set.mem_iUnion] at hm; obtain ⟨p, hpG, hxU, hθp⟩ := hm
  rw [Metric.mem_ball, Real.dist_eq] at hθp
  have hle : min (Real.pi / 2) δ₀ ≤ η p / 4 :=
   le_trans (min_le_right _ _) (Finset.inf'_le (fun q => η q / 4) hpG)
  exact (hUη p x hxU θ (by linarith [hη p]) φ (by linarith [hη p])).le
 obtain ⟨δ, hδ0, hδpi, hδb⟩ := hδ
 have hsin : 0 < sin (δ / 2) ^ 2 :=
  sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
 obtain ⟨m, hm⟩ := exists_nat_gt ((2 * M) / ((ε / 2) * sin (δ / 2) ^ 2)); refine ⟨m, fun x u => ?_⟩
 obtain ⟨θ, hθ, rfl⟩ := G3 u
 have hdiff : b9 f m x (d3 θ) - f (x, d3 θ) =
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ • f2 (fun φ => (i1 m φ : ℂ) • (f (x, d3 (θ - φ)) - f (x, d3 θ))) := by
  rw [C9]; ext a b; simp only [sAp, smA, f2, sEM, mul_sub]
  have hcs : Continuous fun φ : ℝ => f (x, d3 (θ - φ)) a b := (cAA a b).comp
    (f.continuous.comp (cK.prodMk (g7.comp (by fun_prop))))
  have hi1 : IntervalIntegrable (fun φ : ℝ => (i1 m φ : ℂ) * f (x, d3 (θ - φ)) a b)
   MeasureTheory.volume 0 (2 * Real.pi) :=
   ((cOR.comp (l1 m)).mul hcs).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun φ : ℝ => (i1 m φ : ℂ) * f (x, d3 θ) a b)
   MeasureTheory.volume 0 (2 * Real.pi) :=
   ((cOR.comp (l1 m)).mul cK).intervalIntegrable _ _
  have h1 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
   (∫ φ in (0 : ℝ)..2 * Real.pi, (i1 m φ : ℂ)) = 1 := by
   have hor : (∫ φ in (0 : ℝ)..2 * Real.pi, (i1 m φ : ℂ)) =
    ((∫ φ in (0 : ℝ)..2 * Real.pi, i1 m φ : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
   rw [hor]; exact_mod_cast y2 m
  rw [iSb hi1 hi2, mul_sub, iMC, ← mul_assoc, h1, one_mul]
 have htail : (2 * M) * (((m : ℝ) + 1) * sin (δ / 2) ^ 2)⁻¹ < ε / 2 := by
  have hden : 0 < ((m : ℝ) + 1) * sin (δ / 2) ^ 2 := by positivity
  rw [← div_eq_mul_inv, div_lt_iff₀ hden]
  have hlt : 2 * M < (m : ℝ) * ((ε / 2) * sin (δ / 2) ^ 2) := (div_lt_iff₀ (by positivity)).mp hm
  nlinarith [hε, hsin]
 have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
  a9 ((i1 m φ : ℂ) • (f (x, d3 (θ - φ)) - f (x, d3 θ))) ≤
   (ε / 2) * i1 m φ + (2 * M) * (((m : ℝ) + 1) * sin (δ / 2) ^ 2)⁻¹ := fun φ hφ => by
  rw [q4, Complex.norm_real, Real.norm_of_nonneg (o9 m φ)]; by_cases h1 : φ ≤ δ
  · have hb := hδb x θ hθ φ (by rw [abs_of_nonneg hφ.1]; exact h1)
    have hnn : 0 ≤ (2 * M) * (((m : ℝ) + 1) * sin (δ / 2) ^ 2)⁻¹ := by positivity
    nlinarith [o9 m φ]
  · by_cases h2 : 2 * Real.pi - δ ≤ φ
    · have hper : d3 (θ - φ) = d3 (θ - (φ - 2 * Real.pi)) := sEx (by
       simp only [d3, a6, ofReal_one, one_mul]
       have : ((θ - (φ - 2 * Real.pi) : ℝ) : ℂ) * I =
        ((θ - φ : ℝ) : ℂ) * I + 2 * ↑Real.pi * I := by push_cast; ring
       rw [this, exp_add, Complex.exp_two_pi_mul_I, mul_one])
      rw [hper]
      have hb := hδb x θ hθ (φ - 2 * Real.pi) (by rw [abs_le]; constructor <;> linarith [hφ.2])
      have hnn : 0 ≤ (2 * M) * (((m : ℝ) + 1) * sin (δ / 2) ^ 2)⁻¹ := by positivity
      nlinarith [o9 m φ]
    · have hfk := D1 m hδ0 (by linarith) (by linarith) (by linarith)
      have hmb : a9 (f (x, d3 (θ - φ)) - f (x, d3 θ)) ≤ 2 * M := by
       linarith [z0 (f (x, d3 (θ - φ))) (f (x, d3 θ)), hMle (x, d3 (θ - φ)), hMle (x, d3 θ)]
      have hnn : 0 ≤ (ε / 2) * i1 m φ := mul_nonneg (by linarith) (o9 m φ)
      nlinarith [o9 m φ, g1 (f (x, d3 (θ - φ)) - f (x, d3 θ))]
 have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
 rw [hdiff, q4, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpi.le]
 have hint_le : a9 (f2 (fun φ => (i1 m φ : ℂ) • (f (x, d3 (θ - φ)) - f (x, d3 θ)))) ≤
  ∫ φ in (0 : ℝ)..2 * Real.pi,
   ((ε / 2) * i1 m φ + (2 * M) * (((m : ℝ) + 1) * sin (δ / 2) ^ 2)⁻¹) := by
  have hci : Continuous fun φ : ℝ => (i1 m φ : ℂ) • (f (x, d3 (θ - φ)) - f (x, d3 θ)) :=
   (cOR.comp (l1 m)).smul ((f.continuous.comp (cK.prodMk (g7.comp (by fun_prop)))).sub cK)
  refine le_trans (B0 hci) (intervalIntegral.integral_mono_on hpi.le
    ((g5 hci).intervalIntegrable _ _)
    (((cK.mul (l1 m)).add cK).intervalIntegrable _ _)
    hpt)
 have hrhs : (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..2 * Real.pi,
  ((ε / 2) * i1 m φ + (2 * M) * (((m : ℝ) + 1) * sin (δ / 2) ^ 2)⁻¹)) =
  ε / 2 + (2 * M) * (((m : ℝ) + 1) * sin (δ / 2) ^ 2)⁻¹ := by
  have hia1 : IntervalIntegrable (fun φ : ℝ => (ε / 2) * i1 m φ)
   MeasureTheory.volume 0 (2 * Real.pi) :=
   (cK.mul (l1 m)).intervalIntegrable _ _
  have hia2 : IntervalIntegrable
   (fun _ : ℝ => (2 * M) * (((m : ℝ) + 1) * sin (δ / 2) ^ 2)⁻¹)
   MeasureTheory.volume 0 (2 * Real.pi) := intervalIntegrable_const
  rw [iAd hia1 hia2, iCM, intervalIntegral.integral_const, sub_zero, sEM,
   mul_add, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ (ε / 2), mul_assoc, y2 m,
   mul_one, ← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul]
 calc (2 * Real.pi)⁻¹ * a9 _
       ≤ (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
        ((ε / 2) * i1 m φ + (2 * M) * (((m : ℝ) + 1) * sin (δ / 2) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpi.le)
  _ = ε / 2 + (2 * M) * (((m : ℝ) + 1) * sin (δ / 2) ^ 2)⁻¹ := hrhs
  _ < ε := by linarith
def j9 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (m : ℕ) : Prop :=
 ∀ x u, a9 ((f (x, u) + (1 - P.mt x))⁻¹ * (b9 f m x u - f (x, u))) < 1
lemma i5 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) :
 ∃ m : ℕ, j9 P f m := by
 by_cases hne : Nonempty X
 swap
 · exact ⟨0, fun x => fEl (hne ⟨x⟩)⟩
 have hcm : Continuous fun q : X × S1 => f q + (1 - P.mt q.1) := by fun_prop
 have hcinv : Continuous fun q : X × S1 => a9 ((f q + (1 - P.mt q.1))⁻¹) :=
  g5 (e0 hcm fun q => hf.unit q.1 q.2)
 have hc : IsCompact (sR_ fun q : X × S1 => a9 ((f q + (1 - P.mt q.1))⁻¹)) := isCompact_range hcinv
 let B := max 1 (sSup (sR_ fun q : X × S1 => a9 ((f q + (1 - P.mt q.1))⁻¹)))
 have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
 obtain ⟨m, hm⟩ := v5 f (ε := B⁻¹) (inv_pos.mpr hB); refine ⟨m, fun x u => ?_⟩
 have hle : a9 ((f (x, u) + (1 - P.mt x))⁻¹) ≤ B :=
  le_trans (le_csSup hc.bddAbove ⟨(x, u), rfl⟩) (le_max_right _ _)
 calc a9 ((f (x, u) + (1 - P.mt x))⁻¹ * (b9 f m x u - f (x, u)))
       ≤ a9 ((f (x, u) + (1 - P.mt x))⁻¹) * a9 (b9 f m x u - f (x, u)) := n9 _ _
  _ ≤ B * a9 (b9 f m x u - f (x, u)) := mul_le_mul_of_nonneg_right hle (g1 _)
  _ < B * B⁻¹ := mul_lt_mul_of_pos_left (hm x u) hB
  _ = 1 := mul_inv_cancel₀ hB.ne'
lemma b8 {X : Type} [TS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) {m : ℕ}
 (hm : j9 P f m) : c9 (2 * m) P (c7 f m) := by
 refine ⟨x7 P f hf m, x8 P f hf m, fun x u => ?_⟩
 have hfe : IsUnit (b9 f m x u + (1 - P.mt x)) := by
  rw [show b9 f m x u + (1 - P.mt x) = (f (x, u) + (1 - P.mt x)) + (b9 f m x u - f (x, u)) by abel]
  exact g8 (hf.unit x u) (hm x u)
 have hrew : b3 (2 * m) (c7 f m) x u.1 = u.1 ^ m • b9 f m x u := by
  rw [b9, smul_smul, ← mul_pow, h9 u, one_pow, one_smul]
 rw [hrew]
 exact g3 (P.mt x) (P.im x) u m _ (by rw [b9, mSm, l3 (2 * m) P _ (x7 P f hf m)])
  (by rw [b9, smM, l0 (2 * m) P _ (x8 P f hf m)]) hfe
def d7 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) : K0 X :=
 let m := Classical.choose (i5 P f hf)
 c2 (2 * m) P (c7 f m)
  (b8 P f hf (Classical.choose_spec (i5 P f hf))) -
  (m : ℤ) • P.k
lemma d6 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f)
 (m : ℕ) (hm : j9 P f m) :
 d7 P f hf = c2 (2 * m) P (c7 f m) (b8 P f hf hm) - (m : ℤ) • P.k :=
 t8 P f hf _ _ _ _ (Classical.choose_spec (i5 P f hf)) m (2 * m) (c7 f m) (b8 P f hf hm) hm
lemma p0 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f)
 (r d : ℕ) (c : Fin (d + 1) → C(X, Q_ n)) (hc : c9 d P c)
 (hfc : ∀ x u, f (x, u) = star u.1 ^ r • b3 d c x u.1) :
 d7 P f hf = c2 d P c hc - (r : ℤ) • P.k :=
 t8 P f hf _ _ _ _ (Classical.choose_spec (i5 P f hf))
  r d c hc fun x u => by rw [← hfc, sub_self, mul_zero, x9]; exact zero_lt_one
lemma A3 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) :
 d7 P ⟨fun q => P.mt q.1, P.mt.2.comp c1_⟩ (g6 P) = 0 := by
 have hc : c9 0 P (fun _ => P.mt) :=
  ⟨fun _ x => P.im x, fun _ x => P.im x, fun x _ => by
    simp [b3]⟩
 rw [p0 P _ (g6 P) 0 0 (fun _ => P.mt) hc
  (fun x u => by simp [b3]), C2, Nat.cast_zero, zero_zsmul,
  sub_zero]
lemma C8 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) :
 d7 P ⟨fun q => star q.2.1 • P.mt q.1, by fun_prop⟩ (i8 P) = -P.k := by
 have hc : c9 0 P (fun _ => P.mt) :=
  ⟨fun _ x => P.im x, fun _ x => P.im x, fun x _ => by
    simp [b3]⟩
 rw [p0 P _ (i8 P) 1 0 (fun _ => P.mt) hc
  (fun x u => by simp [b3]), C2, Nat.cast_one, one_zsmul,
  zero_sub]
lemma A0 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) (F : C((uI × X) × S1, Q_ n))
 (hF : a4 (P.pb ⟨snd, c2_⟩) F)
 {f₀ f₁ : C(X × S1, Q_ n)}
 (hf₀ : a4 P f₀) (hf₁ : a4 P f₁)
 (h0 : ∀ x u, f₀ (x, u) = F ((0, x), u)) (h1 : ∀ x u, f₁ (x, u) = F ((1, x), u)) :
 d7 P f₀ hf₀ = d7 P f₁ hf₁ := by
 obtain ⟨m, hm⟩ := i5 (P.pb ⟨snd, c2_⟩) F hF
 have hfp0 : ∀ k x, c7 f₀ m k x = c7 F m k (0, x) := fun k x => by
  ext a b; simp [c7, r1, f2, h0]
 have hfp1 : ∀ k x, c7 f₁ m k x = c7 F m k (1, x) := fun k x => by
  ext a b; simp [c7, r1, f2, h1]
 have hm0 : j9 P f₀ m := fun x u => by
  have hfe0 : b9 f₀ m x u = b9 F m (0, x) u := by simp [b9, b3, hfp0]
  have := hm (0, x) u; dsimp only [a1.pb, ContinuousMap.coe_mk] at this
  rwa [hfe0, h0]
 have hm1 : j9 P f₁ m := fun x u => by
  have hfe1 : b9 f₁ m x u = b9 F m (1, x) u := by simp [b9, b3, hfp1]
  have := hm (1, x) u; dsimp only [a1.pb, ContinuousMap.coe_mk] at this
  rwa [hfe1, h1]
 have hpoly := b8 (P.pb ⟨snd, c2_⟩) F hF hm; have hhom := v8 (2 * m) P (c7 F m) hpoly
 have he0 : c2 (2 * m) P (c7 f₀ m) (b8 P f₀ hf₀ hm0) =
  c2 (2 * m) P (fun k => ⟨fun x => c7 F m k (0, x), by fun_prop⟩)
   ⟨fun k x => hpoly.cL k (0, x), fun k x => hpoly.cR k (0, x),
     fun x u => hpoly.unit (0, x) u⟩ := by
  congr 1; funext k; exact ContinuousMap.ext (hfp0 k)
 have he1 : c2 (2 * m) P (c7 f₁ m) (b8 P f₁ hf₁ hm1) =
  c2 (2 * m) P (fun k => ⟨fun x => c7 F m k (1, x), by fun_prop⟩)
   ⟨fun k x => hpoly.cL k (1, x), fun k x => hpoly.cR k (1, x),
     fun x u => hpoly.unit (1, x) u⟩ := by
  congr 1; funext k; exact ContinuousMap.ext (hfp1 k)
 rw [d6 P f₀ hf₀ m hm0, d6 P f₁ hf₁ m hm1, he0, he1, hhom]
lemma C7 {X : Type} [TS X] [CS X] {n₁ n₂ : ℕ}
 (P₁ : a1 X n₁) (f₁ : C(X × S1, Q_ (n₁))) (hf₁ : a4 P₁ f₁)
 (P₂ : a1 X n₂) (f₂ : C(X × S1, Q_ (n₂))) (hf₂ : a4 P₂ f₂)
 (f : C(X × S1, Q_ (n₁ + n₂)))
 (hf : a4 (P₁.ds P₂) f)
 (hff : ∀ x u, f (x, u) = a0 (f₁ (x, u)) 0 0 (f₂ (x, u))) :
 d7 (P₁.ds P₂) f hf = d7 P₁ f₁ hf₁ + d7 P₂ f₂ hf₂ := by
 obtain ⟨m, hm⟩ := i5 (P₁.ds P₂) f hf
 have hblk : ∀ k x, c7 f m k x =
  a0 (c7 f₁ m k x) 0 0 (c7 f₂ m k x) := fun k x => by
  ext a b; obtain ⟨s, rfl⟩ := sSj a; obtain ⟨t, rfl⟩ := sSj b
  cases s <;> cases t <;> simp [c7, r1, f2, hff, a0]
 have hfe : ∀ x u, b9 f m x u - f (x, u) =
  a0 (b9 f₁ m x u - f₁ (x, u)) 0 0 (b9 f₂ m x u - f₂ (x, u)) :=
  fun x u => by
   ext a b; obtain ⟨s, rfl⟩ := sSj a; obtain ⟨t, rfl⟩ := sSj b
   cases s <;> cases t <;> simp [b9, b3, hblk, hff, a0, suA]
 have hinv : ∀ x u, (f (x, u) + (1 - (P₁.ds P₂).mt x))⁻¹ =
  a0 ((f₁ (x, u) + (1 - P₁.mt x))⁻¹) 0 0 ((f₂ (x, u) + (1 - P₂.mt x))⁻¹) :=
  fun x u => by
   have hM : f (x, u) + (1 - (P₁.ds P₂).mt x) =
    a0 (f₁ (x, u) + (1 - P₁.mt x)) 0 0 (f₂ (x, u) + (1 - P₂.mt x)) := by
    ext a b; obtain ⟨s, rfl⟩ := sSj a; obtain ⟨t, rfl⟩ := sSj b
    cases s <;> cases t <;> (simp [hff, a1.ds, a0, oAp, Fin.ext_iff]; try omega)
   have hmul : (f (x, u) + (1 - (P₁.ds P₂).mt x)) *
    a0 ((f₁ (x, u) + (1 - P₁.mt x))⁻¹) 0 0 ((f₂ (x, u) + (1 - P₂.mt x))⁻¹) = 1 := by
    rw [hM, a5]
    simp only [ mul_nonsing_inv _ ((iUd _).mp (hf₁.unit x u)),
     mul_nonsing_inv _ ((iUd _).mp (hf₂.unit x u))]
    ext a b; obtain ⟨s, rfl⟩ := sSj a; obtain ⟨t, rfl⟩ := sSj b
    cases s <;> cases t <;> (simp [a0, oAp, Fin.ext_iff]; try omega)
   calc _ = _ * ((f (x, u) + (1 - (P₁.ds P₂).mt x)) * _) := by rw [hmul, mul_one]
    _ = _ := by
     rw [← mA, nonsing_inv_mul _ ((iUd _).mp (hf.unit x u)), one_mul]
 have hnorm_blk : ∀ (A : Q_ (n₁)) (B : Q_ (n₂)),
  a9 (a0 A 0 0 B) = a9 A + a9 B := fun A B => by
  unfold a9
  simp only [← fS.sum_comp, sST, a0, rAp, bAp, eSA, fB1, fB2, fB3,
   fB4, zAp, norm_zero, sum_const_zero,
   add_zero, zero_add]
 have hsplit : ∀ x u, a9 ((f₁ (x, u) + (1 - P₁.mt x))⁻¹ * (b9 f₁ m x u - f₁ (x, u))) +
  a9 ((f₂ (x, u) + (1 - P₂.mt x))⁻¹ * (b9 f₂ m x u - f₂ (x, u))) < 1 :=
  fun x u => by
   have h := hm x u
   have hbm : (f (x, u) + (1 - (P₁.ds P₂).mt x))⁻¹ * (b9 f m x u - f (x, u)) =
    a0 ((f₁ (x, u) + (1 - P₁.mt x))⁻¹ * (b9 f₁ m x u - f₁ (x, u))) 0 0
     ((f₂ (x, u) + (1 - P₂.mt x))⁻¹ * (b9 f₂ m x u - f₂ (x, u))) := by
    rw [hinv, hfe, a5]; simp
   rwa [hbm, hnorm_blk] at h
 have hm1 : j9 P₁ f₁ m := fun x u =>
  by linarith [hsplit x u, g1 ((f₂ (x, u) + (1 - P₂.mt x))⁻¹ * (b9 f₂ m x u - f₂ (x, u)))]
 have hm2 : j9 P₂ f₂ m := fun x u =>
  by linarith [hsplit x u, g1 ((f₁ (x, u) + (1 - P₁.mt x))⁻¹ * (b9 f₁ m x u - f₁ (x, u)))]
 have hds := E5 (2 * m) P₁ (c7 f₁ m) (b8 P₁ f₁ hf₁ hm1) P₂ (c7 f₂ m) (b8 P₂ f₂ hf₂ hm2)
  ⟨fun k x => by simpa [← hblk k x] using x7 _ f hf m k x,
    fun k x => by simpa [← hblk k x] using x8 _ f hf m k x,
    fun x u => by
     simpa [b3, ← hblk] using (b8 _ f hf hm).unit x u⟩
 have hpeq : c2 (2 * m) (P₁.ds P₂) (c7 f m) (b8 _ f hf hm) =
  c2 (2 * m) P₁ (c7 f₁ m) (b8 P₁ f₁ hf₁ hm1) + c2 (2 * m) P₂ (c7 f₂ m) (b8 P₂ f₂ hf₂ hm2) := by
  rw [← hds]; congr 1; funext k; exact ContinuousMap.ext (hblk k)
 rw [d6 _ f hf m hm, d6 P₁ f₁ hf₁ m hm1, d6 P₂ f₂ hf₂ m hm2, hpeq, a1.k0_dsum, zsmul_add]; abel
lemma z6 {X : Type} [TS X] {n₁ n₂ : ℕ} (f : C(X × S1, Q_ (n₁))) (g : C(X × S1, Q_ (n₂)))
 (u₁ : C(X, M_ (n₁) (n₂))) (v₂ : C(X, M_ (n₂) (n₁)))
 (hfg : ∀ x u, g (x, u) = v₂ x * f (x, u) * u₁ x) (m : ℕ) (k : Fin (2 * m + 1)) (x : X) :
 c7 g m k x = v₂ x * c7 f m k x * u₁ x := by
 let j : ℤ := (k.1 : ℤ) - (m : ℤ); let w : ℂ := ((1 - (j.natAbs : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ)
 let c₀ : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹
 change w • (c₀ • f2 (fun θ => exp (-(j : ℂ) * (θ : ℂ) * I) • g (x, d3 θ))) =
  v₂ x * (w • (c₀ • f2 (fun θ => exp (-(j : ℂ) * (θ : ℂ) * I) • f (x, d3 θ)))) * u₁ x
 rw [mSm, smM, mSm, smM]; refine congrArg (w • ·) (congrArg (c₀ • ·) ?_)
 have hce : Continuous fun θ : ℝ => exp (-(j : ℂ) * (θ : ℂ) * I) :=
  continuous_exp.comp ((cK.mul cOR).mul cK)
 have hcf : Continuous fun θ : ℝ => exp (-(j : ℂ) * (θ : ℂ) * I) • f (x, d3 θ) :=
  hce.smul (f.continuous.comp ((cK : Continuous fun _ : ℝ => x).prodMk g7))
 rw [← j2 (v₂ x) hcf, ← j0 (i0 cK hcf) (u₁ x)]; congr 1; ext θ; rw [mSm, smM, hfg]
lemma q6 {Y : Type} [TS Y] [CS Y]
 {φ : Y → ℝ} (hφ : Continuous φ) : ∃ B : ℝ, 0 < B ∧ ∀ y : Y, φ y ≤ B :=
 ⟨max 1 (sSup (sR_ φ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y =>
   le_trans (le_csSup (isCompact_range hφ).bddAbove ⟨y, rfl⟩) (le_max_right _ _)⟩
lemma D2 {X : Type} [TS X] {n₁ n₂ : ℕ} (f : C(X × S1, Q_ (n₁))) (g : C(X × S1, Q_ (n₂)))
 (u₁ : C(X, M_ (n₁) (n₂))) (v₂ : C(X, M_ (n₂) (n₁)))
 (hfg : ∀ x u, g (x, u) = v₂ x * f (x, u) * u₁ x) (m : ℕ) (x : X) (u : S1) :
 b9 g m x u = v₂ x * b9 f m x u * u₁ x := by
 unfold b9 b3; rw [mSm, smM, mSu, suM]; refine congrArg _ (sCg rfl fun k _ => ?_)
 rw [z6 f g u₁ v₂ hfg m k x, mSm, smM]
lemma z8 {n₁ n₂ : ℕ} (M : M_ (n₂) (n₁)) (D : Q_ (n₁)) (U : M_ (n₁) (n₂)) {B : ℝ}
 (hB : 0 < B) (hle : a9 M * a9 U ≤ B) (hd : a9 D < B⁻¹) :
 a9 (M * D * U) < 1 := by
 have h1 : a9 (M * D * U) ≤ (a9 M * a9 U) * a9 D := by
  have a := n9 (M * D) U; have b := mul_le_mul_of_nonneg_right (n9 M D) (g1 U); linarith
 have h2 : (a9 M * a9 U) * a9 D ≤ B * a9 D := mul_le_mul_of_nonneg_right hle (g1 D)
 have h3 : B * a9 D < 1 := by
  have := mul_lt_mul_of_pos_left hd hB; rwa [mul_inv_cancel₀ hB.ne'] at this
 exact lt_of_le_of_lt (le_trans h1 h2) h3
lemma w4 {X : Type} [TS X] [CS X] {n₁ n₂ : ℕ} (P : a1 X n₁) (f : C(X × S1, Q_ (n₁))) (hf : a4 P f)
 (Q : a1 X n₂) (g : C(X × S1, Q_ (n₂))) (hg : a4 Q g)
 (u₁ : C(X, M_ (n₁) (n₂))) (v₂ : C(X, M_ (n₂) (n₁)))
 (hfg : ∀ x u, g (x, u) = v₂ x * f (x, u) * u₁ x) :
 ∃ m : ℕ, j9 P f m ∧ j9 Q g m := by
 have hcgm : Continuous fun q : X × S1 => (g q + (1 - Q.mt q.1))⁻¹ :=
  e0 (g.2.add (cK.sub (Q.mt.2.comp c1_))) fun q => hg.unit q.1 q.2
 have hcfm : Continuous fun q : X × S1 => (f q + (1 - P.mt q.1))⁻¹ :=
  e0 (f.2.add (cK.sub (P.mt.2.comp c1_))) fun q => hf.unit q.1 q.2
 obtain ⟨B₁, hB₁, hle₁⟩ := q6 (g5 hcfm)
 obtain ⟨B₂, hB₂, hle₂⟩ := q6 ((g5 (i0 hcgm (v₂.2.comp c1_))).mul (g5 (u₁.2.comp c1_)))
 let B : ℝ := max B₁ B₂; have hB : 0 < B := lt_of_lt_of_le hB₁ (le_max_left _ _)
 obtain ⟨m, hm⟩ := v5 f (ε := B⁻¹) (inv_pos.mpr hB); refine ⟨m, fun x u => ?_, fun x u => ?_⟩
 · have h3 : B * a9 (b9 f m x u - f (x, u)) < 1 := by
    have := mul_lt_mul_of_pos_left (hm x u) hB; rwa [mul_inv_cancel₀ hB.ne'] at this
   exact lt_of_le_of_lt (le_trans (n9 _ _)
    (mul_le_mul_of_nonneg_right (le_trans (hle₁ (x, u)) (le_max_left _ _)) (g1 _))) h3
 · have hsub : b9 g m x u - g (x, u) = v₂ x * (b9 f m x u - f (x, u)) * u₁ x := by
    rw [D2 f g u₁ v₂ hfg m x u, hfg, ← Matrix.sub_mul, ← Matrix.mul_sub]
   rw [hsub, ← mA, ← mA]
   exact z8 ((g (x, u) + (1 - Q.mt x))⁻¹ * v₂ x) (b9 f m x u - f (x, u)) (u₁ x) hB
    (le_trans (hle₂ (x, u)) (le_max_right _ _)) (hm x u)
lemma x4 {X : Type} [TS X] [CS X] {n₁ n₂ : ℕ} (P : a1 X n₁) (f : C(X × S1, Q_ (n₁))) (hf : a4 P f)
 (Q : a1 X n₂) (g : C(X × S1, Q_ (n₂))) (hg : a4 Q g)
 (u₁ u₂ : C(X, M_ (n₁) (n₂))) (v₁ v₂ : C(X, M_ (n₂) (n₁)))
 (huv₁ : ∀ x, u₁ x * v₁ x = P.mt x) (hvu₁ : ∀ x, v₁ x * u₁ x = Q.mt x)
 (hv₁L : ∀ x, Q.mt x * v₁ x = v₁ x) (hv₁R : ∀ x, v₁ x * P.mt x = v₁ x)
 (huv₂ : ∀ x, u₂ x * v₂ x = P.mt x) (hvu₂ : ∀ x, v₂ x * u₂ x = Q.mt x)
 (hv₂R : ∀ x, v₂ x * P.mt x = v₂ x)
 (hfg : ∀ x u, g (x, u) = v₂ x * f (x, u) * u₁ x) :
 d7 P f hf = d7 Q g hg := by
 obtain ⟨m, hmf, hmg⟩ := w4 P f hf Q g hg u₁ v₂ hfg; have hfp := z6 f g u₁ v₂ hfg m
 have hPQ : P.k = Q.k := (a2.uv u₁ v₁ huv₁ hvu₁).ke; have h1 := d6 P f hf m hmf
 have h2 := d6 Q g hg m hmg
 have h3 := y6 (2 * m) P (c7 f m) (b8 P f hf hmf) Q (c7 g m) (b8 Q g hg hmg)
  u₁ u₂ v₁ v₂ huv₁ hvu₁ hv₁L hv₁R huv₂ hvu₂ hv₂R hfp
 rw [h1, h2, h3, hPQ]
lemma y0 {X : Type} [TS X] [CS X] {n : ℕ} (m : ℕ) (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f)
 (g : C(X × S1, Q_ n)) (hg : a4 P g)
 (hgf : ∀ x u, g (x, u) = star u.1 ^ m • f (x, u)) :
 (b4 P g hg).k = (b4 P f hf).k + (m : ℤ) • (K0.mp ⟨fst, c1_⟩ P.k * K0.mp ⟨snd, c2_⟩ xS2) := by
 induction m generalizing g with
 | zero =>
   rw [i6 P hg hf (fun q => by simp [hgf q.1 q.2]), Nat.cast_zero, zero_zsmul, add_zero]
 | succ m ih =>
   let gm : C(X × S1, Q_ n) := ⟨fun q => star q.2.1 ^ m • f q, by fun_prop⟩
   have hgm : a4 P gm :=
    ⟨fun x u => by
      change P.mt x * (star u.1 ^ m • f (x, u)) = star u.1 ^ m • f (x, u); rw [mSm, hf.left],
      fun x u => by
       change (star u.1 ^ m • f (x, u)) * P.mt x = star u.1 ^ m • f (x, u); rw [smM, hf.right],
      fun x u => by
       change IsUnit (star u.1 ^ m • f (x, u) + (1 - P.mt x))
       have hst : IsUnit (star u.1 ^ m • P.mt x + (1 - P.mt x)) :=
        iUE.mpr ⟨u.1 ^ m • P.mt x + (1 - P.mt x),
         by
          have h1 : star u.1 ^ m * u.1 ^ m = 1 := by rw [← mul_pow, j4 u, one_pow]
          have h2 : u.1 ^ m * star u.1 ^ m = 1 := by rw [← mul_pow, h9 u, one_pow]
          simp only [add_mul, mul_add, smM, mSm, smul_smul, h2,
           one_smul, mul_sub, sub_mul, mul_one, one_mul, P.im x]; abel,
         by
          have h1 : star u.1 ^ m * u.1 ^ m = 1 := by rw [← mul_pow, j4 u, one_pow]
          have h2 : u.1 ^ m * star u.1 ^ m = 1 := by rw [← mul_pow, h9 u, one_pow]
          simp only [add_mul, mul_add, smM, mSm, smul_smul, h1,
           one_smul, mul_sub, sub_mul, mul_one, one_mul, P.im x]; abel⟩
       rw [show star u.1 ^ m • f (x, u) + (1 - P.mt x) =
        (star u.1 ^ m • P.mt x + (1 - P.mt x)) * (f (x, u) + (1 - P.mt x)) by
        simp only [add_mul, mul_add, smM, mul_sub, sub_mul, mul_one, one_mul,
         hf.left, P.im x]; abel]
       exact hst.mul (hf.unit x u)⟩
   let sgm : C(X × S1, Q_ n) := ⟨fun q => star q.2.1 • gm q, by fun_prop⟩
   have hgc : ∀ q : X × S1, g q = sgm q := fun q => by
    change g (q.1, q.2) = star q.2.1 • (star q.2.1 ^ m • f (q.1, q.2))
    rw [hgf, pow_succ', smul_smul]
   have hsgm : a4 P sgm :=
    ⟨fun x u => by rw [← hgc (x, u)]; exact hg.left x u,
      fun x u => by rw [← hgc (x, u)]; exact hg.right x u,
      fun x u => by rw [← hgc (x, u)]; exact hg.unit x u⟩
   rw [i6 P hg hsgm hgc, u7 P gm hgm, ih gm hgm (fun _ _ => rfl),
    Nat.cast_succ, add_zsmul, one_zsmul, add_assoc]
lemma z4 {X : Type} [TS X] [CS X] {n : ℕ} (P : a1 X n) (f : C(X × S1, Q_ n)) (hf : a4 P f) :
 (b4 P f hf).k = K0.mp ⟨fst, c1_⟩ P.k - K0.mp ⟨fst, c1_⟩ (d7 P f hf) * K0.mp ⟨snd, c2_⟩ xS2 := by
 obtain ⟨m, hm⟩ := i5 P f hf; have hpoly := b8 P f hf hm
 let g : C(X × S1, Q_ n) := ⟨fun q => b9 f m q.1 q.2, by unfold b9 b3; fun_prop⟩
 let F : C((uI × X) × S1, Q_ n) :=
  ⟨fun r => f (r.1.2, r.2) + (r.1.1.1 : ℂ) • (g (r.1.2, r.2) - f (r.1.2, r.2)), by fun_prop⟩
 have hF : a4 (P.pb ⟨snd, c2_⟩) F := by
  refine ⟨fun p u => ?_, fun p u => ?_, fun p u => ?_⟩
  · change P.mt p.2 * (f (p.2, u) + (p.1.1 : ℂ) • (b9 f m p.2 u - f (p.2, u))) = _
    rw [mul_add, mSm, mul_sub, hf.left, b9, mSm, l3 _ P _ hpoly.cL]; rfl
  · change (f (p.2, u) + (p.1.1 : ℂ) • (b9 f m p.2 u - f (p.2, u))) * P.mt p.2 = _
    rw [add_mul, smM, sub_mul, hf.right, b9, smM, l0 _ P _ hpoly.cR]; rfl
  · change IsUnit (f (p.2, u) + (p.1.1 : ℂ) • (b9 f m p.2 u - f (p.2, u)) +
     (1 - P.mt p.2))
    rw [show f (p.2, u) + (p.1.1 : ℂ) • (b9 f m p.2 u - f (p.2, u)) + (1 - P.mt p.2) =
     (f (p.2, u) + (1 - P.mt p.2)) + (p.1.1 : ℂ) • (b9 f m p.2 u - f (p.2, u)) by abel]
    refine g8 (hf.unit p.2 u) ?_
    rw [mSm, q4, Complex.norm_real, Real.norm_of_nonneg p.1.2.1]
    calc p.1.1 * a9 _ ≤ 1 * a9 _ :=
          mul_le_mul_of_nonneg_right p.1.2.2 (g1 _)
     _ < 1 := by rw [one_mul]; exact hm p.2 u
 have hg : a4 P g :=
  ⟨fun x u => by
    have := hF.left (1, x) u; dsimp only [a1.pb, ContinuousMap.coe_mk] at this
    simpa [F, g] using this,
    fun x u => by
     have := hF.right (1, x) u; dsimp only [a1.pb, ContinuousMap.coe_mk] at this
     simpa [F, g] using this,
    fun x u => by
     have := hF.unit (1, x) u; dsimp only [a1.pb, ContinuousMap.coe_mk] at this
     simpa [F, g] using this⟩
 have hhom := p5 P F hF
 have hc0 : b4 P f hf = b4 P ⟨fun q => F ((0, q.1), q.2), by fun_prop⟩
  ⟨fun x u => hF.left (0, x) u, fun x u => hF.right (0, x) u,
    fun x u => hF.unit (0, x) u⟩ := i6 P _ _ fun q => by simp [F]
 have hc1 : b4 P ⟨fun q => F ((1, q.1), q.2), by fun_prop⟩
  ⟨fun x u => hF.left (1, x) u, fun x u => hF.right (1, x) u,
    fun x u => hF.unit (1, x) u⟩ = b4 P g hg := i6 P _ _ fun q => by simp [F, g]
 rw [hc0, hhom, hc1, y0 m P ⟨fun q => b3 (2 * m) (c7 f m) q.1 q.2.1,
   by unfold b3; fun_prop⟩ hpoly.toCornerLoop g hg (fun _ _ => rfl),
  A5 (2 * m) P (c7 f m) hpoly,
  d6 P f hf m hm, map_sub, map_zsmul, sub_mul, smul_mul_assoc]
 abel
structure e7 {X : Type} [TS X] {m n : ℕ}
 (Q : a1 (X × S2) m) (P : a1 X n) where
 uP : C(X × k8, M_ m n)
 vP : C(X × k8, M_ n m)
 uM : C(X × k8, M_ m n)
 vM : C(X × k8, M_ n m)
 hPuv : ∀ x w, uP (x, w) * vP (x, w) = Q.mt (x, ofC w.1)
 hPvu : ∀ x w, vP (x, w) * uP (x, w) = P.mt x
 hPuR : ∀ x w, uP (x, w) * P.mt x = uP (x, w)
 hPvL : ∀ x w, P.mt x * vP (x, w) = vP (x, w)
 hMuv : ∀ x w, uM (x, w) * vM (x, w) = Q.mt (x, f7 (ofC w.1))
 hMvu : ∀ x w, vM (x, w) * uM (x, w) = P.mt x
 hMuR : ∀ x w, uM (x, w) * P.mt x = uM (x, w)
 hMvL : ∀ x w, P.mt x * vM (x, w) = vM (x, w)
lemma e7.uPL {X : Type} [TS X] {m n : ℕ} {Q : a1 (X × S2) m} {P : a1 X n}
 (T : e7 Q P) (x : X) (w : k8) : Q.mt (x, ofC w.1) * T.uP (x, w) = T.uP (x, w) := by
 rw [← T.hPuv, mA, T.hPvu, T.hPuR]
lemma e7.vPR {X : Type} [TS X] {m n : ℕ} {Q : a1 (X × S2) m} {P : a1 X n}
 (T : e7 Q P) (x : X) (w : k8) : T.vP (x, w) * Q.mt (x, ofC w.1) = T.vP (x, w) := by
 rw [← T.hPuv, ← mA, T.hPvu, T.hPvL]
lemma e7.uML {X : Type} [TS X] {m n : ℕ} {Q : a1 (X × S2) m} {P : a1 X n}
 (T : e7 Q P) (x : X) (w : k8) :
 Q.mt (x, f7 (ofC w.1)) * T.uM (x, w) = T.uM (x, w) := by
 rw [← T.hMuv, mA, T.hMvu, T.hMuR]
lemma e7.vMR {X : Type} [TS X] {m n : ℕ} {Q : a1 (X × S2) m} {P : a1 X n}
 (T : e7 Q P) (x : X) (w : k8) :
 T.vM (x, w) * Q.mt (x, f7 (ofC w.1)) = T.vM (x, w) := by
 rw [← T.hMuv, ← mA, T.hMvu, T.hMvL]
def f6 (u : S1) : k8 := ⟨u.1, u.2.le⟩
def c3 (u : S1) : k8 := ⟨star u.1, by rw [rSt, normSq_conj, u.2]⟩
def e7.loop {X : Type} [TS X] {m n : ℕ} {Q : a1 (X × S2) m} {P : a1 X n}
 (T : e7 Q P) : C(X × S1, Q_ n) :=
 ⟨fun q => T.vM (q.1, c3 q.2) * T.uP (q.1, f6 q.2),
   by
    have h1 : Continuous fun q : X × S1 => T.vM (q.1, c3 q.2) :=
     T.vM.continuous.comp (c1_.prodMk (cSM (by fun_prop) _))
    have h2 : Continuous fun q : X × S1 => T.uP (q.1, f6 q.2) :=
     T.uP.continuous.comp (c1_.prodMk (cSM (by fun_prop) _))
    exact i0 h1 h2⟩
lemma e7.isCorner {X : Type} [TS X] {m n : ℕ} {Q : a1 (X × S2) m}
 {P : a1 X n} (T : e7 Q P) : a4 P T.loop := by
 refine ⟨fun x u => ?_, fun x u => ?_, fun x u => ?_⟩
 · change P.mt x * (T.vM _ * T.uP _) = _; rw [← mA, T.hMvL]; rfl
 · change (T.vM _ * T.uP _) * P.mt x = _; rw [mA, T.hPuR]; rfl
 · let g := T.vP (x, f6 u) * T.uM (x, c3 u)
   have hfg : T.loop (x, u) * g = P.mt x := by
    change T.vM (x, c3 u) * T.uP (x, f6 u) * (T.vP (x, f6 u) * T.uM (x, c3 u)) = P.mt x
    rw [mA (T.vM _), ← mA (T.uP _), T.hPuv]
    change T.vM (x, c3 u) * (Q.mt (x, ofC u.1) * T.uM (x, c3 u)) = P.mt x
    rw [show ofC u.1 = f7 (ofC (c3 u).1) from (B8 u).trans (k9 u).symm, T.uML x (c3 u), T.hMvu]
   have hgf : g * T.loop (x, u) = P.mt x := by
    change T.vP (x, f6 u) * T.uM (x, c3 u) * (T.vM (x, c3 u) * T.uP (x, f6 u)) = P.mt x
    rw [mA (T.vP _), ← mA (T.uM _), T.hMuv]
    change T.vP (x, f6 u) * (Q.mt (x, f7 (ofC (star u.1))) * T.uP (x, f6 u)) = P.mt x
    rw [show f7 (ofC (star u.1)) = ofC (f6 u).1 from
     (k9 u).trans (B8 u).symm, T.uPL x (f6 u), T.hPvu]
   have hgL : P.mt x * g = g := by simp only [g, ← mA, T.hPvL]
   have hgR : g * P.mt x = g := by simp only [g, mA, T.hMuR]
   have hfL : P.mt x * T.loop (x, u) = T.loop (x, u) := by
    change P.mt x * (T.vM _ * T.uP _) = _; rw [← mA, T.hMvL]; rfl
   have hfR : T.loop (x, u) * P.mt x = T.loop (x, u) := by
    change (T.vM _ * T.uP _) * P.mt x = _; rw [mA, T.hPuR]; rfl
   exact iUE.mpr ⟨g + (1 - P.mt x),
    by simp only [add_mul, mul_add, hfg, mul_sub, sub_mul, mul_one, one_mul,
       hfR, hgL, P.im x]; abel,
    by simp only [add_mul, mul_add, hgf, mul_sub, sub_mul, mul_one, one_mul,
       hfL, hgR, P.im x]; abel⟩
lemma e7.exists_std {X : Type} [TS X] [CS X] {m : ℕ} (Q : a1 (X × S2) m) :
 Nonempty (e7 Q (Q.pb ⟨fun x => (x, x6), by fun_prop⟩)) := by
 let P := Q.pb ⟨fun x => (x, x6), by fun_prop⟩
 have hdisk : ∀ (t : uI) (w : k8),
  normSq (((1 - t.1 : ℝ) : ℂ) + (t.1 : ℂ) * w.1) ≤ 1 := fun t w => by
  rw [normSq_eq_norm_sq]
  have hw : ‖w.1‖ ≤ 1 := by nlinarith [norm_nonneg w.1, normSq_eq_norm_sq w.1, w.2]
  have ht0 : 0 ≤ t.1 := t.2.1; have ht1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
  have hn : ‖((1 - t.1 : ℝ) : ℂ) + (t.1 : ℂ) * w.1‖ ≤ 1 := by
   calc ‖((1 - t.1 : ℝ) : ℂ) + (t.1 : ℂ) * w.1‖
         ≤ ‖((1 - t.1 : ℝ) : ℂ)‖ + ‖(t.1 : ℂ)‖ * ‖w.1‖ := by
          simpa [norm_mul] using norm_add_le (((1 - t.1 : ℝ) : ℂ)) ((t.1 : ℂ) * w.1)
    _ = (1 - t.1) + t.1 * ‖w.1‖ := by
     rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
    _ ≤ 1 := by nlinarith
  nlinarith [norm_nonneg (((1 - t.1 : ℝ) : ℂ) + (t.1 : ℂ) * w.1)]
 let _ := hdisk; have hof1 : ofC 1 = x6 := sEx (by simp [ofC, x6]; norm_num)
 have hinv1 : f7 x6 = x6 := sEx (by simp [f7, x6])
 have hcaff : Continuous fun r : uI × (X × k8) =>
  ((1 - r.1.1 : ℝ) : ℂ) + (r.1.1 : ℂ) * r.2.2.1 := by fun_prop
 obtain ⟨vP₀, uP₀, hP0, hP1, _, _, _, _⟩ := a2.of_homotopy
  (Q.pb ⟨fun r : uI × (X × k8) =>
   (r.2.1, ofC (((1 - r.1.1 : ℝ) : ℂ) + (r.1.1 : ℂ) * r.2.2.1)),
   (c1_.comp c2_).prodMk (i4.comp hcaff)⟩)
 obtain ⟨vM₀, uM₀, hM0, hM1, _, _, _, _⟩ := a2.of_homotopy
  (Q.pb ⟨fun r : uI × (X × k8) =>
   (r.2.1, f7 (ofC (((1 - r.1.1 : ℝ) : ℂ) + (r.1.1 : ℂ) * r.2.2.1))),
   (c1_.comp c2_).prodMk (r8.comp (i4.comp hcaff))⟩)
 have hP0' : ∀ x w, vP₀ (x, w) * uP₀ (x, w) = P.mt x := fun x w => by
  simpa [P, a1.pb, hof1] using hP0 (x, w)
 have hP1' : ∀ x w, uP₀ (x, w) * vP₀ (x, w) = Q.mt (x, ofC w.1) := fun x w => by
  simpa [a1.pb] using hP1 (x, w)
 have hM0' : ∀ x w, vM₀ (x, w) * uM₀ (x, w) = P.mt x := fun x w => by
  simpa [P, a1.pb, hof1, hinv1] using hM0 (x, w)
 have hM1' : ∀ x w, uM₀ (x, w) * vM₀ (x, w) = Q.mt (x, f7 (ofC w.1)) := fun x w => by
  simpa [a1.pb] using hM1 (x, w)
 have hcqP : Continuous fun q : X × k8 => (q.1, ofC q.2.1) := c1_.prodMk (i4.comp (cSv.comp c2_))
 have hcqM : Continuous fun q : X × k8 => (q.1, f7 (ofC q.2.1)) := c1_.prodMk (r8.comp
   (i4.comp (cSv.comp c2_)))
 refine ⟨⟨⟨fun q => Q.mt (q.1, ofC q.2.1) * uP₀ q * P.mt q.1,
  i0 (i0 (Q.mt.continuous.comp hcqP) uP₀.2) (P.mt.2.comp c1_)⟩,
  ⟨fun q => P.mt q.1 * vP₀ q * Q.mt (q.1, ofC q.2.1),
    i0 (i0 (by fun_prop) (by fun_prop)) (Q.mt.continuous.comp hcqP)⟩,
  ⟨fun q => Q.mt (q.1, f7 (ofC q.2.1)) * uM₀ q * P.mt q.1,
    i0 (i0 (Q.mt.continuous.comp hcqM) uM₀.2) (P.mt.2.comp c1_)⟩,
  ⟨fun q => P.mt q.1 * vM₀ q * Q.mt (q.1, f7 (ofC q.2.1)),
    i0 (i0 (by fun_prop) (by fun_prop)) (Q.mt.continuous.comp hcqM)⟩,
  fun x w => by
   have h1 : Q.mt (x, ofC w.1) * uP₀ (x, w) * P.mt x * (P.mt x * vP₀ (x, w) * Q.mt (x, ofC w.1)) =
    Q.mt (x, ofC w.1) * (uP₀ (x, w) * (P.mt x * P.mt x) * vP₀ (x, w)) *
     Q.mt (x, ofC w.1) := by simp only [mA]
   dsimp only [ContinuousMap.coe_mk]; rw [h1, P.im x, ← hP0' x w]
   have h2 : uP₀ (x, w) * (vP₀ (x, w) * uP₀ (x, w)) * vP₀ (x, w) =
    (uP₀ (x, w) * vP₀ (x, w)) * (uP₀ (x, w) * vP₀ (x, w)) := by simp only [mA]
   rw [h2, hP1' x w, Q.im, Q.im, Q.im],
  fun x w => by
   have h1 : P.mt x * vP₀ (x, w) * Q.mt (x, ofC w.1) * (Q.mt (x, ofC w.1) * uP₀ (x, w) * P.mt x) =
    P.mt x * (vP₀ (x, w) * (Q.mt (x, ofC w.1) * Q.mt (x, ofC w.1)) * uP₀ (x, w)) *
     P.mt x := by simp only [mA]
   dsimp only [ContinuousMap.coe_mk]; rw [h1, Q.im, ← hP1' x w]
   have h2 : vP₀ (x, w) * (uP₀ (x, w) * vP₀ (x, w)) * uP₀ (x, w) =
    (vP₀ (x, w) * uP₀ (x, w)) * (vP₀ (x, w) * uP₀ (x, w)) := by simp only [mA]
   rw [h2, hP0' x w, P.im x, P.im x, P.im x],
  fun x w => by change _ * _ * P.mt x * P.mt x = _; rw [mA, P.im x]; rfl,
  fun x w => by change P.mt x * (P.mt x * _ * _) = _; rw [← mA, ← mA, P.im x]; rfl,
  fun x w => by
   have h1 : Q.mt (x, f7 (ofC w.1)) * uM₀ (x, w) * P.mt x *
    (P.mt x * vM₀ (x, w) * Q.mt (x, f7 (ofC w.1))) =
    Q.mt (x, f7 (ofC w.1)) * (uM₀ (x, w) * (P.mt x * P.mt x) * vM₀ (x, w)) *
     Q.mt (x, f7 (ofC w.1)) := by simp only [mA]
   dsimp only [ContinuousMap.coe_mk]; rw [h1, P.im x, ← hM0' x w]
   have h2 : uM₀ (x, w) * (vM₀ (x, w) * uM₀ (x, w)) * vM₀ (x, w) =
    (uM₀ (x, w) * vM₀ (x, w)) * (uM₀ (x, w) * vM₀ (x, w)) := by simp only [mA]
   rw [h2, hM1' x w, Q.im, Q.im, Q.im],
  fun x w => by
   have h1 : P.mt x * vM₀ (x, w) * Q.mt (x, f7 (ofC w.1)) *
    (Q.mt (x, f7 (ofC w.1)) * uM₀ (x, w) * P.mt x) =
    P.mt x * (vM₀ (x, w) * (Q.mt (x, f7 (ofC w.1)) * Q.mt (x, f7 (ofC w.1))) *
     uM₀ (x, w)) * P.mt x := by simp only [mA]
   dsimp only [ContinuousMap.coe_mk]; rw [h1, Q.im, ← hM1' x w]
   have h2 : vM₀ (x, w) * (uM₀ (x, w) * vM₀ (x, w)) * uM₀ (x, w) =
    (vM₀ (x, w) * uM₀ (x, w)) * (vM₀ (x, w) * uM₀ (x, w)) := by simp only [mA]
   rw [h2, hM0' x w, P.im x, P.im x, P.im x],
  fun x w => by change _ * _ * P.mt x * P.mt x = _; rw [mA, P.im x]; rfl,
  fun x w => by change P.mt x * (P.mt x * _ * _) = _; rw [← mA, ← mA, P.im x]; rfl⟩⟩
lemma e7.laurentIdx_eq {X : Type} [TS X] [CS X] {m n₁ n₂ : ℕ}
 {Q : a1 (X × S2) m} {P₁ : a1 X n₁} {P₂ : a1 X n₂}
 (T₁ : e7 Q P₁) (T₂ : e7 Q P₂) :
 d7 P₁ T₁.loop T₁.isCorner = d7 P₂ T₂.loop T₂.isCorner := by
 let scaleDisk : uI → k8 → k8 := fun t w =>
  ⟨(t.1 : ℂ) * w.1, by
    rw [normSq_mul, normSq_ofReal]
    have : t.1 * t.1 ≤ 1 := by nlinarith [t.2.1, t.2.2]
    nlinarith [w.2, normSq_nonneg w.1, t.2.1]⟩
 let aP : C(X × k8, M_ (n₂) (n₁)) := ⟨fun q => T₂.vP q * T₁.uP q, by fun_prop⟩
 let bP : C(X × k8, M_ (n₁) (n₂)) := ⟨fun q => T₁.vP q * T₂.uP q, by fun_prop⟩
 let aM : C(X × k8, M_ (n₂) (n₁)) := ⟨fun q => T₂.vM q * T₁.uM q, by fun_prop⟩
 let bM : C(X × k8, M_ (n₁) (n₂)) := ⟨fun q => T₁.vM q * T₂.uM q, by fun_prop⟩
 have haPbP : ∀ x w, aP (x, w) * bP (x, w) = P₂.mt x := fun x w => by
  change T₂.vP _ * T₁.uP _ * (T₁.vP _ * T₂.uP _) = _
  rw [mA (T₂.vP _), ← mA (T₁.uP _), T₁.hPuv, T₂.uPL, T₂.hPvu]
 have hbPaP : ∀ x w, bP (x, w) * aP (x, w) = P₁.mt x := fun x w => by
  change T₁.vP _ * T₂.uP _ * (T₂.vP _ * T₁.uP _) = _
  rw [mA (T₁.vP _), ← mA (T₂.uP _), T₂.hPuv, T₁.uPL, T₁.hPvu]
 have haMbM : ∀ x w, aM (x, w) * bM (x, w) = P₂.mt x := fun x w => by
  change T₂.vM _ * T₁.uM _ * (T₁.vM _ * T₂.uM _) = _
  rw [mA (T₂.vM _), ← mA (T₁.uM _), T₁.hMuv, T₂.uML, T₂.hMvu]
 have hbMaM : ∀ x w, bM (x, w) * aM (x, w) = P₁.mt x := fun x w => by
  change T₁.vM _ * T₂.uM _ * (T₂.vM _ * T₁.uM _) = _
  rw [mA (T₁.vM _), ← mA (T₂.uM _), T₂.hMuv, T₁.uML, T₁.hMvu]
 let F : C((uI × X) × S1, Q_ (n₂)) :=
  ⟨fun r => aM (r.1.2, scaleDisk r.1.1 (c3 r.2)) * T₁.loop (r.1.2, r.2) *
     bP (r.1.2, scaleDisk r.1.1 (f6 r.2)),
    by
     have h1 : Continuous fun r : (uI × X) × S1 => aM (r.1.2, scaleDisk r.1.1 (c3 r.2)) :=
      aM.continuous.comp ((c2_.comp c1_).prodMk (cSM (by dsimp [c3]; fun_prop) _))
     have h2 : Continuous fun r : (uI × X) × S1 => T₁.loop (r.1.2, r.2) := by fun_prop
     have h3 : Continuous fun r : (uI × X) × S1 => bP (r.1.2, scaleDisk r.1.1 (f6 r.2)) :=
      bP.continuous.comp ((c2_.comp c1_).prodMk (cSM (by dsimp [f6]; fun_prop) _))
     exact i0 (i0 h1 h2) h3⟩
 have hF : a4 (P₂.pb ⟨snd, c2_⟩) F := by
  refine ⟨fun p u => ?_, fun p u => ?_, fun p u => ?_⟩
  · change P₂.mt p.2 * (T₂.vM _ * T₁.uM _ * T₁.loop (p.2, u) * _) = _
    simp only [← mA, T₂.hMvL]; try rfl
  · dsimp only [F, aM, bP, a1.pb, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    simp only [mA]; rw [T₂.hPuR p.2]
  · obtain ⟨gL, gR, fg, gf⟩ := T₁.isCorner.cp p.2 u
    let G := aP (p.2, scaleDisk p.1 (f6 u)) * T₁.isCorner.ci (p.2, u) *
     bM (p.2, scaleDisk p.1 (c3 u))
    have hFG : F (p, u) * G = P₂.mt p.2 := by
     change aM _ * T₁.loop (p.2, u) * bP _ * (aP _ * T₁.isCorner.ci (p.2, u) * bM _) = _
     have : bP (p.2, scaleDisk p.1 (f6 u)) * aP (p.2, scaleDisk p.1 (f6 u)) = P₁.mt p.2 := hbPaP _ _
     let wP := scaleDisk p.1 (f6 u); let wM := scaleDisk p.1 (c3 u)
     calc aM (p.2, wM) * T₁.loop (p.2, u) * bP (p.2, wP) *
           (aP (p.2, wP) * T₁.isCorner.ci (p.2, u) * bM (p.2, wM))
           = aM (p.2, wM) * (T₁.loop (p.2, u) * (bP (p.2, wP) * aP (p.2, wP)) *
            T₁.isCorner.ci (p.2, u)) * bM (p.2, wM) := by simp only [mA]
      _ = aM _ * P₁.mt p.2 * bM _ := by rw [this, T₁.isCorner.right, fg, mA]
      _ = P₂.mt p.2 := by
       have haR : aM (p.2, scaleDisk p.1 (c3 u)) * P₁.mt p.2 =
        aM (p.2, scaleDisk p.1 (c3 u)) := by
        change T₂.vM _ * T₁.uM _ * P₁.mt p.2 = _; rw [mA, T₁.hMuR]; try rfl
       rw [haR, haMbM]
    have hGF : G * F (p, u) = P₂.mt p.2 := by
     change aP _ * T₁.isCorner.ci (p.2, u) * bM _ * (aM _ * T₁.loop (p.2, u) * bP _) = _
     let wP := scaleDisk p.1 (f6 u); let wM := scaleDisk p.1 (c3 u)
     calc aP (p.2, wP) * T₁.isCorner.ci (p.2, u) * bM (p.2, wM) *
           (aM (p.2, wM) * T₁.loop (p.2, u) * bP (p.2, wP))
           = aP (p.2, wP) * (T₁.isCorner.ci (p.2, u) * (bM (p.2, wM) * aM (p.2, wM)) *
            T₁.loop (p.2, u)) * bP (p.2, wP) := by simp only [mA]
      _ = aP _ * P₁.mt p.2 * bP _ := by rw [hbMaM, gR, gf, mA]
      _ = P₂.mt p.2 := by
       have haR : aP (p.2, scaleDisk p.1 (f6 u)) * P₁.mt p.2 =
        aP (p.2, scaleDisk p.1 (f6 u)) := by
        change T₂.vP _ * T₁.uP _ * P₁.mt p.2 = _; rw [mA, T₁.hPuR]; try rfl
       rw [haR, haPbP]
    have hGL : P₂.mt p.2 * G = G := by
     dsimp only [G, aP, bM, ContinuousMap.coe_mk]; simp only [← mA, T₂.hPvL p.2]
    have hGR : G * P₂.mt p.2 = G := by
     dsimp only [G, aP, bM, ContinuousMap.coe_mk]; simp only [mA, T₂.hMuR p.2]
    have hFL : P₂.mt p.2 * F (p, u) = F (p, u) := by
     dsimp only [F, aM, bP, ContinuousMap.coe_mk]; simp only [← mA, T₂.hMvL]
    have hFR : F (p, u) * P₂.mt p.2 = F (p, u) := by
     dsimp only [F, aM, bP, ContinuousMap.coe_mk]; simp only [mA, T₂.hPuR]
    change IsUnit (F (p, u) + (1 - P₂.mt p.2))
    exact iUE.mpr ⟨G + (1 - P₂.mt p.2),
     by simp only [Matrix.add_mul, Matrix.mul_add, hFG, Matrix.mul_sub, Matrix.sub_mul,
        mO, oM, hFR, hGL, P₂.im p.2]; abel,
     by simp only [Matrix.add_mul, Matrix.mul_add, hGF, Matrix.mul_sub, Matrix.sub_mul,
        mO, oM, hFL, hGR, P₂.im p.2]; abel⟩
 let d0 : k8 := ⟨0, by simp⟩
 let f₀ : C(X × S1, Q_ (n₂)) := ⟨fun q => F ((0, q.1), q.2), by fun_prop⟩
 have hf₀ : a4 P₂ f₀ :=
  ⟨fun x u => hF.left (0, x) u, fun x u => hF.right (0, x) u, fun x u => hF.unit (0, x) u⟩
 have h1 : ∀ x u, T₂.loop (x, u) = F ((1, x), u) := fun x u => by
  have hs1 : scaleDisk 1 (c3 u) = c3 u := sEx (by simp [scaleDisk])
  have hs2 : scaleDisk 1 (f6 u) = f6 u := sEx (by simp [scaleDisk])
  change T₂.vM (x, c3 u) * T₂.uP (x, f6 u) =
   aM (x, scaleDisk 1 (c3 u)) * (T₁.vM (x, c3 u) * T₁.uP (x, f6 u)) * bP (x, scaleDisk 1 (f6 u))
  rw [hs1, hs2]; change _ = T₂.vM _ * T₁.uM _ * (T₁.vM _ * T₁.uP _) * (T₁.vP _ * T₂.uP _)
  have hm : T₂.vM (x, c3 u) * (T₁.uM (x, c3 u) * T₁.vM (x, c3 u)) =
   T₂.vM (x, c3 u) := by rw [T₁.hMuv, T₂.vMR]
  have hp : (T₁.uP (x, f6 u) * T₁.vP (x, f6 u)) * T₂.uP (x, f6 u) =
   T₂.uP (x, f6 u) := by rw [T₁.hPuv, T₂.uPL]
  calc T₂.vM _ * T₂.uP _
        = (T₂.vM _ * (T₁.uM _ * T₁.vM _)) * ((T₁.uP _ * T₁.vP _) * T₂.uP _) := by rw [hm, hp]
   _ = _ := by simp only [mA]
 have h0 : ∀ x u, f₀ (x, u) = aM (x, d0) * T₁.loop (x, u) * bP (x, d0) := fun x u => by
  have hs1 : scaleDisk 0 (c3 u) = d0 := sEx (by simp [scaleDisk, d0])
  have hs2 : scaleDisk 0 (f6 u) = d0 := sEx (by simp [scaleDisk, d0])
  change aM (x, scaleDisk 0 (c3 u)) * T₁.loop (x, u) * bP (x, scaleDisk 0 (f6 u)) = _; rw [hs1, hs2]
 rw [← A0 P₂ F hF hf₀ T₂.isCorner (fun _ _ => rfl) h1]
 exact x4 P₁ T₁.loop T₁.isCorner P₂ f₀ hf₀
  ⟨fun x => bP (x, d0), by fun_prop⟩ ⟨fun x => bM (x, d0), by fun_prop⟩
  ⟨fun x => aP (x, d0), by fun_prop⟩ ⟨fun x => aM (x, d0), by fun_prop⟩
  (fun x => hbPaP x d0) (fun x => haPbP x d0)
  (fun x => by change P₂.mt x * (T₂.vP _ * T₁.uP _) = _; rw [← mA, T₂.hPvL]; try rfl)
  (fun x => by change T₂.vP _ * T₁.uP _ * P₁.mt x = _; rw [mA, T₁.hPuR]; try rfl)
  (fun x => hbMaM x d0) (fun x => haMbM x d0)
  (fun x => by change T₂.vM _ * T₁.uM _ * P₁.mt x = _; rw [mA, T₁.hMuR]; try rfl)
  h0
def o8 {X : Type} [TS X] [CS X] {m : ℕ} (Q : a1 (X × S2) m) : K0 X :=
 -(d7 _ (Classical.choice (e7.exists_std Q)).loop (Classical.choice (e7.exists_std Q)).isCorner)
lemma l2 {X : Type} [TS X] [CS X] {m n : ℕ} (Q : a1 (X × S2) m) (P : a1 X n) (T : e7 Q P) :
 o8 Q = -d7 P T.loop T.isCorner := by
 unfold o8; rw [(Classical.choice (e7.exists_std Q)).laurentIdx_eq T]
lemma D0 {X : Type} [TS X] [CS X] {m₁ m₂ : ℕ}
 {Q₁ : a1 (X × S2) m₁} {Q₂ : a1 (X × S2) m₂} (h : a2 Q₁ Q₂) :
 o8 Q₁ = o8 Q₂ := by
 obtain ⟨U, V, hUV, hVU, _, _, _, _⟩ := h; let T := Classical.choice (e7.exists_std Q₂)
 let P := Q₂.pb ⟨fun x => (x, x6), by fun_prop⟩
 have hcqP : Continuous fun q : X × k8 => (q.1, ofC q.2.1) := c1_.prodMk (i4.comp (cSv.comp c2_))
 have hcqM : Continuous fun q : X × k8 => (q.1, f7 (ofC q.2.1)) := c1_.prodMk (r8.comp
   (i4.comp (cSv.comp c2_)))
 let T₁ : e7 Q₁ P :=
  { uP := ⟨fun q => Q₁.mt (q.1, ofC q.2.1) * U (q.1, ofC q.2.1) * T.uP q,
     i0 (i0 (Q₁.mt.continuous.comp hcqP) (U.continuous.comp hcqP)) T.uP.2⟩
    vP := ⟨fun q => T.vP q * V (q.1, ofC q.2.1) * Q₁.mt (q.1, ofC q.2.1),
     i0 (i0 T.vP.2 (V.continuous.comp hcqP)) (Q₁.mt.continuous.comp hcqP)⟩
    uM := ⟨fun q => Q₁.mt (q.1, f7 (ofC q.2.1)) * U (q.1, f7 (ofC q.2.1)) * T.uM q,
     i0 (i0 (Q₁.mt.continuous.comp hcqM) (U.continuous.comp hcqM)) T.uM.2⟩
    vM := ⟨fun q => T.vM q * V (q.1, f7 (ofC q.2.1)) * Q₁.mt (q.1, f7 (ofC q.2.1)),
     i0 (i0 T.vM.2 (V.continuous.comp hcqM)) (Q₁.mt.continuous.comp hcqM)⟩
    hPuv := fun x w => by
     let z := (x, ofC w.1)
     have h1 : Q₁.mt z * U z * T.uP (x, w) * (T.vP (x, w) * V z * Q₁.mt z) =
      Q₁.mt z * (U z * (T.uP (x, w) * T.vP (x, w)) * V z) * Q₁.mt z := by
      simp only [mA]
     dsimp only [ContinuousMap.coe_mk]; rw [h1, T.hPuv, ← hVU z]
     have h2 : U z * (V z * U z) * V z = (U z * V z) * (U z * V z) := by
      simp only [mA]
     rw [h2, hUV z, Q₁.im z, Q₁.im z, Q₁.im z]
    hPvu := fun x w => by
     let z := (x, ofC w.1)
     have h1 : T.vP (x, w) * V z * Q₁.mt z * (Q₁.mt z * U z * T.uP (x, w)) =
      T.vP (x, w) * (V z * (Q₁.mt z * Q₁.mt z) * U z) * T.uP (x, w) := by
      simp only [mA]
     dsimp only [ContinuousMap.coe_mk]; rw [h1, Q₁.im z, ← hUV z]
     have h2 : V z * (U z * V z) * U z = (V z * U z) * (V z * U z) := by
      simp only [mA]
     rw [h2, hVU z, Q₂.im z, T.vPR x w, T.hPvu x w]
    hPuR := fun x w => by dsimp only [ContinuousMap.coe_mk]; rw [mA, T.hPuR]
    hPvL := fun x w => by dsimp only [ContinuousMap.coe_mk]; rw [← mA, ← mA, T.hPvL]
    hMuv := fun x w => by
     let z := (x, f7 (ofC w.1))
     have h1 : Q₁.mt z * U z * T.uM (x, w) * (T.vM (x, w) * V z * Q₁.mt z) =
      Q₁.mt z * (U z * (T.uM (x, w) * T.vM (x, w)) * V z) * Q₁.mt z := by
      simp only [mA]
     dsimp only [ContinuousMap.coe_mk]; rw [h1, T.hMuv, ← hVU z]
     have h2 : U z * (V z * U z) * V z = (U z * V z) * (U z * V z) := by
      simp only [mA]
     rw [h2, hUV z, Q₁.im z, Q₁.im z, Q₁.im z]
    hMvu := fun x w => by
     let z := (x, f7 (ofC w.1))
     have h1 : T.vM (x, w) * V z * Q₁.mt z * (Q₁.mt z * U z * T.uM (x, w)) =
      T.vM (x, w) * (V z * (Q₁.mt z * Q₁.mt z) * U z) * T.uM (x, w) := by
      simp only [mA]
     dsimp only [ContinuousMap.coe_mk]; rw [h1, Q₁.im z, ← hUV z]
     have h2 : V z * (U z * V z) * U z = (V z * U z) * (V z * U z) := by
      simp only [mA]
     rw [h2, hVU z, Q₂.im z, T.vMR x w, T.hMvu x w]
    hMuR := fun x w => by dsimp only [ContinuousMap.coe_mk]; rw [mA, T.hMuR]
    hMvL := fun x w => by dsimp only [ContinuousMap.coe_mk]; rw [← mA, ← mA, T.hMvL] }
 rw [l2 Q₁ P T₁, l2 Q₂ P T]
 have hlcongr : ∀ {k : ℕ} {R : a1 X k} (f₁ f₂ : C(X × S1, Q_ k)) (h₁ : a4 R f₁) (h₂ : a4 R f₂),
  f₁ = f₂ → d7 R f₁ h₁ = d7 R f₂ h₂ := by
  rintro _ _ f₁ _ h₁ h₂ rfl; rfl
 refine congrArg (- ·) (hlcongr _ _ _ _ (ContinuousMap.ext fun ⟨x, u⟩ => ?_))
 change T.vM (x, c3 u) * V (x, f7 (ofC (star u.1))) * Q₁.mt (x, f7 (ofC (star u.1))) *
  (Q₁.mt (x, ofC u.1) * U (x, ofC u.1) * T.uP (x, f6 u)) =
  T.vM (x, c3 u) * T.uP (x, f6 u)
 have hiu : f7 (ofC (star u.1)) = ofC u.1 := (k9 u).trans (B8 u).symm; rw [hiu]
 let q := (x, ofC u.1)
 calc T.vM (x, c3 u) * V q * Q₁.mt q * (Q₁.mt q * U q * T.uP (x, f6 u))
       = T.vM (x, c3 u) * (V q * (Q₁.mt q * Q₁.mt q) * U q) * T.uP (x, f6 u) := by
        simp only [mA]
  _ = T.vM (x, c3 u) * T.uP (x, f6 u) := by
   rw [Q₁.im q, ← hUV q]
   have hmid : V q * (U q * V q) * U q = Q₂.mt q * Q₂.mt q := by
    calc V q * (U q * V q) * U q = (V q * U q) * (V q * U q) := by
          simp only [mA]
     _ = Q₂.mt q * Q₂.mt q := by rw [hVU q]
   rw [hmid, Q₂.im q]
   have hv : T.vM (x, c3 u) * Q₂.mt (x, ofC u.1) = T.vM (x, c3 u) := by
    rw [← hiu]; exact T.vMR x (c3 u)
   dsimp only [q]; rw [hv]
lemma E7 {X : Type} [TS X] [CS X] {m₁ m₂ : ℕ} (Q₁ : a1 (X × S2) m₁) (Q₂ : a1 (X × S2) m₂) :
 o8 (Q₁.ds Q₂) = o8 Q₁ + o8 Q₂ := by
 let T₁ := Classical.choice (e7.exists_std Q₁); let T₂ := Classical.choice (e7.exists_std Q₂)
 let P₁ := Q₁.pb ⟨fun x => (x, x6), by fun_prop⟩
 let P₂ := Q₂.pb ⟨fun x => (x, x6), by fun_prop⟩
 let T : e7 (Q₁.ds Q₂) (P₁.ds P₂) :=
  { uP := ⟨fun q => a0 (T₁.uP q) 0 0 (T₂.uP q), a8 T₁.uP.2 cK cK T₂.uP.2⟩
    vP := ⟨fun q => a0 (T₁.vP q) 0 0 (T₂.vP q), a8 T₁.vP.2 cK cK T₂.vP.2⟩
    uM := ⟨fun q => a0 (T₁.uM q) 0 0 (T₂.uM q), a8 T₁.uM.2 cK cK T₂.uM.2⟩
    vM := ⟨fun q => a0 (T₁.vM q) 0 0 (T₂.vM q), a8 T₁.vM.2 cK cK T₂.vM.2⟩
    hPuv := fun x w => by dsimp [a1.ds]; rw [a5]; simp [T₁.hPuv, T₂.hPuv]
    hPvu := fun x w => by dsimp [a1.ds]; rw [a5]; simp [T₁.hPvu, T₂.hPvu]; try rfl
    hPuR := fun x w => by dsimp only [a1.ds, ContinuousMap.coe_mk]; rw [a5, T₁.hPuR x w,
                           T₂.hPuR x w]; simp
    hPvL := fun x w => by dsimp only [a1.ds, ContinuousMap.coe_mk]; rw [a5, T₁.hPvL x w,
                           T₂.hPvL x w]; simp
    hMuv := fun x w => by dsimp [a1.ds]; rw [a5]; simp [T₁.hMuv, T₂.hMuv]
    hMvu := fun x w => by dsimp [a1.ds]; rw [a5]; simp [T₁.hMvu, T₂.hMvu]; try rfl
    hMuR := fun x w => by dsimp only [a1.ds, ContinuousMap.coe_mk]; rw [a5, T₁.hMuR x w,
                           T₂.hMuR x w]; simp
    hMvL := fun x w => by dsimp only [a1.ds, ContinuousMap.coe_mk]; rw [a5, T₁.hMvL x w,
                           T₂.hMvL x w]; simp }
 rw [l2 (Q₁.ds Q₂) (P₁.ds P₂) T, l2 Q₁ P₁ T₁, l2 Q₂ P₂ T₂,
  C7 P₁ T₁.loop T₁.isCorner P₂ T₂.loop T₂.isCorner T.loop T.isCorner (fun x u => by
   dsimp [e7.loop, T, T₁, T₂]; rw [a5]; simp),
  neg_add]
def H1 (X : Type) [TS X] [CS X] : g9 (X × S2) →+ K0 X where
 toFun := Quotient.lift (fun s => o8 s.2) fun _ _ h => D0 h
 map_zero' := by
  change o8 (a1.zero (X × S2) 0) = 0
  let T : e7 (a1.zero (X × S2) 0) (a1.zero X 0) :=
   ⟨⟨fun _ => 0, cK⟩, ⟨fun _ => 0, cK⟩, ⟨fun _ => 0, cK⟩, ⟨fun _ => 0, cK⟩,
     fun _ _ => by simp [a1.zero], fun _ _ => by simp [a1.zero],
     fun _ _ => by simp, fun _ _ => by simp,
     fun _ _ => by simp [a1.zero], fun _ _ => by simp [a1.zero],
     fun _ _ => by simp, fun _ _ => by simp⟩
  rw [l2 _ _ T]
  have hl : T.loop = ⟨fun q => (a1.zero X 0).mt q.1, (a1.zero X 0).mt.2.comp c1_⟩ :=
   ContinuousMap.ext fun _ => by simp [e7.loop, T, a1.zero]
  have : d7 (a1.zero X 0) T.loop T.isCorner =
   d7 (a1.zero X 0) ⟨fun q => (a1.zero X 0).mt q.1,
    (a1.zero X 0).mt.2.comp c1_⟩ (g6 _) := by
   congr 1
  rw [this, A3, neg_zero]
 map_add' a b := Quotient.inductionOn₂ a b fun s t => E7 s.2 t.2
def q9 (X : Type) [TS X] [CS X] : K0 (X × S2) →+ K0 X := K0.lift (H1 X)
lemma F5 {X : Type} [TS X] [CS X] {m : ℕ} (Q : a1 (X × S2) m) : q9 X Q.k = o8 Q :=
 K0.lift_k0 (H1 X) _
lemma H2 {X : Type} [TS X] [CS X] (a : K0 X) : q9 X (K0.mp ⟨fst, c1_⟩ a) = 0 := by
 have h1 : ∀ {n : ℕ} (P : a1 X n),
  q9 X (K0.mp ⟨fst, c1_⟩ P.k) = 0 := fun P => by
  rw [K0.map_k0, F5]
  let T : e7 (P.pb ⟨fst, c1_⟩) P :=
   ⟨⟨fun q => P.mt q.1, by fun_prop⟩, ⟨fun q => P.mt q.1, by fun_prop⟩,
     ⟨fun q => P.mt q.1, by fun_prop⟩, ⟨fun q => P.mt q.1, by fun_prop⟩,
     fun x _ => P.im x, fun x _ => P.im x, fun x _ => P.im x, fun x _ => P.im x,
     fun x _ => P.im x, fun x _ => P.im x, fun x _ => P.im x, fun x _ => P.im x⟩
  rw [l2 _ P T]
  have : d7 P T.loop T.isCorner =
   d7 P ⟨fun q => P.mt q.1, P.mt.2.comp c1_⟩ (g6 P) := by
   congr 1; ext q a b; exact congr_fun (congr_fun (P.im q.1) a) b
  rw [this, A3, neg_zero]
 obtain ⟨_, _, s, t, rfl⟩ := K0.exists_sub a; rw [map_sub, map_sub, h1, h1, sub_zero]
lemma k2 {X : Type} [TS X] [CS X] (a : K0 X) :
 q9 X (K0.mp ⟨fst, c1_⟩ a * K0.mp ⟨snd, c2_⟩ xS2) = a := by
 have h1 : ∀ {n : ℕ} (P : a1 X n), q9 X (K0.mp ⟨fst, c1_⟩ P.k *
   K0.mp ⟨snd, c2_⟩ b7.k) = P.k := fun {n} P => by
  rw [K0.map_k0, K0.map_k0, ← a1.k0_tensor, F5]; obtain ⟨hPuv, hPvu, hMuv, hMvu, htr⟩ := y4
  let rR : M_ (n * 2) (n * 1) → M_ (n * 2) n := fun A i j => A i (fP (j, 0))
  let rL : M_ (n * 1) (n * 2) → M_ n (n * 2) := fun A i j => A (fP (i, 0)) j
  have hrRL : ∀ (A : M_ (n * 2) (n * 1))
   (B : M_ (n * 1) (n * 2)), rR A * rL B = A * B := fun A B => by
   ext i j; rw [mAp, mAp, ← fP.sum_comp, sPT]; simp [rR, rL]
  have hrLR : ∀ (A : Q_ n) (B : M_ 1 2) (C : Q_ n) (D : M_ 2 1),
   rL (a7 A B) * rR (a7 C D) = (B * D) 0 0 • (A * C) := fun A B C D => by
   ext i j; have h := congr_fun (congr_fun (j5 A B C D) (fP (i, 0))) (fP (j, 0))
   have hl : (rL (a7 A B) * rR (a7 C D)) i j =
    (a7 A B * a7 C D) (fP (i, 0)) (fP (j, 0)) := by
    rw [mAp, mAp]
   rw [hl, h]; simp [a7, mAp, mul_comm]
  let T : e7 ((P.pb ⟨fst, c1_⟩).tn (b7.pb ⟨snd, c2_⟩)) P :=
   { uP := ⟨fun q => rR (a7 (P.mt q.1) (r5 q.2)),
      cMt fun i j => (cAA _ _).comp (e6 (P.mt.2.comp c1_) (r5.2.comp c2_))⟩
     vP := ⟨fun q => rL (a7 (P.mt q.1) (w9 q.2)),
      cMt fun i j => (cAA _ _).comp (e6 (P.mt.2.comp c1_) (w9.2.comp c2_))⟩
     uM := ⟨fun q => rR (a7 (P.mt q.1) (w5 q.2)),
      cMt fun i j => (cAA _ _).comp (e6 (P.mt.2.comp c1_) (w5.2.comp c2_))⟩
     vM := ⟨fun q => rL (a7 (P.mt q.1) (r3 q.2)),
      cMt fun i j => (cAA _ _).comp (e6 (P.mt.2.comp c1_) (r3.2.comp c2_))⟩
     hPuv := fun x w => by dsimp [a1.tn]; rw [hrRL, j5, P.im x, hPuv]; rfl
     hPvu := fun x w => by dsimp; rw [hrLR, P.im x, hPvu]; simp
     hPuR := fun x w => by
      ext i j; change (∑ k, a7 (P.mt x) (r5 w) i (fP (k, 0)) *
       P.mt x k j) = a7 (P.mt x) (r5 w) i (fP (j, 0))
      simp only [a7, rAp, bAp, Matrix.kroneckerMap_apply, pSa]
      have : (∑ k, P.mt x (fP.symm i).1 k * r5 w (fP.symm i).2 0 * P.mt x k j) =
       (P.mt x * P.mt x) (fP.symm i).1 j * r5 w (fP.symm i).2 0 := by
       rw [mAp, sum_mul]; exact sCg rfl fun _ _ => by ring
      rw [this, P.im x]
     hPvL := fun x w => by
      ext i j
      have hp : (∑ k, P.mt x i k * P.mt x k (fP.symm j).1) =
       P.mt x i (fP.symm j).1 := by
       rw [← mAp, P.im x]
      rw [mAp]; dsimp only [ContinuousMap.coe_mk, rL, a7]; simp_rw [rAp, bAp, pSa]
      change (∑ k, P.mt x i k * (P.mt x k (fP.symm j).1 * w9 w 0 (fP.symm j).2)) =
       P.mt x i (fP.symm j).1 * w9 w 0 (fP.symm j).2
      rw [show (∑ k, P.mt x i k * (P.mt x k (fP.symm j).1 * w9 w 0 (fP.symm j).2)) =
       (∑ k, P.mt x i k * P.mt x k (fP.symm j).1) * w9 w 0 (fP.symm j).2 by
       rw [sum_mul]; exact sCg rfl fun _ _ => (mul_assoc _ _ _).symm, hp]
     hMuv := fun x w => by dsimp [a1.tn]; rw [hrRL, j5, P.im x, hMuv]; rfl
     hMvu := fun x w => by dsimp; rw [hrLR, P.im x, hMvu]; simp
     hMuR := fun x w => by
      ext i j; change (∑ k, a7 (P.mt x) (w5 w) i (fP (k, 0)) *
       P.mt x k j) = a7 (P.mt x) (w5 w) i (fP (j, 0))
      simp only [a7, rAp, bAp, Matrix.kroneckerMap_apply, pSa]
      have : (∑ k, P.mt x (fP.symm i).1 k * w5 w (fP.symm i).2 0 * P.mt x k j) =
       (P.mt x * P.mt x) (fP.symm i).1 j * w5 w (fP.symm i).2 0 := by
       rw [mAp, sum_mul]; exact sCg rfl fun _ _ => by ring
      rw [this, P.im x]
     hMvL := fun x w => by
      ext i j
      have hp : (∑ k, P.mt x i k * P.mt x k (fP.symm j).1) =
       P.mt x i (fP.symm j).1 := by
       rw [← mAp, P.im x]
      rw [mAp]; dsimp only [ContinuousMap.coe_mk, rL, a7]; simp_rw [rAp, bAp, pSa]
      change (∑ k, P.mt x i k * (P.mt x k (fP.symm j).1 * r3 w 0 (fP.symm j).2)) =
       P.mt x i (fP.symm j).1 * r3 w 0 (fP.symm j).2
      rw [show (∑ k, P.mt x i k * (P.mt x k (fP.symm j).1 * r3 w 0 (fP.symm j).2)) =
       (∑ k, P.mt x i k * P.mt x k (fP.symm j).1) * r3 w 0 (fP.symm j).2 by
       rw [sum_mul]; exact sCg rfl fun _ _ => (mul_assoc _ _ _).symm, hp] }
  rw [l2 _ P T]
  have : d7 P T.loop T.isCorner =
   d7 P ⟨fun q => star q.2.1 • P.mt q.1, by fun_prop⟩ (i8 P) := by
   congr 1; ext ⟨x, u⟩ a b
   have heq : T.loop (x, u) = star u.1 • P.mt x := by
    dsimp [e7.loop, T]
    rw [hrLR, P.im x]; have hu := htr u; change r3 (c3 u) * r5 (f6 u) = _ at hu; rw [hu]; simp
   exact congr_fun (congr_fun heq a) b
  rw [this, C8, neg_neg]
 obtain ⟨_, _, s, t, rfl⟩ := K0.exists_sub a
 simp only [xS2, map_sub, map_one, mul_sub, sub_mul, mul_one, h1, H2, sub_zero]
lemma z5 {X : Type} [TS X] [CS X] (q : K0 (X × S2)) : q = K0.mp ⟨fst, c1_⟩
  (K0.mp ⟨fun x : X => (x, c6), by fun_prop⟩ q) +
  K0.mp ⟨fst, c1_⟩ (q9 X q) * K0.mp ⟨snd, c2_⟩ xS2 := by
 have h1 : ∀ {m : ℕ} (Q : a1 (X × S2) m), Q.k = K0.mp ⟨fst, c1_⟩
   (K0.mp ⟨fun x : X => (x, c6), by fun_prop⟩ Q.k) +
   K0.mp ⟨fst, c1_⟩ (q9 X Q.k) * K0.mp ⟨snd, c2_⟩ xS2 := fun Q => by
  let P := Q.pb ⟨fun x => (x, x6), by fun_prop⟩
  let T := Classical.choice (e7.exists_std Q)
  obtain ⟨hf', hcl'⟩ := n2 Q P T.uP T.vP T.hPuv T.hPvu T.hPuR T.hPvL
   T.uM T.vM T.hMuv T.hMvu T.hMuR T.hMvL
  have hcl : Q.k = (b4 P T.loop T.isCorner).k := by
   rw [hcl', i6 P hf' T.isCorner fun _ => rfl]
  rw [z4 P T.loop T.isCorner] at hcl
  have hb : d7 P T.loop T.isCorner = -q9 X Q.k := by
   rw [F5, l2 Q P T, neg_neg]
  have hq : Q.k = K0.mp ⟨fst, c1_⟩ P.k + K0.mp ⟨fst, c1_⟩ (q9 X Q.k) *
    K0.mp ⟨snd, c2_⟩ xS2 := by
   calc Q.k = K0.mp ⟨fst, c1_⟩ P.k -
         K0.mp ⟨fst, c1_⟩ (d7 P T.loop T.isCorner) * K0.mp ⟨snd, c2_⟩ xS2 := hcl
    _ = _ := by rw [hb, map_neg, neg_mul, sub_neg_eq_add]
  have hinf : K0.mp ⟨fun x : X => (x, c6), by fun_prop⟩ Q.k = P.k := by
   have := congr_arg (K0.mp ⟨fun x : X => (x, c6), by fun_prop⟩) hq
   rw [map_add, map_mul, ← K0.map_comp, ← K0.map_comp] at this
   have hid : (⟨fst, c1_⟩ : C(X × S2, X)).comp
    ⟨fun x : X => (x, c6), by fun_prop⟩ = ContinuousMap.id X := rfl
   have hkx : K0.mp ⟨fun x : X => (x, c6), by fun_prop⟩
    (K0.mp ⟨snd, c2_⟩ xS2) = 0 := by
    rw [← K0.map_comp]; exact A6
   rw [hid, K0.map_id, hkx, mul_zero, add_zero] at this; exact this
  rwa [hinf]
 obtain ⟨_, _, s, t, rfl⟩ := K0.exists_sub q
 conv_lhs => rw [h1 s, h1 t]
 rw [map_sub, map_sub, map_sub, map_sub, sub_mul]; abel
def G2 : g9 Unit →+ ℂ where
 toFun := Quotient.lift (fun s => Matrix.trace (s.2.mt ()))
  fun s t ⟨u, v, huv, hvu, _, _, _, _⟩ => by
  rw [← huv (), ← hvu (), Matrix.trace_mul_comm]
 map_zero' := by change Matrix.trace (0 : Q_ 0) = 0; simp
 map_add' a b := Quotient.inductionOn₂ a b fun s t => by
  change Matrix.trace (a0 (s.2.mt ()) 0 0 (t.2.mt ())) =
   Matrix.trace (s.2.mt ()) + Matrix.trace (t.2.mt ())
  simp only [Matrix.trace, Matrix.diag, ← fS.sum_comp, sST, a0, rAp, bAp, eSA, fB1, fB4]
def D9 : K0 Unit →+ ℂ := K0.lift G2
lemma F0 : D9 1 = 1 := by
 have h1 : (1 : K0 Unit) = (a1.id Unit 1).k := rfl
 have h2 : D9 (a1.id Unit 1).k = Matrix.trace (1 : Q_ 1) := K0.lift_k0 G2 _; rw [h1, h2]; simp
lemma C1 (a : K0 Unit) : ∃ m : ℤ, a = m • (1 : K0 Unit) := by
 have hid : ∀ r : ℕ, (a1.id Unit r).k = (r : ℕ) • (1 : K0 Unit) := fun r => by
  induction r with
  | zero =>
    rw [zero_nsmul, show a1.id Unit 0 = a1.zero Unit 0 from
     a1.ext fun _ i => Fin.elim0 i, a1.k0_zero]
  | succ r ih =>
    have heq : a2 (a1.id Unit (r + 1)) ((a1.id Unit r).ds (a1.id Unit 1)) :=
     a2.uv ⟨fun _ => 1, cK⟩ ⟨fun _ => 1, cK⟩
      (fun _ => mul_one 1) (fun _ => by
       ext a b
       obtain ⟨a | a, rfl⟩ := sSj a <;>
        obtain ⟨b | b, rfl⟩ := sSj b <;>
        simp [a1.ds, a1.id, a0, oAp ])
    rw [a2.ke heq, a1.k0_dsum, ih, succ_nsmul]; rfl
 have hp : ∀ {n : ℕ} (P : a1 Unit n), ∃ r : ℕ, P.k = (r : ℕ) • (1 : K0 Unit) := fun {n} P => by
  let A := P.mt (); let V := LinearMap.range A.mulVecLin
  let r := Module.finrank ℂ V; let b : Module.Basis (Fin r) ℂ V := Module.finBasis ℂ V
  let u : M_ n r := fun i k => (b k).1 i
  let v : M_ r n := fun k j => b.repr ⟨A.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k
  have huv : u * v = A := by
   ext i j; rw [mAp]; dsimp only [u, v]
   have hsum : (∑ k : Fin r, b.repr ⟨A.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k • b k) =
    ⟨A.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ := b.sum_repr _
   have hi := congr_fun (congr_arg Subtype.val hsum) i
   simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, sEM] at hi
   have hcol : A.mulVec (Pi.single j 1) i = A i j := by simp [Matrix.mulVec_single]
   rw [← hcol, ← hi]; exact sCg rfl fun k _ => mul_comm ((b k).1 i) _
  have hvu : v * u = 1 := by
   ext k l; rw [mAp]; dsimp only [u, v]
   have hbl : A.mulVec (b l).1 = (b l).1 := by
    obtain ⟨w, hw⟩ := (b l).2; rw [← hw]
    change A.mulVec (A.mulVec w) = A.mulVec w; rw [mulVec_mulVec, show A * A = A from P.im ()]
   have hlin : (⟨A.mulVec (b l).1, ⟨(b l).1, rfl⟩⟩ : V) =
    ∑ j : Fin n, (b l).1 j • ⟨A.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ := by
    apply sEx
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    have : (b l).1 = ∑ j : Fin n, (b l).1 j • (Pi.single j 1 : Fin n → ℂ) := by
     ext i; simp [Pi.single_apply]
    conv_lhs => rw [this]
    change A.mulVecLin _ = _; rw [map_sum]; exact sCg rfl fun j _ => map_smul A.mulVecLin _ _
   have hbk : b l = ⟨A.mulVec (b l).1, ⟨(b l).1, rfl⟩⟩ := sEx hbl.symm
   have hr : (b.repr (b l)) k = ∑ j : Fin n,
    b.repr ⟨A.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k * (b l).1 j := by
    conv_lhs => rw [hbk, hlin]
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    exact sCg rfl fun j _ => by
     rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, sEM, mul_comm]
   exact hr.symm.trans (by
    rw [b.repr_self, Finsupp.single_apply]; by_cases hkl : l = k
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl])
  refine ⟨r, ?_⟩
  rw [(a2.uv (Q := a1.id Unit r)
   ⟨fun _ => u, cK⟩ ⟨fun _ => v, cK⟩
   (fun _ => huv) (fun _ => hvu)).ke, hid r]
 obtain ⟨_, _, s, t, rfl⟩ := K0.exists_sub a; obtain ⟨r₁, hr₁⟩ := hp s; obtain ⟨r₂, hr₂⟩ := hp t
 exact ⟨(r₁ : ℤ) - (r₂ : ℤ), by rw [hr₁, hr₂, sub_zsmul, natCast_zsmul, natCast_zsmul]; abel⟩
abbrev T3 : Type := (S2 × S2) × S2
def n5 : a1 T3 2 := b7.pb ⟨fun q => q.1.1, by fun_prop⟩
def n1 : a1 T3 2 := b7.pb ⟨fun q => q.1.2, by fun_prop⟩
def n6 : a1 T3 2 := b7.pb ⟨fun q => q.2, by fun_prop⟩
lemma k4 {X : Type} [TS X] {m n : ℕ} (P : a1 X m) (Q : a1 X n)
 (hP : ∀ x, ∃ a b : Fin m → ℂ, ∀ i j, P.mt x i j = a i * b j)
 (hQ : ∀ x, ∃ c d : Fin n → ℂ, ∀ i j, Q.mt x i j = c i * d j) (x : X) :
 ∃ u v : Fin (m * n) → ℂ, ∀ i j, (P.tn Q).mt x i j = u i * v j := by
 obtain ⟨a, b, hab⟩ := hP x; obtain ⟨c, d, hcd⟩ := hQ x
 refine ⟨fun i => a (fP.symm i).1 * c (fP.symm i).2,
  fun j => b (fP.symm j).1 * d (fP.symm j).2, fun i j => ?_⟩
 change a7 (P.mt x) (Q.mt x) i j = _
 simp only [a7, rAp, bAp, Matrix.kroneckerMap_apply, hab, hcd]; ring
lemma o3 {N : ℕ} (PV : a1 T3 N)
 (hW1 : K0.mp ⟨fun p : S2 × S2 => ((c6, p.1), p.2), by fun_prop⟩ PV.k =
  K0.mp ⟨fun p : S2 × S2 => ((c6, p.1), p.2), by fun_prop⟩
   (n5.k + n1.k + n6.k - 1))
 (hW2 : K0.mp ⟨fun p : S2 × S2 => ((p.1, c6), p.2), by fun_prop⟩ PV.k =
  K0.mp ⟨fun p : S2 × S2 => ((p.1, c6), p.2), by fun_prop⟩
   (n5.k + n1.k + n6.k - 1))
 (hW3 : K0.mp ⟨fun p : S2 × S2 => (p, c6), by fun_prop⟩ PV.k =
  K0.mp ⟨fun p : S2 × S2 => (p, c6), by fun_prop⟩
   (n5.k + n1.k + n6.k - 1))
 (halt : a2 PV.aq ((n5.tn n1).tn n6)) : False := by
 let p1 : C(T3, S2) := ⟨fun q => q.1.1, by fun_prop⟩
 let p2 : C(T3, S2) := ⟨fun q => q.1.2, by fun_prop⟩
 let p3 : C(T3, S2) := ⟨snd, c2_⟩; let x1 : K0 T3 := K0.mp p1 xS2
 let x2 : K0 T3 := K0.mp p2 xS2; let x3 : K0 T3 := K0.mp p3 xS2
 have hx1_sq : x1 * x1 = 0 := by rw [← map_mul, G6, map_zero]
 have hx2_sq : x2 * x2 = 0 := by rw [← map_mul, G6, map_zero]
 have hx3_sq : x3 * x3 = 0 := by rw [← map_mul, G6, map_zero]
 have hH1 : n5.k = 1 + x1 := by
  have : K0.mp p1 b7.k = n5.k := K0.map_k0 _ _
  simp only [x1, xS2, map_sub, map_one, this]; abel
 have hH2 : n1.k = 1 + x2 := by
  have : K0.mp p2 b7.k = n1.k := K0.map_k0 _ _
  simp only [x2, xS2, map_sub, map_one, this]; abel
 have hH3 : n6.k = 1 + x3 := by
  have : K0.mp p3 b7.k = n6.k := K0.map_k0 _ _
  simp only [x3, xS2, map_sub, map_one, this]; abel
 let Δ : K0 T3 := PV.k - (n5.k + n1.k + n6.k - 1)
 have hΔ3 : Δ = K0.mp ⟨fst, c1_⟩ (q9 (S2 × S2) Δ) * x3 := by
  have hd := z5 Δ
  have hz : K0.mp ⟨fun p : S2 × S2 => (p, c6), by fun_prop⟩ Δ = 0 := by
   simp only [Δ, map_sub, hW3, sub_self]
  rw [hz, map_zero, zero_add] at hd; exact hd
 let c := q9 (S2 × S2) Δ
 have hc2 : c = K0.mp ⟨fst, c1_⟩ (q9 S2 c) *
  K0.mp ⟨snd, c2_⟩ xS2 := by
  have hz : K0.mp ⟨fun s : S2 => (s, c6), by fun_prop⟩ c = 0 := by
   have hw : K0.mp ⟨fun p : S2 × S2 => ((p.1, c6), p.2), by fun_prop⟩ Δ = 0 := by
    simp only [Δ, map_sub, hW2, sub_self]
   rw [hΔ3, map_mul, ← K0.map_comp, ← K0.map_comp] at hw
   have h1 : (⟨fst, c1_⟩ : C(T3, S2 × S2)).comp
    ⟨fun p : S2 × S2 => ((p.1, c6), p.2), by fun_prop⟩ =
    (⟨fun s : S2 => (s, c6), by fun_prop⟩ : C(S2, S2 × S2)).comp
     ⟨fst, c1_⟩ := rfl
   have h2 : p3.comp ⟨fun p : S2 × S2 => ((p.1, c6), p.2), by fun_prop⟩ = ⟨snd, c2_⟩ := rfl
   rw [h1, K0.map_comp, h2] at hw; have hb := congr_arg (q9 S2) hw; rwa [map_zero, k2] at hb
  have hd := z5 c; rwa [hz, map_zero, zero_add] at hd
 let b : K0 (Unit × S2) := K0.mp ⟨snd, c2_⟩ (q9 S2 c)
 have hb1 : b = K0.mp ⟨fst, c1_⟩ (q9 Unit b) *
  K0.mp ⟨snd, c2_⟩ xS2 := by
  have hz : K0.mp ⟨fun u : Unit => (u, c6), by fun_prop⟩ b = 0 := by
   have hw : K0.mp ⟨fun p : (Unit × S2) × S2 => ((c6, p.1.2), p.2), by fun_prop⟩ Δ =
    0 := by
    have h0 : K0.mp ⟨fun p : S2 × S2 => ((c6, p.1), p.2), by fun_prop⟩ Δ = 0 := by
     simp only [Δ, map_sub, hW1, sub_self]
    have hf : (⟨fun p : (Unit × S2) × S2 => ((c6, p.1.2), p.2), by fun_prop⟩ :
     C((Unit × S2) × S2, T3)) =
     (⟨fun p : S2 × S2 => ((c6, p.1), p.2), by fun_prop⟩ : C(S2 × S2, T3)).comp
      ⟨fun p : (Unit × S2) × S2 => (p.1.2, p.2), by fun_prop⟩ := rfl
    rw [hf, K0.map_comp, h0, map_zero]
   have hΔ3' : Δ = K0.mp ⟨fst, c1_⟩ c * x3 := hΔ3
   rw [hΔ3', hc2, map_mul, map_mul, map_mul, ← K0.map_comp, ← K0.map_comp, ← K0.map_comp,
    ← K0.map_comp, ← K0.map_comp] at hw
   have ha1 : K0.mp (((⟨fst, c1_⟩ : C(S2 × S2, S2)).comp ⟨fst, c1_⟩).comp
     ⟨fun p : (Unit × S2) × S2 => ((c6, p.1.2), p.2), by fun_prop⟩) (q9 S2 c) =
    K0.mp ⟨fst, c1_⟩
     (K0.mp ⟨fst, c1_⟩
      (K0.mp ⟨fun u : Unit => (u, c6), by fun_prop⟩ b)) := by
    simp only [b, ← K0.map_comp]; rfl
   have ha2 : K0.mp (((⟨snd, c2_⟩ : C(S2 × S2, S2)).comp ⟨fst, c1_⟩).comp
     ⟨fun p : (Unit × S2) × S2 => ((c6, p.1.2), p.2), by fun_prop⟩) xS2 =
    K0.mp ⟨fst, c1_⟩
     (K0.mp (⟨snd, c2_⟩ : C(Unit × S2, S2)) xS2) := by
    rw [← K0.map_comp]; rfl
   have ha3 : K0.mp
    (p3.comp ⟨fun p : (Unit × S2) × S2 => ((c6, p.1.2), p.2), by fun_prop⟩) xS2 =
    K0.mp ⟨snd, c2_⟩ xS2 := rfl
   let f12 : C((Unit × S2) × S2, Unit × S2) := ⟨fst, c1_⟩
   let b0 : K0 Unit := K0.mp (⟨fun u : Unit => (u, c6), by fun_prop⟩ : C(Unit, Unit × S2)) b
   let bU : K0 (Unit × S2) := K0.mp (⟨fst, c1_⟩ : C(Unit × S2, Unit)) b0
   let xU : K0 (Unit × S2) := K0.mp (⟨snd, c2_⟩ : C(Unit × S2, S2)) xS2
   have ha1' : K0.mp (((⟨fst, c1_⟩ : C(S2 × S2, S2)).comp ⟨fst, c1_⟩).comp
     ⟨fun p : (Unit × S2) × S2 => ((c6, p.1.2), p.2), by fun_prop⟩) (q9 S2 c) =
    K0.mp f12 bU := by simp only [bU, b0, b, f12, ← K0.map_comp]; rfl
   have hw' : K0.mp f12 (bU * xU) *
    K0.mp (⟨snd, c2_⟩ : C((Unit × S2) × S2, S2)) xS2 = 0 := by
    rw [map_mul, ← ha1', ← ha2, ← ha3]; exact hw
   have hbw1 := congr_arg (q9 (Unit × S2)) hw'; rw [map_zero, k2] at hbw1
   have hbw2 := congr_arg (q9 Unit) hbw1; rwa [map_zero, k2] at hbw2
  have hd := z5 b; rwa [hz, map_zero, zero_add] at hd
 obtain ⟨m, hm⟩ := C1 (q9 Unit b)
 have hbc : q9 S2 c = m • xS2 := by
  have := congr_arg (K0.mp ⟨fun s : S2 => ((), s), by fun_prop⟩) hb1
  have hbl : K0.mp ⟨fun s : S2 => ((), s), by fun_prop⟩ b = q9 S2 c := by
   dsimp only [b]; rw [← K0.map_comp]; exact K0.map_id _
  rw [hbl, hm, map_zsmul, map_one, smul_mul_assoc, one_mul, map_zsmul, ← K0.map_comp] at this
  exact this
 have hΔm : Δ = m • (x1 * x2 * x3) := by
  have hΔ3' : Δ = K0.mp ⟨fst, c1_⟩ c * x3 := hΔ3
  rw [hΔ3', hc2, hbc, map_zsmul, smul_mul_assoc, map_zsmul, smul_mul_assoc, map_mul,
   ← K0.map_comp, ← K0.map_comp]
  rfl
 have hPV : PV.k = 2 + x1 + x2 + x3 + m • (x1 * x2 * x3) := by
  have : PV.k = (n5.k + n1.k + n6.k - 1) + Δ := by simp [Δ]
  rw [this, hH1, hH2, hH3, hΔm]; ring
 have hr1 : ∀ q, ∃ a d : Fin 2 → ℂ, ∀ i j, n5.mt q i j = a i * d j := fun q => o2 q.1.1
 have hr2 : ∀ q, ∃ a d : Fin 2 → ℂ, ∀ i j, n1.mt q i j = a i * d j := fun q => o2 q.1.2
 have hr3 : ∀ q, ∃ a d : Fin 2 → ℂ, ∀ i j, n6.mt q i j = a i * d j := fun q => o2 q.2
 have hp_one : r6 T3 1 = 1 := by
  have h := f8 (a1.id T3 1) fun _ =>
   ⟨fun _ => 1, fun _ => 1, fun i j => by fin_cases i; fin_cases j; simp [a1.id]⟩
  change r6 T3 1 = (1 : K0 T3) * 1 at h; rwa [one_mul] at h
 have hp_1 : r6 T3 n5.k = n5.k * n5.k := f8 n5 hr1
 have hp_2 : r6 T3 n1.k = n1.k * n1.k := f8 n1 hr2
 have hp_3 : r6 T3 n6.k = n6.k * n6.k := f8 n6 hr3
 have hp_12 : r6 T3 (n5.k * n1.k) = (n5.k * n1.k) * (n5.k * n1.k) := by
  rw [← a1.k0_tensor]; exact f8 _ (k4 _ _ hr1 hr2)
 have hp_13 : r6 T3 (n5.k * n6.k) = (n5.k * n6.k) * (n5.k * n6.k) := by
  rw [← a1.k0_tensor]; exact f8 _ (k4 _ _ hr1 hr3)
 have hp_23 : r6 T3 (n1.k * n6.k) = (n1.k * n6.k) * (n1.k * n6.k) := by
  rw [← a1.k0_tensor]; exact f8 _ (k4 _ _ hr2 hr3)
 have hp_123 : r6 T3 (n5.k * n1.k * n6.k) =
  (n5.k * n1.k * n6.k) * (n5.k * n1.k * n6.k) := by
  rw [← a1.k0_tensor, ← a1.k0_tensor]; exact f8 _ (k4 _ _ (k4 _ _ hr1 hr2) hr3)
 have hpx1 : r6 T3 x1 = 2 * x1 := by
  have : x1 = n5.k - 1 := by rw [hH1]; abel
  rw [this, map_sub, hp_1, hp_one, hH1]
  calc (1 + x1) * (1 + x1) - 1 = 2 * x1 + x1 * x1 := by ring
   _ = 2 * x1 := by rw [hx1_sq, add_zero]
   _ = _ := by ring
 have hpx2 : r6 T3 x2 = 2 * x2 := by
  have : x2 = n1.k - 1 := by rw [hH2]; abel
  rw [this, map_sub, hp_2, hp_one, hH2]
  calc (1 + x2) * (1 + x2) - 1 = 2 * x2 + x2 * x2 := by ring
   _ = 2 * x2 := by rw [hx2_sq, add_zero]
   _ = _ := by ring
 have hpx3 : r6 T3 x3 = 2 * x3 := by
  have : x3 = n6.k - 1 := by rw [hH3]; abel
  rw [this, map_sub, hp_3, hp_one, hH3]
  calc (1 + x3) * (1 + x3) - 1 = 2 * x3 + x3 * x3 := by ring
   _ = 2 * x3 := by rw [hx3_sq, add_zero]
   _ = _ := by ring
 have hpx123 : r6 T3 (x1 * x2 * x3) = 8 * (x1 * x2 * x3) := by
  have hexp : x1 * x2 * x3 = n5.k * n1.k * n6.k - n5.k * n1.k -
   n5.k * n6.k - n1.k * n6.k + n5.k + n1.k + n6.k - 1 := by
   rw [hH1, hH2, hH3]; ring
  have hpsi_exp : r6 T3 (x1 * x2 * x3) = r6 T3 (n5.k * n1.k * n6.k) - r6 T3 (n5.k * n1.k) -
    r6 T3 (n5.k * n6.k) - r6 T3 (n1.k * n6.k) +
    r6 T3 n5.k + r6 T3 n1.k + r6 T3 n6.k - r6 T3 1 := by
   rw [hexp]
   repeat first | rw [AddMonoidHom.map_sub] | rw [AddMonoidHom.map_add]
  rw [hpsi_exp, hp_123, hp_12, hp_13, hp_23, hp_1, hp_2, hp_3, hp_one, hH1, hH2, hH3]
  have s1 : (1 + x1) * (1 + x1) = 1 + 2 * x1 := by
   calc (1 + x1) * (1 + x1) = 1 + 2 * x1 + x1 * x1 := by ring
    _ = 1 + 2 * x1 := by rw [hx1_sq, add_zero]
  have s2 : (1 + x2) * (1 + x2) = 1 + 2 * x2 := by
   calc (1 + x2) * (1 + x2) = 1 + 2 * x2 + x2 * x2 := by ring
    _ = 1 + 2 * x2 := by rw [hx2_sq, add_zero]
  have s3 : (1 + x3) * (1 + x3) = 1 + 2 * x3 := by
   calc (1 + x3) * (1 + x3) = 1 + 2 * x3 + x3 * x3 := by ring
    _ = 1 + 2 * x3 := by rw [hx3_sq, add_zero]
  have s12 : (1 + x1) * (1 + x2) * ((1 + x1) * (1 + x2)) = (1 + 2 * x1) * (1 + 2 * x2) := by
   rw [show (1 + x1) * (1 + x2) * ((1 + x1) * (1 + x2)) =
    ((1 + x1) * (1 + x1)) * ((1 + x2) * (1 + x2)) by ring, s1, s2]
  have s13 : (1 + x1) * (1 + x3) * ((1 + x1) * (1 + x3)) = (1 + 2 * x1) * (1 + 2 * x3) := by
   rw [show (1 + x1) * (1 + x3) * ((1 + x1) * (1 + x3)) =
    ((1 + x1) * (1 + x1)) * ((1 + x3) * (1 + x3)) by ring, s1, s3]
  have s23 : (1 + x2) * (1 + x3) * ((1 + x2) * (1 + x3)) = (1 + 2 * x2) * (1 + 2 * x3) := by
   rw [show (1 + x2) * (1 + x3) * ((1 + x2) * (1 + x3)) =
    ((1 + x2) * (1 + x2)) * ((1 + x3) * (1 + x3)) by ring, s2, s3]
  have s123 : (1 + x1) * (1 + x2) * (1 + x3) * ((1 + x1) * (1 + x2) * (1 + x3)) =
   (1 + 2 * x1) * (1 + 2 * x2) * (1 + 2 * x3) := by
   rw [show (1 + x1) * (1 + x2) * (1 + x3) * ((1 + x1) * (1 + x2) * (1 + x3)) =
    ((1 + x1) * (1 + x2) * ((1 + x1) * (1 + x2))) * ((1 + x3) * (1 + x3)) by ring, s12, s3]
  rw [s123, s12, s13, s23, s1, s2, s3]; ring
 have htwo : r6 T3 2 = 2 := by
  rw [show (2 : K0 T3) = 1 + 1 by norm_num, map_add, hp_one]
 have hway1 : r6 T3 PV.k = 2 + 2 * x1 + 2 * x2 + 2 * x3 + (8 * m) • (x1 * x2 * x3) := by
  rw [hPV, map_add, map_add, map_add, map_add, htwo, hpx1, hpx2, hpx3, map_zsmul, hpx123]
  simp only [zsmul_eq_mul]; push_cast; ring
 have halt_k0 : PV.aq.k = (1 + x1) * (1 + x2) * (1 + x3) := by
  rw [a2.ke halt, a1.k0_tensor, a1.k0_tensor, hH1, hH2, hH3]
 have hway2 : r6 T3 PV.k = 2 + 2 * x1 + 2 * x2 + 2 * x3 + (4 * m - 2) • (x1 * x2 * x3) := by
  rw [G9, halt_k0, hPV]
  have hmsq : (m • (x1 * x2 * x3)) * (m • (x1 * x2 * x3)) = 0 := by
   rw [smul_mul_assoc, mul_smul_comm]
   have : x1 * x2 * x3 * (x1 * x2 * x3) = (x1 * x1) * (x2 * x2) * (x3 * x3) := by ring
   rw [this, hx1_sq, zero_mul, zero_mul, smul_zero, smul_zero]
  have hmx1 : x1 * (m • (x1 * x2 * x3)) = 0 := by
   rw [mul_smul_comm, show x1 * (x1 * x2 * x3) = (x1 * x1) * x2 * x3 by ring,
    hx1_sq, zero_mul, zero_mul, smul_zero]
  have hmx2 : x2 * (m • (x1 * x2 * x3)) = 0 := by
   rw [mul_smul_comm, show x2 * (x1 * x2 * x3) = x1 * (x2 * x2) * x3 by ring,
    hx2_sq, mul_zero, zero_mul, smul_zero]
  have hmx3 : x3 * (m • (x1 * x2 * x3)) = 0 := by
   rw [mul_smul_comm, show x3 * (x1 * x2 * x3) = x1 * x2 * (x3 * x3) by ring,
    hx3_sq, mul_zero, smul_zero]
  have hsq : (2 + x1 + x2 + x3 + m • (x1 * x2 * x3)) * (2 + x1 + x2 + x3 + m • (x1 * x2 * x3)) =
   (2 + x1 + x2 + x3) * (2 + x1 + x2 + x3) + (4 * m) • (x1 * x2 * x3) := by
   have : (2 + x1 + x2 + x3 + m • (x1 * x2 * x3)) * (2 + x1 + x2 + x3 + m • (x1 * x2 * x3)) =
    (2 + x1 + x2 + x3) * (2 + x1 + x2 + x3) +
     (4 : ℤ) • (m • (x1 * x2 * x3)) +
     2 * (x1 * (m • (x1 * x2 * x3)) + x2 * (m • (x1 * x2 * x3)) + x3 * (m • (x1 * x2 * x3))) +
     (m • (x1 * x2 * x3)) * (m • (x1 * x2 * x3)) := by
    simp only [zsmul_eq_mul]; push_cast; ring
   rw [this, hmx1, hmx2, hmx3, hmsq, smul_smul]; simp
  have hbase : (2 + x1 + x2 + x3) * (2 + x1 + x2 + x3) =
   4 + 4 * x1 + 4 * x2 + 4 * x3 + 2 * (x1 * x2 + x1 * x3 + x2 * x3) := by
   calc (2 + x1 + x2 + x3) * (2 + x1 + x2 + x3)
         = 4 + 4 * x1 + 4 * x2 + 4 * x3 + 2 * (x1 * x2 + x1 * x3 + x2 * x3) +
          x1 * x1 + x2 * x2 + x3 * x3 := by ring
    _ = _ := by rw [hx1_sq, hx2_sq, hx3_sq]; ring
  rw [hsq, hbase, sub_zsmul]; simp only [zsmul_eq_mul]; push_cast; ring
 have hzero : (4 * m + 2) • (x1 * x2 * x3) = 0 := by
  have heq : (8 * m) • (x1 * x2 * x3) = (4 * m - 2) • (x1 * x2 * x3) := by
   have := hway1.symm.trans hway2
   have hs := congr_arg (fun q => q - (2 + 2 * x1 + 2 * x2 + 2 * x3)) this
   have hL : 2 + 2 * x1 + 2 * x2 + 2 * x3 + (8 * m) • (x1 * x2 * x3) -
    (2 + 2 * x1 + 2 * x2 + 2 * x3) = (8 * m) • (x1 * x2 * x3) := by abel
   have hR : 2 + 2 * x1 + 2 * x2 + 2 * x3 + (4 * m - 2) • (x1 * x2 * x3) -
    (2 + 2 * x1 + 2 * x2 + 2 * x3) = (4 * m - 2) • (x1 * x2 * x3) := by abel
   exact hL.symm.trans (hs.trans hR)
  have : ((8 * m) - (4 * m - 2)) • (x1 * x2 * x3) = 0 := by rw [sub_zsmul, heq]; abel
  rwa [show 8 * m - (4 * m - 2) = 4 * m + 2 by omega] at this
 have htop : q9 Unit (K0.mp (⟨snd, c2_⟩ : C(Unit × S2, S2))
  (q9 S2 (q9 (S2 × S2) (x1 * x2 * x3)))) = 1 := by
  have h12 : x1 * x2 = K0.mp ⟨fst, c1_⟩
   (K0.mp ⟨fst, c1_⟩ xS2 * K0.mp ⟨snd, c2_⟩ xS2) := by
   rw [map_mul, ← K0.map_comp, ← K0.map_comp]; rfl
  rw [h12, k2, k2]
  have h1 : K0.mp (⟨snd, c2_⟩ : C(Unit × S2, S2)) xS2 = K0.mp ⟨fst, c1_⟩ (1 : K0 Unit) *
    K0.mp ⟨snd, c2_⟩ xS2 := by rw [map_one, one_mul]
  rw [h1, k2]
 have hmz : ((4 * m + 2 : ℤ) : ℂ) = 0 := by
  have h := congr_arg (fun q => D9 (q9 Unit (K0.mp (⟨snd, c2_⟩ : C(Unit × S2, S2))
    (q9 S2 (q9 (S2 × S2) q))))) hzero
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, htop, F0, zsmul_eq_mul, mul_one] at h
  simp only [map_zero] at h; exact h
 have : 4 * m + 2 = 0 := Int.cast_eq_zero.mp hmz
 omega
abbrev S5 : Type := { u : Fin 3 → ℂ // ∑ k : Fin 3, normSq (u k) = 1 }
private instance instCompactS5 : CompactSpace S5 := by
 refine isCompact_iff_compactSpace.mp
  (Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) cK) ?_)
 refine isBounded_iff_forall_norm_le.mpr ⟨1, fun u hu => ?_⟩
 change ∑ k : Fin 3, normSq (u k) = 1 at hu
 refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr fun k => ?_
 have hle : normSq (u k) ≤ 1 := by
  rw [← hu]; exact Finset.single_le_sum (fun j _ => normSq_nonneg (u j)) (mU k)
 rw [normSq_eq_norm_sq] at hle; nlinarith [norm_nonneg (u k)]
lemma F2 (M : Q_ 3) (hU : M.conjTranspose * M = 1) (hD : M.det = 1) :
 M 1 1 * M 2 2 - M 2 1 * M 1 2 = star (M 0 0) ∧
 M 2 1 * M 0 2 - M 0 1 * M 2 2 = star (M 1 0) ∧
 M 0 1 * M 1 2 - M 1 1 * M 0 2 = star (M 2 0) := by
 let w : Fin 3 → ℂ := ![M 1 1 * M 2 2 - M 2 1 * M 1 2, M 2 1 * M 0 2 - M 0 1 * M 2 2,
   M 0 1 * M 1 2 - M 1 1 * M 0 2]
 have hw0 : w 0 = M 1 1 * M 2 2 - M 2 1 * M 1 2 := rfl
 have hw1 : w 1 = M 2 1 * M 0 2 - M 0 1 * M 2 2 := rfl
 have hw2 : w 2 = M 0 1 * M 1 2 - M 1 1 * M 0 2 := rfl
 have hc : ∀ j : Fin 3, (∑ l : Fin 3, M l j * w l) = if j = 0 then 1 else 0 := fun j => by
  rw [sU3, hw0, hw1, hw2]; fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, ← hD, det_fin_three]; ring
  · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 3) ≠ 0 by omega, ↓reduceIte]; ring
  · simp only [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, Fin.isValue,
     show (2 : Fin 3) ≠ 0 by omega, ↓reduceIte]; ring
 have hU' : M * M.conjTranspose = 1 := mul_eq_one_comm.mpr hU
 have hw : ∀ k : Fin 3, w k = star (M k 0) := fun k => by
  have hsum : (∑ j : Fin 3, star (M k j) * ∑ l : Fin 3, M l j * w l) = w k := by
   calc (∑ j : Fin 3, star (M k j) * ∑ l : Fin 3, M l j * w l)
         = ∑ l : Fin 3, (∑ j : Fin 3, M l j * star (M k j)) * w l := by
          simp only [mul_sum, sum_mul]; rw [sum_comm]
          exact sCg rfl fun l _ => sCg rfl fun j _ => by ring
    _ = ∑ l : Fin 3, (M * M.conjTranspose) l k * w l := by
     refine sCg rfl fun l _ => ?_
     rw [mAp]; rfl
    _ = w k := by simp [hU', oAp]
  rw [← hsum]; simp [hc]
 exact ⟨hw 0, hw 1, hw 2⟩
lemma d1 (z : ℂ) : star z * z = ((normSq z : ℝ) : ℂ) := by
 rw [mul_comm, rSt, mul_conj]
lemma p6 (z : ℂ) : z * star z = ((normSq z : ℝ) : ℂ) := by
 rw [rSt, mul_conj]
lemma u8 {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0) : 0 < ∑ k : Fin n, normSq (v k) := by
 have ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
 exact lt_of_lt_of_le (normSq_pos.mpr hk)
  (Finset.single_le_sum (fun j _ => normSq_nonneg (v j)) (mU k))
def e9 (u v₁ v₂ : Fin 3 → ℂ) : Q_ 3 := let e₁ : Fin 3 → ℂ :=
  (((sqrt (∑ k : Fin 3, normSq (v₁ k)) : ℝ) : ℂ)⁻¹) • v₁
 let w₂ : Fin 3 → ℂ := v₂ - (∑ k : Fin 3, star (e₁ k) * v₂ k) • e₁
 let e₂ : Fin 3 → ℂ := (((sqrt (∑ k : Fin 3, normSq (w₂ k)) : ℝ) : ℂ)⁻¹) • w₂
 Matrix.of fun k j => ![u k, e₁ k, e₂ k] j
def m3 (u v₁ v₂ : Fin 3 → ℂ) : Q_ 3 := let M₀ := e9 u v₁ v₂
 Matrix.of fun k j => ![M₀ k 0, M₀ k 1, star M₀.det * M₀ k 2] j
lemma k3 {u v₁ v₂ : Fin 3 → ℂ} (hu : ∑ k : Fin 3, normSq (u k) = 1)
 (ho1 : ∑ k : Fin 3, star (u k) * v₁ k = 0)
 (ho2 : ∑ k : Fin 3, star (u k) * v₂ k = 0)
 (hli : LinearIndependent ℂ ![v₁, v₂]) :
 (0 < ∑ k : Fin 3, normSq (v₁ k)) ∧
 (0 < ∑ k : Fin 3, normSq
  ((v₂ - (∑ j : Fin 3, star ((((sqrt (∑ m : Fin 3, normSq (v₁ m)) : ℝ) : ℂ)⁻¹) * v₁ j) * v₂ j) •
   ((((sqrt (∑ m : Fin 3, normSq (v₁ m)) : ℝ) : ℂ)⁻¹) • v₁)) k)) ∧
 (m3 u v₁ v₂).conjTranspose * m3 u v₁ v₂ = 1 ∧
 (m3 u v₁ v₂).det = 1 ∧
 ∀ k : Fin 3, m3 u v₁ v₂ k 0 = u k := by
 have hv1_ne : v₁ ≠ 0 := fun h => by
  have := hli.ne_zero (0 : Fin 2); simp [h] at this
 have hn1 : 0 < ∑ k : Fin 3, normSq (v₁ k) := u8 hv1_ne
 set r₁ : ℝ := sqrt (∑ k : Fin 3, normSq (v₁ k))
 have hr1 : 0 < r₁ := sqrt_pos.mpr hn1; have hr1c : ((r₁ : ℝ) : ℂ) ≠ 0 := oNz.mpr hr1.ne'
 let e₁ : Fin 3 → ℂ := ((r₁ : ℂ)⁻¹) • v₁; let α : ℂ := ∑ k : Fin 3, star (e₁ k) * v₂ k
 let w₂ : Fin 3 → ℂ := v₂ - α • e₁
 have hw2_ne : w₂ ≠ 0 := fun hw => by
  have hrel : (-α * (r₁ : ℂ)⁻¹) • v₁ + (1 : ℂ) • v₂ = 0 := by
   ext k; have hk := congrFun hw k
   simp only [w₂, e₁, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, sEM] at hk ⊢
   linear_combination hk
  have h0 := (Fintype.linearIndependent_iff.mp hli) ![-α * (r₁ : ℂ)⁻¹, 1]
   (by simpa [sU2] using hrel) 1
  norm_num at h0
 have hn2 : 0 < ∑ k : Fin 3, normSq (w₂ k) := u8 hw2_ne
 set r₂ : ℝ := sqrt (∑ k : Fin 3, normSq (w₂ k))
 have hr2 : 0 < r₂ := sqrt_pos.mpr hn2; have hr2c : ((r₂ : ℝ) : ℂ) ≠ 0 := oNz.mpr hr2.ne'
 let e₂ : Fin 3 → ℂ := ((r₂ : ℂ)⁻¹) • w₂
 have hstar_inv : ∀ r : ℝ, star ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := fun r => by
  rw [star_inv₀, rSt, conj_ofReal]
 have h00 : ∑ k : Fin 3, star (u k) * u k = 1 := by
  simp only [d1, ← ofReal_sum, hu, ofReal_one]
 have h11 : ∑ k : Fin 3, star (e₁ k) * e₁ k = 1 := by
  have hsq : (r₁ : ℂ) * (r₁ : ℂ) = ((∑ k : Fin 3, normSq (v₁ k) : ℝ) : ℂ) := by
   exact_mod_cast mul_self_sqrt hn1.le
  calc ∑ k : Fin 3, star (e₁ k) * e₁ k
        = ((r₁ : ℂ)⁻¹ * (r₁ : ℂ)⁻¹) * ∑ k : Fin 3, star (v₁ k) * v₁ k := by
         rw [mul_sum]; refine sCg rfl fun k _ => ?_
         simp only [e₁, Pi.smul_apply, sEM, star_mul, hstar_inv]; ring
   _ = 1 := by
    simp only [d1, ← ofReal_sum, ← hsq]; field_simp [hr1c]
 have h22 : ∑ k : Fin 3, star (e₂ k) * e₂ k = 1 := by
  have hsq : (r₂ : ℂ) * (r₂ : ℂ) = ((∑ k : Fin 3, normSq (w₂ k) : ℝ) : ℂ) := by
   exact_mod_cast mul_self_sqrt hn2.le
  calc ∑ k : Fin 3, star (e₂ k) * e₂ k
        = ((r₂ : ℂ)⁻¹ * (r₂ : ℂ)⁻¹) * ∑ k : Fin 3, star (w₂ k) * w₂ k := by
         rw [mul_sum]; refine sCg rfl fun k _ => ?_
         simp only [e₂, Pi.smul_apply, sEM, star_mul, hstar_inv]; ring
   _ = 1 := by
    simp only [d1, ← ofReal_sum, ← hsq]; field_simp [hr2c]
 have h01 : ∑ k : Fin 3, star (u k) * e₁ k = 0 := by
  have : (∑ k : Fin 3, star (u k) * e₁ k) = (r₁ : ℂ)⁻¹ * ∑ k, star (u k) * v₁ k := by
   rw [mul_sum]; exact sCg rfl fun k _ => by simp [e₁]; ring
  rw [this, ho1, mul_zero]
 have h02 : ∑ k : Fin 3, star (u k) * e₂ k = 0 := by
  have : (∑ k : Fin 3, star (u k) * e₂ k) =
   (r₂ : ℂ)⁻¹ * ((∑ k, star (u k) * v₂ k) - α * ∑ k, star (u k) * e₁ k) := by
   simp only [e₂, w₂, Pi.smul_apply, Pi.sub_apply, sEM, mul_sub, mul_sum, sum_sub_distrib]
   exact congrArg₂ (· - ·) (sCg rfl fun _ _ => by ring)
    (sCg rfl fun _ _ => by ring)
  rw [this, ho2, h01, mul_zero, sub_zero, mul_zero]
 have h12 : ∑ k : Fin 3, star (e₁ k) * e₂ k = 0 := by
  have : (∑ k : Fin 3, star (e₁ k) * e₂ k) =
   (r₂ : ℂ)⁻¹ * (α - α * ∑ k, star (e₁ k) * e₁ k) := by
   have hα : α = ∑ k : Fin 3, star (e₁ k) * v₂ k := rfl
   conv_rhs => rw [hα]
   simp only [e₂, w₂, Pi.smul_apply, Pi.sub_apply, sEM, mul_sub, mul_sum, sum_sub_distrib]
   exact congrArg₂ (· - ·) (sCg rfl fun _ _ => by ring)
    (sCg rfl fun _ _ => by ring)
  rw [this, h11, mul_one, sub_self, mul_zero]
 have hswap : ∀ a b : Fin 3 → ℂ, (∑ k, star (a k) * b k = 0) → ∑ k, star (b k) * a k = 0 :=
  fun a b h => by
   have := congrArg star h
   simpa only [star_sum, star_mul, star_star, star_zero, mul_comm] using this
 have hM0U : (e9 u v₁ v₂).conjTranspose * e9 u v₁ v₂ = 1 := by
  ext i j; change (∑ k : Fin 3, star (![u k, e₁ k, e₂ k] i) * ![u k, e₁ k, e₂ k] j) = (1 : Q_ 3) i j
  fin_cases i <;> fin_cases j <;>
   simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl,
    Fin.isValue, cons_val_zero, cons_val_one, cons_val,
    oAp, ↓reduceIte, show (0 : Fin 3) ≠ 1 by omega, show (0 : Fin 3) ≠ 2 by omega,
    show (1 : Fin 3) ≠ 0 by omega, show (1 : Fin 3) ≠ 2 by omega,
    show (2 : Fin 3) ≠ 0 by omega, show (2 : Fin 3) ≠ 1 by omega,
    h00, h11, h22, h01, h02, h12, hswap u e₁ h01, hswap u e₂ h02, hswap e₁ e₂ h12]
 have hdet1 : star (e9 u v₁ v₂).det * (e9 u v₁ v₂).det = 1 := by
  have := congrArg Matrix.det hM0U
  rwa [det_mul, Matrix.det_conjTranspose, det_one] at this
 refine ⟨hn1, hn2, ?_, ?_, fun k => rfl⟩
 · ext i j
   rw [mAp]
   have hcell : ∀ i' j' : Fin 3, (∑ k : Fin 3, star (e9 u v₁ v₂ k i') * e9 u v₁ v₂ k j') =
     if i' = j' then 1 else 0 := fun i' j' => by
    simpa [mAp, oAp] using congrFun (congrFun hM0U i') j'
   fin_cases i <;> fin_cases j
   · exact hcell 0 0
   · exact hcell 0 1
   · calc (∑ k : Fin 3, star (e9 u v₁ v₂ k 0) *
           (star (e9 u v₁ v₂).det * e9 u v₁ v₂ k 2))
           = star (e9 u v₁ v₂).det * ∑ k, star (e9 u v₁ v₂ k 0) * e9 u v₁ v₂ k 2 := by
            rw [mul_sum]; exact sCg rfl fun k _ => by ring
      _ = 0 := by rw [hcell 0 2]; simp
   · exact hcell 1 0
   · exact hcell 1 1
   · calc (∑ k : Fin 3, star (e9 u v₁ v₂ k 1) *
           (star (e9 u v₁ v₂).det * e9 u v₁ v₂ k 2))
           = star (e9 u v₁ v₂).det * ∑ k, star (e9 u v₁ v₂ k 1) * e9 u v₁ v₂ k 2 := by
            rw [mul_sum]; exact sCg rfl fun k _ => by ring
      _ = 0 := by rw [hcell 1 2]; simp
   · calc (∑ k : Fin 3, star (star (e9 u v₁ v₂).det * e9 u v₁ v₂ k 2) *
           e9 u v₁ v₂ k 0)
           = (e9 u v₁ v₂).det * ∑ k, star (e9 u v₁ v₂ k 2) * e9 u v₁ v₂ k 0 := by
            rw [mul_sum]; exact sCg rfl fun k _ => by simp only [star_mul, star_star]; ring
      _ = 0 := by rw [hcell 2 0]; simp
   · calc (∑ k : Fin 3, star (star (e9 u v₁ v₂).det * e9 u v₁ v₂ k 2) *
           e9 u v₁ v₂ k 1)
           = (e9 u v₁ v₂).det * ∑ k, star (e9 u v₁ v₂ k 2) * e9 u v₁ v₂ k 1 := by
            rw [mul_sum]; exact sCg rfl fun k _ => by simp only [star_mul, star_star]; ring
      _ = 0 := by rw [hcell 2 1]; simp
   · calc (∑ k : Fin 3, star (star (e9 u v₁ v₂).det * e9 u v₁ v₂ k 2) *
           (star (e9 u v₁ v₂).det * e9 u v₁ v₂ k 2))
           = (star (e9 u v₁ v₂).det * (e9 u v₁ v₂).det) *
            ∑ k, star (e9 u v₁ v₂ k 2) * e9 u v₁ v₂ k 2 := by
            rw [mul_sum]; exact sCg rfl fun k _ => by simp only [star_mul, star_star]; ring
      _ = 1 := by rw [hdet1, hcell 2 2]; simp
 · dsimp only [m3]
   have : (Matrix.of fun k j : Fin 3 => ![e9 u v₁ v₂ k 0, e9 u v₁ v₂ k 1,
     star (e9 u v₁ v₂).det * e9 u v₁ v₂ k 2] j).det =
    star (e9 u v₁ v₂).det * (e9 u v₁ v₂).det := by
    simp only [det_fin_three, Matrix.of_apply, Fin.isValue, cons_val_zero,
     cons_val_one, cons_val]; ring
   rw [this, hdet1]
lemma y5 {Y : Type} [TS Y]
 {u v₁ v₂ : Y → Fin 3 → ℂ} (hcu : Continuous u) (hcv₁ : Continuous v₁) (hcv₂ : Continuous v₂)
 (hu : ∀ y, ∑ k : Fin 3, normSq (u y k) = 1)
 (ho1 : ∀ y, ∑ k : Fin 3, star (u y k) * v₁ y k = 0)
 (ho2 : ∀ y, ∑ k : Fin 3, star (u y k) * v₂ y k = 0)
 (hli : ∀ y, LinearIndependent ℂ ![v₁ y, v₂ y]) :
 Continuous (fun y => m3 (u y) (v₁ y) (v₂ y)) := by
 have hpre : Continuous (fun y => e9 (u y) (v₁ y) (v₂ y)) := by
  have hce1 : Continuous (fun y => (((sqrt (∑ k : Fin 3, normSq (v₁ y k)) : ℝ) : ℂ)⁻¹) • v₁ y) :=
   (Continuous.inv₀
    (cOR.comp (cSq.comp (by fun_prop)) :
     Continuous fun y : Y => ((sqrt (∑ k : Fin 3, normSq (v₁ y k)) : ℝ) : ℂ))
    fun y => oNz.mpr (sqrt_pos.mpr (k3 (hu y) (ho1 y) (ho2 y) (hli y)).1).ne').smul hcv₁
  let e₁ : Y → Fin 3 → ℂ := fun y => (((sqrt (∑ k : Fin 3, normSq (v₁ y k)) : ℝ) : ℂ)⁻¹) • v₁ y
  have hcw2 : Continuous (fun y => v₂ y - (∑ k : Fin 3, star (e₁ y k) * v₂ y k) • e₁ y) :=
   hcv₂.sub ((continuous_finsetSum _ fun k _ =>
    (continuous_star.comp ((cAp k).comp hce1)).mul ((cAp k).comp hcv₂)).smul hce1)
  let w₂ : Y → Fin 3 → ℂ := fun y => v₂ y - (∑ k : Fin 3, star (e₁ y k) * v₂ y k) • e₁ y
  have hce2 : Continuous (fun y => (((sqrt (∑ k : Fin 3, normSq (w₂ y k)) : ℝ) : ℂ)⁻¹) • w₂ y) :=
   (Continuous.inv₀
    (cOR.comp (cSq.comp (by fun_prop)) :
     Continuous fun y : Y => ((sqrt (∑ k : Fin 3, normSq (w₂ y k)) : ℝ) : ℂ))
    fun y => oNz.mpr (sqrt_pos.mpr (k3 (hu y) (ho1 y) (ho2 y) (hli y)).2.1).ne').smul
    (show Continuous w₂ from hcw2)
  refine cMt fun k j => ?_
  fin_cases j
  · exact (cAp k).comp hcu
  · exact (cAp k).comp hce1
  · exact (cAp k).comp hce2
 unfold m3; refine cMt fun k j => ?_
 fin_cases j <;> dsimp only [Matrix.of_apply, Fin.isValue, cons_val_zero, cons_val_one, cons_val]
 · exact (cAA k 0).comp hpre
 · exact (cAA k 1).comp hpre
 · exact (continuous_star.comp hpre.matrix_det).mul ((cAA k 2).comp hpre)
lemma C4 (u : S5) : ∃ M : Q_ 3,
  M.conjTranspose * M = 1 ∧ M.det = 1 ∧ ∀ k : Fin 3, M k 0 = u.1 k := by
 have hne : u.1 ≠ 0 := fun h => by have := u.2; simp [h] at this
 have ⟨k₀, hk₀⟩ : ∃ k : Fin 3, u.1 k ≠ 0 := Function.ne_iff.mp hne; let i₁ : Fin 3 := ![1, 0, 0] k₀
 let i₂ : Fin 3 := ![2, 2, 1] k₀
 let proj : Fin 3 → Fin 3 → ℂ := fun i k => (if k = i then 1 else 0) - star (u.1 i) * u.1 k
 have ho : ∀ i : Fin 3, ∑ k : Fin 3, star (u.1 k) * proj i k = 0 := fun i => by
  have hu1 : ∑ k : Fin 3, star (u.1 k) * u.1 k = 1 := by
   simp only [d1, ← ofReal_sum, u.2, ofReal_one]
  calc ∑ k : Fin 3, star (u.1 k) * proj i k
        = (∑ k : Fin 3, if k = i then star (u.1 k) else 0) -
         star (u.1 i) * ∑ k : Fin 3, star (u.1 k) * u.1 k := by
         simp only [proj, mul_sub, sum_sub_distrib, mul_sum]; congr 1
         · exact sCg rfl fun k _ => by split_ifs <;> ring
         · exact sCg rfl fun k _ => by ring
   _ = 0 := by simp only [Finset.sum_ite_eq', mU, ↓reduceIte, hu1, mul_one, sub_self]
 have hli : LinearIndependent ℂ ![proj i₁, proj i₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum0 : g 0 * star (u.1 i₁) + g 1 * star (u.1 i₂) = 0 := by
   have hk := congrFun hg k₀; have h1 : k₀ ≠ i₁ := by fin_cases k₀ <;> simp [i₁]
   have h2 : k₀ ≠ i₂ := by fin_cases k₀ <;> simp [i₂]
   simp only [sU2, Fin.isValue, cons_val_zero, cons_val_one,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, sEM, proj, h1, h2, ↓reduceIte,
    zero_sub] at hk
   have : -(g 0 * star (u.1 i₁) + g 1 * star (u.1 i₂)) * u.1 k₀ = 0 := by
    linear_combination hk
   exact neg_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hk₀)
  have h12 : i₁ ≠ i₂ := by fin_cases k₀ <;> simp [i₁, i₂]
  intro a; fin_cases a
  · have h := congrFun hg i₁
    simp only [sU2, Fin.isValue, cons_val_zero, cons_val_one,
     Pi.add_apply, Pi.smul_apply, Pi.zero_apply, sEM, proj, h12, ↓reduceIte] at h
    change g 0 = 0; linear_combination h + hsum0 * u.1 i₁
  · have h := congrFun hg i₂
    simp only [sU2, Fin.isValue, cons_val_zero, cons_val_one,
     Pi.add_apply, Pi.smul_apply, Pi.zero_apply, sEM, proj, Ne.symm h12,
     ↓reduceIte] at h
    change g 1 = 0; linear_combination h + hsum0 * u.1 i₂
 obtain ⟨_, _, hU, hD, hcol⟩ := k3 u.2 (ho i₁) (ho i₂) hli
 exact ⟨m3 u.1 (proj i₁) (proj i₂), hU, hD, hcol⟩
lemma q2 {X Y : Type} [TS X] [TS Y]
 {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hcov : ∀ x, x ∈ A ∨ x ∈ B)
 {f g : X → Y} (hf : ContinuousOn f A) (hg : ContinuousOn g B)
 [DecidablePred (· ∈ A)]
 (hfg : ∀ x, x ∈ A → x ∈ B → f x = g x) :
 Continuous (fun x => if x ∈ A then f x else g x) := by
 rw [continuous_iff_isClosed]; intro K hK
 obtain ⟨C₁, hC₁, hE₁⟩ := continuousOn_iff_isClosed.mp hf K hK
 obtain ⟨C₂, hC₂, hE₂⟩ := continuousOn_iff_isClosed.mp hg K hK
 convert (hC₁.inter hA).union (hC₂.inter hB) using 1
 ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]; by_cases hxA : x ∈ A
 · have h1 : f x ∈ K ↔ x ∈ C₁ := by
    have := Set.ext_iff.mp hE₁ x; simp [hxA] at this; exact this
   simp only [hxA, ↓reduceIte, and_true]; refine ⟨fun hk => Or.inl (h1.mp hk), ?_⟩
   rintro (hc1 | ⟨hc2, hxB⟩)
   · exact h1.mpr hc1
   · rw [hfg x hxA hxB]
     have := Set.ext_iff.mp hE₂ x; simp [hxB] at this; exact this.mpr hc2
 · have hxB : x ∈ B := (hcov x).resolve_left hxA
   have h2 : g x ∈ K ↔ x ∈ C₂ := by
    have := Set.ext_iff.mp hE₂ x; simp [hxB] at this; exact this
   simp [hxA, hxB, h2]
def d8 (z : ℂ) : Fin 2 → ℂ := (((sqrt (1 + normSq z) : ℝ) : ℂ)⁻¹) • ![1, star z]
lemma m9 (z : ℂ) : ∑ a : Fin 2, normSq (d8 z a) = 1 := by
 have hpos : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
 simp only [d8, sU2, Fin.isValue, Pi.smul_apply, sEM,
  cons_val_zero, cons_val_one, map_mul, map_inv₀, normSq_ofReal,
  mul_self_sqrt hpos.le, normSq_one, rSt, normSq_conj]
 field_simp [hpos.ne']
lemma m7 (z : ℂ) (a b : Fin 2) : b7.mt (ofC z) a b = d8 z a * star (d8 z b) := by
 have hpos : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
 have hne : ((1 + normSq z : ℝ) : ℂ) ≠ 0 := oNz.mpr hpos.ne'
 have hsq : ((sqrt (1 + normSq z) : ℝ) : ℂ) *
  ((sqrt (1 + normSq z) : ℝ) : ℂ) = ((1 + normSq z : ℝ) : ℂ) := by
  exact_mod_cast mul_self_sqrt hpos.le
 have hsc : star (((sqrt (1 + normSq z) : ℝ) : ℂ)⁻¹) =
  ((sqrt (1 + normSq z) : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀, rSt, conj_ofReal]
 have hrs : ((sqrt (1 + normSq z) : ℝ) : ℂ)⁻¹ *
  ((sqrt (1 + normSq z) : ℝ) : ℂ)⁻¹ = ((1 + normSq z : ℝ) : ℂ)⁻¹ := by
  rw [← mul_inv, hsq]
 let c : ℂ := ((sqrt (1 + normSq z) : ℝ) : ℂ)⁻¹
 have hcc : c * c = ((1 + normSq z : ℝ) : ℂ)⁻¹ := hrs; have hcs : star c = c := hsc
 fin_cases a <;> fin_cases b
 · change (2⁻¹ : ℂ) * ((1 - (normSq z - 1) / (1 + normSq z) : ℝ) : ℂ) =
    c * 1 * star (c * 1)
   have hne' : (1 : ℂ) + (normSq z : ℂ) ≠ 0 := by exact_mod_cast hne
   rw [mul_one, hcs, hcc]; push_cast; field_simp [hne']; ring
 · change (2⁻¹ : ℂ) * (2 * z / ((1 + normSq z : ℝ) : ℂ)) = c * 1 * star (c * star z)
   have hne' : (1 : ℂ) + (normSq z : ℂ) ≠ 0 := by exact_mod_cast hne
   rw [mul_one, star_mul, hcs, star_star, show c * (z * c) = (c * c) * z by ring, hcc]
   push_cast; field_simp [hne']
 · change (2⁻¹ : ℂ) * star (2 * z / ((1 + normSq z : ℝ) : ℂ)) = c * star z * star (c * 1)
   rw [mul_one, hcs, star_div₀, star_mul, star_ofNat,
    show star ((1 + normSq z : ℝ) : ℂ) = ((1 + normSq z : ℝ) : ℂ) by
     rw [rSt, conj_ofReal], mul_right_comm, hcc]
   field_simp [hne]
 · change (2⁻¹ : ℂ) * ((1 + (normSq z - 1) / (1 + normSq z) : ℝ) : ℂ) =
    c * star z * star (c * star z)
   have hne' : (1 : ℂ) + (normSq z : ℂ) ≠ 0 := by exact_mod_cast hne
   rw [star_mul, hcs, star_star, show c * star z * (z * c) = (c * c) * (star z * z) by ring,
    hcc, d1]
   push_cast; field_simp [hne']; ring
lemma s6 (p : S2) : ∃ e : Fin 2 → ℂ, (∑ a : Fin 2, normSq (e a) = 1) ∧
  ∀ a b : Fin 2, b7.mt p a b = e a * star (e b) := by
 by_cases hp : p = c6
 · subst hp
   refine ⟨![0, 1], by simp, fun a b => ?_⟩
   fin_cases a <;> fin_cases b <;> (simp [b7, c6]; try norm_num)
 · refine ⟨d8 (toC p), m9 (toC p), fun a b => ?_⟩
   conv_lhs => rw [← z7 hp]
   exact m7 (toC p) a b
def s4 (p : S2) : Fin 2 → ℂ := fun a => b7.mt p a 1
lemma E1 (p : S2) : ∑ a : Fin 2, normSq (s4 p a) = (1 + p.1.2) / 2 := by
 have hz : normSq p.1.1 = 1 - p.1.2 ^ 2 := by linarith [p.2]
 rw [sU2]
 change normSq ((2⁻¹ : ℂ) * p.1.1) + normSq ((2⁻¹ : ℂ) * ((1 + p.1.2 : ℝ) : ℂ)) = (1 + p.1.2) / 2
 simp only [map_mul, map_inv₀, Complex.normSq_ofNat, normSq_ofReal, hz]; ring
lemma G0 (z : ℂ) (a : Fin 2) : s4 (ofC z) a = (z / ((sqrt (1 + normSq z) : ℝ) : ℂ)) * d8 z a := by
 rw [s4, m7]
 simp only [d8, Fin.isValue, Pi.smul_apply, sEM, cons_val_one,
  Matrix.cons_val_fin_one, star_mul, star_inv₀, star_star]
 rw [show star ((sqrt (1 + normSq z) : ℝ) : ℂ) =
  ((sqrt (1 + normSq z) : ℝ) : ℂ) by rw [rSt, conj_ofReal]]
 ring
def f3 (q : T3) : Fin 3 → S2 := ![q.1.1, q.1.2, q.2]
def u9 (z : Fin 3 → ℂ) : T3 := ((ofC (z 0), ofC (z 1)), ofC (z 2))
def v4 (q : T3) : Fin 3 → ℂ := fun k => toC (f3 q k)
def h7 : Fin 3 × Fin 2 ≃ Fin 6 where
 toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
 invFun i := (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
 left_inv p := by ext <;> dsimp only <;> omega
 right_inv i := by ext; dsimp only; omega
def H9 (k : Fin 3) (a : Fin 2) : Fin 8 := fS (m := 6) (n := 2) (Sum.inl (h7 (k, a)))
def I5 (b : Fin 2) : Fin 8 := fS (m := 6) (n := 2) (Sum.inr b)
lemma H7 {k l : Fin 3} {a b : Fin 2} (h : H9 k a = H9 l b) : k = l ∧ a = b := by
 have := h7.injective (Sum.inl.inj (fS.injective h))
 exact ⟨congrArg fst this, congrArg snd this⟩
def t6 : a1 T3 6 := (n5.ds n1).ds n6
lemma u5 (q : T3) (k l : Fin 3) (a b : Fin 2) : t6.mt q (h7 (k, a)) (h7 (l, b)) =
  if k = l then b7.mt (f3 q k) a b else 0 := by
 fin_cases k <;> fin_cases l <;> fin_cases a <;> fin_cases b <;> rfl
def f9 (x y : Fin 8 → ℂ) (p : Fin (8 * 8)) : ℂ := ((sqrt 2 : ℝ) : ℂ)⁻¹ *
  (x (fP.symm p).1 * y (fP.symm p).2 - y (fP.symm p).1 * x (fP.symm p).2)
lemma B1 (F₁ F₂ : Fin 8 → ℂ) (p q : Fin (8 * 8)) : f9 F₁ F₂ p * star (f9 F₁ F₂ q) = (2⁻¹ : ℂ) *
   ((F₁ (fP.symm p).1 * star (F₁ (fP.symm q).1) +
    F₂ (fP.symm p).1 * star (F₂ (fP.symm q).1)) *
    (F₁ (fP.symm p).2 * star (F₁ (fP.symm q).2) + F₂ (fP.symm p).2 * star (F₂ (fP.symm q).2)) -
    (F₁ (fP.symm p).1 * star (F₁ (fP.symm q).2) + F₂ (fP.symm p).1 * star (F₂ (fP.symm q).2)) *
    (F₁ (fP.symm p).2 * star (F₁ (fP.symm q).1) + F₂ (fP.symm p).2 * star (F₂ (fP.symm q).1))) := by
 have hsq : ((sqrt 2 : ℝ) : ℂ)⁻¹ * ((sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
  rw [← mul_inv]; congr 1; exact_mod_cast mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
 have hsc : star (((sqrt 2 : ℝ) : ℂ)⁻¹) = ((sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀, rSt, conj_ofReal]
 simp only [f9, star_mul, star_sub, hsc]
 calc _ = (((sqrt 2 : ℝ) : ℂ)⁻¹ * ((sqrt 2 : ℝ) : ℂ)⁻¹) *
       ((F₁ (fP.symm p).1 * F₂ (fP.symm p).2 -
        F₂ (fP.symm p).1 * F₁ (fP.symm p).2) *
        (star (F₁ (fP.symm q).1) * star (F₂ (fP.symm q).2) -
         star (F₂ (fP.symm q).1) * star (F₁ (fP.symm q).2))) := by
       ring
  _ = _ := by rw [hsq]; ring
lemma F8 {F₁ F₂ : Fin 8 → ℂ} (h11 : ∑ a : Fin 8, star (F₁ a) * F₁ a = 1)
 (h22 : ∑ a : Fin 8, star (F₂ a) * F₂ a = 1)
 (h12 : ∑ a : Fin 8, star (F₁ a) * F₂ a = 0) :
 ∑ p : Fin (8 * 8), star (f9 F₁ F₂ p) * f9 F₁ F₂ p = 1 := by
 have h21 : ∑ a : Fin 8, star (F₂ a) * F₁ a = 0 := by
  simpa only [star_sum, star_mul, star_star, star_zero, mul_comm] using congrArg star h12
 rw [← fP.sum_comp, sPT]
 have hterm : ∀ a b : Fin 8, star (f9 F₁ F₂ (fP (a, b))) *
   f9 F₁ F₂ (fP (a, b)) =
  (2⁻¹ : ℂ) * ((star (F₁ a) * F₁ a) * (star (F₂ b) * F₂ b) -
   (star (F₁ a) * F₂ a) * (star (F₂ b) * F₁ b) -
   (star (F₂ a) * F₁ a) * (star (F₁ b) * F₂ b) +
   (star (F₂ a) * F₂ a) * (star (F₁ b) * F₁ b)) := fun a b => by
  rw [mul_comm, B1]; simp only [pSa]; ring
 simp only [hterm, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← sum_mul, h11, h22, h12, h21]
 norm_num
lemma G7 (E : Fin 3 → Fin 8 → ℂ) (M : Q_ 3)
 (hU : M.conjTranspose * M = 1) (hD : M.det = 1) (c : Fin 3 → ℂ)
 (Shat : Fin 8 → ℂ) (hS : ∀ k : Fin 3, (∑ a : Fin 8, star (Shat a) * E k a) = star (M k 0))
 (p : Fin (8 * 8)) :
 let w : Fin 3 → Fin 8 → ℂ := fun k a => c k * E k a
 let sk : Fin 3 → ℂ := fun k => ∑ a : Fin 8, star (Shat a) * w k a
 let F₁ : Fin 8 → ℂ := fun a => ∑ k : Fin 3, M k 1 * E k a
 let F₂ : Fin 8 → ℂ := fun a => ∑ k : Fin 3, M k 2 * E k a
 sk 0 * f9 (w 1) (w 2) p + sk 1 * f9 (w 2) (w 0) p + sk 2 * f9 (w 0) (w 1) p =
  f9 F₁ F₂ p * (c 0 * c 1 * c 2) := by
 intro w sk F₁ F₂; obtain ⟨hm0, hm1, hm2⟩ := F2 M hU hD
 have hsk : ∀ k : Fin 3, sk k = c k * star (M k 0) := fun k => by
  dsimp only [sk, w]
  rw [show (∑ a : Fin 8, star (Shat a) * (c k * E k a)) =
   c k * ∑ a : Fin 8, star (Shat a) * E k a by
    rw [mul_sum]; exact sCg rfl fun a _ => by ring, hS k]
 have hw : f9 F₁ F₂ p = star (M 0 0) * f9 (E 1) (E 2) p + star (M 1 0) * f9 (E 2) (E 0) p +
  star (M 2 0) * f9 (E 0) (E 1) p := by
  rw [← hm0, ← hm1, ← hm2]; simp only [f9, F₁, F₂, sU3, Fin.isValue]; ring
 rw [hsk 0, hsk 1, hsk 2, hw]; simp only [f9, w, Fin.isValue]; ring
lemma F4 (q : T3) (ek : Fin 3 → Fin 2 → ℂ)
 (hek : ∀ k a b, b7.mt (f3 q k) a b = ek k a * star (ek k b)) :
 let η : Fin ((2 * 2) * 2) → ℂ := fun r =>
  let r12 := (fP.symm r).1; let b2 := (fP.symm r).2
  let b0 := (fP.symm r12).1; let b1 := (fP.symm r12).2
  ek 0 b0 * ek 1 b1 * ek 2 b2
 (∀ r r', ((n5.tn n1).tn n6).mt q r r' = η r * star (η r')) ∧
 (∀ (_ : ∀ k, ∑ a : Fin 2, normSq (ek k a) = 1),
  ∑ r : Fin ((2 * 2) * 2), star (η r) * η r = 1) := by
 intro η; refine ⟨fun r r' => ?_, fun hu => ?_⟩
 · change a7 (a7 (b7.mt (f3 q 0)) (b7.mt (f3 q 1)))
    (b7.mt (f3 q 2)) r r' = _
   simp only [a7, rAp, bAp, Matrix.kroneckerMap_apply, hek, η, star_mul]; ring
 · have h1 : ∀ k : Fin 3, ∑ a : Fin 2, star (ek k a) * ek k a = 1 := fun k => by
    simp only [d1, ← ofReal_sum, hu k, ofReal_one]
   rw [← fP.sum_comp, sPT]; simp only [← fP.sum_comp, sPT, η, pSa, star_mul]
   have hstep : ∀ b0 b1 : Fin 2, (∑ b2 : Fin 2,
    star (ek 2 b2) * (star (ek 1 b1) * star (ek 0 b0)) * (ek 0 b0 * ek 1 b1 * ek 2 b2)) =
    (star (ek 0 b0) * ek 0 b0) * (star (ek 1 b1) * ek 1 b1) := fun b0 b1 => by
    have : (∑ b2 : Fin 2,
     star (ek 2 b2) * (star (ek 1 b1) * star (ek 0 b0)) * (ek 0 b0 * ek 1 b1 * ek 2 b2)) =
     (star (ek 0 b0) * ek 0 b0) * (star (ek 1 b1) * ek 1 b1) *
      ∑ b2 : Fin 2, star (ek 2 b2) * ek 2 b2 := by
     rw [mul_sum]; exact sCg rfl fun _ _ => by ring
    rw [this, h1 2, mul_one]
   simp only [hstep, ← mul_sum, h1 1, mul_one, h1 0]
private lemma D8 (E : Fin 3 → Fin 8 → ℂ)
 (heO : ∀ k l : Fin 3, ∑ a : Fin 8, star (E k a) * E l a = if k = l then 1 else 0)
 (M : Q_ 3) (hMU : M.conjTranspose * M = 1) (b₁ b₂ : Fin 2) :
 (∑ a : Fin 8, star (∑ k : Fin 3, M k b₁.succ * E k a) *
  (∑ l : Fin 3, M l b₂.succ * E l a)) = if b₁ = b₂ then 1 else 0 := by
 have hterm : ∀ k l : Fin 3, (∑ a : Fin 8, star (M k b₁.succ * E k a) * (M l b₂.succ * E l a)) =
  (star (M k b₁.succ) * M l b₂.succ) * (if k = l then 1 else 0) := fun k l => by
  rw [← heO k l, mul_sum]; exact sCg rfl fun a _ => by rw [star_mul]; ring
 have h1 : (∑ a : Fin 8, star (∑ k : Fin 3, M k b₁.succ * E k a) *
  (∑ l : Fin 3, M l b₂.succ * E l a)) =
  ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 8,
   star (M k b₁.succ * E k a) * (M l b₂.succ * E l a) := by
  simp only [star_sum, sum_mul]; simp only [mul_sum]
  rw [sum_comm]; refine sCg rfl fun _ _ => sum_comm
 rw [h1]; simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mU, ↓reduceIte]
 have hm : (∑ k : Fin 3,
   star (M k b₁.succ) * M k b₂.succ) = (M.conjTranspose * M) b₁.succ b₂.succ := by
  simp only [mAp, conjTranspose_apply]
 rw [hm, hMU, oAp]; fin_cases b₁ <;> fin_cases b₂ <;> rfl
theorem D3 (A : C(S5, Q_ 3)) (hAU : ∀ u : S5, (A u).conjTranspose * A u = 1)
 (hAD : ∀ u : S5, (A u).det = 1)
 (hA0 : ∀ (u : S5) (k : Fin 3), A u k 0 = u.1 k) : False := by
 classical
 let SVec : T3 → Fin 6 → ℂ := fun q i => s4 (f3 q (h7.symm i).1) (h7.symm i).2
 have hcSVec : Continuous SVec := continuous_pi fun i => by
  dsimp only [SVec, s4, f3]
  have hck : Continuous fun q : T3 => (![q.1.1, q.1.2, q.2] : Fin 3 → S2) (h7.symm i).1 := by
   rcases h7.symm i with ⟨k, _⟩; fin_cases k <;> dsimp only <;> fun_prop
  exact (cAA (h7.symm i).2 1).comp (b7.mt.2.comp hck)
 let snorm2 : T3 → ℝ := fun q => ∑ i : Fin 6, normSq (SVec q i)
 have hcsnorm2 : Continuous snorm2 := by fun_prop
 have hsnorm2_eq : ∀ q : T3, snorm2 q = ∑ k : Fin 3, (1 + (f3 q k).1.2) / 2 := fun q => by
  dsimp only [snorm2, SVec]; rw [← h7.sum_comp, sPT]; simp only [h7.symm_apply_apply, E1]
 have hPMS : ∀ q : T3, (t6.mt q).mulVec (SVec q) = SVec q := fun q => by
  ext i; obtain ⟨⟨k, a⟩, rfl⟩ := h7.surjective i
  simp only [mulVec, dotProduct, ← h7.sum_comp, sPT, u5, SVec, h7.symm_apply_apply]; rw [s1_ k]
  · simp only [↓reduceIte, s4, ← mAp, b7.im]
  · intro l _ hlk; simp [Ne.symm hlk]
  · intro hf; exact fEl (hf (mU k))
 have hPM_herm : ∀ q : T3, (t6.mt q).conjTranspose = t6.mt q := fun q => by
  ext i j; obtain ⟨⟨k, a⟩, rfl⟩ := h7.surjective i; obtain ⟨⟨l, b⟩, rfl⟩ := h7.surjective j
  change star (t6.mt q (h7 (l, b)) (h7 (k, a))) = t6.mt q (h7 (k, a)) (h7 (l, b)); rw [u5, u5]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    obtain ⟨e, _, he⟩ := s6 (f3 q k); rw [he b a, he a b, star_mul, star_star, mul_comm]
  · simp [hkl, Ne.symm hkl]
 let PSMat : T3 → Q_ 6 := fun q i j => (((snorm2 q : ℝ) : ℂ)⁻¹) * (SVec q i * star (SVec q j))
 let PVplus : T3 → Q_ 6 := fun q => t6.mt q - PSMat q
 have hPS_props : ∀ q : T3, 0 < snorm2 q →
  PSMat q * PSMat q = PSMat q ∧ t6.mt q * PSMat q = PSMat q ∧
  PSMat q * t6.mt q = PSMat q ∧ PVplus q * PVplus q = PVplus q := fun q hpos => by
  have hne : ((snorm2 q : ℝ) : ℂ) ≠ 0 := oNz.mpr hpos.ne'
  have hss : ∑ m : Fin 6, star (SVec q m) * SVec q m = ((snorm2 q : ℝ) : ℂ) := by
   simp only [d1, ← ofReal_sum, snorm2]
  have h1 : PSMat q * PSMat q = PSMat q := by
   ext i j; rw [mAp]
   calc ∑ m : Fin 6, ((snorm2 q : ℂ)⁻¹ * (SVec q i * star (SVec q m))) *
         ((snorm2 q : ℂ)⁻¹ * (SVec q m * star (SVec q j)))
         = ((snorm2 q : ℂ)⁻¹ * (SVec q i * star (SVec q j))) *
          ((snorm2 q : ℂ)⁻¹ * ∑ m : Fin 6, star (SVec q m) * SVec q m) := by
          simp only [mul_sum]; exact sCg rfl fun m _ => by ring
    _ = PSMat q i j := by rw [hss, inv_mul_cancel₀ hne, mul_one]
  have h2 : t6.mt q * PSMat q = PSMat q := by
   ext i j; rw [mAp]
   calc ∑ m : Fin 6, t6.mt q i m * ((snorm2 q : ℂ)⁻¹ * (SVec q m * star (SVec q j)))
         = (snorm2 q : ℂ)⁻¹ * ((∑ m : Fin 6, t6.mt q i m * SVec q m) * star (SVec q j)) := by
          simp only [mul_sum, sum_mul]; exact sCg rfl fun m _ => by ring
    _ = PSMat q i j := by
     have := congrFun (hPMS q) i; simp only [mulVec, dotProduct] at this
     rw [this]
  have h3 : PSMat q * t6.mt q = PSMat q := by
   have hh : (PSMat q).conjTranspose = PSMat q := by
    ext i j; change star (PSMat q j i) = PSMat q i j
    simp only [PSMat, star_mul, star_inv₀, star_star]
    rw [show star ((snorm2 q : ℝ) : ℂ) = ((snorm2 q : ℝ) : ℂ) by
     rw [rSt, conj_ofReal]]; ring
   have := congrArg conjTranspose h2
   rwa [Matrix.conjTranspose_mul, hh, hPM_herm q] at this
  refine ⟨h1, h2, h3, ?_⟩
  dsimp only [PVplus]; rw [sub_mul, mul_sub, mul_sub, t6.im q, h1, h2, h3]; abel
 let Ufin : Set T3 := { q | q.1.1 ≠ c6 ∧ q.1.2 ≠ c6 ∧ q.2 ≠ c6 }
 have hUfin_open : IsOpen Ufin := ((isOpen_ne.preimage (c1_.comp c1_)).inter
   ((isOpen_ne.preimage (c2_.comp c1_)).inter (isOpen_ne.preimage c2_)))
 have htoC_cont : ContinuousOn toC { p : S2 | p ≠ c6 } := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
  exact oNz.mpr (sub_ne_zero.mpr (Ne.symm (mt (k5 p).mpr hp)))
 have htoC3_cont : ContinuousOn v4 Ufin := by
  refine continuousOn_pi.mpr fun k => ?_
  fin_cases k
  · exact htoC_cont.comp (by fun_prop : Continuous fun q : T3 => q.1.1).continuousOn fun q h => h.1
  · exact htoC_cont.comp (by fun_prop : Continuous fun q : T3 => q.1.2).continuousOn fun q h =>
     h.2.1
  · exact htoC_cont.comp (by fun_prop : Continuous fun q : T3 => q.2).continuousOn fun q h => h.2.2
 have hofC_ne : ∀ z : ℂ, ofC z ≠ c6 := fun z h => by
  have hpos : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
  have ht : (normSq z - 1) / (1 + normSq z) = 1 := (k5 _).mp h
  rw [div_eq_one_iff_eq hpos.ne'] at ht; linarith
 have hofC3_cont : Continuous u9 := ((i4.comp (cAp 0)).prodMk (i4.comp (cAp 1))).prodMk
   (i4.comp (cAp 2))
 have htoC3_ofC3 : ∀ z : Fin 3 → ℂ, v4 (u9 z) = z := fun z => by
  ext k; fin_cases k <;> simp [v4, u9, f3, H4]
 have hofC3_toC3 : ∀ q ∈ Ufin, u9 (v4 q) = q := fun q hq =>
  Prod.ext (Prod.ext (z7 hq.1) (z7 hq.2.1)) (z7 hq.2.2)
 let B3 : Set (Fin 3 → ℂ) := { z | ∑ k : Fin 3, normSq (z k) ≤ 1 }
 have hB3_compact : IsCompact B3 := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) cK) ?_
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun z hz => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr fun k => ?_
  have hle : normSq (z k) ≤ 1 := le_trans
   (Finset.single_le_sum (fun j _ => normSq_nonneg (z j)) (mU k)) hz
  rw [normSq_eq_norm_sq] at hle; nlinarith [norm_nonneg (z k)]
 let Cminus : Set T3 := { q | q ∈ Ufin ∧ ∑ k : Fin 3, normSq (v4 q k) ≤ 1 }
 have hCminus_eq : Cminus = u9 '' B3 := by
  ext q; constructor
  · rintro ⟨hq, hle⟩; exact ⟨v4 q, hle, hofC3_toC3 q hq⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨hofC_ne _, hofC_ne _, hofC_ne _⟩, by rwa [htoC3_ofC3]⟩
 have hCminus_closed : IsClosed Cminus := by
  rw [hCminus_eq]; exact (hB3_compact.image hofC3_cont).isClosed
 let Uopen : Set T3 := { q | q ∈ Ufin ∧ ∑ k : Fin 3, normSq (v4 q k) < 1 }
 have hUopen : IsOpen Uopen := by
  have hcsum : ContinuousOn (fun q : T3 => ∑ k : Fin 3, normSq (v4 q k)) Ufin :=
   continuousOn_finsetSum _ fun k _ =>
    continuous_normSq.comp_continuousOn ((cAp k).comp_continuousOn htoC3_cont)
  obtain ⟨V, hV, hVE⟩ := continuousOn_iff'.mp hcsum (Set.Iio 1) isOpen_Iio
  have hUeq : Uopen = V ∩ Ufin := by
   rw [← hVE]; ext q; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
  rw [hUeq]; exact hV.inter hUfin_open
 let Cplus : Set T3 := Uopenᶜ; have hCplus_closed : IsClosed Cplus := hUopen.isClosed_compl
 have hcov : ∀ q : T3, q ∈ Cminus ∨ q ∈ Cplus := fun q => by
  by_cases h : q ∈ Uopen
  · exact Or.inl ⟨h.1, h.2.le⟩
  · exact Or.inr h
 have hover : ∀ q : T3, q ∈ Cminus → q ∈ Cplus →
  q ∈ Ufin ∧ ∑ k : Fin 3, normSq (v4 q k) = 1 := fun q hm hp => by
  refine ⟨hm.1, le_antisymm hm.2 ?_⟩
  by_contra hlt; push Not at hlt; exact hp ⟨hm.1, hlt⟩
 have hCplus_pos : ∀ q ∈ Cplus, 0 < snorm2 q := fun q hq => by
  rw [hsnorm2_eq]
  have hnn : ∀ k : Fin 3, 0 ≤ (1 + (f3 q k).1.2) / 2 := fun k => by
   linarith [p9 (f3 q k)]
  suffices ∃ k : Fin 3, 0 < (1 + (f3 q k).1.2) / 2 by
   obtain ⟨k, hk⟩ := this; exact lt_of_lt_of_le hk (Finset.single_le_sum (fun j _ => hnn j) (mU k))
  by_cases huf : q ∈ Ufin
  · have hge : 1 ≤ ∑ k : Fin 3, normSq (v4 q k) := by
     by_contra hlt; push Not at hlt; exact hq ⟨huf, hlt⟩
    have ⟨k, hk⟩ : ∃ k : Fin 3, v4 q k ≠ 0 := by
     by_contra hall; push Not at hall
     simp [hall] at hge; linarith
    refine ⟨k, ?_⟩
    have hne0 : (f3 q k).1.2 ≠ -1 := fun ht => by
     have hz0 : f3 q k = E0 := (D6 _).mpr ht; apply hk; dsimp only [v4]; rw [hz0]; simp [toC, E0]
    have := lt_of_le_of_ne (p9 (f3 q k)) hne0.symm
    linarith
  · by_cases h1 : q.1.1 = c6
    · exact ⟨0, by simp [f3, h1, c6]⟩
    · by_cases h2 : q.1.2 = c6
      · exact ⟨1, by simp [f3, h2, c6]⟩
      · have h3 : q.2 = c6 := by by_contra h3; exact huf ⟨h1, h2, h3⟩
        exact ⟨2, by simp [f3, h3, c6]⟩
 let wVec : (Fin 3 → ℂ) → Fin 3 → ℂ := fun z k => z k / ((sqrt (1 + normSq (z k)) : ℝ) : ℂ)
 let wNorm : (Fin 3 → ℂ) → ℝ := fun z => sqrt (∑ k : Fin 3, normSq (wVec z k))
 have hwNorm_pos : ∀ {z : Fin 3 → ℂ}, 0 < ∑ k : Fin 3, normSq (z k) → 0 < wNorm z := by
  intro z hz; refine sqrt_pos.mpr (u8 fun hw => ?_)
  have hall : ∀ k : Fin 3, z k = 0 := fun k => by
   have hk := congrFun hw k; have hpos : 0 < 1 + normSq (z k) := by linarith [normSq_nonneg (z k)]
   have hne : ((sqrt (1 + normSq (z k)) : ℝ) : ℂ) ≠ 0 := oNz.mpr (sqrt_pos.mpr hpos).ne'
   exact (div_eq_zero_iff.mp hk).resolve_right hne
  simp [hall] at hz
 have huHat_unit : ∀ {z : Fin 3 → ℂ}, 0 < ∑ k : Fin 3, normSq (z k) →
  ∑ k : Fin 3, normSq (((wNorm z : ℂ)⁻¹) * wVec z k) = 1 := by
  intro z hz; have hp := hwNorm_pos hz
  have hsq : wNorm z * wNorm z = ∑ k : Fin 3, normSq (wVec z k) :=
   mul_self_sqrt (Finset.sum_nonneg fun k _ => normSq_nonneg _)
  simp only [map_mul, map_inv₀, normSq_ofReal, ← mul_sum, ← hsq]
  exact inv_mul_cancel₀ (by nlinarith : wNorm z * wNorm z ≠ 0)
 let baseS5 : S5 := ⟨![1, 0, 0], by simp [sU3]⟩
 let uHat : (Fin 3 → ℂ) → S5 := fun z =>
  if hz : 0 < ∑ k : Fin 3, normSq (z k) then
   ⟨fun k => ((wNorm z : ℂ)⁻¹) * wVec z k, huHat_unit hz⟩
  else baseS5
 have hcuHat : ContinuousOn uHat { z | 0 < ∑ k : Fin 3, normSq (z k) } := by
  have hcw : Continuous wVec := continuous_pi fun k => Continuous.div (cAp k)
    (cOR.comp (cSq.comp (by fun_prop))) fun z =>
    oNz.mpr (sqrt_pos.mpr (by linarith [normSq_nonneg (z k)])).ne'
  have hcwn : Continuous wNorm := cSq.comp (by fun_prop)
  have hcf : ContinuousOn (fun z : Fin 3 → ℂ => fun k : Fin 3 => ((wNorm z : ℂ)⁻¹) * wVec z k)
   { z | 0 < ∑ k : Fin 3, normSq (z k) } :=
   continuousOn_pi.mpr fun k =>
    (ContinuousOn.inv₀ (cOR.comp hcwn).continuousOn fun z hz =>
     oNz.mpr (hwNorm_pos hz).ne').mul
     ((cAp k).comp hcw).continuousOn
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  have hcf' : ContinuousOn (fun z => (uHat z).1)
   { z | 0 < ∑ k : Fin 3, normSq (z k) } :=
   hcf.congr fun z hz => by
    have h1 : uHat z = ⟨fun k => ((wNorm z : ℝ) : ℂ)⁻¹ * wVec z k, huHat_unit hz⟩ := dif_pos hz
    exact congrArg Subtype.val h1
  exact cSM (continuousOn_iff_continuous_domRestrict.mp hcf') fun z => (uHat z.1).2
 let Fa : Fin 2 → (Fin 3 → ℂ) → Fin 6 → ℂ := fun b z i =>
  A (uHat z) (h7.symm i).1 b.succ * d8 (z (h7.symm i).1) (h7.symm i).2
 let θfn : (Fin 3 → ℂ) → ℝ := fun z =>
  (Real.pi / 2) * max 0 (min 1 (2 * sqrt (∑ k : Fin 3, normSq (z k)) - 1))
 let Ga : Fin 2 → (Fin 3 → ℂ) → Fin 8 → ℂ := fun b z p =>
  Sum.casesOn ((fS (m := 6) (n := 2)).symm p)
   (fun i => ((sin (θfn z) : ℝ) : ℂ) * Fa b z i)
   (fun c => if c = b then ((cos (θfn z) : ℝ) : ℂ) else 0)
 have hθ_zero : ∀ z : Fin 3 → ℂ, ∑ k : Fin 3, normSq (z k) < 1 / 4 → θfn z = 0 := by
  intro z hz
  have hlt : sqrt (∑ k : Fin 3, normSq (z k)) < 1 / 2 := by
   rw [show (1 / 2 : ℝ) = sqrt (1 / 4) by rw [show (1/4:ℝ) = (1/2)^2 by norm_num,
     sqrt_sq (by norm_num)]]
   exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun k _ => normSq_nonneg _) hz
  have hmax : max (0 : ℝ) (min 1 (2 * sqrt (∑ k, normSq (z k)) - 1)) = 0 :=
   max_eq_left ((min_le_right _ _).trans (by linarith))
  simp [θfn, hmax]
 have hθ_one : ∀ z : Fin 3 → ℂ, ∑ k : Fin 3, normSq (z k) = 1 →
  θfn z = Real.pi / 2 := fun z hz => by
  simp [θfn, hz]; norm_num
 have hcGa : ∀ b : Fin 2, Continuous (Ga b) := fun b => by
  have hcθ : Continuous θfn := cK.mul (cK.max (cK.min ((cK.mul (cSq.comp (by fun_prop))).sub cK)))
  have hce : Continuous d8 := continuous_pi fun a => by
   refine Continuous.mul (Continuous.inv₀
    (cOR.comp (cSq.comp (by fun_prop))) fun z =>
    oNz.mpr (sqrt_pos.mpr (by linarith [normSq_nonneg z])).ne') ?_
   fin_cases a <;> dsimp only <;> fun_prop
  have hcFa : ContinuousOn (Fa b) { z | 0 < ∑ k : Fin 3, normSq (z k) } :=
   continuousOn_pi.mpr fun i =>
    (((cAA (h7.symm i).1 b.succ).comp A.2).comp_continuousOn hcuHat).mul
     (((cAp (h7.symm i).2).comp hce).comp (cAp (h7.symm i).1)).continuousOn
  rw [continuous_iff_continuousAt]; intro z₀; by_cases hsmall : ∑ k : Fin 3, normSq (z₀ k) < 1 / 4
  · have hmem : { z : Fin 3 → ℂ | ∑ k : Fin 3, normSq (z k) < 1 / 4 } ∈ nhds z₀ :=
     (isOpen_lt (by fun_prop) cK).mem_nhds hsmall
    let g0 : Fin 8 → ℂ := fun p =>
     Sum.casesOn ((fS (m := 6) (n := 2)).symm p) (fun _ => (0 : ℂ))
      (fun c => if c = b then (1 : ℂ) else 0)
    have hconst : ContinuousAt (fun _ : Fin 3 → ℂ => g0) z₀ := continuousAt_const
    refine hconst.congr (Filter.eventually_of_mem hmem fun z hz => ?_)
    ext p; dsimp only [Ga, g0]; rw [hθ_zero z hz, Real.sin_zero, Real.cos_zero]
    cases (fS (m := 6) (n := 2)).symm p <;> simp
  · have hpos0 : 0 < ∑ k : Fin 3, normSq (z₀ k) := by linarith
    have hopen : IsOpen { z : Fin 3 → ℂ | 0 < ∑ k : Fin 3, normSq (z k) } :=
     isOpen_lt cK (by fun_prop)
    refine (continuousOn_pi.mpr fun p => ?_).continuousAt (hopen.mem_nhds hpos0)
    dsimp only [Ga]; cases hp : (fS (m := 6) (n := 2)).symm p with
    | inl i =>
      exact ((cOR.comp (continuous_sin.comp hcθ)).continuousOn).mul ((cAp i).comp_continuousOn hcFa)
    | inr c =>
      by_cases hcb : c = b <;> simp only [hcb, ↓reduceIte]
      · exact (cOR.comp (continuous_cos.comp hcθ)).continuousOn
      · exact continuousOn_const
 have hFa_orthon : ∀ (z : Fin 3 → ℂ) (b₁ b₂ : Fin 2),
  ∑ i : Fin 6, star (Fa b₁ z i) * Fa b₂ z i = if b₁ = b₂ then 1 else 0 := fun z b₁ b₂ => by
  dsimp only [Fa]; rw [← h7.sum_comp, sPT]; simp only [h7.symm_apply_apply, star_mul]
  have he1 : ∀ k : Fin 3, ∑ a : Fin 2, star (d8 (z k) a) * d8 (z k) a = 1 :=
   fun k => by
    simp only [d1, ← ofReal_sum, m9, ofReal_one]
  calc ∑ k : Fin 3, ∑ a : Fin 2, star (d8 (z k) a) * star (A (uHat z) k b₁.succ) *
         (A (uHat z) k b₂.succ * d8 (z k) a)
        = ∑ k : Fin 3, (star (A (uHat z) k b₁.succ) * A (uHat z) k b₂.succ) *
         ∑ a : Fin 2, star (d8 (z k) a) * d8 (z k) a := by
         refine sCg rfl fun k _ => ?_
         rw [mul_sum]; exact sCg rfl fun a _ => by ring
   _ = ((A (uHat z)).conjTranspose * A (uHat z)) b₁.succ b₂.succ := by
    simp only [he1, mul_one, mAp, conjTranspose_apply]
   _ = if b₁ = b₂ then 1 else 0 := by
    rw [hAU (uHat z), oAp]; fin_cases b₁ <;> fin_cases b₂ <;> rfl
 have hGa_orthon : ∀ (z : Fin 3 → ℂ) (b₁ b₂ : Fin 2),
  ∑ p : Fin 8, star (Ga b₁ z p) * Ga b₂ z p = if b₁ = b₂ then 1 else 0 := fun z b₁ b₂ => by
  rw [← (fS (m := 6) (n := 2)).sum_comp, sST]; simp only [Ga, sSa, star_mul]
  have hsr : star ((sin (θfn z) : ℝ) : ℂ) = ((sin (θfn z) : ℝ) : ℂ) := by
   rw [rSt, conj_ofReal]
  have hcr : star ((cos (θfn z) : ℝ) : ℂ) = ((cos (θfn z) : ℝ) : ℂ) := by
   rw [rSt, conj_ofReal]
  have hsc : ((sin (θfn z) : ℝ) : ℂ) * ((sin (θfn z) : ℝ) : ℂ) +
   ((cos (θfn z) : ℝ) : ℂ) * ((cos (θfn z) : ℝ) : ℂ) = 1 := by
   have h0 := sin_sq_add_cos_sq (θfn z); rw [sq, sq] at h0; exact_mod_cast h0
  have hL : (∑ i : Fin 6, star (Fa b₁ z i) * ((sin (θfn z) : ℝ) : ℂ) *
    (((sin (θfn z) : ℝ) : ℂ) * Fa b₂ z i)) =
   (((sin (θfn z) : ℝ) : ℂ) * ((sin (θfn z) : ℝ) : ℂ)) * (if b₁ = b₂ then 1 else 0) := by
   rw [← hFa_orthon z b₁ b₂, mul_sum]; exact sCg rfl fun i _ => by ring
  simp only [hsr, hL]
  have hc2 : ∀ b₁' b₂' : Fin 2, (∑ c : Fin 2,
   star (if c = b₁' then ((cos (θfn z) : ℝ) : ℂ) else 0) *
    (if c = b₂' then ((cos (θfn z) : ℝ) : ℂ) else 0)) =
   (if b₁' = b₂' then ((cos (θfn z) : ℝ) : ℂ) * ((cos (θfn z) : ℝ) : ℂ) else 0) :=
   fun b₁' b₂' => by
    rw [s1_ b₁']
    · by_cases h : b₁' = b₂'
      · subst h; rw [if_pos rfl, if_pos rfl, hcr]
      · rw [if_neg h, if_neg h, mul_zero]
    · intro c _ hc; rw [if_neg hc, star_zero, zero_mul]
    · intro hf; exact fEl (hf (mU b₁'))
  rw [hc2]; by_cases hb : b₁ = b₂
  · subst hb; simp only [↓reduceIte, mul_one, hsc]
  · simp only [hb, ↓reduceIte, mul_zero, add_zero]
 let PVminus : (Fin 3 → ℂ) → Q_ 8 := fun z p r =>
  Ga 0 z p * star (Ga 0 z r) + Ga 1 z p * star (Ga 1 z r)
 let PVplus8 : T3 → Q_ 8 := fun q => a0 (PVplus q) 0 0 (0 : Q_ 2)
 have hSVec_ofC3 : ∀ (z : Fin 3 → ℂ) (k : Fin 3) (a : Fin 2),
  SVec (u9 z) (h7 (k, a)) = wVec z k * d8 (z k) a := fun z k a => by
  have htk : f3 (u9 z) k = ofC (z k) := by fin_cases k <;> rfl
  simp only [SVec, h7.symm_apply_apply, htk, G0, wVec]
 have hsnorm2_ofC3 : ∀ z : Fin 3 → ℂ, snorm2 (u9 z) = wNorm z ^ 2 := fun z => by
  rw [sq_sqrt (Finset.sum_nonneg fun k _ => normSq_nonneg _)]; dsimp only [snorm2]
  rw [← h7.sum_comp, sPT]; refine sCg rfl fun k _ => ?_
  simp only [hSVec_ofC3, map_mul, ← mul_sum, m9, mul_one]
 have hPV_agree : ∀ z : Fin 3 → ℂ, ∑ k : Fin 3, normSq (z k) = 1 →
  PVminus z = PVplus8 (u9 z) := fun z hz => by
  have hzpos : 0 < ∑ k : Fin 3, normSq (z k) := by linarith
  have hArow : A (uHat z) * (A (uHat z)).conjTranspose = 1 := mul_eq_one_comm.mpr (hAU (uHat z))
  ext p r
  obtain ⟨p | p, rfl⟩ := (fS (m := 6) (n := 2)).surjective p <;>
   obtain ⟨r | r, rfl⟩ := (fS (m := 6) (n := 2)).surjective r
  · obtain ⟨⟨k, a⟩, rfl⟩ := h7.surjective p
    obtain ⟨⟨l, b⟩, rfl⟩ := h7.surjective r
    simp only [PVminus, Ga, hθ_one z hz, Real.sin_pi_div_two, ofReal_one, one_mul,
     sSa, Fa, h7.symm_apply_apply, star_mul, Fin.isValue,
     PVplus8, a0, rAp, bAp,
     fB1, PVplus, PSMat]
    have h12 : A (uHat z) k 1 * star (A (uHat z) l 1) + A (uHat z) k 2 * star (A (uHat z) l 2) =
     (if k = l then (1 : ℂ) else 0) - (uHat z).1 k * star ((uHat z).1 l) := by
     have := congrFun (congrFun hArow k) l
     simp only [mAp, sU3, Fin.isValue, conjTranspose_apply, oAp, hA0] at this
     linear_combination this
    have htk : f3 (u9 z) k = ofC (z k) := by fin_cases k <;> rfl
    have hu_eq : (uHat z).1 k * star ((uHat z).1 l) =
     ((snorm2 (u9 z) : ℝ) : ℂ)⁻¹ * (wVec z k * star (wVec z l)) := by
     have hwn : ((wNorm z : ℝ) : ℂ) ≠ 0 := oNz.mpr (hwNorm_pos hzpos).ne'
     simp only [uHat, hzpos, ↓reduceDIte, hsnorm2_ofC3, star_mul, star_inv₀]
     rw [show star ((wNorm z : ℝ) : ℂ) = ((wNorm z : ℝ) : ℂ) by
      rw [rSt, conj_ofReal]]
     push_cast; field_simp [hwn]
    calc A (uHat z) k 1 * d8 (z k) a *
          (star (d8 (z l) b) * star (A (uHat z) l 1)) +
          A (uHat z) k 2 * d8 (z k) a * (star (d8 (z l) b) * star (A (uHat z) l 2))
          = (A (uHat z) k 1 * star (A (uHat z) l 1) +
           A (uHat z) k 2 * star (A (uHat z) l 2)) *
           (d8 (z k) a * star (d8 (z l) b)) := by ring
     _ = _ := by
      change _ = t6.mt (u9 z) (h7 (k, a)) (h7 (l, b)) - ((snorm2 (u9 z) : ℝ) : ℂ)⁻¹ *
        (SVec (u9 z) (h7 (k, a)) * star (SVec (u9 z) (h7 (l, b))))
      rw [h12, hu_eq, sub_mul, u5, hSVec_ofC3, hSVec_ofC3, star_mul]; refine congrArg₂ (· - ·) ?_ ?_
      · by_cases hkl : k = l
        · subst hkl; simp [htk, m7]
        · simp [hkl]
      · ring
  · simp [PVminus, Ga, hθ_one z hz, PVplus8, a0]
  · simp [PVminus, Ga, hθ_one z hz, PVplus8, a0]
  · simp [PVminus, Ga, hθ_one z hz, PVplus8, a0]
 have hcPVminus : ContinuousOn (fun q : T3 => PVminus (v4 q)) Cminus := by
  have hc : Continuous PVminus := cMt fun p r => (((cAp p).comp (hcGa 0)).mul
    (continuous_star.comp ((cAp r).comp (hcGa 0)))).add
   (((cAp p).comp (hcGa 1)).mul (continuous_star.comp ((cAp r).comp (hcGa 1))))
  exact hc.comp_continuousOn (htoC3_cont.mono fun q hq => hq.1)
 have hcPVplus8 : ContinuousOn PVplus8 Cplus := by
  have hcPS : ContinuousOn PSMat Cplus := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
   (ContinuousOn.inv₀ (cOR.comp hcsnorm2).continuousOn fun q hq =>
    oNz.mpr (hCplus_pos q hq).ne').mul
    (((cAp i).comp hcSVec).mul (continuous_star.comp ((cAp j).comp hcSVec))).continuousOn
  have hcPVp : ContinuousOn PVplus Cplus := t6.mt.2.continuousOn.sub hcPS
  refine continuousOn_pi.mpr fun p => continuousOn_pi.mpr fun r => ?_
  obtain ⟨p | p, rfl⟩ := (fS (m := 6) (n := 2)).surjective p <;>
   obtain ⟨r | r, rfl⟩ := (fS (m := 6) (n := 2)).surjective r <;>
   simp only [PVplus8, a0, rAp, bAp, sSa, fB1, fB2, fB3, fB4, zAp]
  · exact (cAA p r).comp_continuousOn hcPVp
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
 let PV : a1 T3 8 :=
  { mt := ⟨fun q => if q ∈ Cminus then PVminus (v4 q) else PVplus8 q,
     q2 hCminus_closed hCplus_closed hcov hcPVminus hcPVplus8
      fun q hm hp => by
       obtain ⟨huf, h1⟩ := hover q hm hp
       conv_rhs => rw [← hofC3_toC3 q huf]
       exact hPV_agree (v4 q) h1⟩
    im := fun q => by
     dsimp only [ContinuousMap.coe_mk]; split_ifs with hm
     · let z := v4 q
       ext p r; rw [mAp]; have h00 := hGa_orthon z 0 0; have h11 := hGa_orthon z 1 1
       have h01 := hGa_orthon z 0 1; have h10 := hGa_orthon z 1 0
       simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by omega,
        show (1 : Fin 2) ≠ 0 by omega] at h00 h11 h01 h10
       calc ∑ s : Fin 8, PVminus z p s * PVminus z s r
             = Ga 0 z p * star (Ga 0 z r) * (∑ s, star (Ga 0 z s) * Ga 0 z s) +
              Ga 0 z p * star (Ga 1 z r) * (∑ s, star (Ga 0 z s) * Ga 1 z s) +
              Ga 1 z p * star (Ga 0 z r) * (∑ s, star (Ga 1 z s) * Ga 0 z s) +
              Ga 1 z p * star (Ga 1 z r) * (∑ s, star (Ga 1 z s) * Ga 1 z s) := by
              simp only [PVminus, mul_sum, ← sum_add_distrib]; exact sCg rfl fun s _ => by ring
        _ = PVminus z p r := by rw [h00, h11, h01, h10]; simp [PVminus]
     · have hp : q ∈ Cplus := (hcov q).resolve_left hm
       dsimp only [PVplus8]; rw [a5]
       simp [(hPS_props q (hCplus_pos q hp)).2.2.2] }
 have hbdry : ∀ f : C(S2 × S2, T3), (∀ x, f x ∉ Cminus) →
  K0.mp f PV.k = K0.mp f (n5.k + n1.k + n6.k - 1) := fun f hf => by
  have hpos : ∀ x, 0 < snorm2 (f x) := fun x => hCplus_pos (f x) ((hcov (f x)).resolve_left (hf x))
  have hcPSf : Continuous fun x : S2 × S2 => PSMat (f x) := cMt fun i j =>
   (Continuous.inv₀ (cOR.comp (hcsnorm2.comp f.2)) fun x =>
    oNz.mpr (hpos x).ne').mul
    (((cAp i).comp (hcSVec.comp f.2)).mul (continuous_star.comp ((cAp j).comp (hcSVec.comp f.2))))
  let PSf : a1 (S2 × S2) 6 := ⟨⟨fun x => PSMat (f x), hcPSf⟩, fun x => (hPS_props (f x) (hpos x)).1⟩
  let PVf : a1 (S2 × S2) 6 :=
   ⟨⟨fun x => PVplus (f x), (t6.mt.2.comp f.2).sub hcPSf⟩,
     fun x => (hPS_props (f x) (hpos x)).2.2.2⟩
  have hPV_eq : PV.pb f = PVf.ds (a1.zero (S2 × S2) 2) := by
   apply a1.ext; intro x p r
   change (if f x ∈ Cminus then PVminus (v4 (f x)) else PVplus8 (f x)) p r = _
   rw [if_neg (hf x)]; rfl
  have hPV_k0 : (PV.pb f).k = PVf.k := by
   rw [hPV_eq, a1.k0_dsum, a1.k0_zero, add_zero]
  have horth1 : ∀ x, PVf.mt x * PSf.mt x = 0 := fun x => by
   obtain ⟨h1, h2, _, _⟩ := hPS_props (f x) (hpos x)
   change (t6.mt (f x) - PSMat (f x)) * PSMat (f x) = 0; rw [sub_mul, h2, h1, sub_self]
  have horth2 : ∀ x, PSf.mt x * PVf.mt x = 0 := fun x => by
   obtain ⟨h1, _, h3, _⟩ := hPS_props (f x) (hpos x)
   change PSMat (f x) * (t6.mt (f x) - PSMat (f x)) = 0; rw [mul_sub, h3, h1, sub_self]
  have hsum_eq : (⟨⟨fun x => PVf.mt x + PSf.mt x, by fun_prop⟩, fun x => by
   change (PVf.mt x + PSf.mt x) * (PVf.mt x + PSf.mt x) = PVf.mt x + PSf.mt x
   simp only [add_mul, mul_add, PVf.im x, PSf.im x, horth1 x, horth2 x,
    add_zero, zero_add]⟩ : a1 (S2 × S2) 6) = t6.pb f :=
   a1.ext fun x i j => by change t6.mt (f x) i j - PSMat (f x) i j + PSMat (f x) i j =
                           t6.mt (f x) i j; ring
  have hsum_k0 : (t6.pb f).k = PVf.k + PSf.k := by
   rw [← hsum_eq, (a1.add_orthog_equiv PVf PSf horth1 horth2).ke, a1.k0_dsum]
  have hcInv : Continuous fun x : S2 × S2 => ((sqrt (snorm2 (f x)) : ℝ) : ℂ)⁻¹ := Continuous.inv₀
    (cOR.comp (cSq.comp (hcsnorm2.comp f.2)))
    fun x => oNz.mpr (sqrt_pos.mpr (hpos x)).ne'
  have hPS_one : PSf.k = 1 := by
   refine (a2.uv (Q := a1.id (S2 × S2) 1)
    ⟨fun x i _ => ((sqrt (snorm2 (f x)) : ℝ) : ℂ)⁻¹ * SVec (f x) i,
      cMt fun i _ => hcInv.mul ((cAp i).comp (hcSVec.comp f.2))⟩
    ⟨fun x _ j => ((sqrt (snorm2 (f x)) : ℝ) : ℂ)⁻¹ * star (SVec (f x) j),
      cMt fun _ j => hcInv.mul (continuous_star.comp ((cAp j).comp (hcSVec.comp f.2)))⟩
    (fun x => ?_) (fun x => ?_)).ke
   · have hsq : ((sqrt (snorm2 (f x)) : ℝ) : ℂ)⁻¹ *
      ((sqrt (snorm2 (f x)) : ℝ) : ℂ)⁻¹ = ((snorm2 (f x) : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv]; congr 1; exact_mod_cast mul_self_sqrt (hpos x).le
     ext i j; rw [mAp, Fin.sum_univ_one]
     change ((sqrt (snorm2 (f x)) : ℝ) : ℂ)⁻¹ * SVec (f x) i *
      (((sqrt (snorm2 (f x)) : ℝ) : ℂ)⁻¹ * star (SVec (f x) j)) =
      ((snorm2 (f x) : ℝ) : ℂ)⁻¹ * (SVec (f x) i * star (SVec (f x) j))
     rw [← hsq]; ring
   · have hsq : ((sqrt (snorm2 (f x)) : ℝ) : ℂ) *
      ((sqrt (snorm2 (f x)) : ℝ) : ℂ) = ((snorm2 (f x) : ℝ) : ℂ) := by
      exact_mod_cast mul_self_sqrt (hpos x).le
     have hne : ((snorm2 (f x) : ℝ) : ℂ) ≠ 0 := oNz.mpr (hpos x).ne'
     ext a b; fin_cases a; fin_cases b
     simp only [mAp, ContinuousMap.coe_mk, a1.id, oAp, ↓reduceIte]
     calc ∑ i : Fin 6, ((sqrt (snorm2 (f x)) : ℝ) : ℂ)⁻¹ * star (SVec (f x) i) *
           (((sqrt (snorm2 (f x)) : ℝ) : ℂ)⁻¹ * SVec (f x) i)
           = ((snorm2 (f x) : ℝ) : ℂ)⁻¹ * ∑ i : Fin 6, star (SVec (f x) i) * SVec (f x) i := by
            rw [← hsq, mul_inv, mul_sum]; exact sCg rfl fun i _ => by ring
      _ = 1 := by
       simp only [d1, ← ofReal_sum, snorm2, inv_mul_cancel₀ hne]
  have hPM_k0 : t6.k = n5.k + n1.k + n6.k := by
   dsimp only [t6]; rw [a1.k0_dsum, a1.k0_dsum]
  simp only [map_sub, ← hPM_k0, K0.map_k0, map_one, hPV_k0, hsum_k0, hPS_one]; abel
 let rIdx : Fin ((2 * 2) * 2) → Fin 3 → Fin 2 := fun r => ![(fP.symm (fP.symm r).1).1,
   (fP.symm (fP.symm r).1).2,
   (fP.symm r).2]
 let ηMinus : (Fin 3 → ℂ) → Fin ((2 * 2) * 2) → ℂ := fun z r =>
  d8 (z 0) (rIdx r 0) * d8 (z 1) (rIdx r 1) * d8 (z 2) (rIdx r 2)
 let Φminus : (Fin 3 → ℂ) → M_ (8 * 8) ((2 * 2) * 2) := fun z p r =>
  f9 (Ga 0 z) (Ga 1 z) p * star (ηMinus z r)
 let wk : T3 → Fin ((2 * 2) * 2) → Fin 3 → Fin 8 → ℂ := fun q r k p =>
  Sum.casesOn ((fS (m := 6) (n := 2)).symm p)
   (fun i => if (h7.symm i).1 = k then b7.mt (f3 q k) (h7.symm i).2 (rIdx r k) else 0)
   (fun _ => 0)
 let Shat8 : T3 → Fin 8 → ℂ := fun q p => Sum.casesOn ((fS (m := 6) (n := 2)).symm p)
   (fun i => ((sqrt (snorm2 q) : ℝ) : ℂ)⁻¹ * SVec q i)
   (fun _ => 0)
 let Φplus : T3 → M_ (8 * 8) ((2 * 2) * 2) := fun q p r =>
  let sk : Fin 3 → ℂ := fun k => ∑ a : Fin 8, star (Shat8 q a) * wk q r k a
  sk 0 * f9 (wk q r 1) (wk q r 2) p +
  sk 1 * f9 (wk q r 2) (wk q r 0) p +
  sk 2 * f9 (wk q r 0) (wk q r 1) p
 let embE : (Fin 3 → Fin 2 → ℂ) → Fin 3 → Fin 8 → ℂ := fun ek k p =>
  Sum.casesOn ((fS (m := 6) (n := 2)).symm p)
   (fun i => if (h7.symm i).1 = k then ek k (h7.symm i).2 else 0)
   (fun _ => 0)
 have hΦplus_fac : ∀ (q : T3) (hq : 0 < snorm2 q) (ek : Fin 3 → Fin 2 → ℂ)
  (huk : ∀ k, ∑ a : Fin 2, normSq (ek k a) = 1)
  (hek : ∀ k a b, b7.mt (f3 q k) a b = ek k a * star (ek k b))
  (M : Q_ 3) (hMU : M.conjTranspose * M = 1) (hMD : M.det = 1)
  (hM0 : ∀ k : Fin 3, (∑ a : Fin 8, star (Shat8 q a) * embE ek k a) = star (M k 0)),
  let F₁ : Fin 8 → ℂ := fun a => ∑ k : Fin 3, M k 1 * embE ek k a
  let F₂ : Fin 8 → ℂ := fun a => ∑ k : Fin 3, M k 2 * embE ek k a
  (∀ p r, Φplus q p r = f9 F₁ F₂ p * star (ek 0 (rIdx r 0) * ek 1 (rIdx r 1) * ek 2 (rIdx r 2))) ∧
  (∀ b₁ b₂ : Fin 2,
   ∑ a : Fin 8, star (![F₁, F₂] b₁ a) * ![F₁, F₂] b₂ a = if b₁ = b₂ then 1 else 0) ∧
  (∀ p p', PVplus8 q p p' = F₁ p * star (F₁ p') + F₂ p * star (F₂ p')) := by
  intro q hq ek huk hek M hMU hMD hM0 F₁ F₂; refine ⟨fun p r => ?_, fun b₁ b₂ => ?_, fun p p' => ?_⟩
  · have hwk : ∀ k : Fin 3, wk q r k = fun a => star (ek k (rIdx r k)) * embE ek k a :=
     fun k => by
      ext a; dsimp only [wk, embE]; cases (fS (m := 6) (n := 2)).symm a with
      | inl i =>
        by_cases hk : (h7.symm i).1 = k
        · simp only [hk, ↓reduceIte, hek, mul_comm]
        · simp [hk]
      | inr _ => simp
    have hws := G7 (embE ek) M hMU hMD (fun k => star (ek k (rIdx r k))) (Shat8 q) hM0 p
    dsimp only [Φplus]; simp only [hwk]; exact hws.trans (by simp only [star_mul]; ring)
  · have heO : ∀ k l : Fin 3,
     ∑ a : Fin 8, star (embE ek k a) * embE ek l a = if k = l then 1 else 0 := fun k l => by
     rw [← (fS (m := 6) (n := 2)).sum_comp, sST]
     simp only [embE, sSa, star_zero, zero_mul, sum_const_zero, add_zero, ← h7.sum_comp, sPT,
      h7.symm_apply_apply]
     by_cases hkl : k = l
     · subst hkl; rw [s1_ k]
       · simp only [↓reduceIte, d1, ← ofReal_sum, huk k, ofReal_one]
       · intro m _ hmk; simp [hmk]
       · intro hf; exact fEl (hf (mU k))
     · rw [if_neg hkl]; refine s0_ fun m _ => s0_ fun a _ => ?_
       by_cases hmk : m = k
       · subst hmk; simp [hkl]
       · simp [hmk]
    have hFb : ∀ b : Fin 2, ![F₁, F₂] b = fun a => ∑ k : Fin 3, M k b.succ * embE ek k a :=
     fun b => by fin_cases b <;> rfl
    rw [hFb b₁, hFb b₂]; exact D8 (embE ek) heO M hMU b₁ b₂
  · have hMrow : M * M.conjTranspose = 1 := mul_eq_one_comm.mpr hMU
    have hMk : ∀ k : Fin 3, M k 0 =
     ((sqrt (snorm2 q) : ℝ) : ℂ)⁻¹ * star (ek k 1) := fun k => by
     have hs := congrArg star (hM0 k); rw [star_star] at hs; rw [← hs]
     rw [← (fS (m := 6) (n := 2)).sum_comp, sST]
     simp only [Shat8, embE, sSa, mul_zero, sum_const_zero,
      add_zero, ← h7.sum_comp, sPT, h7.symm_apply_apply, star_sum]
     rw [s1_ k]
     · simp only [↓reduceIte, SVec, h7.symm_apply_apply, s4, hek, star_mul, star_star, star_inv₀]
       calc ∑ a : Fin 2, star (ek k a) *
             (((sqrt (snorm2 q) : ℝ) : ℂ)⁻¹ * (ek k a * star (ek k 1)))
             = ((sqrt (snorm2 q) : ℝ) : ℂ)⁻¹ * star (ek k 1) *
              ∑ a : Fin 2, ek k a * star (ek k a) := by
              rw [mul_sum]; exact sCg rfl fun a _ => by ring
        _ = _ := by
         simp only [p6, ← ofReal_sum, huk k, ofReal_one, mul_one]
     · intro m _ hmk; simp [hmk]
     · intro hf; exact fEl (hf (mU k))
    obtain ⟨p | p, rfl⟩ := (fS (m := 6) (n := 2)).surjective p <;>
     obtain ⟨p' | p', rfl⟩ := (fS (m := 6) (n := 2)).surjective p'
    · obtain ⟨⟨k, a⟩, rfl⟩ := h7.surjective p
      obtain ⟨⟨l, b⟩, rfl⟩ := h7.surjective p'
      have hFp : ∀ j : Fin 3, (∑ m : Fin 3, M m j * embE ek m
       ((fS (m := 6) (n := 2)) (Sum.inl (h7 (k, a))))) = M k j * ek k a := fun j => by
       rw [s1_ k]
       · simp [embE]
       · intro m _ hmk; simp [embE, Ne.symm hmk]
       · intro hf; exact fEl (hf (mU k))
      have hFp' : ∀ j : Fin 3, (∑ m : Fin 3, M m j * embE ek m
       ((fS (m := 6) (n := 2)) (Sum.inl (h7 (l, b))))) = M l j * ek l b := fun j => by
       rw [s1_ l]
       · simp [embE]
       · intro m _ hml; simp [embE, Ne.symm hml]
       · intro hf; exact fEl (hf (mU l))
      have h12 : M k 1 * star (M l 1) + M k 2 * star (M l 2) =
       (if k = l then (1 : ℂ) else 0) - M k 0 * star (M l 0) := by
       have := congrFun (congrFun hMrow k) l
       simp only [mAp, sU3, Fin.isValue, conjTranspose_apply, oAp] at this; linear_combination this
      have hsq : ((sqrt (snorm2 q) : ℝ) : ℂ)⁻¹ *
       ((sqrt (snorm2 q) : ℝ) : ℂ)⁻¹ = ((snorm2 q : ℝ) : ℂ)⁻¹ := by
       rw [← mul_inv]; congr 1; exact_mod_cast mul_self_sqrt hq.le
      dsimp only [F₁, F₂]; rw [hFp 1, hFp 2, hFp' 1, hFp' 2]
      simp only [PVplus8, a0, rAp, bAp, sSa, fB1, PVplus, sAp, star_mul]; symm
      calc M k 1 * ek k a * (star (ek l b) * star (M l 1)) +
            M k 2 * ek k a * (star (ek l b) * star (M l 2))
            = (M k 1 * star (M l 1) + M k 2 * star (M l 2)) * (ek k a * star (ek l b)) := by ring
       _ = _ := by
        rw [h12, sub_mul, hMk k, hMk l, star_mul, star_inv₀, star_star]
        rw [show star ((sqrt (snorm2 q) : ℝ) : ℂ) =
         ((sqrt (snorm2 q) : ℝ) : ℂ) by rw [rSt, conj_ofReal]]
        refine congrArg₂ (· - ·) ?_ ?_
        · rw [u5]
          by_cases hkl : k = l
          · subst hkl; rw [if_pos rfl, one_mul, if_pos rfl, hek]
          · rw [if_neg hkl, zero_mul, if_neg hkl]
        · dsimp only [PSMat, SVec, s4]
          simp only [h7.symm_apply_apply, hek, star_mul, star_star]; rw [← hsq]; ring
    · simp [PVplus8, a0, F₁, F₂, embE]
    · simp [PVplus8, a0, F₁, F₂, embE]
    · simp [PVplus8, a0, F₁, F₂, embE]
 have hcΦminus : ContinuousOn (fun q : T3 => Φminus (v4 q)) Cminus := by
  have hce : Continuous d8 := continuous_pi fun a => by
   refine Continuous.mul (Continuous.inv₀
    (cOR.comp (cSq.comp (by fun_prop))) fun z =>
    oNz.mpr (sqrt_pos.mpr (by linarith [normSq_nonneg z])).ne') ?_
   fin_cases a <;> dsimp only <;> fun_prop
  have hc : Continuous Φminus := cMt fun p r => by
   dsimp only [Φminus, f9, ηMinus]; have h0 := hcGa 0; have h1 := hcGa 1
   have hcp0 := (cAp (fP.symm p).1).comp h0; have hcp1 := (cAp (fP.symm p).2).comp h1
   have hcp2 := (cAp (fP.symm p).1).comp h1; have hcp3 := (cAp (fP.symm p).2).comp h0
   have hce0 : Continuous fun z : Fin 3 → ℂ => d8 (z 0) (rIdx r 0) :=
    ((cAp (rIdx r 0)).comp hce).comp (cAp 0)
   have hce1 : Continuous fun z : Fin 3 → ℂ => d8 (z 1) (rIdx r 1) :=
    ((cAp (rIdx r 1)).comp hce).comp (cAp 1)
   have hce2 : Continuous fun z : Fin 3 → ℂ => d8 (z 2) (rIdx r 2) :=
    ((cAp (rIdx r 2)).comp hce).comp (cAp 2)
   exact (cK.mul ((hcp0.mul hcp1).sub (hcp2.mul hcp3))).mul
    (continuous_star.comp ((hce0.mul hce1).mul hce2))
  exact hc.comp_continuousOn (htoC3_cont.mono fun q hq => hq.1)
 have hcΦplus : ContinuousOn Φplus Cplus := by
  have hcwk : ∀ r k a, Continuous (fun q : T3 => wk q r k a) := fun r k a => by
   dsimp only [wk]; cases (fS (m := 6) (n := 2)).symm a with
   | inl i =>
     by_cases hk : (h7.symm i).1 = k <;> simp only [hk, ↓reduceIte]
     · have hck : Continuous fun q : T3 => f3 q k := by
        fin_cases k <;> dsimp only [f3] <;> fun_prop
       exact (cAA (h7.symm i).2 (rIdx r k)).comp (b7.mt.2.comp hck)
     · exact cK
   | inr _ => exact cK
  have hcSh : ∀ a, ContinuousOn (fun q : T3 => Shat8 q a) Cplus := fun a => by
   dsimp only [Shat8]; cases (fS (m := 6) (n := 2)).symm a with
   | inl i =>
     exact (ContinuousOn.inv₀ (cOR.comp (cSq.comp hcsnorm2)).continuousOn
      fun q hq => oNz.mpr (sqrt_pos.mpr (hCplus_pos q hq)).ne').mul
      ((cAp i).comp hcSVec).continuousOn
   | inr _ => exact continuousOn_const
  have hcsk : ∀ r k, ContinuousOn (fun q : T3 => ∑ a : Fin 8, star (Shat8 q a) * wk q r k a)
   Cplus := fun r k =>
   continuousOn_finsetSum _ fun a _ =>
    (continuous_star.comp_continuousOn (hcSh a)).mul (hcwk r k a).continuousOn
  have hcwd : ∀ r k l p, Continuous (fun q : T3 => f9 (wk q r k) (wk q r l) p) :=
   fun r k l p => cK.mul (((hcwk r k _).mul (hcwk r l _)).sub ((hcwk r l _).mul (hcwk r k _)))
  exact continuousOn_pi.mpr fun p => continuousOn_pi.mpr fun r =>
   (((hcsk r 0).mul (hcwd r 1 2 p).continuousOn).add
    ((hcsk r 1).mul (hcwd r 2 0 p).continuousOn)).add
    ((hcsk r 2).mul (hcwd r 0 1 p).continuousOn)
 have hΦ_agree : ∀ z : Fin 3 → ℂ, ∑ k : Fin 3, normSq (z k) = 1 →
  Φminus z = Φplus (u9 z) := fun z hz => by
  have hzpos : 0 < ∑ k : Fin 3, normSq (z k) := by linarith
  have hqpos : 0 < snorm2 (u9 z) := by
   rw [hsnorm2_ofC3]; exact sq_pos_of_pos (hwNorm_pos hzpos)
  let ek : Fin 3 → Fin 2 → ℂ := fun k => d8 (z k)
  have hek : ∀ k a b, b7.mt (f3 (u9 z) k) a b = ek k a * star (ek k b) :=
   fun k a b => by
    have htk : f3 (u9 z) k = ofC (z k) := by fin_cases k <;> rfl
    rw [htk]; exact m7 (z k) a b
  have hM0 : ∀ k : Fin 3,
   (∑ a : Fin 8, star (Shat8 (u9 z) a) * embE ek k a) = star (A (uHat z) k 0) := fun k => by
   rw [hA0, ← (fS (m := 6) (n := 2)).sum_comp, sST]
   simp only [Shat8, embE, sSa, mul_zero, sum_const_zero,
    add_zero, ← h7.sum_comp, sPT, h7.symm_apply_apply]
   rw [s1_ k]
   · have hrt : sqrt (snorm2 (u9 z)) = wNorm z := by
      rw [hsnorm2_ofC3, sqrt_sq (hwNorm_pos hzpos).le]
     simp only [↓reduceIte, hSVec_ofC3, hrt, star_mul, uHat, hzpos, ↓reduceDIte]
     calc ∑ a : Fin 2, star (d8 (z k) a) * star (wVec z k) * star ((wNorm z : ℂ)⁻¹) *
           ek k a
           = star (wVec z k) * star ((wNorm z : ℂ)⁻¹) *
            ∑ a : Fin 2, star (d8 (z k) a) * d8 (z k) a := by
            rw [mul_sum]; exact sCg rfl fun a _ => by dsimp only [ek]; ring
      _ = _ := by
       simp only [d1, ← ofReal_sum, m9, ofReal_one, mul_one]
   · intro m _ hmk; simp [hmk]
   · intro hf; exact fEl (hf (mU k))
  obtain ⟨hfac, _, _⟩ := hΦplus_fac (u9 z) hqpos ek (fun k => m9 (z k)) hek
   (A (uHat z)) (hAU (uHat z)) (hAD (uHat z)) hM0
  have hGF : ∀ b : Fin 2, Ga b z = fun a => ∑ k : Fin 3, A (uHat z) k b.succ * embE ek k a :=
   fun b => by
    ext a; obtain ⟨i | c, rfl⟩ := (fS (m := 6) (n := 2)).surjective a
    · obtain ⟨⟨k, s⟩, rfl⟩ := h7.surjective i
      simp only [Ga, hθ_one z hz, Real.sin_pi_div_two, ofReal_one, one_mul,
       sSa, Fa, h7.symm_apply_apply]
      symm; rw [s1_ k]
      · simp [embE, ek]
      · intro m _ hmk; simp [embE, Ne.symm hmk]
      · intro hf; exact fEl (hf (mU k))
    · simp [Ga, hθ_one z hz, embE]
  ext p r; rw [hfac p r]; dsimp only [Φminus, ηMinus, ek]; rw [hGF 0, hGF 1]; rfl
 let Φ : C(T3, M_ (8 * 8) ((2 * 2) * 2)) :=
  ⟨fun q => if q ∈ Cminus then Φminus (v4 q) else Φplus q,
    q2 hCminus_closed hCplus_closed hcov hcΦminus hcΦplus
     fun q hm hp => by
      obtain ⟨huf, h1⟩ := hover q hm hp
      conv_rhs => rw [← hofC3_toC3 q huf]
      exact hΦ_agree (v4 q) h1⟩
 have hcheck : ∀ q : T3, Φ q * (Φ q).conjTranspose = PV.aq.mt q ∧
  (Φ q).conjTranspose * Φ q = ((n5.tn n1).tn n6).mt q := fun q => by
  suffices ∃ (F₁ F₂ : Fin 8 → ℂ) (ek : Fin 3 → Fin 2 → ℂ), (∀ b₁ b₂ : Fin 2,
    ∑ a : Fin 8, star (![F₁, F₂] b₁ a) * ![F₁, F₂] b₂ a = if b₁ = b₂ then 1 else 0) ∧
   (∀ p p', PV.mt q p p' = F₁ p * star (F₁ p') + F₂ p * star (F₂ p')) ∧
   (∀ k, ∑ a : Fin 2, normSq (ek k a) = 1) ∧
   (∀ k a b, b7.mt (f3 q k) a b = ek k a * star (ek k b)) ∧
   (∀ p r, Φ q p r = f9 F₁ F₂ p * star (ek 0 (rIdx r 0) * ek 1 (rIdx r 1) * ek 2 (rIdx r 2))) by
   obtain ⟨F₁, F₂, ek, hFO, hPVq, huk, hek, hΦq⟩ := this; obtain ⟨hHmat, hHu⟩ := F4 q ek hek
   let ηfn : Fin ((2 * 2) * 2) → ℂ := fun r => ek 0 (rIdx r 0) * ek 1 (rIdx r 1) * ek 2 (rIdx r 2)
   have hηu : ∑ r, star (ηfn r) * ηfn r = 1 := hHu huk
   have hΦq' : ∀ p r, Φ q p r = f9 F₁ F₂ p * star (ηfn r) := hΦq
   have hwu : ∑ p : Fin (8 * 8), star (f9 F₁ F₂ p) * f9 F₁ F₂ p = 1 :=
    F8 (by simpa using hFO 0 0) (by simpa using hFO 1 1) (by simpa using hFO 0 1)
   refine ⟨?_, ?_⟩
   · ext p p'
     obtain ⟨⟨a, b⟩, rfl⟩ := pSj p; obtain ⟨⟨c, d⟩, rfl⟩ := pSj p'
     rw [mAp, s8]; simp only [conjTranspose_apply, hΦq', star_mul, star_star]
     calc ∑ r, f9 F₁ F₂ (fP (a, b)) * star (ηfn r) *
           (ηfn r * star (f9 F₁ F₂ (fP (c, d))))
           = (f9 F₁ F₂ (fP (a, b)) *
            star (f9 F₁ F₂ (fP (c, d)))) *
            ∑ r, star (ηfn r) * ηfn r := by
            rw [mul_sum]; exact sCg rfl fun r _ => by ring
      _ = _ := by
       rw [hηu, mul_one, B1]; simp only [pSa, hPVq]
   · ext r r'
     rw [mAp, hHmat r r']; change (∑ p, star (Φ q p r) * Φ q p r') = ηfn r * star (ηfn r')
     simp only [hΦq', star_mul, star_star]
     calc ∑ p, ηfn r * star (f9 F₁ F₂ p) * (f9 F₁ F₂ p * star (ηfn r'))
           = (∑ p, star (f9 F₁ F₂ p) * f9 F₁ F₂ p) * (ηfn r * star (ηfn r')) := by
            rw [sum_mul]; exact sCg rfl fun p _ => by ring
      _ = _ := by rw [hwu, one_mul]
  by_cases hm : q ∈ Cminus
  · let z := v4 q
    refine ⟨Ga 0 z, Ga 1 z, fun k => d8 (z k),
     fun b₁ b₂ => by
      fin_cases b₁ <;> fin_cases b₂ <;> exact hGa_orthon z _ _,
     fun p p' => by
      change (if q ∈ Cminus then PVminus z else PVplus8 q) p p' = _; rw [if_pos hm],
     fun k => m9 (z k),
     fun k a b => ?_,
     fun p r => by
      change (if q ∈ Cminus then Φminus z else Φplus q) p r = _; rw [if_pos hm]⟩
    have htk : f3 q k = ofC (z k) := by
     have hq0 : q = u9 z := (hofC3_toC3 q hm.1).symm; rw [hq0]; fin_cases k <;> rfl
    rw [htk]; exact m7 (z k) a b
  · have hp : q ∈ Cplus := (hcov q).resolve_left hm
    have hqpos : 0 < snorm2 q := hCplus_pos q hp
    choose ek huk hek using fun k : Fin 3 => s6 (f3 q k)
    let u0 : Fin 3 → ℂ := fun k => star (∑ a : Fin 8, star (Shat8 q a) * embE ek k a)
    have hu0_eq : ∀ k : Fin 3, u0 k =
     ((sqrt (snorm2 q) : ℝ) : ℂ)⁻¹ * star (ek k 1) := fun k => by
     dsimp only [u0]; rw [← (fS (m := 6) (n := 2)).sum_comp, sST]
     simp only [Shat8, embE, sSa, mul_zero, sum_const_zero,
      add_zero, ← h7.sum_comp, sPT, h7.symm_apply_apply, star_sum]
     rw [s1_ k]
     · simp only [↓reduceIte, SVec, h7.symm_apply_apply, s4, hek, star_mul, star_star, star_inv₀]
       calc ∑ a : Fin 2, star (ek k a) *
             (((sqrt (snorm2 q) : ℝ) : ℂ)⁻¹ * (ek k a * star (ek k 1)))
             = ((sqrt (snorm2 q) : ℝ) : ℂ)⁻¹ * star (ek k 1) *
              ∑ a : Fin 2, ek k a * star (ek k a) := by
              rw [mul_sum]; exact sCg rfl fun a _ => by ring
        _ = _ := by
         simp only [p6, ← ofReal_sum, huk k, ofReal_one, mul_one]
     · intro m _ hmk; simp [hmk]
     · intro hf; exact fEl (hf (mU k))
    have hu0_unit : ∑ k : Fin 3, normSq (u0 k) = 1 := by
     have hsn : snorm2 q = ∑ k : Fin 3, normSq (ek k 1) := by
      dsimp only [snorm2, SVec]; rw [← h7.sum_comp, sPT]; refine sCg rfl fun k _ => ?_
      simp only [h7.symm_apply_apply, s4, hek, map_mul, rSt, normSq_conj, ← sum_mul, huk k, one_mul]
     simp only [hu0_eq, map_mul, map_inv₀, normSq_ofReal, mul_self_sqrt hqpos.le, rSt, normSq_conj,
      ← mul_sum, ← hsn, inv_mul_cancel₀ hqpos.ne']
    obtain ⟨M, hMU, hMD, hMcol⟩ := C4 ⟨u0, hu0_unit⟩
    have hM0 : ∀ k, (∑ a : Fin 8, star (Shat8 q a) * embE ek k a) = star (M k 0) := fun k => by
     rw [hMcol k]; dsimp only [u0]; rw [star_star]
    obtain ⟨hfac, hFO, hPVq⟩ := hΦplus_fac q hqpos ek huk hek M hMU hMD hM0
    refine ⟨_, _, ek, hFO,
     fun p p' => by
      change (if q ∈ Cminus then PVminus (v4 q) else PVplus8 q) p p' = _
      rw [if_neg hm]; exact hPVq p p',
     huk, hek,
     fun p r => by
      change (if q ∈ Cminus then Φminus (v4 q) else Φplus q) p r = _
      rw [if_neg hm]; exact hfac p r⟩
 have halt : a2 PV.aq ((n5.tn n1).tn n6) :=
  a2.uv Φ ⟨fun q => (Φ q).conjTranspose,
   cMt fun r p => continuous_star.comp ((cAA p r).comp Φ.2)⟩
   (fun q => (hcheck q).1) (fun q => (hcheck q).2)
 exact o3 PV
  (hbdry _ fun x h => h.1.1 rfl)
  (hbdry _ fun x h => h.1.2.1 rfl)
  (hbdry _ fun x h => h.1.2.2 rfl)
  halt
section Witness
open OMA.S_mo_36195 MvPolynomial
private instance instTopComplexProj (N : ℕ) : TopologicalSpace (ComplexProj N) :=
 TopologicalSpace.coinduced
  (fun v : { v : Fin (N + 1) → ℂ // v ≠ 0 } => Projectivization.mk ℂ v.1 v.2)
  inferInstance
lemma w3 {σ : Type} [Fintype σ] {f : MvPolynomial σ ℂ} {m : ℕ}
 (hf : f.IsHomogeneous m) (c : ℂ) (v : σ → ℂ) : eval (c • v) f = c ^ m * eval v f := by
 classical
 rw [eval_eq, eval_eq, mul_sum]; refine sCg rfl fun d hd => ?_
 have hdeg : (∑ i ∈ d.support, d i) = m := by
  have h0 := hf (MvPolynomial.mem_support_iff.mp hd)
  simpa [Finsupp.weight_apply, Finsupp.sum] using h0
 simp only [Pi.smul_apply, sEM, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
 ring
lemma q5 {N : ℕ} (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) :
 ∃ a : ℂˣ, (Projectivization.mk ℂ v hv : ComplexProj N).rep = (a : ℂ) • v := by
 let p : ComplexProj N := Projectivization.mk ℂ v hv
 obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ p.rep v p.rep_nonzero hv).mp
  (Projectivization.mk_rep p)
 exact ⟨a, by rw [← ha, Units.smul_def]⟩
lemma o0 {N : ℕ} (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) :
 (Projectivization.mk ℂ v hv : ComplexProj N) ∈ projZeroLocus S ↔
  ∀ f ∈ S, (∃ m, f.IsHomogeneous m) → eval v f = 0 := by
 obtain ⟨a, ha⟩ := q5 v hv; refine ⟨fun h f hf ⟨m, hm⟩ => ?_, fun h f hf ⟨m, hm⟩ => ?_⟩
 · have h0 := h f hf ⟨m, hm⟩
   rw [ha, w3 hm] at h0; exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m a.ne_zero)
 · rw [ha, w3 hm, h f hf ⟨m, hm⟩, mul_zero]
lemma o4 (N : ℕ) : IsZariskiIrreducible (sUn : Set (ComplexProj N)) := by
 have hv0 : (fun _ : Fin (N + 1) => (1 : ℂ)) ≠ 0 := fun h => by
  have := congrFun h 0; norm_num at this
 refine ⟨⟨Projectivization.mk ℂ _ hv0, trivial⟩, fun A B ⟨S₁, hA⟩ ⟨S₂, hB⟩ hcov => ?_⟩
 by_contra hne; push Not at hne
 have ⟨p₁, hp₁⟩ : ∃ p : ComplexProj N, p ∉ projZeroLocus S₁ := by
  by_contra hall; push Not at hall
  exact hne.1 (by ext p; simp [hA, hall p])
 have ⟨p₂, hp₂⟩ : ∃ p : ComplexProj N, p ∉ projZeroLocus S₂ := by
  by_contra hall; push Not at hall
  exact hne.2 (by ext p; simp [hB, hall p])
 have hnotZ : ∀ (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) (p : ComplexProj N),
  p ∉ projZeroLocus S → ∃ f ∈ S, (∃ m, f.IsHomogeneous m) ∧ eval p.rep f ≠ 0 :=
  fun S p h => by
   change ¬ ∀ f ∈ S, (∃ m, f.IsHomogeneous m) → eval p.rep f = 0 at h
   push Not at h; exact h
 obtain ⟨f₁, hf₁S, ⟨m₁, hf₁h⟩, hf₁0⟩ := hnotZ S₁ p₁ hp₁
 obtain ⟨f₂, hf₂S, ⟨m₂, hf₂h⟩, hf₂0⟩ := hnotZ S₂ p₂ hp₂
 let P₁ : Polynomial ℂ := eval₂Hom Polynomial.C
  (fun j => Polynomial.C (p₁.rep j) + Polynomial.C (p₂.rep j) * Polynomial.X) f₁
 let Q₂ : Polynomial ℂ := eval₂Hom Polynomial.C
  (fun j => Polynomial.C (p₁.rep j) * Polynomial.X + Polynomial.C (p₂.rep j)) f₂
 have hP₁ : ∀ t : ℂ, P₁.eval t = eval (p₁.rep + t • p₂.rep) f₁ := fun t => by
  have hcomp : (Polynomial.evalRingHom t).comp (eval₂Hom Polynomial.C
   (fun j => Polynomial.C (p₁.rep j) + Polynomial.C (p₂.rep j) * Polynomial.X)) =
   eval (p₁.rep + t • p₂.rep) :=
   MvPolynomial.ringHom_ext (fun c => by simp) (fun j => by simp [mul_comm t])
  exact RingHom.congr_fun hcomp f₁
 have hQ₂ : ∀ s : ℂ, Q₂.eval s = eval (s • p₁.rep + p₂.rep) f₂ := fun s => by
  have hcomp : (Polynomial.evalRingHom s).comp (eval₂Hom Polynomial.C
   (fun j => Polynomial.C (p₁.rep j) * Polynomial.X + Polynomial.C (p₂.rep j))) =
   eval (s • p₁.rep + p₂.rep) :=
   MvPolynomial.ringHom_ext (fun c => by simp) (fun j => by simp [mul_comm s])
  exact RingHom.congr_fun hcomp f₂
 have hP₁_ne : P₁ ≠ 0 := fun h => hf₁0 (by
  have h0 := hP₁ 0; rw [h, Polynomial.eval_zero, zero_smul, add_zero] at h0; exact h0.symm)
 have hQ₂_ne : Q₂ ≠ 0 := fun h => hf₂0 (by
  have h0 := hQ₂ 0; rw [h, Polynomial.eval_zero, zero_smul, zero_add] at h0; exact h0.symm)
 obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp p₂.rep_nonzero
 obtain ⟨k₀, hk₀⟩ := exists_nat_gt (‖p₁.rep j₀‖ / ‖p₂.rep j₀‖)
 classical
 let bad : Finset ℕ := (Icc (k₀ + 1) (k₀ + 1 + P₁.natDegree + Q₂.natDegree + 1)).filter
   fun n => P₁.eval (n : ℂ) = 0 ∨ Q₂.eval ((n : ℂ)⁻¹) = 0
 have hcard_lt : bad.card <
  (Icc (k₀ + 1) (k₀ + 1 + P₁.natDegree + Q₂.natDegree + 1)).card := by
  let b1 : Finset ℕ := (Icc (k₀ + 1)
   (k₀ + 1 + P₁.natDegree + Q₂.natDegree + 1)).filter fun n : ℕ => P₁.eval (n : ℂ) = 0
  let b2 : Finset ℕ := (Icc (k₀ + 1)
   (k₀ + 1 + P₁.natDegree + Q₂.natDegree + 1)).filter fun n : ℕ => Q₂.eval ((n : ℂ)⁻¹) = 0
  have hsub : bad ⊆ b1 ∪ b2 := fun n hn => by
   rcases (Finset.mem_filter.mp hn) with ⟨hm, h1 | h2⟩
   · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h1⟩)
   · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h2⟩)
  have hc1 : b1.card ≤ P₁.natDegree := by
   calc b1.card = (b1.image (fun n : ℕ => (n : ℂ))).card :=
         (Finset.card_image_of_injective _ Nat.cast_injective).symm
    _ ≤ P₁.roots.toFinset.card := Finset.card_le_card fun z hz => by
     obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
     exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP₁_ne).mpr (Finset.mem_filter.mp hn).2)
    _ ≤ P₁.roots.card := Multiset.toFinset_card_le _
    _ ≤ P₁.natDegree := Polynomial.card_roots' P₁
  have hc2 : b2.card ≤ Q₂.natDegree := by
   have hinj : Function.Injective (fun n : ℕ => ((n : ℂ)⁻¹)) := fun a b hab =>
    Nat.cast_injective (inv_injective hab)
   calc b2.card = (b2.image (fun n : ℕ => ((n : ℂ)⁻¹))).card :=
         (Finset.card_image_of_injective _ hinj).symm
    _ ≤ Q₂.roots.toFinset.card := Finset.card_le_card fun z hz => by
     obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
     exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₂_ne).mpr (Finset.mem_filter.mp hn).2)
    _ ≤ Q₂.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q₂.natDegree := Polynomial.card_roots' Q₂
  have hcu : bad.card ≤ P₁.natDegree + Q₂.natDegree :=
   (Finset.card_le_card hsub).trans ((Finset.card_union_le b1 b2).trans (add_le_add hc1 hc2))
  rw [Nat.card_Icc]; omega
 obtain ⟨n, hnI, hnB⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
 have hnge : k₀ + 1 ≤ n := (mem_Icc.mp hnI).1
 have hn_pos : (0 : ℂ) ≠ (n : ℂ) := (Nat.cast_ne_zero.mpr (by omega)).symm
 have hgood : P₁.eval (n : ℂ) ≠ 0 ∧ Q₂.eval ((n : ℂ)⁻¹) ≠ 0 := by
  have : ¬ (P₁.eval (n : ℂ) = 0 ∨ Q₂.eval ((n : ℂ)⁻¹) = 0) := fun h =>
   hnB (Finset.mem_filter.mpr ⟨hnI, h⟩)
  exact not_or.mp this
 let v : Fin (N + 1) → ℂ := p₁.rep + (n : ℂ) • p₂.rep
 have hv : v ≠ 0 := fun h => by
  have hj := congrFun h j₀; simp only [v, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, sEM] at hj
  have hnm : ‖(n : ℂ) * p₂.rep j₀‖ = ‖p₁.rep j₀‖ := by
   rw [show (n : ℂ) * p₂.rep j₀ = -p₁.rep j₀ by linear_combination hj, norm_neg]
  rw [norm_mul, Complex.norm_natCast] at hnm; have hp2 : 0 < ‖p₂.rep j₀‖ := norm_pos_iff.mpr hj₀
  have hgt : ‖p₁.rep j₀‖ < (n : ℝ) * ‖p₂.rep j₀‖ := by
   have : ‖p₁.rep j₀‖ / ‖p₂.rep j₀‖ < (n : ℝ) :=
    lt_of_lt_of_le hk₀ (by exact_mod_cast (show k₀ ≤ n by omega))
   rwa [div_lt_iff₀ hp2] at this
  linarith
 let q : ComplexProj N := Projectivization.mk ℂ v hv; rcases hcov (sMU q) with hqA | hqB
 · rw [hA] at hqA
   exact hgood.1 ((hP₁ (n : ℂ)).trans ((o0 v hv S₁).mp hqA.2 f₁ hf₁S ⟨m₁, hf₁h⟩))
 · rw [hB] at hqB
   have h0 := (o0 v hv S₂).mp hqB.2 f₂ hf₂S ⟨m₂, hf₂h⟩
   have hv_eq : v = (n : ℂ) • (((n : ℂ)⁻¹) • p₁.rep + p₂.rep) := by
    ext j; simp only [v, Pi.add_apply, Pi.smul_apply, sEM, mul_add, ← mul_assoc,
     mul_inv_cancel₀ hn_pos.symm, one_mul]
   rw [hv_eq, w3 hf₂h, ← hQ₂] at h0
   exact hgood.2 ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero m₂ hn_pos.symm))
def projX : Set (ComplexProj 3) := sUn
def q1 : Set (MvPolynomial (Fin 4) ℂ) := {X 0, X 1, X 2}
def projU : Set (ComplexProj 3) := (projZeroLocus q1)ᶜ
lemma w6 (p : ComplexProj 3) : p ∈ projU ↔ ∃ k : Fin 3, p.rep k.castSucc ≠ 0 := by
 simp only [projU, Set.mem_compl_iff, projZeroLocus, q1]; constructor
 · intro h
   change ¬ ∀ f ∈ ({X 0, X 1, X 2} : Set (MvPolynomial (Fin 4) ℂ)),
    (∃ m, f.IsHomogeneous m) → eval p.rep f = 0 at h
   push Not at h
   rcases h with ⟨f, (rfl | rfl | rfl), _, hf⟩
   · exact ⟨0, by simpa using hf⟩
   · exact ⟨1, by simpa using hf⟩
   · exact ⟨2, by simpa using hf⟩
 · rintro ⟨k, hk⟩ h
   fin_cases k
   · exact hk (by simpa using h (X 0) (Or.inl rfl) ⟨1, isHomogeneous_X ℂ 0⟩)
   · exact hk (by simpa using h (X 1) (Or.inr (Or.inl rfl)) ⟨1, isHomogeneous_X ℂ 1⟩)
   · exact hk (by simpa using h (X 2) (Or.inr (Or.inr rfl)) ⟨1, isHomogeneous_X ℂ 2⟩)
lemma hOpenXU : IsZariskiOpenIn projX projU :=
 ⟨Set.subset_univ _, ⟨q1, by ext p; simp [projX, projU]⟩⟩
lemma l7 (N : ℕ) : projZeroLocus (∅ : Set (MvPolynomial (Fin (N + 1)) ℂ)) = sUn := by
 ext p; simp [projZeroLocus]
lemma p8 (N : ℕ) : projZeroLocus ({1} : Set (MvPolynomial (Fin (N + 1)) ℂ)) = ∅ := by
 ext p; simp only [Set.mem_empty_iff_false, iff_false]; intro h
 have h1 := h 1 (Set.mem_singleton 1) ⟨0, isHomogeneous_one (Fin (N + 1)) ℂ⟩
 simp at h1
lemma isSmooth_projX : IsSmoothComplexVariety 3 projX := by
 refine ⟨le_rfl, ⟨∅, {1}, by simp [projX, l7, p8]⟩,
  o4 3, fun p _ => ⟨{1}, Fin.elim0, ?_, fun k => Fin.elim0 k, ?_, ?_⟩⟩
 · simp [p8]
 · simp [projX, l7, p8]
 · have : IsEmpty (Fin (3 - 3)) := ⟨fun k => Nat.not_lt_zero k.1 k.2⟩
   exact linearIndependent_empty_type
lemma isSmooth_projU : IsSmoothComplexVariety 3 projU := by
 have hneU : projU.Nonempty := by
  have hv : (fun _ : Fin 4 => (1 : ℂ)) ≠ 0 := fun h => by
   have := congrFun h 0; norm_num at this
  refine ⟨Projectivization.mk ℂ _ hv, ?_⟩
  change _ ∉ projZeroLocus q1; rw [o0]; intro h
  have := h (X 0) (Or.inl rfl) ⟨1, isHomogeneous_X ℂ 0⟩; simp at this
 have hirr : IsZariskiIrreducible projU := by
  refine ⟨hneU, fun A B ⟨S₁, hA⟩ ⟨S₂, hB⟩ hcov => ?_⟩
  have huniv := (o4 3).2
  have hsub : (sUn : Set (ComplexProj 3)) ⊆ (sUn ∩ projZeroLocus q1) ∪
    (sUn ∩ projZeroLocus S₁ ∪ sUn ∩ projZeroLocus S₂) := fun p _ => by
   by_cases hp : p ∈ projU
   · rcases hcov hp with hpA | hpB
     · rw [hA] at hpA; exact Or.inr (Or.inl ⟨trivial, hpA.2⟩)
     · rw [hB] at hpB; exact Or.inr (Or.inr ⟨trivial, hpB.2⟩)
   · exact Or.inl ⟨trivial, Set.notMem_compl_iff.mp hp⟩
  let S₁₂ : Set (MvPolynomial (Fin 4) ℂ) :=
   { h | ∃ f ∈ S₁, ∃ g ∈ S₂, (∃ m, f.IsHomogeneous m) ∧ (∃ n, g.IsHomogeneous n) ∧ h = f * g }
  have h12 : projZeroLocus S₁ ∪ projZeroLocus S₂ = projZeroLocus S₁₂ := by
   ext p; constructor
   · rintro (h1 | h2) h ⟨f, hf, g, hg, hm, hn, rfl⟩ _
     · rw [map_mul, h1 f hf hm, zero_mul]
     · rw [map_mul, h2 g hg hn, mul_zero]
   · intro h; rw [Set.mem_union]; by_contra hno; rw [not_or] at hno
     have hn1 : ¬ ∀ f ∈ S₁, (∃ m, f.IsHomogeneous m) → eval p.rep f = 0 := hno.1
     have hn2 : ¬ ∀ f ∈ S₂, (∃ m, f.IsHomogeneous m) → eval p.rep f = 0 := hno.2
     push Not at hn1 hn2
     obtain ⟨f, hf, ⟨m, hfm⟩, hf0⟩ := hn1; obtain ⟨g, hg, ⟨n, hgn⟩, hg0⟩ := hn2
     have := h (f * g) ⟨f, hf, g, hg, ⟨m, hfm⟩, ⟨n, hgn⟩, rfl⟩ ⟨m + n, hfm.mul hgn⟩
     rw [map_mul] at this; exact mul_ne_zero hf0 hg0 this
  rcases huniv _ _ ⟨q1, rfl⟩ ⟨S₁₂, rfl⟩ fun p hp => by
   rcases hsub hp with h0 | (h1 | h2)
   · exact Or.inl h0
   · exact Or.inr ⟨trivial, h12 ▸ Or.inl h1.2⟩
   · exact Or.inr ⟨trivial, h12 ▸ Or.inr h2.2⟩ with h0 | h12u
  · obtain ⟨q, hq⟩ := hneU
    have : q ∈ sUn ∩ projZeroLocus q1 := h0 ▸ sMU q
    exact fEl (hq this.2)
  · rcases huniv _ _ ⟨S₁, rfl⟩ ⟨S₂, rfl⟩ fun p hp => by
     have : p ∈ projZeroLocus S₁ ∪ projZeroLocus S₂ :=
      h12.symm ▸ (h12u ▸ hp : p ∈ sUn ∩ projZeroLocus S₁₂).2
     rcases this with h1 | h2
     · exact Or.inl ⟨trivial, h1⟩
     · exact Or.inr ⟨trivial, h2⟩ with h1u | h2u
    · exact Or.inl (by
       ext p; rw [hA]
       have : p ∈ sUn ∩ projZeroLocus S₁ := by rw [← h1u]; trivial
       have := this.2
       simp [this])
    · exact Or.inr (by
       ext p; rw [hB]
       have : p ∈ sUn ∩ projZeroLocus S₂ := by rw [← h2u]; trivial
       have := this.2
       simp [this])
 refine ⟨le_rfl, ⟨∅, q1, by simp [projU, l7]⟩, hirr,
  fun p hp => ⟨q1, Fin.elim0, hp, fun k => Fin.elim0 k,
   by simp [projU, l7],
   by have : IsEmpty (Fin (3 - 3)) :=
       ⟨fun k => Nat.not_lt_zero k.1 k.2⟩; exact linearIndependent_empty_type⟩⟩
def x5 : Fin 3 → Fin 3 := ![1, 0, 0]
def x0 : Fin 3 → Fin 3 := ![2, 2, 1]
def piK (k : Fin 3) (w : Fin 3 → ℂ) : Fin 2 → ℂ := ![w (x5 k), w (x0 k)]
def n8 (k : Fin 3) (z : Fin 4 → ℂ) (c : Fin 2 → ℂ) : Fin 3 → ℂ := fun m => if m = x5 k then c 0
 else if m = x0 k then c 1
 else -(z (x5 k).castSucc * c 0 + z (x0 k).castSucc * c 1) / z k.castSucc
lemma B7 (k : Fin 3) (z : Fin 4 → ℂ) (c : Fin 2 → ℂ) : piK k (n8 k z c) = c := by
 ext a; fin_cases k <;> fin_cases a <;> simp [piK, n8, x5, x0]
lemma C0 (k : Fin 3) (z : Fin 4 → ℂ) (hz : z k.castSucc ≠ 0) (c : Fin 2 → ℂ) :
 ∑ m : Fin 3, z m.castSucc * n8 k z c m = 0 := by
 fin_cases k
 · have hz' : z 0 ≠ 0 := hz
   simp [sU3, n8, x5, x0]; field_simp [hz']; ring
 · have hz' : z 1 ≠ 0 := hz
   simp [sU3, n8, x5, x0]; field_simp [hz']; ring
 · have hz' : z 2 ≠ 0 := hz
   simp [sU3, n8, x5, x0]; field_simp [hz']; ring
lemma E9 (k : Fin 3) (z : Fin 4 → ℂ) (hz : z k.castSucc ≠ 0) (w : Fin 3 → ℂ)
 (hw : ∑ m : Fin 3, z m.castSucc * w m = 0) :
 n8 k z (piK k w) = w := by
 have hw' : z 0 * w 0 + z 1 * w 1 + z 2 * w 2 = 0 := by
  simpa [sU3] using hw
 ext m; fin_cases k
 · have hz' : z 0 ≠ 0 := hz
   fin_cases m <;> simp [n8, piK, x5, x0]; rw [div_eq_iff hz']; linear_combination -hw'
 · have hz' : z 1 ≠ 0 := hz
   fin_cases m <;> simp [n8, piK, x5, x0]; rw [div_eq_iff hz']; linear_combination -hw'
 · have hz' : z 2 ≠ 0 := hz
   fin_cases m <;> simp [n8, piK, x5, x0]; rw [div_eq_iff hz']; linear_combination -hw'
lemma B2 (k : Fin 3) (z : Fin 4 → ℂ) (t : ℂ) (ht : t ≠ 0) (c : Fin 2 → ℂ) :
 n8 k (t • z) c = n8 k z c := by
 ext m; dsimp only [n8]; split_ifs
 · rfl
 · rfl
 · simp only [Pi.smul_apply, sEM]
   rw [show -(t * z (x5 k).castSucc * c 0 + t * z (x0 k).castSucc * c 1) =
    t * -(z (x5 k).castSucc * c 0 + z (x0 k).castSucc * c 1) by ring,
    mul_div_mul_left _ _ ht]
def E2 (k : Fin 3) : Set (ComplexProj 3) :=
 (projZeroLocus ({X k.castSucc} : Set (MvPolynomial (Fin 4) ℂ)))ᶜ
lemma j3 (k : Fin 3) (p : ComplexProj 3) : p ∈ E2 k ↔ p.rep k.castSucc ≠ 0 := by
 simp only [E2, Set.mem_compl_iff, projZeroLocus, Set.mem_singleton_iff]
 refine ⟨fun h hk => h fun f hf _ => by subst hf; simpa using hk,
  fun hk h => hk (by simpa using h _ rfl ⟨1, isHomogeneous_X ℂ k.castSucc⟩)⟩
def w7 (i j : Fin 3) (p : ComplexProj 3) : Q_ 2 :=
 Matrix.of fun a b => piK i (n8 j p.rep (Pi.single b 1)) a
lemma o7 (i j : Fin 3) (p : ComplexProj 3) (c : Fin 2 → ℂ) :
 (w7 i j p).mulVec c = piK i (n8 j p.rep c) := by
 ext a; simp only [mulVec, dotProduct, sU2, Fin.isValue, w7, Matrix.of_apply]
 fin_cases i <;> fin_cases j <;> fin_cases a <;> (simp [piK, n8, x5, x0]; try ring)
def bundleE : AlgebraicVectorBundle projU 2 where
 ι := Fin 3
 cover := E2
 cover_open k :=
  ⟨fun p hp => (w6 p).mpr ⟨k, (j3 k p).mp hp⟩, ⟨{X k.castSucc}, by
      ext p; simp only [Set.mem_sdiff, Set.mem_inter_iff]
      exact ⟨fun ⟨hp, hnc⟩ => ⟨hp, Set.notMem_compl_iff.mp hnc⟩,
       fun ⟨hp, hc⟩ => ⟨hp, fun hnc => hnc hc⟩⟩⟩⟩
 cover_union := by
  intro p hp; simp only [Set.mem_iUnion, j3]; exact (w6 p).mp hp
 trans := w7
 trans_regular i j a b := fun p ⟨_, hpj⟩ => by
  have hj : eval p.rep (X j.castSucc : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
   simpa using (j3 j p).mp hpj
  have h0 : ∃ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous 1 ∧
   ∀ q : ComplexProj 3, eval q.rep (X j.castSucc) ≠ 0 →
    w7 i j q a b = eval q.rep P / eval q.rep (X j.castSucc) := by
   have heT : ∀ (q : ComplexProj 3) (i' j' : Fin 3) (a' b' : Fin 2),
    w7 i' j' q a' b' = piK i' (n8 j' q.rep (Pi.single b' 1)) a' :=
    fun _ _ _ _ _ => rfl
   have h1 : ∀ (k : Fin 4), ∃ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous 1 ∧
    ∀ q : ComplexProj 3, eval q.rep (X k) ≠ 0 → 1 = eval q.rep P / eval q.rep (X k) :=
    fun k => ⟨X k, isHomogeneous_X ℂ k, fun _ hq => (div_self hq).symm⟩
   have h0' : ∀ (k : Fin 4), ∃ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous 1 ∧
    ∀ q : ComplexProj 3, eval q.rep (X k) ≠ 0 → (0 : ℂ) = eval q.rep P / eval q.rep (X k) :=
    fun _ => ⟨0, isHomogeneous_zero (Fin 4) ℂ 1, fun _ _ => by simp⟩
   have hn : ∀ (m k : Fin 4), ∃ P : MvPolynomial (Fin 4) ℂ, P.IsHomogeneous 1 ∧
    ∀ q : ComplexProj 3, eval q.rep (X k) ≠ 0 →
     -(q.rep m) / q.rep k = eval q.rep P / eval q.rep (X k) :=
    fun m _ => ⟨-X m, (isHomogeneous_X ℂ m).neg, fun _ _ => by simp⟩
   have hev : ∀ (i' j' : Fin 3) (a' b' : Fin 2) (q : ComplexProj 3), w7 i' j' q a' b' =
     if (if a' = 0 then x5 i' else x0 i') = j' then
      -(q.rep (x5 j').castSucc * (if b' = 0 then 1 else 0) +
       q.rep (x0 j').castSucc * (if b' = 1 then 1 else 0)) / q.rep j'.castSucc
     else if (if a' = 0 then x5 i' else x0 i') = x5 j' then
      (if b' = 0 then 1 else 0)
     else if (if a' = 0 then x5 i' else x0 i') = x0 j' then
      (if b' = 1 then 1 else 0)
     else 0 := fun i' j' a' b' q => by
    fin_cases i' <;> fin_cases j' <;> fin_cases a' <;> fin_cases b' <;>
     simp [heT, piK, n8, x5, x0]
   simp only [hev]
   fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    (unfold x5 x0; simp; first | simpa using h0' _ | simpa using h1 _ | simpa using hn _ _)
  obtain ⟨P, hP, heq⟩ := h0
  exact ⟨1, P, X j.castSucc, hP, isHomogeneous_X ℂ j.castSucc, hj, fun q _ hq => heq q hq⟩
 trans_refl i p _ := by
  ext a b
  have := congrFun (o7 i i p (Pi.single b 1)) a
  have hcol : ∀ (M : Q_ 2), M.mulVec (Pi.single b 1) a = M a b := fun M => by
   simp [mulVec, dotProduct, Pi.single_apply]
  rw [hcol, B7] at this; rw [this]; fin_cases a <;> fin_cases b <;> rfl
 trans_cocycle i j l p _ hpj hpl := by
  ext a b
  have h1 : ((w7 i j p * w7 j l p).mulVec (Pi.single b 1)) a =
   ((w7 i l p).mulVec (Pi.single b 1)) a := by
   rw [← mulVec_mulVec, o7, o7, o7, E9 j p.rep ((j3 j p).mp hpj) _ (C0 l p.rep ((j3 l p).mp hpl) _)]
  have hcol : ∀ (M : Q_ 2), M.mulVec (Pi.single b 1) a = M a b := fun M => by
   simp [mulVec, dotProduct, Pi.single_apply]
  rw [hcol, hcol] at h1; exact h1.symm
def B4 (G : Q_ 2) : Q_ 2 := (G 0 0 * G 1 1 - G 0 1 * G 1 0)⁻¹ • !![G 1 1, -G 0 1; -G 1 0, G 0 0]
lemma B9 {G : Q_ 2} (hinj : ∀ c : Fin 2 → ℂ, G.mulVec c = 0 → c = 0) :
 G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0 := fun hd => by
 by_cases h0 : G 0 0 = 0 ∧ G 1 0 = 0
 · have := congrFun (hinj ![1, 0] (by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, h0.1, h0.2])) 0
   norm_num at this
 · by_cases h00 : G 0 0 ≠ 0
   · have := congrFun (hinj ![-G 0 1, G 0 0] (by
      ext i; fin_cases i <;> simp [mulVec, dotProduct]
      · ring
      · linear_combination hd)) 1
     exact h00 this
   · push Not at h00
     have h10 : G 1 0 ≠ 0 := fun h10 => h0 ⟨h00, h10⟩
     have := congrFun (hinj ![-G 1 1, G 1 0] (by
      ext i; fin_cases i <;> simp [mulVec, dotProduct]
      · linear_combination -hd
      · ring)) 1
     exact h10 this
lemma F7 (G : Q_ 2) (hd : G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0) : B4 G * G = 1 := by
 ext i j; fin_cases i <;> fin_cases j <;> (simp [B4, mAp]; field_simp [hd]; try ring)
def o6 (t : ℝ) (u : S5) : Fin 4 → ℂ := Fin.snoc (fun k : Fin 3 => (t : ℂ) * u.1 k) 1
lemma r7 (t : ℝ) (u : S5) : o6 t u ≠ 0 := fun h => by
 have := congrFun h 3; simp [o6, Fin.snoc] at this
def e8 (t : ℝ) (u : S5) : projX := ⟨Projectivization.mk ℂ (o6 t u) (r7 t u), trivial⟩
lemma n7 : Continuous (fun p : ℝ × S5 => e8 p.1 p.2) := by
 have hcv : Continuous (fun p : ℝ × S5 =>
  (⟨o6 p.1 p.2, r7 p.1 p.2⟩ : { v : Fin 4 → ℂ // v ≠ 0 })) := by
  refine cSM (continuous_pi fun j => ?_) _
  fin_cases j
  · exact (cOR.comp c1_).mul ((cAp 0).comp (cSv.comp c2_))
  · exact (cOR.comp c1_).mul ((cAp 1).comp (cSv.comp c2_))
  · exact (cOR.comp c1_).mul ((cAp 2).comp (cSv.comp c2_))
  · exact cK
 have hmk : Continuous (fun v : { v : Fin 4 → ℂ // v ≠ 0 } =>
  (Projectivization.mk ℂ v.1 v.2 : ComplexProj 3)) := continuous_coinduced_rng
 exact cSM (hmk.comp hcv) _
theorem not_extends_bundleE : ¬ ExtendsToTopologicalVectorBundle hOpenXU.1 bundleE := by
 rintro ⟨F, tTS, tF, gF, mF, fbF, vbF, φ, hbij, hadd, hsmul, hcont⟩
 let HasFrame : C(S5, ℝ) → Prop := fun τ => ∃ σ : Fin 2 → ∀ u : S5, F (e8 (τ u) u),
   (∀ b : Fin 2, Continuous fun u : S5 => (⟨e8 (τ u) u, σ b u⟩ : Bundle.TotalSpace (Fin 2 → ℂ) F)) ∧
   ∀ u : S5, LinearIndependent ℂ (fun b : Fin 2 => σ b u)
 let baseS5 : S5 := ⟨![1, 0, 0], by simp [sU3]⟩
 have hFrame0 : HasFrame (ContinuousMap.const S5 0) := by
  have hray0 : ∀ u : S5, e8 0 u = e8 0 baseS5 := fun u => by
   have hv : o6 0 u = o6 0 baseS5 := by
    ext j; fin_cases j <;> simp [o6, Fin.snoc]
   apply sEx; dsimp only [e8]; simp_rw [hv]
  let p₀ : projX := e8 0 baseS5; let e₀ := trivializationAt (Fin 2 → ℂ) F p₀
  have hp₀ : p₀ ∈ e₀.baseSet := mem_baseSet_trivializationAt (Fin 2 → ℂ) F p₀
  have hli0 : LinearIndependent ℂ (fun b : Fin 2 => e₀.symm p₀ (Pi.single b 1)) := by
   have hstd : LinearIndependent ℂ (fun b : Fin 2 => (Pi.single b 1 : Fin 2 → ℂ)) :=
    Pi.linearIndependent_single_one (Fin 2) ℂ
   have heq : (fun b : Fin 2 => e₀.symm p₀ (Pi.single b 1)) =
    (e₀.linearEquivAt ℂ p₀ hp₀).symm ∘ (fun b : Fin 2 => Pi.single b 1) := by
    ext b; rfl
   rw [heq]; exact hstd.map' (e₀.linearEquivAt ℂ p₀ hp₀).symm.toLinearMap
    (e₀.linearEquivAt ℂ p₀ hp₀).symm.ker
  refine ⟨fun b u => cast (congrArg F (hray0 u).symm) (e₀.symm p₀ (Pi.single b 1)),
   fun b => ?_, fun u => ?_⟩
  · have hcast : ∀ (x y : projX) (h : x = y) (v : F x),
     (⟨y, cast (congrArg F h) v⟩ : Bundle.TotalSpace (Fin 2 → ℂ) F) = ⟨x, v⟩ := by
     rintro x _ rfl _; rfl
    have : (fun u : S5 => (⟨e8 0 u, cast (congrArg F (hray0 u).symm) (e₀.symm p₀ (Pi.single b 1))⟩ :
     Bundle.TotalSpace (Fin 2 → ℂ) F)) =
     fun _ => ⟨p₀, e₀.symm p₀ (Pi.single b 1)⟩ :=
     funext fun u => hcast p₀ (e8 0 u) (hray0 u).symm _
    dsimp only [ContinuousMap.const_apply]; rw [this]; exact cK
  · have hcastL : ∀ (x y : projX) (h : x = y) (g : Fin 2 → F x), LinearIndependent ℂ g →
     LinearIndependent ℂ (fun b => cast (congrArg F h) (g b)) := by
     rintro x _ rfl _ hg; exact hg
    exact hcastL p₀ (e8 0 u) (hray0 u).symm _ hli0
 have hBump : ∀ (τ τ' : C(S5, ℝ)) (x₀ : projX) (K W : Set S5),
  IsClosed K → IsOpen W → K ⊆ W → (∀ u : S5, u ∉ K → τ' u = τ u) →
  (∀ u ∈ W, e8 (τ u) u ∈ (trivializationAt (Fin 2 → ℂ) F x₀).baseSet ∧
   e8 (τ' u) u ∈ (trivializationAt (Fin 2 → ℂ) F x₀).baseSet) →
  HasFrame τ → HasFrame τ' := by
  classical
  intro τ τ' x₀ K W hK hW hKW hEq hIn ⟨σ, hcσ, hliσ⟩; let e := trivializationAt (Fin 2 → ℂ) F x₀
  let σ' : Fin 2 → ∀ u : S5, F (e8 (τ' u) u) := fun b u =>
   if hu : u ∈ W then e.symm (e8 (τ' u) u) (e ⟨e8 (τ u) u, σ b u⟩).2
   else cast (congrArg (fun t => F (e8 t u)) (hEq u fun hk => hu (hKW hk)).symm) (σ b u)
  refine ⟨σ', fun b => ?_, fun u => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro u₀; by_cases huW : u₀ ∈ W
    · have hc1 : ContinuousOn (fun u : S5 => (e ⟨e8 (τ u) u, σ b u⟩).2) W :=
       c2_.comp_continuousOn
        (e.continuousOn.comp (hcσ b).continuousOn fun u hu => e.mem_source.mpr (hIn u hu).1)
      have hc2 : ContinuousOn (fun u : S5 => (e8 (τ' u) u, (e ⟨e8 (τ u) u, σ b u⟩).2)) W :=
       (n7.comp (τ'.2.prodMk continuous_id)).continuousOn.prodMk hc1
      have hc3 : ContinuousOn (fun u : S5 =>
       (⟨e8 (τ' u) u, e.symm (e8 (τ' u) u) (e ⟨e8 (τ u) u, σ b u⟩).2⟩ :
        Bundle.TotalSpace (Fin 2 → ℂ) F)) W :=
       e.continuousOn_symm.comp hc2 fun u hu => ⟨(hIn u hu).2, trivial⟩
      exact (hc3.congr fun u hu => by dsimp only [σ']; rw [dif_pos hu]).continuousAt
       (hW.mem_nhds huW)
    · have huK : u₀ ∈ Kᶜ := fun hk => huW (hKW hk)
      refine (hcσ b).continuousAt.congr
       (Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds huK) fun u hu => ?_)
      have ht : τ' u = τ u := hEq u hu; dsimp only [σ']; by_cases hw : u ∈ W
      · rw [dif_pos hw]
        have hmem : e8 (τ u) u ∈ e.baseSet := (hIn u hw).1
        revert hmem; rw [ht]; intro hmem
        rw [e.symm_apply_apply_mk hmem]
      · rw [dif_neg hw]
        have hcT : ∀ (t₁ t₂ : ℝ) (h : t₁ = t₂) (v : F (e8 t₁ u)),
         (⟨e8 t₂ u, cast (congrArg (fun t => F (e8 t u)) h) v⟩ :
          Bundle.TotalSpace (Fin 2 → ℂ) F) = ⟨e8 t₁ u, v⟩ := by
         rintro t₁ _ rfl _; rfl
        exact (hcT (τ u) (τ' u) (hEq u fun hk => hw (hKW hk)).symm (σ b u)).symm
  · dsimp only [σ']
    by_cases hw : u ∈ W
    · simp only [dif_pos hw]
      obtain ⟨h1, h2⟩ := hIn u hw
      let L := (e.linearEquivAt ℂ (e8 (τ u) u) h1).trans (e.linearEquivAt ℂ (e8 (τ' u) u) h2).symm
      exact (hliσ u).map' L.toLinearMap L.ker
    · simp only [dif_neg hw]
      have hcL : ∀ (t₁ t₂ : ℝ) (h : t₁ = t₂) (g : Fin 2 → F (e8 t₁ u)), LinearIndependent ℂ g →
       LinearIndependent ℂ (fun b => cast (congrArg (fun t => F (e8 t u)) h) (g b)) := by
       rintro t₁ _ rfl _ hg; exact hg
      exact hcL (τ u) (τ' u) (hEq u fun hk => hw (hKW hk)).symm _ (hliσ u)
 have hball : ∀ q : uI × S5, ∃ r : ℝ, 0 < r ∧ ∀ p : uI × S5, dist p q < r →
   e8 p.1.1 p.2 ∈ (trivializationAt (Fin 2 → ℂ) F (e8 q.1.1 q.2)).baseSet := by
  intro q
  have hopen : IsOpen ((fun p : uI × S5 => e8 p.1.1 p.2) ⁻¹'
   (trivializationAt (Fin 2 → ℂ) F (e8 q.1.1 q.2)).baseSet) :=
   (trivializationAt (Fin 2 → ℂ) F (e8 q.1.1 q.2)).open_baseSet.preimage
    (n7.comp ((cSv.comp c1_).prodMk c2_))
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen q
   (mem_baseSet_trivializationAt (Fin 2 → ℂ) F _)
  exact ⟨r, hr, fun p hp => hsub hp⟩
 choose rad hrad hrad_sub using hball
 obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
  (fun q : uI × S5 => Metric.ball q (rad q / 2))
  (fun q => Metric.isOpen_ball)
  (fun q _ => Set.mem_iUnion.mpr ⟨q, Metric.mem_ball_self (half_pos (hrad q))⟩)
 have hs_ne : s.Nonempty := by
  have := hs_cov (sMU ((0 : uI), baseS5))
  obtain ⟨q, hqs, _⟩ := Set.mem_iUnion₂.mp this; exact ⟨q, hqs⟩
 let δ : ℝ := s.inf' hs_ne fun q => rad q / 2
 have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun q _ => half_pos (hrad q)
 have hLeb : ∀ p : uI × S5, ∃ x₀ : projX, ∀ p' : uI × S5,
  dist p' p < δ → e8 p'.1.1 p'.2 ∈ (trivializationAt (Fin 2 → ℂ) F x₀).baseSet := by
  intro p; obtain ⟨q, hqs, hpq⟩ := Set.mem_iUnion₂.mp (hs_cov (sMU p))
  refine ⟨e8 q.1.1 q.2, fun p' hp' => hrad_sub q p' ?_⟩
  have hle : δ ≤ rad q / 2 := Finset.inf'_le _ hqs
  have h1 : dist p q < rad q / 2 := Metric.mem_ball.mp hpq; linarith [dist_triangle p' p q]
 obtain ⟨tset, ht_cov⟩ := isCompact_univ.elim_finite_subcover
  (fun c : S5 => Metric.ball c (δ / 2)) (fun _ => Metric.isOpen_ball)
  (fun u _ => Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (half_pos hδ)⟩)
 let K : ℕ := tset.card; let ctr : Fin K → S5 := fun α => (tset.equivFin.symm α).1
 let ρ : Fin K → S5 → ℝ := fun α u => max 0 (δ / 2 - dist u (ctr α))
 have hcρ : ∀ α : Fin K, Continuous (ρ α) := fun α => cK.max (cK.sub (continuous_id.dist cK))
 have hρ_nn : ∀ α u, 0 ≤ ρ α u := fun α u => le_max_left _ _
 have hρ_sum_pos : ∀ u : S5, 0 < ∑ α : Fin K, ρ α u := fun u => by
  obtain ⟨c, hct, huc⟩ := Set.mem_iUnion₂.mp (ht_cov (sMU u))
  let α : Fin K := tset.equivFin ⟨c, hct⟩; have hca : ctr α = c := by simp [ctr, α]
  have hpos : 0 < ρ α u := lt_max_of_lt_right (by rw [hca]; linarith [Metric.mem_ball.mp huc])
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun β _ => hρ_nn β u) (mU α))
 obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / δ); let M : ℕ := M₀ + 1
 have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
 have hM_lt : (1 : ℝ) / (M : ℝ) < δ := by
  rw [div_lt_iff₀ hM_pos]
  have : 1 / δ < (M : ℝ) := lt_trans hM₀ (by exact_mod_cast Nat.lt_succ_self M₀)
  rwa [div_lt_iff₀ hδ, mul_comm] at this
 have hStep : ∀ j : ℕ, j < M → HasFrame (ContinuousMap.const S5 ((j : ℝ) / (M : ℝ))) →
  HasFrame (ContinuousMap.const S5 (((j + 1 : ℕ) : ℝ) / (M : ℝ))) := by
  intro j hj hfj
  let τk : ℕ → C(S5, ℝ) := fun k =>
   ⟨fun u => (j : ℝ) / (M : ℝ) + ((1 : ℝ) / (M : ℝ)) *
      ((∑ α : Fin K, if α.1 < k then ρ α u else 0) / ∑ α : Fin K, ρ α u),
     cK.add (cK.mul
      (Continuous.div (continuous_finsetSum _ fun α _ => by
       by_cases hα : α.1 < k <;> simp only [hα, ↓reduceIte]
       · exact hcρ α
       · exact cK)
       (continuous_finsetSum _ fun α _ => hcρ α) fun u => (hρ_sum_pos u).ne'))⟩
  have hτ_bounds : ∀ k u, (j : ℝ) / (M : ℝ) ≤ τk k u ∧
   τk k u ≤ ((j + 1 : ℕ) : ℝ) / (M : ℝ) := fun k u => by
   have hsp := hρ_sum_pos u
   have h0 : 0 ≤ (∑ α : Fin K, if α.1 < k then ρ α u else 0) / ∑ α : Fin K, ρ α u :=
    div_nonneg (Finset.sum_nonneg fun α _ => by split_ifs <;> [exact hρ_nn α u; norm_num]) hsp.le
   have h1 : (∑ α : Fin K, if α.1 < k then ρ α u else 0) / ∑ α : Fin K, ρ α u ≤ 1 :=
    (div_le_one hsp).mpr (Finset.sum_le_sum fun α _ => by
     split_ifs <;> [exact le_rfl; exact hρ_nn α u])
   have hjm : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
   have hprod : 0 ≤ (1 : ℝ) / (M : ℝ) * ((∑ α : Fin K, if α.1 < k then ρ α u else 0) / ∑ α : Fin K,
     ρ α u) := mul_nonneg hjm h0
   refine ⟨by dsimp only [τk, ContinuousMap.coe_mk]; linarith, ?_⟩
   dsimp only [τk, ContinuousMap.coe_mk]
   have : (j : ℝ) / (M : ℝ) + 1 / (M : ℝ) * 1 = ((j + 1 : ℕ) : ℝ) / (M : ℝ) := by
    push_cast; ring
   rw [← this]; exact add_le_add_right (mul_le_mul_of_nonneg_left h1 hjm) _
  have hτ_Icc : ∀ k u, τk k u ∈ Set.Icc (0 : ℝ) 1 := fun k u => by
   obtain ⟨hl, hr⟩ := hτ_bounds k u
   refine ⟨le_trans (by positivity) hl, le_trans hr ((div_le_one hM_pos).mpr ?_)⟩
   exact_mod_cast hj
  have hind : ∀ k : ℕ, k ≤ K → HasFrame (τk k) := by
   intro k hk
   induction k with
   | zero =>
     have h0 : τk 0 = ContinuousMap.const S5 ((j : ℝ) / (M : ℝ)) := by
      ext u; simp [τk]
     rwa [h0]
   | succ k ih =>
     let α : Fin K := ⟨k, hk⟩
     have hjI : (j : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hj.le)⟩
     obtain ⟨x₀, hx₀⟩ := hLeb (⟨(j : ℝ) / (M : ℝ), hjI⟩, ctr α)
     have hdist : ∀ m u, u ∈ Metric.ball (ctr α) δ →
      e8 (τk m u) u ∈ (trivializationAt (Fin 2 → ℂ) F x₀).baseSet := fun m u hu => by
      refine hx₀ (⟨τk m u, hτ_Icc m u⟩, u) ?_
      rw [Prod.dist_eq, max_lt_iff]; refine ⟨?_, Metric.mem_ball.mp hu⟩
      change |τk m u - (j : ℝ) / (M : ℝ)| < δ; obtain ⟨hl, hr⟩ := hτ_bounds m u
      have hdiff : ((j + 1 : ℕ) : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
       push_cast; ring
      rw [abs_of_nonneg (by linarith)]; linarith
     refine hBump (τk k) (τk (k + 1)) x₀ (Metric.closedBall (ctr α) (δ / 2))
      (Metric.ball (ctr α) δ) Metric.isClosed_closedBall Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith)) (fun u hu => ?_)
      (fun u hu => ⟨hdist k u hu, hdist (k + 1) u hu⟩) (ih (Nat.le_of_succ_le hk))
     have hgt : δ / 2 < dist u (ctr α) := not_le.mp (by simpa [Metric.mem_closedBall] using hu)
     have hρ0 : ρ α u = 0 := max_eq_left (by linarith); dsimp only [τk, ContinuousMap.coe_mk]
     congr 3; refine sCg rfl fun β _ => ?_
     by_cases hbk : β.1 = k
     · have hba : β = α := Fin.ext hbk
       subst hba; simp [hρ0]
     · have : (β.1 < k + 1) ↔ (β.1 < k) := by omega
       simp [this]
  have hK : τk K = ContinuousMap.const S5 (((j + 1 : ℕ) : ℝ) / (M : ℝ)) := by
   ext u; dsimp only [τk, ContinuousMap.coe_mk, ContinuousMap.const_apply]
   simp only [Fin.is_lt, ↓reduceIte, div_self (hρ_sum_pos u).ne']; push_cast; ring
  exact hK ▸ hind K le_rfl
 have hAll : ∀ j : ℕ, j ≤ M → HasFrame (ContinuousMap.const S5 ((j : ℝ) / (M : ℝ))) := by
  intro j hj
  induction j with
  | zero => simpa using hFrame0
  | succ j ih => exact hStep j hj (ih (Nat.le_of_succ_le hj))
 obtain ⟨σ, hcσ, hliσ⟩ :=
  (show ContinuousMap.const S5 ((M : ℝ) / (M : ℝ)) = ContinuousMap.const S5 1 by
   ext u; exact div_self hM_pos.ne') ▸ hAll M le_rfl
 have hrayU_mem : ∀ u : S5, (e8 1 u).1 ∈ projU := fun u => by
  obtain ⟨a, ha⟩ := q5 (o6 1 u) (r7 1 u)
  have ⟨k, hk⟩ : ∃ k : Fin 3, u.1 k ≠ 0 :=
   Function.ne_iff.mp fun h => by have := u.2; simp [h] at this
  refine (w6 _).mpr ⟨k, ?_⟩
  change (Projectivization.mk ℂ (o6 1 u) (r7 1 u) : ComplexProj 3).rep k.castSucc ≠ 0
  rw [ha]; simp [o6, a.ne_zero, hk]
 let rayU : S5 → projU := fun u => ⟨(e8 1 u).1, hrayU_mem u⟩
 have hchart_iff : ∀ (k : Fin 3) (u : S5), (rayU u).1 ∈ E2 k ↔ u.1 k ≠ 0 := fun k u => by
  rw [j3]; obtain ⟨a, ha⟩ := q5 (o6 1 u) (r7 1 u)
  change (Projectivization.mk ℂ (o6 1 u) (r7 1 u) : ComplexProj 3).rep k.castSucc ≠ 0 ↔ _
  rw [ha]; simp [o6, a.ne_zero]
 let sSec : Fin 2 → ∀ u : S5, bundleE.Fiber (rayU u) := fun b u =>
  Function.surjInv (hbij (rayU u)).2 (σ b u)
 have hsSec : ∀ b u, φ (rayU u) (sSec b u) = σ b u := fun b u =>
  Function.surjInv_eq (hbij (rayU u)).2 (σ b u)
 let z1 : S5 → Fin 4 → ℂ := fun u => o6 1 u
 have hz1 : ∀ (u : S5) (k : Fin 3), z1 u k.castSucc = u.1 k := fun u k => by
  simp [z1, o6]
 have hcompat : ∀ (b : Fin 2) (u : S5) (k l : Fin 3) (hk : u.1 k ≠ 0) (hl : u.1 l ≠ 0),
  n8 k (z1 u) ((sSec b u).1 k ((hchart_iff k u).mpr hk)) =
  n8 l (z1 u) ((sSec b u).1 l ((hchart_iff l u).mpr hl)) := by
  intro b u k l hk hl; have hk' := (hchart_iff k u).mpr hk
  have hl' := (hchart_iff l u).mpr hl; obtain ⟨a, ha⟩ := q5 (o6 1 u) (r7 1 u)
  have hrep : (rayU u).1.rep = (a : ℂ) • z1 u := ha; have htr := (sSec b u).2 l k hl' hk'
  change (sSec b u).1 k hk' = (w7 k l (rayU u).1).mulVec ((sSec b u).1 l hl') at htr
  rw [htr, o7, ← B2 k (z1 u) (a : ℂ) a.ne_zero, ← hrep,
   E9 k (rayU u).1.rep ((j3 k _).mp hk') _ (C0 l (rayU u).1.rep ((j3 l _).mp hl') _),
   hrep, B2 l (z1 u) (a : ℂ) a.ne_zero]
 have hex_k : ∀ u : S5, ∃ k : Fin 3, u.1 k ≠ 0 := fun u =>
  Function.ne_iff.mp fun h => by have := u.2; simp [h] at this
 let wSec : Fin 2 → S5 → Fin 3 → ℂ := fun b u => n8 (Classical.choose (hex_k u)) (z1 u)
   ((sSec b u).1 (Classical.choose (hex_k u))
    ((hchart_iff _ u).mpr (Classical.choose_spec (hex_k u))))
 have hwSec_eq : ∀ (b : Fin 2) (u : S5) (k : Fin 3) (hk : u.1 k ≠ 0),
  wSec b u = n8 k (z1 u) ((sSec b u).1 k ((hchart_iff k u).mpr hk)) :=
  fun b u k hk => hcompat b u _ k (Classical.choose_spec (hex_k u)) hk
 have hfrom_decomp : ∀ (u : S5) (k : Fin 3) (hk : (rayU u).1 ∈ E2 k) (s : bundleE.Fiber (rayU u)),
  φ (rayU u) s =
   s.1 k hk 0 • φ (rayU u) (bundleE.fromChart k (rayU u) hk (Pi.single 0 1)) +
   s.1 k hk 1 • φ (rayU u) (bundleE.fromChart k (rayU u) hk (Pi.single 1 1)) := by
  intro u k hk s
  have hfeq : s = bundleE.fiberAdd (rayU u) (bundleE.fiberSMul (rayU u) (s.1 k hk 0)
    (bundleE.fromChart k (rayU u) hk (Pi.single 0 1)))
   (bundleE.fiberSMul (rayU u) (s.1 k hk 1)
    (bundleE.fromChart k (rayU u) hk (Pi.single 1 1))) := by
   apply sEx; funext j; funext hj
   have hlin : s.1 k hk = s.1 k hk 0 • (Pi.single 0 1 : Fin 2 → ℂ) +
    s.1 k hk 1 • (Pi.single 1 1 : Fin 2 → ℂ) := by
    ext a; fin_cases a <;> simp
   calc s.1 j hj = (bundleE.trans j k (rayU u).1).mulVec (s.1 k hk) := s.2 k j hk hj
    _ = _ := by
     conv_lhs => rw [hlin]
     simp only [mulVec_add, mulVec_smul]; rfl
  conv_lhs => rw [hfeq]
  rw [hadd, hsmul, hsmul]
 have hcwSec : ∀ b : Fin 2, Continuous (wSec b) := fun b => by
  rw [continuous_iff_continuousAt]; intro u₀
  obtain ⟨k, hk₀⟩ := hex_k u₀; let e := trivializationAt (Fin 2 → ℂ) F (e8 1 u₀)
  let V : Set S5 := { u : S5 | u.1 k ≠ 0 ∧ e8 1 u ∈ e.baseSet }
  have hV_open : IsOpen V := ((isClosed_singleton.preimage ((cAp k).comp cSv)).isOpen_compl).inter
    (e.open_baseSet.preimage (n7.comp (cK.prodMk continuous_id)))
  have hu₀V : u₀ ∈ V := ⟨hk₀, mem_baseSet_trivializationAt (Fin 2 → ℂ) F _⟩
  let chartMap : V → bundleE.cover k := fun u => ⟨(rayU u.1).1, (hchart_iff k u.1).mpr u.2.1⟩
  have hcChart : Continuous chartMap := cSM ((cSv.comp (n7.comp
    (cK.prodMk continuous_id))).comp cSv) _
  let ga : Fin 2 → V → Fin 2 → ℂ := fun a u => (e ⟨e8 1 u.1,
    φ (rayU u.1) (bundleE.fromChart k (rayU u.1) (chartMap u).2 (Pi.single a 1))⟩).2
  have hcga : ∀ a : Fin 2, Continuous (ga a) := fun a => by
   have hts : Continuous (fun u : V => (⟨e8 1 u.1,
     φ (rayU u.1) (bundleE.fromChart k (rayU u.1) (chartMap u).2 (Pi.single a 1))⟩ :
     Bundle.TotalSpace (Fin 2 → ℂ) F)) :=
    (hcont k).comp (hcChart.prodMk cK)
   exact c2_.comp (e.continuousOn.comp_continuous hts fun u => e.mem_source.mpr u.2.2)
  let G : V → Q_ 2 := fun u => Matrix.of fun i a => ga a u i
  have hcG : Continuous G := cMt fun i a => (cAp i).comp (hcga a)
  have hG_mul : ∀ (u : V) (s : bundleE.Fiber (rayU u.1)),
   (G u).mulVec (s.1 k (chartMap u).2) = (e ⟨e8 1 u.1, φ (rayU u.1) s⟩).2 := by
   intro u s; let L := e.linearEquivAt ℂ (e8 1 u.1) u.2.2
   have hL : (e ⟨e8 1 u.1, φ (rayU u.1) s⟩).2 = L (φ (rayU u.1) s) := rfl
   rw [hL, hfrom_decomp u.1 k (chartMap u).2 s, map_add, map_smul, map_smul]
   ext i; simp [G, mulVec, dotProduct, ga, L, mul_comm]
  have hG_det : ∀ u : V, G u 0 0 * G u 1 1 - G u 0 1 * G u 1 0 ≠ 0 := fun u => by
   refine B9 fun c hc => ?_
   let sc := bundleE.fromChart k (rayU u.1) (chartMap u).2 c
   have hsc : sc.1 k (chartMap u).2 = c := by
    change (bundleE.trans k k (rayU u.1).1).mulVec c = c
    rw [bundleE.trans_refl k (rayU u.1).1 (chartMap u).2, one_mulVec]
   rw [← hsc, hG_mul u sc] at hc; let L := e.linearEquivAt ℂ (e8 1 u.1) u.2.2
   have hφ0 : φ (rayU u.1) sc = 0 := L.injective (hc.trans L.map_zero.symm)
   let hzF : bundleE.Fiber (rayU u.1) := ⟨fun _ _ => 0, fun _ _ _ _ => by simp⟩
   have hzsm : bundleE.fiberSMul (rayU u.1) 0 hzF = hzF := by
    apply sEx; funext j; funext hj; exact zero_smul ℂ (0 : Fin 2 → ℂ)
   have hφz : φ (rayU u.1) hzF = 0 := by
    have h0 := hsmul (rayU u.1) 0 hzF; rwa [hzsm, zero_smul] at h0
   have hsc0 : sc = hzF := (hbij (rayU u.1)).1 (hφ0.trans hφz.symm); rw [← hsc, hsc0]
  let y : V → Fin 2 → ℂ := fun u => (e ⟨e8 1 u.1, σ b u.1⟩).2
  have hcy : Continuous y := c2_.comp (e.continuousOn.comp_continuous ((hcσ b).comp cSv)
    fun u => e.mem_source.mpr u.2.2)
  let cfn : V → Fin 2 → ℂ := fun u => (B4 (G u)).mulVec (y u)
  have hccfn : Continuous cfn := by
   have hcinv : Continuous (fun u : V => B4 (G u)) := by
    refine cMt fun i j => (Continuous.inv₀ ?_ hG_det).mul ?_
    · exact (((cAA 0 0).comp hcG).mul
       ((cAA 1 1).comp hcG)).sub
       (((cAA 0 1).comp hcG).mul ((cAA 1 0).comp hcG))
    · fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Fin.isValue]
      · exact (cAA 1 1).comp hcG
      · exact ((cAA 0 1).comp hcG).neg
      · exact ((cAA 1 0).comp hcG).neg
      · exact (cAA 0 0).comp hcG
   refine continuous_pi fun i => ?_
   change Continuous fun u : V => ∑ j : Fin 2, B4 (G u) i j * y u j
   exact continuous_finsetSum _ fun j _ => ((cAA i j).comp hcinv).mul ((cAp j).comp hcy)
  have hcwV : Continuous (fun u : V => wSec b u.1) := by
   have heq : (fun u : V => wSec b u.1) = fun u => n8 k (z1 u.1) (cfn u) := by
    ext u m
    have hc_eq : cfn u = (sSec b u.1).1 k (chartMap u).2 := by
     dsimp only [cfn, y]
     rw [← hsSec b u.1, ← hG_mul u (sSec b u.1), mulVec_mulVec, F7 (G u) (hG_det u), one_mulVec]
    rw [hwSec_eq b u.1 k u.2.1, hc_eq]
   rw [heq]; refine continuous_pi fun m => ?_
   dsimp only [n8]; split_ifs
   · exact (cAp 0).comp hccfn
   · exact (cAp 1).comp hccfn
   · simp only [hz1]
     have hcu : ∀ l : Fin 3, Continuous (fun u : V => u.1.1 l) := fun l =>
      (cAp l).comp (cSv.comp cSv)
     exact Continuous.div (((hcu _).mul ((cAp 0).comp hccfn)).add
       ((hcu _).mul ((cAp 1).comp hccfn))).neg
      (hcu k) fun u => u.2.1
  exact (continuousOn_iff_continuous_domRestrict.mpr hcwV).continuousAt (hV_open.mem_nhds hu₀V)
 have hw_orth : ∀ b u, ∑ m : Fin 3, u.1 m * wSec b u m = 0 := fun b u => by
  obtain ⟨k, hk⟩ := hex_k u; rw [hwSec_eq b u k hk]
  simpa only [hz1] using C0 k (z1 u) (by rwa [hz1]) _
 have hw_li : ∀ u : S5, LinearIndependent ℂ ![wSec 0 u, wSec 1 u] := fun u => by
  obtain ⟨k, hk⟩ := hex_k u; have hk' := (hchart_iff k u).mpr hk
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hck : g 0 • (sSec 0 u).1 k hk' + g 1 • (sSec 1 u).1 k hk' = 0 := by
   ext a
   have hp : piK k (g 0 • wSec 0 u + g 1 • wSec 1 u) a = 0 := by
    have h0 : g 0 • wSec 0 u + g 1 • wSec 1 u = 0 := by rwa [sU2] at hg
    rw [h0]; fin_cases a <;> rfl
   have hlin : piK k (g 0 • wSec 0 u + g 1 • wSec 1 u) a =
    g 0 * piK k (wSec 0 u) a + g 1 * piK k (wSec 1 u) a := by
    fin_cases a <;> simp [piK]
   rw [hlin, hwSec_eq 0 u k hk, hwSec_eq 1 u k hk, B7, B7] at hp; simpa using hp
  have hsf : bundleE.fiberAdd (rayU u) (bundleE.fiberSMul (rayU u) (g 0) (sSec 0 u))
   (bundleE.fiberSMul (rayU u) (g 1) (sSec 1 u)) =
   ⟨fun _ _ => 0, fun _ _ _ _ => by simp⟩ := by
   apply sEx; funext j; funext hj
   change g 0 • (sSec 0 u).1 j hj + g 1 • (sSec 1 u).1 j hj = 0
   rw [(sSec 0 u).2 k j hk' hj, (sSec 1 u).2 k j hk' hj,
    ← mulVec_smul, ← mulVec_smul, ← mulVec_add, hck, mulVec_zero]
  have hσ0 : g 0 • σ 0 u + g 1 • σ 1 u = 0 := by
   have := congrArg (φ (rayU u)) hsf
   rw [hadd, hsmul, hsmul, hsSec, hsSec] at this
   let hzF : bundleE.Fiber (rayU u) := ⟨fun _ _ => 0, fun _ _ _ _ => by simp⟩
   have hzsm : bundleE.fiberSMul (rayU u) 0 hzF = hzF := by
    apply sEx; funext j; funext hj; exact zero_smul ℂ (0 : Fin 2 → ℂ)
   have h0 := hsmul (rayU u) 0 hzF; rw [hzsm, zero_smul] at h0; exact this.trans h0
  exact Fintype.linearIndependent_iff.mp (hliσ u) g (by rw [sU2]; exact hσ0)
 let vSec : Fin 2 → S5 → Fin 3 → ℂ := fun b u m => star (wSec b u m)
 have hcvSec : ∀ b, Continuous (vSec b) := fun b =>
  continuous_pi fun m => continuous_star.comp ((cAp m).comp (hcwSec b))
 have hv_orth : ∀ b u, ∑ m : Fin 3, star (u.1 m) * vSec b u m = 0 := fun b u => by
  simpa only [star_sum, star_mul, star_zero, mul_comm] using congrArg star (hw_orth b u)
 have hv_li : ∀ u : S5, LinearIndependent ℂ ![vSec 0 u, vSec 1 u] := fun u => by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hconj : star (g 0) • wSec 0 u + star (g 1) • wSec 1 u = 0 := by
   ext m
   have := congrArg star (congrFun hg m)
   simpa [sU2, vSec] using this
  intro b
  have := Fintype.linearIndependent_iff.mp (hw_li u) (fun a => star (g a))
   (by simpa [sU2] using hconj) b
  exact star_eq_zero.mp this
 let Asec : C(S5, Q_ 3) :=
  ⟨fun u => m3 u.1 (vSec 0 u) (vSec 1 u), y5 cSv (hcvSec 0) (hcvSec 1)
     (fun u => u.2) (hv_orth 0) (hv_orth 1) hv_li⟩
 exact D3 Asec
  (fun u => (k3 u.2 (hv_orth 0 u) (hv_orth 1 u) (hv_li u)).2.2.1)
  (fun u => (k3 u.2 (hv_orth 0 u) (hv_orth 1 u) (hv_li u)).2.2.2.1)
  (fun u => (k3 u.2 (hv_orth 0 u) (hv_orth 1 u) (hv_li u)).2.2.2.2)
end Witness
end
end Mo36195Proof
theorem OMA.solution : type_of% @OMA.S_mo_36195.main :=
  ⟨3, 3, 2, Mo36195Proof.projX, Mo36195Proof.projU, Mo36195Proof.hOpenXU,
    Mo36195Proof.bundleE, Mo36195Proof.isSmooth_projX, Mo36195Proof.isSmooth_projU,
    Mo36195Proof.not_extends_bundleE⟩
