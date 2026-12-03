import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- The regular chart growth step in Friedland's generic tensor-rank problem.
The anchored chart equivalence and graded tangent construction are by
@mattdorman, merged in #14831 and #13485. Reproduced here with attribution.
The induction by four slices, finite matrices and proof assembly are by
@xlh1551. The stored radix words give a right inverse modulo 31.
Lean checks every packed row product and its quotient digits. -/

namespace FriedlandRegularGrowth
section
/-! Rectangular growth and the width-two crossing theorem by @mattdorman, from merged project proof #13485. The growth argument below is reproduced with focused imports and classical decidability. https://github.com/lefttosolve2/open-math-agents/pull/13485 -/

open scoped Classical
noncomputable section

namespace CriticalTensor

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/- A diagonal block with a regular coordinate part of length h and a base of length d. -/
def Border (a d h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ, ∃ Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ,
  ∃ x : Fin base → Fin a → ℂ, ∃ y z : Fin base → Fin d → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin d) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V W : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ v w : Fin base → Fin h → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
      T i j k =
        (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
        ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
          x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

/- Two independent regular groups interact through one partial variation
of each point in the opposite group. -/
def Cross (a h extra : ℕ) : Prop :=
  ∃ x₁ x₂ : Fin extra → Fin a → ℂ, ∃ y z : Fin extra → Fin h → ℂ,
    ∀ T : Fin a → Fin h → Fin h → ℂ, ∃ v w : Fin extra → Fin h → ℂ, ∀ i j k,
      T i j k = ∑ t, (x₂ t i*(v t j*z t k) + x₁ t i*(y t j*w t k))

end CriticalTensor

namespace CriticalTensor

/- A tangent witness on the two width-h borders of a rectangular d-by-e base. -/
def RectBorder (a d e h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ,
    ∃ Y : Fin extra → (Fin h ⊕ Fin d) → ℂ, ∃ Z : Fin extra → (Fin h ⊕ Fin e) → ℂ,
    ∃ x : Fin base → Fin a → ℂ, ∃ y : Fin base → Fin d → ℂ, ∃ z : Fin base → Fin e → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin e) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ W : Fin extra → (Fin h ⊕ Fin e) → ℂ, ∃ v w : Fin base → Fin h → ℂ,
      ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
        T i j k =
          (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
          ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
            x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

end CriticalTensor

namespace CriticalTensor.RectGrowth

open MvPolynomial

/- A single surjective specialization gives a polynomial whose nonvanishing
guarantees surjectivity. Its determinant uses a fixed right inverse at that point. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

/- Separate specializations can verify blocks depending on the same parameters:
the product of their certificate polynomials is nonzero over the complex numbers. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma simultaneous_surjectivity {K V : Type} [Fintype K] {I J : K → Type}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec)
    (P : MvPolynomial V ℂ) (hP : P ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose z hz using h
  choose Q hQ hgood using fun k => surjectivity_polynomial (M k) (z k) (hz k)
  have hprod : (∏ k, Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  obtain ⟨x, hx, hrest⟩ := avoid_two hP hprod
  have hvals : (∏ k, eval x (Q k)) ≠ 0 := by simpa only [map_prod] using hrest
  exact ⟨x, hx, fun k => hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))⟩

/- A priority for each sector is enough. Distinct sectors at the same priority
are disjoint on their diagonal rows and columns. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma graded_surjective {R C S : Type} [Fintype R] [Fintype C] [Fintype S] [DecidableEq S]
    (f : R → S) (g : C → S) (priority : S → Fin 3) (A : Matrix R C ℂ)
    (zero_above : ∀ i j, f i ≠ g j → priority (f i) ≤ priority (g j) → A i j=0)
    (local_maps : ∀ s : S, Function.Surjective
      (A.submatrix (fun i : {i // f i=s} => i.val) (fun j : {j // g j=s} => j.val)).mulVec) :
    Function.Surjective A.mulVec := by
  classical
  have hpre (j : R) : ∃ v : {k // g k=f j} → ℂ, ∀ i : {i // f i=f j},
      (∑ k, A i.val k.val * v k) = if i.val=j then 1 else 0 := by
    obtain ⟨v,hv⟩ := local_maps (f j) fun i => if i.val=j then 1 else 0
    exact ⟨v,fun i => congrFun hv i⟩
  choose v hv using hpre
  let B : Matrix C R ℂ := fun k j => if h : g k=f j then v j ⟨k,h⟩ else 0
  let L := A*B
  have entries (i j : R) : L i j = ∑ k : {k // g k=f j}, A i k.val*v j k := by
    change (∑ k : C, A i k*(if h : g k=f j then v j ⟨k,h⟩ else 0)) = _
    let F (k : C) := A i k * (if h : g k=f j then v j ⟨k,h⟩ else 0)
    have e := (Equiv.sumCompl (fun k : C => g k=f j)).sum_comp F
    rw [Fintype.sum_sum_type] at e
    have hp (q : {k // g k=f j}) : g q.val=f j := q.property
    have hn (q : {k // g k≠f j}) : g q.val≠f j := q.property
    simpa [F,hp,hn] using e.symm
  have off (i j : R) (h : f i ≠ f j) (hle : priority (f i) ≤ priority (f j)) : L i j=0 := by
    rw [entries]
    apply Finset.sum_eq_zero
    intro k _
    rw [zero_above i k.val (by simpa only [k.property] using h)
      (by simpa only [k.property] using hle),zero_mul]
  have triangular : L.BlockTriangular (fun i => OrderDual.toDual (priority (f i))) := by
    intro i j h
    change priority (f i) < priority (f j) at h
    exact off i j (fun he => (ne_of_lt h) (congrArg priority he)) (le_of_lt h)
  have diag (s : (Fin 3)ᵒᵈ) : L.toSquareBlock (fun i => OrderDual.toDual (priority (f i))) s = 1 := by
    ext i j
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    have hlev : priority (f i)=priority (f j) := hi.trans hj.symm
    change L i j = _
    by_cases hij : f i=f j
    · rw [entries,hv j ⟨i,hij⟩,Matrix.one_apply]
      simp only [Subtype.mk.injEq]
    · rw [off i j hij (le_of_eq hlev),Matrix.one_apply]
      simp [show i ≠ j from fun h => hij (congrArg f h)]
  have detL : L.det=1 := by rw [triangular.det_fintype]; simp [diag]
  have hL : Function.Surjective L.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [detL]; exact isUnit_one))
  intro y
  obtain ⟨z,hz⟩ := hL y
  refine ⟨B.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  exact hz

/- Transfer the row equations of a finite template to a global sector. Every
row needed by the sector has a local representative. Coincident selected
columns can be combined by summing their coefficients. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma cover_matrix {R C I J : Type} [Fintype C] [DecidableEq C] [Fintype J]
    (A : Matrix R C ℂ) (L : Matrix I J ℂ) (rmap : I → R) (cmap : J → C)
    (hR : Function.Surjective rmap) (hM : ∀ i j, A (rmap i) (cmap j)=L i j)
    (hs : Function.Surjective L.mulVec) : Function.Surjective A.mulVec := by
  classical
  let E : Matrix C J ℂ := fun k j => if k=cmap j then 1 else 0
  have hcols (i j) : (A*E) (rmap i) j=L i j := by
    rw [Matrix.mul_apply]
    simpa [E,mul_ite,Finset.sum_ite_eq'] using hM i j
  intro y
  obtain ⟨z,hz⟩ := hs (fun i => y (rmap i))
  refine ⟨E.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  funext r
  obtain ⟨i,rfl⟩ := hR r
  change (∑ j, (A*E) (rmap i) j*z j) = _
  simpa only [hcols,Matrix.mulVec,dotProduct] using congrFun hz i

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

open MvPolynomial

structure Dimensions where
  a : ℕ
  d : ℕ
  e : ℕ
  h : ℕ
  base : ℕ
  extra : ℕ

variable (p : Dimensions)

abbrev Pt (G : Type) := Fin p.base ⊕ (G × Fin p.extra)
abbrev Axis (n : ℕ) (G : Type) := Fin n ⊕ (G × Fin p.h)
abbrev LocalAxis (n : ℕ) := Fin p.h ⊕ Fin n
abbrev Dir (I J : Type) := Fin p.a ⊕ (I ⊕ J)
abbrev V (G : Type) := (Fin p.base × Dir p (Fin p.d) (Fin p.e)) ⊕ (G × Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e))
abbrev RR (G : Type) := Fin p.a × Axis p p.d G × Axis p p.e G
abbrev CC (G : Type) := Pt p G × Dir p (Axis p p.d G) (Axis p p.e G)
abbrev Pair (G : Type) := {z : G × G // z.1 ≠ z.2}
abbrev Sector (G : Type) := Unit ⊕ (G ⊕ Pair G)
abbrev Arm := (Fin p.h × Fin p.e) ⊕ ((Fin p.d × Fin p.h) ⊕ (Fin p.h × Fin p.h))

def arms : Arm p → LocalAxis p p.d × LocalAxis p p.e
  | .inl (j,k) => (.inl j,.inr k)
  | .inr (.inl (j,k)) => (.inr j,.inl k)
  | .inr (.inr (j,k)) => (.inl j,.inl k)

def loc {G : Type} {n : ℕ} (g : G) : LocalAxis p n → Axis p n G
  | .inl u => .inr (g,u)
  | .inr j => .inl j

def Row {G : Type} : Sector G → Type
  | .inl _ => Fin p.a × Fin p.d × Fin p.e
  | .inr (.inl _) => Fin p.a × Arm p
  | .inr (.inr _) => Fin p.a × Fin p.h × Fin p.h

def Col {G : Type} : Sector G → Type
  | .inl _ => Fin p.base × Dir p (Fin p.d) (Fin p.e)
  | .inr (.inl _) => (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h))
  | .inr (.inr _) => Fin p.extra × (Fin p.h ⊕ Fin p.h)

instance {G : Type} (s : Sector G) : Fintype (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : Fintype (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance

def row {G : Type} : (s : Sector G) → Row p s → RR p G
  | .inl _,(i,j,k) => (i,.inl j,.inl k)
  | .inr (.inl g),(i,z) => (i,loc p g (arms p z).1,loc p g (arms p z).2)
  | .inr (.inr q),(i,j,k) => (i,.inr (q.val.1,j),.inr (q.val.2,k))

def col {G : Type} : (s : Sector G) → Col p s → CC p G
  | .inl _,(t,h) => (.inl t,h.map id (Sum.map Sum.inl Sum.inl))
  | .inr (.inl g),.inl (t,h) => (.inr (g,t),h.map id (Sum.map (loc p g) (loc p g)))
  | .inr (.inl g),.inr (t,.inl h) => (.inl t,.inr (.inl (.inr (g,h))))
  | .inr (.inl g),.inr (t,.inr h) => (.inl t,.inr (.inr (.inr (g,h))))
  | .inr (.inr q),(t,.inl h) => (.inr (q.val.2,t),.inr (.inl (.inr (q.val.1,h))))
  | .inr (.inr q),(t,.inr h) => (.inr (q.val.1,t),.inr (.inr (.inr (q.val.2,h))))

def lev {G : Type} : Sector G → Fin 3
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

section
variable {G K : Type} [DecidableEq G] [CommSemiring K]

def A (x : V p G → K) : Pt p G → Fin p.a → K
  | .inl t,i => x (.inl (t,.inl i))
  | .inr (g,t),i => x (.inr (g,t,.inl i))

def tail {n : ℕ} (b : Fin p.base → Fin n → K) (B : G → Fin p.extra → LocalAxis p n → K) : Pt p G → Axis p n G → K
  | .inl t,.inl j => b t j
  | .inl _,.inr _ => 0
  | .inr (g,t),.inl j => B g t (.inr j)
  | .inr (g,t),.inr (h,i) => if h=g then B g t (.inl i) else 0

def B (x : V p G → K) := tail p (n:=p.d) (fun t j => x (.inl (t,.inr (.inl j)))) (fun g t j => x (.inr (g,t,.inr (.inl j))))
def Cc (x : V p G → K) := tail p (n:=p.e) (fun t k => x (.inl (t,.inr (.inr k)))) (fun g t k => x (.inr (g,t,.inr (.inr k))))

def tangent (x : V p G → K) (r : RR p G) : CC p G → K
  | (t,.inl h) => if h=r.1 then B p x t r.2.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inl h)) => if h=r.2.1 then A p x t r.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inr h)) => if h=r.2.2 then A p x t r.1 * B p x t r.2.1 else 0

def full (x : V p G → K) : Matrix (Σ s : Sector G, Row p s) (Σ s : Sector G, Col p s) K :=
  fun r c => tangent p x (row p r.1 r.2) (col p c.1 c.2)

def block (x : V p G → K) (s : Sector G) : Matrix (Row p s) (Col p s) K :=
  fun r c => tangent p x (row p s r) (col p s c)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma tail_loc {n : ℕ} (b : Fin p.base → Fin n → K) (H : G → Fin p.extra → LocalAxis p n → K)
    (g : G) (t : Fin p.extra) (j : LocalAxis p n) : tail p b H (.inr (g,t)) (loc p g j) = H g t j := by
  cases j <;> simp [tail,loc]

omit [DecidableEq G] in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma loc_eq {n : ℕ} (g : G) (j k : LocalAxis p n) : loc p g j=loc p g k ↔ j=k := by cases j <;> cases k <;> simp [loc]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private lemma tail_map {L : Type} [CommSemiring L] {n : ℕ} (φ : K →+* L) (b : Fin p.base → Fin n → K)
    (H : G → Fin p.extra → LocalAxis p n → K) (t : Pt p G) (j : Axis p n G) :
    φ (tail p b H t j) = tail p (fun t j => φ (b t j)) (fun g t j => φ (H g t j)) t j := by
  rcases t with t|⟨g,t⟩ <;> rcases j with j|⟨h,j⟩ <;> simp only [tail,map_zero]
  by_cases he : h=g <;> simp [he]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma block_eval (x : V p G → ℂ) (s : Sector G) :
    (block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s).map (eval x) = block p x s := by
  ext r j
  change eval x (tangent p MvPolynomial.X (row p s r) (col p s j)) = tangent p x (row p s r) (col p s j)
  generalize hc : col p s j = z
  rcases z with ⟨t,h|h|h⟩ <;> rcases t with t|⟨g,t⟩ <;>
    simp only [tangent,A,B,Cc,apply_ite,tail_map,map_mul,map_zero,eval_X]
  all_goals split <;> simp_all

end

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma row_surj {G : Type} [DecidableEq G] : Function.Surjective (fun z : Σ s : Sector G, Row p s => row p z.1 z.2) := by
  rintro ⟨i,j|⟨g,j⟩,k|⟨l,k⟩⟩
  · exact ⟨⟨.inl (),i,j,k⟩,rfl⟩
  · exact ⟨⟨.inr (.inl l),i,.inr (.inl (j,k))⟩,rfl⟩
  · exact ⟨⟨.inr (.inl g),i,.inl (j,k)⟩,rfl⟩
  · by_cases h : g=l
    · subst l
      exact ⟨⟨.inr (.inl g),i,.inr (.inr (j,k))⟩,rfl⟩
    · exact ⟨⟨.inr (.inr ⟨(g,l),h⟩),i,j,k⟩,rfl⟩

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

variable (p : Dimensions) {G : Type} [DecidableEq G]

def param (a : Fin p.base → Fin p.a → ℂ) (b : Fin p.base → Fin p.d → ℂ) (c : Fin p.base → Fin p.e → ℂ)
    (A : G → Fin p.extra → Fin p.a → ℂ) (B : G → Fin p.extra → LocalAxis p p.d → ℂ)
    (C : G → Fin p.extra → LocalAxis p p.e → ℂ) : V p G → ℂ
  | .inl (t,.inl i) => a t i
  | .inl (t,.inr (.inl j)) => b t j
  | .inl (t,.inr (.inr k)) => c t k
  | .inr (g,t,.inl i) => A g t i
  | .inr (g,t,.inr (.inl j)) => B g t j
  | .inr (g,t,.inr (.inr k)) => C g t k

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma base_rank (hb : Spans p.a p.d p.e p.base) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inl ())).mulVec := by
  classical
  obtain ⟨a,b,c,hb⟩ := hb
  let x : V p G → ℂ := param p a b c 0 0 0
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,hu⟩ := hb fun i j k => y (i,j,k)
  let z : Fin p.base × Dir p (Fin p.d) (Fin p.e) → ℂ := fun (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.base × Dir p (Fin p.d) (Fin p.e), tangent p x (i,.inl j,.inl k) (col p (.inl ()) s) * z s) = y (i,j,k)
  rw [hu,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq']
  ring

def target (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) : LocalAxis p p.d → LocalAxis p p.e → ℂ
  | .inl j,.inl k => y (i,.inr (.inr (j,k)))
  | .inl j,.inr k => y (i,.inl (j,k))
  | .inr j,.inl k => y (i,.inr (.inl (j,k)))
  | .inr _,.inr _ => 0

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma target_arms (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) (r : Arm p) :
    target p y i (arms p r).1 (arms p r).2=y (i,r) := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma arms_hit (r : Arm p) : (arms p r).1.isLeft=true ∨ (arms p r).2.isLeft=true := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> simp [arms]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma border_rank (g : G) (hr : RectBorder p.a p.d p.e p.h p.base p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inl g))).mulVec := by
  classical
  obtain ⟨aa,bb,cc,a,b,c,hr⟩ := hr
  let x : V p G → ℂ := param p a b c (fun _ => aa) (fun _ => bb) (fun _ => cc)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,vb,wb,hu⟩ := hr (target p y)
  let z : (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)) → ℂ
    | .inl (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
    | .inr (t,h) => h.elim (vb t) (wb t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,r⟩ := r
  change (∑ s : (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)),
    tangent p x (i,loc p g (arms p r).1,loc p g (arms p r).2) (col p (.inr (.inl g)) s) * z s) = y (i,r)
  rw [← target_arms p y i r,hu i _ _ (arms_hit p r),Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [tangent,col,x,param,A,B,Cc,z,tail_loc,loc_eq,ite_mul,Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type]
    rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;>
      simp [tangent,col,x,param,A,B,Cc,tail,z,arms,loc,ite_mul,Finset.sum_ite_eq'] <;> ring

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma cross_rank (q : Pair G) (hc : Cross p.a p.h p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inr q))).mulVec := by
  classical
  obtain ⟨x₁,x₂,b,c,hc⟩ := hc
  let x : V p G → ℂ := param p 0 0 0 (fun g => if g=q.val.1 then x₁ else x₂)
    (fun _ t => Sum.elim (b t) 0) (fun _ t => Sum.elim (c t) 0)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨v,w,hw⟩ := hc fun i j k => y (i,j,k)
  let z : Fin p.extra × (Fin p.h ⊕ Fin p.h) → ℂ := fun (t,h) => h.elim (v t) (w t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.extra × (Fin p.h ⊕ Fin p.h),
    tangent p x (i,.inr (q.val.1,j),.inr (q.val.2,k)) (col p (.inr (.inr q)) s)*z s)=y (i,j,k)
  rw [hw,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq',q.property.symm]
  ring

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

variable (p : Dimensions) {G : Type} [DecidableEq G] (x : V p G → ℂ)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private lemma arm_base (g : G) (r : Row p (.inr (.inl g))) (z : Col p (G:=G) (.inl ())) :
    tangent p x (row p (.inr (.inl g)) r) (col p (.inl ()) z)=0 := by
  rcases r with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩ <;> rcases z with ⟨t,h|h|h⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private lemma arm_other (g h : G) (gh : g ≠ h) (r : Row p (.inr (.inl g))) (z : Col p (.inr (.inl h))) :
    tangent p x (row p (.inr (.inl g)) r) (col p (.inr (.inl h)) z)=0 := by
  rcases r with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩ <;> rcases z with ⟨t,u|(u|u)|(u|u)⟩|⟨t,u|u⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail,gh,gh.symm]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private lemma pair_base (q : Pair G) (r : Row p (.inr (.inr q))) (z : Col p (G:=G) (.inl ())) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inl ()) z)=0 := by
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,h|h|h⟩ <;> simp [row,col,tangent,B,Cc,tail]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private lemma pair_arm (q : Pair G) (h : G) (r : Row p (.inr (.inr q))) (z : Col p (.inr (.inl h))) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inr (.inl h)) z)=0 := by
  rcases q with ⟨⟨g,l⟩,hg⟩
  change g≠l at hg
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,u|(u|u)|(u|u)⟩|⟨t,u|u⟩ <;>
    by_cases he : g=h <;> by_cases hf : l=h <;>
    simp_all [row,col,tangent,loc,B,Cc,tail]
  all_goals grind

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private lemma pair_other (q q' : Pair G) (hpq : q≠q') (r : Row p (.inr (.inr q))) (z : Col p (.inr (.inr q'))) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inr (.inr q')) z)=0 := by
  rcases q with ⟨⟨a,b⟩,hab⟩
  rcases q' with ⟨⟨c,d⟩,hcd⟩
  have h : a=c → b≠d := by rintro rfl rfl; exact (hpq rfl).elim
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,v|v⟩ <;> by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp_all [row,col,tangent,B,Cc,tail,eq_comm]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma off (s t : Sector G) (h : s≠t) (hl : lev s ≤ lev t) (r : Row p s) (z : Col p t) :
    tangent p x (row p s r) (col p t z)=0 := by
  rcases s with ⟨⟩|g|q <;> rcases t with ⟨⟩|h'|q'
  · exact (h rfl).elim
  · exact (by decide : ¬((2:Fin 3) ≤ 1)) hl |>.elim
  · exact (by decide : ¬((2:Fin 3) ≤ 0)) hl |>.elim
  · exact arm_base p x g r z
  · exact arm_other p x g h' (fun e => h (e ▸ rfl)) r z
  · exact (by decide : ¬((1:Fin 3) ≤ 0)) hl |>.elim
  · exact pair_base p x q r z
  · exact pair_arm p x q h' r z
  · exact pair_other p x q q' (fun e => h (e ▸ rfl)) r z

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

open MvPolynomial

variable (p : Dimensions) {G : Type} [Fintype G] [DecidableEq G]

def actual (x : V p G → ℂ) : Matrix (RR p G) (CC p G) ℂ := tangent p x

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma common (hb : Spans p.a p.d p.e p.base) (hr : RectBorder p.a p.d p.e p.h p.base p.extra)
    (hc : Cross p.a p.h p.extra) : ∃ x : V p G → ℂ, Function.Surjective (actual p x).mulVec := by
  classical
  have each (s : Sector G) : ∃ x : V p G → ℂ, Function.Surjective (block p x s).mulVec := by
    rcases s with ⟨⟩|g|q
    · exact base_rank p hb
    · exact border_rank p g hr
    · exact cross_rank p q hc
  let M (s : Sector G) := block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s
  have openSet (s : Sector G) : ∃ x : V p G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    obtain ⟨x,h⟩ := each s
    exact ⟨x,by simpa only [M,block_eval] using h⟩
  obtain ⟨x,_,hx⟩ := simultaneous_surjectivity M openSet 1 one_ne_zero
  have hs (s : Sector G) : Function.Surjective (block p x s).mulVec := by simpa only [M,block_eval] using hx s
  have hfull : Function.Surjective (full p x).mulVec := by
    apply graded_surjective (fun r => r.1) (fun j => j.1) lev (full p x)
    · rintro ⟨s,i⟩ ⟨t,j⟩ h ht
      exact off p x s t h ht i j
    · intro s
      apply cover_matrix _ (block p x s) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · exact hs s
  exact ⟨x,cover_matrix (actual p x) (full p x) (fun r => row p r.1 r.2) (fun j => col p j.1 j.2)
    (row_surj p) (fun _ _ => rfl) hfull⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma action (x : V p G → ℂ) (z : CC p G → ℂ) (i : Fin p.a) (j : Axis p p.d G) (k : Axis p p.e G) :
    (actual p x).mulVec z (i,j,k) = ∑ t : Pt p G,
      (z (t,.inl i)*(B p x t j*Cc p x t k) + A p x t i*(z (t,.inr (.inl j))*Cc p x t k) +
      A p x t i*(B p x t j*z (t,.inr (.inr k)))) := by
  classical
  change (∑ w : CC p G, tangent p x (i,j,k) w*z w)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,ite_mul,Finset.sum_ite_eq']
  ring

end CriticalTensor.RectGrowth

namespace CriticalTensor

open RectGrowth

/- A base block, its border with one regular block, and an ordered pair of regular
blocks suffice to extend both axes by the same number of regular blocks. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma grow_rect (a d e h base extra t : ℕ) (hb : Spans a d e base)
    (hr : RectBorder a d e h base extra) (hc : Cross a h extra) :
    Spans a (d+h*t) (e+h*t) (base+extra*t) := by
  classical
  let p : Dimensions := ⟨a,d,e,h,base,extra⟩
  let G := Fin t
  let left : Fin (d+h*t) ≃ Axis p p.d G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let right : Fin (e+h*t) ≃ Axis p p.e G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let f : Fin (base+extra*t) ≃ Pt p G := Fintype.equivOfCardEq (by simp [G,p,Pt,Nat.mul_comm])
  obtain ⟨x,hx⟩ := common p (G:=G) hb hr hc
  refine ⟨fun t i => A p x (f t) i,fun t j => B p x (f t) (left j),fun t k => Cc p x (f t) (right k),?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx fun r => T r.1 (left.symm r.2.1) (right.symm r.2.2)
  refine ⟨fun t i => z (f t,.inl i),fun t j => z (f t,.inr (.inl (left j))),
    fun t k => z (f t,.inr (.inr (right k))),?_⟩
  intro i j k
  have hw := (congrFun hz (i,left j,right k)).symm
  simp only [Equiv.symm_apply_apply] at hw
  rw [action] at hw
  exact hw.trans (f.sum_comp (fun t => z (t,Sum.inl i)*(B p x t (left j)*Cc p x t (right k)) +
    A p x t i*(z (t,Sum.inr (Sum.inl (left j)))*Cc p x t (right k)) +
    A p x t i*(B p x t (left j)*z (t,Sum.inr (Sum.inr (right k)))))).symm

end CriticalTensor

namespace CriticalTensor

/- Independent crossed blocks on complementary first-axis subspaces may be combined. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma cross_add {a b h n m : ℕ} (hl : Cross a h n) (hr : Cross b h m) : Cross (a+b) h (n+m) := by
  classical
  obtain ⟨xl,ul,yl,zl,hl⟩ := hl
  obtain ⟨xr,ur,yr,zr,hr⟩ := hr
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let p : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let first (f : Fin n → Fin a → ℂ) (g : Fin m → Fin b → ℂ) (t : Fin (n+m)) (i : Fin (a+b)) : ℂ :=
    (p.symm t).elim (fun s => (e.symm i).elim (f s) 0) (fun s => (e.symm i).elim 0 (g s))
  let second (f : Fin n → Fin h → ℂ) (g : Fin m → Fin h → ℂ) (t : Fin (n+m)) := (p.symm t).elim f g
  refine ⟨first xl xr,first ul ur,second yl yr,second zl zr,?_⟩
  intro T
  obtain ⟨v₁,w₁,h₁⟩ := hl (fun i => T (e (.inl i)))
  obtain ⟨v₂,w₂,h₂⟩ := hr (fun i => T (e (.inr i)))
  refine ⟨second v₁ v₂,second w₁ w₂,?_⟩
  intro i j k
  obtain ⟨s,rfl⟩ := e.surjective i
  let term (t : Fin (n+m)) := first ul ur t (e s)*(second v₁ v₂ t j*second zl zr t k) +
    first xl xr t (e s)*(second yl yr t j*second w₁ w₂ t k)
  change T (e s) j k = ∑ t,term t
  rw [← p.sum_comp term,Fintype.sum_sum_type]
  cases s with
  | inl i => simpa [term,first,second] using h₁ i j k
  | inr i => simpa [term,first,second] using h₂ i j k

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private lemma cross_small_two : Cross 2 2 2 := by
  let q (t j : Fin 2) : ℂ := if t=j then 1 else 0
  refine ⟨fun _ i => if i=0 then 1 else 0,fun _ i => if i=1 then 1 else 0,q,q,?_⟩
  intro T
  refine ⟨fun t j => T 1 j t,fun t k => T 0 t k,?_⟩
  intro i j k
  fin_cases i <;> simp [q,ite_mul,mul_ite,Finset.sum_ite_eq']

/- The two crossed groups on three first coordinates give a unimodular twelve-by-twelve matrix. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private lemma cross_small_three : Cross 3 2 3 := by
  let x₁ : Fin 3 → Fin 3 → ℂ := ![![1,0,0],![0,1,0],![0,0,1]]
  let x₂ : Fin 3 → Fin 3 → ℂ := ![![1,0,1],![0,1,1],![1,1,1]]
  let b : Fin 3 → Fin 2 → ℂ := ![![1,0],![0,1],![1,1]]
  refine ⟨x₁,x₂,b,b,?_⟩
  intro T
  let v : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 1 0 - T 1 0 0 + T 2 0 0 - T 2 1 0, T 0 1 0 - T 0 1 1],
    ![-T 1 0 0 + T 1 0 1, -T 0 1 1 + T 1 0 1 - T 2 0 1 + T 2 1 1],
    ![T 1 0 0, T 0 1 1]]
  let w : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 0 0 - T 0 1 0 - T 2 0 0 + T 2 1 0, T 0 0 1 - T 1 0 0],
    ![-T 0 1 1 + T 1 1 0, -T 1 0 1 + T 1 1 1 + T 2 0 1 - T 2 1 1],
    ![-T 0 1 0 + T 2 1 0, -T 1 0 1 + T 2 0 1]]
  refine ⟨v,w,?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_three,Matrix.cons_val_two,x₁,x₂,b,v,w] <;> ring_nf <;> rfl

/- At width two, two groups with one point per first coordinate span all crossed rows. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
lemma cross_width_two (a : ℕ) (ha : 2 ≤ a) : Cross a 2 a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h₂ : a=2
    · simpa [h₂] using cross_small_two
    by_cases h₃ : a=3
    · simpa [h₃] using cross_small_three
    have hsmall : Cross (a-2) 2 (a-2) := ih (a-2) (by omega) (by omega)
    simpa only [show a-2+2=a by omega] using cross_add hsmall cross_small_two

end CriticalTensor
end
end

section
/-! Removing the original central block from the graded tangent argument.
The underlying matrix construction, polynomial intersection and graded
surjectivity lemmas are by @mattdorman (#13485). The relative theorem and
its application to smaller border certificates are by @xlh1551. -/
namespace TensorBorderPropagation
open CriticalTensor CriticalTensor.RectGrowth MvPolynomial

/- A single parameter choice hits every prescribed entry outside the central
box, assuming only a border and a crossing certificate. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem relative_common (p : Dimensions) (G : Type) [Fintype G] [DecidableEq G]
    (hr : RectBorder p.a p.d p.e p.h p.base p.extra) (hc : Cross p.a p.h p.extra) :
    ∃ x : V p G → ℂ, ∀ T : RR p G → ℂ, ∃ z : CC p G → ℂ,
      ∀ i j k, (j.isRight=true ∨ k.isRight=true) →
        (actual p x).mulVec z (i,j,k) = T (i,j,k) := by
  classical
  let S := G ⊕ Pair G
  let M (s : S) := block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) (.inr s)
  have openSet (s : S) : ∃ x : V p G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    have each : ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr s)).mulVec := by
      rcases s with g|q
      · exact border_rank p g hr
      · exact cross_rank p q hc
    obtain ⟨x,h⟩ := each
    exact ⟨x,by simpa only [M,block_eval] using h⟩
  obtain ⟨x,_,hx⟩ := simultaneous_surjectivity M openSet 1 one_ne_zero
  let I := Σ s : S, Row p (.inr s)
  let J := Σ s : S, Col p (.inr s)
  let rows (r : I) := row p (.inr r.1) r.2
  let cols (c : J) := col p (.inr c.1) c.2
  let N : Matrix I J ℂ := fun r c => tangent p x (rows r) (cols c)
  have onto : Function.Surjective N.mulVec := by
    apply graded_surjective (fun r => r.1) (fun c => c.1) (fun s => lev (.inr s)) N
    · rintro ⟨s,i⟩ ⟨t,j⟩ h hl
      exact off p x (.inr s) (.inr t) (fun eq => h (Sum.inr.inj eq)) hl i j
    · intro s
      apply cover_matrix _ (block p x (.inr s)) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · simpa only [M,block_eval] using hx s
  let A : Matrix I (CC p G) ℂ := fun i j => tangent p x (rows i) j
  have hA : Function.Surjective A.mulVec := cover_matrix A N id cols Function.surjective_id (fun _ _ => rfl) onto
  refine ⟨x,fun T => ?_⟩
  obtain ⟨z,hz⟩ := hA (fun i => T (rows i))
  refine ⟨z,fun i j k h => ?_⟩
  obtain ⟨⟨s,r⟩,eq⟩ := row_surj p (i,j,k)
  cases s with
  | inl u =>
    obtain ⟨i',j',k'⟩ := r
    change (i',Sum.inl j',Sum.inl k') = (i,j,k) at eq
    cases eq
    simp at h
  | inr s =>
    have here := congrFun hz (⟨s,r⟩ : I)
    change (actual p x).mulVec z (row p (.inr s) r) = T (row p (.inr s) r) at here
    change row p (.inr s) r = (i,j,k) at eq
    rwa [eq] at here

end TensorBorderPropagation
end

section
namespace TensorBorderPropagation
open CriticalTensor CriticalTensor.RectGrowth

/- Make the fresh group the left summand and fold the earlier group into
the old axes. Bool labels true and false distinguish the two width-h groups. -/
private def mark {α β : Type} : β ⊕ (α ⊕ β) ≃ α ⊕ (Bool × β) where
  toFun
    | .inl j => .inr (true,j)
    | .inr (.inl i) => .inl i
    | .inr (.inr j) => .inr (false,j)
  invFun
    | .inl i => .inr (.inl i)
    | .inr (true,j) => .inl j
    | .inr (false,j) => .inr (.inr j)
  left_inv := by rintro (j|i|j) <;> rfl
  right_inv := by rintro (i|⟨b,j⟩); rfl; cases b <;> rfl

private def joinAxes (n h : ℕ) : Fin h ⊕ Fin (n+h) ≃ Fin n ⊕ (Bool × Fin h) :=
  ((Equiv.refl (Fin h)).sumCongr finSumFinEquiv.symm).trans mark

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem old_tail {p : Dimensions} {n : ℕ} (v : Fin p.base → Fin n → ℂ)
    (w : Bool → Fin p.extra → LocalAxis p n → ℂ) (t : Fin (p.base+p.extra)) (j : Fin p.h) :
    tail p v w (joinAxes p.base p.extra (.inr t)) (joinAxes n p.h (.inl j)) = 0 := by
  obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective t
  cases s <;> simp [joinAxes,mark,tail]

/- A width-h rectangular border and a full-rank crossing propagate to a new
border. No spanning hypothesis on the original central tensor is needed. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem border_step (p : Dimensions)
    (hr : RectBorder p.a p.d p.e p.h p.base p.extra) (hc : Cross p.a p.h p.extra) :
    RectBorder p.a (p.d+p.h) (p.e+p.h) p.h (p.base+p.extra) p.extra := by
  classical
  let F := joinAxes p.base p.extra
  let J := joinAxes p.d p.h
  let K := joinAxes p.e p.h
  obtain ⟨x,hx⟩ := relative_common p Bool hr hc
  let a := A p x
  let b := B p x
  let c := Cc p x
  have b0 (t : Fin (p.base+p.extra)) (j : Fin p.h) : b (F (.inr t)) (J (.inl j))=0 :=
    old_tail _ _ t j
  have c0 (t : Fin (p.base+p.extra)) (k : Fin p.h) : c (F (.inr t)) (K (.inl k))=0 :=
    old_tail _ _ t k
  refine ⟨fun t => a (F (.inl t)), fun t j => b (F (.inl t)) (J j), fun t k => c (F (.inl t)) (K k),
    fun t => a (F (.inr t)),fun t j => b (F (.inr t)) (J (.inr j)),
    fun t k => c (F (.inr t)) (K (.inr k)), ?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx (fun r => T r.1 (J.symm r.2.1) (K.symm r.2.2))
  refine ⟨fun t i => z (F (.inl t),.inl i),fun t j => z (F (.inl t),.inr (.inl (J j))),
    fun t k => z (F (.inl t),.inr (.inr (K k))),
    fun t j => z (F (.inr t),.inr (.inl (J (.inl j)))),
    fun t k => z (F (.inr t),.inr (.inr (K (.inl k)))), ?_⟩
  intro i j k boundary
  have outside : (J j).isRight=true ∨ (K k).isRight=true := by
    rcases j with j|j <;> rcases k with k|k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at boundary
  let one (s : Pt p Bool) := z (s,.inl i)*(b s (J j)*c s (K k)) +
      a s i*(z (s,.inr (.inl (J j)))*c s (K k)) + a s i*(b s (J j)*z (s,.inr (.inr (K k))))
  have hit := (hz i (J j) (K k) outside).symm
  simp only [Equiv.symm_apply_apply] at hit
  rw [action] at hit
  change T i j k = ∑ s, one s at hit
  rw [hit,← F.sum_comp one,Fintype.sum_sum_type]
  apply congrArg₂ (·+·) rfl
  apply Finset.sum_congr rfl
  intro t _
  rcases j with j|j <;> rcases k with k|k <;>
    simp_all only [one,Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,zero_add,add_zero,Sum.isLeft_inr,Bool.false_eq_true,or_self]

end TensorBorderPropagation
end

section
namespace TensorBorderPropagation
open CriticalTensor RectGrowth

/- Adding zero old points preserves a border certificate. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem border_mono {a b c h r s n : ℕ} (le : r ≤ n) (w : RectBorder a b c h r s) :
    RectBorder a b c h n s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨X,Y,Z,x,y,z,hit⟩ := w
  let pad {q : ℕ} (f : Fin r → Fin q → ℂ) : Fin (r+d) → Fin q → ℂ :=
    Fin.addCases f (fun _ _ => 0)
  refine ⟨X,Y,Z,pad x,pad y,pad z,?_⟩
  intro T
  obtain ⟨U,V,W,v,w,eq⟩ := hit T
  refine ⟨U,V,W,pad v,pad w,?_⟩
  intro i j k hk
  rw [eq i j k hk,Fin.sum_univ_add]
  cases j <;> cases k <;> simp [pad]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem border_steps {a b c h r s : ℕ} (w : RectBorder a b c h r s)
    (cross : Cross a h s) (t : ℕ) : RectBorder a (b+h*t) (c+h*t) h (r+s*t) s := by
  induction t with
  | zero => simpa using w
  | succ t ih =>
    have next := border_step (⟨a,b+h*t,c+h*t,h,r+s*t,s⟩ : Dimensions) ih cross
    simpa only [Nat.mul_succ,Nat.add_assoc] using next


end TensorBorderPropagation
end

section
namespace TensorSixGrowth
open CriticalTensor Matrix Function

/- A zero first or second factor can be replaced by the all-ones vector: the surviving
derivative terms remain available by setting the newly introduced variations to zero. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem regularize {a b c r : ℕ} (s : Spans (a+1) (b+1) c r) :
    ∃ x : Fin r → Fin (a+1) → ℂ, ∃ y : Fin r → Fin (b+1) → ℂ, ∃ z : Fin r → Fin c → ℂ,
    (∀ t, ∃ i, x t i ≠ 0) ∧ (∀ t, ∃ j, y t j ≠ 0) ∧
    ∀ T : Fin (a+1) → Fin (b+1) → Fin c → ℂ,
      ∃ u : Fin r → Fin (a+1) → ℂ, ∃ v : Fin r → Fin (b+1) → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
      T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := by
  classical
  obtain ⟨x,y,z,h⟩ := s
  let nz {n : ℕ} (v : Fin (n+1) → ℂ) := if v=0 then fun _ => 1 else v
  have some {n : ℕ} (v : Fin (n+1) → ℂ) : ∃ i, nz v i ≠ 0 := by
    by_cases hv : v=0
    · exact ⟨0,by simp [nz,hv]⟩
    · by_contra! no
      exact hv (funext (fun i => by simpa [nz,hv] using no i))
  refine ⟨fun t => nz (x t),fun t => nz (y t),z,fun t => some _,fun t => some _,?_⟩
  intro T
  obtain ⟨u,v,w,eq⟩ := h T
  refine ⟨fun t i => if y t=0 then 0 else u t i,
    fun t j => if x t=0 then 0 else v t j,
    fun t k => if x t=0 ∨ y t=0 then 0 else w t k,?_⟩
  intro i j k
  rw [eq]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hx : x t=0 <;> by_cases hy : y t=0 <;> simp [nz,hx,hy]

/- Remove two scalar redundancies per rank-one point by fixing one nonzero coordinate
in each of its first two factors. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem necessary {a b c r : ℕ} (s : Spans (a+1) (b+1) c r) :
    (a+1)*(b+1)*c ≤ r*(a+b+c) := by
  classical
  obtain ⟨x,y,z,hx,hy,h⟩ := regularize s
  choose ix px using hx
  choose iy py using hy
  let M : Matrix (Fin (a+1) × Fin (b+1) × Fin c) (Fin r × (Fin a ⊕ Fin b ⊕ Fin c)) ℂ :=
    fun ⟨i,j,k⟩ ⟨t,col⟩ => match col with
      | .inl f => if (ix t).succAbove f=i then y t j*z t k else 0
      | .inr (.inl f) => if (iy t).succAbove f=j then x t i*z t k else 0
      | .inr (.inr f) => if f=k then x t i*y t j else 0
  have padded {d : ℕ} (e : Fin (d+1)) (v : Fin (d+1) → ℂ) (hv : v e=0)
      (i : Fin (d+1)) (c : ℂ) :
      (∑ f : Fin d, (if e.succAbove f=i then c else 0)*v (e.succAbove f)) = c*v i := by
    have split := Fin.sum_univ_succAbove (fun f => (if f=i then c else 0)*v f) e
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at split ⊢
    simpa [hv] using split.symm
  have onto : Surjective M.mulVec := by
    intro target
    obtain ⟨u,v,w,eq⟩ := h (fun i j k => target (i,j,k))
    let A (t : Fin r) := u t (ix t)/x t (ix t)
    let B (t : Fin r) := v t (iy t)/y t (iy t)
    let du (t : Fin r) (i : Fin (a+1)) := u t i - A t*x t i
    let dv (t : Fin r) (j : Fin (b+1)) := v t j - B t*y t j
    let dw (t : Fin r) (k : Fin c) := w t k+(A t+B t)*z t k
    have ux (t : Fin r) : du t (ix t)=0 := by simp [du,A,px t]
    have vy (t : Fin r) : dv t (iy t)=0 := by simp [dv,B,py t]
    refine ⟨fun ⟨t,d⟩ => d.elim (fun f => du t ((ix t).succAbove f))
      (Sum.elim (fun f => dv t ((iy t).succAbove f)) (dw t)),?_⟩
    funext ⟨i,j,k⟩
    rw [eq i j k]
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,M,Sum.elim_inl,Sum.elim_inr]
    apply Finset.sum_congr rfl
    intro t _
    rw [padded (ix t) (du t) (ux t),padded (iy t) (dv t) (vy t)]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    dsimp only [du,dv,dw]
    ring
  have dim := LinearMap.finrank_le_finrank_of_surjective (f := M.mulVecLin) onto
  simpa [Module.finrank_pi,Fintype.card_prod,Fintype.card_sum,Nat.mul_assoc,Nat.add_assoc] using dim

end TensorSixGrowth
end

section
namespace TensorSixGrowth
open CriticalTensor

/- Adding zero rank-one points preserves the spanning condition. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem spans_mono {a b c r n : ℕ} (hr : r ≤ n) (s : Spans a b c r) : Spans a b c n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨x,y,z,h⟩ := s
  let pad {q : ℕ} (f : Fin r → Fin q → ℂ) : Fin (r+d) → Fin q → ℂ :=
    Fin.addCases f (fun _ _ => 0)
  refine ⟨pad x,pad y,pad z,?_⟩
  intro T
  obtain ⟨u,v,w,eq⟩ := h T
  refine ⟨pad u,pad v,pad w,?_⟩
  intro i j k
  rw [eq i j k,Fin.sum_univ_add]
  simp [pad]


end TensorSixGrowth
end

section
/-! The restricted tangent-matrix identification and anchored difference chart
are by mattdorman, from the merged reductions of Friedland's problem.
These declarations retain the registered statements and proofs.
-/
namespace CriticalJacobian
open MvPolynomial
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem restricted_tangent_iff {a b c r k : ℕ} (f : Fin k → Fin c)
    (P : Matrix ((Fin a × Fin b) × Fin c) (Fin r × (Fin a ⊕ (Fin b ⊕ Fin c)))
      (MvPolynomial (Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))) ℂ))
    (entry : ∀ i j l t v, P ((i,j),l) (t,v) =
      v.elim (fun ii => if ii=i then X (t,.inr (.inl j))*X (t,.inr (.inr l)) else 0)
        (Sum.elim (fun jj => if jj=j then X (t,.inl i)*X (t,.inr (.inr l)) else 0)
          (fun ll => if ll=l then X (t,.inl i)*X (t,.inr (.inl j)) else 0))) :
    (∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin k → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j l, T i j l =
          ∑ t, (u t i*(y t j*z t (f l)) + x t i*(v t j*z t (f l)) + x t i*(y t j*w t (f l)))) ↔
    ∃ p : (Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))) → ℂ,
      Function.Surjective ((P.submatrix (fun q : (Fin a × Fin b) × Fin k => (q.1,f q.2)) id).map
        (MvPolynomial.eval p)).mulVec := by
  let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M := P.submatrix (fun q : (Fin a × Fin b) × Fin k => (q.1,f q.2)) id
  have action (p q : V → ℂ) (i : Fin a) (j : Fin b) (l : Fin k) :
      (M.map (MvPolynomial.eval p)).mulVec q ((i,j),l) =
        ∑ t : Fin r, (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr (f l)))) +
          p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr (f l)))) +
          p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr (f l))))) := by
    change (∑ s : V, MvPolynomial.eval p (P ((i,j),f l) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [entry,apply_ite,ite_mul,Finset.sum_ite_eq']
    ring
  let pack (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) : V → ℂ :=
    fun (t,v) => v.elim (x t) (Sum.elim (y t) (z t))
  constructor
  · rintro ⟨x,y,z,h⟩
    refine ⟨pack x y z,?_⟩
    intro T
    obtain ⟨u,v,w,hu⟩ := h fun i j l => T ((i,j),l)
    refine ⟨pack u v w,?_⟩
    funext ⟨⟨i,j⟩,l⟩
    change (M.map (MvPolynomial.eval (pack x y z))).mulVec (pack u v w) ((i,j),l) = _
    rw [action]
    exact (hu i j l).symm
  · rintro ⟨p,h⟩
    refine ⟨fun t i => p (t,.inl i),fun t j => p (t,.inr (.inl j)),
      fun t l => p (t,.inr (.inr l)),?_⟩
    intro T
    obtain ⟨q,hq⟩ := h fun s => T s.1.1 s.1.2 s.2
    refine ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),
      fun t l => q (t,.inr (.inr l)),?_⟩
    intro i j l
    exact (congrFun hq ((i,j),l)).symm.trans (action p q i j l)

end CriticalJacobian

namespace ConsecutiveAnchor

open MvPolynomial

/- A surjective specialization persists after imposing a nonzero polynomial
condition on the same complex parameters. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem surjective_on_open {I J V : Type} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (p₀ : V → ℂ)
    (onto : Function.Surjective (M.map (eval p₀)).mulVec)
    (F : MvPolynomial V ℂ) (hF : F ≠ 0) :
    ∃ p : V → ℂ, eval p F ≠ 0 ∧ Function.Surjective (M.map (eval p)).mulVec := by
  classical
  obtain ⟨B,right⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have determinant (p : V → ℂ) : eval p D.det = (M.map (eval p) * B).det := by
    have constant : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval p) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, constant]
  have nonzero : D.det ≠ 0 := by
    have value : eval p₀ D.det = 1 := by rw [determinant, right, Matrix.det_one]
    intro h
    exact zero_ne_one (by simpa only [h,map_zero] using value)
  obtain ⟨p,both⟩ : ∃ p : V → ℂ, eval p (D.det*F) ≠ 0 := by
    by_contra! vanish
    exact mul_ne_zero nonzero hF (MvPolynomial.funext fun p => by rw [vanish p,map_zero])
  rw [map_mul, determinant] at both
  obtain ⟨hdet,openAt⟩ := mul_ne_zero_iff.mp both
  refine ⟨p,openAt,?_⟩
  have surj : Function.Surjective (M.map (eval p)*B).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro T
  obtain ⟨u,hu⟩ := surj T
  exact ⟨B.mulVec u, (Matrix.mulVec_mulVec ..).trans hu⟩

/- If the tangent spaces span somewhere, they span with any prescribed
nonzero polynomial in their factor coordinates also nonzero. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem tangent_on_open {a b c r : ℕ}
    (witness : ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k)))
    (F : MvPolynomial (Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))) ℂ) (hF : F ≠ 0) :
    ∃ p : (Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))) → ℂ, eval p F ≠ 0 ∧
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
            p (t,.inl i)*(v t j*p (t,.inr (.inr k))) + p (t,.inl i)*(p (t,.inr (.inl j))*w t k)) := by
  classical
  let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix ((Fin a × Fin b) × Fin c) V (MvPolynomial V ℂ) := fun row col =>
    col.2.elim (fun i => if i=row.1.1 then X (col.1,.inr (.inl row.1.2))*X (col.1,.inr (.inr row.2)) else 0)
      (Sum.elim (fun j => if j=row.1.2 then X (col.1,.inl row.1.1)*X (col.1,.inr (.inr row.2)) else 0)
        (fun k => if k=row.2 then X (col.1,.inl row.1.1)*X (col.1,.inr (.inl row.1.2)) else 0))
  obtain ⟨p₀,initial⟩ := (CriticalJacobian.restricted_tangent_iff (a:=a) (b:=b) (c:=c) (r:=r)
    id M (fun _ _ _ _ _ => rfl)).mp witness
  obtain ⟨p,openAt,onto⟩ := surjective_on_open M p₀ initial F hF
  refine ⟨p,openAt,?_⟩
  intro T
  obtain ⟨q,hq⟩ := onto (fun row => T row.1.1 row.1.2 row.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)), fun t k => q (t,.inr (.inr k)),?_⟩
  intro i j k
  refine (congrFun hq ((i,j),k)).symm.trans ?_
  change (∑ s : V, eval p (M ((i,j),k) s)*q s) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [M,apply_ite,ite_mul,Finset.sum_ite_eq']
  ring

end ConsecutiveAnchor

namespace ConsecutiveAnchor

open MvPolynomial

/- Any prescribed `c` distinct point labels can have independent third
factors while spanning and avoiding all first- and second-factor coordinate hyperplanes. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem spanning_with_basis {a b c r : ℕ} (first : Fin c ↪ Fin r)
    (witness : ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      (∀ t i, x t i ≠ 0) ∧ (∀ t j, y t j ≠ 0) ∧ (Matrix.of (fun k i => z (first i) k)).det ≠ 0 ∧
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k)) := by
  classical
  let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let Z : Matrix (Fin c) (Fin c) (MvPolynomial V ℂ) := fun k i => X (first i,.inr (.inr k))
  let sample (q : V) : ℂ := q.2.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun k => if q.1=first k then 1 else 0))
  have ident : Z.map (eval sample) = 1 := by
    ext k i
    change eval sample (X (first i,.inr (.inr k))) = (1 : Matrix (Fin c) (Fin c) ℂ) k i
    rw [eval_X,Matrix.one_apply]
    change (if first i=first k then (1:ℂ) else 0) = if k=i then 1 else 0
    by_cases h : i=k
    · subst k; simp
    · rw [if_neg (fun eq => h (first.injective eq)),if_neg (Ne.symm h)]
  have independent : Z.det ≠ 0 := by
    intro vanish
    have evaluated := congrArg (eval sample) vanish
    rw [RingHom.map_det,RingHom.mapMatrix_apply,ident,Matrix.det_one,map_zero] at evaluated
    exact one_ne_zero evaluated
  let coordinates : MvPolynomial V ℂ := ∏ v : V, X v
  have coordinate_product : coordinates ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => X_ne_zero v
  obtain ⟨p,hp,hit⟩ := tangent_on_open witness (Z.det*coordinates) (mul_ne_zero independent coordinate_product)
  simp only [map_mul,coordinates,map_prod,eval_X] at hp
  obtain ⟨det,nonzero⟩ := mul_ne_zero_iff.mp hp
  have every (v : V) : p v ≠ 0 := Finset.prod_ne_zero_iff.mp nonzero v (Finset.mem_univ v)
  refine ⟨fun t i => p (t,.inl i), fun t j => p (t,.inr (.inl j)), fun t k => p (t,.inr (.inr k)),
    fun t i => every (t,.inl i), fun t j => every (t,.inr (.inl j)), ?_, hit⟩
  rw [RingHom.map_det,RingHom.mapMatrix_apply] at det
  have eq : Z.map (eval p) = Matrix.of (fun k i => p (first i,.inr (.inr k))) := by
    ext k i
    exact eval_X _
  rwa [eq] at det

end ConsecutiveAnchor

namespace ConsecutiveAnchor

/- A surjective linear change of coordinates in the third factor preserves
spanning. The third variations are transformed by the same map. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem change_third {K S : Type} [Field K] [Fintype S] {a b c : ℕ}
    (F : (Fin c → K) →ₗ[K] (Fin c → K)) (onto : Function.Surjective F)
    (x : S → Fin a → K) (y : S → Fin b → K) (z : S → Fin c → K)
    (span : ∀ T : Fin a → Fin b → Fin c → K, ∃ u : S → Fin a → K,
      ∃ v : S → Fin b → K, ∃ w : S → Fin c → K, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∀ T : Fin a → Fin b → Fin c → K, ∃ u : S → Fin a → K,
      ∃ v : S → Fin b → K, ∃ w : S → Fin c → K, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*F (z t) k) + x t i*(v t j*F (z t) k) + x t i*(y t j*w t k)) := by
  classical
  intro T
  choose Y lift using fun i j => onto (T i j)
  obtain ⟨u,v,w,hit⟩ := span Y
  refine ⟨u,v,fun t => F (w t),?_⟩
  intro i j k
  have split : Y i j = ∑ t, ((u t i*y t j + x t i*v t j) • z t + (x t i*y t j) • w t) := by
    funext l
    rw [hit i j l,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have eq := congrArg F split
  rw [lift i j] at eq
  simp only [map_sum,map_add,map_smul] at eq
  rw [congrFun eq k,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/- Reindex both the factors and the variations by the same point bijection. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem reindex {K S U : Type} [Field K] [Fintype S] [Fintype U] {a b c : ℕ}
    (e : S ≃ U) (x : U → Fin a → K) (y : U → Fin b → K) (z : U → Fin c → K)
    (span : ∀ T : Fin a → Fin b → Fin c → K, ∃ u : U → Fin a → K,
      ∃ v : U → Fin b → K, ∃ w : U → Fin c → K, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∀ T : Fin a → Fin b → Fin c → K, ∃ u : S → Fin a → K,
      ∃ v : S → Fin b → K, ∃ w : S → Fin c → K, ∀ i j k,
        T i j k = ∑ t, (u t i*(y (e t) j*z (e t) k) + x (e t) i*(v t j*z (e t) k) +
          x (e t) i*(y (e t) j*w t k)) := by
  intro T
  obtain ⟨u,v,w,hit⟩ := span T
  refine ⟨fun t => u (e t),fun t => v (e t),fun t => w (e t),?_⟩
  intro i j k
  exact (hit i j k).trans (e.sum_comp (fun t => u t i*(y t j*z t k) +
    x t i*(v t j*z t k) + x t i*(y t j*w t k))).symm

end ConsecutiveAnchor

namespace ConsecutiveAnchor

/- Choose a spanning witness whose first `c` third factors are the standard
basis, while keeping every coordinate of the other two factors nonzero. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem tangent_iff_anchored {a b c r : ℕ} (hc : c ≤ r) :
    let spans {S : Type} [Fintype S] (x : S → Fin a → ℂ) (y : S → Fin b → ℂ)
        (z : S → Fin c → ℂ) :=
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : S → Fin a → ℂ, ∃ v : S → Fin b → ℂ,
        ∃ w : S → Fin c → ℂ, ∀ i j k, T i j k =
          ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))
    let S := Fin c ⊕ Fin (r-c)
    (∃ x : Fin r → Fin a → ℂ, ∃ y z, spans x y z) ↔
      ∃ x : S → Fin a → ℂ, ∃ y : S → Fin b → ℂ, ∃ tail : Fin (r-c) → Fin c → ℂ,
        (∀ t i, x t i ≠ 0) ∧ (∀ t j, y t j ≠ 0) ∧ spans x y (Sum.elim (fun i => Pi.single i 1) tail) := by
  classical
  intro spans S
  let e : S ≃ Fin r := finSumFinEquiv.trans (finCongr (show c+(r-c)=r by omega))
  let first : Fin c ↪ Fin r := ⟨fun i => e (.inl i),e.injective.comp Sum.inl_injective⟩
  constructor
  · intro witness
    obtain ⟨x,y,z,hx,hy,regular,hit⟩ := spanning_with_basis first witness
    let B := Matrix.of (fun k i => z (first i) k)
    let F := (B⁻¹).mulVecLin
    have inverse (v : Fin c → ℂ) : F (B.mulVec v) = v := by
      change (B⁻¹).mulVec (B.mulVec v) = v
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr regular),Matrix.one_mulVec]
    have column (i : Fin c) : F (z (first i)) = Pi.single i 1 := by
      have eq : B.mulVec (Pi.single i 1) = z (first i) := by rw [Matrix.mulVec_single_one]; rfl
      rw [← eq]
      exact inverse _
    let tail (t : Fin (r-c)) := F (z (e (.inr t)))
    have anchored : (fun t : S => F (z (e t))) = Sum.elim (fun i => Pi.single i 1) tail := by
      funext t
      rcases t with i | t
      · exact column i
      · rfl
    refine ⟨fun t => x (e t),fun t => y (e t),tail,fun t => hx (e t),fun t => hy (e t),?_⟩
    rw [← anchored]
    exact reindex e x y (fun t => F (z t)) (change_third F (fun v => ⟨B.mulVec v,inverse v⟩) x y z hit)
  · rintro ⟨x,y,tail,_,_,hit⟩
    let z : S → Fin c → ℂ := Sum.elim (fun i => Pi.single i 1) tail
    exact ⟨fun t => x (e.symm t),fun t => y (e.symm t),fun t => z (e.symm t),reindex e.symm x y z hit⟩

end ConsecutiveAnchor

namespace ConsecutiveAnchor

/- In the anchored chart both first coordinates of the remaining projective
factors may also be normalized to one, point by point. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem tangent_iff_anchored_affine (a b c d : ℕ) :
    let spans {S : Type} [Fintype S] (x : S → Fin (a+1) → ℂ) (y : S → Fin (b+1) → ℂ)
        (z : S → Fin c → ℂ) :=
      ∀ T : Fin (a+1) → Fin (b+1) → Fin c → ℂ, ∃ u : S → Fin (a+1) → ℂ, ∃ v : S → Fin (b+1) → ℂ,
        ∃ w : S → Fin c → ℂ, ∀ i j k, T i j k =
          ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))
    let P := Fin c ⊕ Fin d
    (∃ x : Fin (c+d) → Fin (a+1) → ℂ, ∃ y z, spans x y z) ↔
      ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ tail : Fin d → Fin c → ℂ,
        spans (fun t => Fin.cases 1 (x t)) (fun t => Fin.cases 1 (y t)) (Sum.elim (fun i => Pi.single i 1) tail) := by
  classical
  intro spans P
  let e : P ≃ Fin (c+d) := finSumFinEquiv
  constructor
  · intro witness
    have chosen := (tangent_iff_anchored (a:=a+1) (b:=b+1) (c:=c) (r:=c+d) (by omega)).mp witness
    rw [Nat.add_sub_cancel_left] at chosen
    obtain ⟨x,y,tail,hx,hy,hit⟩ := chosen
    let X (t : P) (i : Fin (a+1)) := x t i / x t 0
    let Y (t : P) (j : Fin (b+1)) := y t j / y t 0
    have hx' : (fun t : P => Fin.cases 1 (fun i : Fin a => X t i.succ)) = X := by
      funext t i
      refine Fin.cases ?_ (fun _ => rfl) i
      simp [X,hx t 0]
    have hy' : (fun t : P => Fin.cases 1 (fun j : Fin b => Y t j.succ)) = Y := by
      funext t j
      refine Fin.cases ?_ (fun _ => rfl) j
      simp [Y,hy t 0]
    refine ⟨fun t i => X t i.succ,fun t j => Y t j.succ,tail,?_⟩
    rw [hx',hy']
    intro T
    obtain ⟨u,v,w,repr⟩ := hit T
    refine ⟨fun t i => y t 0*u t i,fun t j => x t 0*v t j,fun t k => (x t 0*y t 0)*w t k,?_⟩
    intro i j k
    rw [repr i j k]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [X,Y]
    field_simp [hx t 0,hy t 0]
  · rintro ⟨x,y,tail,hit⟩
    let X (t : P) : Fin (a+1) → ℂ := Fin.cases 1 (x t)
    let Y (t : P) : Fin (b+1) → ℂ := Fin.cases 1 (y t)
    let Z : P → Fin c → ℂ := Sum.elim (fun i => Pi.single i 1) tail
    exact ⟨fun t => X (e.symm t),fun t => Y (e.symm t),fun t => Z (e.symm t),reindex e.symm X Y Z hit⟩

end ConsecutiveAnchor

namespace ConsecutiveQuotient

/- Slice-dependent local ranges and an independently variable common span can
both be eliminated before testing the remaining coupled map. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem anchored_range_iff {K E A I C U : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup A] [Module K A] [Fintype I]
    (g : I → E) (B : C → A →ₗ[K] E) (L : U → C → E) :
    (∀ F : C → E, ∃ u : U, ∃ v : C → A, ∃ w : I → C → K, ∀ k,
      F k = L u k + B k (v k) + ∑ t, w t k • g t) ↔
    Function.Surjective (fun (u : U) (k : C) =>
      (Submodule.span K (Set.range g) ⊔ (B k).range).mkQ (L u k)) := by
  classical
  let W := Submodule.span K (Set.range g)
  have fiber (k : C) (z : E) : z ∈ W ⊔ (B k).range ↔
      ∃ v : A, ∃ w : I → K, z = B k v + ∑ i, w i • g i := by
    constructor
    · intro h
      obtain ⟨z₁,h₁,z₂,⟨v,rfl⟩,hz⟩ := Submodule.mem_sup.mp h
      obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h₁
      exact ⟨v,w,by rw [hw,←hz,add_comm]⟩
    · rintro ⟨v,w,rfl⟩
      exact Submodule.mem_sup.mpr ⟨_,(Submodule.mem_span_range_iff_exists_fun K).mpr ⟨w,rfl⟩,
        _,⟨v,rfl⟩,add_comm _ _⟩
  have lift (F H : C → E) :
      (∃ v : C → A, ∃ w : I → C → K, ∀ k, F k = H k + B k (v k) + ∑ i, w i k • g i) ↔
      ∀ k, (W ⊔ (B k).range).mkQ (F k) = (W ⊔ (B k).range).mkQ (H k) := by
    constructor
    · rintro ⟨v,w,hw⟩ k
      apply (Submodule.Quotient.eq _).mpr
      apply (fiber k _).mpr
      exact ⟨v k, fun i => w i k, by rw [hw k]; abel⟩
    · intro h
      choose v w hv using fun k => (fiber k _).mp ((Submodule.Quotient.eq _).mp (h k))
      exact ⟨v,fun i k => w k i,fun k => by rw [(sub_eq_iff_eq_add).mp (hv k)]; abel⟩
  constructor
  · intro total q
    choose F hF using fun k => (W ⊔ (B k).range).mkQ_surjective (q k)
    obtain ⟨u,hu⟩ := total F
    exact ⟨u,funext fun k => ((lift F (L u)).mp hu k).symm.trans (hF k)⟩
  · intro reduced F
    obtain ⟨u,hu⟩ := reduced (fun k => (W ⊔ (B k).range).mkQ (F k))
    exact ⟨u,(lift F (L u)).mpr (fun k => (congrFun hu k).symm)⟩

/- Anchor c third factors at the coordinate vectors. All third-factor
variations fill W in each slice, and the first/second variations of the
anchored point k fill D k in slice k. Only the d other points couple slices. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem anchored_tangent_iff {K : Type*} [Field K] {a b c d : ℕ}
    (x : Fin c ⊕ Fin d → Fin a → K) (y : Fin c ⊕ Fin d → Fin b → K)
    (z : Fin d → Fin c → K) :
    let Z : Fin c ⊕ Fin d → Fin c → K := Sum.elim (fun l k => if l=k then 1 else 0) z
    let g (t : Fin c ⊕ Fin d) (ij : Fin a × Fin b) := x t ij.1 * y t ij.2
    let B (t : Fin c ⊕ Fin d) (uv : (Fin a → K) × (Fin b → K)) (ij : Fin a × Fin b) :=
      uv.1 ij.1 * y t ij.2 + x t ij.1 * uv.2 ij.2
    let W := Submodule.span K (Set.range g)
    let D (k : Fin c) := Submodule.span K (Set.range (B (.inl k)))
    (∀ T : Fin a → Fin b → Fin c → K,
      ∃ u : Fin c ⊕ Fin d → Fin a → K, ∃ v : Fin c ⊕ Fin d → Fin b → K,
      ∃ w : Fin c ⊕ Fin d → Fin c → K, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*Z t k) + x t i*(v t j*Z t k) + x t i*(y t j*w t k))) ↔
    Function.Surjective (fun (uv : (Fin d → Fin a → K) × (Fin d → Fin b → K)) (k : Fin c) =>
      (W ⊔ D k).mkQ (∑ t : Fin d, z t k • B (.inr t) (uv.1 t,uv.2 t))) := by
  classical
  intro Z g B W D
  let localMap (k : Fin c) : ((Fin a → K) × (Fin b → K)) →ₗ[K] (Fin a × Fin b → K) := {
    toFun := B (.inl k)
    map_add' := by
      intro p q; funext ⟨i,j⟩
      change (p.1 i+q.1 i)*y (.inl k) j+x (.inl k) i*(p.2 j+q.2 j) =
        (p.1 i*y (.inl k) j+x (.inl k) i*p.2 j)+(q.1 i*y (.inl k) j+x (.inl k) i*q.2 j)
      ring
    map_smul' := by
      intro s p; funext ⟨i,j⟩
      change (s*p.1 i)*y (.inl k) j+x (.inl k) i*(s*p.2 j) =
        s*(p.1 i*y (.inl k) j+x (.inl k) i*p.2 j)
      ring }
  have local_eq (k : Fin c) : D k = (localMap k).range := Submodule.span_eq (localMap k).range
  let L (uv : (Fin d → Fin a → K) × (Fin d → Fin b → K)) (k : Fin c) :=
    ∑ t : Fin d, z t k • B (.inr t) (uv.1 t,uv.2 t)
  change _ ↔ Function.Surjective (fun uv k => (W ⊔ D k).mkQ (L uv k))
  have space : D=fun k => (localMap k).range := funext local_eq
  rw [space, ← anchored_range_iff g localMap L]
  have entry (u : Fin c ⊕ Fin d → Fin a → K) (v : Fin c ⊕ Fin d → Fin b → K)
      (w : Fin c ⊕ Fin d → Fin c → K) (i : Fin a) (j : Fin b) (k : Fin c) :
      (L (fun t => u (.inr t),fun t => v (.inr t)) k +
        localMap k (u (.inl k),v (.inl k)) + ∑ t, w t k • g t) (i,j) =
        ∑ t, (u t i*(y t j*Z t k) + x t i*(v t j*Z t k) + x t i*(y t j*w t k)) := by
    calc
      _ = (∑ t, Z t k * B t (u t,v t) (i,j)) + ∑ t, w t k * g t (i,j) := by
        simp only [L,localMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Finset.sum_apply,
          Pi.smul_apply,smul_eq_mul,Fintype.sum_sum_type,Z,Sum.elim_inl,Sum.elim_inr,
          ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        abel
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        dsimp only [B,g]
        ring
  constructor
  · intro full target
    obtain ⟨u,v,w,h⟩ := full (fun i j k => target k (i,j))
    refine ⟨(fun t => u (.inr t),fun t => v (.inr t)),fun k => (u (.inl k),v (.inl k)),w,?_⟩
    intro k; funext ⟨i,j⟩
    exact (h i j k).trans (entry u v w i j k).symm
  · intro full target
    obtain ⟨uv,s,w,h⟩ := full (fun k ij => target ij.1 ij.2 k)
    let u := Sum.elim (fun k => (s k).1) uv.1
    let v := Sum.elim (fun k => (s k).2) uv.2
    refine ⟨u,v,w,fun i j k => ?_⟩
    exact (congrFun (h k) (i,j)).trans (entry u v w i j k)

end ConsecutiveQuotient

namespace ConsecutiveQuotient

/- Quotienting by variable subspaces that contain the point products permits both coordinate gauges. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem compress_slice_gauges {K : Type*} [Field K] {a b c r : ℕ}
    (x : Fin r → Fin (a+1) → K) (y : Fin r → Fin (b+1) → K) (z : Fin r → Fin c → K)
    (N : Fin c → Submodule K (Fin (a+1) × Fin (b+1) → K))
    (included : ∀ k t, (fun ij : Fin (a+1) × Fin (b+1) => x t ij.1*y t ij.2) ∈ N k)
    (hx : ∀ t, x t 0≠0) (hy : ∀ t, y t 0≠0) :
    let L (uv : (Fin r → Fin (a+1) → K) × (Fin r → Fin (b+1) → K)) (k : Fin c) :=
      (N k).mkQ (∑ t, z t k • fun ij : Fin (a+1) × Fin (b+1) =>
        uv.1 t ij.1 * y t ij.2 + x t ij.1 * uv.2 t ij.2)
    Function.Surjective L ↔ Function.Surjective
      (fun (uv : (Fin r → Fin a → K) × (Fin r → Fin b → K)) =>
        L (fun t => Fin.cases 0 (uv.1 t),fun t => Fin.cases 0 (uv.2 t))) := by
  classical
  intro L
  let g (t : Fin r) (ij : Fin (a+1) × Fin (b+1)) := x t ij.1 * y t ij.2
  constructor
  · intro full target
    obtain ⟨⟨u,v⟩,covers⟩ := full target
    let u₀ (t : Fin r) := u t 0 / x t 0
    let v₀ (t : Fin r) := v t 0 / y t 0
    let u' (t : Fin r) (i : Fin (a+1)) := u t i-u₀ t*x t i
    let v' (t : Fin r) (j : Fin (b+1)) := v t j-v₀ t*y t j
    refine ⟨(fun t i => u' t i.succ, fun t j => v' t j.succ),?_⟩
    have eu (t : Fin r) : Fin.cases 0 (fun i => u' t i.succ) = u' t := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      simp [u',u₀,hx t]
    have ev (t : Fin r) : Fin.cases 0 (fun j => v' t j.succ) = v' t := by
      funext j
      refine Fin.cases ?_ (fun _ => rfl) j
      simp [v',v₀,hy t]
    change L (fun t => Fin.cases 0 (fun i => u' t i.succ),
       fun t => Fin.cases 0 (fun j => v' t j.succ)) = target
    simp only [eu,ev]
    refine Eq.trans ?_ covers
    funext k
    apply (Submodule.Quotient.eq (N k)).mpr
    rw [← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro t _
    have e : z t k • (fun ij : Fin (a+1) × Fin (b+1) =>
        u' t ij.1*y t ij.2+x t ij.1*v' t ij.2) -
        z t k • (fun ij : Fin (a+1) × Fin (b+1) =>
        u t ij.1*y t ij.2+x t ij.1*v t ij.2) =
        (-(z t k)*(u₀ t+v₀ t)) • g t := by
      funext ij
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,g,u',v']
      ring
    rw [e]
    exact (N k).smul_mem _ (included k t)
  · intro small target
    obtain ⟨⟨u,v⟩,h⟩ := small target
    exact ⟨(fun t => Fin.cases 0 (u t),fun t => Fin.cases 0 (v t)),h⟩

/- In the normalized coordinate chart the anchored test needs only d(a+b)
scalar variations, with both coordinates set to zero at the first basis position. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem anchored_tangent_iff_gauged {K : Type*} [Field K] {a b c d : ℕ}
    (x : Fin c ⊕ Fin d → Fin (a+1) → K) (y : Fin c ⊕ Fin d → Fin (b+1) → K)
    (z : Fin d → Fin c → K)
    (hx : ∀ t : Fin d, x (.inr t) 0 ≠ 0) (hy : ∀ t : Fin d, y (.inr t) 0 ≠ 0) :
    let Z : Fin c ⊕ Fin d → Fin c → K := Sum.elim (fun l k => if l=k then 1 else 0) z
    let g (t : Fin c ⊕ Fin d) (ij : Fin (a+1) × Fin (b+1)) := x t ij.1 * y t ij.2
    let B (t : Fin c ⊕ Fin d) (uv : (Fin (a+1) → K) × (Fin (b+1) → K)) (ij : Fin (a+1) × Fin (b+1)) :=
      uv.1 ij.1 * y t ij.2 + x t ij.1 * uv.2 ij.2
    let W := Submodule.span K (Set.range g)
    let D (k : Fin c) := Submodule.span K (Set.range (B (.inl k)))
    (∀ T : Fin (a+1) → Fin (b+1) → Fin c → K,
      ∃ u : Fin c ⊕ Fin d → Fin (a+1) → K, ∃ v : Fin c ⊕ Fin d → Fin (b+1) → K,
      ∃ w : Fin c ⊕ Fin d → Fin c → K, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*Z t k) + x t i*(v t j*Z t k) + x t i*(y t j*w t k))) ↔
    Function.Surjective (fun (uv : (Fin d → Fin a → K) × (Fin d → Fin b → K)) (k : Fin c) =>
      (W ⊔ D k).mkQ (∑ t : Fin d, z t k • B (.inr t) (Fin.cases 0 (uv.1 t), Fin.cases 0 (uv.2 t)))) := by
  intro Z g B W D
  let N (k : Fin c) := W ⊔ D k
  have hin (k : Fin c) (t : Fin d) : g (.inr t) ∈ N k :=
    (le_sup_left : W ≤ N k) (Submodule.subset_span (Set.mem_range_self (f:=g) (Sum.inr t)))
  exact (anchored_tangent_iff x y z).trans (compress_slice_gauges (fun t => x (.inr t))
    (fun t => y (.inr t)) z N hin hx hy)

end ConsecutiveQuotient

namespace ConsecutiveChart

/- Delete the row and column of an anchored point after subtracting their
affine multiples. This map kills exactly the two anchored variation spaces. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem corner {K : Type*} [Field K] {a b : ℕ} (x : Fin a → K) (y : Fin b → K) :
    let X : Fin (a+1) → K := Fin.cases 1 x
    let Y : Fin (b+1) → K := Fin.cases 1 y
    ∃ p : (Fin (a+1) × Fin (b+1) → K) →ₗ[K] (Fin a × Fin b → K),
      (∀ M i j, p M (i,j) = M (i.succ,j.succ) - x i*M (0,j.succ) -
        y j*M (i.succ,0) + x i*y j*M (0,0)) ∧
      Function.Surjective p ∧
      (∀ (u : Fin (a+1) → K) (v : Fin (b+1) → K) i j,
        p (fun ij => u ij.1*v ij.2) (i,j) =
          (u i.succ-x i*u 0)*(v j.succ-y j*v 0)) ∧
      LinearMap.ker p = Submodule.span K (Set.range
        (fun uv : (Fin (a+1) → K) × (Fin (b+1) → K) =>
          fun ij : Fin (a+1) × Fin (b+1) => uv.1 ij.1 * Y ij.2 + X ij.1 * uv.2 ij.2)) := by
  intro X Y
  let p : (Fin (a+1) × Fin (b+1) → K) →ₗ[K] (Fin a × Fin b → K) :=
    { toFun := fun M ij => M (ij.1.succ,ij.2.succ)-x ij.1*M (0,ij.2.succ)-
        y ij.2*M (ij.1.succ,0)+x ij.1*y ij.2*M (0,0)
      map_add' := by intro M N; funext ij; simp only [Pi.add_apply]; ring
      map_smul' := by intro k M; funext ij; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨p,fun _ _ _ => rfl,?_,?_,le_antisymm ?_ ?_⟩
  · intro F
    let M (ij : Fin (a+1) × Fin (b+1)) : K :=
      Fin.cases 0 (fun i => Fin.cases 0 (fun j => F (i,j)) ij.2) ij.1
    refine ⟨M,?_⟩
    funext ij
    simp [p,M]
  · intro u v i j
    change u i.succ*v j.succ - x i*(u 0*v j.succ) - y j*(u i.succ*v 0) +
      x i*y j*(u 0*v 0) = _
    ring
  · intro M hM
    have van : p M = 0 := hM
    let u (i : Fin (a+1)) := M (i,0)
    let v (j : Fin (b+1)) := M (0,j) - M (0,0)*Y j
    apply Submodule.subset_span
    refine ⟨(u,v),?_⟩
    funext ⟨i,j⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [u,v,X,Y]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [u,v,X,Y]
      · have h := congrFun van (i,j)
        change M (i.succ,j.succ)-x i*M (0,j.succ)-y j*M (i.succ,0)+x i*y j*M (0,0)=0 at h
        change M (i.succ,0)*y j + x i*(M (0,j.succ)-M (0,0)*y j) = M (i.succ,j.succ)
        linear_combination -h
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,v⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext ⟨i,j⟩
    change (u i.succ*y j+x i*v j.succ) - x i*(u 0*y j+1*v j.succ) -
      y j*(u i.succ*1+x i*v 0) + x i*y j*(u 0*1+1*v 0) = 0
    ring

/- A representative for every quotient value can be chosen separately
on each slice. This describes surjectivity by membership in the fiber. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem onto_quotient_iff {K E C U : Type*} [Field K] [AddCommGroup E] [Module K E]
    (S : C → Submodule K E) (L : U → C → E) :
    Function.Surjective (fun (u : U) (k : C) => (S k).mkQ (L u k)) ↔
      ∀ F : C → E, ∃ u, ∀ k, F k - L u k ∈ S k := by
  classical
  constructor
  · intro onto F
    obtain ⟨u,h⟩ := onto (fun k => (S k).mkQ (F k))
    exact ⟨u,fun k => (Submodule.Quotient.eq (S k)).mp (congrFun h k).symm⟩
  · intro fill f
    choose F hF using fun k => (S k).mkQ_surjective (f k)
    obtain ⟨u,hu⟩ := fill F
    exact ⟨u,funext fun k => ((Submodule.Quotient.eq (S k)).mpr (hu k)).symm.trans (hF k)⟩

/- Projecting each output slice through its own surjection preserves
the quotient test when the inverse images of the denominator spaces match. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem quotient_projection {K E V C U : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] (p : C → E →ₗ[K] V) (surj : ∀ k, Function.Surjective (p k))
    (S : C → Submodule K E) (W : C → Submodule K V)
    (coincide : ∀ k, (W k).comap (p k) = S k) (L : U → C → E) :
    Function.Surjective (fun (u : U) (k : C) => (S k).mkQ (L u k)) ↔
    Function.Surjective (fun (u : U) (k : C) => (W k).mkQ (p k (L u k))) := by
  rw [onto_quotient_iff S L, onto_quotient_iff W (fun u k => p k (L u k))]
  constructor
  · intro fill f
    choose F hF using fun k => surj k (f k)
    obtain ⟨u,hu⟩ := fill F
    refine ⟨u,fun k => ?_⟩
    rw [← hF k, ← map_sub]
    change F k - L u k ∈ (W k).comap (p k)
    rw [coincide]
    exact hu k
  · intro fill F
    obtain ⟨u,hu⟩ := fill (fun k => p k (F k))
    refine ⟨u,fun k => ?_⟩
    rw [← coincide]
    change p k (F k - L u k) ∈ W k
    rw [map_sub]
    exact hu k

end ConsecutiveChart

namespace ConsecutiveChart

/- Project each anchored slice to its bottom-right corner. For normalized
vectors the projected products contain only differences from that anchor. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem affine_difference_iff {K : Type*} [Field K] {a b c d : ℕ}
    (x : Fin c ⊕ Fin d → Fin a → K) (y : Fin c ⊕ Fin d → Fin b → K)
    (z : Fin d → Fin c → K) :
    let X (t : Fin c ⊕ Fin d) : Fin (a+1) → K := Fin.cases 1 (x t)
    let Y (t : Fin c ⊕ Fin d) : Fin (b+1) → K := Fin.cases 1 (y t)
    let g (t : Fin c ⊕ Fin d) (ij : Fin (a+1) × Fin (b+1)) := X t ij.1 * Y t ij.2
    let B (t : Fin c ⊕ Fin d) (uv : (Fin (a+1) → K) × (Fin (b+1) → K))
        (ij : Fin (a+1) × Fin (b+1)) := uv.1 ij.1*Y t ij.2+X t ij.1*uv.2 ij.2
    let W := Submodule.span K (Set.range g)
    let D (k : Fin c) := Submodule.span K (Set.range (B (.inl k)))
    let dx (k : Fin c) (t : Fin c ⊕ Fin d) (i : Fin a) := x t i - x (.inl k) i
    let dy (k : Fin c) (t : Fin c ⊕ Fin d) (j : Fin b) := y t j - y (.inl k) j
    let V (k : Fin c) := Submodule.span K (Set.range (fun (t : Fin c ⊕ Fin d) (ij : Fin a × Fin b) =>
      dx k t ij.1 * dy k t ij.2))
    Function.Surjective (fun (uv : (Fin d → Fin a → K) × (Fin d → Fin b → K)) (k : Fin c) =>
      (W ⊔ D k).mkQ (∑ t, z t k • B (.inr t) (Fin.cases 0 (uv.1 t),Fin.cases 0 (uv.2 t)))) ↔
    Function.Surjective (fun (uv : (Fin d → Fin a → K) × (Fin d → Fin b → K)) (k : Fin c) =>
      (V k).mkQ (∑ t, z t k • fun ij : Fin a × Fin b =>
        uv.1 t ij.1 * dy k (.inr t) ij.2 + dx k (.inr t) ij.1 * uv.2 t ij.2)) := by
  classical
  intro X Y g B W D dx dy V
  choose p entry surj outer ker using fun k : Fin c => corner (x (.inl k)) (y (.inl k))
  have image (k : Fin c) : W.map (p k) = V k := by
    rw [show W = Submodule.span K (Set.range g) from rfl, Submodule.map_span, ← Set.range_comp]
    apply congrArg (Submodule.span K)
    apply congrArg Set.range
    funext t ij
    rw [Function.comp_apply]
    exact (outer k (X t) (Y t) ij.1 ij.2).trans (by simp [X,Y,dx,dy])
  have denominator (k : Fin c) : (V k).comap (p k) = W ⊔ D k := by
    rw [← image, Submodule.comap_map_eq, ker k]
  let L (uv : (Fin d → Fin a → K) × (Fin d → Fin b → K)) (k : Fin c) :=
    ∑ t, z t k • B (.inr t) (Fin.cases 0 (uv.1 t),Fin.cases 0 (uv.2 t))
  have local_image (t : Fin d) (k : Fin c) (u : Fin a → K) (v : Fin b → K) :
      p k (B (.inr t) (Fin.cases 0 u,Fin.cases 0 v)) =
        fun ij : Fin a × Fin b => u ij.1*dy k (.inr t) ij.2+dx k (.inr t) ij.1*v ij.2 := by
    funext ⟨i,j⟩
    rw [entry k]
    dsimp [B,X,Y,dx,dy]
    ring
  have action (uv : (Fin d → Fin a → K) × (Fin d → Fin b → K)) (k : Fin c) :
      p k (L uv k) = ∑ t, z t k • fun ij : Fin a × Fin b =>
        uv.1 t ij.1 * dy k (.inr t) ij.2 + dx k (.inr t) ij.1 * uv.2 t ij.2 := by
    simp only [L, map_sum, map_smul, local_image]
  simpa only [action] using quotient_projection p surj (fun k => W ⊔ D k) V denominator L

end ConsecutiveChart

namespace ConsecutiveChart

/- At generic affine coordinates exactly r−1 difference products survive
in each anchor quotient. Distinct interior coordinate entries give a minor
whose specialization is the identity, simultaneously over the common field. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem generic_difference_dimension (a b c d : ℕ) (k : Fin c) (room : c+d ≤ a*b+1) :
    let P := Fin c ⊕ Fin d
    let V := P × (Fin a ⊕ Fin b)
    let R := MvPolynomial V ℂ
    let K := FractionRing R
    let q : V → K := fun i => algebraMap R K (MvPolynomial.X i)
    let g (t : P) (ij : Fin a × Fin b) :=
      (q (t,.inl ij.1)-q (.inl k,.inl ij.1))*(q (t,.inr ij.2)-q (.inl k,.inr ij.2))
    let W := Submodule.span K (Set.range g)
    Module.finrank K ((Fin a × Fin b → K) ⧸ W) = a*b+1-(c+d) := by
  classical
  intro P V R K q g W
  let anchor : P := Sum.inl k
  let J := {t : P // t ≠ anchor}
  have size : Fintype.card J=c+d-1 := by
    change Fintype.card {t : P // t≠anchor} = _
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    simp [P]
  have enough : Fintype.card J ≤ a*b := by omega
  let cells : J ↪ Fin a × Fin b :=
    (Fintype.equivFin J).toEmbedding.trans ((Fin.castLEEmb enough).trans finProdFinEquiv.symm.toEmbedding)
  let X (t : P) (i : Fin a) : R := MvPolynomial.X (t,Sum.inl i)
  let Y (t : P) (j : Fin b) : R := MvPolynomial.X (t,Sum.inr j)
  let M : Matrix J J R := fun t s =>
    (X t (cells s).1-X anchor (cells s).1)*(Y t (cells s).2-Y anchor (cells s).2)
  let val (v : V) : ℂ := if h : v.1=anchor then 0 else
    v.2.elim (fun i => if i=(cells ⟨v.1,h⟩).1 then 1 else 0)
      (fun j => if j=(cells ⟨v.1,h⟩).2 then 1 else 0)
  have vx (t : J) (i : Fin a) : MvPolynomial.eval val (X t i-X anchor i) =
      if i=(cells t).1 then (1:ℂ) else 0 := by
    simp [X,val,t.property]
  have vy (t : J) (j : Fin b) : MvPolynomial.eval val (Y t j-Y anchor j) =
      if j=(cells t).2 then (1:ℂ) else 0 := by
    simp [Y,val,t.property]
  have idmat : M.map (MvPolynomial.eval val)=1 := by
    ext t s
    change MvPolynomial.eval val ((X t (cells s).1-X anchor (cells s).1)*
      (Y t (cells s).2-Y anchor (cells s).2)) = _
    rw [map_mul,vx,vy]
    by_cases eq : t=s
    · subst s
      simp
    · have ne : (cells s).1≠(cells t).1 ∨ (cells s).2≠(cells t).2 := by
        by_contra! both
        exact eq (cells.injective (Prod.ext both.1 both.2)).symm
      rcases ne with ne | ne <;> simp [ne,eq]
  have det_ne : M.det ≠ 0 := by
    have vdet : MvPolynomial.eval val M.det=1 := by
      rw [RingHom.map_det,RingHom.mapMatrix_apply,idmat,Matrix.det_one]
    intro h
    rw [h,map_zero] at vdet
    exact zero_ne_one vdet
  let φ := algebraMap R K
  have lifted : (M.map φ).det≠0 := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact fun h => det_ne (IsFractionRing.injective R K (h.trans φ.map_zero.symm))
  let restrict : (Fin a × Fin b → K) →ₗ[K] (J → K) :=
    LinearMap.pi fun j => LinearMap.proj (R:=K) (cells j)
  have independent : LinearIndependent K (fun t : J => g t.val) := by
    apply LinearIndependent.of_comp restrict
    have eq : restrict ∘ (fun t : J => g t.val) = fun t => (M.map φ) t := by
      funext t s
      change (φ (X t (cells s).1)-φ (X anchor (cells s).1))*
        (φ (Y t (cells s).2)-φ (Y anchor (cells s).2)) = φ _
      simp only [M, map_mul, map_sub]
    rw [eq]
    exact Matrix.linearIndependent_rows_of_det_ne_zero lifted
  have at_anchor : g anchor=0 := by funext ij; simp [g,anchor]
  have span_eq : W = Submodule.span K (Set.range (fun t : J => g t.val)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      by_cases h : t=anchor
      · rw [h,at_anchor]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨t,h⟩,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      exact Submodule.subset_span ⟨t.val,rfl⟩
  have dim := W.finrank_quotient_add_finrank
  have span_dim : Module.finrank K W=Fintype.card J := span_eq ▸ finrank_span_eq_card independent
  rw [span_dim,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at dim
  have positive : 0<c+d := by have := k.isLt; omega
  omega

/- The anchored chart removes the same number of scalar rows and columns,
preserving the dimension slack in the expected-rank test. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem size_comparison (a b c r : ℕ) (hc : c ≤ r) (room : r ≤ a*b+1) :
    c*((a+1)*(b+1)-r)=c*(a*b+1-r)+c*(a+b) ∧
    r*(a+b)=(r-c)*(a+b)+c*(a+b) := by
  have ab : (a+1)*(b+1)=a*b+1+(a+b) := by ring
  have diff : (a+1)*(b+1)-r=(a*b+1-r)+(a+b) := by omega
  constructor
  · rw [diff, Nat.mul_add]
  · rw [← Nat.add_mul,Nat.sub_add_cancel hc]

end ConsecutiveChart

namespace ConsecutiveChart

/- The reduced test uses only unanchored point variations and differences
of affine coordinates. Both directions hold, including the change of bases. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem witness_iff_difference (a b c d : ℕ) :
    (∃ x : Fin (c+d) → Fin (a+1) → ℂ, ∃ y : Fin (c+d) → Fin (b+1) → ℂ,
      ∃ z : Fin (c+d) → Fin c → ℂ,
      ∀ T : Fin (a+1) → Fin (b+1) → Fin c → ℂ, ∃ u : Fin (c+d) → Fin (a+1) → ℂ,
        ∃ v : Fin (c+d) → Fin (b+1) → ℂ, ∃ w : Fin (c+d) → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) ↔
    let P := Fin c ⊕ Fin d
    ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
      let dx (k : Fin c) (t : P) (i : Fin a) := x t i-x (.inl k) i
      let dy (k : Fin c) (t : P) (j : Fin b) := y t j-y (.inl k) j
      let V (k : Fin c) := Submodule.span ℂ (Set.range (fun (t : P) (ij : Fin a × Fin b) =>
        dx k t ij.1*dy k t ij.2))
      Function.Surjective (fun (uv : (Fin d → Fin a → ℂ) × (Fin d → Fin b → ℂ)) (k : Fin c) =>
        (V k).mkQ (∑ t : Fin d, z t k • fun ij : Fin a × Fin b =>
          uv.1 t ij.1*dy k (.inr t) ij.2 + dx k (.inr t) ij.1*uv.2 t ij.2)) := by
  classical
  apply (ConsecutiveAnchor.tangent_iff_anchored_affine a b c d).trans
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  apply exists_congr
  intro z
  let X (t : Fin c ⊕ Fin d) : Fin (a+1) → ℂ := Fin.cases 1 (x t)
  let Y (t : Fin c ⊕ Fin d) : Fin (b+1) → ℂ := Fin.cases 1 (y t)
  have head : (fun l : Fin c => Pi.single l (1:ℂ)) =
      (fun l k : Fin c => if l=k then (1:ℂ) else 0) := by
    funext l k
    by_cases eq : l=k <;> simp [eq, eq_comm]
  rw [head]
  exact (ConsecutiveQuotient.anchored_tangent_iff_gauged X Y z (fun _ => one_ne_zero)
    (fun _ => one_ne_zero)).trans (affine_difference_iff x y z)

end ConsecutiveChart
end

section
namespace TensorCertifiedChart
open CriticalTensor

/- The registered H4 difference-chart predicate at an arbitrary point count. -/
def chartAt (a b r : ℕ) : Prop :=
  let c := b+2
  let d := r-c
  let P := Fin c ⊕ Fin d
  ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
    let dx (k : Fin c) (t : P) (i : Fin a) := x t i-x (.inl k) i
    let dy (k : Fin c) (t : P) (j : Fin b) := y t j-y (.inl k) j
    let V (k : Fin c) := Submodule.span ℂ (Set.range (fun (t : P) (ij : Fin a × Fin b) =>
      dx k t ij.1*dy k t ij.2))
    Function.Surjective (fun (uv : (Fin d → Fin a → ℂ) × (Fin d → Fin b → ℂ)) (k : Fin c) =>
      (V k).mkQ (∑ t : Fin d, z t k • fun ij : Fin a × Fin b =>
        uv.1 t ij.1*dy k (.inr t) ij.2 + dx k (.inr t) ij.1*uv.2 t ij.2))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem spans_iff_chart (a b r : ℕ) (hc : b+2 ≤ r) :
    Spans (a+1) (b+1) (b+2) r ↔ chartAt a b r := by
  have h := ConsecutiveChart.witness_iff_difference a b (b+2) (r-(b+2))
  change Spans (a+1) (b+1) (b+2) (b+2+(r-(b+2))) ↔ chartAt a b r at h
  rwa [show b+2+(r-(b+2))=r by omega] at h


end TensorCertifiedChart
end

section
namespace TensorCertifiedChart
open CriticalTensor

private def chartUsing (a b d : ℕ) : Prop :=
  let c := b+2
  let P := Fin c ⊕ Fin d
  ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
    let dx (k : Fin c) (t : P) (i : Fin a) := x t i-x (.inl k) i
    let dy (k : Fin c) (t : P) (j : Fin b) := y t j-y (.inl k) j
    let V (k : Fin c) := Submodule.span ℂ (Set.range (fun (t : P) (ij : Fin a × Fin b) =>
      dx k t ij.1*dy k t ij.2))
    Function.Surjective (fun (uv : (Fin d → Fin a → ℂ) × (Fin d → Fin b → ℂ)) (k : Fin c) =>
      (V k).mkQ (∑ t : Fin d, z t k • fun ij : Fin a × Fin b =>
        uv.1 t ij.1*dy k (.inr t) ij.2 + dx k (.inr t) ij.1*uv.2 t ij.2))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem too_few_anchors (a b : ℕ) (region : b+2 < a*b) :
    ¬ Spans (a+1) (b+1) (b+2) (b+2) := by
  intro sp
  have bound := TensorSixGrowth.necessary (a:=a) (b:=b) sp
  rw [Nat.mul_comm (b+2) (a+b+(b+2))] at bound
  have cap := (mul_le_mul_iff_left₀ (by omega : 0<b+2)).mp bound
  nlinarith

/- Below the anchor count natural subtraction in the registered chart is
truncated. In H4's region the chart at that boundary is already impossible,
so the equivalence with the original tangent test holds at every point count. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem chart_iff_spans_all (a b r : ℕ) (region : b+2 < a*b) :
    chartAt a b r ↔ Spans (a+1) (b+1) (b+2) r := by
  by_cases enough : b+2 ≤ r
  · exact (spans_iff_chart a b r enough).symm
  have small : r ≤ b+2 := by omega
  have collapse : chartAt a b r = chartAt a b (b+2) := by
    change chartUsing a b (r-(b+2)) = chartUsing a b ((b+2)-(b+2))
    rw [Nat.sub_eq_zero_of_le small, Nat.sub_self]
  have impossible := too_few_anchors a b region
  constructor
  · intro h
    rw [collapse] at h
    exact (impossible ((spans_iff_chart a b (b+2) le_rfl).mpr h)).elim
  · intro h
    exact (impossible (TensorSixGrowth.spans_mono small h)).elim


end TensorCertifiedChart
end

section
namespace TensorFixedSlice


def expected (n m : ℕ) : ℕ := n*m*(m+1) ⌈/⌉ (2*m+n-1)


end TensorFixedSlice
end

section
namespace TensorFixedSlice
open CriticalTensor

/- Extend the eventual affine count backwards along each parity class. -/
def baseline (a m : ℕ) : ℕ :=
  ((a+3)*(2*m-a)+(if a*(a+2)*(a+3)=0 then 0 else 1)) ⌈/⌉ 4

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem baseline_le (a m : ℕ) (hm : a ≤ m) : baseline a m ≤ expected (a+3) m := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hm
  let D := 3*a+2*v+2
  let N := (a+3)*(a+v)*(a+v+1)
  let L := (a+3)*(a+2*v)
  let E := a*(a+2)*(a+3)
  let q := N ⌈/⌉ D
  have hd : 0<D := by dsimp [D]; omega
  have cap : N ≤ D*q := (ceilDiv_le_iff_le_mul hd).mp (le_refl q)
  have factor : 4*N=D*L+E := by dsimp [N,D,L,E]; ring
  have bound : D*L+E ≤ D*(4*q) := calc
    D*L+E = 4*N := factor.symm
    _ ≤ 4*(D*q) := Nat.mul_le_mul_left 4 cap
    _ = D*(4*q) := by ring
  unfold baseline expected
  rw [show 2*(a+v)-a=a+2*v by omega,show 2*(a+v)+(a+3)-1=D by dsimp [D]; omega]
  change (L+(if E=0 then 0 else 1)) ⌈/⌉ 4 ≤ q
  apply (ceilDiv_le_iff_le_mul (by decide : 0<4)).mpr
  by_cases h : E=0
  · simpa [h,hd] using bound
  · simp only [if_neg h]
    by_contra! small
    have inv := Nat.mul_le_mul_left D (show 4*q ≤ L by omega)
    omega


end TensorFixedSlice
end

section
/-! Two small border certificates per slice count suffice for every regular
propagation and every arithmetic anchor. Only the full tangent seeds remain
format-specific. -/
namespace TensorUniformThinBorders
open CriticalTensor TensorFixedSlice TensorBorderPropagation

def Thin (a b : ℕ) := RectBorder (a+3) b (b+1) 2 (baseline a b) (a+3)
def Pair (a b : ℕ) := Thin a b ∧ Thin a (b+1)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem linear_growth {a b : ℕ} (hb : a ≤ 2*b) (t : ℕ) :
    baseline a (b+2*t)=baseline a b+(a+3)*t := by
  unfold baseline
  rw [show 2*(b+2*t)-a=2*b-a+4*t by omega,Nat.mul_add,
    show (a+3)*(4*t)=4*((a+3)*t) by ring]
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem thin_next {a b : ℕ} (hb : a ≤ 2*b) (h : Thin a b) (t : ℕ) : Thin a (b+2*t) := by
  have next := border_steps h (cross_width_two (a+3) (by omega)) t
  unfold Thin
  rw [linear_growth hb,show b+2*t+1=b+1+2*t by omega]
  exact next

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem all_borders {a b : ℕ} (hb : a ≤ 2*b) (pair : Pair a b) {m : ℕ} (hm : b ≤ m) : Thin a m := by
  by_cases par : m%2=b%2
  · obtain ⟨t,rfl⟩ : ∃ t, m=b+2*t := ⟨(m-b)/2,by omega⟩
    exact thin_next hb pair.1 t
  · obtain ⟨t,rfl⟩ : ∃ t, m=b+1+2*t := ⟨(m-b-1)/2,by omega⟩
    exact thin_next (by omega) pair.2 t

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem at_expected {a b m : ℕ} (hb : a ≤ 2*b) (pair : Pair a b) (hm : b ≤ m) (ha : a ≤ m) :
    RectBorder (a+3) m (m+1) 2 (expected (a+3) m) (a+3) :=
  border_mono (baseline_le a m ha) (all_borders hb pair hm)

/- The thin threshold is sufficient even at a point count below the
dimension count, when a spanning assumption is supplied separately. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem propagate {a b m r : ℕ} (hb : a ≤ 2*b) (pair : Pair a b) (hm : b ≤ m)
    (hr : baseline a m ≤ r) (sp : Spans (a+3) m (m+1) r) :
    Spans (a+3) (m+2) (m+2+1) (r+(a+3)) := by
  simpa only [Nat.mul_one,show m+1+2=m+2+1 by omega] using
    grow_rect (a+3) m (m+1) 2 r (a+3) 1 sp (border_mono hr (all_borders hb pair hm))
      (cross_width_two (a+3) (by omega))

end TensorUniformThinBorders
end

section
namespace TensorUniformThinBorders
open CriticalTensor TensorFixedSlice TensorCertifiedChart

/- For a fixed slice count, two thin matrices prove the chart propagation
step at every eligible middle dimension. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem chart_step_of_pair {a b m r : ℕ} (ha : 1 ≤ a) (hb : a ≤ 2*b) (pair : Pair a b)
    (hm : a+3 ≤ m) (lo : b ≤ m) (hr : baseline a m ≤ r)
    (chart : chartAt (a+2) (m-1) r) :
    chartAt (a+2) (m+1) (r+(a+3)) := by
  have geo : m-1+2 < (a+2)*(m-1) := by
    have lhs := Nat.mul_le_mul_right (m-1) (show 3 ≤ a+2 by omega)
    omega
  have geo' : m+1+2 < (a+2)*(m+1) := by
    have lhs := Nat.mul_le_mul_right (m+1) (show 3 ≤ a+2 by omega)
    omega
  have sp := (chart_iff_spans_all (a+2) (m-1) r geo).mp chart
  rw [show m-1+1=m by omega,show m-1+2=m+1 by omega] at sp
  have next := propagate hb pair lo hr sp
  apply (chart_iff_spans_all (a+2) (m+1) (r+(a+3)) geo').mpr
  exact next

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem regular_chart_growth {a b m : ℕ} (ha : 1 ≤ a) (hb : a ≤ 2*b) (pair : Pair a b)
    (hm : a+3 ≤ m) (lo : b ≤ m)
    (jump : expected (a+3) (m+2)=expected (a+3) m+(a+3)) :
    chartAt (a+2) (m-1) (expected (a+3) m) →
      chartAt (a+2) (m+1) (expected (a+3) (m+2)) := by
  rw [jump]
  exact chart_step_of_pair ha hb pair hm lo (baseline_le a m (by omega))

end TensorUniformThinBorders
end

section
/-! H2 and its chart wording are copied from the accepted fixed-slice
reduction #34270. The chart equivalence is by mattdorman. -/
namespace TensorThinTarget
open TensorFixedSlice TensorCertifiedChart TensorUniformThinBorders

def H2 : Prop :=
  let rank (n m : ℕ) := n*m*(m+1) ⌈/⌉ (2*m+n-1)
  let Q (n m : ℕ) : Prop :=
    let a := n-1
    let b := m-1
    let c := m+1
    let d := rank n m-c
    let P := Fin c ⊕ Fin d
    ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
      let dx (k : Fin c) (t : P) (i : Fin a) := x t i-x (.inl k) i
      let dy (k : Fin c) (t : P) (j : Fin b) := y t j-y (.inl k) j
      let V (k : Fin c) := Submodule.span ℂ (Set.range (fun (t : P) (ij : Fin a × Fin b) =>
        dx k t ij.1*dy k t ij.2))
      Function.Surjective (fun (uv : (Fin d → Fin a → ℂ) × (Fin d → Fin b → ℂ)) (k : Fin c) =>
        (V k).mkQ (∑ t : Fin d, z t k • fun ij : Fin a × Fin b =>
          uv.1 t ij.1*dy k (.inr t) ij.2 + dx k (.inr t) ij.1*uv.2 t ij.2))
  ∀ n m : ℕ, 7 ≤ n → n ≤ m → rank n (m+2)=rank n m+n → Q n m → Q n (m+2)

def registeredChart (n m : ℕ) : Prop :=
  let rank (n m : ℕ) := expected n m
    let a := n-1
    let b := m-1
    let c := m+1
    let d := rank n m-c
    let P := Fin c ⊕ Fin d
    ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
      let dx (k : Fin c) (t : P) (i : Fin a) := x t i-x (.inl k) i
      let dy (k : Fin c) (t : P) (j : Fin b) := y t j-y (.inl k) j
      let V (k : Fin c) := Submodule.span ℂ (Set.range (fun (t : P) (ij : Fin a × Fin b) =>
        dx k t ij.1*dy k t ij.2))
      Function.Surjective (fun (uv : (Fin d → Fin a → ℂ) × (Fin d → Fin b → ℂ)) (k : Fin c) =>
        (V k).mkQ (∑ t : Fin d, z t k • fun ij : Fin a × Fin b =>
          uv.1 t ij.1*dy k (.inr t) ij.2 + dx k (.inr t) ij.1*uv.2 t ij.2))


set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem identifies_chart (n m : ℕ) (hm : 0<m) :
    registeredChart n m ↔ chartAt (n-1) (m-1) (expected n m) := by
  obtain ⟨b,rfl⟩ : ∃ b, m=b+1 := ⟨m-1,by omega⟩
  rfl

/- Two borders at each fixed slice count discharge the whole second
hypothesis, including every middle dimension. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem h2_of_pairs (pairs : ∀ n, 7 ≤ n → ∃ b, b ≤ n ∧ n-3 ≤ 2*b ∧ Pair (n-3) b) : H2 := by
  intro n m hn hm jump chart
  change expected n (m+2)=expected n m+n at jump
  change registeredChart n m at chart
  change registeredChart n (m+2)
  obtain ⟨b,lo,hb,pair⟩ := pairs n hn
  have eq : n-3+3=n := by omega
  have step := regular_chart_growth (a:=n-3) (m:=m) (by omega) hb pair (by omega)
    (by omega) (by simpa only [eq] using jump)
  rw [eq,show n-3+2=n-1 by omega] at step
  apply (identifies_chart n (m+2) (by omega)).mpr
  rw [show m+2-1=m+1 by omega]
  exact step ((identifies_chart n m (by omega)).mp chart)

end TensorThinTarget
end

section
/-! A local group of slices owns one distinguished new tangent point per
slice. The U coefficients of all other points stay independently available
in each slice. Only the four coefficients of each old point are shared. -/
namespace TensorSliceBlock

structure Point (B C : Type) where
  Y : Fin 2 → ℂ
  y : B → ℂ
  Z : Fin 2 → ℂ
  z : C → ℂ

structure Old (A B C : Type) where
  x : A → ℂ
  y : B → ℂ
  z : C → ℂ

def Hits {A I B C O : Type} [Fintype I] [Fintype O] (own : A → I)
    (P : I → Point B C) (D : O → Old A B C) : Prop :=
  ∀ (K : A → Fin 2 → Fin 2 → ℂ) (L : A → Fin 2 → C → ℂ) (R : A → B → Fin 2 → ℂ),
    ∃ (U : A → I → ℂ) (V W : A → Fin 2 → ℂ) (v : A → B → ℂ) (w : A → C → ℂ)
      (S T : O → Fin 2 → ℂ),
      (∀ i j k, K i j k = (∑ t, U i t*((P t).Y j*(P t).Z k)) +
        V i j*(P (own i)).Z k + (P (own i)).Y j*W i k) ∧
      (∀ i j k, L i j k = (∑ t, U i t*((P t).Y j*(P t).z k)) +
        V i j*(P (own i)).z k + (P (own i)).Y j*w i k +
        ∑ s, (D s).x i*(S s j*(D s).z k)) ∧
      (∀ i j k, R i j k = (∑ t, U i t*((P t).y j*(P t).Z k)) +
        v i j*(P (own i)).Z k + (P (own i)).y j*W i k +
        ∑ s, (D s).x i*((D s).y j*T s k))

def Feasible {A I : Type} (B C O : Type) [Fintype I] [Fintype O] (own : A → I) : Prop :=
  ∃ (P : I → Point B C) (D : O → Old A B C),
    (∀ i, (P (own i)).Y 0 ≠ 0 ∧ (P (own i)).Z 0 ≠ 0) ∧ Hits own P D

private def expand {B C : Type} (P : Point B C) : Point (Option B) (Option C) :=
  ⟨P.Y, Option.elim' 0 P.y, P.Z, Option.elim' 0 P.z⟩

private def expandOld {A B C : Type} (D : Old A B C) : Old A (Option B) (Option C) :=
  ⟨D.x,Option.elim' 0 D.y,Option.elim' 0 D.z⟩

private def extra (B C : Type) (t : Bool) : Point (Option B) (Option C) :=
  if t then ⟨(fun j => if j=1 then 1 else 0),0,0,(fun k => if k.isNone then 1 else 0)⟩
  else ⟨0,(fun j => if j.isNone then 1 else 0),(fun k => if k=1 then 1 else 0),0⟩

/- Adding one index on each long axis costs two foreign U coefficients per
slice, independently of the number of slices and old points in this group. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem grow {A I B C O : Type} [Fintype I] [Fintype O] (own : A → I)
    (cert : Feasible B C O own) :
    Feasible (Option B) (Option C) O (fun i => Sum.inl (β:=Bool) (own i)) := by
  obtain ⟨P,D,hp,hit⟩ := cert
  let P' : I ⊕ Bool → Point (Option B) (Option C) := Sum.elim (fun t => expand (P t)) (extra B C)
  refine ⟨P',fun t => expandOld (D t),hp,?_⟩
  intro K L R
  obtain ⟨U,V,W,v,w,S,T,hK,hL,hR⟩ := hit K (fun i j k => L i j (some k)) (fun i j k => R i (some j) k)
  let vf (i : A) := R i none 0 / (P (own i)).Z 0
  let wf (i : A) := L i 0 none / (P (own i)).Y 0
  let uf (i : A) (t : Bool) := if t then L i 1 none-(P (own i)).Y 1*wf i
    else R i none 1-vf i*(P (own i)).Z 1
  refine ⟨fun i => Sum.elim (U i) (uf i),V,W,fun i => Option.elim' (vf i) (v i),
    fun i => Option.elim' (wf i) (w i),S,T,?_,?_,?_⟩
  · intro i j k
    simpa [P',expand,extra,Fintype.sum_sum_type] using hK i j k
  · intro i j k
    cases k with
    | some k => simpa [P',expand,extra,expandOld,Fintype.sum_sum_type] using hL i j k
    | none =>
      fin_cases j
      · simp [P',expand,extra,expandOld,Fintype.sum_sum_type,wf]
        field_simp [(hp i).1]
      · simp [P',expand,extra,expandOld,Fintype.sum_sum_type,uf]
  · intro i j k
    cases j with
    | some j => simpa [P',expand,extra,expandOld,Fintype.sum_sum_type] using hR i j k
    | none =>
      fin_cases k
      · simp [P',expand,extra,expandOld,Fintype.sum_sum_type,vf,(hp i).2]
      · simp [P',expand,extra,expandOld,Fintype.sum_sum_type,uf]
end TensorSliceBlock
end

section
namespace TensorSliceBlock
open Matrix MvPolynomial

abbrev Sector (B C : Type) := (Fin 2 × Fin 2) ⊕ (Fin 2 × C) ⊕ (B × Fin 2)
abbrev Coord (B C : Type) := Fin 2 ⊕ B ⊕ Fin 2 ⊕ C
abbrev LocalCol (I B C : Type) := I ⊕ Fin 2 ⊕ Fin 2 ⊕ B ⊕ C
abbrev Col (A I B C O : Type) := (A × LocalCol I B C) ⊕ (O × (Fin 2 ⊕ Fin 2))

variable {A I B C O : Type}

def coords (P : I → Point B C) : I × Coord B C → ℂ :=
  fun ⟨i,j⟩ => j.elim (P i).Y (Sum.elim (P i).y (Sum.elim (P i).Z (P i).z))

def points (z : I × Coord B C → ℂ) : I → Point B C :=
  fun i => ⟨fun j => z (i,.inl j),fun j => z (i,.inr (.inl j)),
    fun k => z (i,.inr (.inr (.inl k))),fun k => z (i,.inr (.inr (.inr k)))⟩

def pack {K : Type} (U : A → I → K) (V W : A → Fin 2 → K) (v : A → B → K)
    (w : A → C → K) (S T : O → Fin 2 → K) : Col A I B C O → K :=
  Sum.elim (fun ⟨i,j⟩ => j.elim (U i) (Sum.elim (V i) (Sum.elim (W i) (Sum.elim (v i) (w i)))))
    (fun ⟨o,j⟩ => j.elim (S o) (T o))

noncomputable def mat [Fintype I] [Fintype O] {K : Type} [CommSemiring K]
    (f : ℂ →+* K) (z : I × Coord B C → K) (own : A → I) (D : O → Old A B C) :
    Matrix (A × Sector B C) (Col A I B C O) K := by
  classical
  let Y := fun (t : I) (j : Fin 2) => z (t,.inl j)
  let y := fun (t : I) (j : B) => z (t,.inr (.inl j))
  let Z := fun (t : I) (k : Fin 2) => z (t,.inr (.inr (.inl k)))
  let c := fun (t : I) (k : C) => z (t,.inr (.inr (.inr k)))
  exact fun ⟨i,row⟩ => match row with
    | .inl (j,k) =>
      (∑ t, Pi.single (.inl (i,.inl t)) (Y t j*Z t k)) +
      Pi.single (.inl (i,.inr (.inl j))) (Z (own i) k) +
      Pi.single (.inl (i,.inr (.inr (.inl k)))) (Y (own i) j)
    | .inr (.inl (j,k)) =>
      (∑ t, Pi.single (.inl (i,.inl t)) (Y t j*c t k)) +
      Pi.single (.inl (i,.inr (.inl j))) (c (own i) k) +
      Pi.single (.inl (i,.inr (.inr (.inr (.inr k))))) (Y (own i) j) +
      ∑ s, Pi.single (.inr (s,.inl j)) (f ((D s).x i*(D s).z k))
    | .inr (.inr (j,k)) =>
      (∑ t, Pi.single (.inl (i,.inl t)) (y t j*Z t k)) +
      Pi.single (.inl (i,.inr (.inr (.inr (.inl j))))) (Z (own i) k) +
      Pi.single (.inl (i,.inr (.inr (.inl k)))) (y (own i) j) +
      ∑ s, Pi.single (.inr (s,.inr k)) (f ((D s).x i*(D s).y j))

variable [Fintype A] [Fintype I] [Fintype B] [Fintype C] [Fintype O]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem eval_single {J V : Type} [DecidableEq J] (z : V → ℂ) (j k : J) (a : MvPolynomial V ℂ) :
    eval z ((Pi.single j a : J → MvPolynomial V ℂ) k) = (Pi.single j (eval z a) : J → ℂ) k := by
  by_cases h : k=j
  · subst k; simp
  · simp [Pi.single_eq_of_ne h]

omit [Fintype A] [Fintype B] [Fintype C] in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem specialized (own : A → I) (D : O → Old A B C) (z : I × Coord B C → ℂ) :
    (mat MvPolynomial.C X own D).map (eval z) = mat (RingHom.id ℂ) z own D := by
  classical
  apply Matrix.ext
  rintro ⟨i,row⟩ col
  change eval z (mat MvPolynomial.C X own D (i,row) col) = _
  rcases row with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;>
    simp only [mat,Pi.add_apply,Finset.sum_apply,map_sum,map_add,eval_single,
      map_mul,eval_X,eval_C,RingHom.id_apply]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem hits_iff (own : A → I) (D : O → Old A B C) (P : I → Point B C) :
    Hits own P D ↔ Function.Surjective (mat (RingHom.id ℂ) (coords P) own D).mulVec := by
  classical
  constructor
  · intro hit h
    obtain ⟨U,V,W,v,w,S,T,h₁,h₂,h₃⟩ := hit (fun i j k => h (i,.inl (j,k)))
      (fun i j k => h (i,.inr (.inl (j,k)))) (fun i j k => h (i,.inr (.inr (j,k))))
    refine ⟨pack U V W v w S T,funext fun ⟨i,row⟩ => ?_⟩
    rcases row with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩
    all_goals simp only [Matrix.mulVec,mat,add_dotProduct,sum_dotProduct,single_dotProduct,
      pack,coords,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply]
    · simpa only [mul_comm,mul_left_comm,mul_assoc] using (h₁ i j k).symm
    · simpa only [mul_comm,mul_left_comm,mul_assoc] using (h₂ i j k).symm
    · simpa only [mul_comm,mul_left_comm,mul_assoc] using (h₃ i j k).symm
  · intro onto K L R
    let target (x : A × Sector B C) : ℂ := match x with
      | (i,.inl (j,k)) => K i j k
      | (i,.inr (.inl (j,k))) => L i j k
      | (i,.inr (.inr (j,k))) => R i j k
    obtain ⟨f,hf⟩ := onto target
    refine ⟨fun i t => f (.inl (i,.inl t)),fun i j => f (.inl (i,.inr (.inl j))),
      fun i k => f (.inl (i,.inr (.inr (.inl k)))),fun i j => f (.inl (i,.inr (.inr (.inr (.inl j))))),
      fun i k => f (.inl (i,.inr (.inr (.inr (.inr k))))),fun s j => f (.inr (s,.inl j)),
      fun s k => f (.inr (s,.inr k)),?_,?_,?_⟩
    all_goals intro i j k
    · have := congrFun hf (i,.inl (j,k))
      simpa only [target,Matrix.mulVec,mat,coords,add_dotProduct,sum_dotProduct,single_dotProduct,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply,
        mul_comm,mul_left_comm,mul_assoc] using this.symm
    · have := congrFun hf (i,.inr (.inl (j,k)))
      simpa only [target,Matrix.mulVec,mat,coords,add_dotProduct,sum_dotProduct,single_dotProduct,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply,
        mul_comm,mul_left_comm,mul_assoc] using this.symm
    · have := congrFun hf (i,.inr (.inr (j,k)))
      simpa only [target,Matrix.mulVec,mat,coords,add_dotProduct,sum_dotProduct,single_dotProduct,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply,
        mul_comm,mul_left_comm,mul_assoc] using this.symm

end TensorSliceBlock
end

section
namespace TensorSliceBlock
open Matrix MvPolynomial CriticalTensor.RectGrowth

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem coords_points {I B C : Type} (z : I × Coord B C → ℂ) : coords (points z) = z := by
  funext ⟨t,j⟩
  rcases j with j|j|j|j <;> rfl

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem open_hits {A I B C O : Type} [Fintype A] [Fintype I] [Fintype B] [Fintype C]
    [Fintype O] (own : A → I) (P : I → Point B C) (D : O → Old A B C) (hit : Hits own P D) :
    ∃ q : MvPolynomial (I × Coord B C) ℂ, q≠0 ∧
      ∀ z, eval z q≠0 → Hits own (points z) D := by
  classical
  have onto := (hits_iff own D P).mp hit
  rw [← specialized own D (coords P)] at onto
  obtain ⟨q,nq,hq⟩ := surjectivity_polynomial (mat MvPolynomial.C X own D) (coords P) onto
  refine ⟨q,nq,fun z hz => (hits_iff own D (points z)).mpr ?_⟩
  rw [coords_points,← specialized]
  exact hq z hz

/- Independent local groups can share their new points. Their old points
are kept on their own slices. Polynomial nonvanishing produces one common
specialization of the new coordinates. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem join {A E I B C O F : Type} [Fintype A] [Fintype E] [Fintype I]
    [Fintype B] [Fintype C] [Fintype O] [Fintype F] (u : A → I) (v : E → I)
    (one : Feasible B C O u) (two : Feasible B C F v) :
    Feasible B C (O ⊕ F) (Sum.elim u v) := by
  classical
  obtain ⟨p,d,_,h⟩ := one
  obtain ⟨q,e,_,k⟩ := two
  obtain ⟨a,na,ha⟩ := open_hits u p d h
  obtain ⟨b,nb,hb⟩ := open_hits v q e k
  let guard : MvPolynomial (I × Coord B C) ℂ :=
    ∏ i : I, X (i,Sum.inl (0 : Fin 2)) * X (i,Sum.inr (Sum.inr (Sum.inl (0 : Fin 2))))
  have ng : guard ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  obtain ⟨z,g,ab⟩ := avoid_two ng (mul_ne_zero na nb)
  rw [map_mul] at ab
  have left := ha z (left_ne_zero_of_mul ab)
  have right := hb z (right_ne_zero_of_mul ab)
  have safe (i : I) : (points z i).Y 0 ≠ 0 ∧ (points z i).Z 0 ≠ 0 := by
    change eval z (∏ i : I, _) ≠ 0 at g
    rw [map_prod] at g
    have t := Finset.prod_ne_zero_iff.mp g i (Finset.mem_univ i)
    have non : z (i,.inl (0 : Fin 2)) * z (i,.inr (.inr (.inl (0 : Fin 2)))) ≠ 0 := by
      simpa only [map_mul,eval_X] using t
    exact mul_ne_zero_iff.mp non
  let d' : O ⊕ F → Old (A ⊕ E) B C := Sum.elim
    (fun s => ⟨Sum.elim (d s).x (fun _ => 0),(d s).y,(d s).z⟩)
    (fun s => ⟨Sum.elim (fun _ => 0) (e s).x,(e s).y,(e s).z⟩)
  refine ⟨points z,d',fun i => safe _,?_⟩
  intro K L R
  obtain ⟨U,V,W,v₁,w₁,S,T,h₁,h₂,h₃⟩ := left (fun i => K (.inl i)) (fun i => L (.inl i)) (fun i => R (.inl i))
  obtain ⟨U',V',W',v₂,w₂,S',T',k₁,k₂,k₃⟩ := right (fun i => K (.inr i)) (fun i => L (.inr i)) (fun i => R (.inr i))
  refine ⟨Sum.elim U U',Sum.elim V V',Sum.elim W W',Sum.elim v₁ v₂,Sum.elim w₁ w₂,
    Sum.elim S S',Sum.elim T T',?_,?_,?_⟩
  · rintro (i|i) j k
    · exact h₁ i j k
    · exact k₁ i j k
  · rintro (i|i) j k
    · simpa [d',Fintype.sum_sum_type] using h₂ i j k
    · simpa [d',Fintype.sum_sum_type] using k₂ i j k
  · rintro (i|i) j k
    · simpa [d',Fintype.sum_sum_type] using h₃ i j k
    · simpa [d',Fintype.sum_sum_type] using k₃ i j k
end TensorSliceBlock
end

section
/-! Certify a right-inverse product over a prime field using one exact integer
identity per output row. Bounds on the digits ensure that comparison of
packed integer words certifies every coefficient of the inverse identity. -/

namespace TensorRadix
open Finset Matrix Function
open scoped BigOperators

def pack (B : ℕ) {n : ℕ} (v : Fin n → ℕ) : ℕ := ∑ i, v i * B^(i:ℕ)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem pack_succ (B : ℕ) {n : ℕ} (v : Fin (n+1) → ℕ) :
    pack B v = v 0 + B*pack B (fun i => v i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem pack_inj {B n : ℕ} (hB : 0 < B) {v w : Fin n → ℕ}
    (hv : ∀ i, v i < B) (hw : ∀ i, w i < B) (h : pack B v=pack B w) : v=w := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [pack_succ,pack_succ] at h
    have h0 := congrArg (· % B) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hv 0),Nat.mod_eq_of_lt (hw 0)] at h0
    have rest : pack B (fun i => v i.succ) = pack B (fun i => w i.succ) := by
      apply Nat.eq_of_mul_eq_mul_left hB
      omega
    have tails := ih (fun i => hv i.succ) (fun i => hw i.succ) rest
    funext i
    exact Fin.cases h0 (fun j => congrFun tails j) i

/- The word has at most n digits, each strictly less than L, in base B. -/
def smallDigits (B L : ℕ) : (n w : ℕ) → Bool
  | 0,w => w==0
  | n+1,w => decide (w % B < L) && smallDigits B L n (w / B)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem unpack_of_check (B L n w : ℕ) (h : smallDigits B L n w = true) :
    ∃ v : Fin n → ℕ, (∀ i, v i < L) ∧ pack B v = w := by
  induction n generalizing w with
  | zero =>
    have hw : w=0 := by simpa [smallDigits] using h
    exact ⟨Fin.elim0,(fun i => i.elim0),by simp [pack,hw]⟩
  | succ n ih =>
    simp only [smallDigits, Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨v,hv,eq⟩ := ih _ h.2
    refine ⟨Fin.cons (w%B) v,Fin.forall_fin_succ.mpr ⟨h.1,hv⟩,?_⟩
    rw [pack_succ]
    simpa [eq] using Nat.mod_add_div w B

/- The exact packed product and the digit bounds exhibit a modular right inverse. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem packed_right_inverse {J : Type*} [Fintype J] (p B n : ℕ) (hB : 0<B)
    (L Q : ℕ) (A : Matrix (Fin n) J ℕ) (words : J → ℕ) (quotients : Fin n → ℕ)
    (digits : ∀ j, smallDigits B L n (words j) = true)
    (qd : ∀ i, smallDigits B Q n (quotients i) = true)
    (bounds : ∀ i, (∑ j, A i j)*L < B) (rq : p*Q+1 < B)
    (cert : ∀ i, ∑ j, A i j*words j = B^(i:ℕ) + p*quotients i) :
    ∃ V : Matrix J (Fin n) (ZMod p), A.map (Nat.castRingHom (ZMod p)) * V = 1 := by
  classical
  choose D hD wd using fun j => unpack_of_check B L n (words j) (digits j)
  choose Z hZ qz using fun i => unpack_of_check B Q n (quotients i) (qd i)
  refine ⟨fun j k => (D j k : ZMod p),?_⟩
  ext i k
  let left (q : Fin n) := ∑ j, A i j*D j q
  let right (q : Fin n) := (if i=q then 1 else 0) + p*Z i q
  have hl (q : Fin n) : left q < B := by
    apply lt_of_le_of_lt _ (bounds i)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hD j q).le
  have hr (q : Fin n) : right q < B := by
    dsimp [right]
    have hz := Nat.mul_le_mul_left p (hZ i q).le
    split <;> omega
  have leq : pack B left = ∑ j, A i j*words j := by
    simp only [pack,left,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← wd j,pack,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have req : pack B right = B^(i:ℕ) + p*quotients i := by
    rw [← qz i]
    simp [pack,right,add_mul,ite_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have same := congrFun (pack_inj hB hl hr (leq.trans ((cert i).trans req.symm))) k
  change (∑ j, A i j*D j k) = (if i=k then 1 else 0)+p*Z i k at same
  have modp := congrArg (fun x : ℕ => (x:ZMod p)) same
  change (∑ j, (A i j : ZMod p)*(D j k : ZMod p)) = if i=k then 1 else 0
  simpa [Matrix.map_apply, apply_ite] using modp

end TensorRadix
end

section
namespace TensorRadix
open Matrix Function

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem complex_of_modular_inverse {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (p : ℕ) [Fact p.Prime] (A : Matrix I J ℕ)
    (h : ∃ V : Matrix J I (ZMod p), A.map (Nat.castRingHom (ZMod p)) * V = 1) :
    Surjective (A.map (Nat.castRingHom ℂ)).mulVec := by
  classical
  obtain ⟨V,hV⟩ := h
  let AZ := A.map (Nat.castRingHom ℤ)
  let W : Matrix J I ℤ := fun j i => (V j i).val
  let D := AZ*W
  have hw : W.map (Int.castRingHom (ZMod p)) = V := by
    ext j i
    change (((V j i).val : ℤ) : ZMod p) = V j i
    simp
  have hd : (Int.castRingHom (ZMod p)).mapMatrix D = 1 := by
    change (AZ*W).map (Int.castRingHom (ZMod p)) = 1
    rw [Matrix.map_mul,hw]
    simpa [AZ, Matrix.map_map, Function.comp_def] using hV
  have zdet : D.det ≠ 0 := by
    intro zero
    have := (Int.castRingHom (ZMod p)).map_det D
    rw [hd,Matrix.det_one,zero,map_zero] at this
    exact zero_ne_one this
  have cc : ((Int.castRingHom ℂ).mapMatrix D).det ≠ 0 := by
    rw [← RingHom.map_det]
    change (D.det : ℂ) ≠ 0
    exact_mod_cast zdet
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr cc))
  intro target
  obtain ⟨q,hq⟩ := onto target
  refine ⟨(W.map (Int.castRingHom ℂ)).mulVec q,?_⟩
  rw [Matrix.mulVec_mulVec]
  change ((AZ*W).map (Int.castRingHom ℂ)).mulVec q = target at hq
  rw [Matrix.map_mul] at hq
  simpa [AZ,Matrix.map_map,Function.comp_def] using hq

end TensorRadix
end

section
namespace TensorRectangularBorder
open Function Matrix
open scoped BigOperators

def sparseDot {J R : Type*} [Semiring R] (s : List (J × ℕ)) (v : J → R) : R :=
  (s.map fun q => (q.2:R)*v q.1).sum

def coeff {J : Type*} [DecidableEq J] (s : List (J × ℕ)) (j : J) : ℕ :=
  (s.map fun q => if q.1=j then q.2 else 0).sum

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem sparse_eq {J R : Type*} [Fintype J] [DecidableEq J] [Semiring R]
    (s : List (J × ℕ)) (v : J → R) :
    (∑ j, (coeff s j : R)*v j) = sparseDot s v := by
  induction s with
  | nil => simp [coeff,sparseDot]
  | cons q s ih =>
    simp only [coeff,List.map_cons,List.sum_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    change _+(∑ j, (coeff s j:R)*v j) = _
    rw [ih]
    simp [sparseDot,apply_ite,ite_mul]

def decode (m n s : ℕ) : ℕ × ℕ × ℕ :=
  let width := 2*m+2*n+4
  let rem := s%width
  if rem<2*(n+2) then (s/width,rem/(n+2),rem%(n+2))
  else (s/width,2+(rem-2*(n+2))/2,(rem-2*(n+2))%2)

def encode (m n i j k : ℕ) := i*(2*m+2*n+4) +
  if j<2 then j*(n+2)+k else 2*(n+2)+(j-2)*2+k


end TensorRectangularBorder
end

section
namespace TensorRectangularBorder
open Matrix Function
open scoped BigOperators

def tag {m : ℕ} : Fin 2 ⊕ Fin m → ℕ
  | .inl j => j.val
  | .inr j => 2+j.val

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem tag_eq {m : ℕ} (j : Fin 2 ⊕ Fin m) :
    tag j = (finSumFinEquiv j : Fin (2+m)).val := by
  cases j <;> rfl

def untag (m j : ℕ) : Fin 2 ⊕ Fin m :=
  finSumFinEquiv.symm ⟨j%(2+m), Nat.mod_lt _ (by omega)⟩

@[simp] theorem untag_tag {m : ℕ} (j : Fin 2 ⊕ Fin m) : untag m (tag j) = j := by
  unfold untag
  rw [tag_eq]
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt (finSumFinEquiv j).isLt)


end TensorRectangularBorder
end

namespace TensorRectangularBorder
theorem dot_append {J R : Type*} [Semiring R] (u v : List (J × ℕ)) (f : J → R) :
    sparseDot (u++v) f = sparseDot u f + sparseDot v f := by simp [sparseDot,List.sum_append]


end TensorRectangularBorder

section
namespace TensorSliceBlock.Numeric
open TensorRectangularBorder Function Matrix

structure Data where
  Y : ℕ → ℕ → ℕ
  Z : ℕ → ℕ → ℕ
  x : ℕ → ℕ → ℕ
  y : ℕ → ℕ → ℕ
  z : ℕ → ℕ → ℕ

def width (n b : ℕ) := n+(b+2)+(b+3)
def columns (n p b r : ℕ) := p*width n b+4*r
def rows (p b : ℕ) := p*(2*b+2*(b+1)+4)
def col (n p b r i : ℕ) (hp : 0<p) : Fin (columns n p b r) :=
  ⟨i % columns n p b r,Nat.mod_lt _ (by unfold columns width; positivity)⟩
def oldOff (n p b t : ℕ) := p*width n b+4*t

def localTerms (D : Data) (n p b r i j k : ℕ) (hp : 0<p) :
    List (Fin (columns n p b r) × ℕ) :=
  let ix := col n p b r
  let off := i*width n b
  let u := List.ofFn fun t : Fin n => (ix (off+t.val) hp, D.Y t j*D.Z t k)
  let v := (ix (off+n+j) hp,D.Z i k)
  let w := (ix (off+n+(b+2)+k) hp,D.Y i j)
  let old := List.ofFn fun t : Fin r =>
    if j<2 ∧ 2 ≤ k then (ix (oldOff n p b t+j) hp,D.x t i*D.z t (k-2))
    else if 2 ≤ j ∧ k<2 then (ix (oldOff n p b t+2+k) hp,D.x t i*D.y t (j-2))
    else (ix 0 hp,0)
  u ++ [v,w] ++ old

def rowTerms (D : Data) (n p b r s : ℕ) (hp : 0<p) :=
  let q := decode b (b+1) s
  localTerms D n p b r q.1 q.2.1 q.2.2 hp

def table (D : Data) (n p b r : ℕ) (hp : 0<p) : Matrix (Fin (rows p b)) (Fin (columns n p b r)) ℕ :=
  fun i j => coeff (rowTerms D n p b r i hp) j

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem onto (D : Data) (n p b r : ℕ) (hp : 0<p) (word quot : ℕ → ℕ)
    (digits : ∀ j : Fin (columns n p b r), TensorRadix.smallDigits 67108864 32 (rows p b) (word j) = true)
    (qd : ∀ i : Fin (rows p b), TensorRadix.smallDigits 67108864 1048576 (rows p b) (quot i) = true)
    (mass : ∀ i : Fin (rows p b), sparseDot (rowTerms D n p b r i hp) (fun _ => 1: _ → ℕ)*32 < 67108864)
    (cert : ∀ i : Fin (rows p b), sparseDot (rowTerms D n p b r i hp) (fun j => word j.val) =
      67108864^i.val + 31*quot i) :
    Surjective ((table D n p b r hp).map (Nat.castRingHom ℂ)).mulVec := by
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  apply TensorRadix.complex_of_modular_inverse 31
  apply TensorRadix.packed_right_inverse 31 67108864 (rows p b) (by decide) 32 1048576 _
    (fun j => word j.val) (fun i => quot i.val) digits qd _ (by decide)
  · intro i
    exact (sparse_eq (rowTerms D n p b r i hp) (fun j => word j.val)).trans (cert i)
  · intro i
    have eq := sparse_eq (rowTerms D n p b r i hp) (fun _ => 1 : _ → ℕ)
    simp only [Nat.cast_id,Nat.mul_one] at eq
    change (∑ j, coeff (rowTerms D n p b r i hp) j)*32 < _
    rw [eq]
    exact mass i

def owner {p n : ℕ} (h : p ≤ n) (i : Fin p) : Fin n := i.castLE h

def index (p b i j k : ℕ) (hp : 0<p) : Fin (rows p b) :=
  ⟨encode b (b+1) i j k % rows p b,Nat.mod_lt _ (by unfold rows; positivity)⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem block (D : Data) (n p b r : ℕ) (hp : 0<p) (hn : p ≤ n)
    (safe : ∀ i : Fin p, D.Y i 0 ≠ 0 ∧ D.Z i 0 ≠ 0)
    (ok : ∀ (i : Fin p) (j : Fin 2 ⊕ Fin b) (k : Fin 2 ⊕ Fin (b+1)),
      (j.isLeft=true ∨ k.isLeft=true) →
      decode b (b+1) (index p b i (tag j) (tag k) hp) = (i.val,tag j,tag k))
    (surj : Surjective ((table D n p b r hp).map (Nat.castRingHom ℂ)).mulVec) :
    Feasible (Fin b) (Fin (b+1)) (Fin r) (owner hn) := by
  let P (t : Fin n) : Point (Fin b) (Fin (b+1)) :=
    ⟨fun j => D.Y t j,fun j => D.Y t (2+j.val),fun k => D.Z t k,fun k => D.Z t (2+k.val)⟩
  let old (s : Fin r) : Old (Fin p) (Fin b) (Fin (b+1)) :=
    ⟨fun i => D.x s i,fun j => D.y s j,fun k => D.z s k⟩
  refine ⟨P,old,fun i => ⟨Nat.cast_ne_zero.mpr (safe i).1,Nat.cast_ne_zero.mpr (safe i).2⟩,?_⟩
  intro K L R
  let tar (i : Fin p) : (Fin 2 ⊕ Fin b) → (Fin 2 ⊕ Fin (b+1)) → ℂ :=
    fun j k => match j,k with
    | .inl a,.inl c => K i a c
    | .inl a,.inr c => L i a c
    | .inr a,.inl c => R i a c
    | .inr _,.inr _ => 0
  let target (s : Fin (rows p b)) :=
    let q := decode b (b+1) s
    tar ⟨q.1%p,Nat.mod_lt _ hp⟩ (untag b q.2.1) (untag (b+1) q.2.2)
  obtain ⟨f,hf⟩ := surj target
  let get (x : ℕ) := f (col n p b r x hp)
  let off (i : Fin p) := i.val*width n b
  have eq (i : Fin p) (j : Fin 2 ⊕ Fin b) (k : Fin 2 ⊕ Fin (b+1)) (hk : j.isLeft=true ∨ k.isLeft=true) :
      tar i j k = sparseDot (localTerms D n p b r i.val (tag j) (tag k) hp) f := by
    let s := index p b i.val (tag j) (tag k) hp
    have dec := ok i j k hk
    have a := congrFun hf s
    change (∑ t, ((coeff (rowTerms D n p b r s hp) t : ℕ):ℂ)*f t) = target s at a
    rw [sparse_eq] at a
    have et : target s = tar i j k := by
      simp only [target,s,dec,untag_tag]
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [← et,a.symm]
    simp only [rowTerms,s,dec]
  refine ⟨fun i t => get (off i+t.val),fun i j => get (off i+n+j.val),
    fun i k => get (off i+n+(b+2)+k.val),fun i j => get (off i+n+(2+j.val)),
    fun i k => get (off i+n+(b+2)+(2+k.val)),fun s j => get (oldOff n p b s+j.val),
    fun s k => get (oldOff n p b s+2+k.val),?_,?_,?_⟩
  · intro i j k
    have h := eq i (.inl j) (.inl k) (Or.inl rfl)
    simpa [localTerms,dot_append,sparseDot,List.sum_ofFn,tag,tar,P,owner,off,get,
      Nat.not_le_of_lt j.isLt,Nat.not_le_of_lt k.isLt,j.isLt,k.isLt,mul_comm,mul_left_comm,mul_assoc,add_assoc] using h
  · intro i j k
    have h := eq i (.inl j) (.inr k) (Or.inl rfl)
    simpa [localTerms,dot_append,sparseDot,List.sum_ofFn,tag,tar,P,old,owner,off,get,
      j.isLt,Nat.not_le_of_lt j.isLt,mul_comm,mul_left_comm,mul_assoc,add_assoc] using h
  · intro i j k
    have h := eq i (.inr j) (.inl k) (Or.inr rfl)
    simpa [localTerms,dot_append,sparseDot,List.sum_ofFn,tag,tar,P,old,owner,off,get,
      k.isLt,Nat.not_le_of_lt k.isLt,mul_comm,mul_left_comm,mul_assoc,add_assoc] using h

end TensorSliceBlock.Numeric
end

section
namespace TensorSliceBlock
open CriticalTensor

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem reindex {A I B C O A' I' B' C' O' : Type} [Fintype I] [Fintype I'] [Fintype O] [Fintype O']
    (a : A' ≃ A) (u : I' ≃ I) (b : B' ≃ B) (c : C' ≃ C) (e : O' ≃ O)
    (f : A → I) (g : A' → I') (owners : ∀ i, u (g i)=f (a i)) (hit : Feasible B C O f) :
    Feasible B' C' O' g := by
  obtain ⟨P,D,safe,hit⟩ := hit
  let P' (t : I') : Point B' C' := ⟨(P (u t)).Y,(P (u t)).y ∘ b,
    (P (u t)).Z,(P (u t)).z ∘ c⟩
  let D' (s : O') : Old A' B' C' := ⟨(D (e s)).x ∘ a,(D (e s)).y ∘ b,(D (e s)).z ∘ c⟩
  refine ⟨P',D',fun i => by simpa [P',owners] using safe (a i),?_⟩
  intro K L R
  obtain ⟨U,V,W,v,w,S,T,hK,hL,hR⟩ := hit (fun i => K (a.symm i))
    (fun i j k => L (a.symm i) j (c.symm k)) (fun i j k => R (a.symm i) (b.symm j) k)
  refine ⟨fun i t => U (a i) (u t), fun i => V (a i),fun i => W (a i),fun i j => v (a i) (b j),
    fun i k => w (a i) (c k),fun s => S (e s),fun s => T (e s),?_,?_,?_⟩
  all_goals intro i j k
  · have h := hK (a i) j k
    rw [← u.sum_comp (fun t => U (a i) t*((P t).Y j*(P t).Z k))] at h
    simpa [P',owners] using h
  · have h := hL (a i) j (c k)
    rw [← u.sum_comp (fun t => U (a i) t*((P t).Y j*(P t).z (c k))),
      ← e.sum_comp (fun s => (D s).x (a i)*(S s j*(D s).z (c k)))] at h
    simpa [P',D',owners] using h
  · have h := hR (a i) (b j) k
    rw [← u.sum_comp (fun t => U (a i) t*((P t).y (b j)*(P t).Z k)),
      ← e.sum_comp (fun s => (D s).x (a i)*((D s).y (b j)*T s k))] at h
    simpa [P',D',owners] using h

/- When each slice owns the point with the same index, the local equations
assemble into the original border condition using the identity matrix for X. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem to_rect {n b c r : ℕ} (hit : Feasible (Fin b) (Fin c) (Fin r) (id : Fin n → Fin n)) :
    RectBorder n b c 2 r n := by
  classical
  obtain ⟨P,D,_,hit⟩ := hit
  refine ⟨fun t i => if t=i then 1 else 0,
    fun t => Sum.elim (P t).Y (P t).y,fun t => Sum.elim (P t).Z (P t).z,
    fun t => (D t).x,fun t => (D t).y,fun t => (D t).z,?_⟩
  intro H
  obtain ⟨U,V,W,v,w,S,T,hK,hL,hR⟩ := hit (fun i j k => H i (.inl j) (.inl k))
    (fun i j k => H i (.inl j) (.inr k)) (fun i j k => H i (.inr j) (.inl k))
  refine ⟨fun t i => U i t,fun t => Sum.elim (V t) (v t),fun t => Sum.elim (W t) (w t),S,T,?_⟩
  rintro i (j|j) (k|k) cond
  · simpa [Finset.sum_add_distrib,ite_mul,add_assoc] using hK i j k
  · simpa [Finset.sum_add_distrib,ite_mul,add_assoc] using hL i j k
  · simpa [Finset.sum_add_distrib,ite_mul,add_assoc] using hR i j k
  · simp at cond

end TensorSliceBlock
end

section
namespace TensorSliceBlock
open CriticalTensor Numeric

abbrev Block (n p b r : ℕ) (hp : p ≤ n) :=
  Feasible (Fin b) (Fin (b+1)) (Fin r) (owner hp)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem add_two_foreign {n p b r : ℕ} (hp : p ≤ n) (h : Block n p b r hp) :
    Block (n+2) p (b+1) r (by omega) := by
  let e : Fin (n+2) ≃ Fin n ⊕ Bool := finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr finTwoEquiv)
  apply reindex (Equiv.refl _) e (finSuccEquiv b) (finSuccEquiv (b+1)) (Equiv.refl _)
    (fun i => Sum.inl (β:=Bool) (owner hp i)) (owner (show p ≤ n+2 by omega)) _ (grow (owner hp) h)
  intro i
  have eq : owner (show p ≤ n+2 by omega) i = Fin.castAdd 2 (owner hp i) := rfl
  simp [eq,e]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem add_foreign {n p b r : ℕ} (hp : p ≤ n) (h : Block n p b r hp) (t : ℕ) :
    Block (n+2*t) p (b+t) r (by omega) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have v := add_two_foreign (n:=n+2*t) (b:=b+t) (r:=r) (by omega : p ≤ n+2*t) ih
    simpa [Nat.mul_succ,Nat.add_assoc] using v

/- Partition the new first axis into an old group of n and a group of four.
Only the first coordinates of the old points need to be supported on each
individual group. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem merge_four {n b r s : ℕ} (h : Block (n+4) n b r (by omega))
    (tile : Block (n+4) 4 b s (by omega)) :
    Block (n+4) (n+4) b (r+s) le_rfl := by
  let flip : Fin (n+4) ≃ Fin (n+4) := finAddFlip.trans (finCongr (Nat.add_comm 4 n))
  have atEnd : Feasible (Fin b) (Fin (b+1)) (Fin s) (Fin.natAdd n : Fin 4 → Fin (n+4)) := by
    apply reindex (Equiv.refl _) flip (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (owner (show 4 ≤ n+4 by omega)) (Fin.natAdd n) _ tile
    intro i
    simp [flip,owner,Fin.ext_iff]
  have both := join (owner (show n ≤ n+4 by omega)) (Fin.natAdd n) h atEnd
  apply reindex finSumFinEquiv.symm (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    finSumFinEquiv.symm (Sum.elim (owner (show n ≤ n+4 by omega)) (Fin.natAdd n)) (owner le_rfl) _ both
  intro i
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a <;> simp [owner,Fin.ext_iff]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem border_of_block {n b r : ℕ} (h : Block n n b r le_rfl) :
    RectBorder n b (b+1) 2 r n := by
  apply to_rect
  exact h

end TensorSliceBlock
end

section
namespace TensorSliceBlock

/- An initial whole block and one four-slice block for the next format
suffice along a complete residue class of the first dimension. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem family {n b r k : ℕ} (start : Block n n b r le_rfl)
    (tile : Block (n+4) 4 (b+2) k (by omega)) (t : ℕ) :
    Block (n+4*t) (n+4*t) (b+2*t) (r+k*t) le_rfl := by
  induction t with
  | zero => simpa using start
  | succ t ih =>
    have core := add_foreign (p:=n+4*t) (n:=n+4*t) (b:=b+2*t) le_rfl ih 2
    have edge := add_foreign (p:=4) (n:=n+4) (b:=b+2) (by omega) tile (2*t)
    have edge' : Block ((n+4*t)+4) 4 ((b+2*t)+2) k (by omega) := by
      simpa only [show n+4+2*(2*t)=n+4*t+4 by omega,show b+2+2*t=b+2*t+2 by omega] using edge
    have next := merge_four core edge'
    simpa only [Nat.mul_succ,Nat.add_assoc] using next

end TensorSliceBlock
end

namespace TensorFiniteWindows
set_option maxHeartbeats 400000 in
theorem join {P : ℕ→Prop} {s a b : ℕ}
    (first : ∀j : Fin a,P (s+j.val)) (last : ∀j : Fin b,P ((s+a)+j.val)) :
    ∀j : Fin (a+b),P (s+j.val) := by
  intro j
  by_cases h : j.val<a
  · exact first ⟨j.val,h⟩
  · have tail := last ⟨j.val-a,by omega⟩
    simpa only [show (s+a)+(j.val-a)=s+j.val by omega] using tail
end TensorFiniteWindows

section
namespace WideSliceBlockN3P3K0
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x8d
  | 1 => 0x368
  | 2 => 0x3bd
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x657c
  | 1 => 0x6dce
  | 2 => 0x49e3
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x5c8f
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x0
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x7
  | _ => 0

def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x4c00000f00000100000100000060000019
  | 1 => 0x34000019000003800001b000002400000a
  | 2 => 0x18000008000001c000016000004c000005
  | 3 => 0x78000006000001c0000110000058000005
  | 4 => 0x0
  | 5 => 0x400000640000190000064000015
  | 6 => 0x48000005000000c00001a000005000000b
  | 7 => 0x0
  | 8 => 0x240000080000078000014000001000000f000000000000000000000000000000000000000
  | 9 => 0x2c0000060000004000014000000c000010000000000000000000000000000000000000000
  | 10 => 0x74000012000002000001e0000024000004000000000000000000000000000000000000000
  | 11 => 0x480000060000044000009000000c000018000000000000000000000000000000000000000
  | 12 => 0x0
  | 13 => 0x2000001400000000000120000028000004000000000000000000000000000000000000000
  | 14 => 0x5800001000000200000190000030000004000000000000000000000000000000000000000
  | 15 => 0x0
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x14000001000006c00001a0000078000004000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x1c00001700000740000180000020000002000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x5c00000d000004c00000e000004800000c000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x6400001700000600000060000020000007000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x0
  | 5 => 0x3c000018000001c00001d000001c000008000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xc0000040000060000000000002c000007000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x0
  | 8 => 0x0
  | 9 => 0x0
  | 10 => 0x0
  | 11 => 0x0
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 3 3 0 1 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN3P3K0
end

section
namespace WideSliceBlockN3P3K0
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 0) (Fin (0+1)) (Fin 1) (owner (show 3 ≤ 3 by decide)) := by
  apply block data 3 3 0 1 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 3 3 0 1 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 18 (words j) = true
    change ∀ k : Fin 28, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=14) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (14+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (21+k.val) from by decide +kernel)))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 18 (quots i) = true
    change ∀ k : Fin 18, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (9+k.val) from by decide +kernel))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 3 3 0 1 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 18, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (9+k.val) from by decide +kernel))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 3 3 0 1 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 18, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (9+k.val) from by decide +kernel))
end WideSliceBlockN3P3K0
end

section
namespace WideSliceBlockN3P3K2
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x67d1
  | 1 => 0x4b3c
  | 2 => 0x474b
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x3d4cd
  | 1 => 0x2f24e
  | 2 => 0x40cf6
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x2cca
  | 1 => 0x4041
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x1c
  | 1 => 0x7
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x3cb
  | 1 => 0x13e
  | _ => 0

def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x3000001e00000400000030000054000004000006c00000700000580000090000054000004000005000000a0000040000001000005800000b00000040000160000078000008000004400000b0000010000007000001c00001c0000024000010
  | 1 => 0x740000060000074000009000004000000e0000040000015000000000000000000780000030000078000014000000800001900000080000160000000000000000000c00001a00000680000040000008000007000001c00000d
  | 2 => 0x400001c000000400000b000005c000018000005c0000050000000000000000004000000e000004000001500000780000030000078000014000000000000000000380000120000044000008000007800000c000000400001a
  | 3 => 0x3400001100000100000140000030000017000007800001a0000058000012000003c000019000003400000b000004c0000160000014000009000005400000d0000044000013000005400000f000002800001d000003800000a000005c000017
  | 4 => 0x3000001e0000000000014000001400000e000000000001a00000680000160000054000004000000c00001e00000780000000000064000002000001000001800000780000080000034000007000006c000011000004c00000f0000038000002
  | 5 => 0x0
  | 6 => 0x140000100000014000018000005800001b000005800001900000000000000000064000012000006400001b000003000001a000003000000800000000000000000040000000000006c00001d00000140000000000048000014
  | 7 => 0x5c000018000005c0000050000008000019000000800001600000000000000000010000013000001000000d000005c000018000005c0000050000000000000000007800000a000005000001e000003c0000110000038000014
  | 8 => 0x6c00000c000006c000012000000400001c000000400000b0000000000000000003c000011000003c00000a000000400001c000000400000b0000000000000000002800000e000004000001d000003c00000a0000054000009
  | 9 => 0x0
  | 10 => 0x10000013000001000000d0000078000003000007800001400000000000000000000000016000004c00001d00000000000120000060000004000000000000000000340000170000034000013000004c000005000004c000017
  | 11 => 0x6000001d000004c00000e0000074000014000000c00000c000006000000f000000000000800000740000080000020000001000001800000f000003c00000f0000044000010000005c000002000007800001700000140000160000068000007
  | 12 => 0x3000001a00000300000080000070000009000007000001d00000000000000000000000004000006400000d0000000000017000003000000500000000000000000020000007000002000001a000006800000f0000068000007
  | 13 => 0x28000019000007800001e000007400000b0000020000008000002400000300000000000180000068000010000001c000019000002800001e000004400000100000500000110000058000017000003000001100000640000050000068000007
  | 14 => 0x50000013000006800000700000600000140000024000006000002c000016000000000001100000540000000000040000003000005000000000000780000030000024000003000002c000015000005800000c000007000000e0000078000014
  | 15 => 0x0
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x3c00000f000005000000c0000010000001000005800001100000000000000000078000003000007800001400000500000020000050000003
  | 1 => 0xc000016000000c000002000001c00000a000001c00000f0000000000000000001800000700000480000050000038000011000001400001500000000000000000038000014000003800001e00000780000030000078000014
  | 2 => 0x740000060000074000009000004000000e00000400000150000000000000000000000000100000300000120000018000008000001c00001a0000000000000000005c000018000005c00000500000140000100000014000018
  | 3 => 0x0
  | 4 => 0xc000018000004000001e000001c000019000006c0000080000000000000000000c000016000000c0000020000064000012000006400001b00000000000000000010000013000001000000d00000340000170000034000013
  | 5 => 0x480000140000064000012000002c00001a000004400000b00000000000000000048000008000004800000c000006800000f0000068000007000000000000000000600000150000060000010000004000000e0000040000015
  | 6 => 0x340000020000014000002000001800001b000007000000f000002000000c00000500000170000074000015000001800000d0000010000014000003c000013000003800000f00000640000090000048000009000006c0000060000018000004
  | 7 => 0x300000090000014000000000005c00000c00000580000000000018000000000007000001a000005400001400000680000010000050000016000005c00001e0000004000015000007800000900000380000010000050000006000000c000002
  | 8 => 0xc00000a00000080000060000074000009000003c00000e000004400000e000001c000016000001800001a000003c000018000004c00000a0000030000016000002000000d00000600000070000050000013000004000000f000001000000d
  | 9 => 0x0
  | 10 => 0x10000012000007800001a000005800000b000002000001a000000000000000000080000190000008000016000006c00000c000006c000012000000000000000000280000010000028000011000004400000b0000044000001
  | 11 => 0x7000000b00000580000190000034000005000006c000011000000000000000000080000190000008000016000006c00000c000006c00001200000000000000000014000010000001400001800000600000150000060000010
  | 12 => 0xc000013000006000000700000500000140000064000006000000000000000000080000190000008000016000006c00000c000006c000012000000000000000000080000190000008000016000005800001b0000058000019
  | 13 => 0x0
  | 14 => 0x6c00000c000006c000012000000400001c000000400000b0000000000000000002400000400000240000060000034000017000003400001300000000000000000078000003000007800001400000500000020000050000003
  | 15 => 0x70000009000007000001d000006000001500000600000100000000000000000004400000b00000440000010000070000009000007000001d0000000000000000005800001b00000580000190000064000012000006400001b
  | _ => 0

private def wordsT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x6000001d0000000000009000002800001c0000000000015000005400000d000003c000019000004400001e000005c00000400000700000020000034000012000002000000d000007800001400000680000170000050000003000002000001a
  | 1 => 0x7400001a000000c00001d000007000000a000001c000010000003400000100000300000140000004000006000003000000100000740000130000044000019000006c000009000003800001b000004000000d00000780000120000014000018
  | 2 => 0x80000190000008000016000003c000011000003c00000a0000000000000000000400001c000000400000b000007400000600000740000090000000000000000005800001b00000580000190000064000012000006400001b
  | 3 => 0x0
  | 4 => 0x6000001d000006000001e000000c00000d0000064000008000003c000009000001800000a000003000000f0000008000003000001c00000100000040000170000004000015000004000001400000000000020000054000003000001000000d
  | 5 => 0x0
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | 2 => wordsT0B2 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 3 3 1 2 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN3P3K2
end

section
namespace WideSliceBlockN3P3K2
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 1) (Fin (1+1)) (Fin 2) (owner (show 3 ≤ 3 by decide)) := by
  apply block data 3 3 1 2 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 3 3 1 2 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 30 (words j) = true
    change ∀ k : Fin 38, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=19) (b:=19)
      (TensorFiniteWindows.join (s:=0) (a:=9) (b:=10)
      (show ∀ k : Fin 9, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (9+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=19) (a:=9) (b:=10)
      (show ∀ k : Fin 9, test (19+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (28+k.val) from by decide +kernel)))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 30 (quots i) = true
    change ∀ k : Fin 30, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=15) (b:=15)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=15) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (15+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (22+k.val) from by decide +kernel)))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 3 3 1 2 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 30, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=15) (b:=15)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=15) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (15+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (22+k.val) from by decide +kernel)))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 3 3 1 2 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 30, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=15) (b:=15)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=15) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (15+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (22+k.val) from by decide +kernel)))
end WideSliceBlockN3P3K2
end

section
namespace WideSliceBlockN4P4K1
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x77bb
  | 1 => 0x3638
  | 2 => 0x37ba
  | 3 => 0x330b
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x63b7e
  | 1 => 0xc5445
  | 2 => 0x8f838
  | 3 => 0xb1ccf
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x974dc
  | 1 => 0x6cd6a
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x10
  | 1 => 0x8
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x39c
  | 1 => 0x109
  | _ => 0

def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x6c00000e00000300000070000068000008000000800001b00000100000120000034000018000006800001400000780000070000008000017000007000000a000002400000f000005c000010000002000001e000004000001e00000380000150000068000005000004c000008000002c000011000006800001b0000070000014
  | 1 => 0x34000001000005c0000100000060000005000002400000d0000048000013000004c000010000001c000003000005000000f000005800000500000740000110000010000011000006000000e000001c0000030000038000003000005000001e000000c00001300000200000060000060000016000006c00001c000000800001a
  | 2 => 0xc0000050000058000012000006c0000190000038000003000007000000200000040000090000008000017000004c000016000006000001c000006800001b000002400000f000005c000010000002000001e000004000001e00000380000150000008000017000002c000001000003c000018000002800000f000001c000017
  | 3 => 0x3800000d00000500000160000008000003000006000000e000004400001e000002000000a000004000001d00000700000150000018000007000005800001e000006c00000e000001c000011000006000001c000004400001c000002c000001000000400001b000006000001d000002000000b000004c000001000002c00000c
  | 4 => 0x600000090000054000014000007800000e000004c000018000001c000010000002c0000060000058000005000005c000019000004000001d000001c0000120000030000014000002800000b0000054000009000002c000009000007400001c000002400001c0000050000002000001800001b000005400001e0000020000013
  | 5 => 0x2c00000800000740000040000018000009000002800000b000005000001c00000000000000000000000000000000000000000000000000000000000000000000000c000005000004800001a000003400000a000006800000a000003c000007000002400001b000006c00000b000006c00001c000000800000a0000034000013
  | 6 => 0x0
  | 7 => 0x3c000019000004400001c000002c000001000002000000f000004000000a0000050000019000002400001a0000020000006000003c000002000006000000d000000400000c00000180000130000064000018000004c00001800000140000170000008000017000003c00000d00000140000010000070000009000003000000b
  | 8 => 0x2800001b000000400001d000007000000b000006800000a00000540000110000050000019000002400001a0000020000006000003c000002000006000000d000004800001e000003c000001000004000001d000000400001d000007000000b0000054000009000003c00001d000003400000700000680000010000018000017
  | 9 => 0x6c00000e00000300000070000068000008000000800001b0000010000012000001400000e00000280000160000008000011000006c000010000001800000b0000054000004000000800001b0000074000008000006c00000800000300000120000000000000000004c0000120000054000018000001400000e0000014000013
  | 10 => 0x0
  | 11 => 0x2800001b000000400001d000007000000b000006800000a00000540000110000008000012000001000000f000001c00000d00000440000190000054000017000007800001300000780000020000018000019000000800001b0000068000003000003c00000200000740000060000048000013000000400001c0000078000005
  | 12 => 0x64000015000004800001a000002000000c000000c000019000001800001b0000018000017000003000000e0000054000008000005000000d0000004000007000006000001e0000070000009000003c00000e000006400000d000004c00000a000002400001a0000014000010000004400001e00000340000170000048000003
  | 13 => 0x30000014000006800000a000003c000007000006400000c000004c0000080000054000003000002c000012000006c00001c000002000001e000004c000009000001400001d0000014000015000005000000a0000054000014000004800001900000480000150000028000001000000c00001d000006800000f0000014000006
  | 14 => 0x8000018000006400000c000004800001b000007800000200000740000160000038000002000007000000c000004800001d0000068000014000005c0000060000000000000000007800000f000001000001b0000008000001000005c000008000004000001d0000008000019000003400000c0000078000003000000400001a
  | 15 => 0x34000001000005c0000100000060000005000002400000d0000048000013000004400001d000000c0000130000034000002000001400000b00000200000190000024000007000004400001d000002800001600000700000040000028000000000001400000b0000050000002000001800001b000005400001e000002800000c
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x600000090000054000014000007800000e000004c000018000001c0000100000038000002000007000000c000004800001d0000068000014000005c000006000004400000200000200000010000010000012000003c00001d000007000000c0000058000005000006800000f00000380000010000048000008000003400001c
  | 1 => 0x0
  | 2 => 0x1800000a0000034000005000005c000013000007000000600000640000040000008000012000001000000f000001c00000d000004400001900000540000170000068000002000007000001c00000700000160000010000006000002800001a00000480000150000028000001000000c00001d000006800000f0000014000006
  | 3 => 0x2400000f0000010000017000004c00000d000002c0000090000058000006000004400001d000000c0000130000034000002000001400000b00000200000190000060000009000000000000f000002800001a0000060000001000005000000900000380000060000064000012000005c00001a000000c000016000007000000f
  | 4 => 0x2c00000800000740000040000018000009000002800000b000005000001c0000038000002000007000000c000004800001d0000068000014000005c00000600000100000110000068000000000005800000900000380000160000054000012000004000001d0000008000019000003400000c0000078000003000000400001a
  | 5 => 0x0
  | 6 => 0x400000c0000070000006000002400001d000003c000001000007800000b000002800001c000001c000008000001000000c000005800000300000300000060000020000003000004400001c00000380000060000070000006000002400001d000002c0000120000034000017000001c0000100000024000004000005800000e
  | 7 => 0x58000010000006c000008000003000001200000500000160000024000019000003c00000b000000c00001800000740000080000014000009000003c00000d000000c000005000004800001a000003400000a000006800000a000003c000007000006c000010000003c000011000005000001c0000020000007000005c000009
  | 8 => 0x400000c0000070000006000002400001d000003c000001000007800000b000001c0000110000034000016000001000001d0000014000010000007400000e0000058000010000002000000f000005c000001000003c000001000004400000a000003400000a000005400001e000007000000200000140000100000068000019
  | 9 => 0x6c00000e00000300000070000068000008000000800001b0000010000012000002c00000600000500000040000000000011000005c000011000002800000f00000000000000000000000000000000000000000000000000000000000000000000002c0000120000034000017000001c0000100000024000004000005800000e
  | 10 => 0x600000090000054000014000007800000e000004c000018000001c00001000000440000100000058000005000005c000019000004000001d000001000000d0000030000014000002800000b0000054000009000002c000009000007400001c000001400000b0000050000002000001800001b000005400001e000002800000c
  | 11 => 0x10000011000004c00001800000140000170000074000004000006c00000d000004c000011000003400000d0000054000006000000400000100000280000110000058000010000002000000f000005c000001000003c000001000004400000a0000054000009000005800001b000004c0000080000050000002000002c000007
  | 12 => 0x0
  | 13 => 0x5c00001c000006000000e0000054000010000001000001700000200000050000018000017000007400000c000003400000d0000010000014000007400000b000002c0000080000010000017000006c000010000005c00001000000600000050000064000018000001c00000a000007800000b000003000001a000004c00001d
  | 14 => 0x7400000700000180000130000034000004000000400001d00000080000090000050000019000002400000f000004c000012000002c000019000001c000002000002800001b000007400000400000080000170000010000017000004c00000d000001800000700000600000150000004000014000004c0000050000030000002
  | 15 => 0x3c000019000004400001c000002c000001000002000000f000004000000a0000018000017000005c000000000004c00000100000040000060000020000010000007000001a0000034000005000004800001500000140000150000040000018000001400000b0000050000002000001800001b000005400001e000002800000c
  | _ => 0

private def wordsT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x0
  | 1 => 0x3c0000190000074000004000002c000007000002800000b000004000000b000006c00001a000005c0000010000044000005000007000000c00000500000100000054000004000000800001b0000074000008000006c0000080000030000012000000400001b0000010000013000006800001800000740000060000008000015
  | 2 => 0x2800001b000000c000008000006000000500000400000160000028000010000002800001c000005000000d0000010000003000005c0000010000030000016000004800001e000003c000001000004000001d000000400001d000007000000b000001800000700000600000150000004000014000004c0000050000030000002
  | 3 => 0x20000003000000400001d0000058000001000006800000a00000640000030000008000012000001000000f000001c00000d00000440000190000054000017000001400001d0000078000002000000400001b000000800001b0000064000016000003c00000200000740000060000048000013000000400001c0000078000005
  | 4 => 0x2c00000d000002800000b000001800000f00000440000070000050000001000003000000f000006000001c000002c000010000002400001a000000800000e0000030000014000002800000b0000054000009000002c000009000007400001c000001000000f000004000000e000002c000003000005c0000180000020000016
  | 5 => 0x4000000d0000034000002000000800000400000700000150000030000019000000c00001b0000018000007000006800000400000280000160000040000013000002400000f000005c000010000002000001e000004000001e0000038000015000006000001c000000c000016000001000001200000380000140000044000008
  | 6 => 0x64000019000002c000014000004c00001d000001c0000180000034000019000000c00001b000001800000700000680000040000028000016000004000001300000080000180000030000007000004c000011000001c000011000002800000f0000044000019000001800000d00000200000050000070000009000000c000010
  | 7 => 0x0
  | 8 => 0x44000012000000000000c00000700000080000048000002000004c00001900000680000110000054000009000007400000e000001000000f0000064000014000004c00000b00000540000140000028000016000005000001600000080000030000058000005000006800000f00000380000010000048000008000003400001c
  | 9 => 0x2800001b000004c0000040000028000014000007800000b0000010000003000001400000e00000280000160000008000011000006c000010000001800000b0000058000010000002000000f000005c000001000003c000001000004400000a0000054000009000005800001b000004c0000080000050000002000002c000007
  | 10 => 0x4800001e000004800001d0000078000008000007800001b0000058000009000001c0000010000038000006000002400001e000003400000a000006c000003000003800000d0000058000012000002400001a000004800001a000002000000c0000054000009000005800001b000004c0000080000050000002000002c000007
  | 11 => 0x0
  | 12 => 0x5c00001c000006000000e000005400001000000100000170000020000005000003c00000b00000780000040000018000014000004c0000110000048000002000006c00000e000001c000011000006000001c000004400001c000002c000001000005000000d0000048000008000006000000f000005800001b0000024000011
  | 13 => 0x58000010000006c000008000003000001200000500000160000024000019000006c00001a000005c0000010000044000005000007000000c00000500000100000010000011000006000000e000001c0000030000038000003000005000001e000002000001e000000400001c0000058000006000003c000011000004000000d
  | 14 => 0x540000040000078000002000000c0000140000014000015000002800000e000007400000d000006c0000100000060000012000003800000600000280000080000068000002000000400001d000007800000400000740000040000018000009000004000001d0000008000019000003400000c0000078000003000000400001a
  | 15 => 0x0
  | _ => 0

private def wordsT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x2400000f0000010000017000004c00000d000002c0000090000058000006000005800000c000003400000a000003c000013000000400001b0000038000005000004c00000b0000054000014000002800001600000500000160000008000003000001400000b0000050000002000001800001b000005400001e000002800000c
  | 1 => 0x0
  | 2 => 0x0
  | 3 => 0x0
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | 2 => wordsT0B2 i
  | 3 => wordsT0B3 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 4 4 1 2 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN4P4K1
end

section
namespace WideSliceBlockN4P4K1
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 1) (Fin (1+1)) (Fin 2) (owner (show 4 ≤ 4 by decide)) := by
  apply block data 4 4 1 2 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 4 4 1 2 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 40 (words j) = true
    change ∀ k : Fin 52, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=26) (b:=26)
      (TensorFiniteWindows.join (s:=0) (a:=13) (b:=13)
      (TensorFiniteWindows.join (s:=0) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (6+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=13) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (13+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (19+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=26) (a:=13) (b:=13)
      (TensorFiniteWindows.join (s:=26) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (26+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (32+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=39) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (39+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (45+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 40 (quots i) = true
    change ∀ k : Fin 40, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=20) (b:=20)
      (TensorFiniteWindows.join (s:=0) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (10+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=20) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (20+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (30+k.val) from by decide +kernel)))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 4 4 1 2 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 40, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=20) (b:=20)
      (TensorFiniteWindows.join (s:=0) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (10+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=20) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (20+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (30+k.val) from by decide +kernel)))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 4 4 1 2 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 40, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=20) (b:=20)
      (TensorFiniteWindows.join (s:=0) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (10+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=20) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (20+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (30+k.val) from by decide +kernel)))
end WideSliceBlockN4P4K1
end

section
namespace WideSliceBlockN4P4K3
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x4be58
  | 1 => 0x7031b
  | 2 => 0x56a51
  | 3 => 0xc40ad
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x4139eb
  | 1 => 0x1d678e5
  | 2 => 0x12bb3b6
  | 3 => 0x1d1d17c
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0xe052a
  | 1 => 0x59ec6
  | 2 => 0x7c009
  | 3 => 0xce646
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x80
  | 1 => 0x1b1
  | 2 => 0x175
  | 3 => 0xcc
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x3a13
  | 1 => 0x5ba9
  | 2 => 0xd8d
  | 3 => 0x79e0
  | _ => 0

def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x400000e00000500000010000028000002000002c00001a00000240000140000010000016000004000000a0000030000012000006800000800000780000090000000000013000000c00000c0000040000000000001800000500000180000040000000000000000006c000015000003800000800000380000070000008000016000001c000005000000c000005000005000000f00000240000030000020000000000004400001600000540000190000074000007
  | 1 => 0x1c000005000004c00001200000300000180000020000011000004800001800000440000100000030000007000007800000e000006c0000190000038000007000001800000d00000500000120000024000015000003400001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c00001c000001400001b00000180000170000054000011000004400000b00000180000170000014000012
  | 2 => 0x50000001000002800001000000300000100000014000010000001c000018000000400000a000002400000200000180000090000060000005000001400000500000580000020000000000002000000800000f000004000001d00000000000000000000000000000000c000013000000c000002000000c0000120000054000012000003000001200000600000120000004000018000005400000e000003800001300000640000170000014000005000002c000006
  | 3 => 0x400000e0000040000007000001c0000000000008000003000007800000e0000000000004000006400001000000580000020000068000008000006800001d0000040000009000004800001d0000060000019000004800000400000000000000000000000000000003400000a00000340000130000034000010000007400001000000540000100000068000004000003800001a00000580000080000000000006000004c00001e0000064000000000002000001e
  | 4 => 0x2c00001e0000028000010000002c000018000004400000100000500000160000044000003000007400000f0000060000005000004400000a000003000000d000002000000b000000000000b000007800001c000005c000000000004800000c000007000001d00000140000150000020000012000005400001e0000008000011000004000000d0000064000007000001400001b000000000000e0000020000004000002800000000000140000190000000000004
  | 5 => 0x3800000a000005800001d000004c00000c0000048000013000000c000007000006000000500000700000150000014000017000003c0000070000078000018000004000001a000001800000c0000058000019000006400000f0000074000009000005400000e0000040000015000006800000100000700000030000008000001000007800001d00000540000050000078000007000006000001a0000060000007000004400000d000006c00000d000000c00000c
  | 6 => 0x180000160000014000008000003400001e0000044000004000003c00001a00000740000030000044000001000007000000b000002000000c00000780000000000014000006000006000000c0000000000002000004000001e000007000001d000003800001e000003c00001c000006c00001b000004800001c00000340000070000030000008000002c00001d000003c0000050000020000016000004000000a000001c00001900000780000130000028000004
  | 7 => 0x0
  | 8 => 0x3400001b0000014000008000004c00001b00000180000120000044000007000005c00000c0000034000016000004800001b00000680000080000070000007000002800000500000000000050000024000004000002800000c000002c00001c0000034000013000007400000d000001000001500000500000130000040000018000006400000100000440000050000070000015000000800001400000700000050000048000000000004000000a000003c000009
  | 9 => 0x4c00001200000780000110000054000010000002c000006000006400000b00000040000160000008000003000007800000e000003c000007000000000001e000001400001d000002000000000000300000020000074000014000003c00000a0000074000009000006400001c0000014000012000006000001a000003400001e0000054000018000003800001a000006400000b000007400000f0000008000018000001400000c000003000000e000004800001e
  | 10 => 0x2c00001e000003c000018000003800000e0000030000006000006000001c00000700000180000024000006000001c00001a000007800000e000005c00000f000005000000d00000580000030000018000008000002c0000020000034000013000005400000e0000010000004000007000001e0000078000018000006000000d000006000000e000006400000b000000c00000a000003000000d000007400000e000004c00000700000740000080000044000012
  | 11 => 0x100000190000028000010000002000000f0000000000014000005400001000000780000000000018000000000004c00000d0000004000011000002400000a000000800000c00000400000100000010000007000005800001a0000060000010000000c000002000005c00001a0000058000003000002400000e00000040000080000024000011000004800001d000007800000700000740000030000030000001000005c0000060000030000016000007000000e
  | 12 => 0x0
  | 13 => 0x480000040000020000013000001800001b000005c000017000005c00000c000005c00000f0000058000014000005400001000000300000120000034000008000002c000001000005c00001e00000700000170000030000008000007000001d000004c00001700000080000180000068000004000002c00000c0000050000001000007400001c0000018000014000003c000013000003c000002000000c00000a000004c00000c00000380000150000020000009
  | 14 => 0x3000000d000001c000005000000400000a0000050000004000005c000002000005000000900000340000170000038000015000000c000014000002c000015000007000001e000000c000017000006c0000050000004000019000003c00000e0000050000003000004c000011000003c0000040000050000019000002400001c000007800000e000007400000e0000010000003000002c00001b000003400000c000005c00000f000000c00001d000007000001a
  | 15 => 0xc00000b000005800001d00000040000140000024000009000002400000200000240000120000038000018000004c00000d00000080000030000070000016000001c00001a0000024000005000003c0000090000008000016000003c00000a00000740000090000038000013000002c00001500000040000160000054000004000002000000a0000004000018000004800001d0000048000015000004000000c0000074000002000005c0000130000058000011
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x5800001d000006c0000060000070000002000001000000400000100000190000010000008000005000001500000140000170000064000016000002400001b000002800000f00000100000100000044000004000006400001b00000440000010000018000004000005800000e000000800001a0000068000008000005800000c000003800001400000700000150000020000006000002000001e000003800001a00000180000190000060000005000006c00000b
  | 1 => 0x18000016000005800001d000006400001a0000020000010000004800001300000540000100000004000005000003800001500000640000160000008000009000005400000c000002c000007000004000001b000000400000800000300000180000030000008000001000001b000000c000017000005c000018000001c00001200000640000050000008000011000001c00000d000004c0000130000048000010000005400000900000240000020000028000018
  | 2 => 0x5c00000c000000400000e000001000000a0000014000013000001c000008000005000000a000002c0000080000054000010000000c0000140000058000011000005800001a000004800000f000003400000f000005c0000170000018000001000005c0000050000028000004000001400000e000001c00001d000006000001e000003000001e000004800001d0000008000011000005c000014000000000001000000000000060000040000000000002c000019
  | 3 => 0x800001c0000044000015000001c000016000005400000d000004c00000e000003400000b00000780000010000000000000000007800000e000006400001d0000020000005000005000000a000006000001c0000024000003000004800000c000003400000d000002400000400000140000030000070000017000006000001e000004c000018000000c00000a000002400001e0000020000010000003000000d0000068000019000004c0000160000078000014
  | 4 => 0x0
  | 5 => 0x2000001300000700000140000048000013000003800000b000006c000005000001c00001c000007800000b0000000000000000005c000013000002c00001b00000780000070000008000017000004400000c000000c00001d000002800001100000240000060000014000003000002c000016000005800000a0000048000004000003000000d0000030000009000000c00000a000003800000a000006c000010000003400000500000200000030000004000000
  | 6 => 0x74000003000005c00000c000006c00000d000002c00000d000005c00001700000680000160000078000009000007000000b000002c00000100000280000030000014000007000004c0000040000068000002000003800000c000002800001100000240000060000060000011000006400000f0000054000017000002400001a000006000000f0000000000000000004800001d000005400001b000004400000d000006c000017000000c00001a000002800000c
  | 7 => 0x3800000a000005400000f0000000000007000003400000e0000054000000000003800001a0000060000011000002400001d0000054000010000002400001e000003000000f0000010000010000003000000b000004000001d000002c00001c0000034000013000005800001a0000078000002000006000000c000000400001100000100000190000030000009000002c000010000006c00001c0000054000007000002000000300000280000170000068000000
  | 8 => 0x740000030000010000008000000400001200000400000080000040000002000004400000e0000064000016000004800001b0000004000009000004000001b000007800001300000400000190000060000007000006400001b000001c00000f000004400001d00000000000170000074000017000002c000000000006000000500000180000140000058000001000007400000f000003000000000000640000110000030000016000003c000008
  | 9 => 0x0
  | 10 => 0x5400000f000004c000012000002800000c000000c00000f000002000001400000600000060000018000015000001c00001a000005000001e00000440000100000048000003000004c00000d0000064000001000003c000013000002800001100000240000060000074000015000006800000300000480000130000008000001000005800001c000002400001e00000780000070000010000007000001400000a000007000001c00000480000040000034000006
  | 11 => 0x74000003000002800001000000140000090000040000005000004400000a00000480000010000078000004000005000001e00000100000060000028000016000006400001d0000044000004000003c00000a00000700000130000008000016000002000001a00000480000050000014000011000005800000f000007800001e0000040000017000002000000600000180000140000048000007000003000001e00000740000020000048000016000006400000a
  | 12 => 0x64000009000000400000e000006000001d00000740000100000044000011000006c00001b000004800001800000340000190000034000004000005c0000100000018000002000007400001a00000640000150000014000005000004800000c0000068000007000003c000013000003c000014000004000001c000005400001c000007000000e00000540000080000000000000000004800000f0000074000002000007800000200000300000110000028000015
  | 13 => 0x680000170000064000009000007800001e000002c000013000007400001d0000074000016000006800000e000004c00000d000002800000f00000440000140000058000016000005000000d000002000000f000006400001700000140000180000050000003000004800000c0000004000009000007000000f00000280000060000064000004000005000000f000003c000013000002c00000e000006c00000b000005c00000f00000140000030000008000004
  | 14 => 0x2800001000000780000110000074000013000000400001c000004000001b000001c000002000000c000003000004800000b00000580000020000070000007000000800000100000100000050000024000007000006000001e000001000000d000005c0000050000078000019000007800000500000340000190000068000019000003400000f0000028000017000003800001a000006400000d00000100000130000070000014000007400001c0000030000014
  | 15 => 0x240000020000040000007000007400001d0000024000004000003000001b000006c000012000004400001a000006000001e000005400001000000580000120000064000008000006400000f000000400000a0000000000008000001000000d000001c00000f000002c00000200000480000110000074000004000003000000f000005c0000120000018000014000001400001b00000400000130000050000019000006c0000130000024000010000000c00001d
  | _ => 0

private def wordsT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x4c0000120000014000008000002800001300000240000190000024000014000001c00001200000100000190000040000005000005c00000c000000400000a000007000000800000200000130000010000005000007400000e0000044000001000003c00000a000002c000015000001c00000e0000010000004000000800000b000001000000c000006800000400000780000070000060000018000007000001e000002400000d000003400000a000002c00001e
  | 1 => 0x0
  | 2 => 0x4800000400000140000080000038000000000002c00000a000004800001c0000000000016000003800000e0000030000012000002000000c00000640000020000064000000000005c000000000001c00000a000004c00001b000004c000017000003800001e000002c000015000006c00001d000004800000400000080000070000020000012000003c00001300000440000050000028000011000004c000013000002000000800000680000090000040000007
  | 3 => 0x78000011000000800001c0000010000013000001400000b0000070000008000001c00000a000004c00000e0000004000011000007400001c000003c00001b000004000000d00000540000150000044000019000001c000007000005c0000050000078000014000001c000005000007000001a000005800000b000007800000d000001000000a0000034000002000001400001b000004c0000050000018000003000000c000009000001000000b000003400000f
  | 4 => 0x5400000f000001c000005000004c00001b0000064000014000006c000007000005c000013000006800000d00000080000030000010000006000003000001a0000040000016000001c00000e0000074000005000003c000009000001400001800000500000030000010000006000004800000a0000038000018000001400000f000000000000d000003800001a000001c00000d000006c000013000004c000017000006c00000300000240000090000020000014
  | 5 => 0x1c000005000006000001a000004800000200000180000180000064000005000001000000c000006c000004000003800001500000340000040000070000018000006000000300000100000030000008000016000001c000001000003c00000a00000740000090000068000018000001800001d00000640000010000050000005000006400001e00000300000090000030000009000002000000c000004c00001b00000280000190000058000009000005800001e
  | 6 => 0x0
  | 7 => 0x3000000d000006c000006000004400001e0000020000007000003c0000030000074000010000005c000001000004400000a000007800000e000007400001a000003c000014000004000001800000740000060000014000005000000400000b000001000000d0000000000017000002400001200000080000000000038000017000000c0000040000004000018000007800000700000600000090000024000005000002000000d00000040000010000030000000
  | 8 => 0x2c00001e0000044000015000000800001e000000c00001b000000c0000040000074000006000002000000d00000340000040000030000012000000400001c000003800000300000080000130000014000012000000000001e000004c000017000003800001e00000400000010000004000016000005c00000300000180000060000070000011000004c00001600000300000090000068000000000005000000f000000400001b0000000000010000002400001c
  | 9 => 0x100000190000024000002000005000001a000002000000f0000070000009000005400001000000080000050000040000018000002800000f000000c000019000004c000010000002400001a0000028000014000006000001e000005400000e0000058000019000007000001e0000000000004000002000000d0000064000000000005000000400000540000080000028000017000003c000006000002800001b000005000000c000002c0000080000040000012
  | 10 => 0x3c00001b0000028000010000000800000d000000800000e000001000001d0000068000004000004c00000a000002400001d00000640000160000028000006000004c00001500000640000040000054000014000002400000e000002000001a000007000001d000001c00000f000002c000005000006000000b0000070000004000006c000012000003c00001300000180000140000068000004000000c000001000002800001b00000700000150000044000000
  | 11 => 0x300000050000068000017000005c00000f000000000001a000000800000f0000078000000000001400000700000580000020000030000012000005400001a0000054000012000001400001b000007400001b000002000001c000001c00000f000004800000c00000480000000000010000001000004c00000f0000000000018000003c00001b000005c0000190000068000004000000000000f000005c000019000002800000000000300000060000078000000
  | 12 => 0x70000005000000c00000b00000780000060000060000016000007800001d0000030000011000005800000b000002400001d0000034000004000001000001c0000068000001000005400000e000001400001d000005c000002000002c00001c00000080000160000004000018000001800001200000480000060000050000005000001c0000140000028000017000004000000c0000070000003000002800000e000002c00000a0000054000008000007800001a
  | 13 => 0x4800001200000040000180000000000007000005000001c0000068000000000003800000900000300000190000060000005000006800000800000780000140000060000004000000400000c000002000001600000340000020000018000004000000400000b00000080000090000018000004000003000000c000005c0000050000038000018000002800001700000540000080000018000003000002c000012000000400000b000005400000f0000050000005
  | 14 => 0x0
  | 15 => 0x100000190000048000004000004c0000000000054000013000002c000014000000000000b0000048000002000003000001200000580000020000014000005000000000001c00000500000020000008000000000004c00001d000004400000100000180000040000060000010000005800000c000006c000014000000c000008000005c00001a000006400000b0000010000003000004400000d000002c00000c000002400001a000007400000f000003800001a
  | _ => 0

private def wordsT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x18000016000006c000006000001c000007000002000001c00000600000120000038000010000001c000000000004800001b0000008000003000000800000e000002800001c0000024000007000004800000400000680000010000028000011000002400000600000640000060000058000015000003800001a0000014000008000001800000400000580000010000018000014000003c00000f000001800000b000000c00000c000003000000b000000c00000c
  | 1 => 0x1000001900000640000090000020000012000001c000016000004000000c000001400001a000003400000100000080000030000054000010000000c00000e000005c00000c000006400001a00000480000030000040000002000001c00000f000007000001d000006400001e000006800001d000002000001a000006400000100000700000170000010000003000005000000f0000054000013000007000000a000006c000017000002400000a0000064000008
  | 2 => 0xc00000b000005c00000c000004800001100000540000070000068000017000003c00000b0000010000005000005800000200000600000050000020000012000006800000f000005400001c000000400001d0000058000014000004800000c0000028000011000001c00000e000003800001d000003000000b00000580000160000050000015000007400000e000001c00000d00000540000150000030000003000000c000017000005c000016000007400001b
  | 3 => 0x0
  | 4 => 0x1800001600000140000080000050000002000006000001300000580000090000010000011000004000000f00000380000150000038000015000005c00000b00000280000010000020000003000005c000004000006000001400000180000040000060000010000005000001b0000030000012000000400001b000001c00000a0000014000014000006800000400000000000000000064000015000003c0000160000000000014000005c00000c000007000000e
  | 5 => 0x44000015000004000000b0000068000019000001c0000010000058000015000002800000c000005000001e0000008000003000003000000c000006000001b000007400000b000002c00001600000100000140000050000003000004800000c00000480000100000030000000000006c00000f000000c00000a0000020000002000002c00001000000780000070000010000002000002400000c000001c00001c0000038000001000000c00001b
  | 6 => 0x40000007000000400000e0000024000000000006c000002000004000001200000000000170000024000009000004400000a0000058000002000001000000b0000024000003000003400000e000005c0000100000044000001000004000001500000780000140000030000005000003000000a000001800000a000007800000a000005c000001000007400000e0000004000018000000800001d000003c000001000003400000e000004400000c000002c000001
  | 7 => 0x5800001d000003c0000180000074000012000004800000e000003c00001b0000014000005000004c00001c00000340000040000038000015000001800001d00000580000090000044000015000006000000f000001c00000f00000080000160000060000010000002400001000000500000070000024000017000000c00001b000004800000700000680000040000078000007000004c00000d000005c00000600000100000090000074000006000007400001a
  | 8 => 0x5c000001000005c000005000005c00000f000000800000f000002800000f00000000000000000000000000000006000001c00000600000100000060000016000001400001600000640000160000000000000000000000000000000280000160000028000011000002800001d000002000001d000002400001d00000000000000000000000000000003000000e0000030000008000003000001600000140000160000064000016
  | 9 => 0x4400001900000440000010000044000003000004c000003000000800000300000000000000000000000000000002c000012000002c00001c000002c0000170000004000017000001400001700000000000000000000000000000001400000b0000014000018000001400001e000001000001e000005000001e000000000000000000000000000000054000009000005400000e000005400001700000040000170000014000017
  | 10 => 0x24000002000006000001a000003400001c0000014000019000002800001a000006400000a000002c0000010000018000009000004400000a0000004000019000005c000015000005c0000130000028000003000005c00001c000006400001b000003c00000a000002800000b0000078000000000006c00001d00000100000190000028000018000005c000019000003c000013000000800001b0000060000008000007400000e000000c00000d000001c000013
  | 11 => 0x40000007000002c00001e0000024000004000002c00000800000480000120000020000016000005c00000a000000400001100000600000050000074000000000001400000100000780000180000000000002000005000001d000005400000e00000300000080000040000014000001000000e0000038000003000006c0000180000048000009000005c000019000007400000e000004400000c0000074000000000007000001a00000580000110000030000013
  | 12 => 0x48000015000004800000c0000048000005000002c000005000006000000500000000000000000000000000000003400000a0000034000013000003400001e000001000001e000005000001e000000000000000000000000000000078000004000007800001400000780000190000060000019000006c0000190000000000000000000000000000000080000170000008000016000000800000e000001800000e000007800000e
  | 13 => 0x1c000003000001c00000f000001c00000e000001800000e000007800000e000000000000000000000000000000018000007000001800000400000180000150000024000015000003800001500000000000000000000000000000001000000f000001000000d00000100000180000070000018000004000001800000000000000000000000000000003000000e0000030000008000003000001600000140000160000064000016
  | 14 => 0x3000000d0000044000015000006c00000300000780000110000050000017000001800001d000002800000e0000004000011000001c00001a000004c000001000004000000d0000070000014000004c000019000006800001e0000040000015000001000000d000007400001c00000540000020000038000013000003400000200000180000120000044000005000004000000c000000c000008000007800001900000540000150000064000018000005c000002
  | 15 => 0x240000020000044000015000004800001e000003c0000140000068000005000007400001e0000030000001000007000000b000004c00000d000000400001e0000020000016000004c000013000003000001c00000680000150000040000015000007000001d00000340000080000028000006000005c000010000004400001d000007800000a0000004000018000000c00000a000003000001e000000c00000e00000480000160000060000015000006800000a
  | _ => 0

private def wordsT0B4 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x0
  | 1 => 0x0
  | 2 => 0x0
  | 3 => 0x0
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | 2 => wordsT0B2 i
  | 3 => wordsT0B3 i
  | 4 => wordsT0B4 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 4 4 2 4 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN4P4K3
end

section
namespace WideSliceBlockN4P4K3
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 2) (Fin (2+1)) (Fin 4) (owner (show 4 ≤ 4 by decide)) := by
  apply block data 4 4 2 4 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 4 4 2 4 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 56 (words j) = true
    change ∀ k : Fin 68, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=34) (b:=34)
      (TensorFiniteWindows.join (s:=0) (a:=17) (b:=17)
      (TensorFiniteWindows.join (s:=0) (a:=8) (b:=9)
      (show ∀ k : Fin 8, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (8+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=17) (a:=8) (b:=9)
      (show ∀ k : Fin 8, test (17+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (25+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=34) (a:=17) (b:=17)
      (TensorFiniteWindows.join (s:=34) (a:=8) (b:=9)
      (show ∀ k : Fin 8, test (34+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (42+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=51) (a:=8) (b:=9)
      (show ∀ k : Fin 8, test (51+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (59+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 56 (quots i) = true
    change ∀ k : Fin 56, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=28) (b:=28)
      (TensorFiniteWindows.join (s:=0) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=14) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (14+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (21+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=28) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=28) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (28+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (35+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=42) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (49+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 4 4 2 4 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 56, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=28) (b:=28)
      (TensorFiniteWindows.join (s:=0) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=14) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (14+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (21+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=28) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=28) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (28+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (35+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=42) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (49+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 4 4 2 4 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 56, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=28) (b:=28)
      (TensorFiniteWindows.join (s:=0) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=14) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (14+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (21+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=28) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=28) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (28+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (35+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=42) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (49+k.val) from by decide +kernel))))
end WideSliceBlockN4P4K3
end

section
namespace WideSliceBlockN5P4K0
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x7bb2
  | 1 => 0x609b
  | 2 => 0x72cd
  | 3 => 0x18c1
  | 4 => 0x215
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x552c7
  | 1 => 0x73949
  | 2 => 0xad61d
  | 3 => 0x730c6
  | 4 => 0x8ae2c
  | _ => 0

def oldX (_ : ℕ) : ℕ := 0
def oldY (_ : ℕ) : ℕ := 0
def oldZ (_ : ℕ) : ℕ := 0
def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x40000010000002800000b0000010000011000003400000f0000058000014
  | 1 => 0xc00001a0000060000013000004000001900000340000090000038000012
  | 2 => 0x28000004000000c000018000002400000e000005400000d0000014000013
  | 3 => 0x5400001b000003c00001e000001400000a00000300000180000000000019
  | 4 => 0x740000180000044000018000000400001c000006800000d0000000000001
  | 5 => 0x70000004000010000000800000d000001c0000130000038000007
  | 6 => 0x38000000000001400000a000002800001a0000010000008000006800001b
  | 7 => 0x0
  | 8 => 0x4c000014000007800000c000001000001500000500000160000044000013
  | 9 => 0x5c000003000003c00001e000007000000d00000680000180000004000018
  | 10 => 0x1000000e000006c000012000006400000d000006c000015000000c000010
  | 11 => 0x0
  | 12 => 0x1000001e0000008000010000004800000e0000008000010000002c00000800000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x140000150000070000015000006000001c000005c000015000005c00001e00000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x4000001b000005000000e000004800001b000005000000e000005400000300000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x2800000d000006800001a0000038000000000006800001a000003000001000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x1c0000060000028000005000004000000e0000028000005000006c00001300000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x3c000000000005800000c0000068000019000005800000c000005c00001900000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x4c000007000005400000c0000044000010000005400000c000001c00001b00000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x0
  | 4 => 0x640000110000030000010000001000000e0000068000010000007800000f00000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0xc000007000001c00001500000600000090000068000015000000c00001400000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x400001700000280000070000050000003000004800001e000006800001100000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x0
  | 8 => 0x3400000b000001000000e0000030000006000007400001800000700000150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0xc000018000003800000a0000054000011000006000001a00000500000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 10 => 0x6c0000190000078000003000005800000b000005400000e000000000000b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x50000005000001800001c00000700000170000070000011000006000001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x30000003000002c000015000005c000018000002800000500000080000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x64000011000003800001300000000000150000060000006000000400001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x2400001b000002c00000c000006000001e0000028000019000000800001b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x0
  | _ => 0

private def wordsT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x6400000e000006400001b00000100000140000034000002000007800000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x10000001000002c00000e0000068000015000005c000018000004c00000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x78000017000003800000e000002c00000a000003000000500000140000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x0
  | 4 => 0x28000015000007000000900000500000000000048000008000001800001d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x5c000008000000800001a000000000001a000004c00001e000004400000d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x34000012000000400001d0000054000016000006400000c0000034000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x5800000300000200000140000014000013000000c0000040000060000017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 8 => 0x600000070000010000002000004400000b000001c0000130000008000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0x440000140000078000005000000800000b00000180000010000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 10 => 0x2c00001900000100000020000040000007000001c0000130000060000019000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x0
  | 12 => 0x28000015000003c00001a000006000000d000001c00001e000003400000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x600000070000060000004000003c00000e000003c000007000003c00001d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x1000000f0000034000014000003c000004000003c000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x0
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | 2 => wordsT0B2 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 5 4 1 0 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN5P4K0
end

section
namespace WideSliceBlockN5P4K0
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 1) (Fin (1+1)) (Fin 0) (owner (show 4 ≤ 5 by decide)) := by
  apply block data 5 4 1 0 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 5 4 1 0 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 40 (words j) = true
    change ∀ k : Fin 48, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=24) (b:=24)
      (TensorFiniteWindows.join (s:=0) (a:=12) (b:=12)
      (show ∀ k : Fin 12, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 12, test (12+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=24) (a:=12) (b:=12)
      (show ∀ k : Fin 12, test (24+k.val) from by decide +kernel)
      (show ∀ k : Fin 12, test (36+k.val) from by decide +kernel)))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 40 (quots i) = true
    change ∀ k : Fin 40, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=20) (b:=20)
      (TensorFiniteWindows.join (s:=0) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (10+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=20) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (20+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (30+k.val) from by decide +kernel)))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 5 4 1 0 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 40, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=20) (b:=20)
      (TensorFiniteWindows.join (s:=0) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (10+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=20) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (20+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (30+k.val) from by decide +kernel)))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 5 4 1 0 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 40, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=20) (b:=20)
      (TensorFiniteWindows.join (s:=0) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (10+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=20) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (20+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (30+k.val) from by decide +kernel)))
end WideSliceBlockN5P4K0
end

section
namespace WideSliceBlockN5P4K2
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x15501
  | 1 => 0x5bb07
  | 2 => 0x24943
  | 3 => 0x55073
  | 4 => 0x7d075
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x1c24207
  | 1 => 0x1465fb4
  | 2 => 0x1758910
  | 3 => 0x18cb895
  | 4 => 0xf73a44
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x460d2
  | 1 => 0x33344
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x6b
  | 1 => 0xe6
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x3c6a
  | 1 => 0x5bb8
  | _ => 0

def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x5400001b000000c00001a00000740000120000020000010000000800000f0000050000002000002c000019000002400000b000000400000f000002c000013000004000001b000001800000f00000240000130000040000014000005c000018000005800001b0000040000006000001c00001000000580000100000018000007000005000000a00000500000170000008000016000003c0000180000034000006000007400000e00000640000140000064000004
  | 1 => 0x6800001d000006800001d000007000000200000540000120000058000007000004000000d000005c0000100000060000013000002800001a00000440000170000050000009000001c00001a000001800001000000080000020000028000001000000400001c00000380000040000060000002000003000000e0000010000018000000800000c00000440000010000078000014000002c00001d00000200000100000034000005000004000001d0000038000001
  | 2 => 0x8000007000005400001b0000020000017000000800001b000004c0000020000074000010000003c000016000000400000f0000038000018000007800000f000000c00001a00000040000180000030000015000003800001d0000014000010000001800000d000004c000011000004c00001b00000240000130000044000013000004000000b00000680000070000018000004000000c00000100000540000180000034000007000005c000012000000800000f
  | 3 => 0x74000018000002000001c000005000000d00000200000130000070000005000002c000002000004c000016000002000001b0000050000015000000c000013000001000000c000002c000015000002400001c0000014000008000003000001a0000060000015000003400000e0000060000014000003c00000d00000380000180000060000003000006c000012000007000001d000005800001d0000034000008000007400000a0000040000014000001c000016
  | 4 => 0x1c000009000000800000700000180000130000020000003000000c00001100000700000020000070000007000005c000004000002400000b000001800001c0000014000008000003800000b0000028000004000005c00000600000340000170000060000015000004400000d000003c0000000000018000011000003400000f000007400000c000006400001b0000030000008000001c00001300000000000120000034000006000000c000000000004c00000f
  | 5 => 0x6800001d000005400001b000001400001e000003c0000090000000000009000005c00001b000003c0000020000078000010000003c000008000002800000100000180000190000060000008000001c00000b0000038000010000000400001c000001c00000a0000020000004000003800001e000005c000008000001000000e0000028000015000003400001e000001c00000f0000028000004000003c000011000003400000d00000780000040000004000011
  | 6 => 0x180000150000050000008000001800000600000100000100000074000011000004400000100000040000140000048000016000002400000b000001800000d000004000000f000000800000b0000074000013000006c000016000003c000011000004800000800000680000140000068000013000006c00001a000005000001a0000044000002000004400001b00000240000060000008000008000003800000e000005400000f000007400000c0000018000018
  | 7 => 0x6800001d000006c000011000003800000f000004000001a0000038000013000006c0000040000018000019000005c000004000001c00000c000003c00000d000003800001c000002000000c000007400000500000500000140000064000012000006800000f000003400001d000002c000009000002400000d000007400000b000006000001a00000780000030000068000010000007000000f000002400000d00000600000180000010000015000000c000018
  | 8 => 0x0
  | 9 => 0x50000008000002000001c0000064000016000001c000012000002000000e0000054000019000004c00000e0000078000010000005c000004000001400001e00000040000070000044000004000006000000700000680000160000000000000000005800001b000004400001d000007000000b0000030000011000007400001c0000074000014000002000001a0000024000006000007000000d00000580000140000018000010000005000000a000001c000017
  | 10 => 0x3c000006000000c00001a0000058000018000007000000500000780000150000018000007000002c00001e000006c0000020000050000015000000c00000e0000048000004000001c0000150000014000002000006c0000030000028000001000002c00001d00000080000140000044000007000002400000200000500000110000048000007000003c00000a0000024000006000003800000300000040000150000040000007000001c0000170000044000005
  | 11 => 0xc00001a000006800001d000006c000019000003c00000c000006800001e000003800001b000005c00001e0000000000000000003c0000080000028000004000002800000500000380000080000070000008000001c000013000003c00001100000280000010000044000001000003400000f0000044000011000000400000d0000074000006000000c000002000005c000005000004c0000040000014000012000000800001d0000078000017000004800001e
  | 12 => 0x4400000d000002000001c0000018000019000004400001c0000058000011000003800000c000004c000001000002000001b000001400000d000006000000f0000064000007000007000000d000003000001400000740000140000078000003000005800001b000003400001e0000018000000000005400000d0000078000006000006000000b0000044000001000002000001a000004c00000d000005c00000f00000740000190000054000002000004c00001a
  | 13 => 0x0
  | 14 => 0x1000000e0000014000002000001c00001e000000c0000060000060000019000005c0000180000020000015000004c000006000002c00000a0000070000000000002c000006000007400000a000000000000f000005c00000b000005800001b000004400000b00000500000030000038000018000002c000014000000c00000e000003400000d0000074000009000003800001e000000400000e0000008000004000005c000017000003000000f000004c000005
  | 15 => 0x2c000017000007800000c00000040000070000050000007000007400000800000640000050000044000012000005800001400000740000010000024000014000001000000e0000058000001000004000001c0000074000012000001c000000000006800000f000003400000c000006c000004000005800000f000003000001b000000c000017000001000000d0000028000011000007400001600000380000110000058000010000002800000c000004800001e
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x60000016000006400000a000004c000016000003000001b000007400001c00000540000030000024000013000000800001e00000440000070000004000019000002400000700000000000070000050000001000006c00000b000000c000016000003000001a000004c00000000000340000030000008000013000000000000d000005c00000400000600000100000014000018000004c00001b0000024000003000003800000300000040000150000024000003
  | 1 => 0x1000000e000003c0000060000058000005000003c0000180000018000015000002400001b000006000001200000680000120000040000017000005400000c000000400000200000140000170000058000007000007000001c000000400001c000002c00001d000006400001200000780000010000074000019000004800001e0000010000014000004c00001700000440000010000018000004000002000000f000005c00000e000007800001d000003000001c
  | 2 => 0x18000015000003c00000600000380000030000074000007000001c000013000006000000f0000060000006000006800001200000700000110000074000009000002400000600000280000110000004000001000003c0000060000064000012000005400001e000001c00000e000001c00001c000003c0000070000038000007000005800000200000140000180000000000000000003400001d000005c000016000004c00001400000400000020000000000011
  | 3 => 0x4400000d00000080000070000070000009000004000000b000002000000700000280000040000070000009000002800001a000001800001c000001000000d0000034000013000002c00001c000007400001d0000004000013000002c0000060000010000013000007800000f0000060000018000001000001e000003c000018000003000001700000300000080000034000013000006400000b00000400000080000040000011000001400001b000002c00000f
  | 4 => 0x3c0000060000024000010000000000000900000740000160000034000000000002800000f0000008000016000001c00000c00000540000050000038000008000002c0000160000060000005000006400000f000007400001d00000300000120000034000017000004c00001200000700000000000038000013000004800001c000006800000f000000400000b000004c000017000003c000006000006800001400000340000040000038000009000007000000b
  | 5 => 0x2000001c000006400000a00000540000070000060000008000005400000d000006400000600000240000160000074000001000000800001e00000580000090000038000014000006800001e0000004000005000004400000b000002c00000e00000480000160000048000015000000000000d000002c00001200000540000000000010000007000000c00000200000580000190000038000010000004c00001c000002400000c000006c0000030000054000013
  | 6 => 0x0
  | 7 => 0x74000018000000c00001a000007000000a000000800000a00000180000070000048000010000002c000008000003000001900000740000010000024000015000006800001c0000074000001000005c00001b00000180000130000048000008000006c00000c0000028000011000005c000019000001c00000100000440000170000048000006000003c00000a000005400000e00000200000140000078000011000003400001d00000680000080000034000010
  | 8 => 0x80000070000048000001000004c00000f0000044000003000003000001c000006c00000c000001000001a000000800001e000000000000000000000000060000020000016000002c000000000002c0000190000044000006000001000001300000100000130000014000000000007400001e0000058000009000000000001d000001c000019000002c00001c000001c00000f000002800001b000004c00001e000005c00000d00000040000030000064000003
  | 9 => 0x4400000d000003400001e000007400001c000005c000006000003400000f000001c00001d000006c00000f00000440000070000078000010000005000001c000006800000b0000034000010000002800001b000004c00001b000004800000800000280000010000040000001000006400000400000000000010000004000003000000000000c000001000000d000002c00001c00000740000070000054000019000003800001000000180000120000068000012
  | 10 => 0x4c000014000001000000e000005c000002000005000000a000006000001d0000040000005000006400000f0000050000015000002400000b00000180000130000060000006000003400000b000002400000d000003400001c0000038000014000003c000011000001c00001e0000064000016000003000000e0000020000019000000400000d000003c00000a000003000000800000200000000000074000007000005c00001d0000000000010000000c000000
  | 11 => 0x0
  | 12 => 0x4800000100000500000080000050000019000006800000700000100000050000038000016000000400000a0000030000019000002000001b0000054000018000004800000600000300000170000034000002000002400001700000600000150000070000009000004c00001b000000000001e0000014000013000006c000000000004000001000000000000000000050000003000000000000a00000400000050000068000000000003400001b0000014000008
  | 13 => 0x4400000d000005c00000300000340000030000010000018000006800000b0000060000001000003000000c0000040000017000004800001600000180000030000058000004000000800000b000005400001e000000800001b0000050000002000001800000d000004400000200000200000060000074000011000000800000800000740000160000060000010000005c000005000004c000005000002c000017000006400000300000580000050000074000004
  | 14 => 0x3000000b000003c000006000005400001c0000024000012000002800000d000001c00000a0000060000001000002400001b000003800001800000480000120000068000002000001000000b000000800001b000002c00000300000500000020000028000001000001800001b0000078000008000000c000006000006c00001e000005c000014000006400001b000001000000d000000c000017000004c000012000000400000700000080000030000004000006
  | 15 => 0x74000018000000c00001a000007000000a000000800000a00000180000070000048000010000002c0000080000048000016000001000001d000005c000007000003000000300000640000060000048000016000001000000d0000010000013000004400000b0000020000011000002c0000060000060000008000004400000b000002800000c0000008000016000000c000002000007800000a0000060000008000006c00000800000340000190000060000008
  | _ => 0

private def wordsT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x6400000a000001800001500000080000160000054000006000002c000010000005400000d000005800001c000000800001e000006c0000020000068000016000000000001b000006c00001b0000078000000000003800000d0000060000015000004c0000050000014000019000007000000a0000044000005000006400001c0000038000005000005800001900000180000040000050000013000003400001b000004400001a000000c0000140000044000009
  | 1 => 0x6c0000110000024000010000003800001c000005000000d000004c000013000001c000005000000800000c0000044000015000000800001e0000078000010000007800001e0000060000018000004c0000180000028000016000000c000016000000400001c000004400000b00000640000120000034000011000002c000019000007400000b000003c00000a00000340000130000020000010000001400000f000003c00001d000006c000016000002c000013
  | 2 => 0x38000012000000000000000000180000110000014000005000001c00001100000300000090000000000009000005800000f00000540000050000034000019000007400001b000002c00001d0000050000011000003400001b000006400001200000080000190000044000003000000c00001c0000028000011000000c00000300000740000070000068000007000000c00000200000480000130000074000002000004c00000b000000c0000100000060000009
  | 3 => 0x8000007000000c00001a0000054000010000003c000018000005800000d000007000001200000080000150000060000015000004400001a0000034000015000006400001a000006c00001d0000054000015000004c0000050000010000013000000c000006000001800001900000500000030000018000006000006c00000e000002000001a000003c00000a000006c00001a000006000001900000580000010000024000019000006c00001b
  | 4 => 0x0
  | 5 => 0x4400000d0000024000010000005c0000070000030000005000003800001d0000064000003000000800000a000005c0000040000040000017000006000000200000100000170000048000018000003800001c000006000000e000005c000018000000c0000160000038000013000002c000016000001800000e000004c00000b00000080000040000074000009000004c0000170000004000001000001800000d0000038000017000005c00000e0000070000007
  | 6 => 0x8000007000006c0000110000044000008000000c00000d000000800000c0000008000018000001800000e0000030000019000006c00000200000200000050000038000013000007800000f0000010000005000001c00001400000500000020000078000003000003400001c0000040000012000007000000d0000070000010000006000000a000003c00000a000000400000b000002000000a000003800000c000004800001d000003400000c0000020000008
  | 7 => 0x6c000011000000c00001a000001400000c000004c00001b0000014000009000000c00001c000002c000014000003c000008000000c00000e000002c000008000005000001c000007800001c0000064000006000000c00000c000004400000b000004400000b00000740000040000048000019000000000001d000001000001200000340000050000040000015000002c00001c000005c00001b00000200000160000028000002000000400001d0000068000003
  | 8 => 0x240000100000070000005000001800000e00000400000080000034000011000004c000004000005000000c000005400000500000480000160000078000009000004c00000a000003c0000120000058000009000006c000012000005800001b00000140000100000050000011000000000000c0000008000014000004400000000000640000190000044000001000006c000012000001c00001000000340000120000040000006000006c0000140000078000013
  | 9 => 0x0
  | 10 => 0x600000160000004000013000004c00001e0000008000005000005000001c000005c000010000002800001800000300000190000050000015000000c00000000000500000190000008000015000000000001000000200000140000038000014000004c000005000006c0000040000064000018000003800001b00000100000190000068000008000001c00000f00000780000140000030000006000004c00001d000004000001c0000038000003000005c00000b
  | 11 => 0x14000002000007800000c000002c00001b000001c000019000007800001a00000780000190000004000018000003c0000080000074000001000002400001e000001c00001e00000780000010000060000012000004000001c0000064000012000002400000400000540000080000068000010000002c000015000002000001a000000c000013000002000001a000001000000d000006c000005000002400001e000004400000100000580000150000004000004
  | 12 => 0x6800001d000005400001b000003400001c0000040000008000002400000b000001c000004000001c00000c000002400000b000002800001a0000044000009000005800001e000000800001a000000400001e00000380000130000014000010000005c000018000002c0000070000010000014000001c00000b000001c00000400000180000120000030000008000003800001e000006400001b000005c00001000000200000110000004000002000004c000003
  | 13 => 0x5000001e000006800001d000001000001a000002c0000090000034000019000005800001a000002000000c000002000001b000000800001e0000058000008000005c000006000004c00001e0000064000006000002400000a000001800000d00000140000100000048000002000005000001600000580000120000008000014000001c0000050000060000010000000c000002000004c00001a000006800001200000780000030000024000009000006000001b
  | 14 => 0x5c0000030000004000013000000000001a00000340000170000048000000000005800000b0000060000012000002800001a0000074000001000002400000f000004800000600000480000010000030000002000005000000d00000480000080000008000019000005000000a000001000000d000002c0000140000028000004000006400000600000780000140000040000015000004000001b000000800000c000004400001b000000400000f0000010000003
  | 15 => 0x100000050000008000001000001b00000440000130000000000001000007800000c0000050000006000001400000d000006c0000020000048000010000001c0000020000000000002000004c000012000005400000c000000800001900000480000080000014000002000004c000000000005000000500000080000130000038000009000005400000e00000780000140000014000013000002400000a0000004000016000000c000015000005c000009
  | _ => 0

private def wordsT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x3800000e000000c00001a0000034000004000001c00000a000006c00000b00000040000190000038000017000002800001a000006c0000020000048000000000006c00001a00000300000020000000000003000004400001b00000080000190000050000002000003c00001e0000078000001000001c00000f000007800001e000002c000008000003800001e000004c00001700000600000070000078000009000004c00001900000180000080000070000012
  | 1 => 0x640000040000014000005000004c0000070000074000011000000800001c000006400000f0000014000007000003c000008000002800001a000004400001b000003c000003000001000001a000000c00000c000000c000006000006800000f000004000000e000007400000c000002400000f000000c00001d000003000000900000340000090000040000015000003800001e000005c00000d000007400000f00000440000020000050000010000004c00001d
  | 2 => 0x0
  | 3 => 0x5400001b000006000001b000000c00001b000003400001d0000078000018000000c00000c00000700000110000044000007000000400000a000005000000e000004c0000070000020000010000000000001b000000c000016000005800001b000007400001a000000400000d000004000001d00000680000010000034000010000001c00000f000003c00000a000003000000e000001c000002000003000001c0000030000006000006c000005
  | 4 => 0x500000080000050000008000007400001d000001400001b000002000000c000003c00000900000140000160000044000007000004800001600000300000000000048000007000002000001600000000000020000004000012000002c00001d000005800001b00000780000120000058000008000001800001e0000048000016000005800001a0000030000008000007000001d000006400000300000700000040000050000011000001c000018000001c000015
  | 5 => 0x3c000006000006c0000110000010000010000001800000b000004c000006000001000000400000180000140000064000003000006c000002000004800000e000006400000500000440000020000014000014000001400000a000005c000018000003c0000110000030000001000003c00001c000005400000c000000400000f000003c00001d0000034000013000003c00000a000002400001800000400000100000028000015000006400001b000006c00000d
  | 6 => 0x5c000003000005800000f000007400001d000002000001000000380000040000008000002000000c00000000000400000170000064000003000006c000003000007400001300000200000030000054000011000000c00001c000002c00001d000004000000e000000000001b00000500000050000038000000000006c000014000000000001d000006c000012000004000001500000080000160000034000005000004800000f0000028000014000001000001e
  | 7 => 0x0
  | 8 => 0x4800000100000140000020000034000010000002000000b000000000000b0000010000002000002000001e000002800001a000001800001c000001000000d0000034000013000002c00001c000007400001d00000040000130000034000017000001c00000a000006400001700000780000070000020000019000005c00001e000002000000500000300000080000040000015000006400001c0000018000001000005c000011000006000000e000001000000a
  | 9 => 0x1000000e000004400000d00000640000000000014000009000005400000e0000000000009000005400000500000600000130000034000009000004c00001e000005800000a0000040000009000006000001e000005800000c0000064000012000000c0000160000058000011000006000000d000004c00001600000440000180000030000016000007400000900000080000160000004000008000002c000001000006800001700000740000050000040000019
  | 10 => 0x1c00000900000040000130000050000006000003400001a000002c000005000004400000b000003800001d000002800001a000003c0000080000028000003000004c000016000001c0000080000054000009000007800001200000740000060000064000012000006000000b00000400000060000068000018000002c0000100000078000010000001c00000f00000580000190000030000002000006400001b000004800001c000003c000011000005400000e
  | 11 => 0x6c00001100000380000120000018000000000006800001600000280000110000000000016000002800001a0000040000017000002400000b00000180000070000020000018000005800000b000004800001900000280000100000014000010000003c000011000000800001300000580000100000070000002000004c0000160000048000016000007800001400000240000060000040000008000003c000012000002c00001b00000740000040000028000019
  | 12 => 0x14000002000005400001b000006c000014000005c000011000001400001e000001400001d000003c000004000000800001e00000740000010000024000016000004400000b0000014000001000007800001a00000380000140000014000010000003000001a0000048000008000005400001e00000040000120000020000015000001c000008000000400000b000001c00000f000003c00000000000100000110000040000004000000000001e0000064000000
  | 13 => 0x3000000b0000074000018000002c0000180000004000006000005800001a0000018000008000000c000003000000800001e000001400000d000006000001c0000004000003000006800000d00000280000070000024000002000000400001c000003000001a000000800000c00000680000110000018000002000003000001a00000480000030000040000015000000c000002000005c00001700000380000140000030000002000000800000c0000060000006
  | 14 => 0x6c0000110000040000019000002400001a0000040000007000006400000a0000058000004000001c00000d0000068000012000004c000006000005c000013000000c000003000003800000600000240000150000044000007000004400000b0000064000012000001c000017000000000001d0000028000007000005c0000000000004000001000003800001e0000000000000000006000000d000005400000c00000400000190000050000012000000000001d
  | 15 => 0x1c000009000004400000d000003400001c000006800001e000001c00000b000001c000016000005400001200000400000170000040000017000005400000d000005c00001000000300000170000074000006000001400001d0000024000004000005400001e0000044000006000004c000001000003c0000110000018000013000007400001800000080000160000024000006000007800000d00000100000190000028000008000005000001e000002800001d
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | 2 => wordsT0B2 i
  | 3 => wordsT0B3 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 5 4 2 2 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN5P4K2
end

section
namespace WideSliceBlockN5P4K2
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 2) (Fin (2+1)) (Fin 2) (owner (show 4 ≤ 5 by decide)) := by
  apply block data 5 4 2 2 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 5 4 2 2 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 56 (words j) = true
    change ∀ k : Fin 64, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=32) (b:=32)
      (TensorFiniteWindows.join (s:=0) (a:=16) (b:=16)
      (TensorFiniteWindows.join (s:=0) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (8+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=16) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (16+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (24+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=32) (a:=16) (b:=16)
      (TensorFiniteWindows.join (s:=32) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (32+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (40+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=48) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (48+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (56+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 56 (quots i) = true
    change ∀ k : Fin 56, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=28) (b:=28)
      (TensorFiniteWindows.join (s:=0) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=14) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (14+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (21+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=28) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=28) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (28+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (35+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=42) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (49+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 5 4 2 2 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 56, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=28) (b:=28)
      (TensorFiniteWindows.join (s:=0) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=14) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (14+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (21+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=28) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=28) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (28+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (35+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=42) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (49+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 5 4 2 2 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 56, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=28) (b:=28)
      (TensorFiniteWindows.join (s:=0) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=14) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (14+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (21+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=28) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=28) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (28+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (35+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=42) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (49+k.val) from by decide +kernel))))
end WideSliceBlockN5P4K2
end

section
namespace WideSliceBlockN5P5K0
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x6daa
  | 1 => 0x4c0a
  | 2 => 0x6233
  | 3 => 0x182c
  | 4 => 0x38c6
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x40c18
  | 1 => 0xb0e11
  | 2 => 0x69d92
  | 3 => 0x75c82
  | 4 => 0x1eefb
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x4ee046
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x2
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x12c
  | _ => 0

def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x7000000a00000400000090000008000000000005c00000a0000054000004
  | 1 => 0x2c00000000000340000180000060000003000002c0000060000074000018
  | 2 => 0x60000000000006000001b000004c000008000001800001e000004c000002
  | 3 => 0x780000000000054000013000005000000a000003400001c0000044000012
  | 4 => 0x10000000000001400000e00000300000190000024000013000004400000e
  | 5 => 0x18000018000000800001c000000c0000010000040000007000003800001e
  | 6 => 0x30000019000003c00000e000002c000017000006c0000130000018000008
  | 7 => 0x0
  | 8 => 0x74000000000004c000004000005400001300000180000010000018000019
  | 9 => 0x50000000000001400001200000000000090000024000014000001400000a
  | 10 => 0x6c000000000007800000d000001c0000000000070000008000002c000000
  | 11 => 0x0
  | 12 => 0x40000005000004400001300000000000020000000000000000003400000600000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x14000000000005000000c000006c0000190000054000000000001800000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x40000005000006000001300000680000190000000000000000003400000600000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x340000060000078000001000002800001e0000000000000000007000000100000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x1c000008000001000001a00000640000050000000000000000006c00001600000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x3400000a000004400001500000300000190000000000000000007000000c00000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x5c00000d000006000000600000580000160000000000000000002400001c00000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x0
  | 4 => 0x5c00000d0000044000001000004c00000b000003c000000000002400001900000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x38000010000002800000d00000500000110000014000000000005000000d00000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x5000000e000002000001e0000044000003000007800001c000006000001700000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x0
  | 8 => 0x10000012000004c0000180000028000003000003800000300000440000110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0x6000000f00000400000140000070000018000000800001200000140000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 10 => 0x6000001e000001400000b0000058000005000004c00000d00000300000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x6c00000d000006c000002000006400000d000003c00000800000780000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 12 => 0x48000013000004400001d000004c00000c0000018000017000004c0000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x2000001e000005000001500000100000040000048000016000000400000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x8000002000007800001b000003c00000d000006c00000f00000080000190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x0
  | _ => 0

private def wordsT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x48000013000004c00001500000300000080000004000016000005800001a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x38000001000004400001b000000c000014000004800000f000006c0000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x1800001b000006800000a0000014000005000004800001b000000400000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x0
  | 4 => 0x50000016000002800000000000280000030000064000000000003c00000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x4000001e0000000000000000006400000c0000000000000000002000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x4000001e0000018000000000001400000a000003c000000000005000000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x2c000016000003c0000150000014000000000000c000006000001c000014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 8 => 0x6000000e000004000001400000700000050000024000013000006c000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0x100000160000010000013000004c00000a0000028000001000007800000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 10 => 0x580000050000070000002000006400001a00000200000050000014000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x0
  | 12 => 0x1c000011000005c000000000005c00000a0000048000000000005c00000e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x4c000018000005c000000000004c00001200000640000000000050000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x4000001e000006c00000e000005000000d0000060000011000002c000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x0
  | _ => 0

private def wordsT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x30000007000006c00000000000680000070000010000000000002000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xc000019000004c00000000000680000010000030000000000007400000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x4400001c0000008000000000001c0000030000074000000000001400000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x4000001e000000c00000b00000780000010000070000014000001400001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x4c0000130000078000009000002000000d0000050000016000005000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x4000001d000002400000c000001000000a0000058000013000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xc000018000006400001d000001c0000160000018000002000004400000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 7 => 0x0
  | 8 => 0x4800001a0000010000000000000800001e0000028000000000004800001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 9 => 0x58000012000001c000000000004400000a0000054000000000007800000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 10 => 0x50000016000000c0000030000058000019000002c000017000003800001b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 11 => 0x0
  | 12 => 0x0
  | 13 => 0x0
  | 14 => 0x0
  | 15 => 0x0
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | 2 => wordsT0B2 i
  | 3 => wordsT0B3 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 5 5 1 1 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN5P5K0
end

section
namespace WideSliceBlockN5P5K0
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 1) (Fin (1+1)) (Fin 1) (owner (show 5 ≤ 5 by decide)) := by
  apply block data 5 5 1 1 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 5 5 1 1 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 50 (words j) = true
    change ∀ k : Fin 64, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=32) (b:=32)
      (TensorFiniteWindows.join (s:=0) (a:=16) (b:=16)
      (TensorFiniteWindows.join (s:=0) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (8+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=16) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (16+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (24+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=32) (a:=16) (b:=16)
      (TensorFiniteWindows.join (s:=32) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (32+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (40+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=48) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (48+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (56+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 50 (quots i) = true
    change ∀ k : Fin 50, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=25) (b:=25)
      (TensorFiniteWindows.join (s:=0) (a:=12) (b:=13)
      (show ∀ k : Fin 12, test (0+k.val) from by decide +kernel)
      (TensorFiniteWindows.join (s:=12) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (12+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (18+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=25) (a:=12) (b:=13)
      (show ∀ k : Fin 12, test (25+k.val) from by decide +kernel)
      (TensorFiniteWindows.join (s:=37) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (37+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (43+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 5 5 1 1 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 50, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=25) (b:=25)
      (TensorFiniteWindows.join (s:=0) (a:=12) (b:=13)
      (show ∀ k : Fin 12, test (0+k.val) from by decide +kernel)
      (TensorFiniteWindows.join (s:=12) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (12+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (18+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=25) (a:=12) (b:=13)
      (show ∀ k : Fin 12, test (25+k.val) from by decide +kernel)
      (TensorFiniteWindows.join (s:=37) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (37+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (43+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 5 5 1 1 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 50, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=25) (b:=25)
      (TensorFiniteWindows.join (s:=0) (a:=12) (b:=13)
      (show ∀ k : Fin 12, test (0+k.val) from by decide +kernel)
      (TensorFiniteWindows.join (s:=12) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (12+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (18+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=25) (a:=12) (b:=13)
      (show ∀ k : Fin 12, test (25+k.val) from by decide +kernel)
      (TensorFiniteWindows.join (s:=37) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (37+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (43+k.val) from by decide +kernel))))
end WideSliceBlockN5P5K0
end

section
namespace WideSliceBlockN5P5K2
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0xf5b53
  | 1 => 0xd8d44
  | 2 => 0xae9ea
  | 3 => 0x2503
  | 4 => 0x305c
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x149102a
  | 1 => 0x10923cc
  | 2 => 0x68cb4d
  | 3 => 0x61f4ce
  | 4 => 0x17ed0ce
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x19347d2
  | 1 => 0xe0de69
  | 2 => 0x14bf3a4
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x37
  | 1 => 0x23c
  | 2 => 0x97
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x5dae
  | 1 => 0x62fb
  | 2 => 0x80c
  | _ => 0

def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x34000015000002c00000d000001400000d00000400000140000058000018000004c000015000004000000f000003c00001d00000700000130000050000010000005800000a00000240000130000024000018000000c00000c0000050000016000002000000f000000c0000080000038000001000006000000b000004c00000a000001c0000090000070000017000000400000d000000000000c000003c00001b000003400000000000040000090000038000004000002c000005000003c00000e000001400001100000180000040000000000014000002c00000d0000030000002
  | 1 => 0x1c00001c0000024000005000007000000d0000064000010000006000001d000004c00001b000006800000500000300000110000020000001000004800000f0000014000019000007800000e000005800001c000005c00000a000001c0000110000070000006000005c00000f0000064000015000002800000c000006000000900000140000050000024000018000002c00001300000040000150000014000010000005800000d0000064000003000003c000009000002800001e00000180000120000014000014000001800000c0000000000010000000800000d000000000000f
  | 2 => 0x74000017000001c00001c00000640000010000068000015000004400001b000002c000007000002c00001400000380000190000010000010000004000000c000006c00001c00000240000090000078000015000006c0000150000054000014000006000000e000004000000d0000014000013000001c000007000006c000008000005000000100000700000170000078000012000005800001a0000078000016000005800000700000700000120000070000001000000c0000090000054000001000000000001b000001800000d000004c000000000003000000d000001c000013
  | 3 => 0x28000009000004800000a000002c00000a000007400000d000001400001c00000440000090000074000002000007400001700000300000110000064000013000004000001600000740000100000004000009000004c000006000002800000b000006400000c000000c0000090000040000013000000c00000b0000008000007000006400001c0000000000000000001c00001d000004000000d0000064000002000003c000016000003800000f000003400001a0000068000010000003c00000e000004c000007000004c00000b000003000000500000280000050000034000009
  | 4 => 0x30000011000002c00000d0000044000009000000c000017000004c0000010000018000002000004800000d0000028000009000003800001900000480000160000020000005000005800000e0000060000014000004400000b000006000000e000006000000e0000064000015000003c00000d0000030000009000003c00001800000040000030000078000012000001c00001d000007800000900000440000050000068000012000006000000400000500000010000018000012000002000001800000580000060000054000001000002000001b000003400001e0000018000003
  | 5 => 0x5800001a000002000000100000640000170000000000016000004400001b0000014000000000006800000500000500000120000030000011000005400000c000000800001600000700000060000078000005000004c000013000000400001d0000018000013000007800000a000000000001500000140000110000040000000000004c0000000000048000011000005000000c0000060000019000006400001b0000058000002000003c00000f000003400000f0000004000008000002400001b000000800000100000540000020000074000019000007000001e000003400001d
  | 6 => 0x7000001300000280000090000008000017000005800001a000003c0000160000014000019000004000000f000004c00000e000003c00001d0000054000000000004c00000c0000060000006000000000000100000400000040000054000014000003800000300000080000120000038000016000007400001c000001000000a00000680000090000044000004000000c00000800000200000100000014000003000000400000b0000058000003000003c00000b000003800001a00000440000140000058000002000000c000000000001000001b00000640000160000078000007
  | 7 => 0x140000140000004000004000002c000008000001800001b000001400001c000006800000400000580000090000050000012000003c00001d0000048000012000006000000c000000000000e000003800001d0000040000006000002400000d0000030000007000004c000012000003400001c0000004000012000001000001b000001000000f000007800001200000400000160000060000008000006c00000c0000004000002000002c00000a000004c00001e0000078000018000002c00001e0000060000007000000400001e0000074000015000002800001c000000000001c
  | 8 => 0x0
  | 9 => 0x5800001a000000800000800000080000020000034000012000003c0000160000058000013000005000000b00000380000190000014000014000003c00000e00000600000040000028000016000001000001d000006800001b000007000000600000180000130000048000014000007000001d000004c0000040000004000014000000c0000120000054000019000003800001b000004400001100000040000030000040000004000001000000d000000c000013000005c000007000006400000d000004800001a000006000000f000006c00001e000003c000015000004400001e
  | 10 => 0x70000013000007800001b000006c000000000005000001d00000040000120000000000003000001400001a0000050000012000005c00001e000002800000300000000000060000020000019000005c0000000000020000017000000400001d000004c000018000002c000013000002800000e000006800001e000004800001000000140000020000000000000000006c00000a000003400001c0000078000015000004800000e000005c0000120000070000019000002c000002000005c0000070000050000017000005000000f000007800001d0000060000002000005800001a
  | 11 => 0x1c00001c000007800001b0000000000009000006800001e00000000000000000018000007000004000000f0000030000011000006c00000f00000780000160000028000003000004800000d00000600000190000010000000000006c000008000006c000008000000400000c0000034000003000007400000e000003400001b000001400000f0000044000004000002000000b000003c00000c00000380000000000064000009000000400001b000002c000003000002c0000020000018000012000007400000e0000014000019000006c00001500000500000030000028000013
  | 12 => 0x60000003000005800001a000000c000012000001800000f000001c0000020000030000004000001400001a00000100000100000030000011000001c000003000003c0000160000024000002000005c000016000004c00001200000500000160000010000017000004000000a000007800001b00000200000070000040000011000007000000600000480000110000040000016000001800001600000600000110000024000010000001c0000020000028000009000002800001e0000034000008000006800000f000004400000c0000018000005000001000000b0000048000014
  | 13 => 0x0
  | 14 => 0x140000140000040000002000005800000e0000050000006000002800001900000780000030000018000019000005800001a000005800001a0000014000006000003400001e000005400001c000003c0000110000024000015000006c000008000004c000018000006c00001000000380000180000070000006000001c00000a000004000000900000600000020000000000000000000800000c000004000001a000001c00001a000000400001600000540000000000074000019000001c0000150000018000010000001000000b000000c00000d0000038000013000002c00001e
  | 15 => 0x3800001900000640000070000068000004000002400001000000240000070000034000006000007000000300000700000130000034000015000006c000003000002000001d000005c000015000005c000014000004800000a000003c0000010000070000006000004000001a00000000000050000034000007000005c0000000000018000000000002800001a000006400000f0000058000011000005400000700000440000170000010000019000007000000b000005000001d000006c00001300000080000050000060000009000005c0000190000040000015000006800001c
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x2c00000d0000044000006000005400001a000002000001e000004800000e000001c00001a000006800000500000440000060000028000009000000400001000000600000080000014000012000002400001d00000540000010000038000003000004000001e00000540000130000060000017000003c00000f000004800001a000000c00000b000003c0000090000070000017000001c000014000002400000e000005c00001d00000300000180000054000004000001000000c0000054000001000004c0000090000064000004000004000000500000100000120000054000014
  | 1 => 0x380000190000040000002000001c000013000003400000a000001800000f000005c000013000004c00000c000006c00000f00000000000000000030000015000002c000000000000c00001e000001800000c0000000000017000002000000f0000000000000000006000000b000001800000f000000c00001a0000078000016000000400001a0000000000000000002000000b000007000000d00000700000050000014000017000003800001700000700000120000070000016000000000000000000240000150000060000012000000400000400000780000150000040000015
  | 2 => 0x500000120000024000005000006c00000300000200000080000004000012000000800001a0000000000000000001c00001c000000c00000c000001c00000800000680000150000054000002000005000000300000700000010000034000005000003c00000100000740000160000010000010000007800000300000740000190000030000007000001400000300000480000110000028000008000002000000b0000024000006000002c00000b00000680000160000000000000000001000000c000000000000a000000800001a000005800000000000040000190000030000012
  | 3 => 0x5800001a000001c00001c0000040000004000007000000b000006c000015000003400001d00000640000060000008000008000000c00000c000005800000b0000004000015000004400001800000300000120000070000016000006400000c00000380000030000038000008000004400000e000003c00000a000004c000015000002c0000160000020000018000003800001b0000014000003000000400000f000005c000003000002000000d0000058000010000001000000c0000008000006000004c00000800000000000140000050000005000001c000000000006800000c
  | 4 => 0x54000016000003c00001d000001c00001c0000020000009000001800000f000007400001a000001000001b000006400000700000100000100000038000018000005000001c00000600000040000074000013000006c00000c000004400001c000006800000a0000034000016000006400000e000007400001b00000740000090000024000005000003000001200000140000030000070000014000003400001d0000010000017000003000000e000005400001d000006c0000130000004000003000003000000f000004400000f000003000001a000004400000b0000038000011
  | 5 => 0x7800001b000007000001300000400000010000024000001000006c000015000002c0000060000078000001000002400000500000340000150000058000002000001800001d0000038000018000001400000f00000480000030000050000016000000800001b000001c00000b000001c00000900000000000050000078000005000005c0000140000074000007000004400001100000480000150000024000002000002c0000110000064000018000004c000015000002400001b000003800000b00000100000030000070000006000003000001300000580000090000064000000
  | 6 => 0x0
  | 7 => 0x240000050000074000017000007400001d000004800000d0000040000009000002400000c000002c00001400000140000140000000000000000004000001c000006400000000000100000090000020000010000000000000a00000340000050000000000000000002000000e00000080000050000004000013000002800001c0000054000013000004400000400000000000000000000000012000004400000b0000058000019000004400000400000140000130000020000018000007800001c000001c0000130000034000017000007000000a00000140000170000018000011
  | 8 => 0x340000150000000000000000007800001500000380000170000020000014000003800001e000001400001a00000000000000000024000005000005800001200000100000010000024000018000003800000a00000580000170000034000005000003c00000100000740000160000010000010000007800000300000740000190000030000007000003c0000090000014000003000007000000a00000580000040000040000008000001800000700000440000150000004000003000004c00001a000007000001900000440000090000018000009000004800000b0000000000001
  | 9 => 0x740000170000018000018000004000000d000005c00000a000006c000015000004c0000050000028000015000000c00000c0000050000012000000800000100000440000100000028000005000004800001b000002c00000200000580000120000050000016000000400001c000003800000c000000c00000e000005000000a0000038000009000002000000b0000014000003000001c000008000005c00001d0000050000019000002c00001c000004400000d000002800001e000002800001e00000040000110000048000005000000000001c000002c0000080000048000006
  | 10 => 0x64000007000004800000a0000044000008000001c00001e000004c000001000006800000f00000780000010000044000006000003000001100000780000140000048000016000001c00000d000004c00000e000004c00000d0000058000012000004800001a000005c00001d0000058000019000006800000c000000c00001d00000240000170000054000019000006400000f000005800000a000003c000008000007400001d0000038000009000005400000b0000018000012000002c00000200000340000010000010000014000003000001700000700000130000004000017
  | 11 => 0x0
  | 12 => 0x5c00001e0000040000002000005c000018000001800000e00000080000050000040000004000000400001e00000040000040000044000006000002c000015000004000001a000006000000c0000018000009000003800000b000000c000019000004000001e0000048000003000000400001a0000064000004000002c00000e000000c000012000003800001b000000400000d0000028000012000006c0000070000030000006000004400000a000004c00001a000007000001600000740000190000024000010000005c00000500000540000040000038000018000002800000c
  | 13 => 0x6c00000f0000000000000000004400000f000002800000c000004c0000010000028000011000002000001700000600000030000008000008000004c000002000005400000e000003c0000010000014000006000007400001d0000074000004000000c000019000005400001c000001c00001e000002000000f000005000000500000040000140000060000002000003800001b000001800001d00000640000190000038000010000001400000f000003400000100000680000100000000000000000003c000004000002400001e0000030000011000004c0000040000018000004
  | 14 => 0x24000005000007800001b000001c0000110000054000018000001800000f000000400000e00000300000130000060000003000002c00000d0000028000014000006400000f0000060000019000004c0000100000050000015000005c00001500000500000160000004000015000001c000002000004800001d000003c00000500000780000050000060000002000004c00001e0000034000019000000c000016000001c00000e000003c000008000002400001800000440000140000058000004000002c00001d000007800000a000003000001d0000018000003000006c00000b
  | 15 => 0x2c00000d000006800000b000002400000b00000100000050000054000006000007000000d000001000001b000005800001a0000024000005000004800000b0000054000001000002000000e00000300000060000058000005000004400001c000006c000008000005c000007000001c00000c000007800000c00000140000050000070000012000006400000f000003000000100000380000100000044000011000003000001b00000580000040000050000017000002800001e000006c000013000000400000d000002c000007000004000001c000005c00001d000001c000005
  | _ => 0

private def wordsT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x64000007000006800000b000006c000005000000000001900000040000120000060000000000001c0000180000034000015000002c00000d0000030000008000000400000f000002400001e0000050000012000005000001e000006400000c0000074000004000006000001e0000014000002000006c00001a00000440000080000054000014000006800001c0000014000003000003c000007000000000000c000004400000900000740000000000000000016000003c00000e000005400000100000440000190000078000000000000800000b00000480000030000038000005
  | 1 => 0x5000001200000380000190000028000005000005c00000100000340000110000060000005000001400001a0000054000016000002c00000d000004c00001c000002800000f000000c0000010000020000019000005000000f000003800000f000006000000e0000020000019000003c00001a000005800001300000240000180000048000014000002c000013000001c00001d000004400001a00000500000000000048000004000007000000c00000740000160000048000017000006400000d000002000000e0000020000008000005c00000700000500000070000028000002
  | 2 => 0x4800000a000003c00001d0000030000010000000000001200000700000080000054000000000002800001500000040000040000018000018000005800001e000004800000b0000034000018000003400000e00000640000070000060000001000004800001a000005800001d000007400000c000004c00001d000000c000003000003c0000010000040000016000005000000c0000054000011000002400000200000340000190000010000018000006c00001b0000054000001000003c00000e000007800001e00000280000120000074000003000000c000001000006800001d
  | 3 => 0xc00000c0000064000007000000c0000160000054000012000001c000002000006400000e000004c00000c000001400001400000100000100000030000005000003400001c000002000001e0000070000011000006c0000030000050000010000003400001100000780000040000050000019000000400001100000640000010000050000017000000800001a000005c000014000007400000200000380000050000038000005000006800001b000002c0000070000034000008000004c00001a000005c000003000003800001e00000080000180000058000014000007400000a
  | 4 => 0x0
  | 5 => 0x64000007000001c00001c000002c0000100000014000002000001400001c0000054000018000004c00000c0000064000007000007800001b000004c00000e0000010000018000004c000001000001000000a000000400000d000002800000b000006400000c000000c00000c000007800001d000001400000200000340000110000028000016000004c00001e0000058000007000004c00000f000004800001d000000800001e0000024000011000005c00000c000006400000d0000068000010000004800000e0000078000013000005400000800000500000030000044000004
  | 6 => 0x1c00001c000003c00001d0000050000003000003000001400000680000030000008000008000000400001e00000740000170000038000019000005c0000170000028000005000000000000b000002c0000190000044000012000002400000d0000030000007000004000001c000003c00000b000002c0000140000050000018000002c000000000002000000b00000240000180000018000000000003000000e000002c0000100000000000001000001400000c000005c000007000001c000015000006000001b00000540000100000014000015000003000001e000003000000a
  | 7 => 0x28000009000006800000b00000540000070000058000008000004800000e000003c000019000001800001900000000000000000054000016000002800000b00000780000170000054000019000003000000d0000028000002000006000000e0000054000014000003000000a000002c000003000003c000016000004000001b000007800001100000140000030000030000001000003c00001d000003000000f000003c000009000001400000100000140000130000048000017000001400000f000002000001a00000740000020000018000007000003c0000060000030000005
  | 8 => 0x5c00001e000004c00000e000004c000013000003c000010000000c000017000005c00000a000001000001b000003c00001d0000054000016000006c00000200000300000170000008000015000001400001e00000280000010000054000014000004000001e000002000001e000006c00000d000000400000c00000380000060000064000012000002c0000130000028000006000003c00000500000340000170000050000009000000c00000e000002000000b000000800000600000700000160000064000019000007400000f000004c00001200000480000060000004000013
  | 9 => 0x0
  | 10 => 0x6800000b00000700000130000008000010000004c00000d000003c0000160000054000017000001c0000180000050000012000006c00000f0000044000009000000c00001a000000000001b000001c000017000003c000011000001c000011000000800001b000007800001c00000140000040000078000011000005000000800000080000010000028000006000000800001a000006000001a000000c0000060000014000002000007000000800000240000050000054000001000005c00000700000780000130000038000008000002c0000030000014000014000004c000003
  | 11 => 0x54000016000003c00001d000001c00001c0000020000009000001800000f000007400001a000001000001b00000540000160000018000018000001400001a0000068000011000000800001c000000c000003000002400001a000006800000a00000180000130000030000019000002c000002000006800000d000002400001e000006800001b0000014000003000005c000014000004800000e000001c00001b0000030000011000006c00001d00000540000140000070000016000005000001d0000024000009000000c000018000004800000400000100000160000038000012
  | 12 => 0x6800000b00000080000080000040000012000000c000006000006c00001500000300000020000030000013000003800001900000500000120000040000005000006000000b0000060000009000007000001d0000038000006000000400001d000000400001d000005c00001c0000050000007000004000000c00000500000010000058000004000000800001a000002000000b000002000000e000004800000e000001000000b000006c000011000005c0000000000070000016000001400000f0000024000012000002c0000040000034000004000002000001d000000000001c
  | 13 => 0x4800000a00000340000150000064000009000006400001b000004400001b000001800001b0000020000017000000c00000c0000050000003000004800000e000006400001900000580000020000010000010000004800000f00000700000060000050000016000004c00000d000000c0000000000034000012000006c00000b000001c00000d0000018000010000006400000f0000034000004000000000001d000005c00000e00000540000000000000000011000006400000d0000004000003000004800001d000000800001b000005c00000800000180000190000010000000
  | 14 => 0x50000012000000000000000000200000120000030000002000007400001a0000030000008000005800000900000000000000000054000016000005c0000110000060000016000006c00000b000006c00001d000005c000011000006000000e000004400001c0000024000009000003000000c000003c000002000000800000d0000078000015000003800001b00000280000060000010000011000001800000e000004800001500000100000100000048000018000002400001b0000054000001000001000000500000400000050000010000013000004000000e000003c000010
  | 15 => 0x600000030000064000007000007800000d000003c0000110000020000014000004c00000a0000020000017000005800001a00000680000190000058000000000001800000b0000000000018000000000000f000006c000012000000800001b0000050000016000000c0000100000078000015000002c00000b000001c000011000006c00000600000140000030000000000000000005c0000140000024000010000001c0000140000030000018000006c000001000001000000c000001000000c000004c00000d00000040000020000000000005000005c00001c0000004000015
  | _ => 0

private def wordsT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x300000110000040000002000000000000b00000480000100000000000000000007000000c000005c000008000007800001b00000180000140000048000011000006000001c000005000000e000006c00001d000005400001500000380000030000000000000000002c00001b0000068000003000003400001e0000018000017000006400001e000003c000009000001c00001d000005c00000b00000540000130000014000014000004c000019000000400001d00000540000010000020000018000007800001c00000580000130000018000003000002400001b000001400000d
  | 1 => 0x0
  | 2 => 0x7000001300000180000180000070000009000002800000d000006000001d00000180000110000030000013000006c0000040000034000015000003c00000c0000004000018000000c00001600000780000120000054000016000000800001b000002800000b000005000001500000200000180000008000001000003c000013000000800000e000003c000009000003800001b0000020000018000003c000015000005000000b00000080000090000038000018000005000001d000000c00000900000080000070000030000008000003c000019000002800001a000004000000d
  | 3 => 0x280000090000024000005000005c00001900000080000070000008000005000006c000016000005000000b000000800000800000280000090000074000007000004400000c0000054000008000000800001b0000000000000000006000000e0000030000007000000800001b000000400001d000006800001c000001800000e00000080000190000030000001000003400000e0000078000013000003800000c000002c000012000007800001b000002c0000190000054000001000001000000c00000780000120000050000018000003c0000030000020000002000006000001a
  | 4 => 0x5c00001e000006c00000f0000074000010000002000000b0000040000009000005400001a000003000001300000540000160000054000016000001c0000110000014000016000002400000c000006c00001c0000034000003000002800000b000004000001e000002400001d00000540000000000074000002000000c00000f000004800001d000006400000f000005000000c000004c000016000004c000006000001c00001e000001c00001e0000068000004000004c00001a000001000000c00000140000010000014000005000006800001000000700000100000038000009
  | 5 => 0x4c00000e0000024000005000002000001e000006800000b000007400001a0000050000007000000800001d000005800001a000002000000100000080000020000014000011000000400000c0000014000012000000c00000f0000034000005000000800001b000004400000d00000640000170000024000015000006c0000090000068000005000007400000500000000000000000070000017000003c00000600000580000170000050000009000003800000c0000070000016000002400001b000002400001c000003400001e00000100000040000024000017000003000000f
  | 6 => 0x4800000a000000c00000c0000070000005000006800000a000006000001d000006000000700000740000020000038000019000001800001800000080000180000074000014000006400000a000004c00001a0000004000006000000c000019000004400001c000002000000f0000010000017000002c00001300000600000190000020000007000000c000008000003c0000090000028000000000005000000d0000020000006000000000000c000007400001400000200000180000070000016000001c00000e000003000000a000004400000a000005000001a0000000000008
  | 7 => 0x0
  | 8 => 0x640000070000008000008000007400000b000007000001c0000018000009000007000001d0000018000005000002800000900000700000130000010000013000007000000a000001400000a0000004000008000000c00000200000580000120000050000016000000400001c000003800000c000000c00000e000005000000a00000380000090000078000012000004800001100000080000190000030000011000005c00001a000003c0000010000014000002000004c00001a0000018000012000001400000600000180000120000018000010000003400000d0000050000012
  | 9 => 0x6800000b00000540000160000008000012000002c00000e0000034000016000003000001c000005400000e000002c00000d000001c00001c000005800001a000000c0000120000058000018000000c0000170000060000002000002000000f00000580000120000078000000000002c00001b0000074000011000000000001e000006400001b0000054000019000005c000014000002c000010000002c00000a0000058000013000005800001300000080000110000004000003000006000000a0000070000016000001000001a0000048000009000006c000013000003c000008
  | 10 => 0x300000110000018000018000005c00001c00000540000100000074000005000007400000e000003800000c000005800001a0000050000012000001c000002000004c000010000004c0000020000014000001000002c000009000004800001a0000034000005000001000001a00000200000130000050000019000005c000013000006c00000e000000400000d0000070000017000004c000019000003c000005000004800001e000003c0000090000038000005000004c00001a00000400000110000014000000000002c0000150000078000010000000000001d000004c000001
  | 11 => 0x28000009000004c00000e00000040000030000060000000000002c00000b00000080000100000038000016000005800001a000003c00001d0000030000017000000c00000c000003800001e000002c000017000004000000a0000030000007000002800000b000004c00001b000000000000400000740000120000018000000000002c0000000000058000007000003800001b000000c000015000002400000000000140000080000064000018000006c00000d000007800001c0000054000001000000c00000d000000c0000030000070000016000005c000016000006c000018
  | 12 => 0x28000009000000c000018000001000001e00000540000100000038000004000005000000e0000008000002000005000001200000200000010000064000004000003800001900000600000100000028000004000005c00001a000004c000018000006000000e0000028000012000004c00001700000380000100000010000012000003000000a00000700000170000014000003000004800000f000004000000600000680000110000024000016000004400000a000004c00001a00000300000050000014000015000002400001a00000200000100000078000004000001c00000e
  | 13 => 0x28000009000006400000c000006000000200000540000180000048000010000005800000e000005c00001d000004c00000e000003000001100000600000190000070000016000005400001d0000040000008000004c000011000002400000d0000000000000000006c000018000007800000d000003c00000600000680000110000014000006000005000000c000006400000f000000c00001d000004c0000120000060000008000001400001e000006800001a000004c00001a00000040000030000014000009000004c00000100000640000100000010000005000001400000b
  | 14 => 0x54000016000000800000f000003000001c000002c000018000006c000008000007400001c00000600000100000050000012000000c00000c00000780000190000074000015000004c00000d000004000001a000007000001b000004c000018000005c0000100000054000003000005c00000e000002800000f000002c00000c0000064000011000001800001000000780000120000050000000000002400001a000004000000c0000000000018000006c0000090000058000004000002c000002000006c00000d0000000000011000004400000c000005c000000000004c000004
  | 15 => 0x0
  | _ => 0

private def wordsT0B4 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x4000001600000280000090000044000018000001400001b00000540000010000040000018000006c0000130000044000006000000c00000c00000200000020000038000015000007400001400000140000040000070000015000004400001c0000010000017000001c0000020000050000002000000c00000500000700000010000040000004000001c00001d000003000000100000480000060000070000009000006000001100000400000170000058000007000000c000009000006c00001300000580000000000014000012000002000001b0000000000010000000c000017
  | 1 => 0x60000003000007800001b000002c0000150000034000010000001800001e0000038000013000004400001d0000024000005000005c00001e0000030000016000001c000006000006000001e00000600000020000020000001000000c000019000000800001b0000048000007000000800000c0000034000004000001400001c00000440000130000014000003000004c00001e000000000000b00000180000110000078000000000004c000010000004800000e0000030000005000001c000015000006800000b0000040000014000004c00000f000007400000e000004c000019
  | 2 => 0x400000020000028000009000006000000a000001c00001e0000028000008000004400000f0000020000016000002c00000d00000100000100000064000014000003000001c000004c000010000004c00001e000006c00000f000000400001d000006000000e0000048000001000005400001c000003c000004000003800000f000000800001d000003c00000900000280000060000054000015000003800000b000001c000019000006400001b000002c000012000005000001d00000080000060000008000014000006c0000110000064000019000000800000c0000034000018
  | 3 => 0x40000002000007800001b000004c00001500000340000000000034000011000003800001d000006c000003000005c00001e000005800001a0000008000018000004800001e0000070000005000007400000e000002400001700000100000170000034000005000006000001e0000034000010000001c00001a000004400001b000000800000f00000480000110000044000004000006800000f0000004000004000005000001c000002400000d000000c00001a000003c00000e000006c00001300000440000090000008000008000001000000b00000100000190000004000001
  | 4 => 0x300000110000040000002000006800000d000004c00000e000004c00001400000740000170000004000000000004c00000e00000280000090000068000015000000c000008000004c00000300000180000170000054000005000002800000b000000400001d000004c000015000004c0000140000000000012000003c000012000006c00000a000005c00001400000700000170000054000014000001400000100000600000190000030000003000003c00001c000005c000007000001000000c0000060000004000001000000c0000010000015000004c000013000000c00000c
  | 5 => 0x0
  | 6 => 0x5c00001e0000010000010000002000000d0000004000006000007400001a000004c00000b000005000000b000006c00000f0000024000005000000c000008000003c00000100000300000170000050000016000005800000f0000034000005000000c000019000001800001c00000540000010000034000016000005000000f000003400001d00000140000030000078000012000000c00001b000000400001d000006c000008000002800000d000000c00000f000001c00001500000040000030000028000000000005800000b0000074000001000000000001b000001c000002
  | 7 => 0x1c00001c0000024000005000007000000d0000064000010000006000001d000004c00001b000006800000500000000000000000014000014000006800000a000004000000400000140000030000064000009000006800001e0000070000006000000400001d000002c000007000004400000f000007800001e00000140000150000018000016000004800001100000280000060000028000002000001c0000020000014000006000006800001d00000540000000000044000014000003c00000e000002c00001b000002c00000b000005000001d000003000001d000001800001a
  | 8 => 0x380000190000070000013000005800001e00000480000120000028000019000005000000c0000000000000000002c00000d00000100000100000064000014000003000001c000004c000010000004c00001e000006c00000f0000000000000000004400001c0000078000007000006400001d00000180000110000014000009000006c000005000000400000d0000044000004000004000000900000500000180000054000016000006000000c000007400000400000200000180000000000000000001c000006000007400000e000004800000a00000340000060000024000006
  | 9 => 0x8000008000006c00000f0000008000019000003800000c000003c000016000006c00001e000005c00000800000240000050000044000006000004800000a000006400001a000004800000e0000064000010000003800001b0000030000007000001c000011000005400000d0000030000008000004400000f000006c00000d000004c000015000006c00000a000003800001b000006800000a0000048000010000003000001c0000018000011000005c00000e0000074000019000004c00001a000001800000f000002800001b000001c00000d00000440000010000040000016
  | 10 => 0x70000013000000400000400000380000070000068000014000003000001e000003c000007000001c000018000007400001700000300000110000064000013000004000001600000740000100000004000009000004c000006000002000000f000006800000a000004400001d00000680000010000038000015000000c000017000001000001e000006800001c00000740000050000078000019000001800000a0000008000012000003c000010000004800001b000001000000c000002800001e000004c00001c000001000000a00000080000050000024000013000004c000011
  | 11 => 0x30000011000001400001400000640000130000040000013000004400001b000005c0000150000030000013000003c00001d0000064000007000005c00000a0000000000014000001800000b000006400000000000180000190000010000017000006400000c0000040000018000006c000000000006000000700000680000060000004000018000001c00001d0000024000018000005000001b0000010000011000005800000c000002800001500000300000120000000000000000001400000f000000000001c000004800001100000300000000000024000008000003c000007
  | 12 => 0x300000110000054000016000003800000d0000008000009000003000001e000004c00001600000700000030000070000013000003c00001d0000064000007000000800000c000006400001000000080000050000040000016000006c000008000004400001c000004800001100000580000060000050000004000005400001d000002c000017000002000000b00000100000150000078000004000000c000011000004800001200000540000080000024000014000005000001d0000000000000000000800000f00000680000040000038000019000004400000f000001c00000f
  | 13 => 0x20000001000007000001300000040000060000008000005000005c00000b00000100000160000030000013000004c00000e000002c00000d0000064000017000000000000f0000050000010000002c000000000005000000b000000400001d000002000000f0000020000009000005c0000080000034000013000000800000c00000600000110000044000004000004000001600000500000120000040000014000005000000c0000044000016000004400000f000004c00001a000001c00001500000140000180000058000009000006c000010000005400001b000005c000007
  | 14 => 0x80000080000008000008000006400000f0000004000010000004400001b000002800000b0000074000002000004000000200000500000120000064000012000005000001000000200000100000038000013000002c00001c00000340000050000074000004000007800000f00000280000120000060000011000006000001000000400000020000070000017000003c0000090000004000007000000c000000000003000000d00000740000080000024000019000006c0000130000034000008000003000000e000005c000000000004000001a0000050000018000004c000009
  | 15 => 0x5000001200000100000100000034000001000006000000f0000050000013000002c000010000006800000500000140000140000054000016000006800000800000600000170000064000003000005000001d000002800000c000006c000008000006800000a000003000001c0000044000019000006400000d00000500000150000048000016000005c000014000005c0000140000038000018000006c000004000000000001b000000800000a000004c000005000005c00000700000700000160000060000002000004000000d0000030000015000006400000e000003400001b
  | _ => 0

private def wordsT0B5 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x0
  | 1 => 0x0
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | 2 => wordsT0B2 i
  | 3 => wordsT0B3 i
  | 4 => wordsT0B4 i
  | 5 => wordsT0B5 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 5 5 2 3 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN5P5K2
end

section
namespace WideSliceBlockN5P5K2
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 2) (Fin (2+1)) (Fin 3) (owner (show 5 ≤ 5 by decide)) := by
  apply block data 5 5 2 3 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 5 5 2 3 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 70 (words j) = true
    change ∀ k : Fin 82, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=41) (b:=41)
      (TensorFiniteWindows.join (s:=0) (a:=20) (b:=21)
      (TensorFiniteWindows.join (s:=0) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (10+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=20) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (20+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (30+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=41) (a:=20) (b:=21)
      (TensorFiniteWindows.join (s:=41) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (41+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (51+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=61) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (61+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (71+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 70 (quots i) = true
    change ∀ k : Fin 70, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=35) (b:=35)
      (TensorFiniteWindows.join (s:=0) (a:=17) (b:=18)
      (TensorFiniteWindows.join (s:=0) (a:=8) (b:=9)
      (show ∀ k : Fin 8, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (8+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=17) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (17+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (26+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=35) (a:=17) (b:=18)
      (TensorFiniteWindows.join (s:=35) (a:=8) (b:=9)
      (show ∀ k : Fin 8, test (35+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (43+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=52) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (52+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (61+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 5 5 2 3 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 70, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=35) (b:=35)
      (TensorFiniteWindows.join (s:=0) (a:=17) (b:=18)
      (TensorFiniteWindows.join (s:=0) (a:=8) (b:=9)
      (show ∀ k : Fin 8, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (8+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=17) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (17+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (26+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=35) (a:=17) (b:=18)
      (TensorFiniteWindows.join (s:=35) (a:=8) (b:=9)
      (show ∀ k : Fin 8, test (35+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (43+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=52) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (52+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (61+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 5 5 2 3 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 70, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=35) (b:=35)
      (TensorFiniteWindows.join (s:=0) (a:=17) (b:=18)
      (TensorFiniteWindows.join (s:=0) (a:=8) (b:=9)
      (show ∀ k : Fin 8, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (8+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=17) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (17+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (26+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=35) (a:=17) (b:=18)
      (TensorFiniteWindows.join (s:=35) (a:=8) (b:=9)
      (show ∀ k : Fin 8, test (35+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (43+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=52) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (52+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (61+k.val) from by decide +kernel))))
end WideSliceBlockN5P5K2
end

section
namespace WideSliceBlockN6P4K1
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x78229
  | 1 => 0xe86d8
  | 2 => 0x4e15c
  | 3 => 0x33aa2
  | 4 => 0x7ce59
  | 5 => 0x7897e
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x93c557
  | 1 => 0x19426a1
  | 2 => 0x79ab88
  | 3 => 0xb0137a
  | 4 => 0x17ac1c7
  | 5 => 0x1e8fa33
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x695ef
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x1a4
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x2bcb
  | _ => 0

def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x2400001e000004000000c00000000000180000004000015000003c000000000006c0000050000070000019000001000001100000400000060000054000005000003000000f000000c000008000006c000009000001000001000000640000020000010000009000000c00001900000700000120000064000005000005400001a000004c000004000001800000000000540000030000060000018000004c000009000006800000e000006c0000020000010000006
  | 1 => 0x200000060000070000015000000000000b000006400001d000000c00000000000600000010000048000005000002400000f000001400001d0000060000013000006c00001a0000078000012000005800001c000002400000500000700000010000008000014000004400001c00000380000090000070000012000006800000d0000064000002000001400000e0000008000012000002400001e0000044000014000005000000e00000680000170000024000019
  | 2 => 0x3800001a000004800001d000000000001b000001400000c0000034000000000002c00001900000400000010000020000003000000400000c000002c00000a000006000001e0000018000010000005c00001200000200000010000048000019000004c000004000005800001200000240000080000048000010000007800000f00000140000130000004000009000004c000010000004400001d00000780000170000034000017000005400001a0000028000013
  | 3 => 0x70000015000001400001b00000000000170000028000018000006800000000000580000130000004000002000004000000600000080000180000058000014000004400001d0000030000001000003c00000500000400000020000014000013000001c000008000003400000500000480000100000014000001000007400001e0000028000007000006400000800000080000120000074000002000005000000c000006800001500000280000070000020000003
  | 4 => 0x5c000019000000c00000a000000000001400000180000020000070000000000001c00001e000003400001a00000580000100000068000002000001c00000c0000010000005000000400000d0000024000003000005800001a000000c00001e000007400000b00000380000030000044000016000000c00000d0000014000012000001800001d0000068000011000007400000d000004800000f000000800000a000005c00001c000003400000a0000044000004
  | 5 => 0x1400000b000004c00001900000540000190000060000002000000400000c
  | 6 => 0x54000008000006c00001c0000000000019000005c000012000001000000000000040000160000060000011000002400000f000001400001d0000060000013000006c00001a0000078000012000005800001c000002400000500000700000010000008000014000004400001c00000380000090000070000012000006800000d0000064000002000006400001d0000008000012000002400001d0000058000018000006c00000e00000540000110000018000004
  | 7 => 0x5000000f0000020000006000000000000c000004000001a000005c0000000000074000012000003800001c00000580000100000068000002000001c00000c0000010000005000000400000d0000024000003000005800001a000000c00001e000007400000b00000380000030000044000016000000c00000d0000014000012000001800001d000004c000004000007400000d00000140000110000070000007000003c000019000005c000010000006000001b
  | 8 => 0x200000060000070000015000000000000b000006400001d000000c00000000000600000010000048000005000000400000c00000100000110000034000009000000c00001b0000060000002000007800000a000000400000400000280000070000038000010000006800000a00000140000010000028000002000006c00001d000005000000e00000100000050000058000008000007400001c000005800000800000440000150000040000011000005c000019
  | 9 => 0x0
  | 10 => 0x10000003000003800001a0000000000015000007000001e0000044000000000003000001000000240000120000050000017000004800001e0000030000019000007400000d000003c000009000002c00000e00000500000120000048000019000004c000004000005800001200000240000080000048000010000007800000f00000140000130000008000012000005800000c0000038000004000005c000004000003c00001c0000050000016000006c000015
  | 11 => 0x4c000016000005000000f000000000001e0000024000003000002c000000000006800000e00000100000080000008000018000002000000300000680000120000018000017000004400000400000740000140000008000008000003c00001a0000054000018000002000000f000005c000011000003c000003000006400001c0000078000015000006c00001a000001400000e0000010000000000004000000b000007400001a00000000000120000044000013
  | 12 => 0x6000001200000580000010000000000002000003400001900000240000000000028000003000005c00000f000006c00000e000003c000019000002800001a000004c00001000000700000170000010000016000006c00000f000005000000e0000070000001000005400001400000280000020000050000004000005c00001b000002400001c000005000001900000340000180000048000000000000c00000d00000200000010000000000016000002c000013
  | 13 => 0x280000070000038000010000006800000a00000140000010000028000002000006c00001d000005000000e000005000001900000700000040000014000002000003400000c000004c0000170000044000003000001800000c
  | 14 => 0x0
  | 15 => 0x7400000e000006000001200000000000050000044000010000001c0000000000064000017000002c000016000000400000c00000100000110000034000009000000c00001b0000060000002000007800000a000000400000400000000000000000054000018000001400001c0000018000008000004800001d000006800000a000001800001d000001400000e00000080000120000008000014000001c000001000000400000a000001c000004000001c000017
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x1400001b0000008000011000000000000300000100000160000074000000000003c000014000004c0000070000064000015000001c000016000003c0000080000034000018000002c0000130000018000002000006400000700000340000150000008000014000004400001b000000000000100000500000040000038000000000003400000b0000070000004000001400000e000001400001300000080000120000048000019000000800000a000000800000b
  | 1 => 0x5000000f0000020000006000000000000c000004000001a000005c0000000000074000012000003800001c0000054000004000005800001000000640000030000004000009000002000000b000002800001800000540000160000040000005000004400000f000005c000004000003c000013000001800001c00000440000190000000000018000003000000f000002c000006000002c000011000005c0000150000054000018000005c000016000005c000012
  | 2 => 0x6c00001c0000044000005000000000000a000000c0000010000038000000000004c00000f000005800000d000000800001800000200000030000068000012000001800001700000440000040000074000014000000800000800000200000120000040000005000003c0000180000034000019000000000001900000240000010000054000000000002800001c00000100000050000010000009000003800000200000080000140000038000008000003800000f
  | 3 => 0x58000001000003c0000130000000000007000007800000a0000040000000000001000001a000000c0000060000050000017000004800001e0000030000019000007400000d000003c000009000002c00000e0000050000012000000400000a000001800001d0000050000000000003c000015000002400001700000000000190000024000003000001c0000010000024000013000002400001c0000040000014000005000000e0000040000012000004000001a
  | 4 => 0x8000011000001c00000d000000000001a000003800000f0000060000000000001800000800000500000090000078000013000006c00000e00000480000160000070000004000001c00001d0000004000015000007800001b000006c000016000005c00000d000002400000f000004c000008000007400000f000006400000b000000c0000070000068000011000007400000d000007400000b000006000001e0000078000015000006000001b0000060000008
  | 5 => 0x6400000b0000028000017000000000000f0000050000011000005400000000000340000070000008000004000001c000016000007000001a00000740000010000054000003000003400000e0000060000008000001c00001c000004800000600000380000100000074000006000000800001500000200000070000028000018000005c000008000007400000d000006000001e0000060000017000005800000c000003000001b0000058000011000005800001c
  | 6 => 0x3800001a000004800001d000000000001b000001400000c0000034000000000002c0000190000040000001000001c000016000007000001a00000740000010000054000003000003400000e0000060000008000001c00001c000001800000900000380000100000050000004000002800001a000002c000017000004400001b00000500000150000038000002000004800000700000480000190000004000009000002400001c00000040000050000004000015
  | 7 => 0x4800001d00000040000180000000000011000000800000b0000078000000000005c00000a00000640000130000008000018000002000000300000680000120000018000017000004400000400000740000140000008000008000004800000a000003c00001b000006400000800000640000000000040000015000000c0000150000070000007000002400001300000400000140000040000005000006400000800000200000120000064000001000006400001d
  | 8 => 0x0
  | 9 => 0x6c00001c0000044000005000000000000a000000c0000010000038000000000004c00000f000005800000d0000068000002000002c000008000007000001100000400000140000010000015000001400000c000006800000b0000078000015000000c00001e00000040000090000018000015000007000001a000003c00000a000004800000200000480000070000004000009000000400000a000004c0000100000040000005000004c000002000004c00001b
  | 10 => 0x7400000e000006000001200000000000050000044000010000001c0000000000064000017000002c000016000002400000f000001400001d0000060000013000006c00001a0000078000012000005800001c0000024000005000004000000500000100000090000004000012000003000000b000004c00001b0000078000014000006800000200000480000070000004000009000000400000a000004c0000100000040000005000004c000002000004c00001b
  | 11 => 0xc00000a0000068000004000000000000800000540000070000014000000000002400000c000007800001d000001000001100000400000060000054000005000003000000f000000c000008000006c0000090000010000010000003400000600000580000030000014000019000001c0000140000074000000000005400000d0000048000013000003c00000b0000018000017000001800001d0000054000003000000c00001e000005400000c0000054000007
  | 12 => 0x30000009000002c0000100000000000001000005800001c00000500000000000014000011000006c0000170000074000007000005c00001c000001400000d0000064000008000003800001b000000800000b0000074000017000003000001b000005c00000d000000000000d00000380000030000044000013000005c00000d000006c000015000005c000015000000c00001b000000c00001e0000068000011000004400000f00000680000060000068000013
  | 13 => 0x0
  | 14 => 0x3800001a000004800001d000000000001b000001400000c0000034000000000002c0000190000040000001000005000001700000600000090000004000017000004c0000160000058000018000006400001600000140000120000060000017000003c00001a000004c0000180000030000015000006000000b0000024000014000004400000f0000004000009000004c000010000004c0000040000050000019000006400000200000500000070000050000011
  | 15 => 0x2400000f0000064000015000005400001700000380000120000044000008000006400001a000002000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def wordsT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x10000003000003800001a0000000000015000007000001e000004400000000000300000100000024000012000002400000c0000068000002000006c000010000000c00001d000005c000019000003000000a000000400000f000004c000004000002000001200000180000130000064000005000004c00000a000002c000015000001c0000080000004000009000004c000010000004c0000040000050000019000006400000200000500000070000050000011
  | 1 => 0x4400000500000340000020000000000004000006800001300000480000000000050000006000003c00001e0000040000006000003800000d000004800001d0000058000014000000000001d0000038000001000005000001d000001c00000800000400000050000030000007000004c00000a000001c000014000005800000b00000380000100000078000016000003000000f000003000001b000002c000006000001800001d000002c000018000002c00000e
  | 2 => 0x6000001200000580000010000000000002000003400001900000240000000000028000003000005c00000f00000300000140000064000015000003c00000e000005400000c000005400001300000680000080000070000013000004c000004000002000001200000180000130000064000005000004c00000a000002c000015000001c000008000003c00000b0000018000017000001800001d0000054000003000000c00001e000005400000c0000054000007
  | 3 => 0x2c000010000005c0000190000000000013000003c0000050000020000000000000800000d0000044000003000003800000d00000500000170000050000014000005c000000000001c00000f000003c000019000004000001300000280000070000038000010000006800000a00000140000010000028000002000006c00001d000005000000e000000c00001b0000068000011000006800000c000007400000d000003400000600000740000150000074000014
  | 4 => 0x2400001e000004000000c00000000000180000004000015000003c000000000006c0000050000070000019000000c00001b00000600000090000024000002000002000001c000003c00001e00000440000060000014000011000001c00000800000400000050000030000007000004c00000a000001c000014000005800000b0000038000010000001400000e00000080000120000008000014000001c000001000000400000a000001c000004000001c000017
  | 5 => 0x78000007000003000000900000000000120000060000008000004c000000000007000001b000005400000b0000054000003000004800001e0000078000009000005400001800000140000070000078000008000002000001c000004c000004000002000001200000180000130000064000005000004c00000a000002c000015000001c0000080000068000011000007400000d000007400000b000006000001e0000078000015000006000001b0000060000008
  | 6 => 0x3c0000130000018000014000000000000900000300000040000064000000000003800001d00000680000150000074000011000006000000d000003000000c0000078000007000005c000009000002400000700000340000190000058000003000001800001d0000050000016000002c00001b000005800001700000400000080000034000006000007400000d000006000001e0000060000017000005800000c000003000001b0000058000011000005800001c
  | 7 => 0x0
  | 8 => 0x2800001700000100000030000000000006000002000000d000006c0000000000078000009000001c00000e000006000000900000540000040000028000014000007400001e0000010000010000003c00000e000007800000a000005c00000d000006800000c0000010000017000006c000018000005c000011000007000000e000003c00001a0000038000002000004800000700000480000190000004000009000002400001c00000040000050000004000015
  | 9 => 0x1400001b0000008000011000000000000300000100000160000074000000000003c000014000004c000007000001000001100000540000040000054000008000001c000010000004800001e000001800000d00000400000130000048000019000004c000004000005800001200000240000080000048000010000007800000f0000014000013000001c0000010000024000013000002400001c0000040000014000005000000e0000040000012000004000001a
  | 10 => 0x68000004000007400000e000000000001c000006c0000090000008000000000004000000b000003000001800000500000170000064000015000002000000d000007800001b000005000000500000080000110000024000004000002400001c0000064000002000002c00000900000500000040000024000008000003c0000170000048000019000006000001e000005800000c0000058000003000003c00000b000002c000011000003c00000d000003c000005
  | 11 => 0x1800001400000540000080000000000010000002c00000e00000280000000000048000018000007400001b000002800001b0000078000013000001c00001d00000280000030000068000008000006000001700000040000140000054000018000004400000f0000014000015000006800001e000005400001d0000010000002000002c000011000006c00001a000004400001d000004400000f0000034000018000006000001700000340000030000034000019
  | 12 => 0x0
  | 13 => 0x700000150000070000015000006400000800000540000030000068000001000002400000c000003800000d0000064000015000001c000016000003c0000080000034000018000002c000013000001800000200000640000070000008000014000002400001c000007800000200000040000190000008000013000006000000c0000010000009000001c0000010000024000013000002400001c0000040000014000005000000e0000040000012000004000001a
  | 14 => 0x3400000200000780000070000058000009000000c000001000004c000011000003800000f0000010000009000000c0000050000030000014000002000001b00000240000130000028000006000007000001e000000c00000c0000078000015000002c000011000004000001e000003c0000030000078000006000004c000019000007400000b000003000000f000002c000006000002c000011000005c0000150000054000018000005c000016000005c000012
  | 15 => 0x5000000f00000200000060000030000017000002c000003000002000001d0000058000018000005c00000f000001c000016000007000001a00000740000010000054000003000003400000e0000060000008000001c00001c00000200000120000014000013000006c0000080000010000007000002000000e000000c00001100000400000050000070000004000001400000e000001400001300000080000120000048000019000000800000a000000800000b
  | _ => 0

private def wordsT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x6c00001d0000000000000000003c000002000006c0000090000010000006000002800000b000006800001a0000050000017000004800001e0000030000019000007400000d000003c000009000002c00000e0000050000012000001c00000800000400000050000030000007000004c00000a000001c000014000005800000b00000380000100000010000005000003800000200000380000100000048000007000001c000008000004800001c0000048000006
  | 1 => 0x18000014000005400000800000580000120000024000016000001c000011000007000000e000001c00000c0000078000013000006c00000e00000480000160000070000004000001c00001d0000004000015000007800001b0000054000018000004400000f0000014000015000006800001e000005400001d0000010000002000002c000011000006c00001a000004400001d000004400000f0000034000018000006000001700000340000030000034000019
  | 2 => 0x6400000b000002800001700000740000020000000000006000007000001500000280000000000024000008000000400000c00000100000110000034000009000000c00001b0000060000002000007800000a000000400000400000280000070000038000010000006800000a00000140000010000028000002000006c00001d000005000000e0000010000005000003800000200000380000100000048000007000001c000008000004800001c0000048000006
  | 3 => 0x14000019000004000000c0000004000007000006800000600000300000050000010000006000006c000019000003800000d0000064000015000006c000002000002c000006000006800001c0000044000010000003800001900000400000050000028000007000005c000010000002000000e000004000001c0000018000003000000400000a000005800000c000003c00000b000003c00001a0000018000017000005c00000d000001800001e0000018000002
  | 4 => 0x54000012000004c000016000007000000300000680000020000000000010000003c0000060000000000009000001400001d0000050000017000000c00000e000003c00000b000006c00000a00000680000130000014000014000004c000004000002000001200000180000130000064000005000004c00000a000002c000015000001c0000080000010000005000003800000200000380000100000048000007000001c000008000004800001c0000048000006
  | 5 => 0x60000004000002000000c000003c0000030000048000002000005400000d000003c00001c000001800000900000300000140000044000012000000400000f000001400000e0000024000018000004c00001b0000030000011000006c0000160000034000006000000800001b000007400000c000006c0000180000038000007000005c00000d0000064000008000002800001c00000280000070000010000005000001400001300000100000140000010000016
  | 6 => 0x0
  | 7 => 0x58000001000004800001d000003800001c000000400001d000006c0000040000040000005000003c000007000000800001800000200000030000068000012000001800001700000440000040000074000014000000800000800000400000050000028000007000005c000010000002000000e000004000001c0000018000003000000400000a000002000000a00000700000040000070000001000001400000e00000380000100000014000019000001400000c
  | 8 => 0x8000011000004400000500000300000010000030000012000000c000001000001400001d000003000001600000580000100000068000002000001c00000c0000010000005000000400000d0000024000003000005800001a000001800001d000006c0000160000070000006000000c00000d000001800001a0000028000005000003000001b0000068000011000007400000d000007400000b000006000001e0000078000015000006000001b0000060000008
  | 9 => 0x4c000016000005400000800000080000190000040000011000004000000700000040000030000014000014000007000001a000004c00000b000005c000004000005800000c0000054000019000000c000001000007000001300000700000010000008000014000004400001c00000380000090000070000012000006800000d0000064000002000004c0000100000050000019000005000000e000002000000a00000280000070000020000009000002000000d
  | 10 => 0x4c00001600000600000120000014000019000003c00001b0000050000019000004400000d000000c000001000003400000100000540000040000038000018000002000000a000000800001a00000480000060000034000015000005c00000d000006800000c0000010000017000006c000018000005c000011000007000000e000003c00001a0000054000003000006c00001a000006c000016000004400001d000007400000b00000440000170000044000010
  | 11 => 0x0
  | 12 => 0x2400001e000004000000c00000000000180000004000015000003c000000000006c0000050000070000019000003800000d0000064000015000006c000002000002c000006000006800001c000004400001000000380000190000054000018000004400000f0000014000015000006800001e000005400001d0000010000002000002c0000110000064000008000002800001c00000280000070000010000005000001400001300000100000140000010000016
  | 13 => 0x4000000c000006400000b0000000000016000004c00001b00000180000000000044000002000001400000a000004800001e000002800001b0000044000007000005c00001500000740000050000034000019000004800000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800001c00000100000050000010000009000003800000200000080000140000038000008000003800000f
  | 14 => 0x54000008000006c00001c0000000000019000005c000012000001000000000000040000160000060000011000003400000100000540000040000038000018000002000000a000000800001a00000480000060000034000015000001800001d000006c0000160000070000006000000c00000d000001800001a0000028000005000003000001b000005800000c000003c00000b000003c00001a0000018000017000005c00000d000001800001e0000018000002
  | 15 => 0x10000003000003800001a0000000000015000007000001e000004400000000000300000100000024000012000002c0000080000034000001000004c000006000000800001200000400000160000050000011000002c00000d000004400000f0000078000015000001c000011000006000000b00000440000160000048000009000000c00001e0000050000019000002000000a0000020000012000007000000400000100000090000070000010000007000001e
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | 2 => wordsT0B2 i
  | 3 => wordsT0B3 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 6 4 2 1 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN6P4K1
end

section
namespace WideSliceBlockN6P4K1
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 2) (Fin (2+1)) (Fin 1) (owner (show 4 ≤ 6 by decide)) := by
  apply block data 6 4 2 1 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 6 4 2 1 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 56 (words j) = true
    change ∀ k : Fin 64, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=32) (b:=32)
      (TensorFiniteWindows.join (s:=0) (a:=16) (b:=16)
      (TensorFiniteWindows.join (s:=0) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (8+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=16) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (16+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (24+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=32) (a:=16) (b:=16)
      (TensorFiniteWindows.join (s:=32) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (32+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (40+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=48) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (48+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (56+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 56 (quots i) = true
    change ∀ k : Fin 56, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=28) (b:=28)
      (TensorFiniteWindows.join (s:=0) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=14) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (14+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (21+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=28) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=28) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (28+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (35+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=42) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (49+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 6 4 2 1 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 56, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=28) (b:=28)
      (TensorFiniteWindows.join (s:=0) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=14) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (14+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (21+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=28) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=28) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (28+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (35+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=42) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (49+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 6 4 2 1 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 56, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=28) (b:=28)
      (TensorFiniteWindows.join (s:=0) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=14) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (14+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (21+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=28) (a:=14) (b:=14)
      (TensorFiniteWindows.join (s:=28) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (28+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (35+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=42) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (49+k.val) from by decide +kernel))))
end WideSliceBlockN6P4K1
end

section
namespace WideSliceBlockN6P4K3
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x174f02a
  | 1 => 0x11665ed
  | 2 => 0x134ec11
  | 3 => 0x93df06
  | 4 => 0xa0a8de
  | 5 => 0x19e6dc4
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x386ce228
  | 1 => 0x170510e7
  | 2 => 0x338c46a2
  | 3 => 0x354e5e70
  | 4 => 0x3b10f0f2
  | 5 => 0x3d524e27
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0xbd949
  | 1 => 0x2f228
  | 2 => 0xb3075
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x20e3
  | 1 => 0x5c19
  | 2 => 0x5251
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0xa6fd6
  | 1 => 0xa6871
  | 2 => 0xe66de
  | _ => 0

def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x440000050000018000014000004000000c000002800000b0000044000005000002c00000d0000058000012000006400000b00000300000150000044000017000003000001d000002400000e0000014000006000002c0000050000028000014000000000000000000000000000000068000006000006400000600000200000170000038000011000001c00001b0000020000006000004800000e000002c0000070000044000005000002800001b0000008000003000004000001c000000800001300000780000090000070000015000005000000d000007400001b0000058000001000005c000019
  | 1 => 0x4800001d0000028000017000000800001100000380000000000060000015000006800000400000180000000000070000009000003c00001300000100000140000034000003000004800001c000007000000d0000040000000000006c00001a00000000000000000000000000000000800000a00000340000120000060000007000005000000b000004c00000100000180000160000044000005000005400000600000140000080000058000011000006c000018000006800001e000006c000018000003400000b000006c000002000002400000f0000020000002000004c0000060000060000001
  | 2 => 0x600000120000020000006000001400001b000003000001600000500000020000068000010000003800000500000340000170000008000000000004800001c0000004000005000000400000500000600000010000000000010000006c00001c00000000000000000000000000000006c00000b000001400001a0000038000011000001000001b000004c000011000000c000003000004400001300000540000090000048000012000005000000a0000008000013000006800001e00000280000020000064000015000005c000014000007000001b0000034000001000001c00001d000007000000e
  | 3 => 0xc00000a000001400001b00000280000170000004000018000005000000b0000030000006000006c00001c00000340000120000044000011000004c000002000003c00000d000004800001c000005000000e0000030000019000001800000f000000000000000000000000000000044000017000005c000008000005400000a000001000001b000003c000014000003c000017000000000001d000007000001b000007000000e0000030000007000005c00001100000040000190000058000017000007400001c0000000000016000002800000f00000640000160000000000004000005000000c
  | 4 => 0x4c000016000004800001d0000058000001000005400000d0000074000004000007800001c000002400000a000002000000f00000500000180000034000003000000c00000f000003000001d000001c0000110000050000019000000000000000000000000000000000000000000006400000100000200000170000028000015000004400000e000002c00000c0000048000001000003c000007000001000000a000003c000006000002400001e000003c000003000007400000c000003c000003000000800001c0000040000014000001c0000060000018000016000004400001d000007800001a
  | 5 => 0x5c0000190000060000012000001400001b0000038000002000000000000b000002400001200000180000170000000000012000006c00000e000004400001700000740000150000058000011000004c00000e0000068000010000002400000d000000000000000000000000000000000000000000001400001a0000038000011000004800000d00000340000000000014000002000002c0000090000040000000000007800000c000000000001b00000440000160000078000006000006000000b000002800000d000007800000c0000064000001000007800000800000700000050000034000003
  | 6 => 0x180000140000054000008000002c0000100000058000002000002800000d000005400000d0000014000017000005800000a0000040000017000000800000a000003000001d000006400000100000180000190000074000018000005400000f00000000000000000000000000000005400000c000003400001200000600000070000020000017000006c000013000002000001e0000068000013000001c00001500000440000190000048000004000000400001e000001800001a000006800001e000004400000b000002c00000c000002800000f00000500000020000008000005000006c000005
  | 7 => 0x78000007000002c000010000006000001200000240000150000078000005000005c0000000000068000009000001000000b00000040000000000040000012000000400000500000380000080000058000006000002c00000d000000c00001e0000000000000000000000000000000640000010000030000013000003c000010000000c00001c000000400001a000004c00000a000005c0000100000018000001000005400001d0000060000018000004c00001a0000064000005000001c000014000007000001800000280000090000048000018000005800000a000007800001b0000060000017
  | 8 => 0xc00000a0000020000006000006400000b0000010000015000002c000004000005000001b000003c000009000004800000f0000044000013000005c0000160000020000009000005c0000160000068000007000001c000009000004c000006000000000000000000000000000000004000005000000000000000000000000000000068000005000004c000011000003c00001b000007000001100000540000090000070000007000006400001c000006c0000070000028000002000006c00001c000003400000600000700000060000004000009000002000001200000580000120000008000002
  | 9 => 0x28000017000005000000f000004400000500000680000150000020000012000005000001300000500000090000078000015000004800000d00000580000110000020000009000005c0000160000050000018000005800000b000004c00001500000000000000000000000000000006000001b000000000000000000000000000000038000011000005c0000180000048000019000003400000b0000038000014000003c00001a0000004000013000001c000009000001c000018000005400001d000005800000d0000058000009000000400000d0000010000008000001000001b0000054000018
  | 10 => 0x0
  | 11 => 0x68000004000001c00000d000004800001d000006c00001a000006400000a000004400000a00000400000140000060000016000001c0000180000044000017000005400000c000006000001b000000000001e000004c000000000003400000400000000000000000000000000000003000001d0000068000005000004400000e0000018000019000002c00000c00000300000140000064000008000001000000a000002800001b0000058000015000001c000014000000c00000d00000480000100000018000017000001400000b00000340000190000028000007000003c000002000001c000010
  | 12 => 0x6400000b000004c0000160000000000000000004000000e0000038000016000000400001d00000740000060000018000005000004c000002000005c000016000003c00000d000003c00000d000006400001d00000400000150000008000002000000000000000000000000000000028000013000001000001b000001400001a000006c00000400000700000030000038000015000001400000e000003400001200000580000020000010000011000006c0000180000010000007000003400000f000000c000001000005800001d000001800000e000005c00000300000100000190000024000010
  | 13 => 0x7000001500000680000040000068000004000005c000011000004c00001e000003000001d000000400001900000440000040000070000003000002400000e000005c000016000005800001100000440000020000028000016000002800001200000000000000000000000000000000c00000f000000800001d000004800000d000004c00000c00000540000140000018000012000003000000a000000800001b000001400000f00000540000120000050000004000003000001500000480000100000048000000000001c00001e000000800000300000780000000000054000019000007400001a
  | 14 => 0x6c00001c000006c00001c000004c00001600000380000180000010000018000005400001e000001800001c000003c00001c00000380000000000004000005000002000000900000200000090000040000015000001800000b000007800000d00000000000000000000000000000000800000a0000068000005000004400000e0000028000015000001c000017000005800000e0000038000007000002c00000e0000020000016000006c000006000006c000018000001800001a0000028000002000004000000a00000500000160000054000017000005c00001e00000680000040000038000016
  | 15 => 0x1400001b0000000000000000004c00001600000080000020000034000013000000c000016000005c0000170000028000011000002c00001e000004c00000200000380000080000074000015000006400001a0000034000013000006800001900000000000000000000000000000002c000018000005000000b0000064000006000001c000018000001800000c000004400000e0000038000001000001400000a0000024000016000001c000015000005400001d00000640000050000030000015000002800001500000480000020000038000014000006000001d000005c0000060000030000017
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x0
  | 1 => 0x10000003000001400001b000005c0000190000058000012000003c00001b000006c000013000001400001500000080000100000024000004000000c00000f0000014000019000004800001c000002c00001d000003c00001e000004800001600000000000000000000000000000002c000018000001400001a0000038000011000001400001a000007800001a0000028000009000002800001300000640000010000074000017000004c000000000005800001700000480000100000004000019000006400001e00000780000110000034000010000003400001c0000070000014000004c00000d
  | 2 => 0x1400001b00000000000000000024000007000001c000015000001c00000f0000068000003000000c000009000005c0000110000040000012000001c000004000001c0000040000010000011000001c000016000000c000011000000000000000000000000000000058000011000002400001c0000064000006000004000000f000001c00001e000001800000a000003400001a0000074000019000001400001d000002800001700000480000100000050000004000006000000b000000400001700000100000100000048000014000000c0000070000030000011000002000001a
  | 3 => 0x4000018000003800001a0000018000014000006400000c00000580000050000004000006000006000000e000001400000b0000030000013000004c0000020000000000000000004800001c000002c00001000000340000000000060000016000000000000000000000000000000038000008000003c000010000002c00001400000600000070000070000019000002000001a000004800000e000003400001a00000440000010000034000018000006000000b000007400000c0000014000001000005800000b000003c00000500000300000190000010000002000003800000f0000030000002
  | 4 => 0x2c000010000005c0000190000078000007000002400000d000000400001c000000800000a000006800000a000006c00000c0000078000004000007800001a0000064000001000005400000c0000048000001000005000001a00000740000050000000000000000000000000000000580000110000038000011000000800001d00000680000050000078000005000002800000f000000400000f000006400001e000007400001c000001400001d0000048000010000003c00000300000580000170000050000014000003c000009000004c00000a000007400001d000003800001b0000048000010
  | 5 => 0x780000070000020000006000004000000c0000054000007000003400001a000007800001c00000240000030000028000014000000800001a0000074000015000005c000016000004800001c00000740000000000008000008000003c00000800000000000000000000000000000004800001c000001c0000180000030000013000004c00000c0000060000003000002000000b000000000000d0000050000012000004400000400000280000060000014000001000003c000003000006000000b0000020000012000004400000b000000800001b000006000001700000500000020000034000008
  | 6 => 0xc00000a0000058000001000004400000500000700000060000060000016000006800000d000003000000700000700000050000070000010000003c00000d00000140000190000000000000000000000000d000000800001e0000064000000000000000000000000000000000000070000010000005400000a000000c00001c0000030000013000002000000e000006800000c000002c0000140000044000016000000400000a000006c000004000007400000c0000050000004000006c000018000000c000013000003c00000c0000004000016000002400001a0000038000005000001c00000b
  | 7 => 0x44000005000004400000500000340000020000050000000000000000000f0000028000017000003400000000000200000080000074000015000001800001e000003000001d0000048000005000000c00001d000003c00001300000000000000000000000000000002c000018000001c000008000003800001100000180000190000074000018000000c0000120000020000001000004c000014000004800000f00000300000140000004000019000007400000c0000078000006000006c000011000002400001e0000004000005000004c000014000006c00001c000006c00001a
  | 8 => 0x4800001d000006c00001c000005000000f000001c000004000006c000017000001800001a000000c00000f00000400000010000004000000000003000001d000004800001c00000400000120000064000004000005400001a000002000001c000000000000000000000000000000028000013000001800001c000001c000018000006c000004000005000000c000006c000006000003400001c000006c00000a000001c000005000001c00001e0000014000001000003c000003000005400001d000000000000d000004000000e000004800000f0000000000008000004400000b000006800001b
  | 9 => 0x180000140000018000014000000c00000a000000000001b000000400001b00000140000050000000000010000006c0000100000078000002000007800001a000006000001b000003c00000d00000740000080000058000016000004000001700000000000000000000000000000003000001d000003c000015000001400001a000000c000006000006c00001d000003000000c0000044000017000001c000013000002800000a000002800000d000002c00001b000002c00001b000007400000c0000060000014000006400001b0000008000005000002800001d00000340000130000068000013
  | 10 => 0xc00000a000007400000e000000400001800000040000150000008000007000005400000f000006c000009000005c000003000000c00000d000004c0000020000050000007000003c00000d0000010000018000006000001b000006c000008000000000000000000000000000000028000013000002400000c000006800000e000000800001d000000800000f00000200000090000078000009000003000001c000004400001700000380000030000030000015000000c00000d0000014000001000005c00001c0000078000001000004c000015000001c00001600000700000030000058000019
  | 11 => 0x0
  | 12 => 0x58000001000002400001e000000c00000a000006400000900000380000100000004000006000006000001a000001800001d000000c000014000003c00000d000002c000018000004c000002000000800001c00000580000190000020000018000000000000000000000000000000058000011000005000000b000006c000004000004400000e000007800000b000006c0000070000034000005000005c000004000001c00000b000007800001c000005400001d00000100000070000044000016000006c000006000005800001e000005c00000f000004c000012000001000001c0000040000016
  | 13 => 0x3c0000130000054000008000001c00000d000006c000010000001c000008000000c00001b000004000001d000000c00001e000000800000b000004800001c000004c000002000007800001a0000048000019000006c00001c000002c000016000000000000000000000000000000044000017000003800001100000240000160000058000009000006400000b00000700000150000014000007000006000000400000340000020000040000006000005800001700000040000190000000000000000002800000f0000070000006000000800001e000007800000e0000058000012000000400001b
  | 14 => 0x6400000b000002400001e000002c00001000000680000160000078000002000003c00000e00000500000050000010000017000002800000c0000000000000000006000001b0000028000013000006000001a0000000000006000007800000e000000000000000000000000000000044000017000001c000018000002c000014000004000000f000000000001c000003400000b000003c00001d000005400000d00000400000100000070000013000000400001900000380000090000028000002000006800001a000006c000017000006c00000c0000040000010000004c0000070000010000002
  | 15 => 0x2c00001000000080000110000058000001000000400000b000006c000017000005400000f000006c00001200000400000010000010000006000001c00000400000500000070000020000009000005800001d0000008000013000007000001d00000000000000000000000000000002400000e0000024000016000004c00000c000003c000010000000c00001c000007000001c000005000001c000006000000d000006400000d000001c000002000001c000014000000c00000d000001800001a000004c00001e000001c0000170000040000007000006800001c0000054000007000000000001e
  | _ => 0

private def wordsT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x5000000f000001400001b000003800001a000004400000f0000070000004000004c00000a0000064000002000003000000f000001400000d0000050000007000001c000004000006c00000b000002800001a0000018000008000002400001a00000000000000000000000000000001000001400000380000110000068000005000005000000b00000540000030000018000010000004c00000c000006000001e0000014000003000001c0000180000070000012000001800001a000004000001c000006800000c00000740000150000000000006000004000000500000640000010000070000005
  | 1 => 0x0
  | 2 => 0x10000003000001800001400000040000180000014000019000001800000c0000058000017000002c000018000001c00000e00000380000000000070000010000003c00000d000003000001d0000074000013000001c000014000002400001600000000000000000000000000000002c000018000005400000a000000c00001c000004c00000c000004800000500000080000060000028000006000003c00001e000003000000500000740000050000000000000000006400000500000480000100000024000012000005000001b0000010000014000006c00001700000740000130000074000014
  | 3 => 0x6400000b000005400000800000340000020000050000012000004c00000d00000740000020000034000015000004400000a000003c000005000003000001d0000014000019000004c00000200000580000100000054000006000003c00001200000000000000000000000000000000c00000f000005c000008000005400000a00000340000120000048000008000004c0000180000060000011000003c00001100000540000140000074000000000003400000f000001c0000140000050000004000004800000100000500000010000000000012000005c0000030000074000003000001c00000c
  | 4 => 0x4800001d0000060000012000001c00000d000006800000b000000800000300000500000130000050000012000005c000013000004c0000060000048000006000006000001b00000140000190000028000004000005c000006000003000001900000600000000000000000000000000c00001900000640000060000020000017000001000001b0000004000002000004800000c000006c00000e000001800000c000003c00000a0000068000003000001c00001400000240000080000004000019000006000000d000003000000e000003c0000080000028000008000001400000b0000048000000
  | 5 => 0x6400000b00000600000120000030000009000000800000e000000c0000050000040000004000005c000006000004c00000b000006800000500000380000080000074000015000001800001e0000004000015000005800000d000003000000a000000000000000000000000000000040000012000000800001d000004800000d0000078000001000007400001900000540000120000068000011000004c00001a000000800000f000007400000c00000100000070000004000019000006400000500000040000000000010000008000007800001c000000c00000000000300000180000034000013
  | 6 => 0x4c000016000000c00000a000006c00001c0000048000002000004000000d00000080000120000054000017000007400000a000006c0000180000064000001000000800000a000001400001900000640000110000008000011000004000000f000000000000000000000000000000014000019000004800000d000001c000018000007000000300000540000010000078000002000001c0000140000008000006000006400000c0000034000019000004000001c000006400000500000280000020000024000010000007800000b000000800001b000006c00001100000700000020000054000016
  | 7 => 0x4000000c000001c00000d000002c000010000005c0000160000078000003000002c00001c00000040000050000010000013000004000001a000003c00000d0000070000010000006c00000b00000680000130000060000010000007800000a00000000000000000000000000000006000001b000004000000f000005000000b0000028000015000005c00000b000001400001b000005000001d00000380000040000078000007000007000001200000280000020000038000009000006800001e000007400001300000080000090000040000003000006400001a000001800001b000003800001b
  | 8 => 0x68000004000006c00001c000005800000100000380000000000040000009000006c0000050000018000000000007400001a000002c00000f0000040000014000000800000a000006c00000b000000c00001e000004000000a000007800001200000000000000000000000000000000800001a000000000000000000000000000000074000002000007400001e000006c000018000007000001b000004c000019000001c000014000006000001b0000064000005000004c00000a0000010000007000007000000c00000580000020000030000002000005800000500000100000060000018000000
  | 9 => 0x34000002000001c00000d000004c000016000003000000a00000540000120000048000008000003800001600000240000150000074000005000000c00000f000005c000016000001c0000040000014000017000002c00001a000002800000a00000000000000000000000000000002000000900000640000060000020000017000005000000b000005000001a000006800001d000001c00001e000006c000001000000400001300000100000010000004000019000004400001600000380000090000050000012000002c00000c000007000001700000740000170000008000005000005400000d
  | 10 => 0x4c00001600000680000040000070000015000006c00001e000006400000000000200000010000040000004000006000000000000600000070000028000018000006c00000b000002c000009000004c0000140000040000001000007400001900000000000000000000000000000007800001a000005c000008000005400000a000004400000e00000400000090000034000017000006400001a000000c000017000004000000e000003400000e000003c00000300000580000170000064000005000005c000002000006c000014000005000000e000001c000006000004c00001d000001c000013
  | 11 => 0x78000007000006c00001c000004000000c000004800000f0000054000013000001c00001700000540000020000024000011000003c00000a00000740000020000038000018000006c00000b000007800001c0000030000002000003c00000900000000000000000000000000000000c00000f000004800000d000001c00001800000240000160000054000005000006800000e000003c00000f000000800001e0000004000016000006800001e00000440000160000028000002000006800001e0000008000019000003400000d0000014000008000001800000d0000020000008000003c000018
  | 12 => 0x0
  | 13 => 0x2c000010000007400000e000001400001b0000078000015000004c00001c00000080000080000010000009000004400000c00000000000050000070000010000003c00000d0000050000007000007000001c0000020000019000003800001500000380000000000000000000000005800001c0000038000011000000800001d000004800000d00000700000190000078000008000006c000006000003400001a0000064000011000004c000018000004c00000a000005c000011000002000000e00000140000190000044000008000006800001d000003c00000d00000500000180000040000019
  | 14 => 0x2c000010000001c00000d000003800001a000003c000002000003c00001c00000080000050000008000017000000800000c0000044000016000007000001000000640000010000020000009000003400000800000600000100000040000002000005c0000000000000000000000000c000016000002c00001400000180000190000000000000000002400001d000006800000f0000074000016000005c000013000000400001c000002c000010000006800001e0000008000013000000c00000d000001000001e0000010000005000003c000001000003000001c000003000000f0000018000014
  | 15 => 0x20000006000007400000e0000058000001000006400001b000003000001e000003c000014000006000001000000380000040000004000014000004800001c00000500000070000020000009000006c000016000003c000000000007400001e0000068000000000000000000b00000100000140000068000005000004400000e000004400000e000003c000006000007000000a000003c00001a0000070000005000003400001d00000280000130000000000000000000000000000000500000040000030000017000004400000b000001c00001200000140000070000050000002000006c000012
  | _ => 0

private def wordsT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x68000004000003400000200000440000050000008000014000001c00001b0000008000015000005c00000d000000c000010000001c00001c000001c000004000005c0000160000074000015000003000000f000000000000900000140000060000034000000000002c00000000000400000120000018000019000005c000008000004000000f0000038000002000000000001e0000010000001000005800000c0000000000019000004c00000b0000030000015000004000001c000005400001d000005400001d000001400001b000006c0000160000004000019000003c000013000001400001a
  | 1 => 0x4000018000004000000c00000700000150000010000003000007400000e000001000000b000003c0000130000020000006000006c00001b00000040000050000058000011000000800000a0000020000006000005c00000f000001c000002000003400000b000000000000000000680000060000064000006000002000001700000640000060000060000012000003400000d0000060000004000005000000f0000040000010000000400000c000006000000b000005c000011000005800001700000480000110000038000002000002c00000a000005c000014000002c0000060000010000012
  | 2 => 0x0
  | 3 => 0x8000011000006400000b000000400001800000680000050000020000005000006400000d000005000000b000007800000b000004c00000e000005c0000160000020000009000003c00000d000006c000001000000800001e000007400001c00000000000000000000000000000005400000c0000068000005000004400000e000000800001d000000400000900000540000160000038000001000001800001700000080000080000024000013000005c000011000006c000018000001c000014000003400001d0000068000004000000000000a0000020000019000004000000c000005400001c
  | 4 => 0x400001800000200000060000004000018000001000001a000002800001d000007000000a000003c0000140000058000008000004800000b000007800001a000004c000002000005400000c00000080000080000020000010000007800000e00000000000000000000000000000006c00000b000000c00001c000006c000004000002400001600000280000070000044000008000000000001c000007400000b0000024000011000005c00001500000240000080000004000019000006c0000180000034000003000007000000e00000440000170000020000009000005800000b000005800001a
  | 5 => 0x5c0000190000060000012000003c0000130000018000016000004400000f0000008000004000001c0000050000064000002000006c000012000003400000300000640000010000004000005000006c00001b0000078000004000005c000005000000000000000000000000000000074000015000004800000d000001c000018000000400001e00000340000010000028000011000000c00001e00000400000060000074000009000007400000e0000038000009000002c00001b000001800001a000002000001d000005400001e00000580000170000060000019000000400001c0000010000007
  | 6 => 0x440000130000044000005000006c00001c00000080000000000034000014000005000001e0000060000000000002800000d000003800000700000340000030000068000006000007800001a000004400000e000005c00001d000003c000009000000000000000000000000000000070000010000004c00000c000004000000f0000078000001000002c00001200000740000160000024000007000001000000f000004c0000080000008000001000003c000003000006c000018000002000000e0000014000019000005000000f000004400000a000003c00000d000007400000e000001c00000f
  | 7 => 0x4000000c000004000000c000002c000010000001000000600000200000150000044000003000003c0000070000078000009000007000001d000005400000c00000140000190000064000001000007400000f000002400001a000004400000400000000000000000000000000000007400001500000000000000000000000000000001000001b000003c000009000003400001a000002800000100000700000170000040000001000001c00001c000004000001c0000070000012000001800001a000005c00000500000040000080000064000006000001c00000f000000c0000180000054000001
  | 8 => 0x4400000500000040000180000018000014000005c000007000001400000600000440000130000004000003000002c000007000006c000003000001800001e0000034000003000005400000c0000070000014000003c000017000000000000b000000000000000000000000000000068000006000001400001a000003800001100000640000060000004000015000004000000a00000400000150000018000002000000c00001d000001c00001d000002000000e000007400000c000002000000e000004c00000f000006000001a000005000001d000006800000e0000028000010000005400000b
  | 9 => 0x4000001500000440000050000044000005000002c00000e00000580000130000050000001000004800000600000140000110000070000011000002000000900000380000080000000000000000003400000d000000400001c000002000000e00000000000000000000000000000002c000018000001400001a00000380000110000058000009000001c0000150000000000016000004c00001d000002c0000020000000000008000006800000e000002c00001b000003400000f000005800001700000200000020000048000013000001800000f0000060000006000005c00001a000000000001d
  | 10 => 0x3000000e000006000001200000280000170000048000012000005c00001a000001400000c00000540000150000004000014000007800000d0000070000010000002c0000180000020000009000000000000800000280000180000038000016000000000000000000000000000000038000008000004800000d000001c000018000003000001300000700000020000000000013000007000000a000003400000c000000000001500000280000010000004000019000003400000f000000c00000d0000018000002000006c000016000004c00001b0000048000006000004c0000040000040000011
  | 11 => 0x500000030000060000012000003800001c000003c00001e00000000000060000000000007000000800000400000000000070000008000014000000800000a000005c00001600000440000170000068000001000003c000016000006000000500000000000000000000000000000001800001e000004000000f000005000000b0000078000001000000c000004000006000001c000006c0000180000048000018000005000000d0000058000005000005400001d0000070000012000006c000018000000c000013000005400001a000003800000f000002400001a00000040000100000050000016
  | 12 => 0x800000c0000060000014000006800000400000100000080000010000004000000800000b000003c00001e000003c00000f000001800000d000005c0000160000040000012000005c0000160000018000008000005c00000c000007000001900000000000000000000000000000003c00000d000004400000e00000740000020000024000016000002800000b0000074000015000000800000a0000074000004000004c00000200000580000130000078000006000004c00000a000001800001a000002400000f000003c000008000007800001c000006c00000e0000038000018000003c000007
  | 13 => 0x0
  | 14 => 0x3800001a0000060000012000007400000e00000580000030000050000008000001c0000140000050000013000003400001e000000c0000080000038000008000000c00000f0000004000005000006800000f000000800001100000180000170000000000000000000000000000000380000080000070000003000001000001b0000078000001000002800001e000006c00001300000580000110000074000019000001c000015000000c00000e0000078000006000005400001d000006c0000180000040000017000001c000003000004c00001a000004400000700000540000090000008000005
  | 15 => 0x6c00001c0000034000002000005c000019000002800000c00000200000100000070000007000000c00000e000007800001d00000340000170000014000019000005000000700000640000010000010000006000000000001500000780000140000000000000000000000000000000700000100000070000003000001000001b000001c000018000003c00001200000140000180000040000012000007000000f0000078000014000004000000200000080000130000010000007000001800001a00000600000160000008000017000003000000800000280000040000018000007000002c000013
  | _ => 0

private def wordsT0B4 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x60000012000006400000b000006400000b0000008000003000006400001d000005000000200000000000130000060000003000001c000003000002c000018000004c000002000004800001c000006000000b000004000001b00000680000050000000000000000000000000000000580000110000070000003000001000001b0000020000017000004c0000130000038000004000005000000400000540000150000058000018000004c00000100000580000170000058000017000003c0000030000040000014000003c0000040000018000018000004400001d000003800000c000002c000015
  | 1 => 0x200000060000070000015000000c00000a00000640000130000028000005000005c00001b000006c000011000004400000b0000030000001000004c0000020000010000014000004800001c00000040000010000054000011000003400001000000000000000000000000000000005400000c0000074000002000003400001200000340000120000010000000000005400001e00000640000130000060000000000000800001900000640000160000010000007000000c00000d0000038000009000006800001b000001800000400000380000160000040000013000004800000c000006400000d
  | 2 => 0x5c0000190000020000006000006400000b0000034000008000004400000b000003000000400000540000190000064000012000004c00000b00000140000190000068000006000003000001d000002800001c0000000000007000005800000800000000000000000000000000000002400000e000001400001a00000380000110000030000013000005400001400000140000100000060000005000000800001b00000780000030000048000001000006000000b000002800000200000000000000000010000006000001800000d0000010000010000003000001200000480000080000040000018
  | 3 => 0x0
  | 4 => 0x3800001a000003c000013000004800001d000001400000c000002c0000150000020000009000002c00000e000004800000900000000000130000028000013000001800001e000006000001b000002c00001b0000004000014000000000001700000000000000000000000000000003c00000d000004800000d000001c00001800000740000020000060000007000004000001a0000014000001000005000000b000000c000001000002c00001900000380000090000014000001000007400000c000005000000e00000580000150000050000001000007400000b00000100000010000004000010
  | 5 => 0x7400000e0000058000001000004000000c000001c000009000003c0000080000010000018000000c00001a000000800001e000006000001b000005c000016000001800001e0000074000015000001c000013000007800000800000440000080000000000000000000000000000000740000150000024000016000004c00000c000004c00000c000005400001600000300000090000034000001000000800000800000280000170000014000011000002800000200000300000150000008000013000003800000600000240000110000030000018000002c000012000006c0000140000024000011
  | 6 => 0x540000080000000000000000007400000e00000500000060000034000003000004800001600000340000070000028000013000005c0000160000074000015000003c00000d000007800001a000000400000800000240000140000058000012000000000000000000000000000000014000019000000400001e0000024000016000001000001b000006000000d000006800000e000002c00001b00000500000100000004000016000000400000a0000008000013000006000000b000002c00001b000000800001d000004c000017000006000000500000180000190000068000007000003c000010
  | 7 => 0x6000001200000440000050000068000004000001400001b000007400001a000000c000004000002c0000100000020000014000000c0000030000038000008000001c00000400000580000110000064000008000006c000006000005c00001d00000000000000000000000000000003c00000d000003400001200000600000070000018000019000002000000a000004000001b0000038000017000004400001d000000c000007000004c0000110000044000016000002000000e000005c0000110000030000010000006c00000000000340000140000014000011000004c0000000000030000005
  | 8 => 0x8000011000003800001a000001400001b0000040000009000001c000018000004400000e000007400001a000000c00001c000000800000c000000800000a00000280000130000044000017000003000000b00000500000150000054000009000000000000000000000000000000058000011000001c000018000000400001e000005400000a00000440000110000048000008000006000000d0000024000009000003c000011000005800000e000001000000700000240000080000024000008000000000000a000002c00001a0000034000017000000000001e0000008000010000003000000e
  | 9 => 0x10000003000005c000019000002400001e000003000000900000600000190000040000006000003800001a0000070000018000000c000003000001800001e0000020000009000005800001100000540000180000064000003000007000000800000000000000000000000000000001c000004000002000001700000280000150000000000000000000000001400000740000030000028000003000000000001b000004c00001200000680000150000044000016000000400001900000700000120000040000000000003800000100000280000000000044000000000002c0000030000044000010
  | 10 => 0x10000003000000c00000a0000020000006000006c00000a000003400000100000200000010000040000016000002800001b0000068000018000000000000000000680000060000038000008000000c0000060000058000004000001000000000000000000000000000000000000006800000600000200000170000028000015000001000001b000000000000b000001c000007000005c0000160000000000004000002c00000b00000500000020000058000017000006800001e0000004000019000003c00000f0000004000013000003800000d000003800000e000000c00001a000005400000a
  | 11 => 0x30000009000005c000019000000c00000a0000060000014000006400001a000002c000016000007000000d0000060000014000000c000011000003c00000d00000380000080000040000012000005800001e0000078000003000004c00001400000000000000000000000000000006c00000b000006c000004000006800000500000340000120000054000003000006400000200000400000120000008000012000006800000c0000068000017000002000000e00000780000060000014000001000000800000c0000000000006000002400000500000180000050000000000012000002c000012
  | 12 => 0x44000005000005000000f000003c00000800000000000060000008000005000000800001e00000000000070000010000014000001c000004000002400000e000001c000004000001c00001700000580000020000034000019000000000000000000000000000000000000000000002800001500000700000030000038000011000002c000010000000c00001600000000000090000010000003000004800000800000500000030000030000015000006800001e000004c00000a000007400001900000300000100000068000012000006400000d0000014000011000002c000016
  | 13 => 0x7400000e000006c00001c000005000000f000007400001800000400000060000060000005000002000001c0000074000007000005400001d000002c000018000005c0000160000020000009000005c0000040000028000010000003000000b00000000000000000000000000000005c000016000006000000700000780000010000074000002000000c000003000003000001e000006800001e00000480000120000028000019000000c0000170000078000006000004c00000a0000014000001000006c00000300000640000090000064000018000004c000009000003400001b0000024000003
  | 14 => 0x3800001a000005000000f000005c000019000001c00001d0000068000015000002000001c000000c000008000005000000900000180000190000000000000000000800000a0000010000014000002800000b000005800001d000001400001100000000000000000000000000000002400000e000005000000b0000064000006000001c00001800000200000020000004000013000006800000b000004400000c0000018000015000004400001300000640000050000038000009000005c000011000002800000d0000024000005000006400000e0000078000008000006c00000f000004800000c
  | 15 => 0x18000014000005c0000190000030000009000004800000d000000800000b000002800001a000005400000a000005c00001200000700000090000064000001000001800001e000004400001700000140000070000020000014000000400000b000000000000000000000000000000034000003000005400000a000000c00001c000006c000004000004c00000d0000030000001000002c00001200000540000100000028000006000005800001c000005c000011000001c000014000004c00000a00000200000090000064000012000002c000013000006000001b00000340000170000068000006
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | 2 => wordsT0B2 i
  | 3 => wordsT0B3 i
  | 4 => wordsT0B4 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 6 4 3 3 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN6P4K3
end

section
namespace WideSliceBlockN6P4K3
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 3) (Fin (3+1)) (Fin 3) (owner (show 4 ≤ 6 by decide)) := by
  apply block data 6 4 3 3 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 6 4 3 3 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 72 (words j) = true
    change ∀ k : Fin 80, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=40) (b:=40)
      (TensorFiniteWindows.join (s:=0) (a:=20) (b:=20)
      (TensorFiniteWindows.join (s:=0) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (10+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=20) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (20+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (30+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=40) (a:=20) (b:=20)
      (TensorFiniteWindows.join (s:=40) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (40+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (50+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=60) (a:=10) (b:=10)
      (show ∀ k : Fin 10, test (60+k.val) from by decide +kernel)
      (show ∀ k : Fin 10, test (70+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 72 (quots i) = true
    change ∀ k : Fin 72, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=36) (b:=36)
      (TensorFiniteWindows.join (s:=0) (a:=18) (b:=18)
      (TensorFiniteWindows.join (s:=0) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (9+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=18) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (18+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (27+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=36) (a:=18) (b:=18)
      (TensorFiniteWindows.join (s:=36) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (36+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (45+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=54) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (54+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (63+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 6 4 3 3 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 72, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=36) (b:=36)
      (TensorFiniteWindows.join (s:=0) (a:=18) (b:=18)
      (TensorFiniteWindows.join (s:=0) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (9+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=18) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (18+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (27+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=36) (a:=18) (b:=18)
      (TensorFiniteWindows.join (s:=36) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (36+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (45+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=54) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (54+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (63+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 6 4 3 3 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 72, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=36) (b:=36)
      (TensorFiniteWindows.join (s:=0) (a:=18) (b:=18)
      (TensorFiniteWindows.join (s:=0) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (9+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=18) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (18+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (27+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=36) (a:=18) (b:=18)
      (TensorFiniteWindows.join (s:=36) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (36+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (45+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=54) (a:=9) (b:=9)
      (show ∀ k : Fin 9, test (54+k.val) from by decide +kernel)
      (show ∀ k : Fin 9, test (63+k.val) from by decide +kernel))))
end WideSliceBlockN6P4K3
end

section
namespace WideSliceBlockN6P6K1
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x3016d
  | 1 => 0xacc2e
  | 2 => 0xb40ae
  | 3 => 0x7465a
  | 4 => 0x8d341
  | 5 => 0xa273
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x1342712
  | 1 => 0x97dc8b
  | 2 => 0x1df58c8
  | 3 => 0x1b4381
  | 4 => 0x141288a
  | 5 => 0x48ac85
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x1d223690
  | 1 => 0x1c061d65
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x35d
  | 1 => 0x4
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x2213
  | 1 => 0x6256
  | _ => 0

def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x5c00001900000700000150000054000012000005800001e000004400000a0000034000009000004c00000c0000078000013000000800001800000080000190000000000012000005400000a0000004000000000001400000f00000580000040000008000006000005400001a0000000000013000005800001a0000034000000000004c000018000003400001d0000004000007000000800001d0000018000011000000800001100000380000140000028000015000002000000e0000070000012000000c00001e000004400001e0000018000002000005000000100000040000190000038000000000003c00000b000006000001c000000c000003000004400001800000600000070000058000013
  | 1 => 0x6400000b0000054000008000002000001d00000040000070000014000017000000800001e00000580000090000040000006000007800001300000780000030000000000016000001400001a000003c0000000000034000008000005c000007000004c00001a000007400001e000000000000a000005c00001e000003c000000000002800000b0000024000001000003c00000c0000078000001000007000000700000780000070000060000015000006800000500000380000090000048000010000003400000600000580000060000068000013000001000001900000640000050000004000009000001000000500000000000150000038000017000003c000000000004800000c000005c000007
  | 2 => 0x2c0000100000020000006000001800000e000006000000d000006c0000190000044000007000000400001e000003c000019000000400000c000000400001c00000000000090000068000005000004000000000000480000170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c000006000007000000a0000064000006000003400000b000006400000b0000050000002000000400001e000003400000f0000078000006000000400000a000004000000a000000800000b0000044000015000005400001d00000480000070000034000018000004800000f0000014000014000000800000b00000100000160000004000007
  | 3 => 0x80000110000060000012000004800000b0000028000008000004c00000d0000050000015000000c00001c0000078000013000000800001800000080000190000000000012000005400000a0000004000000000001400000f0000004000003000004400001400000200000040000000000016000000400000400000080000000000058000012000002c00000f0000020000019000004000000f000004400000c000004000000c000004c000005000004800000d000002c00001b000005c00001100000200000120000010000012000004000001a000003000000d000003400000f0000050000019000006400000800000300000150000058000006000005400001c000004800000a0000000000010
  | 4 => 0x28000017000006c00001c0000070000018000004c0000090000008000003000001c00000c000003c000010000001400001d0000054000004000005400001e0000000000003000004c00000c00000680000000000018000012000006400000d0000058000004000003800000700000000000170000064000007000004c000000000005c000010000002c00000f0000020000019000004000000f000004400000c000004000000c000004c000005000004800000d0000058000017000003c000003000004000000500000200000050000004000015000006000001a000006800001e000000800001200000080000120000038000002000002c00001e000001800000c000003c000005000004c000014
  | 5 => 0x4000000c0000018000014000005000001a0000048000002000007000000b000001400000d0000060000007000003c000019000000400000c000000400001c0000000000009000006800000500000400000000000048000017000005c000007000004c00001a000007400001e000000000000a000005c00001e000003c000000000002800000b000006000000d0000024000001000004800000d000005c00001d000004800001d000000800001900000700000030000024000008000004000001c000003c00001a000005c00001a000007800000a000001c0000050000014000001000002000000a000006400000800000780000070000034000003000003c0000080000018000014000005000001c
  | 6 => 0x4800001d0000078000007000001c000006000007000000a00000400000180000064000003000006c000004000006c00000e00000200000030000020000007000000000000a00000580000090000010000000000005000001d000007800001c000003800000b000005c00001b0000000000009000007800001b0000074000000000002400000d0000028000008000006c000003000005c000008000001c000019000005c000019000001800000d00000580000090000064000005000002800000200000540000180000068000018000002c00000e0000040000007000001c000014000006c000015000006000001e000001800000b0000060000003000005400000e00000140000190000040000019
  | 7 => 0x4800001d0000078000007000001c000006000007000000a00000400000180000064000003000006c0000040000078000013000000800001800000080000190000000000012000005400000a0000004000000000001400000f000005000001d000007800001c000001400001200000000000060000050000012000002400000000000180000130000078000018000004c000009000001c000018000005400000d000001c00000d0000048000008000001000001b00000700000120000014000001000006800000c000003400000c00000540000070000020000013000004c00000a000007800000d000001400000e000003c00001b00000280000130000070000004000000400000d0000034000012
  | 8 => 0x3c000013000006400000b000002c000005000003400001d000000c0000140000068000012000001c000018000004800001e0000068000002000006800000f000000000001100000640000060000034000000000000c000009000007800001c000003800000b000005c00001b0000000000009000007800001b0000074000000000002400000d000003000001600000500000100000024000016000006c00001e000002400001e000000400001c0000038000011000004000001c0000064000005000001800001d000000c00001d000003000000400000240000020000008000013000001c000001000002000001d0000024000011000007400001c0000000000015000004c0000100000040000015
  | 9 => 0x0
  | 10 => 0x60000012000002400001e0000078000008000006c000003000002c000001000005c000004000001400001a0000034000001000001400001d0000014000010000000000000e000001800001900000480000000000070000016000003800000b0000054000001000004c000019000000000001d000003800001900000700000000000074000004000001c000012000005800001e0000034000012000002000000200000340000020000074000006000000c00001c00000100000070000038000009000004400000f000006000000f000000c0000010000028000010000004000001c00000400000140000024000013000005400000c000004c00000a000005800000500000700000030000020000008
  | 11 => 0x44000005000004800001d0000074000010000005c0000060000058000002000003c00000800000280000150000010000011000005c00001c000005c00001800000000000150000024000016000006c000000000002c0000020000040000011000006000000a0000010000002000000000000b00000400000020000004000000000002c000009000000c00001500000140000040000028000015000007800001700000280000170000020000007000004c00000c0000050000004000002000000e000005c00000d000006c00000d000003c000005000004c0000120000048000010000006000001e000002000000a0000038000006000003400000b000000400000500000380000140000064000002
  | 12 => 0x2c0000100000020000006000001800000e000006000000d000006c0000190000044000007000000400001e0000060000009000003800000d00000380000140000000000002000005c000008000001c000000000001000000c00000680000100000020000018000005800000b000000000000e000006800000b00000540000000000038000003000006c00000300000380000050000070000003000005800001500000700000150000028000001000004000000f000002000000e0000070000012000000c00001e000004400001e0000018000002000005000000100000040000190000034000018000002800001c000002800001d0000038000014000007400001600000400000180000050000018
  | 13 => 0x1c00000d00000580000010000004000017000001000001c000005000001e000002000001b0000068000005000001c0000160000044000012000004400000b000000000001d00000200000170000060000000000006c0000130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c000006000007000000a0000064000006000003400000b000006400000b0000050000002000000400001e000003c000003000001800001a00000640000020000070000002000004c00001b000005800001d000007400000c0000018000017000007400000d000004c0000140000034000012000001800000b000001c0000140000034000001
  | 14 => 0x0
  | 15 => 0x44000005000004800001d0000074000010000005c0000060000058000002000003c0000080000028000015000001400001d0000054000004000005400001e0000000000003000004c00000c000006800000000000180000120000044000014000002800001e000003000000600000000000020000044000006000000c000000000000800001b000006800001b000000800000e000001000001b000003000000300000100000030000070000009000005000000b0000024000008000006800001e00000000000160000030000014000006400000000000640000080000038000017000005800000c000002c000006000002c0000140000024000011000001000000500000680000150000040000003
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x6400000b0000054000008000002000001d00000040000070000014000017000000800001e0000058000009000002c000008000002400000f00000240000040000000000013000004400000e0000050000000000001c000015000002800001e000003c00000e0000048000009000000000000300000280000090000050000000000000c00001900000640000140000054000017000002c0000140000008000010000002c000010000003c0000110000060000007000004c00001e000003400000f00000780000120000040000016000006400000500000300000150000004000011000002000000a0000010000005000001000001b000005c000009000006000001e0000004000002000000c000012
  | 1 => 0x5000000f000005c0000190000064000011000001c0000120000010000006000003800001800000780000010000040000006000007800001300000780000030000000000016000001400001a000003c000000000003400000800000580000040000008000006000005400001a0000000000013000005800001a0000034000000000004c0000180000074000011000001c0000120000038000011000002c00001a000003800001a00000140000100000020000017000005c00001100000480000100000008000015000004000001c00000140000160000038000015000005400000a000002800001c000001400000e000001400001a000005400001300000780000160000024000012000006c000007
  | 2 => 0x40000180000030000009000002400001500000140000040000064000016000002800001a000004400000e000003800000d000000c000005000000c000016000000000001b000004000000f0000044000000000005c00000700000300000050000048000017000000c000011000000000001000000300000110000060000000000004000001e000000400000700000300000160000060000007000002800001200000600000120000034000017000006c000004000005400001d000000c00000d000002c00000a000005800000c000005000001c0000044000019000007800001a000006c00001a000007400000d0000074000002000001000000b000004c000010000003c00001e0000038000016
  | 3 => 0x2400001e000003c000013000004c0000030000038000005000002000000c0000070000011000007400000200000500000170000058000010000005800001b000000000000c0000038000011000002c000000000006000000a000005000001d000007800001c00000140000120000000000006000005000001200000240000000000018000013000006800001b000000800000e000001000001b000003000000300000100000030000070000009000005000000b00000000000000000078000006000004c000000000004800001b0000078000017000000000000c0000068000003000002800001c000001400000e000001400001a000005400001300000780000160000024000012000006c000007
  | 4 => 0x6800000400000080000110000044000013000001800000b000007800000e000003000001900000200000170000008000018000006c00000e000006c00000c000000000001a000005000000b0000074000000000005400000100000580000040000008000006000005400001a0000000000013000005800001a0000034000000000004c000018000000400000700000300000160000060000007000002800001200000600000120000034000017000006c00000400000700000120000058000017000003c0000010000024000003000005000000a000002c0000060000004000009000004800000700000240000130000024000016000003400001c000005c00001500000280000140000078000019
  | 5 => 0x1c00000d00000580000010000004000017000001000001c000005000001e000002000001b00000680000050000040000006000007800001300000780000030000000000016000001400001a000003c0000000000034000008000001400000f000005c0000070000024000014000000000001100000140000140000028000000000004400001c000006c00000300000380000050000070000003000005800001500000700000150000028000001000004000000f0000058000016000003400000f0000004000005000004c000005000002800000b0000060000017000002c000013000002000000a0000010000005000001000001b000005c000009000006000001e0000004000002000000c000012
  | 6 => 0x28000017000006c00001c0000070000018000004c0000090000008000003000001c00000c000003c000010000004800001e0000068000002000006800000f000000000001100000640000060000034000000000000c00000900000680000100000020000018000005800000b000000000000e000006800000b0000054000000000003800000300000640000140000054000017000002c0000140000008000010000002c000010000003c0000110000060000007000000000000b00000300000150000014000013000004c00001c0000040000018000005c0000170000068000007000005c000015000006c00001a000006c0000040000020000016000001c000001000007800001d000007000000d
  | 7 => 0x28000017000006c00001c0000070000018000004c0000090000008000003000001c00000c000003c000010000007000001a000001800000a000001800000d0000000000017000000400001e000000c000000000003c00000e00000740000190000070000016000003c00001700000000000120000074000017000006c000000000004800001a000001800000b0000028000008000005000000b000007400000f000005000000f000004000000e000001c000018000006400001c0000024000019000004400000600000480000110000034000001000001000000c0000000000019000006c00001a000007400000d0000074000002000001000000b000004c000010000003c00001e0000038000016
  | 8 => 0x0
  | 9 => 0x3800001a0000034000002000000800000f0000020000019000002400001d0000040000017000005400000a0000010000011000005c00001c000005c00001800000000000150000024000016000006c000000000002c000002000001000000c00000180000120000004000010000000000001a00000100000100000020000000000006800000a000000800000e000006000000d000004400000e00000500000050000044000005000006800000f000005c000008000000c00000d0000008000013000002400000c000007800001800000680000100000020000014000002c00001a000006c00001a000007400000d0000074000002000001000000b000004c000010000003c00001e0000038000016
  | 10 => 0x1400001b000007400000e000003800000c00000640000140000004000011000004c000006000005c000008000004800001e0000068000002000006800000f000000000001100000640000060000034000000000000c000009000001400000f000005c0000070000024000014000000000001100000140000140000028000000000004400001c000001000001c000004400001a000000c00001c000002400000a000000c00000a000005400001e000003c00001000000480000100000048000010000001800001000000540000040000010000002000005400000e0000044000010000002800001c000001400000e000001400001a000005400001300000780000160000024000012000006c000007
  | 11 => 0x5c00001900000700000150000054000012000005800001e000004400000a0000034000009000004c00000c0000040000006000007800001300000780000030000000000016000001400001a000003c0000000000034000008000002800001e000003c00000e0000048000009000000000000300000280000090000050000000000000c000019000001c000012000005800001e0000034000012000002000000200000340000020000074000006000000c00001c000006c000018000003400000f000004800000b000000c000017000003000001000000700000160000000000007000003000000f00000180000170000018000019000004c00001d000001400000e0000044000003000005000001b
  | 12 => 0x6c00001c000003800001a0000068000009000002c00000f0000060000005000005800001400000640000060000060000009000003800000d00000380000140000000000002000005c000008000001c000000000001000000c000006000000a000001400000f0000018000003000000000000100000600000030000044000000000000400001d000007000000a000006800001b000005400000a00000040000080000054000008000005c00001800000300000130000024000008000002000000e0000048000013000004000000d00000440000140000030000015000004c000001000007400000d0000078000016000007800000100000080000150000064000008000005c00000f000001c00000b
  | 13 => 0x0
  | 14 => 0x5000000f000005c0000190000064000011000001c000012000001000000600000380000180000078000001000001c0000160000044000012000004400000b000000000001d00000200000170000060000000000006c00001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000001000001c000012000004c000018000000c00001c0000064000016000004800000a000005400000b000007400000c000006000000b000001c000008000004c000008000003800000f0000068000017000005c000011000004800000700000240000130000024000016000003400001c000005c00001500000280000140000078000019
  | 15 => 0x20000006000000c00000a000002800000d00000240000010000038000015000004800001600000300000130000058000010000004800001e00000480000080000000000007000000c00001c0000024000000000003800000b00000300000050000048000017000000c000011000000000001000000300000110000060000000000004000001e00000200000190000074000011000002000001800000140000100000048000006000004800001b000003c000013000002c00001b000005c00001100000200000120000010000012000004000001a000003000000d000003400000f000007400000d0000078000016000007800000100000080000150000064000008000005c00000f000001c00000b
  | _ => 0

private def wordsT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x2c0000100000020000006000001800000e000006000000d000006c0000190000044000007000000400001e0000044000012000007000001a00000700000090000000000004000003c000010000003800000000000200000180000044000014000002800001e000003000000600000000000020000044000006000000c000000000000800001b000002c000012000003400001d000004800000200000380000140000054000013000004400001a000001400000d00000140000010000008000013000007400000b000007800000b000006c00000900000700000140000050000004000004c0000100000064000008000006400000600000300000020000068000011000003800001c000002c000004
  | 1 => 0x4800001d0000078000007000001c000006000007000000a00000400000180000064000003000006c000004000000400000c00000740000070000074000006000000000000d0000028000015000007800000000000680000100000048000017000006c000013000005000000a0000000000018000004800000a0000014000000000006000000e000001c000012000005c0000060000044000005000004c0000160000008000005000006c0000160000020000004000004c00000a0000050000004000002c0000110000054000011000005800001c000000400000e0000038000009000005400000300000680000110000068000005000002800000c0000004000009000005800000d0000010000018
  | 2 => 0x1c0000160000044000012000004400000b000000000001d00000200000170000060000000000006c0000130000040000011000006000000a0000010000002000000000000b00000400000020000004000000000002c000009000007800001800000480000020000060000011000001000001c000002c00001200000140000030000008000007000006000000b0000058000017000002400001c000005000001c00000480000060000074000003000000c00000d000006c00001a000007400000d0000074000002000001000000b000004c000010000003c00001e0000038000016
  | 3 => 0x4800001d0000078000007000001c000006000007000000a00000400000180000064000003000006c0000040000040000006000007800001300000780000030000000000016000001400001a000003c000000000003400000800000200000180000030000005000000800000100000000000150000020000001000004000000000000540000140000030000016000006800001b000006c0000180000054000001000005400001c0000048000008000000800000900000100000070000038000009000004400000f000006000000f000000c0000010000028000010000004000001c000002000000a0000010000005000001000001b000005c000009000006000001e0000004000002000000c000012
  | 4 => 0x6400000b0000054000008000002000001d00000040000070000014000017000000800001e0000058000009000003c000019000000400000c000000400001c000000000000900000680000050000040000000000004800001700000680000100000020000018000005800000b000000000000e000006800000b00000540000000000038000003000001c000007000006c000003000003c000009000006c0000050000040000013000007800001c0000064000002000003400000f0000078000006000000400000a000004000000a000000800000b0000044000015000005400001d000002c0000060000054000003000005400000a00000500000180000008000012000003400001a0000020000011
  | 5 => 0x78000007000004c000016000005800000a000006800001b0000018000009000005400000500000380000110000020000003000003c000019000003c000011000000000000b000004800000d000005c00000000000580000040000004000003000004400001400000200000040000000000016000000400000400000080000000000058000012000003c00001c000000800000e000002400001a0000034000006000002000001e0000010000002000000c0000080000050000004000002000000e000005c00000d000006c00000d000003c000005000004c0000120000048000010000003c00000b000005c000015000005c000008000004000000d0000038000002000007400001b000006400001a
  | 6 => 0x7400000e000001c00000d000003400001400000540000170000030000012000002c00000a000007000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048000017000006c000013000005000000a0000000000018000004800000a0000014000000000006000000e000003400000c000001c000016000004000000b0000004000012000006000000c00000400000180000014000005000004000001c0000064000005000001800001d000000c00001d000003000000400000240000020000008000013000006c00001a000007400000d0000074000002000001000000b000004c000010000003c00001e0000038000016
  | 7 => 0x0
  | 8 => 0x60000012000002400001e0000078000008000006c000003000002c000001000005c000004000001400001a000000400000c00000740000070000074000006000000000000d000002800001500000780000000000068000010000005400000100000400000110000034000016000000000001c0000054000016000002c00000000000700000060000004000007000005c000006000006c000018000005c000009000006400000f0000048000019000002c000016000007400000c000006000000b000001c000008000004c000008000003800000f0000068000017000005c00001100000680000110000034000018000003400001200000140000060000040000014000002c000016000000800000c
  | 9 => 0x3c000013000006400000b000002c000005000003400001d000000c0000140000068000012000001c0000180000040000006000007800001300000780000030000000000016000001400001a000003c0000000000034000008000006000000a000001400000f0000018000003000000000000100000600000030000044000000000000400001d000004800000200000280000080000048000015000003000000c000000000001b0000020000009000001c000001000007400000c000006000000b000001c000008000004c000008000003800000f0000068000017000005c000011000004c0000100000064000008000006400000600000300000020000068000011000003800001c000002c000004
  | 10 => 0x10000003000004400000500000140000160000050000010000001c00001a000002400000b00000180000190000020000003000003c000019000003c000011000000000000b000004800000d000005c000000000005800000400000200000180000030000005000000800000100000000000150000020000001000004000000000000540000140000030000016000005c0000060000000000019000004000000a0000008000003000002c000001000000000000b00000280000020000010000007000006c0000160000074000016000005c00001200000640000090000024000008000004c0000100000064000008000006400000600000300000020000068000011000003800001c000002c000004
  | 11 => 0x6800000400000080000110000044000013000001800000b000007800000e00000300000190000020000017000000c0000050000064000015000006400001200000000000080000078000001000007000000000000400000110000008000006000000c0000090000040000008000000000000d000000800000800000100000000000034000005000003c00000c00000280000080000004000003000004c000001000007400000e00000780000160000050000011000001c00001400000240000080000058000003000002c0000030000034000019000000800001c0000070000012000004400001d000006000001e000006000000700000380000170000050000019000001800000c000004800000f
  | 12 => 0x0
  | 13 => 0x80000110000060000012000004800000b0000028000008000004c00000d0000050000015000000c00001c000001800000a000004c00000b000004c00000500000000000100000074000002000006400000000000040000030000054000001000002000001800000200000110000030000000000003c00000400000600000060000060000002000006c00000300000380000050000070000003000005800001500000700000150000028000001000004000000f000005c000011000000c00000d00000700000010000038000001000006400001d000002c00001e0000078000006000000c00001b000004400001d000004400000e000007000000f00000240000130000030000018000001400001e
  | 14 => 0x4800001d0000078000007000001c000006000007000000a00000400000180000064000003000006c0000040000034000001000001400001d0000014000010000000000000e000001800001900000480000000000070000016000006c000013000005c000007000000c000004000005c0000180000040000011000000800001b0000044000017000006800001b000000800000e000001000001b000003000000300000100000030000070000009000005000000b0000008000013000001c0000140000060000017000003000001700000440000100000014000008000002000000e000001c000001000004c000010000004c00000c0000060000004000005400000300000700000190000058000008
  | 15 => 0x6c00001c000003800001a0000068000009000002c00000f00000600000050000058000014000006400000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000016000004c00001a000004000000c00000500000050000010000008000001800000a000001800001c0000020000019000000c000015000001800001900000480000140000018000014000002c00001d00000780000010000038000009000004800001000000340000060000058000006000006800001300000100000190000064000005000004800000700000240000130000024000016000003400001c000005c00001500000280000140000078000019
  | _ => 0

private def wordsT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x3800001a0000034000002000000800000f0000020000019000002400001d0000040000017000005400000a0000010000011000005c00001c000005c00001800000000000150000024000016000006c000000000002c00000200000780000110000058000004000003c0000160000024000011000007000001d000002c000014000000c000007000005800001e0000040000013000000400001e000000c0000180000004000018000001c00000a000001400001a000001c00001400000240000080000058000003000002c0000030000034000019000000800001c00000700000120000040000014000002000000a0000020000017000003c000012000004400001d00000080000040000018000005
  | 1 => 0x78000007000004c000016000005800000a000006800001b0000018000009000005400000500000380000110000074000007000001000001100000100000130000000000005000002c0000140000008000000000002800001e000001c000015000006000000a000000c0000030000070000019000005c000011000004400000e0000078000002000000800000e000006000000d000004400000e00000500000050000044000005000006800000f000005c0000080000024000008000004000001c000003c00001a000005c00001a000007800000a000001c00000500000140000010000040000014000002000000a0000020000017000003c000012000004400001d00000080000040000018000005
  | 2 => 0x3400000200000040000180000060000019000000c000015000003c000007000001800001c000001000001b000001800000a000004c00000b000004c0000050000000000010000007400000200000640000000000004000003000000c000009000000800000600000700000090000008000019000000c00000e0000050000001000001800000d00000140000040000074000011000006c000004000004c00001c000006c00001c000000c000016000002c00001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x30000009000005000000f000003c00000400000740000110000054000010000006c000002000004800000d0000010000011000005c00001c000005c00001800000000000150000024000016000006c000000000002c000002000003000000c0000030000005000007000000e0000038000011000004800000e000001c000007000006000000a0000038000005000003400001d000006800000500000400000040000068000004000006c00000c0000018000019000006800001e000007400000c000000800001400000040000140000010000016000000c00000b000002c00001b000005800000c000002c000006000002c0000140000024000011000001000000500000680000150000040000003
  | 4 => 0x80000110000060000012000004800000b0000028000008000004c00000d0000050000015000000c00001c000004800001e0000068000002000006800000f000000000001100000640000060000034000000000000c000009000007400000600000040000030000068000000000000800000f000004c00000d0000000000001000006c0000150000020000019000000c000015000001800001900000480000140000018000014000002c00001d000007800000100000700000120000014000001000006800000c000003400000c00000540000070000020000013000004c00000a000006000001e000003000000f0000030000013000001c00001b000002800001c000000c0000060000024000017
  | 5 => 0x40000180000030000009000002400001500000140000040000064000016000002800001a000004400000e0000060000009000003800000d00000380000140000000000002000005c000008000001c000000000001000000c000001000000d0000000000001000001800000e00000400000140000044000003000001c000008000003c000008000004800000200000780000180000074000002000006400000e000007400000e000004400000b000005400000a00000780000060000030000015000004c0000040000064000004000001c000017000003400001b000006c000018000005c000015000006c00001a000006c0000040000020000016000001c000001000007800001d000007000000d
  | 6 => 0x0
  | 7 => 0x5c00001900000700000150000054000012000005800001e000004400000a0000034000009000004c00000c0000034000001000001400001d0000014000010000000000000e000001800001900000480000000000070000016000001400000f0000000000000000006c000000000003800000b000007800001700000000000070000010000001000004400001a0000048000002000001400001a000003c00001b000001400001b000001000001300000640000060000044000016000003400000f00000480000190000024000019000001400000c000006c000006000001800001a000004400001d000006000001e000006000000700000380000170000050000019000001800000c000004800000f
  | 8 => 0x40000180000030000009000002400001500000140000040000064000016000002800001a000004400000e0000060000009000003800000d00000380000140000000000002000005c000008000001c000000000001000000c000002800001e000006400000d00000600000100000064000000000007800001e000002000001c000006800000d000006800001b000000800000e000001000001b000003000000300000100000030000070000009000005000000b000004c00000a0000050000004000002c0000110000054000011000005800001c000000400000e0000038000009000002000000a0000010000005000001000001b000005c000009000006000001e0000004000002000000c000012
  | 9 => 0x4000000c0000018000014000005000001a0000048000002000007000000b000001400000d0000060000007000005c00001c0000040000006000004000000e000000000001400000340000120000020000000000002400001b000000400000300000700000160000014000019000003c000003000005000000f000007000001d0000058000019000005800001e0000040000013000000400001e000000c0000180000004000018000001c00000a000001400001a000005c000011000000c00000d00000700000010000038000001000006400001d000002c00001e0000078000006000006c00001a000007400000d0000074000002000001000000b000004c000010000003c00001e0000038000016
  | 10 => 0x180000140000028000017000005c00000200000780000180000068000008000007400000100000240000160000078000013000000800001800000080000190000000000012000005400000a0000004000000000001400000f000003c00000e000001400000f000000000000800000740000110000000000017000002800001e0000054000016000006800001b000000800000e000001000001b000003000000300000100000030000070000009000005000000b000001800001a000005400001d000002800000700000140000070000050000011000003c000018000006000000b00000100000050000008000012000000800001d000006c000014000003000000f00000400000010000044000009
  | 11 => 0x0
  | 12 => 0x78000007000004c000016000005800000a000006800001b000001800000900000540000050000038000011000002800001b000004c00000b0000000000015000006c0000120000014000000000003000000b000001400001c000007800001c000003800000b000005c00001b0000000000009000007800001b0000074000000000002400000d000003c00000c0000064000014000004c00000c0000068000016000004c0000160000024000004000000800001d0000044000016000003400000f00000480000190000024000019000001400000c000006c000006000001800001a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 13 => 0x1c00000d00000580000010000004000017000001000001c000005000001e000002000001b00000680000050000044000012000001800000a000004c00000c000003c0000010000000000002000007400000d0000078000015000001c0000150000068000010000006400001c000000000001e000001c00001c00000380000000000078000002000004c000009000002c00000f0000058000009000001000000100000580000010000078000003000004400000e00000140000010000008000013000007400000b000007800000b000006c000009000007000001400000500000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 14 => 0x2400001e000003c000013000004c0000030000038000005000002000000c000007000001100000740000020000058000010000003800000d000006800001400000580000180000060000006000001c0000110000060000016000002400001b00000740000190000028000005000000000000c0000024000005000004800000000000300000070000050000010000005c000006000003c0000100000038000013000003c000013000003000001a00000340000120000008000013000001c0000140000060000017000003000001700000440000100000014000008000002000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 15 => 0x5c00001900000700000150000054000012000005800001e000004400000a0000034000009000004c00000c0000050000017000005c00001c00000600000080000074000015000001800001b00000240000150000048000009000005c000007000004c00001a000007400001e000000000000a000005c00001e000003c000000000002800000b000006c00000300000380000050000070000003000005800001500000700000150000028000001000004000000f0000030000015000002c00001b000005000000e000002800000e0000024000003000007800001100000440000160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def wordsT0B4 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x78000007000004c000016000005800000a000006800001b000001800000900000540000050000038000011000005800000e0000044000012000003400000b000006c0000020000018000011000006000000b0000024000015000001400000f000005c0000070000024000014000000000001100000140000140000028000000000004400001c0000054000017000001000001c000002000001700000600000060000020000006000006400001200000240000160000058000017000003c000003000004000000500000200000050000004000015000006000001a000006800001e000006c00001a000007400000d0000074000002000001000000b000004c000010000003c00001e0000038000016
  | 1 => 0x1400001b000007400000e000003800000c00000640000140000004000011000004c000006000005c0000080000060000009000007800001300000540000080000024000010000000c00000c000002400000e0000008000009000001400000f000005c0000070000024000014000000000001100000140000140000028000000000004400001c000004800000200000780000180000074000002000006400000e000007400000e000004400000b000005400000a000002000000e0000070000012000000c00001e000004400001e0000018000002000005000000100000040000190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x4000000c0000018000014000005000001a0000048000002000007000000b000001400000d00000600000070000050000019000005c00001c0000038000005000004400000e00000740000080000064000017000003800001c000001000000c00000180000120000004000010000000000001a00000100000100000020000000000006800000a000004800000200000780000180000074000002000006400000e000007400000e000004400000b000005400000a000001800001a000005400001d000002800000700000140000070000050000011000003c000018000006000000b00000080000120000004000009000000400001e000007400000a000001800001700000200000100000060000014
  | 3 => 0x700000150000068000004000001000001e0000040000013000004800001b000000400000f000002c0000140000020000018000002400000f000004800000e0000050000006000001000001c0000020000007000006000001900000680000100000020000018000005800000b000000000000e000006800000b00000540000000000038000003000006800001b000000800000e000001000001b000003000000300000100000030000070000009000005000000b0000064000005000002800000200000540000180000068000018000002c00000e0000040000007000001c000014000005400000300000680000110000068000005000002800000c0000004000009000005800000d0000010000018
  | 4 => 0x20000006000000c00000a000002800000d000002400000100000380000150000048000016000003000001300000580000190000028000018000003800000000000680000100000038000008000000000000600000080000020000044000014000002800001e000003000000600000000000020000044000006000000c000000000000800001b000003000001600000500000100000024000016000006c00001e000002400001e000000400001c00000380000110000030000015000002c00001b000005000000e000002800000e0000024000003000007800001100000440000160000038000002000001c000001000001c0000180000044000008000002c00000600000640000130000034000010
  | 5 => 0x0
  | 6 => 0x6400000b0000054000008000002000001d00000040000070000014000017000000800001e000005800000900000580000100000008000018000003c000007000000c000014000000400001c000001000000f000006c00001d000005c000007000004c00001a000007400001e000000000000a000005c00001e000003c000000000002800000b000005c000006000007000000a0000064000006000003400000b000006400000b0000050000002000000400001e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000019000002800001c0000028000015000002c000007000007400000d0000048000005000005c00000e
  | 7 => 0x58000001000004000000c000003000001c000004400001a000005c000013000000c00000e000000800001d000000c000005000001400001d00000500000070000060000011000006c00000d000001000001b000007000001c000003c00000e000001c000015000006c00001d0000000000014000003c00001d000007800000000000500000160000024000001000003c00000c00000780000010000070000007000007800000700000600000150000068000005000003400000f0000078000006000000400000a000004000000a000000800000b0000044000015000005400001d000002000000a0000010000005000001000001b000005c000009000006000001e0000004000002000000c000012
  | 8 => 0x4800001d0000078000007000001c000006000007000000a00000400000180000064000003000006c0000040000074000007000007000001a000006400000d000005400001d0000038000010000000c00000d0000058000014000002800001e000003c00000e0000048000009000000000000300000280000090000050000000000000c0000190000050000010000005c000006000003c0000100000038000013000003c000013000003000001a000003400001200000780000060000030000015000004c0000040000064000004000001c000017000003400001b000006c000018000004800000700000240000130000024000016000003400001c000005c00001500000280000140000078000019
  | 9 => 0x58000001000004000000c000003000001c000004400001a000005c000013000000c00000e000000800001d000005000001700000740000070000018000014000000400000c000000c0000020000020000005000002000000b000002c0000020000004000003000006800000d0000000000019000002c00000d0000058000000000006400000c0000078000018000004c000009000001c000018000005400000d000001c00000d0000048000008000001000001b000006800001e000007400000c000000800001400000040000140000010000016000000c00000b000002c00001b000004400001d000006000001e000006000000700000380000170000050000019000001800000c000004800000f
  | 10 => 0x0
  | 11 => 0x3800001a0000028000017000004c0000010000018000008000007800000c00000780000190000014000003000000400000c00000740000070000074000006000000000000d000002800001500000780000000000068000010000006000000a000001400000f0000018000003000000000000100000600000030000044000000000000400001d000005800001e0000040000013000000400001e000000c0000180000004000018000001c00000a000001400001a000003400000f0000078000006000000400000a000004000000a000000800000b0000044000015000005400001d000007400000d0000078000016000007800000100000080000150000064000008000005c00000f000001c00000b
  | 12 => 0x440000050000020000006000006800001b000002000001000000300000050000010000017000003800001a0000040000006000007800001300000780000030000000000016000001400001a000003c00000000000340000080000020000018000003000000500000080000010000000000015000002000000100000400000000000054000014000003c00000c0000064000014000004c00000c0000068000016000004c0000160000024000004000000800001d000003400000f0000078000006000000400000a000004000000a000000800000b0000044000015000005400001d000002000000a0000010000005000001000001b000005c000009000006000001e0000004000002000000c000012
  | 13 => 0x7400000e000002c00001000000400000030000030000009000006000000f00000700000130000060000018000005400000400000500000170000050000002000000000001900000600000070000028000000000004c00001a000006c000013000006400000d000007800000f0000000000005000006c00000f000005c00000000000140000150000024000001000003c00000c00000780000010000070000007000007800000700000600000150000068000005000007400000c000006000000b000001c000008000004c000008000003800000f0000068000017000005c0000110000040000014000002000000a0000020000017000003c000012000004400001d00000080000040000018000005
  | 14 => 0x20000006000005000000f000000c00000c0000078000012000004c00001c000004c000001000006c000007000003800000d000000c000005000000c000016000000000001b000004000000f0000044000000000005c000007000001000000c00000180000120000004000010000000000001a00000100000100000020000000000006800000a0000050000010000005c000006000003c0000100000038000013000003c000013000003000001a0000034000012000006000000b0000058000017000002400001c000005000001c00000480000060000074000003000000c00000d0000018000017000000c00001b000000c00001c000006400001e00000480000070000060000011000002800001d
  | 15 => 0x3800001a00000000000000000058000019000000000001400000600000090000018000000000001c000004000001800000a000004c00000b000004c0000050000000000010000007400000200000640000000000004000003000006c000013000006400000d000007800000f0000000000005000006c00000f000005c0000000000014000015000000400000700000300000160000060000007000002800001200000600000120000034000017000006c000004000006000000b0000058000017000002400001c000005000001c00000480000060000074000003000000c00000d000002c0000060000054000003000005400000a00000500000180000008000012000003400001a0000020000011
  | _ => 0

private def wordsT0B5 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x300000030000028000017000006400001c000003c000007000006800001a000000c000010000002c000012000000c00000500000640000150000064000012000000000000800000780000010000070000000000004000001100000680000100000020000018000005800000b000000000000e000006800000b000005400000000000380000030000078000018000004c000009000001c000018000005400000d000001c00000d0000048000008000001000001b000001c00001400000240000080000058000003000002c0000030000034000019000000800001c00000700000120000034000018000005800000c00000580000090000048000003000002000000a000005400000b0000004000006
  | 1 => 0x60000008000005c00001900000180000100000004000008000004c000019000003c00001e0000078000013000002400000f000003400000100000340000170000000000018000007000000300000580000000000044000014000007800001c000003800000b000005c00001b0000000000009000007800001b0000074000000000002400000d000000400000700000300000160000060000007000002800001200000600000120000034000017000006c000004000006c00001800000440000160000038000010000001c000010000007000001e000005400000f000003c000003000004400001d000006000001e000006000000700000380000170000050000019000001800000c000004800000f
  | 2 => 0x4c00000c0000030000009000000c0000110000010000004000005400001c000003800001b000000c000011000003c000019000000400000c000000400001c0000000000009000006800000500000400000000000048000017000002800001e000003c00000e0000048000009000000000000300000280000090000050000000000000c000019000004800000200000780000180000074000002000006400000e000007400000e000004400000b000005400000a000003c000003000001800001a00000640000020000070000002000004c00001b000005800001d000007400000c00000080000120000004000009000000400001e000007400000a000001800001700000200000100000060000014
  | 3 => 0x1c00001e00000640000050000004000008000005000001b000004800001e000005c00000b0000074000018000005c00001c0000040000006000004000000e000000000001400000340000120000020000000000002400001b0000020000018000003000000500000080000010000000000015000002000000100000400000000000054000014000001000001c000004400001a000000c00001c000002400000a000000c00000a000005400001e000003c00001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000002000001c000001000001c0000180000044000008000002c00000600000640000130000034000010
  | 4 => 0x0
  | 5 => 0x80000110000020000006000004400000d000006400001900000400000070000048000006000006c00000a0000074000007000001000001100000100000130000000000005000002c0000140000008000000000002800001e0000034000008000001000000c000002c000015000000000000700000340000150000068000000000001c000011000006000000d0000024000001000004800000d000005c00001d000004800001d00000080000190000070000003000000c00000d000006800001e000001400001300000480000130000028000018000005c00000c00000300000150000078000016000003c00000b000003c000010000000400001a0000070000004000006c000017000004c000015
  | 6 => 0x40000180000068000004000005c00000700000080000180000054000015000006000001d0000038000019000001400001d0000054000004000005400001e0000000000003000004c00000c000006800000000000180000120000040000011000006000000a0000010000002000000000000b00000400000020000004000000000002c000009000000400000700000300000160000060000007000002800001200000600000120000034000017000006c000004000002c00001b000005c00001100000200000120000010000012000004000001a000003000000d000003400000f00000680000110000034000018000003400001200000140000060000040000014000002c000016000000800000c
  | 7 => 0x780000070000004000018000005000001c000005c0000050000038000008000000c00001a0000060000000000001400001d0000054000004000005400001e0000000000003000004c00000c000006800000000000180000120000034000008000001000000c000002c000015000000000000700000340000150000068000000000001c000011000006c00000300000380000050000070000003000005800001500000700000150000028000001000004000000f0000024000008000004000001c000003c00001a000005c00001a000007800000a000001c00000500000140000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 8 => 0x30000009000006c00001c000001800000e000003c000016000005400001a00000100000100000070000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000050000048000017000000c000011000000000001000000300000110000060000000000004000001e0000028000008000006c000003000005c000008000001c000019000005c000019000001800000d0000058000009000005400001d000006c00001800000100000090000008000009000002000000d000001800001600000580000170000050000019000002800001c0000028000015000002c000007000007400000d0000048000005000005c00000e
  | 9 => 0x0
  | 10 => 0x6c00001c000003800001a0000068000009000002c00000f0000060000005000005800001400000640000060000034000001000001400001d0000014000010000000000000e0000018000019000004800000000000700000160000008000006000000c0000090000040000008000000000000d000000800000800000100000000000034000005000003400001d0000004000007000000800001d00000180000110000008000011000003800001400000280000150000008000013000001c0000140000060000017000003000001700000440000100000014000008000002000000e00000080000120000004000009000000400001e000007400000a000001800001700000200000100000060000014
  | 11 => 0x7400000e000001c00000d000003400001400000540000170000030000012000002c00000a0000070000003000002c000008000002400000f00000240000040000000000013000004400000e0000050000000000001c000015000007800001c000003800000b000005c00001b0000000000009000007800001b0000074000000000002400000d000004400001a0000048000002000001400001a000003c00001b000001400001b00000100000130000064000006000005c000011000000c00000d00000700000010000038000001000006400001d000002c00001e0000078000006000005400000300000680000110000068000005000002800000c0000004000009000005800000d0000010000018
  | 12 => 0x7400000e000001c00000d000003400001400000540000170000030000012000002c00000a0000070000003000002800001b000002c000008000002c00001d0000000000006000001c000018000005400000000000300000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004800000200000780000180000074000002000006400000e000007400000e000004400000b000005400000a000007400000c000006000000b000001c000008000004c000008000003800000f0000068000017000005c000011000002800001c000001400000e000001400001a000005400001300000780000160000024000012000006c000007
  | 13 => 0x500000170000058000010000005800001b000000000000c0000038000011000002c000000000006000000a000001c0000150000068000010000006400001c000000000001e000001c00001c000003800000000000780000020000050000010000005c000006000003c0000100000038000013000003c000013000003000001a0000034000012000007400000c000006000000b000001c000008000004c000008000003800000f0000068000017000005c00001100000100000050000008000012000000800001d000006c000014000003000000f00000400000010000044000009
  | 14 => 0x3800001a0000034000002000000800000f0000020000019000002400001d0000040000017000005400000a000001c0000160000044000012000004400000b000000000001d00000200000170000060000000000006c0000130000018000012000002400001b0000044000018000000000000800000180000180000030000000000002000000f000006800001b000000800000e000001000001b000003000000300000100000030000070000009000005000000b000005c000011000000c00000d00000700000010000038000001000006400001d000002c00001e0000078000006000005800000c000002c000006000002c0000140000024000011000001000000500000680000150000040000003
  | 15 => 0x3400000200000040000180000060000019000000c000015000003c000007000001800001c000001000001b000003c000019000000400000c000000400001c0000000000009000006800000500000400000000000048000017000004c00001a0000034000008000007000000e000000000000f000004c00000e000001c000000000003c0000010000024000001000003c00000c00000780000010000070000007000007800000700000600000150000068000005000002c00001b000005c00001100000200000120000010000012000004000001a000003000000d000003400000f000007400000d0000078000016000007800000100000080000150000064000008000005c00000f000001c00000b
  | _ => 0

private def wordsT0B6 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x0
  | 1 => 0x0
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | 2 => wordsT0B2 i
  | 3 => wordsT0B3 i
  | 4 => wordsT0B4 i
  | 5 => wordsT0B5 i
  | 6 => wordsT0B6 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 6 6 2 2 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN6P6K1
end

section
namespace WideSliceBlockN6P6K1
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 2) (Fin (2+1)) (Fin 2) (owner (show 6 ≤ 6 by decide)) := by
  apply block data 6 6 2 2 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 6 6 2 2 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 84 (words j) = true
    change ∀ k : Fin 98, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=49) (b:=49)
      (TensorFiniteWindows.join (s:=0) (a:=24) (b:=25)
      (TensorFiniteWindows.join (s:=0) (a:=12) (b:=12)
      (show ∀ k : Fin 12, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 12, test (12+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=24) (a:=12) (b:=13)
      (show ∀ k : Fin 12, test (24+k.val) from by decide +kernel)
      (TensorFiniteWindows.join (s:=36) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (36+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (42+k.val) from by decide +kernel))))
      (TensorFiniteWindows.join (s:=49) (a:=24) (b:=25)
      (TensorFiniteWindows.join (s:=49) (a:=12) (b:=12)
      (show ∀ k : Fin 12, test (49+k.val) from by decide +kernel)
      (show ∀ k : Fin 12, test (61+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=73) (a:=12) (b:=13)
      (show ∀ k : Fin 12, test (73+k.val) from by decide +kernel)
      (TensorFiniteWindows.join (s:=85) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (85+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (91+k.val) from by decide +kernel)))))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 84 (quots i) = true
    change ∀ k : Fin 84, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=42) (b:=42)
      (TensorFiniteWindows.join (s:=0) (a:=21) (b:=21)
      (TensorFiniteWindows.join (s:=0) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (10+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=21) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (21+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (31+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=42) (a:=21) (b:=21)
      (TensorFiniteWindows.join (s:=42) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (52+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=63) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (63+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (73+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 6 6 2 2 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 84, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=42) (b:=42)
      (TensorFiniteWindows.join (s:=0) (a:=21) (b:=21)
      (TensorFiniteWindows.join (s:=0) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (10+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=21) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (21+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (31+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=42) (a:=21) (b:=21)
      (TensorFiniteWindows.join (s:=42) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (52+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=63) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (63+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (73+k.val) from by decide +kernel))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 6 6 2 2 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 84, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=42) (b:=42)
      (TensorFiniteWindows.join (s:=0) (a:=21) (b:=21)
      (TensorFiniteWindows.join (s:=0) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (10+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=21) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (21+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (31+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=42) (a:=21) (b:=21)
      (TensorFiniteWindows.join (s:=42) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (42+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (52+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=63) (a:=10) (b:=11)
      (show ∀ k : Fin 10, test (63+k.val) from by decide +kernel)
      (show ∀ k : Fin 11, test (73+k.val) from by decide +kernel))))
end WideSliceBlockN6P6K1
end

section
namespace WideSliceBlockN6P6K3
open TensorSliceBlock.Numeric
def topY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x998fcb
  | 1 => 0x1931982
  | 2 => 0x380fd3
  | 3 => 0xb70014
  | 4 => 0xbd3965
  | 5 => 0x1cf516c
  | _ => 0

def topZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x1824af27
  | 1 => 0x1467e3b7
  | 2 => 0x18fe373b
  | 3 => 0x1bb8c6de
  | 4 => 0x27205251
  | 5 => 0x1084d87
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x2d1e514a
  | 1 => 0xd2e8528
  | 2 => 0x3d6763c4
  | 3 => 0x5d6499b
  | 4 => 0x2c652d91
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0x60fc
  | 1 => 0x1e1
  | 2 => 0x44fe
  | 3 => 0x4222
  | 4 => 0x5c3e
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/1 with
  | 0 => 0xd6038
  | 1 => 0xd338f
  | 2 => 0x25b7c
  | 3 => 0x48c67
  | 4 => 0x8640
  | _ => 0

def data : Data := ⟨(fun i j => (topY i >>> (5*j))%32),
  (fun i j => (topZ i >>> (5*j))%32),
  (fun i j => (oldX i >>> (5*j))%32),
  (fun i j => (oldY i >>> (5*j))%32),
  (fun i j => (oldZ i >>> (5*j))%32)⟩
private def wordsT0B0 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x4c000019000007400001e0000028000005000002c000019000000400000100000580000020000020000015000003000000c000005800001b000004400000d000004c00001400000400000190000020000018000001c000019000004800000c00000040000030000070000007000003c000013000000c000004000004c00000f000002000001500000340000180000018000010000002c000007000000000000000000000000000000078000009000001c0000050000048000004000004c00001200000100000030000024000014000004000000b0000028000017000001c00001300000600000050000014000016000000c000007000004c000003000002c0000110000018000004000005c00000d000006c000016000006800000700000700000140000000000001000004000001b000005000001a00000600000080000058000001000005000001c000002400000c0000008000011000002c00000a
  | 1 => 0x4000010000007800000f000006000000c00000100000180000044000000000002000001500000440000090000048000000000005000001c0000038000012000000c00001a000003c0000060000058000017000006c00000f000001400000c000006800001e000003c00001d000001800001e000006c00000500000780000090000050000006000003c000012000000800001e00000440000120000000000000000000000000000000180000080000000000000000005c00000c00000240000020000008000006000001c000005000002400001a000001400000f000000800001c000006c0000040000000000000000000c0000070000014000016000005c000008000005c000006000004800000a000004400000e000004400001a000005c0000080000060000019000002800000d000003000001c000001400000d000007400000f000003c00000f000005c0000040000070000007000006800000a
  | 2 => 0xc0000110000014000012000005400001a000004c0000190000048000018000001400000e000002c00001500000780000090000054000009000003c0000060000038000012000004400000d0000060000009000006c000011000006400000c000000c000005000003c0000060000054000004000004000000b000004000000b000003800001d000002800001e0000010000019000003c00001b00000000000000000000000000000002c000019000001c0000050000044000015000003800000a0000044000008000005c000005000003400000e000006c000014000002c00001c000000400001c000003400001400000600000190000014000016000000800000c00000040000100000030000008000004c000015000006400001c000001000001a000005800000a000004c000003000001c0000060000018000005000003c00000f00000280000100000024000017000001c0000070000034000009
  | 3 => 0x5400001a000000c000011000004c0000190000040000007000002800000b000006c0000090000018000016000006c00000800000600000140000024000010000004000001900000380000120000018000012000000c00000a000001c00001c000006000000a00000300000090000040000008000002c000019000000800000d000000c000004000001c00000b0000058000006000006400001300000000000000000000000000000005800001300000480000040000024000002000000400000e0000014000013000001000001100000480000030000070000001000002800001b000005c00001900000040000170000004000017000001c000006000006c000005000000400000d00000300000190000060000001000006400000f0000000000012000001c000006000003000001c000001000001e000005000001900000380000180000010000011000007800001600000540000050000004000013
  | 4 => 0x1c000013000006c00001d000002c00001500000480000030000008000001000001000000a0000078000005000006000000c00000340000190000038000012000007400001800000040000130000028000010000006400001b000006c00000a0000024000002000001c00000f000007400001b0000028000003000007000001b000003800001d000003c00000b000003c000002000000400001c00000000000000000000000000000002400000c0000050000001000006c0000060000010000019000000c00001900000740000020000018000001000005c00001000000680000050000068000011000002c0000050000014000016000006800000900000500000010000010000018000002c0000190000010000019000001c00000b00000740000140000054000012000003000001c0000034000014000000000001a000006c000018000003c00001a000000000000800000640000050000014000018
  | 5 => 0x300000060000034000016000006c00001d000006800001000000100000030000070000000000000800000600000440000050000074000011000005400001b0000038000012000001c0000090000058000009000006c00000d00000700000030000068000005000003c000015000005c00001a000006800000e000006c000005000001c00001e000004000001d0000074000006000006c00000a00000000000000000000000000000001000001a0000010000019000004c000012000003800000a000000000000400000240000190000048000010000000000000a000001c0000100000048000003000003800000c000000c000007000001000001e000002800001c000003c000015000005800001e0000008000012000000c00001d00000340000180000078000008000004000001b000001c0000060000064000014000003400001d000002400000c000005800001e000001000001c000005000001c
  | 6 => 0x6400001c000005000000a000005400001a0000040000001000000c000010000004800000e000001800000c0000014000006000005400001800000280000040000070000005000002000001c0000018000002000001400000f00000300000150000060000008000005000001d0000034000008000006800000e0000064000017000003800001d000003c00000b000005800001b000006800000600000000000000000000000000000006000000100000240000020000010000019000007800001100000600000110000074000014000007800000a000007400001b0000068000013000002800000e000005800000a00000780000080000044000013000003c000017000007800000d0000054000002000000c000011000001800000f000004000001e000007000000d0000054000012000005800000a00000480000100000014000012000000c000015000006c000018000005c00001b000003800000b
  | 7 => 0x7800000f0000008000001000004c000019000006c000011000001800001b000002000000b0000038000012000002800000e000002800001b000005c000003000001000000e000005400001b000001c000002000006c00000d00000000000180000070000008000003c000015000000000000300000600000010000000000000000003c000014000004c00001d000005c00001800000580000130000000000000000000000000000000600000010000040000007000006800001700000480000040000044000018000004000001e000002c000018000006c00001d000002400000d000004c0000030000068000009000003000001c0000064000011000004c00001b000001c000003000006c0000090000028000018000005000000d0000058000018000002800000e000004000001b000002c000005000005c00001b000004c000009000004c000006000004c000019000003400001d0000020000014
  | 8 => 0x400000080000020000004000006400001c000005400001200000480000190000050000006000001000001e00000780000150000044000007000003000000b000003c000006000005c000003000001800000f000001c000002000001c00001a000006000001d00000700000080000020000003000006c00000500000440000020000030000010000007000000d000001400000b0000064000012000000000000000000000000000000030000010000005800001d000000800001c000005800001d000002c000001000004400001700000480000020000030000012000006c00000b000001c0000000000068000009000005800000a000005000001a000006000001700000200000030000004000009000002c000011000003800000d0000020000014000000800000c000006400001100000300000060000074000008000000c00001d000006400000d000007000000c000005000001c000004c00001c
  | 9 => 0x5c00001b000006000000c0000010000002000004800000d000003c00001a000002800001500000780000010000064000002000002800000b000006400000a000006800001d000005800000f000006c00001700000600000030000064000003000003c00001e000000c00000c0000070000008000004400000200000740000120000020000015000006c000008000000c0000100000078000000000000000000000000000000000000018000008000003800000a00000180000160000048000004000005c000000000000000000e000003c00001e000002c0000000000000000004000001c000014000001c00000600000680000090000004000017000000800000200000480000030000058000012000004c000013000004000000d0000064000000000001c00001200000480000140000070000018000005800001a000004000001c00000540000130000008000008000006000000b000002c000016
  | 10 => 0x0
  | 11 => 0x6400001c000006400001c000006800000d000006800001d000006400000e00000300000040000008000007000005400000d000004000000f000004400000d000006800001d0000024000010000005800001a0000020000006000000c00001b000006800000b0000004000018000006400000e000000c000004000006800000e000002400000c00000340000140000054000003000006c00000600000000000000000000000000000005800001300000400000070000068000017000004c000012000000400001d00000140000120000048000000000004800001a000007000000e00000740000180000044000013000003800000c000002400001500000280000130000040000006000005800000f000000800000a000007000001a00000140000170000078000008000004c000003000004000001b0000014000006000004c0000030000038000008000006800000900000340000140000028000018
  | 12 => 0x3c000017000006000000c000007800000f000001400000300000140000180000020000012000007400000500000740000090000034000004000005c000003000001000000e0000070000005000002c000016000000c000019000001000000b000003400001a0000030000007000003c0000190000058000013000002c000019000000c000004000000c000014000001c00000c000007800000c000000000000000000000000000000014000011000003000000d0000024000002000000c00000b0000030000011000001c00000c000003c000012000007800001b000000800001e0000078000002000002800000d00000240000150000004000017000002c000019000004c00000b0000044000000000006c000005000002800001b0000058000000000004c000003000005800000a000005000001a000007400000e0000068000010000004c00001c000005400001500000200000180000008000012
  | 13 => 0x400001000000240000140000028000005000000c00001b000007800000e000000c000011000001400000e000004c00000d0000028000005000004c000014000003c000006000001000000e000007400001c00000280000010000028000015000005c0000130000024000004000000800000d000006800000e0000044000002000003c000014000005800001e000003c000005000006c00000f00000000000000000000000000000002c000019000000c00000b000000800001c000005800001d000006800001900000740000100000054000000000000c000010000006800000900000080000060000004000017000002000001d000004800000b00000680000110000048000018000001c0000020000078000016000004000000b000001c00001e000004c00000300000340000140000024000015000004c000013000006c0000120000000000017000000000000d000006400000d000007800001b
  | 14 => 0x80000010000044000018000006c00001d000002c000002000001800000a000002400000a0000020000018000002800001b000005400001e000000c00001a000005c0000030000048000001000006c00000e000001400000a000006400001c000003c0000190000050000009000001000001800000780000090000060000001000002400000c00000540000020000060000017000004800000300000000000000000000000000000001c00001e00000440000150000074000003000003c000018000006c00000e000004800000e0000068000012000005400000400000380000040000074000006000001c0000060000004000017000004c000003000005800000500000200000140000008000005000005c0000010000038000004000002c000003000000c000007000001c000006000006c000001000003800001b000004400000e00000380000190000040000019000006c0000150000040000000
  | 15 => 0x34000016000006000000c000003000000600000540000000000048000007000003800000000000100000000000078000016000001800000c000006c00001100000180000150000018000015000002400000e000004800001c0000000000006000001400001900000280000130000074000011000000800000d0000060000001000006800000e00000080000000000058000003000007400000400000000000000000000000000000002800000300000400000070000078000011000000400000e000007800000500000680000070000030000001000003400001c000000c0000020000050000002000004000001b000004800000b000001000001e000007400001a000003c0000150000030000010000003000001e000000c00001d000000c000011000002800000d00000680000090000054000012000000c00000c000001c00001100000000000000000030000004000006800000a000001800000e
  | _ => 0

private def wordsT0B1 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x0
  | 1 => 0x7800000f000005800000b0000028000005000007800000c0000004000002000004400000b000004c00001400000300000180000054000019000007800000c0000014000002000000c00001a000002c000015000002800001a000000800000d0000034000016000002400000b0000034000017000003c000014000001c00001e000006800000e000004c0000100000000000014000006c00000100000000000000000000000000000001c00001e000000c00000b000005c00000c000003000000d000003000001b0000020000006000005c0000000000078000015000005000000f0000044000016000004c0000030000064000011000002c000005000003800001c000007800001300000380000010000024000012000001800000a000005000001e00000680000090000060000019000003c000004000000c000001000004800000500000440000120000050000011000006c000017000002000000c
  | 2 => 0xc000011000001400001200000080000010000038000005000004800000f0000044000006000003400001d0000078000019000005400001b000006c000011000006800001d0000070000005000002c00001d000005c00001c0000054000018000003400001700000780000130000070000018000001c00001e0000044000002000007000001b00000100000030000014000003000002800001800000000000000000000000000000005c00000a000005000000100000640000090000048000004000004400000000000280000190000034000014000006c0000000000064000010000000c00000900000580000150000054000012000001800000e0000044000018000005c00000b000003c000007000001400000b000004400001b000004c0000120000044000013000005000001a0000034000014000001000000a0000028000003000003c000015000001800000f000003c000014000004400001d
  | 3 => 0x6800000d0000024000014000003c0000170000074000017000001c000004000004800001b000001c00001c00000580000110000050000009000001400000200000140000020000048000001000002800001a00000100000190000018000018000002400000b0000040000007000002c00000400000440000020000060000001000000800000d000004800001d0000054000011000000800000200000000000000000000000000000006400001700000000000000000078000011000003000000d000005000001c000003400001d000005c00001d000004c000008000004400001a000005c00000800000700000180000004000017000004800000b00000340000040000068000019000006800001c000003c000007000007800000500000680000130000068000009000001800000e000003800000c0000038000014000001800000d000006400001e000005400001e0000024000004000006800000d
  | 4 => 0x30000006000006800000d000005800000b000003400000100000600000020000034000011000000400000c0000024000018000004000000a000001000000e00000140000020000004000013000002800000e0000018000004000000000001800000240000190000060000010000003000000e00000440000020000044000002000006800000e00000440000050000054000003000006400000c00000000000000000000000000000000800000d000005c00000c00000500000010000020000013000006000000d000002c000018000000c0000000000074000011000003000001d0000074000016000000c00000700000680000090000074000010000006000001c0000050000013000000c00000d000002c000012000001000000a00000300000170000060000019000002000001d000006800000900000340000100000078000014000001400001b0000010000018000003800001e000001400000e
  | 5 => 0x200000040000024000014000000c00001100000080000190000000000002000001400000d00000600000150000000000018000004c00001b000002000001c0000070000005000002000001c00000540000160000030000012000003c00000b000005800001a000004400000a0000044000002000004400000200000200000150000048000018000006000001d000000c000005000001800001e000000000000000000000000000000078000009000003400001b000000c00000b00000500000010000074000005000002400000b000006000001d000006800001c000001c00000c000004800001b000004000001b000001800000e0000004000017000003c00000900000380000130000040000004000000c000008000002400000a0000060000008000004000001b000004000001b0000070000018000001800001100000380000100000024000007000002400000a00000540000180000018000018
  | 6 => 0x3c000017000006400001c00000200000040000038000012000007000001e0000054000015000003400001e00000680000130000030000008000005400001b000004400000d000006c000011000004c000012000003c000000000004400000b000003800000a0000074000000000004c00000c000002c00001900000480000180000048000018000000400000b00000240000120000054000016000000000000000000000000000000044000002000005800001d000000800001c0000000000000000005800000f000002c000008000004c00000300000600000160000030000014000001000000300000440000130000044000013000003400001400000380000190000028000014000000000001600000240000050000008000004000005c000019000006c0000010000004000017000002000001d000001c000014000001c000010000004c000016000006800001e00000680000180000048000018
  | 7 => 0x4000010000007400001e0000030000006000001000000e0000064000004000005c000014000004400000d000005400001100000540000040000018000015000006800001d000003000000b000002c000019000000c000015000004c000018000003400000700000300000160000048000011000002c000019000000800000d00000600000010000068000010000004000001700000700000030000000000000000000000000000000580000130000040000007000005800001d000005800001d000006800000900000640000170000030000012000000c000007000004000000b000003000000a000005400001b0000000000000000001c000006000005c000005000001000000e00000740000050000044000001000001c000009000005c000002000000c000007000004400001300000340000140000020000010000005c00001300000440000150000030000018000004c00000d0000000000003
  | 8 => 0x6c00001d00000400000080000028000005000001400000f000005800001b00000740000050000074000019000004000000e000000400001a00000740000180000004000013000004c000014000006000000b00000140000080000078000011000000c00000d00000500000010000010000003000000800000d000002c0000190000048000018000003c00001a000006400000f000001800000400000000000000000000000000000004000000b000005c00000c000003c00001800000500000010000060000006000003c000001000007800001a000007400000f0000058000012000001400000f000001400000e000002800000d0000014000016000007400001e000005c000005000001c00001600000300000060000044000001000005400001600000440000130000078000008000004800000b000004000001e0000050000000000006c000013000006000000e00000780000000000058000006
  | 9 => 0x180000030000018000003000000400001000000440000130000018000014000003c000009000004800000b0000028000017000003c00000a000002000001c000006c000011000000c00001a00000500000090000070000006000006c0000140000048000005000004c0000180000040000006000002000001500000180000080000004000016000001c0000130000030000006000007400001d000000000000000000000000000000028000003000003800000a000005800001d0000000000000000004c000013000004400000400000700000090000004000001000006c00000a000003c00000c000005c00001d0000024000015000001800000a000001c00001c000001400000b000002800001b0000050000012000000400001b000006800001200000140000160000024000015000005c00000200000340000150000010000001000005000001600000100000100000018000011000005400000c
  | 10 => 0x34000016000003c000017000004c0000190000044000012000007000000b000004000001c000004800001e0000068000008000003c00000f0000008000007000001000000e00000040000130000048000016000000c000008000002400001b000002800001a0000030000001000002000000a0000004000016000000c000004000006800000e000006c00001d0000048000005000003800000400000000000000000000000000000000800000d000001000001900000780000110000064000009000000c00000800000740000050000058000010000005c000014000006800001c000004400000400000600000150000028000009000001800000e00000100000130000044000013000000400000b000001c00000a000005800000a0000048000015000003800000c000000000000000000240000150000028000004000004c00001d0000028000000000003c000006000003400001c0000048000007
  | 11 => 0x0
  | 12 => 0xc0000110000034000016000005400001a00000700000110000040000002000001800001800000680000120000018000018000003400001a000003c000006000005400001b000003000000b000004400001e000007800001c000005000000a000001800001b000006c0000130000058000017000005800001300000000000000000064000017000004800001e000000800001e000000000000700000000000000000000000000000005800001300000240000020000010000019000003800000a000000400001e000004c00001a000002c000016000004800000d00000040000030000014000013000004c000003000001c000006000001c000006000004c0000090000060000015000001000001d0000074000008000002c00001d0000058000001000004800000b000001800000e000001c000006000003c0000150000044000009000001000000b000001c000010000002800001d0000028000000
  | 13 => 0x2c0000150000048000009000005400001a000004c0000140000044000019000005c000003000002c000017000004800001500000140000090000024000010000003400001e00000080000070000048000017000005c000013000006c00000e000002800001e000007800000e000003c0000190000014000011000005400001c000003c000014000004c00001d000001400000400000080000120000000000000000000000000000000300000100000064000009000000400000e000007000001400000780000050000018000006000005c000004000003400001c000003c00000f000005c0000170000064000011000000c00000700000780000080000004000001000006c00000f000000c0000000000058000019000006000000300000140000060000034000014000000c000007000001c000006000001c00000a000000c000016000007000000f000006800000f00000500000020000034000016
  | 14 => 0x5400001a0000044000018000001c000013000007400000d000005800001c0000024000013000001c000001000004000001a0000028000018000006800001d000002800000400000080000070000024000003000002c00000c000001000000e000001400000c0000034000011000004c0000140000058000013000000c0000040000074000012000002400000b000003c000019000002000001e00000000000000000000000000000005c00000a000001c000005000000400000e0000074000003000001c0000050000020000014000002800000e000000800001c00000500000130000064000004000004c000003000002000001d000002000001d000003000001b0000050000015000007800000c0000068000018000001000000e000003c00000b0000014000016000004000001b00000140000160000038000011000005800000e0000000000005000005400000a00000080000150000030000014
  | 15 => 0x100000020000024000014000004c000019000000800000f0000068000016000001c00001900000600000190000008000010000001400001c0000018000015000002c000017000001c000009000001400001e000000c000017000005800001d000005000001b000003000001e00000740000120000014000011000002000001500000340000070000008000015000006000000c00000080000090000000000000000000000000000000480000180000040000007000006c000006000000c00000b000003800000c00000140000060000074000005000001000001e000007000000f0000070000019000002c000005000005000001a0000064000011000002000001a00000280000080000064000004000005400001e000004800000e000006c000011000002800000d000007800000800000040000170000060000006000001400001a00000780000020000014000009000005c000008000006c000017
  | _ => 0

private def wordsT0B2 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x30000006000006000000c000005400001a000001800000f0000024000010000001000000a0000028000019000003c000006000004800000c000000c00001a0000074000018000005c00000300000040000190000020000011000003800001000000100000070000004000006000003800000a000000800000d000006800000e00000180000080000018000009000003c000001000001800000c00000000000000000000000000000005400001c00000440000150000078000011000006000001a000003000001d000005800000c000006800000c000007800001a000006000001e0000078000005000001000001e000001c000006000003800000c000001c000004000001c000006000003400001c0000074000017000005000001a000006800001700000780000080000004000017000005000001a0000060000009000001c0000160000044000007000001400001d0000068000002000007400001d
  | 1 => 0x0
  | 2 => 0xc0000110000038000007000000c000011000006400000f0000020000005000005c00000e0000054000019000000c00001d000003000000500000700000050000004000013000003c000006000006c00000e000005000001b000006c00000f000003c000019000004800000f000006000000e00000300000100000058000013000001c00001e000002800001b0000074000009000003400001800000000000000000000000000000002400000c0000064000009000006400000900000240000020000024000003000001800001e000005800000d000001c000017000003c00000d0000024000018000006c000001000001c00000600000600000190000024000005000002800000d000005000001d0000020000001000000800000f000005c00000f000005000001a000002800000d000001800000e000000000001e0000014000009000001400000f000000000000e000005c00001d000007800000d
  | 3 => 0x40000100000044000018000005800000b000001c00001e000007000000e00000400000130000058000013000006800000d0000008000009000005400001b000005c000003000007800000c000003800000a0000040000008000006c00001000000640000090000008000001000001c000005000000c000004000003c000014000005400001c0000040000004000002800000700000000000100000000000000000000000000000000200000150000010000019000005800001d0000050000001000000000000e000002400001400000180000010000000000004000001c000013000002400001b00000740000100000070000018000005800000a00000500000170000040000002000001800000700000100000110000070000013000006400001c000003c000004000003000001c0000064000011000005c00000100000500000030000044000002000004c00001100000780000140000010000014
  | 4 => 0x24000014000003c000017000004c000019000000c00000e000005c00000c000000800001e000001400000d000007000001400000040000170000048000001000002c000017000006800001d000002800000d000002c00000b00000180000050000024000015000003400000d0000070000003000003c0000140000060000001000006400001700000380000080000038000004000001000001100000000000000000000000000000005c00000a0000018000009000003000000d000005800001d000004800000b000006400001b000005c00001d000000000000c0000040000015000000c00001b000006c0000010000068000009000005c0000020000048000008000000800001c0000004000017000004000000e000004c0000120000054000012000003000001c0000034000014000006c0000010000034000008000001000000a000004c000018000001000000c000001800000f000002800001d
  | 5 => 0x40000100000048000009000006000000c000001800000500000500000020000058000006000002800001d000005c00001800000040000120000014000002000006c0000110000008000007000005800000e000005800000b000002c00001d0000068000019000006800000d000002c000010000002c000019000000800000d0000074000012000000400001d000004c00001e000002c00000b000000000000000000000000000000058000013000005800001d000003400001b000000800001c000004400000d000007800001a000003000000c000006c0000110000034000003000003000001a000005c0000020000078000008000001800000e0000070000011000006000001c000001c0000140000048000016000002c00001200000300000060000034000014000005000001a0000054000012000003400000e0000070000009000007800001d0000010000015000002c00001d000002c000015
  | 6 => 0x1c000013000004c000019000002800000500000300000170000010000010000000800000b000005000001c00000440000060000054000016000006c000011000000c00001a000006c000011000000000000700000240000050000078000006000000000001c0000014000014000004c00001b00000600000010000060000001000003c0000140000038000011000005400001a000003c0000030000000000000000000000000000000040000160000044000015000004000000700000240000020000018000002000005400001d0000068000003000003c000005000001800001a0000014000014000003800000c0000024000015000001000001e000002c000006000001c0000130000010000006000006c00001a000005000000a0000028000002000005c000002000003000001c0000064000011000000800000a000006c0000150000024000009000000c00000f0000064000010000002000000b
  | 7 => 0x44000018000003c000017000006400001c000003400000c00000080000150000014000016000000400001400000600000040000074000010000007800000c000005800000f000003c000006000001000001d000001800000300000580000000000040000017000006000000c0000008000009000002c000019000004c00000f000005400001c0000000000009000001000001d000004800001600000000000000000000000000000001c00001e000000800001c000000c00000b000005c00000c000000c000005000002c000018000001400001c000005c00001c000003000001d000003c00000c000002000001d000003c000004000004c000003000007800000600000500000170000060000003000001800001a000001000001100000680000110000060000019000001800000e000000c0000070000000000008000006c00000f000002000001a000000000000c0000064000007000003c00000f
  | 8 => 0x6000000c000003000000600000040000100000044000000000006c00001e000002400001700000480000000000038000013000002800000a000003c0000060000004000013000006400000a0000010000016000007400001a000004c000014000004000001a000005c00000b0000014000002000000800000d000004000000b00000600000010000060000005000001c00000e000000c00000200000000000000000000000000000007000001b000003000000c000005400000f00000140000080000038000019000003000001a0000024000004000001000001000000780000030000040000004000002c0000050000070000018000004000001b000003c00000d0000008000017000003000000d000000c00000f000004c000011000003c000001000000800000f000003000001c0000054000012000005c0000110000064000005000002400000c000004c00000a0000058000017000003c000006
  | 9 => 0x380000070000010000002000006400001c000006400001400000040000150000070000002000005400001700000300000040000038000012000005400001b000003000000b000003400001e000001c00000b000003400000c0000020000009000007000000d0000054000011000002c000009000000c0000040000014000011000005c00000a0000054000008000002c00000a000002000001e00000000000000000000000000000003c0000140000028000003000003800000a00000440000150000010000010000000400001e000002c00001c0000028000009000004800000d00000240000110000034000014000006c000001000005400001200000700000060000024000019000003c000017000004800001a000002000000500000580000140000068000009000000800000f000002000001d000006c0000000000078000010000006000000800000640000000000038000018000006800001e
  | 10 => 0x10000002000007400001e000006000000c000006400001c0000054000002000007800001a000005400001a00000100000180000040000010000004000001900000480000010000028000004000006400001b000002800000f000002c000009000001c00000f000002400001d000001400000800000780000090000034000007000007000001b000005000001d000002c00000c000005c0000120000000000000000000000000000000600000010000038000012000002c00001e000001c00001c000001c00001b0000030000006000000c00000c0000008000015000007800000f00000780000040000078000008000003c000004000004000001b00000300000010000034000012000006c0000060000054000019000003c0000100000054000013000002000001d000002800000d0000078000008000006c00000b000007000001b000004c0000080000064000001000002c0000190000030000014
  | 11 => 0x6c00001d000000c00001100000440000180000030000006000000800000b000003c00001c000005000000a00000600000080000038000005000003800001200000700000050000028000004000004400000c000006000000800000400000180000018000011000000c000001000006c00000d0000028000003000005c00000a000002400000c0000004000010000003c000017000003400000d00000000000000000000000000000007000001b000006800000e0000010000011000006c00000600000600000020000078000002000002800000200000740000050000034000005000002800000c000002000001d0000054000012000000400001700000300000150000038000002000002000001e000005400001d0000024000013000000c0000010000078000008000003800000c0000054000012000005c000003000003000001a0000050000012000004c0000140000048000008000003c000017
  | 12 => 0x0
  | 13 => 0x4000010000003c000017000006800000d000004000000f000003400000100000300000130000018000019000000400000c0000010000003000005000000800000140000020000040000019000006c00000c000006c0000130000050000017000003c000011000003c00000e000005400001900000500000060000000000000000002400000c000005c00000d000003c00000c000005c00000300000000000000000000000000000005000000600000780000110000074000003000000c00000b0000034000019000006c00000e0000020000016000005c0000100000054000004000005c000016000001c000006000001000001e0000004000017000004c0000000000018000000000006800000d00000280000000000068000000000001400001d000004800000b00000240000150000074000010000000400000b000004000001a000005c00000b000004400000100000600000080000024000013
  | 14 => 0x7400001e000007000000e000005800000b00000140000100000018000000000000c00000b00000740000060000028000000000006c00001300000600000160000004000013000004000001900000000000110000010000011000001c00000200000000000060000040000006000003000000e000003800001d000004000000b0000058000013000004c000001000004c000016000001800001200000000000000000000000000000002400000c000000800001c000003000000d0000050000001000004400001a0000064000005000002000000a0000014000003000004000001c000003400001000000780000080000068000009000003800000c000002800000d000000800001a0000020000009000000800000f000004c00001e000003c000000000005000001a000007800000800000740000100000020000010000006c00000800000300000140000030000018000006400000c000004800001e
  | 15 => 0xc000011000000c000011000007400001e0000040000018000000c000008000001400000100000180000090000014000003000005c000009000002000001c00000380000120000000000000000001c00001a000004c000005000007000000d000007000000b0000038000014000000c00001b000005c00000a0000030000010000004c00000f00000540000180000038000008000003800001600000000000000000000000000000006c000005000002c00001e000005c00000c000005c00000c000003c0000120000064000000000004c00000b000004800000e00000400000120000010000017000007400001000000340000140000000000000000006c00000d0000010000001000004c00001a000006000000f000001c000019000006c000012000002c000005000001800000e000003c000004000007000000a0000034000010000005800001c000002c00000f00000100000180000048000007
  | _ => 0

private def wordsT0B3 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x1400001200000200000040000038000007000000000000f000003000000500000440000180000000000019000005000001d000006400001c000002000001c000000400001300000380000120000044000003000006c00000b0000054000001000001800000c000003c00000d0000058000004000004c00000f00000500000060000078000009000005400000b00000780000060000054000001000000000000000000000000000000014000011000006c000006000001c0000050000028000010000006800001900000080000030000060000014000005c000010000005c000017000003800001a000005c000002000001800000e00000540000120000038000007000003400001a000001400001b0000024000014000003c00001e000005000001b000003800000c000007400001000000240000150000038000003000002800000900000080000030000054000014000003c00001d0000004000005
  | 1 => 0x4000010000005000000a000007800000f000007400001800000100000170000014000014000001c000009000004400001c0000078000008000007800000c00000040000130000050000008000001800001a0000048000006000004800001d000006000000b000002800001800000340000120000048000018000001c00001e00000640000170000070000017000003000000c000000000001d000000000000000000000000000000028000003000004c0000120000048000004000002400000200000580000180000008000001000001800001100000440000100000014000012000003c00001b000006000001900000600000190000074000010000001c000001000001400000c00000540000070000050000019000000400001500000100000030000054000012000004000001b00000240000150000028000010000002000000b0000014000011000003c00001800000300000010000048000013
  | 2 => 0x0
  | 3 => 0x24000014000004c000019000006800000d000000800001300000580000130000064000014000006000000b000004000000b000007000000b000007800000c000002000001c0000014000002000002c00000e000002c00001600000640000130000034000019000003400001a000007000000a0000074000012000000c000004000000800000d0000040000004000000400000c000005800001d0000000000000000000000000000000780000090000078000011000004400001500000200000130000028000018000004c00001e0000000000019000006400001d000000400000d000006c000016000002000001d000006c000001000001000001e000002c00001d000004000001d000000000000d000006c00000c000007000000c0000060000009000000c00000700000240000150000060000019000005000000e000000c00000a000001000000c0000078000015000005000000f0000010000003
  | 4 => 0x1c000013000007800000f0000018000003000004400001d000002400000c000002c00001e0000048000007000003c000014000002800001400000380000120000038000012000004400000d0000040000013000003c000003000002c000007000000800000e000007400000c000005c000001000002800000300000480000180000014000011000006c0000060000044000015000004000001700000000000000000000000000000004000000b000000c00000b0000040000007000001c000005000006800001a0000060000006000006800000e000000c000003000007400000f00000040000070000070000018000004c000003000003800000c000003400001b000003000000d0000064000016000003c000018000005400000f00000540000130000004000017000005c000002000003c000004000007000000f000002c000018000001c000011000002c0000070000004000005000004800000c
  | 5 => 0x5000000a000006c00001d000005400001a0000048000014000006800001d000003400000200000780000170000008000007000003000000e0000024000010000005c000003000005800000f0000008000017000004c00001e0000014000018000002000001e000003800001b000001400001c0000030000010000005400001c0000074000012000005400000f000002c000011000000400001d00000000000000000000000000000004c00000f0000064000009000000800001c0000044000015000006400000d000003400001b000001c00000d00000400000110000044000015000002800000500000140000160000054000012000001000001e00000600000120000064000008000003000001e000002c000010000001400000e000005c000015000000c000007000003000001c000002000001d000004400000e000005000000a00000640000000000028000015000007800000f0000058000000
  | 6 => 0x4000010000005800000b0000048000009000003400000b000004c00000b000000400000f0000004000008000002c0000080000070000002000002000001c0000028000004000001000000e000007800001000000380000070000028000000000006c000002000006400001c000003c000015000006800001c000004800001800000640000170000000000011000004000001b0000034000013000003400000000000000000000000004000005000001c000005000007000001400000440000150000060000003000001c000013000005c000014000007400001700000080000010000034000010000002000001d000000800000f000002000001d0000078000010000002c00000e0000040000013000001800001c000006c000009000005800001b0000074000010000000800000f0000044000013000000000000b000005000001c000003800000a0000000000001000007800000b000005c00001e
  | 7 => 0x18000003000007400001e000007800000f0000038000014000002000001c00000300000150000034000017000000c00001a000005c000015000002000001c000006400000a000005400001b000000c000001000006800001e00000140000110000030000004000002c00001b000003000000900000280000030000018000008000003c0000140000020000006000000800001a000006800000c000000000000000000000000000000030000010000003400001b00000500000010000044000015000001c0000070000068000014000004400000d0000008000002000000c00001300000640000140000054000012000002c000005000004c000003000002800001300000540000000000000000008000000800000a0000074000000000001000000d000005800000a00000000000000000060000019000005c00001b0000038000011000002c00000f000004c000019000005400000a0000078000017
  | 8 => 0x5000000a0000024000014000005400001a0000054000007000003c000001000000c00001a0000010000016000006400000c000007800001e00000080000070000060000016000006800001d0000010000013000002c0000160000038000004000004000000e000003400001a0000024000016000002400000c000001c00001e0000060000001000001c000010000006400001d000005400000c000000000000000000000000000000004000016000005800001d0000010000019000001c0000050000034000015000004000000c00000100000070000044000006000002400001e00000500000120000070000018000001c000006000005c0000020000014000006000006c00000b000007400001d000000400001a000006000001b000001800001d00000000000000000044000013000003c00000400000000000070000048000010000003c00001d000000000001a000006c000018000003400000b
  | 9 => 0x200000040000008000001000005800000b000000c0000150000064000007000006c00001400000140000040000054000016000006800001d000005400001b0000028000004000006c000011000000400001b000001c0000070000070000009000001000000f000007000001c000006400001a0000050000005000004400000200000040000160000068000016000003000001900000500000110000000000000000000000000000000140000100000070000014000003000000d000007800001100000480000010000010000007000004c000012000003800001200000280000020000040000007000001800000e000005000001a0000054000012000003400001b000000000000f000005800000e000003c0000180000000000003000002c00000c000004c00000300000340000140000044000013000003000000d000005800000700000180000080000048000004000000800001a000000c00001d
  | 10 => 0x5c00001b00000480000090000030000006000006800001000000040000150000064000003000000800000600000300000040000040000012000002000001c000001c000009000002800000400000200000060000054000007000006c0000130000004000018000005800001c00000680000060000058000013000006c000005000007000001b000001000000c000005800000a000004c000004000000000000000000000000000000000000000000001c000005000003800000a000005000000100000780000040000050000012000006c00000f000003400000a000004c00000e000004800000b000002c000005000004000001b0000000000000000000c00001500000180000110000014000003000003400001d00000680000160000044000009000002800000d000004000001b000001800000e000005800000e00000000000000000020000005000000800001500000000000000000038000007
  | 11 => 0x30000006000006000000c0000044000018000004800000100000240000130000000000017000007800000c000003c00000b0000048000006000001400000200000080000070000060000016000004c000010000002c000019000005c00000c000003800000200000340000070000058000014000002400000c0000074000012000002c0000180000064000011000001400000b000000800000f000000000000000000000000000000074000012000006000001a000006800001700000740000030000018000002000006c0000070000070000011000003c000005000005400000200000300000150000014000016000003c000004000004000001b000003c000005000002c0000020000020000014000000c000001000006c0000130000074000008000003800000c0000070000018000002800000d0000028000015000003800001c000002c000004000003c000010000005400000b000005c000010
  | 12 => 0x3400001600000080000010000000000000000002400000b000002000001e000001c00001b000003c000008000000c0000130000070000011000001800001500000140000020000070000005000001800001200000680000030000020000006000006000000a000002c00000c0000068000003000000c000019000005c0000090000074000012000003c0000100000044000016000004800000c00000000000000000000000000000005400001c000003800000a000001000001900000500000010000030000008000005000001a000000000001b0000078000014000004c000003000004c000008000005800000a000005000001a000005800000a000002800001b000007400000d00000400000020000008000018000003000000f0000078000003000005c000002000005000001a000001000001e000004c00000d000006000001300000400000170000034000004000001400000d000002400000f
  | 13 => 0x0
  | 14 => 0x5400001a000005c00001b0000020000004000006400001a0000014000003000000c00000000000540000020000074000005000001000000f000004c000014000000c00001a0000074000018000002000000d0000020000010000005400000b00000040000150000004000002000006800001b0000020000015000007000001b00000740000120000048000009000003000001c000005000001000000340000000000000000000000001c00000d000006000001a00000740000030000068000017000001c00001500000700000140000010000006000000800000600000200000130000064000008000003000001c000003800000c000001c0000060000038000006000002c0000000000068000009000002400001a000006c000000000000c000007000006c000001000001000001e00000240000150000068000009000007400000d0000034000011000002000001d00000700000040000030000008
  | 15 => 0x6c00001d000000c0000110000048000009000002400001900000080000120000040000011000003c000015000006000001e0000038000016000002400001000000400000190000070000005000003800001b0000044000003000003c000002000006400000f000001800000c000003c000015000002c0000190000028000003000004400000200000100000090000014000012000005c00000e00000600000000000000000000000004800001a000003800000a000003800000a0000000000000000002800000b00000780000180000014000003000006400000c000003400001d000003800000d000005800000a0000064000011000001000001e0000070000019000003800000d000000c0000020000048000005000002400000f000005c000001000001000001e000003c000004000003000001c000006c000011000004800000b0000068000006000006400000a000006c000001000003c00000f
  | _ => 0

private def wordsT0B4 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x18000003000003c0000170000040000000000003800000b000002000000d00000180000000000034000008000006400000c000006c0000110000038000012000000000000000000100000160000078000017000003c00000f000004000001a000006c00001e000006c00001600000580000130000074000012000000c000004000003800000100000480000170000070000003000006c000000000000000000e000002c00001900000440000150000048000004000000c00000b0000024000005000002400000f000003c00000b000001c00001c000001c000016000005000000f000003c000004000004000001b00000440000130000010000012000005000001a0000048000015000001c000010000001000001e000006000001b000002800000d000001800000e0000034000014000000000001e000007800000a0000070000001000000000000e000003800000f000000c000013
  | 1 => 0x440000180000010000002000007800000f0000014000019000007000000100000700000170000074000015000006800000c0000024000004000002c000017000001000000e000006800001d000007400001e000003000000d000003000001e000005c00001b0000044000015000004400001b000000c0000040000050000006000002400000c000006c000015000005c0000130000054000011000006c0000000000038000000000005000000600000480000040000010000019000006c0000060000074000014000002400000c000004c0000030000068000013000001c00001e000003c000002000004800000b0000044000013000005800000a000005c0000190000060000004000004400000f0000044000005000002c000007000005400000b0000060000019000005c0000020000024000015000005c000013000003c000012000007800000d000004c00000d000001c00001b000004400000b
  | 2 => 0x2c0000150000008000001000005400001a00000040000050000054000007000005400000e000003000001d00000100000160000054000006000001c00000900000480000010000060000016000005c000002000002400000600000440000000000078000008000001400001800000580000190000014000011000003800001d000000800000d000001c00001a0000018000004000001000001c000005400000e0000000000000000005000000600000700000140000078000011000005400000f00000100000050000010000008000000000000f000002800001c00000280000140000074000019000003000001c000005c000002000005800000a000005400001e000004800001200000480000080000074000006000004000001000000280000000000074000010000000c00000700000780000080000034000004000002c00000c0000004000002000001000000600000040000120000064000001
  | 3 => 0x0
  | 4 => 0x200000040000034000016000004000000800000380000140000078000014000000c00001e0000034000017000004c000017000003c000018000003c0000060000024000010000007800000c0000000000004000003c000017000003c00000d0000000000010000007400001e000003800000f0000004000016000005400001c0000020000015000007000001d000003c0000030000064000013000000000000000000000000000000020000015000004800000400000200000130000028000010000002c000001000004c000014000005000000b000003000001200000040000130000040000001000003c000004000000800000f000003c000004000000c00000800000040000010000030000000000003400000e0000064000019000003c000011000001800000e000005800000a000000c000007000005c000013000007400001a0000070000019000004c00000d0000070000008000004800001c
  | 5 => 0x6c00001d0000044000018000004400001800000500000170000038000013000002400001e000005c00001c000003400000b000000000001b00000740000180000000000000000001000000e0000000000009000005c000000000001800000600000000000050000078000000000002c000019000004c00000f00000300000100000018000008000007400001b000002000000b000003800000100000000000000000000000000000005c00000a0000048000004000006000001a000005c00000c000001c000014000001400000a000000800001500000080000130000070000019000006000001800000680000090000074000010000005000001a0000050000012000002400000b000002c00000c0000010000010000002000001b000005000000f00000440000130000064000011000001c000006000007800000a0000070000003000004c000001000003800000f000002c0000140000040000018
  | 6 => 0x3c000017000006c00001d000006000000c000001c00000a000003000001c0000038000012000005800001b000005000001a000002800000d000003c000006000005400001b000002c000017000001000001700000500000130000030000014000004000001e000004800000e0000078000011000001c00001e000006800000e000002400000c00000200000080000034000013000000c00000000000000000000000000000000000006800000e000004c000012000006000001a000006c000006000003800000b000006000001a000001c000017000001000000c00000740000030000078000000000007400001000000040000170000014000016000000400000e000004000000c000005000000300000640000090000070000015000002c000013000005c00000200000240000150000014000016000001000001a00000380000000000040000008000001800000800000540000000000020000010
  | 7 => 0x5c00001b0000018000003000007000000e000002c000016000001000000b000006000001d000002000001000000440000080000070000001000006400000a0000004000013000006c0000110000078000008000002c0000050000000000005000006c000001000003400001400000340000130000048000018000001400001100000280000030000034000010000007400001b000004800001b00000000000000000000000000000007800000900000500000010000050000001000006000001a0000050000019000004800000c0000074000004000004c000010000003800001e00000300000000000014000016000001000001e00000140000160000014000012000005000000d000006400001c0000004000010000001000000f0000060000015000001c000006000002c00000500000340000140000064000002000003c00001e00000500000120000058000003000001c00000e0000034000008
  | 8 => 0x4400001800000100000020000020000004000002400000a00000700000020000018000011000003c00001b00000680000180000024000002000005c000004000003000000b0000008000007000001800001200000240000180000010000016000002400000a00000140000030000024000015000006400001700000300000100000058000013000004c000001000004800000e000007400001e000000000000000000000000000000074000012000000400000e000005800001d000005800001d000003c00000a000002800001800000400000050000058000019000006400001d0000068000012000001400001600000680000090000068000009000001400000d00000240000020000074000014000000400000f00000200000130000068000010000005c000002000001000001e000002800000d000003c000017000000c000002000007800000d000001c00001300000500000030000064000009
  | 9 => 0x7800000f00000080000010000004000010000004c00001000000180000190000054000017000002c00000600000280000150000028000000000006c00001100000080000070000018000015000005800000f0000054000002000004c00000a000006800001d00000580000080000020000013000000800000d0000060000001000000c000004000006000001b00000080000080000020000017000000000000000000000000000000028000003000000000000000000280000100000064000009000005800000b000002c000010000002800000c000006000000c0000030000009000002c0000140000054000012000004c000003000000c000007000005800001a000004c000008000006800000b000005c00001e000002800000e000006c000014000001c000006000002c000005000005800000a000000800001d000003800000c000003400001d000000c00001c00000540000120000060000017
  | 10 => 0x6000000c0000014000012000006400001c000000c00001d00000540000080000014000006000001400000700000100000030000044000004000000400000e000001c000009000007000000500000440000150000060000001000006000001b0000018000016000000c00000400000280000040000020000015000000000000000000180000080000058000004000000000001c000001800000a000000000000000000000000000000020000015000005400000f00000000000000000000000000000000c00000b000005400000b000003400000c000005c00000c000001800000c000007800001a0000000000000000002c000005000002000001d000003000001300000300000160000010000010000005400000a00000540000170000030000013000003800000c000002c0000050000000000000000002c00001d000005c0000020000078000013000000400001c000004c000003000005c000003
  | 11 => 0x48000009000003800000700000140000120000064000006000004c0000170000000000000000005400000a000002c00001c0000048000009000006c000006000004c000014000003400001e0000014000009000003000001700000380000100000050000005000004400001e0000010000018000007000001b000006c00000500000580000130000040000000000000c0000040000068000000000000000000000000000000000000018000008000000400000e000001c0000050000040000007000001400001b000004c000019000005000000600000700000150000004000010000007800000e0000044000013000000000000000000700000180000068000002000001400001d000006000000c0000078000013000000400000c00000240000060000060000019000003c000004000001c00000600000500000090000060000004000000c00001a000007800001d0000014000006000003000000a
  | 12 => 0x44000018000006000000c000006800000d0000060000016000005c00000b000002c00001e000002400001000000700000080000050000019000007400000a000007800000c000004800000c000007400000b000000000001a0000078000003000005c00000d000000000000b000002c00001200000740000120000034000007000005c00000a000005c0000130000028000001000003c00001b00000000000000000000000000000005c00000a00000180000160000074000003000004800000400000100000070000014000012000005400000f0000028000002000007000000e0000078000011000001c000006000004800000b000006c00000100000100000020000030000009000004c00001c000001c00001300000540000080000050000000000001c000006000005c0000020000078000008000005c00001c00000300000170000028000007000004c00000b00000480000130000074000007
  | 13 => 0x5400001a000006000000c000005400001a0000058000018000007000000600000500000150000040000009000006800000a000000c00001900000540000010000010000019000005c000003000000c00001c0000044000002000000800001e00000300000130000018000008000003400001d0000028000003000003800001d000000800000d000000c000018000002800000e000000c00000e000000000000000000000000000000064000017000000c00000b000003800000a0000068000017000005800001a0000030000000000001800000600000600000030000078000000000007000000b000003000001c000005800000a000005000001a0000044000018000005c00001e000001000001c000005800000b00000440000060000028000019000005800000a0000034000014000006000001900000700000120000068000017000000400000b000002c00001b00000200000130000004000005
  | 14 => 0x0
  | 15 => 0x28000005000003c00001700000400000080000000000014000000400000e00000480000100000000000017000003000000d0000050000001000007800000c0000028000004000007800000c000002c0000110000000000012000001000001e0000050000006000000000000a000000000001b0000044000002000004c00000f000000000000000000500000110000074000005000002800001d000000000000000000000000000000034000007000001400000800000780000110000010000019000001c00001d000003400000b000001c00001d000000800001a000004400000c000005400000d0000060000019000005000001a0000044000013000001000001e000005800000b000006000001a000001c000006000005c00001b000000c000001000004c000003000002800000d000002c000005000005c00000900000100000140000024000000000004c00001d000001800001e000006c000010
  | _ => 0

private def wordsT0B5 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x40000008000006800000d000005c00001b0000060000018000007400000800000700000040000024000009000001c0000030000078000013000005000000800000000000000000074000018000003c000010000005c0000020000064000019000005000000200000780000080000018000009000000800000d000004000000b000007400001200000780000120000028000015000004400000a00000000000000000000000000000007000001b000005800001d000006800001700000480000040000024000005000005800000b0000070000017000001c00001c000006000000c0000004000006000004800000b000002c00000500000600000190000000000005000004800000f0000054000017000000000000100000400000030000024000016000002c000005000003000001c000003000001c000000c0000040000078000014000001c0000050000050000006000003800001e0000060000008
  | 1 => 0x5400001a0000004000010000003c000017000004800001a0000068000004000003c000004000007800000200000080000110000068000002000004400000d0000038000012000005400001b000000800001300000180000100000044000001000007400000e000006000001b000005c0000110000000000000000006800000e000001000001a000000c000010000006000000f000000000001200000000000000000000000000000004c00000f000006000001a00000500000010000010000019000001000001a000006400000c00000380000080000028000003000004000001e0000044000010000003000001c000004800000b0000004000017000007400000e000006c00000d000006400000a0000030000009000006000000f000003c00000f000005000001a000002000001d000001000001e0000040000017000002800001800000080000130000060000013000003c0000050000038000012
  | 2 => 0x6400001c00000400000080000034000016000005000000800000100000020000064000004000005c00000300000440000180000064000013000000800000700000240000100000060000016000005c00000f000003c0000020000030000009000007800001d000005c0000080000010000006000002400000c0000060000001000001c00001e000000c000004000002400001700000080000160000000000000000000000000000000440000020000018000016000000400000e0000064000009000000000000e0000050000004000001400000c0000000000004000004c00000a000004c00001c000002800000d000001000001e000002800000d000007800001e0000010000011000000000000a0000018000006000001c000016000004c000005000005c0000020000044000013000006c000001000002c0000030000050000005000006000001000000040000140000078000017000000c000009
  | 3 => 0x7400001e000006000000c000007400001e000006800001d000001c00001d0000064000016000000800000700000580000070000000000015000006c000011000003400001e0000018000015000006000000b0000050000006000004c00000000000640000070000048000018000004c0000020000064000017000005400001c0000060000001000002c00000b0000050000010000006400001500000000000000000000000000000000400001600000140000080000078000011000003c00001800000440000160000040000003000005800000d000006c0000180000024000017000001c00001b000002000001d000003c00000400000000000000000058000002000007400000f0000008000000000005c0000130000030000003000007400000d000007000001800000140000160000060000019000001400000d000000c0000030000064000005000005c0000040000050000014000007400001d
  | 4 => 0x0
  | 5 => 0x48000009000006c00001d0000010000002000006c000010000002c00001700000680000040000038000006000002000001c000003c000008000007800000c000004000001900000140000020000014000011000007400000e00000200000080000050000006000005c0000190000078000019000001000001a000000c0000040000014000011000003000000f00000480000000000060000000000000000000000000000000000000014000011000006000001a00000100000190000040000007000002c0000080000030000001000005400001200000300000140000078000012000002c000016000002800000d00000140000160000070000018000003400000a000002c00000f0000068000011000003c000002000006c000003000005c0000100000070000018000002800000d00000780000080000054000012000007800000a000007800000a000004000001b000003800000f000005800000d
  | 6 => 0x400000080000010000002000004c000019000000c0000160000014000015000005c00001300000140000100000074000004000002c000012000003400001e000002000001c0000028000004000006000001e000007400000e0000074000000000000c00001b000005c000019000006000001300000180000080000050000006000004000000b000005800001a000007400000f000001000001a00000000000000000000000000000005c00000a000006000001a000005c00000c0000064000009000006000000a0000028000010000000c00000a00000740000190000064000009000005800000b000006c0000010000078000008000005000001a000000000000f000007000000800000280000000000000000003000004800000e0000068000019000003c000004000000000000000000700000180000074000004000001c000001000002000000300000700000060000068000011000002400000d
  | 7 => 0x7800000f0000004000010000004400001800000780000160000060000016000006800000c000004c0000100000024000010000005000001d00000480000010000004000013000004c000014000007400001c00000700000090000000000018000005c000013000004c0000050000068000001000005400001c000006800000e0000058000013000000c0000060000078000019000001400000600000000000000000000000000000002400000c000003400001b0000010000019000006c000006000003c00000a0000010000002000002800000900000580000190000028000005000007800000f000004800000b000000800000f000003800000c0000000000000000001c000004000006400000f00000000000000000050000007000002c000011000003000001c000002000001d000003000001c000005000000700000240000150000054000008000007800001a0000074000010000001800001e
  | 8 => 0x1c000013000002400001400000400000080000068000004000006c00001b000003c0000190000008000011000003800000e000001800001b000002000001c000000c00001a000006c000011000000c00000b00000740000120000030000004000003000000d000005c00000a00000680000010000078000009000000c000004000001000001a000000000000f000003c0000160000038000009000000000000000000000000000000000000000000001c00000500000500000010000064000009000002c00000400000640000050000064000008000003000000a000004000001c000007800001e000004c0000030000068000009000002800000d0000008000007000003400001b0000038000005000004c000014000003c0000180000050000006000004c0000030000070000018000004000001b000004c000002000004c000004000005800001100000340000030000034000006000001c000001
  | 9 => 0x3c000017000002c000015000004400001800000300000110000044000002000004400001900000500000120000048000018000003c000004000001c0000090000000000000000006400000a000006800001c00000400000080000018000018000002c0000130000008000001000003400000b000003800001d0000044000002000001000001a000007800001900000500000100000000000003000000000000000000000000000000078000009000001800001600000780000110000074000003000004c000001000004800001700000100000170000004000012000003800000b000005000001b0000060000019000001000001e000001000001e000002800000000000000000190000020000008000000800000000000000000050000000000002000003800000c0000060000019000001000001e000005c000001000001c000000000002800000d000004c0000110000068000000000005c000002
  | 10 => 0x400000d0000004000010000001800000300000640000190000074000015000002c0000000000054000010000001c000004000004c00001c0000008000007000006c000011000006800001d00000640000180000028000013000006c00001b000001c000003000002400000e00000080000100000058000013000006c000005000004800001800000700000140000064000018000006800000f000000000000000000000000000000000000000000000c00000b000003c000018000003000000d000000c000013000005400001a0000000000019000005c00000100000180000030000040000017000006400001100000440000130000024000015000007800000300000780000190000074000001000001800000d00000180000050000024000012000004800000b000005000001a0000004000017000005c00000a00000740000060000034000018000004c00000f00000700000090000020000004
  | 11 => 0x18000008000006800000d000005000000a000003c00001b00000700000040000030000014000006400000e0000068000011000002c00000c000005800000f0000000000000000003000000b000004c0000120000070000017000006c000008000003800000a000004c00001e0000068000018000005c00000a000004000000b000002400000c000000c00001b000004800000f0000054000018000000000000000000000000000000048000018000002c00001e00000480000040000020000013000007800001200000280000050000008000010000003400000e000006400001c0000068000018000005800000a0000024000015000004800000b00000400000110000050000009000003c00001000000700000160000010000008000004c000018000004800000b000004800000b000005800000a000006400000a00000700000060000078000001000005800000f000002c000009000006c000006
  | 12 => 0x2000000600000300000060000010000002000007000000f000004c00000200000440000030000068000019000002c000018000001000000e00000180000150000074000018000006400000a000001000000e000003c00001b000001000000e0000040000019000007400000f000007800000c0000018000008000001c00001e0000058000013000006c00000e000007000001c0000038000005000000000000000000000000000000074000012000001c00000500000500000010000074000003000002400001800000300000130000058000005000001c00001d00000780000010000020000015000004c0000030000074000010000005000001a000000400000300000040000090000070000006000006400000d00000640000080000054000002000002000001d000004800000b000003000001c00000680000170000010000013000000c0000050000020000013000001800000d000006c00001d
  | 13 => 0x3c000015000005800000b000007400000800000580000050000050000003000006c000008000004000001d000005c000005000002800000100000500000080000008000007000001000000e0000020000011000004000001c000002400000900000040000060000008000013000005000000b0000044000002000005400001c000004c00000f000003c0000160000008000008000007000001900000000000000000000000000000006000000100000200000130000010000019000004c0000120000014000016000006400001a000001c00001500000700000180000040000003000006c00000f000006c000001000005c000002000002000001d000003000001800000480000080000058000000000005400000b000004000000e000002c000003000000800000f000005c0000020000004000017000007000000900000340000000000028000015000002c00001d00000100000000000028000019
  | 14 => 0x6800000a0000068000016000000c000011000000000001e000001000000c000001400000e0000000000013000004400001400000300000140000028000004000006c000011000003400001e0000060000016000000000001d0000030000007000000c00001a00000000000170000074000008000002400000c00000200000150000014000011000001800000d0000014000017000007800000f000000000000000000000000000000058000013000006800001700000140000080000070000014000007000000b000004000001d000006c00000c000002000000c000002400001a0000014000017000003c000004000003c000004000005c000002000001400001e000000000000c000002800000800000040000060000000000015000006800000800000040000170000034000014000004800000b0000078000013000001c00000b000001800000f000003800000d00000680000010000024000007
  | 15 => 0x0
  | _ => 0

private def wordsT0B6 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x38000007000005800000b000002400001400000080000190000000000002000004400001300000600000190000000000018000007400000e000005c000003000007800000c000003400001e000006400001500000000000160000054000002000001c000016000000000001a000006c00000a000003c000014000000c000004000004400000200000200000070000070000005000001000000c00000000000000000000000000000004000000b00000200000130000064000009000003000000d0000014000008000000800000b000007800000b0000070000014000001400000c0000028000001000004800000b00000640000110000054000012000006400001b0000028000002000000000001600000140000180000008000013000002400000d000003000001c000000800000f0000034000014000006800000700000180000150000028000001000002000001a00000240000100000004000005
  | 1 => 0x7000000e000006000000c00000380000070000004000008000004000001b00000140000050000030000001000001800000e000001c00001b000006800001d0000008000007000004400000d0000070000003000002000001c000000c000006000004c00000c0000004000013000006c00001e00000480000180000034000007000005400001c0000020000016000001800000a0000004000000000000000000000000000000000000030000010000003400001b0000044000015000001c00000500000700000100000034000008000003000001a000002000000900000440000140000018000008000004800000b000000800000f000004c000003000001c000013000000c00000b0000054000006000005000000a000003400001b0000050000005000000800000f000005000001a000005000001a000003400001200000180000190000070000010000001000001b00000240000160000018000002
  | 2 => 0x7400001e000007000000e0000004000010000003c000007000006800000900000040000120000064000018000000800001c000001c00000c00000280000040000048000001000005c000003000002c0000090000034000002000005c0000080000034000005000005400000800000140000160000000000000000006400001700000500000060000008000018000007000000c000004c000005000000000000000000000000000000074000012000000400000e000000c00000b000004c0000120000078000007000002000001e00000380000180000034000002000005000000d00000340000000000034000014000001800000e000006c0000010000014000013000006800001c000001400001c000000400000a0000078000012000000c000002000003800000c000003000001c000004400001300000000000030000044000009000001c0000090000000000014000002800001d000005c000016
  | 3 => 0xc000011000005000000a000006000000c0000034000010000006400001700000500000000000004000018000000c00001c000004c00001d000006000001600000280000040000004000013000004c00001d0000044000000000000800001c000003800001700000180000000000030000002000000800000d000002c00001900000580000130000068000018000003c000002000002c00001d00000000000000000000000000000004000000b0000014000008000003000000d00000700000140000074000007000000c000010000001c00000d0000068000002000005c000009000000c000000000006c000001000006000001900000680000090000068000004000006400000600000440000070000078000007000001400001a000003c00000e000004c000003000000800000f000005000001a0000040000001000007400000f0000004000017000006000001100000700000070000004000017
  | 4 => 0x0
  | 5 => 0x34000016000000400001000000300000060000004000012000005c0000020000030000016000006400001e00000700000180000060000012000002000001c0000004000013000006400000a000002800001e000001c0000150000038000010000002400001b0000070000016000004c00000c00000780000090000064000017000003c000014000001400000e000006c000001000002c00000e00000000000000000000000000000007000001b000003400001b0000024000002000003000000d0000004000002000000800001e00000600000180000048000005000001400000d0000060000015000002800000d000002400001500000140000160000074000003000005800001d000005000001e000003000000d000005c00000c000005c0000090000060000019000004c000003000000c000007000001400001e00000200000150000074000016000005c00000e0000030000010000004400001c
  | 6 => 0x5000000a000002c000015000005800000b0000070000018000007800001200000300000020000068000009000004c00001e000007000001c0000050000008000002c000017000001c000009000006000000e00000400000020000004000006000000c0000190000008000008000000400001d0000050000006000005400001c0000064000017000005000000a0000030000010000000800001b00000000000000000000000000000006c000005000007800001100000140000080000020000013000003000000c000005c00001d0000030000010000007800001e000002c00001a00000280000080000060000019000002c000005000003000001c000002c00000d000001c0000070000060000009000006c00000f0000050000014000003800000f000003800000c0000004000017000005c0000020000044000000000000c00000b0000028000007000002800000000000500000010000010000015
  | 7 => 0x5c00001b0000010000002000005000000a000006400001b00000500000070000020000006000005400000e000005c0000160000078000008000003000000b000001c000009000001000000e00000280000020000004000004000005800001c00000240000080000010000010000003800000800000040000160000074000012000004400000200000080000050000070000008000005400001a00000000000000000000000000000005400001c000001c0000050000070000014000005c00000c0000054000002000000c000009000000c0000000000018000005000005c000007000002c000012000005800000a000000800000f000001c0000060000044000005000000c00001d00000500000080000058000001000003400000c000003000000c000001800000e000002c000005000000c000007000003800001d0000068000009000003c00001a000005400001c000002000001d0000008000011
  | 8 => 0x200000040000044000018000004800000900000700000170000074000017000005400000d000006800001c000001c00001c000002c000014000005800000f000005800000f0000008000007000007800000100000540000060000000000018000006c0000040000058000018000007800000f0000048000018000003800001d000004c00000f0000004000007000007400000e000003c00001700000000000000000000000000000000800000d0000078000011000000400000e00000140000080000024000018000004000000d0000068000017000001c00001d000002400001100000680000170000004000017000000800000f000006c000001000004c0000050000064000014000006000001000000280000010000014000004000005000001200000780000080000034000014000004800000b000003000000900000340000160000020000015000004800001d00000100000020000020000011
  | 9 => 0x5000000a0000014000012000002400001400000180000000000040000015000001800001d00000280000000000018000004000000c000013000006000001600000040000130000018000015000003000000f0000064000016000004c000019000004400001d000001c00001a0000068000012000005c00000a000006c000005000001400001100000580000080000024000010000006c0000020000000000000000000000000000000040000160000014000008000000800001c0000010000019000005800000100000300000130000010000008000006000001200000780000010000008000001000004800000b000002000001d0000034000014000003000001e000001800000d000003800001e0000054000006000006800000f00000000000100000060000019000003c0000040000070000018000004800000a00000040000180000070000000000006c00000f0000044000005000004400000e
  | 10 => 0x30000006000007800000f00000300000060000004000018000005c00000e000004c0000080000030000009000007000000d00000300000130000028000004000002000001c000000c00001a000006c0000090000044000016000003800001d000003c000005000001800001a000003c000013000003800001d00000780000090000060000001000004c000018000004800001b000001c0000100000000000000000000000000000000600000010000018000016000003400001b000003c000018000000c0000070000008000001000004000000d000005c00000200000140000120000074000012000006c0000010000060000019000003000001c00000640000130000078000005000005800001a000001400000a0000018000001000006c00001d000002800000d00000680000090000024000015000003c00001c00000600000010000064000004000001c00000b00000140000110000050000016
  | 11 => 0x280000050000018000003000005000000a000001400000c000002c00001c000004400000f0000074000014000002000001a000007400000f000004800000100000140000020000040000019000002c000001000000c000016000005c00000d0000034000004000003000001a0000064000013000004c00000f0000018000008000000800000d000006c000001000000c000008000000c00000b00000000000000000000000000000005400001c000005c00000c0000024000002000003c0000180000030000006000002800000e0000004000002000007800000f0000064000004000006000001b000003c000004000000c0000070000024000015000000800001b000005400000f000005000000d000004c00001800000740000030000034000005000003800000c000005c00000200000040000170000030000007000002000001b0000074000010000004800001a0000030000019000004000001b
  | 12 => 0x7800000f000007800000f00000040000100000010000013000007800000a000002400001b000004400000b000004c00001b000003400000d000005400001b000002000001c000003c000006000005000000d000001800000f000002c00000d0000048000015000006000001d000000400000a0000050000006000002400000c0000014000011000003800001a0000004000012000006c00000300000000000000000000000000000005c00000a000000400000e000007400000300000700000140000040000010000003800000c000005000001d0000024000009000001000001e0000054000017000004000001b0000060000019000006c0000010000064000011000000400000e000004c000019000001400001600000640000090000074000008000005800000a000005800000a000004c0000030000024000017000006000001e000000c0000000000074000013000001400000e0000048000010
  | 13 => 0x2c000015000000c000011000003c000017000006000000e0000034000001000004c00001b000002400000d000000400000c000005000000300000400000190000024000010000001000000e0000064000011000001c00001b0000010000016000001c000006000007000000f00000580000100000044000002000007800000900000480000180000058000012000006c00000c000007000000500000000000000000000000000000006c000005000004c000012000004c000012000003800000a000002c0000030000060000018000003800001d0000030000017000007400001d000001000001a000005000001a00000140000160000078000008000006c0000100000010000012000000400000e000006000001c000001c000010000002c00001c000001800000e0000044000013000006c000001000003400000b00000240000150000028000005000001000000100000740000100000028000001
  | 14 => 0x6c00001d00000300000060000000000000000003c00000f000005c00001e000000c000011000006400001900000700000130000014000012000002c000017000007000000500000740000180000068000015000001c000003000001c000012000002c000016000007000000c000006400000f0000064000017000000800000d000000000000000000500000110000044000002000001c000012000000000000000000000000000000014000011000005c00000c000003000000d000006000001a000001c000017000000c000007000007800000d000000800000b000005c0000020000008000012000006c0000010000068000009000001800000e000004c000018000007000001d000006c000004000002800000b000004800000c0000024000003000000800000f000002800000d000004000001b0000068000001000005000001a0000074000002000002000001100000780000080000040000006
  | 15 => 0x28000005000007800000f0000020000004000001800000800000140000020000020000016000002800000300000740000180000014000011000006800001d000005800000f00000280000040000024000006000003c00001b000000c0000070000014000018000007400000f000004400001e000007000001b000005800001300000480000180000070000014000004000000e000004000001e000000000000000000000000000000064000017000000400000e000000c00000b000002c00001e000000c00001d000000c000002000005000001e000005c00001a000005c00000500000680000120000054000012000004000001b000002800000d000005800000e0000014000019000004400001d000005c0000090000004000005000001c000008000006c000001000004000001b000002000001d000002000000c000007000000b000004400000f0000030000012000002c0000010000018000008
  | _ => 0

private def wordsT0B7 (i : ℕ) : ℕ :=
  match (i/1)%16 with
  | 0 => 0x5c00001b000006800000d000003c00001700000680000030000078000014000007400000b0000008000005000004c0000170000020000018000000000000000000180000150000000000000000002c00000a0000074000019000006800000f0000034000009000005c0000070000044000013000006c0000050000018000008000005400001c000003c00000e000004400001100000080000110000000000000000000000000000000740000120000014000008000003400001b0000050000001000001c00001e0000020000001000003000000c000000800000d0000050000012000005000000e000001800000e0000014000016000004800000b000007000001500000280000160000068000005000004800001d0000008000017000002800000600000780000080000064000011000001c000006000005c00000d00000500000090000018000018000004c000004000007800001d000001c000015
  | 1 => 0x6000000c00000040000100000020000004000000c0000140000058000018000000c000002000001400001700000400000090000054000001000000c00001a00000080000070000050000008000003800001d000003800001e00000180000050000064000017000006400001b000003400001c000006c0000050000004000016000006c000005000002000001d000001400000a0000050000001000000000000000000000000000000044000002000007400000300000240000020000048000004000004800000200000380000150000020000016000003800000500000100000060000014000000000000800000f00000540000120000078000008000000000001c00000780000090000028000001000000000001200000180000080000028000017000000c000007000006800000900000740000100000048000016000007400000f000003400000f000006c00000200000700000070000058000012
  | 2 => 0x30000006000002800000500000340000160000058000001000007000000e0000008000003000004000000c000006800000d000000400000900000400000190000004000013000002000001c00000500000150000060000002000002800001e0000048000016000000c0000080000008000012000002c000019000005c00000a0000028000003000004800001c0000068000010000004000000a0000000000000000000000000000000740000120000070000014000006c000006000003800000a000002000001d00000500000160000040000012000005000001a000004c000018000002400000e000003c000004000002000001d000004800000b0000008000010000000c00001c000001000000e000004c00001c00000340000120000014000019000001000001e0000004000017000001800000e00000740000170000070000007000004000001e0000070000013000002c00001a000005c000016
  | 3 => 0x6c00001d000006400001c000007000000e000006c000007000003000000c000005400000c00000380000160000050000014000005c00000e000003400001e000001800001500000740000180000030000010000007000001600000300000040000044000002000004c00001a0000000000003000004000000b000006000000100000580000130000050000016000001000000a0000008000014000000000000000000000000000000060000001000000400000e0000068000017000001c000005000006c0000010000074000008000000000001b00000540000120000068000014000004000001c00000600000190000044000013000003c000004000002800001500000240000030000040000017000000800001d000002000000d0000010000017000004c000003000003c000004000001400001600000480000090000058000014000003400000b000006c00001d000000800001e000006800000b
  | 4 => 0x5000000a000005400001a000005c00001b0000034000002000003000000d000005800001300000040000180000050000001000004800000c000002c0000170000028000004000002400001000000440000120000060000000000003c000013000001800000a000000c000000000000800001c000003c0000140000074000012000004c00000f0000054000018000006800000b000004400000200000000000000000000000000000001000001a0000078000011000004c0000120000020000013000005000001a0000020000019000007400000b000004c0000030000050000010000001000000e000005c000002000006c000001000000c000007000003800001d00000480000000000018000019000002400000c00000400000000000014000012000005000001a0000078000008000000800000f000003c00001c00000780000000000008000012000001c00000b00000380000000000040000010
  | 5 => 0x440000180000034000016000003400001600000200000030000048000014000004000000c000000c00000500000780000170000000000011000001c000009000004400000d00000040000130000064000004000001c0000030000004000007000001c000010000007000000c000002400001e0000048000018000006c000005000000c000004000003c0000180000060000012000002000001c00000000000000000000000000000006c000005000004800000400000480000040000068000017000005800001d00000140000140000074000016000006000001a00000700000130000078000012000000c0000070000074000010000006c000001000002400001500000240000100000024000010000002000001d000002000001c000001000001d0000014000016000001000001e0000004000017000000000001e000006c00001a0000060000019000000000000e00000640000080000014000016
  | 6 => 0x48000009000005c00001b000007000000e0000004000000000002400000c000007000000e0000030000000000003c0000140000024000014000005800000f000005800000f000005800000f0000018000005000002800001b000001c0000090000060000014000002400000f0000008000007000007000001b0000058000013000002800000300000180000180000014000009000001800000b000000000000000000000000000000064000017000001400000800000640000090000010000019000003400001800000640000080000030000002000004400001d000004000001400000040000020000054000012000002c000005000004000001b0000030000014000002c00000200000540000010000054000004000006c000013000002c00000e0000074000010000001800000e00000340000140000040000001000001000000e0000024000006000006000001100000180000150000070000011
  | 7 => 0x2c000015000005000000a000002c000015000007000000e000000400001b0000054000007000006800000d000003000000e000000c0000060000060000016000007800000c000007800000c0000064000002000007400000c000006c000002000001c000008000005c00001100000680000000000020000015000003800001d00000600000010000010000013000005400000c000006c00000f00000000000000000000000000000005c00000a0000000000000000001c0000050000074000003000001400001c0000078000016000002800001e000007000000800000340000180000020000017000005c000002000005800000a0000034000014000005800000d000006c00001a000003400001b000005c00000f000006000001e0000028000002000002c00000500000440000130000074000010000003c00000b000002c0000050000000000014000001c0000010000004000017000006c000000
  | 8 => 0x0
  | 9 => 0x0
  | _ => 0

def words (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => wordsT0B0 i
  | 1 => wordsT0B1 i
  | 2 => wordsT0B2 i
  | 3 => wordsT0B3 i
  | 4 => wordsT0B4 i
  | 5 => wordsT0B5 i
  | 6 => wordsT0B6 i
  | 7 => wordsT0B7 i
  | _ => 0

def quots (i : ℕ) : ℕ :=
  (TensorRectangularBorder.sparseDot (rowTerms data 6 6 3 5 i (by decide)) (fun j => words j.val)
    - 67108864^i) / 31
end WideSliceBlockN6P6K3
end

section
namespace WideSliceBlockN6P6K3
open TensorSliceBlock TensorSliceBlock.Numeric TensorRectangularBorder
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem feasible : Feasible (Fin 3) (Fin (3+1)) (Fin 5) (owner (show 6 ≤ 6 by decide)) := by
  apply block data 6 6 3 5 (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  apply onto data 6 6 3 5 (by decide) words quots
  · let test (j : ℕ) : Prop := TensorRadix.smallDigits 67108864 32 108 (words j) = true
    change ∀ k : Fin 122, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=61) (b:=61)
      (TensorFiniteWindows.join (s:=0) (a:=30) (b:=31)
      (TensorFiniteWindows.join (s:=0) (a:=15) (b:=15)
      (TensorFiniteWindows.join (s:=0) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (7+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=15) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (15+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (22+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=30) (a:=15) (b:=16)
      (TensorFiniteWindows.join (s:=30) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (30+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (37+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=45) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (45+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (53+k.val) from by decide +kernel))))
      (TensorFiniteWindows.join (s:=61) (a:=30) (b:=31)
      (TensorFiniteWindows.join (s:=61) (a:=15) (b:=15)
      (TensorFiniteWindows.join (s:=61) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (61+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (68+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=76) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (76+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (83+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=91) (a:=15) (b:=16)
      (TensorFiniteWindows.join (s:=91) (a:=7) (b:=8)
      (show ∀ k : Fin 7, test (91+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (98+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=106) (a:=8) (b:=8)
      (show ∀ k : Fin 8, test (106+k.val) from by decide +kernel)
      (show ∀ k : Fin 8, test (114+k.val) from by decide +kernel)))))
  · let test (i : ℕ) : Prop := TensorRadix.smallDigits 67108864 1048576 108 (quots i) = true
    change ∀ k : Fin 108, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=54) (b:=54)
      (TensorFiniteWindows.join (s:=0) (a:=27) (b:=27)
      (TensorFiniteWindows.join (s:=0) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (6+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=13) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (13+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (20+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=27) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=27) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (27+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (33+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=40) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (40+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (47+k.val) from by decide +kernel))))
      (TensorFiniteWindows.join (s:=54) (a:=27) (b:=27)
      (TensorFiniteWindows.join (s:=54) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=54) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (54+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (60+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=67) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (67+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (74+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=81) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=81) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (81+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (87+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=94) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (94+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (101+k.val) from by decide +kernel)))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 6 6 3 5 i (by decide)) (fun _ => 1 : _ → ℕ)*32 < 67108864
    change ∀ k : Fin 108, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=54) (b:=54)
      (TensorFiniteWindows.join (s:=0) (a:=27) (b:=27)
      (TensorFiniteWindows.join (s:=0) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (6+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=13) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (13+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (20+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=27) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=27) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (27+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (33+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=40) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (40+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (47+k.val) from by decide +kernel))))
      (TensorFiniteWindows.join (s:=54) (a:=27) (b:=27)
      (TensorFiniteWindows.join (s:=54) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=54) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (54+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (60+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=67) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (67+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (74+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=81) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=81) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (81+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (87+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=94) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (94+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (101+k.val) from by decide +kernel)))))
  · let test (i : ℕ) : Prop := sparseDot (rowTerms data 6 6 3 5 i (by decide)) (fun j => words j.val) = 67108864^i+31*quots i
    change ∀ k : Fin 108, test k.val
    simpa only [Nat.zero_add] using (TensorFiniteWindows.join (s:=0) (a:=54) (b:=54)
      (TensorFiniteWindows.join (s:=0) (a:=27) (b:=27)
      (TensorFiniteWindows.join (s:=0) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=0) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (0+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (6+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=13) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (13+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (20+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=27) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=27) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (27+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (33+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=40) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (40+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (47+k.val) from by decide +kernel))))
      (TensorFiniteWindows.join (s:=54) (a:=27) (b:=27)
      (TensorFiniteWindows.join (s:=54) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=54) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (54+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (60+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=67) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (67+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (74+k.val) from by decide +kernel)))
      (TensorFiniteWindows.join (s:=81) (a:=13) (b:=14)
      (TensorFiniteWindows.join (s:=81) (a:=6) (b:=7)
      (show ∀ k : Fin 6, test (81+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (87+k.val) from by decide +kernel))
      (TensorFiniteWindows.join (s:=94) (a:=7) (b:=7)
      (show ∀ k : Fin 7, test (94+k.val) from by decide +kernel)
      (show ∀ k : Fin 7, test (101+k.val) from by decide +kernel)))))
end WideSliceBlockN6P6K3
end

section
namespace TensorAllSliceGrowth
open CriticalTensor TensorFixedSlice TensorUniformThinBorders TensorSliceBlock

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem thin3_0 (t : ℕ) (hn : 7 ≤ 3+4*t) :
    Thin (3+4*t-3) (0+2*t) := by
  have tile := add_foreign (p:=4) (n:=5) (b:=1) (by decide) WideSliceBlockN5P4K0.feasible 1
  have all := family (n:=3) (b:=0) (r:=1) (k:=0) WideSliceBlockN3P3K0.feasible tile t
  have a : 3+4*t-3+3=3+4*t := by omega
  have nz : (3+4*t-3)*(3+4*t-3+2)*(3+4*t-3+3)≠0 := by
    have pos : 0 < 3+4*t-3 := by omega
    positivity
  have cost : baseline (3+4*t-3) (0+2*t) = 1+0*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(0+2*t)-(3+4*t-3)=0 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem thin3_2 (t : ℕ) (hn : 7 ≤ 3+4*t) :
    Thin (3+4*t-3) (1+2*t) := by
  have tile := add_foreign (p:=4) (n:=5) (b:=2) (by decide) WideSliceBlockN5P4K2.feasible 1
  have all := family (n:=3) (b:=1) (r:=2) (k:=2) WideSliceBlockN3P3K2.feasible tile t
  have a : 3+4*t-3+3=3+4*t := by omega
  have nz : (3+4*t-3)*(3+4*t-3+2)*(3+4*t-3+3)≠0 := by
    have pos : 0 < 3+4*t-3 := by omega
    positivity
  have cost : baseline (3+4*t-3) (1+2*t) = 2+2*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(1+2*t)-(3+4*t-3)=2 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem thin4_1 (t : ℕ) (hn : 7 ≤ 4+4*t) :
    Thin (4+4*t-3) (1+2*t) := by
  have tile := add_foreign (p:=4) (n:=6) (b:=2) (by decide) WideSliceBlockN6P4K1.feasible 1
  have all := family (n:=4) (b:=1) (r:=2) (k:=1) WideSliceBlockN4P4K1.feasible tile t
  have a : 4+4*t-3+3=4+4*t := by omega
  have nz : (4+4*t-3)*(4+4*t-3+2)*(4+4*t-3+3)≠0 := by
    have pos : 0 < 4+4*t-3 := by omega
    positivity
  have cost : baseline (4+4*t-3) (1+2*t) = 2+1*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(1+2*t)-(4+4*t-3)=1 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem thin4_3 (t : ℕ) (hn : 7 ≤ 4+4*t) :
    Thin (4+4*t-3) (2+2*t) := by
  have tile := add_foreign (p:=4) (n:=6) (b:=3) (by decide) WideSliceBlockN6P4K3.feasible 1
  have all := family (n:=4) (b:=2) (r:=4) (k:=3) WideSliceBlockN4P4K3.feasible tile t
  have a : 4+4*t-3+3=4+4*t := by omega
  have nz : (4+4*t-3)*(4+4*t-3+2)*(4+4*t-3+3)≠0 := by
    have pos : 0 < 4+4*t-3 := by omega
    positivity
  have cost : baseline (4+4*t-3) (2+2*t) = 4+3*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(2+2*t)-(4+4*t-3)=3 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem thin5_0 (t : ℕ) (hn : 7 ≤ 5+4*t) :
    Thin (5+4*t-3) (1+2*t) := by
  have tile := add_foreign (p:=4) (n:=5) (b:=1) (by decide) WideSliceBlockN5P4K0.feasible 2
  have all := family (n:=5) (b:=1) (r:=1) (k:=0) WideSliceBlockN5P5K0.feasible tile t
  have a : 5+4*t-3+3=5+4*t := by omega
  have nz : (5+4*t-3)*(5+4*t-3+2)*(5+4*t-3+3)≠0 := by
    have pos : 0 < 5+4*t-3 := by omega
    positivity
  have cost : baseline (5+4*t-3) (1+2*t) = 1+0*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(1+2*t)-(5+4*t-3)=0 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem thin5_2 (t : ℕ) (hn : 7 ≤ 5+4*t) :
    Thin (5+4*t-3) (2+2*t) := by
  have tile := add_foreign (p:=4) (n:=5) (b:=2) (by decide) WideSliceBlockN5P4K2.feasible 2
  have all := family (n:=5) (b:=2) (r:=3) (k:=2) WideSliceBlockN5P5K2.feasible tile t
  have a : 5+4*t-3+3=5+4*t := by omega
  have nz : (5+4*t-3)*(5+4*t-3+2)*(5+4*t-3+3)≠0 := by
    have pos : 0 < 5+4*t-3 := by omega
    positivity
  have cost : baseline (5+4*t-3) (2+2*t) = 3+2*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(2+2*t)-(5+4*t-3)=2 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem thin6_1 (t : ℕ) (hn : 7 ≤ 6+4*t) :
    Thin (6+4*t-3) (2+2*t) := by
  have tile := add_foreign (p:=4) (n:=6) (b:=2) (by decide) WideSliceBlockN6P4K1.feasible 2
  have all := family (n:=6) (b:=2) (r:=2) (k:=1) WideSliceBlockN6P6K1.feasible tile t
  have a : 6+4*t-3+3=6+4*t := by omega
  have nz : (6+4*t-3)*(6+4*t-3+2)*(6+4*t-3+3)≠0 := by
    have pos : 0 < 6+4*t-3 := by omega
    positivity
  have cost : baseline (6+4*t-3) (2+2*t) = 2+1*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(2+2*t)-(6+4*t-3)=1 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
private theorem thin6_3 (t : ℕ) (hn : 7 ≤ 6+4*t) :
    Thin (6+4*t-3) (3+2*t) := by
  have tile := add_foreign (p:=4) (n:=6) (b:=3) (by decide) WideSliceBlockN6P4K3.feasible 2
  have all := family (n:=6) (b:=3) (r:=5) (k:=3) WideSliceBlockN6P6K3.feasible tile t
  have a : 6+4*t-3+3=6+4*t := by omega
  have nz : (6+4*t-3)*(6+4*t-3+2)*(6+4*t-3+3)≠0 := by
    have pos : 0 < 6+4*t-3 := by omega
    positivity
  have cost : baseline (6+4*t-3) (3+2*t) = 5+3*t := by
    unfold baseline
    rw [if_neg nz,a,show 2*(3+2*t)-(6+4*t-3)=3 by omega,Nat.ceilDiv_eq_add_pred_div]
    omega
  unfold Thin
  rw [a,cost]
  exact border_of_block all

/- The two strip certificates hold for every eligible first dimension. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem all_pairs (n : ℕ) (hn : 7 ≤ n) : ∃ b, b ≤ n ∧ n-3 ≤ 2*b ∧ Pair (n-3) b := by
  let t := (n-3)/4
  have decomp : n=3+4*t ∨ n=4+4*t ∨ n=5+4*t ∨ n=6+4*t := by dsimp [t]; omega
  rcases decomp with e|e|e|e
  · rw [e] at hn ⊢
    refine ⟨0+2*t,by omega,by omega,thin3_0 t hn,?_⟩
    simpa only [show 0+2*t+1=1+2*t by omega] using thin3_2 t hn
  · rw [e] at hn ⊢
    refine ⟨1+2*t,by omega,by omega,thin4_1 t hn,?_⟩
    simpa only [show 1+2*t+1=2+2*t by omega] using thin4_3 t hn
  · rw [e] at hn ⊢
    refine ⟨1+2*t,by omega,by omega,thin5_0 t hn,?_⟩
    simpa only [show 1+2*t+1=2+2*t by omega] using thin5_2 t hn
  · rw [e] at hn ⊢
    refine ⟨2+2*t,by omega,by omega,thin6_1 t hn,?_⟩
    simpa only [show 2+2*t+1=3+2*t by omega] using thin6_3 t hn

/- The full second hypothesis of the accepted reduction, with the registered
rank and chart definitions and without any upper bound on either dimension. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem full_growth : TensorThinTarget.H2 := TensorThinTarget.h2_of_pairs all_pairs

end TensorAllSliceGrowth
end

end FriedlandRegularGrowth

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := FriedlandRegularGrowth.TensorAllSliceGrowth.full_growth
