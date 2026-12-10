import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Complex
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Perfect
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Floor.Div

/- Uniform star-block tangent witnesses for the known gap-two generic-rank family.
   Parent reduction and generic-rank bridge: @mattdorman, PR #18795.
   Polynomial-open method credit: @mattdorman, PR #14831.
   The paired-pole construction, normal elimination and induction are written here. -/




namespace GapTwoCrossElimination
open Matrix
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem zero_of_block_equations (A S T : Matrix J J ℂ)
    (c0 c1 : J → ℂ) (ha : A.det≠0)
    (hq : (S*A.adjugate*T*A-A.adjugate*T*A*S).det≠0)
    (h0 : A.mulVec c0+(T*A).mulVec c1=0)
    (h1 : (A*S).mulVec c0+(T*A*S).mulVec c1=0) : c0=0 ∧ c1=0 := by
  let M := A.adjugate*T*A
  have e0 : A.det • c0+M.mulVec c1=0 := by
    have h := congrArg (fun v => A.adjugate.mulVec v) h0
    simpa only [Matrix.mulVec_add,Matrix.mulVec_mulVec,← Matrix.mul_assoc,
      Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_zero] using h
  have e1 : A.det • S.mulVec c0+(M*S).mulVec c1=0 := by
    have h := congrArg (fun v => A.adjugate.mulVec v) h1
    simpa only [Matrix.mulVec_add,Matrix.mulVec_mulVec,← Matrix.mul_assoc,
      Matrix.adjugate_mul,smul_mul,one_mul,Matrix.smul_mulVec,
      Matrix.mulVec_zero] using h
  have es : A.det • S.mulVec c0+(S*M).mulVec c1=0 := by
    have h := congrArg (fun v => S.mulVec v) e0
    simpa only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
      Matrix.mulVec_zero] using h
  have he : (S*M-M*S).mulVec c1=0 := by
    rw [Matrix.sub_mulVec]
    funext i
    have a := congrFun es i
    have b := congrFun e1 i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at a b
    change (S*M).mulVec c1 i-(M*S).mulVec c1 i=0
    linear_combination a-b
  have hd : (S*M-M*S).det≠0 := by simpa only [M,Matrix.mul_assoc] using hq
  have c1zero : c1=0 := by
    have h := congrArg (fun v => (S*M-M*S).adjugate.mulVec v) he
    simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
      Matrix.one_mulVec,Matrix.mulVec_zero] at h
    funext i
    have hi := congrFun h i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hd
  have c0zero : c0=0 := by
    rw [c1zero,Matrix.mulVec_zero,add_zero] at e0
    funext i
    have hi := congrFun e0 i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left ha
  exact ⟨c0zero,c1zero⟩

end GapTwoCrossElimination


namespace GapTwoCrossSystem
open Matrix Finset
abbrev J := Fin 3
abbrev Six := Fin 2 × J

def s : J → ℂ := ![0,1,2]
def t : J → ℂ := ![3,4,6]
def S : Matrix J J ℂ := diagonal s
def T : Matrix J J ℂ := diagonal t

def P (A : Matrix J J ℂ) : Matrix Six Six ℂ := fun r c =>
  A r.2 c.2 * (if r.1=0 then 1 else s c.2) * (if c.1=0 then 1 else t r.2)

def B (A : Matrix J J ℂ) : Matrix Six J ℂ := fun r j =>
  -(t r.2)^2*A r.2 j*(if r.1=0 then 1 else s j)

def Q (A : Matrix J J ℂ) := S*A.adjugate*T*A-A.adjugate*T*A*S

noncomputable def transfer (A : Matrix J J ℂ) : Matrix Six J ℂ := (P A)⁻¹*B A

lemma first_row (A : Matrix J J ℂ) (v : Six → ℂ) (i : J) :
    (P A).mulVec v (0,i)=A.mulVec (fun j => v (0,j)) i+
      (T*A).mulVec (fun j => v (1,j)) i := by
  simp [P,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    T,Matrix.diagonal_mul,mul_assoc]
  apply sum_congr rfl
  intro j hj
  ring

lemma second_row (A : Matrix J J ℂ) (v : Six → ℂ) (i : J) :
    (P A).mulVec v (1,i)=(A*S).mulVec (fun j => v (0,j)) i+
      (T*A*S).mulVec (fun j => v (1,j)) i := by
  simp [P,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    S,T,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_assoc]
  apply sum_congr rfl
  intro j hj
  ring

lemma kernel_zero (A : Matrix J J ℂ) (ha : A.det≠0) (hq : (Q A).det≠0)
    (v : Six → ℂ) (hv : (P A).mulVec v=0) : v=0 := by
  have h0 : A.mulVec (fun j => v (0,j))+(T*A).mulVec (fun j => v (1,j))=0 := by
    funext i
    have h := congrFun hv (0,i)
    rw [first_row] at h
    exact h
  have h1 : (A*S).mulVec (fun j => v (0,j))+(T*A*S).mulVec (fun j => v (1,j))=0 := by
    funext i
    have h := congrFun hv (1,i)
    rw [second_row] at h
    exact h
  obtain ⟨h0,h1⟩ := GapTwoCrossElimination.zero_of_block_equations A S T
    (fun j => v (0,j)) (fun j => v (1,j)) ha hq h0 h1
  funext r
  rcases r with ⟨r,i⟩
  fin_cases r
  · exact congrFun h0 i
  · exact congrFun h1 i

lemma injective (A : Matrix J J ℂ) (ha : A.det≠0) (hq : (Q A).det≠0) :
    Function.Injective (P A).mulVec := by
  intro x y he
  apply sub_eq_zero.mp
  apply kernel_zero A ha hq
  rw [Matrix.mulVec_sub,he,sub_self]

lemma det_ne_zero (A : Matrix J J ℂ) (ha : A.det≠0) (hq : (Q A).det≠0) :
    (P A).det≠0 := by
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (injective A ha hq))).ne_zero

lemma transfer_equations (A : Matrix J J ℂ) (ha : A.det≠0) (hq : (Q A).det≠0) :
    P A*transfer A=B A := by
  unfold transfer
  rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne_zero A ha hq)),Matrix.one_mul]

lemma transfer_unique (A : Matrix J J ℂ) (ha : A.det≠0) (hq : (Q A).det≠0)
    (a : J → ℂ) (v : Six → ℂ) (hv : (P A).mulVec v=(B A).mulVec a) :
    v=(transfer A).mulVec a := by
  apply injective A ha hq
  rw [Matrix.mulVec_mulVec,transfer_equations A ha hq]
  exact hv

end GapTwoCrossSystem



namespace U1MatrixDual
open scoped BigOperators
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

lemma functional_coordinates [DecidableEq I] (f : (I → K) →ₗ[K] K) (x : I → K) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  classical
  have hx : (∑ i, Pi.single i (x i)) = x := by ext i; simp
  conv_lhs => rw [← hx, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : Pi.single i (x i) = x i • (Pi.single i (1 : K)) := by
    ext j
    by_cases hij : j = i <;> simp [hij]
  rw [h, map_smul, smul_eq_mul, mul_comm]

lemma surjective_of_left_kernel (M : Matrix I J K)
    (h : ∀ v : I → K, (∀ j, ∑ i, v i * M i j = 0) → v = 0) :
    Function.Surjective M.mulVec := by
  classical
  apply (LinearMap.dualMap_injective_iff (f := M.mulVecLin)).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let v : I → K := fun i => f (Pi.single i 1)
  have hv : v = 0 := by
    apply h
    intro j
    have he := congrArg (fun q : Module.Dual K (J → K) => q (Pi.single j 1)) hf
    change f (M.mulVec (Pi.single j 1)) = 0 at he
    rw [functional_coordinates] at he
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, v] using he
  apply LinearMap.ext
  intro x
  rw [functional_coordinates]
  change (∑ i, v i * x i) = 0
  simp [hv]

end U1MatrixDual


namespace U1MatrixDual
open scoped BigOperators
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

lemma left_kernel_of_surjective (M : Matrix I J K) (hs : Function.Surjective M.mulVec)
    (v : I → K) (h : ∀ j, ∑ i, v i * M i j = 0) : v = 0 := by
  classical
  have hz : Matrix.vecMul v M = 0 := funext h
  ext i
  obtain ⟨u, hu⟩ := hs (Pi.single i 1)
  have hh : dotProduct v (M.mulVec u) = 0 := by
    rw [Matrix.dotProduct_mulVec, hz]
    simp
  simpa only [hu, dotProduct_single_one, Pi.zero_apply] using hh

lemma surjective_iff_left_kernel (M : Matrix I J K) :
    Function.Surjective M.mulVec ↔
      ∀ v : I → K, (∀ j, ∑ i, v i * M i j = 0) → v = 0 :=
  ⟨left_kernel_of_surjective M, surjective_of_left_kernel M⟩
end U1MatrixDual

namespace U1Tangent
open scoped BigOperators
variable {K I J L R : Type*} [Field K] [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

def matrix (x : R → I → K) (y : R → J → K) (z : R → L → K) :
    Matrix (I × J × L) (R × (I ⊕ (J ⊕ L))) K := fun row col =>
  col.2.elim
    (fun i => if i = row.1 then y col.1 row.2.1 * z col.1 row.2.2 else 0)
    (Sum.elim
      (fun j => if j = row.2.1 then x col.1 row.1 * z col.1 row.2.2 else 0)
      (fun l => if l = row.2.2 then x col.1 row.1 * y col.1 row.2.1 else 0))

def Spans (x : R → I → K) (y : R → J → K) (z : R → L → K) : Prop :=
  ∀ T : I → J → L → K, ∃ u : R → I → K, ∃ v : R → J → K, ∃ w : R → L → K,
    ∀ i j l, T i j l = ∑ t, (u t i * (y t j * z t l) +
      x t i * (v t j * z t l) + x t i * (y t j * w t l))

def Normal (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (A : I → J → L → K) : Prop :=
  (∀ t i, ∑ j, ∑ l, A i j l * y t j * z t l = 0) ∧
  (∀ t j, ∑ i, ∑ l, A i j l * x t i * z t l = 0) ∧
  (∀ t l, ∑ i, ∑ j, A i j l * x t i * y t j = 0)

lemma matrix_eval (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (q : R × (I ⊕ (J ⊕ L)) → K) (i : I) (j : J) (l : L) :
    (matrix x y z).mulVec q (i,j,l) =
      ∑ t, (q (t,.inl i) * (y t j * z t l) +
        x t i * (q (t,.inr (.inl j)) * z t l) +
        x t i * (y t j * q (t,.inr (.inr l)))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [matrix, ite_mul, Finset.sum_ite_eq']
  ring

lemma spans_iff_surjective (x : R → I → K) (y : R → J → K) (z : R → L → K) :
    Spans x y z ↔ Function.Surjective (matrix x y z).mulVec := by
  constructor
  · intro hs T
    obtain ⟨u,v,w,hh⟩ := hs (fun i j l => T (i,j,l))
    refine ⟨fun t => t.2.elim (u t.1) (Sum.elim (v t.1) (w t.1)), ?_⟩
    ext row
    rcases row with ⟨i,j,l⟩
    rw [matrix_eval, hh]
    rfl
  · intro hs T
    obtain ⟨q,hq⟩ := hs (fun row => T row.1 row.2.1 row.2.2)
    refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)),
      fun t l => q (t,.inr (.inr l)), ?_⟩
    intro i j l
    have hh := congrFun hq (i,j,l)
    rw [matrix_eval] at hh
    exact hh.symm

lemma normal_iff_left_kernel (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (A : I → J → L → K) :
    Normal x y z A ↔ ∀ col, ∑ row, A row.1 row.2.1 row.2.2 * matrix x y z row col = 0 := by
  have hu (t : R) (i : I) :
      (∑ row, A row.1 row.2.1 row.2.2 * matrix x y z row (t,.inl i)) =
        ∑ j, ∑ l, A i j l * y t j * z t l := by
    simp [matrix, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_eq', mul_assoc]
  have hv (t : R) (j : J) :
      (∑ row, A row.1 row.2.1 row.2.2 * matrix x y z row (t,.inr (.inl j))) =
        ∑ i, ∑ l, A i j l * x t i * z t l := by
    simp [matrix, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_eq', mul_assoc]
  have hw (t : R) (l : L) :
      (∑ row, A row.1 row.2.1 row.2.2 * matrix x y z row (t,.inr (.inr l))) =
        ∑ i, ∑ j, A i j l * x t i * y t j := by
    simp [matrix, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_eq', mul_assoc]
  constructor
  · rintro ⟨h1,h2,h3⟩ ⟨t,i | j | l⟩
    · rw [hu]; exact h1 t i
    · rw [hv]; exact h2 t j
    · rw [hw]; exact h3 t l
  · intro hh
    exact ⟨fun t i => (hu t i).symm.trans (hh _),
      fun t j => (hv t j).symm.trans (hh _), fun t l => (hw t l).symm.trans (hh _)⟩

lemma spans_iff_normals (x : R → I → K) (y : R → J → K) (z : R → L → K) :
    Spans x y z ↔ ∀ A : I → J → L → K, Normal x y z A → A = 0 := by
  rw [spans_iff_surjective, U1MatrixDual.surjective_iff_left_kernel]
  constructor
  · intro hs A ha
    have hh := hs (fun row => A row.1 row.2.1 row.2.2) ((normal_iff_left_kernel x y z A).mp ha)
    funext i j l
    exact congrFun hh (i,j,l)
  · intro hs A ha
    have hh := hs (fun i j l => A (i,j,l)) ((normal_iff_left_kernel x y z _).mpr ha)
    funext row
    exact congrFun (congrFun (congrFun hh row.1) row.2.1) row.2.2

end U1Tangent


namespace GapTwoStarLocal
open Finset
abbrev J := Fin 3

def s : J → ℂ := ![0,1,2]
def t : J → ℂ := ![3,4,6]
def z (tau : ℂ) (j : J) : Fin 4 → ℂ :=
  ![1,t j,-tau*(t j)^2,(t j)^2]
def n (tau : ℂ) : Fin 4 → ℂ := ![0,0,1,tau]
def alpha : J → ℂ := ![1,-2,1]

lemma s_injective : Function.Injective s := by
  intro i j he
  fin_cases i <;> fin_cases j <;>
    first | rfl | norm_num [s,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at he

lemma annihilator (tau : ℂ) (v : Fin 4 → ℂ)
    (hv : ∀ j : J, (∑ k, z tau j k*v k)=0) :
    v 0=0 ∧ v 1=0 ∧ v 3=tau*v 2 := by
  have h3 := hv 0
  have h4 := hv 1
  have h6 := hv 2
  norm_num [z,t,Fin.sum_univ_succ,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail] at h3 h4 h6
  simp only [show (Fin.succ (2 : Fin 3))=(3 : Fin 4) by rfl] at h3 h4 h6
  have hd : v 3-tau*v 2=0 := by
    linear_combination (1/3 : ℂ)*h3-(1/2 : ℂ)*h4+(1/6 : ℂ)*h6
  have h1 : v 1=0 := by linear_combination h4-h3-7*hd
  have h0 : v 0=0 := by linear_combination h3-3*h1-9*hd
  exact ⟨h0,h1,sub_eq_zero.mp hd⟩

theorem local_normal (tau : ℂ) (H : J → Fin 2 → Fin 4 → ℂ)
    (left : ∀ i k, H i 0 k+s i*H i 1 k=0)
    (self : ∀ i, (∑ k, z tau i k*H i 1 k)=0)
    (other : ∀ j i, (∑ k, z tau j k*(H i 0 k+s j*H i 1 k))=0) :
    ∃ a : J → ℂ, ∀ i j k,
      H i j k=(if j=0 then -s i else 1)*a i*n tau k := by
  have allzero (i j : J) : (∑ k, z tau j k*H i 1 k)=0 := by
    by_cases hij : i=j
    · subst j
      exact self i
    · have hc : s j-s i≠0 := by
        intro he
        exact hij (s_injective (sub_eq_zero.mp he).symm)
      have hfactor : (s j-s i)*(∑ k, z tau j k*H i 1 k)=0 := by
        rw [mul_sum]
        calc
          _ = ∑ k, z tau j k*(H i 0 k+s j*H i 1 k) := by
            apply sum_congr rfl
            intro k hk
            have he := left i k
            linear_combination -z tau j k*he
          _ = 0 := other j i
      exact (mul_eq_zero.mp hfactor).resolve_left hc
  have row (i : J) := annihilator tau (H i 1) (allzero i)
  have lone (i : J) (k : Fin 4) : H i 1 k=H i 1 2*n tau k := by
    obtain ⟨h0,h1,h3⟩ := row i
    fin_cases k
    · change H i 1 0=H i 1 2*0
      simpa using h0
    · change H i 1 1=H i 1 2*0
      simpa using h1
    · change H i 1 2=H i 1 2*1
      ring
    · change H i 1 3=H i 1 2*tau
      simpa [mul_comm] using h3
  refine ⟨fun i => H i 1 2,?_⟩
  intro i j k
  fin_cases j
  · change H i 0 k=(-s i)*(H i 1 2)*n tau k
    have he := left i k
    rw [lone i k] at he
    linear_combination he
  · change H i 1 k=1*(H i 1 2)*n tau k
    simpa using lone i k

theorem hub_parameter (w a : J → ℂ)
    (h0 : (∑ i, w i*a i)=0) (h1 : (∑ i, s i*w i*a i)=0) :
    ∀ i, w i*a i=alpha i*(w 0*a 0) := by
  norm_num [s,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at h0 h1
  intro i
  fin_cases i
  · change w 0*a 0=1*(w 0*a 0)
    ring
  · change w 1*a 1=(-2)*(w 0*a 0)
    linear_combination 2*h0-h1
  · change w 2*a 2=1*(w 0*a 0)
    linear_combination h1-h0

end GapTwoStarLocal


namespace GapTwoStarCoordinates
open Finset Matrix
abbrev J := Fin 3
abbrev Rows (G : Type*) := G × Fin 2
abbrev Cols (G : Type*) := Rows G ⊕ Fin 2
abbrev Points (G : Type*) := Option (G × J)
variable {G : Type*} [Fintype G] [DecidableEq G]

def X (V : G → Matrix J J ℂ) : Points G → J → ℂ
  | none => fun _ => 1
  | some (g,i) => fun a => V g a i

def Y : Points G → Rows G → ℂ
  | none => fun p => if p.2=0 then 1 else 0
  | some (g,i) => fun p => if p.1=g then
      (if p.2=0 then 1 else GapTwoStarLocal.s i) else 0

def Z (tau : G → ℂ) : Points G → Cols G → ℂ
  | none => Sum.elim (fun _ => 0) (fun j => if j=0 then 1 else 0)
  | some (g,i) => Sum.elim
      (fun p => if p.1=g then (if p.2=0 then 1 else GapTwoStarLocal.t i) else 0)
      (fun j => (GapTwoStarLocal.t i)^2*(if j=0 then -tau g else 1))

def corner (f : Cols G → ℂ) (g : G) : Fin 4 → ℂ :=
  ![f (.inl (g,0)),f (.inl (g,1)),f (.inr 0),f (.inr 1)]

def coordinate (V : G → Matrix J J ℂ) (H : J → Rows G → Cols G → ℂ)
    (g : G) (i : J) (j : Fin 2) (k : Cols G) : ℂ :=
  ∑ a, V g a i*H a (g,j) k

lemma reduce_y (g : G) (i : J) (f : Rows G → ℂ) :
    (∑ b, f b*Y (some (g,i)) b)=f (g,0)+GapTwoStarLocal.s i*f (g,1) := by
  simp [Y,Fintype.sum_prod_type,Fin.sum_univ_two,mul_ite,mul_comm]

lemma reduce_z (tau : G → ℂ) (g : G) (i : J) (f : Cols G → ℂ) :
    (∑ k, f k*Z tau (some (g,i)) k)=
      ∑ k : Fin 4, corner f g k*GapTwoStarLocal.z (tau g) i k := by
  simp [Z,corner,GapTwoStarLocal.z,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fin.sum_univ_two,Fin.sum_univ_succ,mul_ite,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail]
  ring

lemma reduce_hub_z (tau : G → ℂ) (f : Cols G → ℂ) :
    (∑ k, f k*Z tau none k)=f (.inr 0) := by
  simp [Z,Fintype.sum_sum_type,Fin.sum_univ_two]

lemma reduce_hub_y (f : Rows G → ℂ) :
    (∑ b, f b*Y none b)=∑ g, f (g,0) := by
  simp [Y,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma normal_coordinate_left (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (g : G) (i : J) (k : Cols G) :
    coordinate V H g i 0 k+GapTwoStarLocal.s i*coordinate V H g i 1 k=0 := by
  have h := hn.2.2 (some (g,i)) k
  have hr (a : J) :
      (∑ b, H a b k*X V (some (g,i)) a*Y (some (g,i)) b)=
        (H a (g,0) k+GapTwoStarLocal.s i*H a (g,1) k)*V g a i := by
    rw [reduce_y]
    simp only [X]
    ring
  simp_rw [hr] at h
  unfold coordinate
  rw [mul_sum,← sum_add_distrib]
  convert h using 1
  apply sum_congr rfl
  intro a ha
  ring

lemma coordinate_z (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ) (g : G) (i h : J) (j : Fin 2) :
    (∑ k, coordinate V H g i j k*Z tau (some (g,h)) k)=
      ∑ a, ∑ k, H a (g,j) k*X V (some (g,i)) a*Z tau (some (g,h)) k := by
  simp_rw [coordinate,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro k hk
  simp only [X]
  ring

lemma normal_coordinate_self (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (g : G) (i : J) :
    (∑ k : Fin 4, GapTwoStarLocal.z (tau g) i k*
      corner (coordinate V H g i 1) g k)=0 := by
  have h := hn.2.1 (some (g,i)) (g,1)
  rw [← coordinate_z V tau H g i i 1,reduce_z] at h
  simpa only [mul_comm] using h

lemma normal_coordinate_other (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (g : G) (i h : J) :
    (∑ k : Fin 4, GapTwoStarLocal.z (tau g) h k*
      (corner (coordinate V H g i 0) g k+
        GapTwoStarLocal.s h*corner (coordinate V H g i 1) g k))=0 := by
  have hr (a : J) :
      (∑ k, (H a (g,0) k+GapTwoStarLocal.s h*H a (g,1) k)*
        Z tau (some (g,h)) k)=0 := by
    have he := hn.1 (some (g,h)) a
    have hre :
        (∑ b, ∑ k, H a b k*Y (some (g,h)) b*Z tau (some (g,h)) k)=
        ∑ k, (H a (g,0) k+GapTwoStarLocal.s h*H a (g,1) k)*
          Z tau (some (g,h)) k := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [← sum_mul,reduce_y]
    rw [hre] at he
    exact he
  let f := fun k => coordinate V H g i 0 k+
    GapTwoStarLocal.s h*coordinate V H g i 1 k
  have hc (k : Fin 4) : corner f g k=
      corner (coordinate V H g i 0) g k+
        GapTwoStarLocal.s h*corner (coordinate V H g i 1) g k := by
    fin_cases k <;> rfl
  calc
    _ = ∑ k : Fin 4, corner f g k*GapTwoStarLocal.z (tau g) h k := by
      apply sum_congr rfl
      intro k hk
      rw [hc]
      ring
    _ = ∑ k, f k*Z tau (some (g,h)) k := (reduce_z tau g h f).symm
    _ = ∑ a, V g a i*(∑ k, (H a (g,0) k+
        GapTwoStarLocal.s h*H a (g,1) k)*Z tau (some (g,h)) k) := by
      dsimp only [f]
      simp_rw [coordinate,mul_sum,← sum_add_distrib,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro k hk
      ring
    _ = 0 := by simp_rw [hr]; simp

lemma normal_corner_form (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (g : G) :
    ∃ a : J → ℂ, ∀ i j k,
      corner (coordinate V H g i j) g k=
        (if j=0 then -GapTwoStarLocal.s i else 1)*a i*GapTwoStarLocal.n (tau g) k := by
  apply GapTwoStarLocal.local_normal
  · intro i k
    fin_cases k
    · exact normal_coordinate_left V tau H hn g i (.inl (g,0))
    · exact normal_coordinate_left V tau H hn g i (.inl (g,1))
    · exact normal_coordinate_left V tau H hn g i (.inr 0)
    · exact normal_coordinate_left V tau H hn g i (.inr 1)
  · exact normal_coordinate_self V tau H hn g
  · intro h i
    exact normal_coordinate_other V tau H hn g i h

lemma normal_hub_weight (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (g : G)
    (w : J → ℂ) (hw : ∀ a, (∑ i, V g a i*w i)=1) (j : Fin 2) :
    (∑ i, w i*coordinate V H g i j (.inr 0))=0 := by
  have he := hn.2.1 none (g,j)
  have hre (a : J) :
      (∑ k, H a (g,j) k*X V none a*Z tau none k)=H a (g,j) (.inr 0) := by
    simp only [X,mul_one]
    exact reduce_hub_z tau _
  simp_rw [hre] at he
  calc
    _ = ∑ a, H a (g,j) (.inr 0)*(∑ i, V g a i*w i) := by
      simp_rw [coordinate,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro i hi
      ring
    _ = 0 := by simp_rw [hw,mul_one]; exact he

lemma normal_common_parameter (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (g : G)
    (w : J → ℂ) (hw : ∀ a, (∑ i, V g a i*w i)=1) :
    ∃ a : J → ℂ,
      (∀ i j k, corner (coordinate V H g i j) g k=
        (if j=0 then -GapTwoStarLocal.s i else 1)*a i*GapTwoStarLocal.n (tau g) k) ∧
      ∀ i, w i*a i=GapTwoStarLocal.alpha i*(w 0*a 0) := by
  obtain ⟨a,ha⟩ := normal_corner_form V tau H hn g
  refine ⟨a,ha,?_⟩
  apply GapTwoStarLocal.hub_parameter
  · have he := normal_hub_weight V tau H hn g w hw 1
    have hc (i : J) : coordinate V H g i 1 (.inr 0)=a i := by
      have h := ha i 1 2
      simpa [corner,GapTwoStarLocal.n,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] using h
    simpa only [hc] using he
  · have he := normal_hub_weight V tau H hn g w hw 0
    have hc (i : J) : coordinate V H g i 0 (.inr 0)= -GapTwoStarLocal.s i*a i := by
      have h := ha i 0 2
      simpa [corner,GapTwoStarLocal.n,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] using h
    simp_rw [hc] at he
    calc
      _ = -(∑ i, w i*(-GapTwoStarLocal.s i*a i)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i hi
        ring
      _ = 0 := by rw [he,neg_zero]

end GapTwoStarCoordinates
namespace GapTwoStarCoordinates
open Finset Matrix
variable {G : Type*} [Fintype G] [DecidableEq G]

lemma coordinate_transition (V : G → Matrix J J ℂ)
    (H : J → Rows G → Cols G → ℂ) (g h : G) (A : Matrix J J ℂ)
    (hA : ∀ a j, (∑ i, V g a i*A j i)=V h a j)
    (j : J) (d : Fin 2) (k : Cols G) :
    (∑ i, A j i*coordinate V H g i d k)=∑ a, V h a j*H a (g,d) k := by
  simp_rw [coordinate,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  calc
    _ = (∑ i, V g a i*A j i)*H a (g,d) k := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [hA]

lemma right_transferred (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (g h : G) (A : Matrix J J ℂ)
    (hA : ∀ a j, (∑ i, V g a i*A j i)=V h a j) (j : J) (d : Fin 2) :
    (∑ i, A j i*(∑ k, coordinate V H g i d k*Z tau (some (h,j)) k))=0 := by
  calc
    _ = ∑ k, (∑ i, A j i*coordinate V H g i d k)*Z tau (some (h,j)) k := by
      simp_rw [mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro i hi
      ring
    _ = ∑ a, ∑ k, H a (g,d) k*V h a j*Z tau (some (h,j)) k := by
      simp_rw [coordinate_transition V H g h A hA,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro k hk
      ring
    _ = 0 := by simpa only [X] using hn.2.1 (some (h,j)) (g,d)

lemma scalar_row (row beta u v a : J → ℂ) (t delta : ℂ)
    (h : (∑ i, row i*beta i*(u i+t*v i+delta*t^2*a i))=0) :
    (∑ i, row i*beta i*u i)+t*(∑ i, row i*beta i*v i)=
      delta*(∑ i, -t^2*row i*beta i*a i) := by
  apply sub_eq_zero.mp
  calc
    _ = ∑ i, row i*beta i*(u i+t*v i+delta*t^2*a i) := by
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      ring
    _ = 0 := h

lemma normal_cross_equations (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (g h : G) (A : Matrix J J ℂ)
    (hA : ∀ a j, (∑ i, V g a i*A j i)=V h a j)
    (a : J → ℂ)
    (common : ∀ i, coordinate V H g i 1 (.inr 0)=a i ∧
      coordinate V H g i 1 (.inr 1)=tau g*a i) :
    (GapTwoCrossSystem.P A).mulVec
      (fun r => coordinate V H g r.2 1 (.inl (h,r.1)))=
      (tau g-tau h) • (GapTwoCrossSystem.B A).mulVec a := by
  let u := fun i => coordinate V H g i 1 (.inl (h,0))
  let v := fun i => coordinate V H g i 1 (.inl (h,1))
  let delta := tau g-tau h
  have left (i : J) (k : Cols G) :
      coordinate V H g i 0 k= -GapTwoStarLocal.s i*coordinate V H g i 1 k := by
    have he := normal_coordinate_left V tau H hn g i k
    linear_combination he
  have hs (i j : J) :
      (∑ k, coordinate V H g i 1 k*Z tau (some (h,j)) k)=
      u i+GapTwoStarLocal.t j*v i+delta*(GapTwoStarLocal.t j)^2*a i := by
    rw [reduce_z]
    simp [corner,GapTwoStarLocal.z,Fin.sum_univ_succ,
      (common i).1,(common i).2]
    dsimp only [u,v,delta]
    ring
  have hl (i j : J) :
      (∑ k, coordinate V H g i 0 k*Z tau (some (h,j)) k)=
      -GapTwoStarLocal.s i*(∑ k, coordinate V H g i 1 k*Z tau (some (h,j)) k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [left]
    ring
  have h0 (j : J) :
      (∑ i, A j i*(u i+GapTwoStarLocal.t j*v i+delta*(GapTwoStarLocal.t j)^2*a i))=0 := by
    have he := right_transferred V tau H hn g h A hA j 1
    simpa only [hs] using he
  have h1 (j : J) :
      (∑ i, A j i*GapTwoStarLocal.s i*
        (u i+GapTwoStarLocal.t j*v i+delta*(GapTwoStarLocal.t j)^2*a i))=0 := by
    have he := right_transferred V tau H hn g h A hA j 0
    simp_rw [hl,hs] at he
    calc
      _ = -(∑ i, A j i*(-GapTwoStarLocal.s i*
          (u i+GapTwoStarLocal.t j*v i+delta*(GapTwoStarLocal.t j)^2*a i))) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i hi
        ring
      _ = 0 := by rw [he,neg_zero]
  funext r
  rcases r with ⟨r,j⟩
  fin_cases r
  · change (GapTwoCrossSystem.P A).mulVec _ (0,j) = _
    rw [GapTwoCrossSystem.first_row]
    have he := scalar_row (A j) (fun _ => 1) u v a (GapTwoStarLocal.t j) delta
      (by simpa only [mul_one] using h0 j)
    simpa [u,v,delta,GapTwoCrossSystem.T,GapTwoCrossSystem.B,
      GapTwoCrossSystem.t,GapTwoStarLocal.t,Matrix.mulVec,dotProduct,
      Matrix.diagonal_mul,mul_assoc,mul_sum] using he
  · change (GapTwoCrossSystem.P A).mulVec _ (1,j) = _
    rw [GapTwoCrossSystem.second_row]
    have he := scalar_row (A j) GapTwoStarLocal.s u v a (GapTwoStarLocal.t j) delta (h1 j)
    simpa [u,v,delta,GapTwoCrossSystem.S,GapTwoCrossSystem.T,GapTwoCrossSystem.B,
      GapTwoCrossSystem.s,GapTwoStarLocal.s,GapTwoCrossSystem.t,GapTwoStarLocal.t,
      Matrix.mulVec,dotProduct,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_assoc,mul_sum] using he

end GapTwoStarCoordinates

namespace GapTwoStarFrame
open Matrix Finset
open GapTwoStarCoordinates
abbrev J := Fin 3
abbrev Six := Fin 2 × J
variable {G : Type*} [Fintype G] [DecidableEq G]

noncomputable def L (V : G → Matrix J J ℂ) (g : G) : Matrix J J ℂ := (V g)ᵀ⁻¹
noncomputable def weight (V : G → Matrix J J ℂ) (g : G) (i : J) : ℂ := ∑ a, L V g a i
noncomputable def shape (V : G → Matrix J J ℂ) (g : G) (i : J) : ℂ :=
  GapTwoStarLocal.alpha i / weight V g i
noncomputable def transition (V : G → Matrix J J ℂ) (g h : G) : Matrix J J ℂ :=
  (V h)ᵀ*L V g

structure Admissible (V : G → Matrix J J ℂ) : Prop where
  frame : ∀ g, (V g).det≠0
  weights : ∀ g i, weight V g i≠0
  cross : ∀ g h, g≠h → (GapTwoCrossSystem.P (transition V g h)).det≠0

lemma inverse_left (V : G → Matrix J J ℂ) (g : G) (hv : (V g).det≠0) :
    L V g*(V g)ᵀ=1 := by
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by simpa using hv))

lemma inverse_right (V : G → Matrix J J ℂ) (g : G) (hv : (V g).det≠0) :
    (V g)ᵀ*L V g=1 := by
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by simpa using hv))

lemma weight_equations (V : G → Matrix J J ℂ) (g : G) (hv : (V g).det≠0) (a : J) :
    (∑ i, V g a i*weight V g i)=1 := by
  unfold weight
  simp_rw [mul_sum]
  rw [sum_comm]
  have hr (b : J) : (∑ i, V g a i*L V g b i)=(1 : Matrix J J ℂ) b a := by
    have he := congrFun (congrFun (inverse_left V g hv) b) a
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,mul_comm] using he
  calc
    _ = ∑ b : J, (1 : Matrix J J ℂ) b a := by
      apply sum_congr rfl
      intro b hb
      exact hr b
    _ = 1 := by
      change (∑ b : J, if b=a then (1 : ℂ) else 0)=1
      simp

lemma transition_equations (V : G → Matrix J J ℂ) (g h : G)
    (hv : (V g).det≠0) (a j : J) :
    (∑ i, V g a i*transition V g h j i)=V h a j := by
  have he : transition V g h*(V g)ᵀ=(V h)ᵀ := by
    unfold transition
    rw [Matrix.mul_assoc,inverse_left V g hv,Matrix.mul_one]
  have e := congrFun (congrFun he j) a
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,mul_comm] using e

lemma recover (V : G → Matrix J J ℂ) (H : J → Rows G → Cols G → ℂ)
    (g : G) (hv : (V g).det≠0) (a : J) (j : Fin 2) (k : Cols G) :
    (∑ i, L V g a i*coordinate V H g i j k)=H a (g,j) k := by
  have he : (L V g).mulVec ((V g)ᵀ.mulVec (fun a => H a (g,j) k))=
      (fun a => H a (g,j) k) := by
    rw [Matrix.mulVec_mulVec,inverse_left V g hv,Matrix.one_mulVec]
  simpa only [coordinate,Matrix.mulVec,dotProduct,Matrix.transpose_apply] using congrFun he a

noncomputable def parameter (V : G → Matrix J J ℂ)
    (H : J → Rows G → Cols G → ℂ) (g : G) : ℂ :=
  weight V g 0*coordinate V H g 0 1 (.inr 0)

lemma normal_own (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (hv : Admissible V) (g : G) :
    (∀ i r, coordinate V H g i 1 (.inl (g,r))=0) ∧
    (∀ i, coordinate V H g i 1 (.inr 0)=shape V g i*parameter V H g ∧
      coordinate V H g i 1 (.inr 1)=tau g*(shape V g i*parameter V H g)) := by
  obtain ⟨a,ha,hw⟩ := normal_common_parameter V tau H hn g (weight V g)
    (weight_equations V g (hv.frame g))
  have h0 (i : J) : coordinate V H g i 1 (.inr 0)=a i := by
    have he := ha i 1 2
    simpa [corner,GapTwoStarLocal.n,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] using he
  have h1 (i : J) : coordinate V H g i 1 (.inr 1)=tau g*a i := by
    have he := ha i 1 3
    simpa [corner,GapTwoStarLocal.n,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.vecHead,Matrix.vecTail,mul_comm] using he
  have hpar (i : J) : a i=shape V g i*parameter V H g := by
    have he := hw i
    rw [← h0 0] at he
    apply mul_right_cancel₀ (hv.weights g i)
    dsimp [shape,parameter]
    field_simp [hv.weights g i]
    linear_combination he
  refine ⟨?_,?_⟩
  · intro i r
    fin_cases r
    · have he := ha i 1 0
      simpa [corner,GapTwoStarLocal.n] using he
    · have he := ha i 1 1
      simpa [corner,GapTwoStarLocal.n] using he
  · intro i
    exact ⟨(h0 i).trans (hpar i),(h1 i).trans (congrArg (tau g*·) (hpar i))⟩

lemma transfer_equation_of_det (A : Matrix J J ℂ)
    (ha : (GapTwoCrossSystem.P A).det≠0) :
    GapTwoCrossSystem.P A*GapTwoCrossSystem.transfer A=GapTwoCrossSystem.B A := by
  unfold GapTwoCrossSystem.transfer
  rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),Matrix.one_mul]

noncomputable def q (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (g : G) (i : J) : Cols G → ℂ
  | .inl (h,r) => if h=g then 0 else
      (tau g-tau h)*(GapTwoCrossSystem.transfer (transition V g h)).mulVec (shape V g) (r,i)
  | .inr r => (if r=0 then 1 else tau g)*shape V g i

lemma normal_cross (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (hv : Admissible V)
    (g h : G) (hne : g≠h) :
    (fun r : Six => coordinate V H g r.2 1 (.inl (h,r.1)))=
      (parameter V H g) • ((tau g-tau h) •
        (GapTwoCrossSystem.transfer (transition V g h)).mulVec (shape V g)) := by
  let A := transition V g h
  have hm := normal_cross_equations V tau H hn g h A
    (transition_equations V g h (hv.frame g))
    (fun i => shape V g i*parameter V H g) (normal_own V tau H hn hv g).2
  have hi : Function.Injective (GapTwoCrossSystem.P A).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hv.cross g h hne)))
  apply hi
  rw [hm,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
    transfer_equation_of_det A (hv.cross g h hne)]
  have he : (fun i => shape V g i*parameter V H g)=parameter V H g • shape V g := by
    funext i
    simp [mul_comm]
  rw [he,Matrix.mulVec_smul,smul_comm]

lemma normal_coordinate (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (hv : Admissible V)
    (g : G) (i : J) (j : Fin 2) (k : Cols G) :
    coordinate V H g i j k=
      (if j=0 then -GapTwoStarLocal.s i else 1)*q V tau g i k*parameter V H g := by
  have hone : coordinate V H g i 1 k=q V tau g i k*parameter V H g := by
    rcases k with ⟨h,r⟩ | r
    · by_cases hh : h=g
      · subst h
        simpa [q] using (normal_own V tau H hn hv g).1 i r
      · have he := congrFun (normal_cross V tau H hn hv g h (Ne.symm hh)) (r,i)
        simpa [q,hh,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using he
    · fin_cases r
      · simpa [q] using ((normal_own V tau H hn hv g).2 i).1
      · simpa [q,mul_assoc] using ((normal_own V tau H hn hv g).2 i).2
  fin_cases j
  · have he := normal_coordinate_left V tau H hn g i k
    simp only [Fin.zero_eta,Fin.isValue,ite_true]
    rw [hone] at he
    linear_combination he
  · simpa using hone

end GapTwoStarFrame

namespace GapTwoStarFrame
open Matrix Finset
open GapTwoStarCoordinates
variable {G : Type*} [Fintype G] [DecidableEq G]

noncomputable def reduced (V : G → Matrix J J ℂ) (tau : G → ℂ) : Matrix (J ⊕ Rows G) G ℂ
  | .inl a,g => ∑ i, L V g a i*(-GapTwoStarLocal.s i)*shape V g i
  | .inr (h,r),g => ∑ i, weight V g i*(-GapTwoStarLocal.s i)*q V tau g i (.inl (h,r))

lemma weighted_recover (V : G → Matrix J J ℂ) (H : J → Rows G → Cols G → ℂ)
    (g : G) (hv : (V g).det≠0) (j : Fin 2) (k : Cols G) :
    (∑ a, H a (g,j) k)=∑ i, weight V g i*coordinate V H g i j k := by
  simp_rw [weight,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  exact (recover V H g hv a j k).symm

lemma normal_reduced_zero (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (H : J → Rows G → Cols G → ℂ)
    (hn : U1Tangent.Normal (X V) Y (Z tau) H) (hv : Admissible V) :
    (reduced V tau).mulVec (parameter V H)=0 := by
  funext row
  rcases row with a | ⟨h,r⟩
  · have hzero : (∑ g, H a (g,0) (.inr 0))=0 := by
      have he := hn.1 none a
      simp_rw [reduce_hub_z] at he
      simpa only [reduce_hub_y] using he
    have hg (g : G) : H a (g,0) (.inr 0)=
        reduced V tau (.inl a) g*parameter V H g := by
      rw [← recover V H g (hv.frame g) a 0 (.inr 0)]
      simp_rw [normal_coordinate V tau H hn hv]
      simp [q,reduced,sum_mul,mul_assoc]
    change (∑ g, reduced V tau (.inl a) g*parameter V H g)=0
    simpa only [hg] using hzero
  · have hzero : (∑ g, ∑ a, H a (g,0) (.inl (h,r)))=0 := by
      have he := hn.2.2 none (.inl (h,r))
      have hr (a : J) :
          (∑ b, H a b (.inl (h,r))*X V none a*Y none b)=
          ∑ g, H a (g,0) (.inl (h,r)) := by
        simp only [X,mul_one]
        exact reduce_hub_y _
      simp_rw [hr] at he
      rwa [sum_comm] at he
    have hg (g : G) : (∑ a, H a (g,0) (.inl (h,r)))=
        reduced V tau (.inr (h,r)) g*parameter V H g := by
      rw [weighted_recover V H g (hv.frame g)]
      simp_rw [normal_coordinate V tau H hn hv]
      simp [reduced,sum_mul,mul_assoc]
    change (∑ g, reduced V tau (.inr (h,r)) g*parameter V H g)=0
    simpa only [hg] using hzero

theorem spanning_of_reduced (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (hv : Admissible V) (hf : Function.Injective (reduced V tau).mulVec) :
    U1Tangent.Spans (X V) Y (Z tau) := by
  apply (U1Tangent.spans_iff_normals (X V) Y (Z tau)).mpr
  intro H hn
  have hp : parameter V H=0 := by
    apply hf
    rw [normal_reduced_zero V tau H hn hv,Matrix.mulVec_zero]
  funext a b k
  rcases b with ⟨g,j⟩
  rw [← recover V H g (hv.frame g) a j k]
  simp_rw [normal_coordinate V tau H hn hv]
  simp [hp]

end GapTwoStarFrame
namespace GapTwoCrossContinuity
open Matrix Filter Topology
open GapTwoCrossSystem

lemma inv_continuous {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℂ → Matrix I I ℂ) (hM : ContinuousAt M 0) (h0 : (M 0).det≠0) :
    ContinuousAt (fun z => (M z)⁻¹) 0 := by
  apply (continuousAt_matrix_inv (M 0) ?_).comp hM
  simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ h0)

lemma P_continuous : Continuous (P : Matrix J J ℂ → Matrix Six Six ℂ) := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro c
  have he : Continuous (fun A : Matrix J J ℂ => A r.2 c.2) :=
    (continuous_apply c.2).comp (continuous_apply r.2)
  change Continuous (fun A : Matrix J J ℂ => A r.2 c.2 *
    (if r.1=0 then (1 : ℂ) else s c.2) * (if c.1=0 then (1 : ℂ) else t r.2))
  exact (he.mul_const _).mul_const _

lemma B_continuous : Continuous (B : Matrix J J ℂ → Matrix Six J ℂ) := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro j
  have he : Continuous (fun A : Matrix J J ℂ => A r.2 j) :=
    (continuous_apply j).comp (continuous_apply r.2)
  change Continuous (fun A : Matrix J J ℂ => -(t r.2)^2*A r.2 j*
    (if r.1=0 then (1 : ℂ) else s j))
  exact (continuous_const.mul he).mul_const _

set_option maxHeartbeats 1000000 in
lemma transfer_continuous (A : ℂ → Matrix J J ℂ) (hA : ContinuousAt A 0)
    (h0 : (P (A 0)).det≠0) : ContinuousAt (fun z => transfer (A z)) 0 := by
  have hpi := inv_continuous (fun z => P (A z)) (P_continuous.continuousAt.comp hA) h0
  have hbi := B_continuous.continuousAt.comp hA
  have hmul : Continuous (fun p : Matrix Six Six ℂ × Matrix Six J ℂ => p.1*p.2) :=
    continuous_fst.matrix_mul continuous_snd
  change ContinuousAt (fun z => (P (A z))⁻¹*B (A z)) 0
  exact hmul.continuousAt.comp (hpi.prodMk hbi)

lemma P_smul (c : ℂ) (A : Matrix J J ℂ) : P (c • A)=c • P A := by
  ext r j
  simp only [P,Matrix.smul_apply,smul_eq_mul]
  ring

lemma B_smul (c : ℂ) (A : Matrix J J ℂ) : B (c • A)=c • B A := by
  ext r j
  simp only [B,Matrix.smul_apply,smul_eq_mul]
  ring

lemma transfer_scale (c : ℂ) (hc : c≠0) (A : Matrix J J ℂ)
    (ha : (P A).det≠0) : transfer (c • A)=transfer A := by
  have hp : (P (c • A)).det≠0 := by
    rw [P_smul,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) ha
  have hinj : Function.Injective (P (c • A)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp))
  have he (M : Matrix J J ℂ) (hm : (P M).det≠0) : P M*transfer M=B M := by
    unfold transfer
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),Matrix.one_mul]
  have hz : P (c • A)*transfer (c • A)=P (c • A)*transfer A := by
    rw [he (c • A) hp,P_smul,Matrix.smul_mul,he A ha,B_smul]
  apply Matrix.ext
  intro r j
  have hh : (fun i => transfer (c • A) i j)=(fun i => transfer A i j) := by
    apply hinj
    funext i
    change (∑ k, P (c • A) i k * transfer (c • A) k j)=
      ∑ k, P (c • A) i k * transfer A k j
    exact congrFun (congrFun hz i) j
  exact congrFun hh r

end GapTwoCrossContinuity

namespace GapTwoStarContinuity
open Matrix Filter Topology
open GapTwoStarFrame GapTwoStarCoordinates
abbrev J := Fin 3
abbrev Six := Fin 2 × J
variable {G : Type*} [Fintype G] [DecidableEq G]

lemma at_elem {I K : Type*} (M : ℂ → Matrix I K ℂ)
    (hM : ContinuousAt M 0) (i : I) (j : K) :
    ContinuousAt (fun z => M z i j) 0 :=
  (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hM)

lemma at_sum {I : Type*} [Fintype I] (f : ℂ → I → ℂ)
    (hf : ∀ i, ContinuousAt (fun z => f z i) 0) :
    ContinuousAt (fun z => ∑ i, f z i) 0 :=
  tendsto_finsetSum Finset.univ (fun i hi => hf i)

lemma at_mul {I K N : Type*} [Fintype K] (A : ℂ → Matrix I K ℂ) (B : ℂ → Matrix K N ℂ)
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0) :
    ContinuousAt (fun z => A z*B z) 0 := by
  have hm : Continuous (fun p : Matrix I K ℂ × Matrix K N ℂ => p.1*p.2) :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hA.prodMk hB)

lemma at_transpose {I K : Type*} (A : ℂ → Matrix I K ℂ) (hA : ContinuousAt A 0) :
    ContinuousAt (fun z => (A z)ᵀ) 0 :=
  continuous_id.matrix_transpose.continuousAt.comp hA

lemma frame_L (V : ℂ → G → Matrix J J ℂ)
    (hV : ∀ g, ContinuousAt (fun z => V z g) 0) (hv : ∀ g, (V 0 g).det≠0) (g : G) :
    ContinuousAt (fun z => L (V z) g) 0 := by
  exact GapTwoCrossContinuity.inv_continuous _ (at_transpose _ (hV g))
    (by simpa only [Matrix.det_transpose] using hv g)

lemma frame_weight (V : ℂ → G → Matrix J J ℂ)
    (hV : ∀ g, ContinuousAt (fun z => V z g) 0) (hv : ∀ g, (V 0 g).det≠0)
    (g : G) (i : J) : ContinuousAt (fun z => weight (V z) g i) 0 := by
  apply at_sum
  intro a
  exact at_elem _ (frame_L V hV hv g) a i

lemma frame_shape (V : ℂ → G → Matrix J J ℂ)
    (hV : ∀ g, ContinuousAt (fun z => V z g) 0) (hv : Admissible (V 0))
    (g : G) (i : J) : ContinuousAt (fun z => shape (V z) g i) 0 := by
  exact continuousAt_const.div (frame_weight V hV hv.frame g i) (hv.weights g i)

lemma frame_transition (V : ℂ → G → Matrix J J ℂ)
    (hV : ∀ g, ContinuousAt (fun z => V z g) 0) (hv : ∀ g, (V 0 g).det≠0)
    (g h : G) : ContinuousAt (fun z => transition (V z) g h) 0 := by
  exact at_mul _ _ (at_transpose _ (hV h)) (frame_L V hV hv g)

lemma frame_q (V : ℂ → G → Matrix J J ℂ) (tau : ℂ → G → ℂ)
    (hV : ∀ g, ContinuousAt (fun z => V z g) 0)
    (ht : ∀ g, ContinuousAt (fun z => tau z g) 0) (hv : Admissible (V 0))
    (g : G) (i : J) (k : Cols G) : ContinuousAt (fun z => q (V z) (tau z) g i k) 0 := by
  rcases k with ⟨h,r⟩ | r
  · by_cases hh : h=g
    · simp only [q,hh,ite_true]
      exact continuousAt_const
    · simp only [q,hh,ite_false]
      apply (ht g |>.sub (ht h)).mul
      have htr := GapTwoCrossContinuity.transfer_continuous
        (fun z => transition (V z) g h) (frame_transition V hV hv.frame g h)
        (hv.cross g h (Ne.symm hh))
      change ContinuousAt (fun z => ∑ j, GapTwoCrossSystem.transfer
        (transition (V z) g h) (r,i) j*shape (V z) g j) 0
      apply at_sum
      intro j
      exact (at_elem _ htr (r,i) j).mul (frame_shape V hV hv g j)
  · fin_cases r
    · change ContinuousAt (fun z => (1 : ℂ)*shape (V z) g i) 0
      simpa only [one_mul] using frame_shape V hV hv g i
    · change ContinuousAt (fun z => tau z g*shape (V z) g i) 0
      exact (ht g).mul (frame_shape V hV hv g i)

lemma frame_reduced (V : ℂ → G → Matrix J J ℂ) (tau : ℂ → G → ℂ)
    (hV : ∀ g, ContinuousAt (fun z => V z g) 0)
    (ht : ∀ g, ContinuousAt (fun z => tau z g) 0) (hv : Admissible (V 0)) :
    ContinuousAt (fun z => reduced (V z) (tau z)) 0 := by
  apply continuousAt_pi.mpr
  intro row
  apply continuousAt_pi.mpr
  intro g
  rcases row with a | ⟨h,r⟩
  · apply at_sum
    intro i
    exact ((at_elem _ (frame_L V hV hv.frame g) a i).mul continuousAt_const).mul
      (frame_shape V hV hv g i)
  · apply at_sum
    intro i
    exact ((frame_weight V hV hv.frame g i).mul continuousAt_const).mul
      (frame_q V tau hV ht hv g i (.inl (h,r)))

set_option maxRecDepth 10000 in
lemma eventually_admissible (V : ℂ → G → Matrix J J ℂ)
    (hV : ∀ g, ContinuousAt (fun z => V z g) 0) (hv : Admissible (V 0)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), Admissible (V z) := by
  have hf : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ g, (V z g).det≠0 := by
    apply Filter.eventually_all.mpr
    intro g
    exact (continuous_id.matrix_det.continuousAt.comp (hV g)).eventually
      (eventually_ne_nhds (hv.frame g))
  have hw : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ g i, weight (V z) g i≠0 := by
    apply Filter.eventually_all.mpr
    intro g
    apply Filter.eventually_all.mpr
    intro i
    exact (frame_weight V hV hv.frame g i).eventually (eventually_ne_nhds (hv.weights g i))
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ g h, g≠h →
      (GapTwoCrossSystem.P (transition (V z) g h)).det≠0 := by
    apply Filter.eventually_all.mpr
    intro g
    apply Filter.eventually_all.mpr
    intro h
    by_cases hne : g=h
    · exact Filter.Eventually.of_forall (fun z hgh => (hgh hne).elim)
    · have hP := GapTwoCrossContinuity.P_continuous
      have hd := continuous_id.matrix_det.continuousAt.comp
        (hP.continuousAt.comp (frame_transition V hV hv.frame g h))
      have hn := hd.eventually (eventually_ne_nhds (hv.cross g h hne))
      filter_upwards [hn] with z hz hgh
      exact hz
  filter_upwards [hf,hw,hc] with z hz hwz hcz
  exact ⟨hz,hwz,hcz⟩

end GapTwoStarContinuity
namespace GapTwoStarPair
open Matrix
abbrev J := Fin 3
abbrev Six := Fin 2 × J

def sval : J → ℂ := ![0,1,2]
def tval : J → ℂ := ![3,4,6]
def alpha : J → ℂ := ![1,-2,1]
def hub : J → ℂ := ![0,-1,-2]

def P (A : Matrix J J ℂ) : Matrix Six Six ℂ := fun r c =>
  A r.2 c.2 * (if r.1=0 then 1 else sval c.2) *
    (if c.1=0 then 1 else tval r.2)

def B (A : Matrix J J ℂ) : Matrix Six J ℂ := fun r j =>
  -(tval r.2)^2 * A r.2 j * (if r.1=0 then 1 else sval j)

def Q (A : Matrix J J ℂ) : Matrix J J ℂ :=
  diagonal sval * A.adjugate * diagonal tval * A -
    A.adjugate * diagonal tval * A * diagonal sval

def forwardA (z : ℂ) : Matrix J J ℂ :=
  !![((1)), ((-1)*z), ((-2)*z);
    ((1)*z), ((1)), ((-3)*z);
    ((2)*z), ((3)*z), ((1))]

def forwardD (z : ℂ) : ℂ := ((98) + (72)*z^2)

def forwardN (z : ℂ) : Matrix Six J ℂ := fun r j =>
  (![
    ![![((-72) + (1704)*z + (1728)*z^3), ((-54) + (72)*z + (216)*z^2), ((-216) + (144)*z + (-432)*z^2)],
      ![((192) + (144)*z + (864)*z^2), ((144) + (2148)*z + (1296)*z^3), ((576) + (-432)*z + (288)*z^2)],
      ![((-24) + (-144)*z + (-432)*z^2), ((-18) + (-216)*z + (72)*z^2), ((-72) + (1440)*z + (864)*z^3)]],
    ![![((24) + (-854)*z + (-720)*z^3), ((18) + (-18)*z + (-36)*z^2), ((72) + (-24)*z + (108)*z^2)],
      ![((-48) + (-48)*z + (-144)*z^2), ((-36) + (-938)*z + (-648)*z^3), ((-144) + (72)*z + (-96)*z^2)],
      ![((4) + (48)*z + (108)*z^2), ((3) + (54)*z + (-24)*z^2), ((12) + (-756)*z + (-504)*z^3)]]] : Fin 2 → J → J → ℂ) r.1 r.2 j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem forward_identity (z : ℂ) :
    P (forwardA z) * forwardN z = (z * forwardD z) • B (forwardA z) := by
  ext r j
  rcases r with ⟨r,i⟩
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [P,B,forwardA,forwardN,forwardD,sval,tval,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem forward_detA (z : ℂ) : (forwardA z).det=((1) + (14)*z^2) := by
  simp [forwardA,Matrix.det_fin_three]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem forward_detQ (z : ℂ) : (Q (forwardA z)).det=
    z^4*((-588) + (-8664)*z^2 + (-6048)*z^4) := by
  simp [Q,forwardA,sval,tval,Matrix.adjugate_fin_three,Matrix.det_fin_three,
    Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
  ring

def reverseA (z : ℂ) : Matrix J J ℂ :=
  !![((1) + (9)*z^2), ((1)*z + (-6)*z^2), ((2)*z + (3)*z^2);
    ((-1)*z + (-6)*z^2), ((1) + (4)*z^2), ((3)*z + (-2)*z^2);
    ((-2)*z + (3)*z^2), ((-3)*z + (-2)*z^2), ((1) + (1)*z^2)]

def reverseD (z : ℂ) : ℂ := ((98) + (1444)*z^2 + (1008)*z^4)

def reverseN (z : ℂ) : Matrix Six J ℂ := fun r j =>
  (![
    ![![((-72) + (1236)*z + (-1008)*z^2 + (23028)*z^3 + (-3528)*z^4 + (9936)*z^5 + (-2592)*z^6), ((-54) + (252)*z + (84)*z^2 + (1728)*z^3 + (1632)*z^4 + (2880)*z^5 + (1728)*z^6), ((-216) + (-468)*z + (624)*z^2 + (540)*z^3 + (-24)*z^4 + (1008)*z^5 + (-864)*z^6)],
      ![((192) + (1008)*z + (744)*z^2 + (8208)*z^3 + (-9720)*z^4 + (-7776)*z^5 + (-7776)*z^6), ((144) + (1380)*z + (2016)*z^2 + (25320)*z^3 + (7056)*z^4 + (21600)*z^5 + (5184)*z^6), ((576) + (48)*z + (2232)*z^2 + (2640)*z^3 + (-936)*z^4 + (2592)*z^5 + (-2592)*z^6)],
      ![((-24) + (180)*z + (1392)*z^2 + (-540)*z^3 + (13608)*z^4 + (-19440)*z^5 + (-7776)*z^6), ((-18) + (204)*z + (-900)*z^2 + (2112)*z^3 + (-2016)*z^4 + (5184)*z^5 + (5184)*z^6), ((-72) + (2676)*z + (-1008)*z^2 + (29628)*z^3 + (-3528)*z^4 + (22896)*z^5 + (-2592)*z^6)]],
    ![![((24) + (-714)*z + (336)*z^2 + (-11702)*z^3 + (1176)*z^4 + (-6984)*z^5 + (864)*z^6), ((18) + (-90)*z + (-5)*z^2 + (-528)*z^3 + (-416)*z^4 + (-672)*z^5 + (-432)*z^6), ((72) + (132)*z + (-84)*z^2 + (-60)*z^3 + (-12)*z^4 + (-192)*z^5 + (144)*z^6)],
      ![((-48) + (-240)*z + (-140)*z^2 + (-2088)*z^3 + (2916)*z^4 + (648)*z^5 + (2592)*z^6), ((-36) + (-728)*z + (-504)*z^2 + (-12434)*z^3 + (-1764)*z^4 + (-9288)*z^5 + (-1296)*z^6), ((-144) + (24)*z + (-312)*z^2 + (-480)*z^3 + (264)*z^4 + (-504)*z^5 + (432)*z^6)],
      ![((4) + (-54)*z + (-356)*z^2 + (18)*z^3 + (-3240)*z^4 + (4536)*z^5 + (2592)*z^6), ((3) + (-52)*z + (273)*z^2 + (-496)*z^3 + (720)*z^4 + (-1152)*z^5 + (-1296)*z^6), ((12) + (-1106)*z + (168)*z^2 + (-13408)*z^3 + (588)*z^4 + (-9936)*z^5 + (432)*z^6)]]] : Fin 2 → J → J → ℂ) r.1 r.2 j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem reverse_identity (z : ℂ) :
    P (reverseA z) * reverseN z = (z * reverseD z) • B (reverseA z) := by
  ext r j
  rcases r with ⟨r,i⟩
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [P,B,reverseA,reverseN,reverseD,sval,tval,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem reverse_detA (z : ℂ) : (reverseA z).det=((1) + (28)*z^2 + (196)*z^4) := by
  simp [reverseA,Matrix.det_fin_three]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem reverse_detQ (z : ℂ) : (Q (reverseA z)).det=
    z^4*((588) + (33360)*z^2 + (715680)*z^4 + (6961920)*z^6 + (27330240)*z^8 + (16595712)*z^10) := by
  simp [Q,reverseA,sval,tval,Matrix.adjugate_fin_three,Matrix.det_fin_three,
    Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three]
  ring

theorem reverse_adjugate (z : ℂ) : reverseA z=(forwardA z).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reverseA,forwardA,Matrix.adjugate_fin_three] <;> ring

def Nzero : Matrix Six J ℂ := fun r j =>
  (![!![-72,-54,-216;192,144,576;-24,-18,-72],
     !![24,18,72;-48,-36,-144;4,3,12]] : Fin 2 → Matrix J J ℂ) r.1 r.2 j

theorem forward_zero : forwardN 0=Nzero := by
  ext r j
  rcases r with ⟨r,i⟩
  fin_cases r <;> fin_cases i <;> fin_cases j <;> norm_num [forwardN,Nzero]

theorem reverse_zero : reverseN 0=Nzero := by
  ext r j
  rcases r with ⟨r,i⟩
  fin_cases r <;> fin_cases i <;> fin_cases j <;> norm_num [reverseN,Nzero]

theorem denominator_zero : forwardD 0=98 ∧ reverseD 0=98 := by
  norm_num [forwardD,reverseD]

theorem nonzero_hub_residue :
    (∑ i : J, hub i * ∑ j : J, Nzero (1,i) j / 98 * alpha j)=(50/49 : ℂ) := by
  norm_num [hub,alpha,Nzero,Fin.sum_univ_three,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]


end GapTwoStarPair
namespace GapTwoPairRegularity
open Matrix Filter Topology Finset
open GapTwoStarPair

noncomputable def forwardE (z : ℂ) : Matrix Six J ℂ := (forwardD z)⁻¹ • forwardN z
noncomputable def reverseE (z : ℂ) : Matrix Six J ℂ := (reverseD z)⁻¹ • reverseN z

lemma certificate_transfer (A : Matrix J J ℂ) (N : Matrix Six J ℂ) (D z : ℂ)
    (ha : (GapTwoCrossSystem.P A).det≠0) (hd : D≠0)
    (h : GapTwoCrossSystem.P A*N=(z*D) • GapTwoCrossSystem.B A) :
    D⁻¹ • N=z • GapTwoCrossSystem.transfer A := by
  have ht : GapTwoCrossSystem.P A*GapTwoCrossSystem.transfer A=GapTwoCrossSystem.B A := by
    unfold GapTwoCrossSystem.transfer
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),Matrix.one_mul]
  have he : GapTwoCrossSystem.P A*(D⁻¹ • N)=
      GapTwoCrossSystem.P A*(z • GapTwoCrossSystem.transfer A) := by
    rw [Matrix.mul_smul,Matrix.mul_smul,h,ht,smul_smul]
    congr 1
    field_simp
  have hh := congrArg (fun M : Matrix Six J ℂ => (GapTwoCrossSystem.P A)⁻¹*M) he
  simpa only [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),
    Matrix.one_mul] using hh

lemma forwardE_eq (z : ℂ) (ha : (GapTwoCrossSystem.P (forwardA z)).det≠0)
    (hd : forwardD z≠0) : forwardE z=z • GapTwoCrossSystem.transfer (forwardA z) := by
  exact certificate_transfer (forwardA z) (forwardN z) (forwardD z) z ha hd (forward_identity z)

lemma reverseE_eq (z : ℂ) (ha : (GapTwoCrossSystem.P (reverseA z)).det≠0)
    (hd : reverseD z≠0) : reverseE z=z • GapTwoCrossSystem.transfer (reverseA z) := by
  exact certificate_transfer (reverseA z) (reverseN z) (reverseD z) z ha hd (reverse_identity z)

lemma forwardA_zero : forwardA 0=(1 : Matrix J J ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [forwardA,Matrix.one_apply]

lemma reverseA_zero : reverseA 0=(1 : Matrix J J ℂ) := by
  rw [reverse_adjugate,forwardA_zero,Matrix.adjugate_one]

lemma forwardE_continuous : ContinuousAt forwardE 0 := by
  have hd : ContinuousAt (fun z : ℂ => (forwardD z)⁻¹) 0 := by
    apply ContinuousAt.inv₀
    · unfold forwardD
      fun_prop
    · norm_num [forwardD]
  apply continuousAt_pi.mpr
  intro r
  apply continuousAt_pi.mpr
  intro j
  apply hd.mul
  rcases r with ⟨r,i⟩
  fin_cases r <;> fin_cases i <;> fin_cases j <;> simp only [forwardN,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> fun_prop

lemma reverseE_continuous : ContinuousAt reverseE 0 := by
  have hd : ContinuousAt (fun z : ℂ => (reverseD z)⁻¹) 0 := by
    apply ContinuousAt.inv₀
    · unfold reverseD
      fun_prop
    · norm_num [reverseD]
  apply continuousAt_pi.mpr
  intro r
  apply continuousAt_pi.mpr
  intro j
  apply hd.mul
  rcases r with ⟨r,i⟩
  fin_cases r <;> fin_cases i <;> fin_cases j <;> simp only [reverseN,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> fun_prop

lemma residue :
    (∑ i : J, hub i*(forwardE 0).mulVec alpha (1,i))=50/49 ∧
    (∑ i : J, hub i*(reverseE 0).mulVec alpha (1,i))=50/49 := by
  constructor
  · norm_num [forwardE,forwardD,forwardN,Matrix.mulVec,dotProduct,hub,alpha,
      Fin.sum_univ_three,Matrix.smul_apply,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · norm_num [reverseE,reverseD,reverseN,Matrix.mulVec,dotProduct,hub,alpha,
      Fin.sum_univ_three,Matrix.smul_apply,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

lemma good_endpoint :
    (GapTwoCrossSystem.P (forwardA 1)).det≠0 ∧
    (GapTwoCrossSystem.P ((forwardA 1).adjugate)).det≠0 := by
  constructor
  · apply GapTwoCrossSystem.det_ne_zero
    · rw [forward_detA]
      norm_num
    · change (Q (forwardA 1)).det≠0
      rw [forward_detQ]
      norm_num
  · rw [← reverse_adjugate]
    apply GapTwoCrossSystem.det_ne_zero
    · rw [reverse_detA]
      norm_num
    · change (Q (reverseA 1)).det≠0
      rw [reverse_detQ]
      norm_num

end GapTwoPairRegularity
namespace GapTwoBlockInjection
open Matrix Finset
variable {G S R : Type*} [Fintype G] [Fintype S] [Fintype R]

lemma injective_of_limit_blocks (M : Matrix S G ℂ) (T : Matrix R (G ⊕ Fin 2) ℂ)
    (e : S → R) (r0 r1 : R) (a b : ℂ)
    (hm : Function.Injective M.mulVec)
    (hold : ∀ s g, T (e s) (.inl g)=M s g)
    (hzero : ∀ s j, T (e s) (.inr j)=0)
    (h00 : T r0 (.inr 0)=0) (h01 : T r0 (.inr 1)=a)
    (h10 : T r1 (.inr 0)=b) (h11 : T r1 (.inr 1)=0)
    (ha : a≠0) (hb : b≠0) : Function.Injective T.mulVec := by
  classical
  have kernel (x : G ⊕ Fin 2 → ℂ) (hx : T.mulVec x=0) : x=0 := by
    have hxo : (fun g => x (.inl g))=0 := by
      apply hm
      rw [Matrix.mulVec_zero]
      funext s
      have he := congrFun hx (e s)
      simpa only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,hold,hzero,
        zero_mul,sum_const_zero,add_zero,Pi.zero_apply] using he
    have hxi (g : G) : x (.inl g)=0 := congrFun hxo g
    have h1 : x (.inr 1)=0 := by
      have he := congrFun hx r0
      have he' : a*x (.inr 1)=0 := by
        simpa [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,hxi,Fin.sum_univ_two,
          h00,h01] using he
      exact (mul_eq_zero.mp he').resolve_left ha
    have h0 : x (.inr 0)=0 := by
      have he := congrFun hx r1
      have he' : b*x (.inr 0)=0 := by
        simpa [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,hxi,Fin.sum_univ_two,
          h10,h11] using he
      exact (mul_eq_zero.mp he').resolve_left hb
    funext i
    rcases i with g | j
    · exact hxi g
    · fin_cases j
      · exact h0
      · exact h1
  intro x y hxy
  apply sub_eq_zero.mp
  apply kernel
  rw [Matrix.mulVec_sub,hxy,sub_self]

end GapTwoBlockInjection
namespace GapTwoStarBase
open Matrix Finset
open GapTwoStarFrame GapTwoStarCoordinates
abbrev J := Fin 3

lemma identity_L {G : Type*} (g : G) : L (fun _ : G => (1 : Matrix J J ℂ)) g=1 := by
  simp [L]

lemma identity_weight {G : Type*} [Fintype G] (g : G) (i : J) :
    weight (fun _ : G => (1 : Matrix J J ℂ)) g i=1 := by
  unfold weight
  simp only [identity_L]
  change (∑ a : J, if a=i then (1 : ℂ) else 0)=1
  simp

lemma identity_shape {G : Type*} [Fintype G] (g : G) (i : J) :
    shape (fun _ : G => (1 : Matrix J J ℂ)) g i=GapTwoStarLocal.alpha i := by
  simp only [shape,identity_weight,div_one]

lemma empty_good : ∃ (V : Empty → Matrix J J ℂ) (tau : Empty → ℂ),
    Admissible V ∧ Function.Injective (reduced V tau).mulVec := by
  refine ⟨fun e => Empty.elim e,fun e => Empty.elim e,?_,?_⟩
  · constructor <;> intro g <;> exact Empty.elim g
  · intro x y h
    funext e
    exact Empty.elim e

lemma singleton_good : ∃ (V : Unit → Matrix J J ℂ) (tau : Unit → ℂ),
    Admissible V ∧ Function.Injective (reduced V tau).mulVec := by
  let V : Unit → Matrix J J ℂ := fun _ => 1
  let tau : Unit → ℂ := fun _ => 0
  refine ⟨V,tau,?_,?_⟩
  · constructor
    · intro g
      simp [V]
    · intro g i
      rw [show V=(fun _ : Unit => (1 : Matrix J J ℂ)) from rfl,identity_weight]
      exact one_ne_zero
    · intro g h hne
      exact (hne (Subsingleton.elim _ _)).elim
  · intro x y hxy
    have he := congrFun hxy (.inl 1)
    have hm (v : Unit → ℂ) : (reduced V tau).mulVec v (.inl 1)=2*v () := by
      simp [reduced,Matrix.mulVec,dotProduct,V,identity_L,identity_shape,
        GapTwoStarLocal.s,GapTwoStarLocal.alpha,Fin.sum_univ_three,Matrix.one_apply]
    rw [hm,hm] at he
    have hv : x ()=y () := mul_left_cancel₀ (by norm_num : (2 : ℂ)≠0) he
    funext g
    exact hv

end GapTwoStarBase

namespace GapTwoGluing
open Matrix Finset Filter Topology
open GapTwoStarFrame GapTwoStarCoordinates
abbrev J := Fin 3
abbrev Six := Fin 2 × J
variable {G : Type*} [Fintype G] [DecidableEq G]

noncomputable def newV (V : G → Matrix J J ℂ) (z : ℂ) : G ⊕ Fin 2 → Matrix J J ℂ
  | .inl g => V g
  | .inr j => if j=0 then 1 else (GapTwoStarPair.forwardA z)ᵀ

def newTau (tau : G → ℂ) : G ⊕ Fin 2 → ℂ
  | .inl g => tau g
  | .inr j => if j=0 then 0 else 1

def scale (z : ℂ) : G ⊕ Fin 2 → ℂ
  | .inl _ => 1
  | .inr _ => z

noncomputable def regTransfer (V : G → Matrix J J ℂ) (z : ℂ)
    (g h : G ⊕ Fin 2) : Matrix Six J ℂ :=
  if g=.inr 0 ∧ h=.inr 1 then GapTwoPairRegularity.forwardE z else
  if g=.inr 1 ∧ h=.inr 0 then GapTwoPairRegularity.reverseE z else
    scale z g • GapTwoCrossSystem.transfer (transition (newV V z) g h)

noncomputable def regMap (V : G → Matrix J J ℂ) (tau : G → ℂ) (z : ℂ) :
    Matrix (J ⊕ Rows (G ⊕ Fin 2)) (G ⊕ Fin 2) ℂ
  | .inl a,g => scale z g * ∑ i, L (newV V z) g a i*(-GapTwoStarLocal.s i)*shape (newV V z) g i
  | .inr (h,r),g => if h=g then 0 else
      (newTau tau g-newTau tau h)*∑ i, weight (newV V z) g i*(-GapTwoStarLocal.s i)*
        (regTransfer V z g h).mulVec (shape (newV V z) g) (r,i)

lemma reduced_block (V : G → Matrix J J ℂ) (tau : G → ℂ) (h g : G) (r : Fin 2) :
    reduced V tau (.inr (h,r)) g=if h=g then 0 else
      (tau g-tau h)*∑ i, weight V g i*(-GapTwoStarLocal.s i)*
        (GapTwoCrossSystem.transfer (transition V g h)).mulVec (shape V g) (r,i) := by
  by_cases hh : h=g
  · simp [reduced,q,hh]
  · simp only [reduced,q,hh,ite_false,mul_sum]
    apply sum_congr rfl
    intro i hi
    ring

lemma newV_old (V : G → Matrix J J ℂ) (z : ℂ) (g : G) : newV V z (.inl g)=V g := rfl
lemma newV_zero (V : G → Matrix J J ℂ) (z : ℂ) : newV V z (.inr 0)=1 := by simp [newV]
lemma newV_one (V : G → Matrix J J ℂ) (z : ℂ) :
    newV V z (.inr 1)=(GapTwoStarPair.forwardA z)ᵀ := by simp [newV]
lemma newV_origin (V : G → Matrix J J ℂ) (j : Fin 2) : newV V 0 (.inr j)=1 := by
  simp [newV,GapTwoPairRegularity.forwardA_zero]

lemma new_L_origin (V : G → Matrix J J ℂ) (j : Fin 2) : L (newV V 0) (.inr j)=1 := by
  simp only [L,newV_origin,Matrix.transpose_one,inv_one]

lemma new_weight_origin (V : G → Matrix J J ℂ) (j : Fin 2) (i : J) :
    weight (newV V 0) (.inr j) i=1 := by
  unfold weight
  simp only [new_L_origin]
  change (∑ a : J, if a=i then (1 : ℂ) else 0)=1
  simp

lemma new_shape_origin (V : G → Matrix J J ℂ) (j : Fin 2) (i : J) :
    shape (newV V 0) (.inr j) i=GapTwoStarLocal.alpha i := by
  simp only [shape,new_weight_origin,div_one]

lemma old_L (V : G → Matrix J J ℂ) (z : ℂ) (g : G) : L (newV V z) (.inl g)=L V g := rfl
lemma old_weight (V : G → Matrix J J ℂ) (z : ℂ) (g : G) (i : J) :
    weight (newV V z) (.inl g) i=weight V g i := rfl
lemma old_shape (V : G → Matrix J J ℂ) (z : ℂ) (g : G) (i : J) :
    shape (newV V z) (.inl g) i=shape V g i := rfl
lemma old_transition (V : G → Matrix J J ℂ) (z : ℂ) (g h : G) :
    transition (newV V z) (.inl g) (.inl h)=transition V g h := rfl

def embedRow : J ⊕ Rows G → J ⊕ Rows (G ⊕ Fin 2)
  | .inl a => .inl a
  | .inr (g,r) => .inr (.inl g,r)

lemma origin_old (V : G → Matrix J J ℂ) (tau : G → ℂ) (row : J ⊕ Rows G) (g : G) :
    regMap V tau 0 (embedRow row) (.inl g)=reduced V tau row g := by
  rcases row with a | ⟨h,r⟩
  · simp only [regMap,embedRow,scale,old_L,old_shape,one_mul,reduced]
  · simp only [regMap,embedRow,Sum.inl.injEq]
    rw [reduced_block]
    by_cases he : h=g
    · simp only [he,ite_true]
    · simp only [he,ite_false,regTransfer,Sum.inl_ne_inr,false_and,ite_false,scale,
        one_smul,old_transition,old_weight,newTau]
      rw [show shape (newV V 0) (.inl g)=shape V g from rfl]

lemma origin_new_zero (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (row : J ⊕ Rows G) (j : Fin 2) : regMap V tau 0 (embedRow row) (.inr j)=0 := by
  rcases row with a | ⟨h,r⟩
  · simp [regMap,embedRow,scale]
  · simp [regMap,embedRow,regTransfer,scale]

lemma origin_new_diagonal (V : G → Matrix J J ℂ) (tau : G → ℂ) (j : Fin 2) :
    regMap V tau 0 (.inr (.inr j,1)) (.inr j)=0 := by simp [regMap]

lemma origin_new_forward (V : G → Matrix J J ℂ) (tau : G → ℂ) :
    regMap V tau 0 (.inr (.inr 1,1)) (.inr 0)=-(50/49 : ℂ) := by
  simp only [regMap,Sum.inr.injEq,show (1 : Fin 2)≠0 from by decide,ite_false,
    regTransfer,true_and,and_self,ite_true,newTau,new_weight_origin,new_shape_origin,
    one_mul,zero_sub]
  rw [show shape (newV V 0) (.inr 0)=GapTwoStarLocal.alpha from funext (new_shape_origin V 0)]
  have he := GapTwoPairRegularity.residue.1
  change (-1 : ℂ)*(∑ i, -GapTwoStarLocal.s i *
    (GapTwoPairRegularity.forwardE 0).mulVec GapTwoStarLocal.alpha (1,i))=-(50/49 : ℂ)
  have hh (i : J) : -GapTwoStarLocal.s i=GapTwoStarPair.hub i := by
    fin_cases i <;> norm_num [GapTwoStarLocal.s,GapTwoStarPair.hub]
  simp_rw [hh]
  change (-1 : ℂ)*(∑ i, GapTwoStarPair.hub i *
    (GapTwoPairRegularity.forwardE 0).mulVec GapTwoStarPair.alpha (1,i))=-(50/49 : ℂ)
  rw [he]
  ring

lemma origin_new_reverse (V : G → Matrix J J ℂ) (tau : G → ℂ) :
    regMap V tau 0 (.inr (.inr 0,1)) (.inr 1)=(50/49 : ℂ) := by
  simp only [regMap,Sum.inr.injEq,show (0 : Fin 2)≠1 from by decide,ite_false,
    regTransfer,true_and,and_self,ite_true,newTau,new_weight_origin,new_shape_origin,
    one_mul,sub_zero]
  simp only [show (1 : Fin 2)≠0 from by decide,and_false,ite_false,one_mul]
  rw [show shape (newV V 0) (.inr 1)=GapTwoStarLocal.alpha from funext (new_shape_origin V 1)]
  change (∑ i, -GapTwoStarLocal.s i *
    (GapTwoPairRegularity.reverseE 0).mulVec GapTwoStarLocal.alpha (1,i))=(50/49 : ℂ)
  have hh (i : J) : -GapTwoStarLocal.s i=GapTwoStarPair.hub i := by
    fin_cases i <;> norm_num [GapTwoStarLocal.s,GapTwoStarPair.hub]
  simp_rw [hh]
  exact GapTwoPairRegularity.residue.2

lemma origin_injective (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (hf : Function.Injective (reduced V tau).mulVec) :
    Function.Injective (regMap V tau 0).mulVec := by
  apply GapTwoBlockInjection.injective_of_limit_blocks (reduced V tau) (regMap V tau 0)
    embedRow (.inr (.inr 0,1)) (.inr (.inr 1,1)) (50/49) (-(50/49)) hf
  · exact origin_old V tau
  · exact origin_new_zero V tau
  · exact origin_new_diagonal V tau 0
  · exact origin_new_reverse V tau
  · exact origin_new_forward V tau
  · exact origin_new_diagonal V tau 1
  · norm_num
  · norm_num

end GapTwoGluing

namespace GapTwoGluing
open Matrix Finset Filter Topology
open GapTwoStarFrame GapTwoStarCoordinates
variable {G : Type*} [Fintype G] [DecidableEq G]

structure PairGood (z : ℂ) : Prop where
  frame : (GapTwoStarPair.forwardA z).det≠0
  forward : (GapTwoCrossSystem.P (GapTwoStarPair.forwardA z)).det≠0
  reverse : (GapTwoCrossSystem.P (GapTwoStarPair.reverseA z)).det≠0
  fd : GapTwoStarPair.forwardD z≠0
  rd : GapTwoStarPair.reverseD z≠0

lemma eventually_pair_good : ∀ᶠ z in 𝓝 (0 : ℂ), z≠0 → PairGood z := by
  let a := fun z : ℂ => 1+14*z^2
  let b := fun z : ℂ => 1+28*z^2+196*z^4
  let c := fun z : ℂ => -588-8664*z^2-6048*z^4
  let d := fun z : ℂ => 588+33360*z^2+715680*z^4+6961920*z^6+27330240*z^8+16595712*z^10
  let f := fun z : ℂ => GapTwoStarPair.forwardD z*GapTwoStarPair.reverseD z*a z*b z*c z*d z
  have hc : ContinuousAt f 0 := by
    dsimp [f,a,b,c,d,GapTwoStarPair.forwardD,GapTwoStarPair.reverseD]
    fun_prop
  have h0 : f 0≠0 := by
    norm_num [f,a,b,c,d,GapTwoStarPair.forwardD,GapTwoStarPair.reverseD]
  filter_upwards [hc.eventually (eventually_ne_nhds h0)] with z hz hzn
  obtain ⟨hz,hd⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨hz,hc⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨hz,hb⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨hz,ha⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨hfd,hrd⟩ := mul_ne_zero_iff.mp hz
  have haf : (GapTwoStarPair.forwardA z).det≠0 := by
    rw [GapTwoStarPair.forward_detA]
    exact ha
  have har : (GapTwoStarPair.reverseA z).det≠0 := by
    rw [GapTwoStarPair.reverse_detA]
    exact hb
  have hqf : (GapTwoCrossSystem.Q (GapTwoStarPair.forwardA z)).det≠0 := by
    change (GapTwoStarPair.Q (GapTwoStarPair.forwardA z)).det≠0
    rw [GapTwoStarPair.forward_detQ]
    apply mul_ne_zero (pow_ne_zero _ hzn)
    convert hc using 1 <;> dsimp [c] <;> ring
  have hqr : (GapTwoCrossSystem.Q (GapTwoStarPair.reverseA z)).det≠0 := by
    change (GapTwoStarPair.Q (GapTwoStarPair.reverseA z)).det≠0
    rw [GapTwoStarPair.reverse_detQ]
    exact mul_ne_zero (pow_ne_zero _ hzn) hd
  exact ⟨haf,GapTwoCrossSystem.det_ne_zero _ haf hqf,
    GapTwoCrossSystem.det_ne_zero _ har hqr,hfd,hrd⟩

lemma det_P_inverse (A : Matrix J J ℂ) (ha : A.det≠0)
    (hp : (GapTwoCrossSystem.P A.adjugate).det≠0) :
    (GapTwoCrossSystem.P A⁻¹).det≠0 := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,GapTwoCrossContinuity.P_smul,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha)) hp

lemma transition_forward (V : G → Matrix J J ℂ) (z : ℂ) :
    transition (newV V z) (.inr 0) (.inr 1)=GapTwoStarPair.forwardA z := by
  simp [transition,newV_one,L,newV_zero]

lemma transition_reverse (V : G → Matrix J J ℂ) (z : ℂ) :
    transition (newV V z) (.inr 1) (.inr 0)=(GapTwoStarPair.forwardA z)⁻¹ := by
  simp [transition,newV_zero,L,newV_one]

lemma pair_reverse_P (V : G → Matrix J J ℂ) (z : ℂ) (hz : PairGood z) :
    (GapTwoCrossSystem.P (transition (newV V z) (.inr 1) (.inr 0))).det≠0 := by
  rw [transition_reverse]
  apply det_P_inverse _ hz.frame
  rw [← GapTwoStarPair.reverse_adjugate]
  exact hz.reverse

lemma offpair_det_origin (V : G → Matrix J J ℂ) (hv : Admissible V)
    (hcomp : ∀ g, (GapTwoCrossSystem.P (V g)ᵀ).det≠0 ∧
      (GapTwoCrossSystem.P (V g)ᵀ.adjugate).det≠0)
    (g h : G ⊕ Fin 2) (hne : g≠h)
    (hf : ¬(g=.inr 0 ∧ h=.inr 1)) (hr : ¬(g=.inr 1 ∧ h=.inr 0)) :
    (GapTwoCrossSystem.P (transition (newV V 0) g h)).det≠0 := by
  rcases g with g | j
  · rcases h with h | k
    · rw [old_transition]
      apply hv.cross
      exact fun hh => hne (congrArg Sum.inl hh)
    · have he : transition (newV V 0) (.inl g) (.inr k)=(V g)ᵀ⁻¹ := by
        simp [transition,newV_origin,old_L,L,newV_old]
      rw [he]
      exact det_P_inverse _ (by simpa using hv.frame g) (hcomp g).2
  · rcases h with h | k
    · have he : transition (newV V 0) (.inr j) (.inl h)=(V h)ᵀ := by
        simp [transition,newV_old,new_L_origin]
      rw [he]
      exact (hcomp h).1
    · fin_cases j <;> fin_cases k
      · exact (hne rfl).elim
      · exact (hf ⟨rfl,rfl⟩).elim
      · exact (hr ⟨rfl,rfl⟩).elim
      · exact (hne rfl).elim

lemma forwardA_continuous : Continuous GapTwoStarPair.forwardA := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp only [GapTwoStarPair.forwardA,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> fun_prop

lemma newV_continuous (V : G → Matrix J J ℂ) (g : G ⊕ Fin 2) :
    ContinuousAt (fun z => newV V z g) 0 := by
  rcases g with g | j
  · exact continuousAt_const
  · by_cases hj : j=0
    · simp only [newV,hj,ite_true]
      exact continuousAt_const
    · simp only [newV,hj,ite_false]
      exact forwardA_continuous.matrix_transpose.continuousAt

lemma new_frames_origin (V : G → Matrix J J ℂ) (hv : Admissible V) (g : G ⊕ Fin 2) :
    (newV V 0 g).det≠0 := by
  rcases g with g | j
  · exact hv.frame g
  · rw [newV_origin,Matrix.det_one]
    exact one_ne_zero

lemma new_weights_origin (V : G → Matrix J J ℂ) (hv : Admissible V)
    (g : G ⊕ Fin 2) (i : J) : weight (newV V 0) g i≠0 := by
  rcases g with g | j
  · exact hv.weights g i
  · rw [new_weight_origin]
    exact one_ne_zero

lemma new_shape_continuous (V : G → Matrix J J ℂ) (hv : Admissible V)
    (g : G ⊕ Fin 2) (i : J) : ContinuousAt (fun z => shape (newV V z) g i) 0 := by
  exact continuousAt_const.div
    (GapTwoStarContinuity.frame_weight (newV V) (newV_continuous V) (new_frames_origin V hv) g i)
    (new_weights_origin V hv g i)

lemma scale_continuous (g : G ⊕ Fin 2) : ContinuousAt (fun z : ℂ => scale z g) 0 := by
  cases g
  · exact continuousAt_const
  · exact continuousAt_id

lemma regTransfer_continuous (V : G → Matrix J J ℂ) (hv : Admissible V)
    (hcomp : ∀ g, (GapTwoCrossSystem.P (V g)ᵀ).det≠0 ∧
      (GapTwoCrossSystem.P (V g)ᵀ.adjugate).det≠0)
    (g h : G ⊕ Fin 2) (hne : g≠h) :
    ContinuousAt (fun z => regTransfer V z g h) 0 := by
  by_cases hf : g=.inr 0 ∧ h=.inr 1
  · rcases hf with ⟨rfl,rfl⟩
    simpa [regTransfer] using GapTwoPairRegularity.forwardE_continuous
  · by_cases hr : g=.inr 1 ∧ h=.inr 0
    · rcases hr with ⟨rfl,rfl⟩
      simpa [regTransfer] using GapTwoPairRegularity.reverseE_continuous
    · simp only [regTransfer,hf,hr,ite_false]
      exact (scale_continuous g).smul
        (GapTwoCrossContinuity.transfer_continuous
          (fun z => transition (newV V z) g h)
          (GapTwoStarContinuity.frame_transition (newV V) (newV_continuous V)
            (new_frames_origin V hv) g h)
          (offpair_det_origin V hv hcomp g h hne hf hr))

lemma regMap_continuous (V : G → Matrix J J ℂ) (tau : G → ℂ) (hv : Admissible V)
    (hcomp : ∀ g, (GapTwoCrossSystem.P (V g)ᵀ).det≠0 ∧
      (GapTwoCrossSystem.P (V g)ᵀ.adjugate).det≠0) :
    ContinuousAt (regMap V tau) 0 := by
  apply continuousAt_pi.mpr
  intro row
  apply continuousAt_pi.mpr
  intro g
  rcases row with a | ⟨h,r⟩
  · apply (scale_continuous g).mul
    apply GapTwoStarContinuity.at_sum
    intro i
    exact ((GapTwoStarContinuity.at_elem _
      (GapTwoStarContinuity.frame_L (newV V) (newV_continuous V)
        (new_frames_origin V hv) g) a i).mul continuousAt_const).mul
      (new_shape_continuous V hv g i)
  · by_cases hh : h=g
    · simp only [regMap,hh,ite_true]
      exact continuousAt_const
    · simp only [regMap,hh,ite_false]
      apply continuousAt_const.mul
      apply GapTwoStarContinuity.at_sum
      intro i
      apply ((GapTwoStarContinuity.frame_weight (newV V) (newV_continuous V)
        (new_frames_origin V hv) g i).mul continuousAt_const).mul
      change ContinuousAt (fun z => ∑ j, regTransfer V z g h (r,i) j*shape (newV V z) g j) 0
      apply GapTwoStarContinuity.at_sum
      intro j
      exact (GapTwoStarContinuity.at_elem _
        (regTransfer_continuous V hv hcomp g h (Ne.symm hh)) (r,i) j).mul
        (new_shape_continuous V hv g j)

end GapTwoGluing
namespace GapTwoOpenInjection
open Matrix Filter Topology
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

lemma left_inverse_matrix (M : Matrix I J ℂ) (hm : Function.Injective M.mulVec) :
    ∃ L : Matrix J I ℂ, L*M=1 := by
  classical
  obtain ⟨g,hg⟩ := (Matrix.toLin' M).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hm)
  refine ⟨LinearMap.toMatrix' g,?_⟩
  have h := congrArg (fun f => LinearMap.toMatrix' f) hg
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_id] at h
  simpa only [LinearMap.toMatrix'_toLin'] using h

theorem eventually_injective (M : ℂ → Matrix I J ℂ)
    (hm : ∀ i j, ContinuousAt (fun z => M z i j) 0)
    (h0 : Function.Injective (M 0).mulVec) :
    ∀ᶠ z in 𝓝 (0 : ℂ), Function.Injective (M z).mulVec := by
  classical
  obtain ⟨L,hL⟩ := left_inverse_matrix (M 0) h0
  have hM : ContinuousAt M 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hm i j
  have hd : Continuous (fun X : Matrix I J ℂ => (L*X).det) :=
    (continuous_const.matrix_mul continuous_id).matrix_det
  have hne : (L*M 0).det≠0 := by rw [hL,Matrix.det_one]; exact one_ne_zero
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), (L*M z).det≠0 :=
    (hd.continuousAt.comp hM).eventually (eventually_ne_nhds hne)
  filter_upwards [he] with z hz
  have hi : Function.Injective (L*M z).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz))
  intro x y hxy
  apply hi
  simpa only [← Matrix.mulVec_mulVec,hxy]

theorem exists_nonzero_injective (M : ℂ → Matrix I J ℂ)
    (hm : ∀ i j, ContinuousAt (fun z => M z i j) 0)
    (h0 : Function.Injective (M 0).mulVec) :
    ∃ z : ℂ, z≠0 ∧ Function.Injective (M z).mulVec := by
  have he := (eventually_injective M hm h0).filter_mono
    (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hn : ∀ᶠ z : ℂ in 𝓝[≠] 0, z≠0 := self_mem_nhdsWithin
  exact (hn.and he).exists

end GapTwoOpenInjection
namespace GapTwoBlockInjection
open Matrix Finset
lemma injective_of_column_scale {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (M F : Matrix I K ℂ) (s : K → ℂ) (hs : ∀ k, s k≠0)
    (he : ∀ i k, M i k=s k*F i k) (hm : Function.Injective M.mulVec) :
    Function.Injective F.mulVec := by
  classical
  have hmat : M=F*diagonal s := by
    ext i k
    rw [Matrix.mul_diagonal,he]
    ring
  have hd : Function.Surjective (diagonal s).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr (fun k hk => hs k))))
  intro x y hxy
  obtain ⟨u,hu⟩ := hd x
  obtain ⟨v,hv⟩ := hd y
  have huv : u=v := by
    apply hm
    rw [hmat,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hu,hv,hxy]
  rw [← hu,← hv,huv]

end GapTwoBlockInjection

namespace GapTwoGluing
open Matrix Finset Filter Topology
open GapTwoStarFrame GapTwoStarCoordinates
variable {G : Type*} [Fintype G] [DecidableEq G]

set_option maxRecDepth 10000 in
lemma eventually_new_admissible (V : G → Matrix J J ℂ) (hv : Admissible V)
    (hcomp : ∀ g, (GapTwoCrossSystem.P (V g)ᵀ).det≠0 ∧
      (GapTwoCrossSystem.P (V g)ᵀ.adjugate).det≠0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z≠0 → Admissible (newV V z) := by
  have hf : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ g, (newV V z g).det≠0 := by
    apply Filter.eventually_all.mpr
    intro g
    exact (continuous_id.matrix_det.continuousAt.comp (newV_continuous V g)).eventually
      (eventually_ne_nhds (new_frames_origin V hv g))
  have hw : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ g i, weight (newV V z) g i≠0 := by
    apply Filter.eventually_all.mpr
    intro g
    apply Filter.eventually_all.mpr
    intro i
    exact (GapTwoStarContinuity.frame_weight (newV V) (newV_continuous V)
      (new_frames_origin V hv) g i).eventually (eventually_ne_nhds (new_weights_origin V hv g i))
  have ho : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ g h, g≠h →
      ¬(g=.inr 0 ∧ h=.inr 1) → ¬(g=.inr 1 ∧ h=.inr 0) →
      (GapTwoCrossSystem.P (transition (newV V z) g h)).det≠0 := by
    apply Filter.eventually_all.mpr
    intro g
    apply Filter.eventually_all.mpr
    intro h
    by_cases hne : g=h
    · exact Filter.Eventually.of_forall (fun z hh => (hh hne).elim)
    · by_cases hforward : g=.inr 0 ∧ h=.inr 1
      · exact Filter.Eventually.of_forall (fun z hh hn => (hn hforward).elim)
      · by_cases hreverse : g=.inr 1 ∧ h=.inr 0
        · exact Filter.Eventually.of_forall (fun z hh hn hr => (hr hreverse).elim)
        · have hc := continuous_id.matrix_det.continuousAt.comp
            (GapTwoCrossContinuity.P_continuous.continuousAt.comp
              (GapTwoStarContinuity.frame_transition (newV V) (newV_continuous V)
                (new_frames_origin V hv) g h))
          have hn := hc.eventually (eventually_ne_nhds
            (offpair_det_origin V hv hcomp g h hne hforward hreverse))
          filter_upwards [hn] with z hz hgh hf hr
          exact hz
  filter_upwards [hf,hw,ho,eventually_pair_good] with z hf hw ho hp hzn
  refine ⟨hf,hw,?_⟩
  intro g h hne
  by_cases hforward : g=.inr 0 ∧ h=.inr 1
  · rcases hforward with ⟨rfl,rfl⟩
    rw [transition_forward]
    exact (hp hzn).forward
  · by_cases hreverse : g=.inr 1 ∧ h=.inr 0
    · rcases hreverse with ⟨rfl,rfl⟩
      exact pair_reverse_P V z (hp hzn)
    · exact ho g h hne hforward hreverse

lemma reverse_transfer (z : ℂ) (hz : PairGood z) :
    GapTwoCrossSystem.transfer (GapTwoStarPair.forwardA z)⁻¹=
      GapTwoCrossSystem.transfer (GapTwoStarPair.reverseA z) := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,← GapTwoStarPair.reverse_adjugate]
  exact GapTwoCrossContinuity.transfer_scale _ (inv_ne_zero hz.frame) _ hz.reverse

lemma regTransfer_actual (V : G → Matrix J J ℂ) (z : ℂ) (hz : PairGood z)
    (g h : G ⊕ Fin 2) : regTransfer V z g h=
      scale z g • GapTwoCrossSystem.transfer (transition (newV V z) g h) := by
  by_cases hf : g=.inr 0 ∧ h=.inr 1
  · rcases hf with ⟨rfl,rfl⟩
    simp only [regTransfer,and_self,ite_true,scale,transition_forward]
    exact GapTwoPairRegularity.forwardE_eq z hz.forward hz.fd
  · by_cases hr : g=.inr 1 ∧ h=.inr 0
    · rcases hr with ⟨rfl,rfl⟩
      simp only [regTransfer,hf,ite_false,and_self,ite_true,scale,transition_reverse]
      rw [reverse_transfer z hz]
      exact GapTwoPairRegularity.reverseE_eq z hz.reverse hz.rd
    · simp only [regTransfer,hf,hr,ite_false]

lemma regMap_actual (V : G → Matrix J J ℂ) (tau : G → ℂ) (z : ℂ) (hz : PairGood z)
    (row : J ⊕ Rows (G ⊕ Fin 2)) (g : G ⊕ Fin 2) :
    regMap V tau z row g=scale z g*reduced (newV V z) (newTau tau) row g := by
  rcases row with a | ⟨h,r⟩
  · rfl
  · rw [reduced_block]
    by_cases hh : h=g
    · simp only [regMap,hh,ite_true,mul_zero]
    · simp only [regMap,hh,ite_false,regTransfer_actual V z hz,
        Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl
      intro i hi
      ring

lemma scale_ne_zero (z : ℂ) (hz : z≠0) (g : G ⊕ Fin 2) : scale z g≠0 := by
  cases g
  · exact one_ne_zero
  · exact hz

lemma extend_compatible (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (hv : Admissible V) (hf : Function.Injective (reduced V tau).mulVec)
    (hcomp : ∀ g, (GapTwoCrossSystem.P (V g)ᵀ).det≠0 ∧
      (GapTwoCrossSystem.P (V g)ᵀ.adjugate).det≠0) :
    ∃ (W : G ⊕ Fin 2 → Matrix J J ℂ) (sigma : G ⊕ Fin 2 → ℂ),
      Admissible W ∧ Function.Injective (reduced W sigma).mulVec := by
  have hc := regMap_continuous V tau hv hcomp
  have hi := GapTwoOpenInjection.eventually_injective (regMap V tau)
    (fun i j => GapTwoStarContinuity.at_elem _ hc i j) (origin_injective V tau hf)
  have ha := eventually_new_admissible V hv hcomp
  have hall := ((hi.and ha).and eventually_pair_good).filter_mono
    (show 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hn : ∀ᶠ z : ℂ in 𝓝[≠] 0, z≠0 := self_mem_nhdsWithin
  obtain ⟨z,hzn,⟨⟨hi,ha⟩,hp⟩⟩ := (hn.and hall).exists
  refine ⟨newV V z,newTau tau,ha hzn,?_⟩
  apply GapTwoBlockInjection.injective_of_column_scale (regMap V tau z)
    (reduced (newV V z) (newTau tau)) (scale z) (scale_ne_zero z hzn)
    (regMap_actual V tau z (hp hzn)) hi

end GapTwoGluing
namespace GapTwoOpenAvoid
open Filter Topology
variable {I : Type*} [Fintype I]

theorem exists_in_nhds (p : I → Polynomial ℂ) (hp : ∀ i, p i≠0)
    (U : Set ℂ) (hU : U ∈ 𝓝 (0 : ℂ)) :
    ∃ z : ℂ, z∈U ∧ ∀ i, (p i).eval z≠0 := by
  classical
  let B : Finset ℂ := Finset.univ.biUnion (fun i => (p i).roots.toFinset)
  have hd : Dense ((Set.univ : Set ℂ) \ (B : Set ℂ)) := dense_univ.sdiff_finset B
  obtain ⟨W,hWU,hW,h0⟩ := mem_nhds_iff.mp hU
  obtain ⟨z,hz,hzW⟩ := hd.exists_mem_open hW ⟨0,h0⟩
  refine ⟨z,hWU hzW,?_⟩
  intro i hi
  apply hz.2
  change z∈B
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hp i)).mpr hi)

theorem exists_in_eventually (p : I → Polynomial ℂ) (hp : ∀ i, p i≠0)
    (P : ℂ → Prop) (hP : ∀ᶠ z in 𝓝 (0 : ℂ), P z) :
    ∃ z : ℂ, P z ∧ ∀ i, (p i).eval z≠0 := by
  exact exists_in_nhds p hp {z | P z} hP

end GapTwoOpenAvoid
namespace GapTwoCompatible
open Matrix Finset Filter Topology
abbrev J := Fin 3
abbrev Six := Fin 2 × J
variable {G : Type*} [Fintype G] [DecidableEq G]

def path (A W : Matrix J J ℂ) (z : ℂ) : Matrix J J ℂ := (1-z) • A+z • W

noncomputable def pathPoly (A W : Matrix J J ℂ) : Matrix J J (Polynomial ℂ) :=
  fun i j => Polynomial.C (A i j)+Polynomial.X*Polynomial.C (W i j-A i j)

noncomputable def PP (A : Matrix J J (Polynomial ℂ)) : Matrix Six Six (Polynomial ℂ) := fun r c =>
  A r.2 c.2 * Polynomial.C (if r.1=0 then 1 else GapTwoCrossSystem.s c.2) *
    Polynomial.C (if c.1=0 then 1 else GapTwoCrossSystem.t r.2)

lemma eval_path (A W : Matrix J J ℂ) (z : ℂ) :
    (pathPoly A W).map (Polynomial.evalRingHom z)=path A W z := by
  ext i j
  change (Polynomial.evalRingHom z) (Polynomial.C (A i j)+Polynomial.X*Polynomial.C (W i j-A i j))=
    (1-z)*A i j+z*W i j
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  ring

lemma path_zero (A W : Matrix J J ℂ) : path A W 0=A := by simp [path]
lemma path_one (A W : Matrix J J ℂ) : path A W 1=W := by simp [path]

lemma eval_PP (A : Matrix J J (Polynomial ℂ)) (z : ℂ) :
    (PP A).map (Polynomial.evalRingHom z)=GapTwoCrossSystem.P (A.map (Polynomial.evalRingHom z)) := by
  ext r c
  simp [PP,GapTwoCrossSystem.P,Matrix.map_apply]

lemma eval_detPP (A : Matrix J J (Polynomial ℂ)) (z : ℂ) :
    (PP A).det.eval z=(GapTwoCrossSystem.P (A.map (Polynomial.evalRingHom z))).det := by
  change (Polynomial.evalRingHom z) (PP A).det=_
  rw [RingHom.map_det,RingHom.mapMatrix_apply,eval_PP]

lemma eval_adj (A : Matrix J J (Polynomial ℂ)) (z : ℂ) :
    A.adjugate.map (Polynomial.evalRingHom z)=(A.map (Polynomial.evalRingHom z)).adjugate :=
  (Polynomial.evalRingHom z).map_adjugate A

lemma path_continuous (A W : Matrix J J ℂ) : Continuous (path A W) := by
  exact (continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const)

def Compatible (V : G → Matrix J J ℂ) : Prop :=
  ∀ g, (GapTwoCrossSystem.P (V g)ᵀ).det≠0 ∧
    (GapTwoCrossSystem.P (V g)ᵀ.adjugate).det≠0

noncomputable def constraint (V : G → Matrix J J ℂ) (W : Matrix J J ℂ) : G × Fin 2 → Polynomial ℂ :=
  fun e => if e.2=0 then (PP (pathPoly (V e.1) W)ᵀ).det
    else (PP (pathPoly (V e.1) W)ᵀ.adjugate).det

lemma constraint_eval (V : G → Matrix J J ℂ) (W : Matrix J J ℂ) (z : ℂ) (g : G) :
    (constraint V W (g,0)).eval z=(GapTwoCrossSystem.P (path (V g) W z)ᵀ).det ∧
    (constraint V W (g,1)).eval z=(GapTwoCrossSystem.P (path (V g) W z)ᵀ.adjugate).det := by
  constructor
  · simp only [constraint,ite_true]
    rw [eval_detPP,Matrix.transpose_map,eval_path]
  · simp only [constraint,show (1 : Fin 2)≠0 from by decide,ite_false]
    rw [eval_detPP,eval_adj,Matrix.transpose_map,eval_path]

lemma exists_compatible (V : G → Matrix J J ℂ) (W : Matrix J J ℂ)
    (hW : (GapTwoCrossSystem.P Wᵀ).det≠0 ∧ (GapTwoCrossSystem.P Wᵀ.adjugate).det≠0)
    (S : (G → Matrix J J ℂ) → Prop)
    (hS : ∀ᶠ z in 𝓝 (0 : ℂ), S (fun g => path (V g) W z)) :
    ∃ V' : G → Matrix J J ℂ, S V' ∧ Compatible V' := by
  have hp (e : G × Fin 2) : constraint V W e≠0 := by
    rcases e with ⟨g,j⟩
    have he := constraint_eval V W 1 g
    simp only [path_one] at he
    fin_cases j
    · intro hz
      have hz1 := congrArg (fun p : Polynomial ℂ => p.eval 1) hz
      exact hW.1 (he.1.symm.trans (by simpa using hz1))
    · intro hz
      have hz1 := congrArg (fun p : Polynomial ℂ => p.eval 1) hz
      exact hW.2 (he.2.symm.trans (by simpa using hz1))
  obtain ⟨z,hz,hp⟩ := GapTwoOpenAvoid.exists_in_eventually (constraint V W) hp _ hS
  refine ⟨fun g => path (V g) W z,hz,?_⟩
  intro g
  have he := constraint_eval V W z g
  exact ⟨fun h => hp (g,0) (he.1.trans h),fun h => hp (g,1) (he.2.trans h)⟩

end GapTwoCompatible
namespace GapTwoGoodCompatible
open Matrix Filter Topology
open GapTwoStarFrame
abbrev J := Fin 3
variable {G : Type*} [Fintype G] [DecidableEq G]

def endpointA : Matrix J J ℂ := GapTwoStarPair.forwardA 1

lemma endpoint_good : (GapTwoCrossSystem.P endpointA).det≠0 ∧
    (GapTwoCrossSystem.P endpointA.adjugate).det≠0 :=
  GapTwoPairRegularity.good_endpoint

lemma compatible_of_good (V : G → Matrix J J ℂ) (tau : G → ℂ)
    (hv : Admissible V) (hf : Function.Injective (reduced V tau).mulVec) :
    ∃ V' : G → Matrix J J ℂ, Admissible V' ∧
      Function.Injective (reduced V' tau).mulVec ∧ GapTwoCompatible.Compatible V' := by
  let W := endpointAᵀ
  let VP := fun z g => GapTwoCompatible.path (V g) W z
  have hV : ∀ g, ContinuousAt (fun z => VP z g) 0 := by
    intro g
    exact (GapTwoCompatible.path_continuous (V g) W).continuousAt
  have hzero : VP 0=V := by
    funext g
    exact GapTwoCompatible.path_zero (V g) W
  have had : Admissible (VP 0) := hzero.symm ▸ hv
  have hc := GapTwoStarContinuity.frame_reduced VP (fun _ => tau) hV
    (fun _ => continuousAt_const) had
  have hfi : Function.Injective (reduced (VP 0) tau).mulVec := hzero.symm ▸ hf
  have hfinj := GapTwoOpenInjection.eventually_injective
    (fun z => reduced (VP z) tau)
    (fun i j => GapTwoStarContinuity.at_elem _ hc i j) hfi
  have hgood : ∀ᶠ z in 𝓝 (0 : ℂ), Admissible (VP z) ∧
      Function.Injective (reduced (VP z) tau).mulVec :=
    (GapTwoStarContinuity.eventually_admissible VP hV had).and hfinj
  have hw : (GapTwoCrossSystem.P Wᵀ).det≠0 ∧
      (GapTwoCrossSystem.P Wᵀ.adjugate).det≠0 := by
    simpa only [W,Matrix.transpose_transpose] using endpoint_good
  obtain ⟨V',hg,hi⟩ := GapTwoCompatible.exists_compatible V W hw
    (fun U => Admissible U ∧ Function.Injective (reduced U tau).mulVec) hgood
  exact ⟨V',hg.1,hg.2,hi⟩

end GapTwoGoodCompatible
namespace GapTwoPointDeletion
open Finset

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
    ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k=∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+
            x t i*(y t j*w t k))

lemma pivot_relation (n : ℕ) (v : Fin (n+1) → ℂ) :
    ∃ p : Fin (n+1), ∃ l : Fin n → ℂ,
      ∀ j, v (p.succAbove j)=l j*v p := by
  classical
  by_cases hz : v=0
  · refine ⟨0,0,?_⟩
    simp [hz]
  · obtain ⟨p,hp⟩ : ∃ p, v p≠0 := by
      by_contra hn
      push Not at hn
      exact hz (funext hn)
    refine ⟨p,fun j => v (p.succAbove j)/v p,?_⟩
    intro j
    exact (div_mul_cancel₀ _ hp).symm

lemma project_summand (u x yj yp zj zp vj vp wj wp l m : ℂ) :
    u*((yj-l*yp)*(zj-m*zp))+x*((vj-l*vp)*(zj-m*zp))+
      x*((yj-l*yp)*(wj-m*wp)) =
    (u*(yj*zj)+x*(vj*zj)+x*(yj*wj))-
      l*(u*(yp*zj)+x*(vp*zj)+x*(yp*wj))-
      m*(u*(yj*zp)+x*(vj*zp)+x*(yj*wp))+
      l*m*(u*(yp*zp)+x*(vp*zp)+x*(yp*wp)) := by ring

theorem delete_point (a b c r : ℕ) :
    Spans a (b+1) (c+1) (r+1) → Spans a b c r := by
  classical
  rintro ⟨x,y,z,span⟩
  obtain ⟨pb,l,hl⟩ := pivot_relation b (y 0)
  obtain ⟨pc,m,hm⟩ := pivot_relation c (z 0)
  refine ⟨fun t => x t.succ,
    fun t j => y t.succ (pb.succAbove j)-l j*y t.succ pb,
    fun t k => z t.succ (pc.succAbove k)-m k*z t.succ pc,?_⟩
  intro T
  let lift (i : Fin a) : Fin (b+1) → Fin (c+1) → ℂ :=
    pb.insertNth (fun _ => 0) (fun j => pc.insertNth 0 (T i j))
  obtain ⟨u,v,w,repr⟩ := span lift
  refine ⟨fun t => u t.succ,
    fun t j => v t.succ (pb.succAbove j)-l j*v t.succ pb,
    fun t k => w t.succ (pc.succAbove k)-m k*w t.succ pc,?_⟩
  intro i j k
  have hy : y 0 (pb.succAbove j)-l j*y 0 pb=0 := by rw [hl]; ring
  have hz : z 0 (pc.succAbove k)-m k*z 0 pc=0 := by rw [hm]; ring
  have hsum :
      (∑ t : Fin (r+1),
        (u t i*((y t (pb.succAbove j)-l j*y t pb)*
            (z t (pc.succAbove k)-m k*z t pc))+
          x t i*((v t (pb.succAbove j)-l j*v t pb)*
            (z t (pc.succAbove k)-m k*z t pc))+
          x t i*((y t (pb.succAbove j)-l j*y t pb)*
            (w t (pc.succAbove k)-m k*w t pc))))=T i j k := by
    calc
      _ = (∑ t, (u t i*(y t (pb.succAbove j)*z t (pc.succAbove k))+
            x t i*(v t (pb.succAbove j)*z t (pc.succAbove k))+
            x t i*(y t (pb.succAbove j)*w t (pc.succAbove k))))-
          l j*(∑ t, (u t i*(y t pb*z t (pc.succAbove k))+
            x t i*(v t pb*z t (pc.succAbove k))+
            x t i*(y t pb*w t (pc.succAbove k))))-
          m k*(∑ t, (u t i*(y t (pb.succAbove j)*z t pc)+
            x t i*(v t (pb.succAbove j)*z t pc)+
            x t i*(y t (pb.succAbove j)*w t pc)))+
          l j*m k*(∑ t, (u t i*(y t pb*z t pc)+x t i*(v t pb*z t pc)+
            x t i*(y t pb*w t pc))) := by
        simp_rw [project_summand, sum_add_distrib, sum_sub_distrib,
          ← mul_sum]
        simp only [sum_add_distrib]
      _ = lift i (pb.succAbove j) (pc.succAbove k)-
          l j*lift i pb (pc.succAbove k)-
          m k*lift i (pb.succAbove j) pc+l j*m k*lift i pb pc := by
        rw [← repr,← repr,← repr,← repr]
      _ = _ := by simp [lift]
  rw [Fin.sum_univ_succ] at hsum
  simpa only [hy,hz,mul_zero,zero_mul,zero_add] using hsum.symm

end GapTwoPointDeletion
namespace GapTwoFinish
open Finset
open GapTwoStarCoordinates

lemma reindex_spans {K I J L R I' J' L' R' : Type*} [Field K]
    [Fintype I] [Fintype J] [Fintype L] [Fintype R]
    [Fintype I'] [Fintype J'] [Fintype L'] [Fintype R']
    [DecidableEq I] [DecidableEq J] [DecidableEq L]
    [DecidableEq I'] [DecidableEq J'] [DecidableEq L']
    (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (ei : I' ≃ I) (ej : J' ≃ J) (el : L' ≃ L) (er : R' ≃ R)
    (hs : U1Tangent.Spans x y z) :
    U1Tangent.Spans (fun r i => x (er r) (ei i))
      (fun r j => y (er r) (ej j)) (fun r l => z (er r) (el l)) := by
  intro T
  obtain ⟨u,v,w,h⟩ := hs (fun i j l => T (ei.symm i) (ej.symm j) (el.symm l))
  refine ⟨fun r i => u (er r) (ei i),fun r j => v (er r) (ej j),
    fun r l => w (er r) (el l),?_⟩
  intro i j l
  have he := h (ei i) (ej j) (el l)
  simp only [Equiv.symm_apply_apply] at he
  rw [he]
  exact (Equiv.sum_comp er _).symm

lemma family_to_finite {G : Type} [Fintype G] [DecidableEq G] (k : ℕ)
    (hcard : Fintype.card G=k) (V : G → Matrix (Fin 3) (Fin 3) ℂ) (tau : G → ℂ)
    (hs : U1Tangent.Spans (X V) Y (Z tau)) :
    GapTwoPointDeletion.Spans 3 (2*k) (2*k+2) (3*k+1) := by
  let eb : Fin (2*k) ≃ Rows G := Fintype.equivOfCardEq (by simp [Rows,hcard,Nat.mul_comm])
  let ec : Fin (2*k+2) ≃ Cols G := Fintype.equivOfCardEq (by simp [Cols,Rows,hcard,Nat.mul_comm])
  let er : Fin (3*k+1) ≃ Points G := Fintype.equivOfCardEq (by simp [Points,hcard,Nat.mul_comm])
  refine ⟨fun r i => X V (er r) i,fun r j => Y (er r) (eb j),
    fun r l => Z tau (er r) (ec l),?_⟩
  exact reindex_spans (X V) Y (Z tau) (Equiv.refl _) eb ec er hs

lemma even_count (k : ℕ) (hk : 1≤k) :
    3*(2*k)*(2*k+2) ⌈/⌉ (3+2*k+(2*k+2)-2)=3*k+1 := by
  have hd : 0<3+2*k+(2*k+2)-2 := by omega
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hd).mpr
    have he : 3+2*k+(2*k+2)-2=4*k+3 := by omega
    rw [he]
    nlinarith
  · by_contra! h
    have hle : 3*(2*k)*(2*k+2) ⌈/⌉ (3+2*k+(2*k+2)-2)≤3*k := by omega
    have hh := (ceilDiv_le_iff_le_mul hd).mp hle
    have he : 3+2*k+(2*k+2)-2=4*k+3 := by omega
    rw [he] at hh
    nlinarith

lemma odd_count (k : ℕ) (hk : 2≤k) :
    3*(2*k+1)*(2*k+3) ⌈/⌉ (3+(2*k+1)+(2*k+3)-2)=3*k+3 := by
  have hd : 0<3+(2*k+1)+(2*k+3)-2 := by omega
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hd).mpr
    have he : 3+(2*k+1)+(2*k+3)-2=4*k+5 := by omega
    rw [he]
    nlinarith
  · by_contra! h
    have hle : 3*(2*k+1)*(2*k+3) ⌈/⌉ (3+(2*k+1)+(2*k+3)-2)≤3*k+2 := by omega
    have hh := (ceilDiv_le_iff_le_mul hd).mp hle
    have he : 3+(2*k+1)+(2*k+3)-2=4*k+5 := by omega
    rw [he] at hh
    nlinarith

lemma odd_from_even (k : ℕ)
    (hs : GapTwoPointDeletion.Spans 3 (2*(k+1)) (2*(k+1)+2) (3*(k+1)+1)) :
    GapTwoPointDeletion.Spans 3 (2*k+1) (2*k+3) (3*k+3) := by
  apply GapTwoPointDeletion.delete_point
  convert hs using 1 <;> omega

end GapTwoFinish
namespace GapTwoInduction
open GapTwoStarFrame
abbrev J := Fin 3

structure Good (k : ℕ) where
  Group : Type
  finite : Fintype Group
  decidable : DecidableEq Group
  card : @Fintype.card Group finite=k
  frame : Group → Matrix J J ℂ
  tau : Group → ℂ
  admissible : letI := finite; letI := decidable; Admissible frame
  injective : letI := finite; letI := decidable; Function.Injective (reduced frame tau).mulVec

theorem all_good (next : ∀ k, Good k → Nonempty (Good (k+2))) : ∀ k, Nonempty (Good k) := by
  apply Nat.twoStepInduction
  · obtain ⟨V,tau,hv,hf⟩ := GapTwoStarBase.empty_good
    exact ⟨⟨Empty,inferInstance,inferInstance,by simp,V,tau,hv,hf⟩⟩
  · obtain ⟨V,tau,hv,hf⟩ := GapTwoStarBase.singleton_good
    exact ⟨⟨Unit,inferInstance,inferInstance,by simp,V,tau,hv,hf⟩⟩
  · intro k hk hk1
    obtain ⟨g⟩ := hk
    exact next k g

theorem finite_spans_of_all_good (hg : ∀ k, Nonempty (Good k)) (k : ℕ) :
    GapTwoPointDeletion.Spans 3 (2*k) (2*k+2) (3*k+1) := by
  obtain ⟨g⟩ := hg k
  letI := g.finite
  letI := g.decidable
  exact GapTwoFinish.family_to_finite k g.card g.frame g.tau
    (GapTwoStarFrame.spanning_of_reduced g.frame g.tau g.admissible g.injective)

end GapTwoInduction

namespace GapTwoInduction
open GapTwoStarFrame

lemma next_good (k : ℕ) (g : Good k) : Nonempty (Good (k+2)) := by
  classical
  letI := g.finite
  letI := g.decidable
  obtain ⟨V,hv,hf,hc⟩ := GapTwoGoodCompatible.compatible_of_good g.frame g.tau
    g.admissible g.injective
  obtain ⟨W,sigma,hw,hi⟩ := GapTwoGluing.extend_compatible V g.tau hv hf hc
  refine ⟨⟨g.Group ⊕ Fin 2,inferInstance,inferInstance,?_,W,sigma,hw,hi⟩⟩
  simp only [Fintype.card_sum,Fintype.card_fin,g.card]

theorem even_spans (k : ℕ) : GapTwoPointDeletion.Spans 3 (2*k) (2*k+2) (3*k+1) :=
  finite_spans_of_all_good (all_good next_good) k

theorem odd_spans (k : ℕ) : GapTwoPointDeletion.Spans 3 (2*k+1) (2*k+3) (3*k+3) :=
  GapTwoFinish.odd_from_even k (even_spans (k+1))

theorem all_finite_spans (b : ℕ) (hb : 4≤b) : GapTwoPointDeletion.Spans 3 b (b+2)
    (3*b*(b+2) ⌈/⌉ (3+b+(b+2)-2)) := by
  rcases Nat.even_or_odd b with he | ho
  · obtain ⟨k,hk⟩ := he
    have hbval : b=2*k := by omega
    have hpos : 1≤k := by omega
    rw [hbval,GapTwoFinish.even_count k hpos]
    exact even_spans k
  · obtain ⟨k,hk⟩ := ho
    have hbval : b=2*k+1 := by omega
    have hpos : 2≤k := by omega
    rw [hbval,show (2*k+1)+2=2*k+3 from by omega,GapTwoFinish.odd_count k hpos]
    exact odd_spans k

end GapTwoInduction

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3.H1 := by
  intro b hb
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by omega) (by omega)
    rfl (GapTwoInduction.all_finite_spans b hb)
