import OMAReductions.R_mo_104645_R1

-- Step mo-104645.R1.H2: hypothesis H2 of reduction mo-104645.R1
-- adapted from proofs/mo-104645.lean by @l0rinc
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/mo-104645.lean of this repository (credit line there: none; author per its git history on main),
-- reused below for its uniqueness half only: two positive definite solutions X, Y of G C X = 0 are equal
-- (RootGram.factor_data and RootGram.equal_of_factor_data).

/-!
# Positive definite solutions of the matrix polynomial

This step needs only uniqueness (the parent's existence half, a Brouwer fixed-point argument,
is left out). For uniqueness, factor the positive Kwong kernel (x^i+y^i)/(x^n+y^n) on the combined spectra
of two proposed roots. A mixed change of eigenbasis and the equations at the two roots
make a sum of positive trace pairings zero. The degree-zero factors then identify the roots.

Source: https://mathoverflow.net/questions/104645
The scalar kernel also appears in Bhatia and Jain, “Inertia of Kwong matrices”.
-/

namespace SymmetricPolynomialRoot
open OMA.S_mo_104645 Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {d n : ℕ}
private abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

end SymmetricPolynomialRoot

/-! The kernel (x^i + y^i)/(x^n + y^n) is positive semidefinite for positive
x,y and 0 ≤ i < n. An integral of rank-two Gram matrices proves the claim without
using any fractional powers of matrices. -/

namespace SymmetricPolynomialRoot
open MeasureTheory Set Matrix

private lemma kernel_integrable (n i : ℕ) (hin : i < n) (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => s^(n+i-1)*x^n / (x^(2*n)+s^(2*n))) (Ioi 0) := by
  let f (s : ℝ) := s^(n+i-1)*x^n / (x^(2*n)+s^(2*n))
  have hd (s : ℝ) : 0 < x^(2*n)+s^(2*n) := by
    rw [pow_mul s]
    positivity
  have continuous_f : Continuous f := by
    exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun s => (hd s).ne')
  have small : IntegrableOn f (Ioc 0 1) :=
    continuous_f.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have large : IntegrableOn f (Ioi 1) := by
    have major := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
      (by norm_num : (0:ℝ) < 1)).const_mul (x^n)
    apply major.mono' continuous_f.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with s hs
    have hs' : 1 < s := hs
    have hpos : 0 < s := by linarith
    have hpow : s^(n+i-1)*s^2 ≤ s^(2*n) := by
      rw [←pow_add]
      exact pow_le_pow_right₀ hs'.le (by omega)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f s by dsimp [f]; positivity)]
    change s^(n+i-1)*x^n/(x^(2*n)+s^(2*n)) ≤ x^n*s^(-2:ℝ)
    rw [Real.rpow_neg hpos.le, Real.rpow_two, ← div_eq_mul_inv, div_le_div_iff₀ (hd s) (sq_pos_of_pos hpos)]
    calc s^(n+i-1)*x^n*s^2 = x^n*(s^(n+i-1)*s^2) := by ring
         _ ≤ x^n*(x^(2*n)+s^(2*n)) := by gcongr; exact hpow.trans (le_add_of_nonneg_left (pow_pos hx _).le)
  exact (small.union large).mono_set Ioi_subset_Ioc_union_Ioi

private lemma scalar_kernel_integral (n i : ℕ) (hin : i < n) (x : ℝ) (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), s^(n+i-1)*x^n/(x^(2*n)+s^(2*n))) =
      x^i * ∫ s in Ioi (0 : ℝ), s^(n+i-1)/(1+s^(2*n)) := by
  let f (s : ℝ) := s^(n+i-1)*x^n / (x^(2*n)+s^(2*n))
  have key (s : ℝ) : x*f (x*s) = x^i*(s^(n+i-1)/(1+s^(2*n))) := by
    dsimp [f]
    rw [mul_pow, mul_pow, ← mul_one_add]
    have hnum : x * x^(n+i-1) * x^n = x^i*x^(2*n) := by
      rw [← pow_succ', ← pow_add, ← pow_add]
      congr 1
      omega
    have hden : 0 < 1+s^(2*n) := by rw [pow_mul s]; positivity
    field_simp [hx.ne', hden.ne']
    linear_combination hnum*s^(n+i-1)
  have hc := integral_comp_mul_left_Ioi' f 0 hx
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hc
  change _ = _ at hc
  calc _ = ∫ s in Ioi (0 : ℝ), x*f (x*s) := hc.symm
       _ = ∫ s in Ioi (0 : ℝ), x^i*(s^(n+i-1)/(1+s^(2*n))) := by simp_rw [key]
       _ = _ := integral_const_mul _ _

private lemma normalization_pos (n i : ℕ) (hin : i < n) :
    0 < ∫ s in Ioi (0:ℝ), s^(n+i-1)/(1+s^(2*n)) := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr
  · have hs : (Ioi (0:ℝ)) ⊆ Function.support (fun s : ℝ => s^(n+i-1)/(1+s^(2*n))) :=
      fun s hs => (div_pos (pow_pos hs _) (add_pos one_pos (pow_pos hs _))).ne'
    rw [inter_eq_self_of_subset_right hs]
    simp
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with s hs
    change 0 ≤ s^(n+i-1)/(1+s^(2*n))
    exact (div_pos (pow_pos hs _) (add_pos one_pos (pow_pos hs _))).le
  · simpa only [one_pow, mul_one] using kernel_integrable n i hin 1 zero_lt_one

/-- Positivity of the divided-sum power kernel on any finite collection of positive
points, allowing repetitions. -/
theorem power_kernel_psd {ι : Type*} [Fintype ι] (n i : ℕ) (hin : i < n)
    (x : ι → ℝ) (hx : ∀ j, 0 < x j) :
    (Matrix.of (fun j k : ι => (x j ^ i + x k ^ i) / (x j ^ n + x k ^ n))).PosSemidef := by
  classical
  let c := ∫ s in Ioi (0 : ℝ), s^(n+i-1)/(1+s^(2*n))
  have hc : 0 < c := normalization_pos n i hin
  let g (j : ι) (s : ℝ) := s^(n+i-1)*x j^n/(x j^(2*n)+s^(2*n))
  have hi (j : ι) : IntegrableOn (g j) (Ioi 0) := kernel_integrable n i hin _ (hx j)
  let F (j k : ι) (s : ℝ) := (g j s+g k s)/(x j^n+x k^n)
  have hiF (j k : ι) : IntegrableOn (F j k) (Ioi 0) := ((hi j).add (hi k)).div_const _
  have repr (j k : ι) : (∫ s in Ioi (0 : ℝ), F j k s) =
      c*((x j^i+x k^i)/(x j^n+x k^n)) := by
    dsimp only [F]
    rw [integral_div, integral_add (hi j) (hi k)]
    simp only [g, scalar_kernel_integral n i hin _ (hx _), c]
    ring
  let A (j : ι) (s : ℝ) := x j^n/(x j^(2*n)+s^(2*n))
  let B (j : ι) (s : ℝ) := s^n/(x j^(2*n)+s^(2*n))
  have pair (j k : ι) (s : ℝ) (hs : 0 < s) :
      F j k s = s^(n+i-1)*(A j s*A k s+B j s*B k s) := by
    dsimp [F,g,A,B]
    have hj := hx j
    have hk := hx k
    simp only [two_mul, pow_add]
    field_simp
    ring
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext j k
    simp [add_comm, Matrix.conjTranspose_apply]
  intro v
  have int (j k : ι) : IntegrableOn (fun s => (v j*v k)*F j k s) (Ioi 0) :=
    (hiF j k).const_mul _
  have nonneg : 0 ≤ ∫ s in Ioi (0 : ℝ), ∑ j, ∑ k, (v j*v k)*F j k s := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with s hs
    change 0 ≤ ∑ j, ∑ k, (v j*v k)*F j k s
    have eq : ∑ j, ∑ k, (v j*v k)*F j k s =
        s^(n+i-1)*((∑ j, v j*A j s)^2+(∑ j, v j*B j s)^2) := by
      simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, pair _ _ _ hs]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [eq]
    exact mul_nonneg (pow_pos hs _).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => int j k)] at nonneg
  simp_rw [integral_finsetSum _ (fun k _ => int _ k), integral_const_mul, repr] at nonneg
  apply (mul_nonneg_iff_of_pos_left hc).mp
  convert nonneg using 1 <;> try rfl
  simp only [star_trivial, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end SymmetricPolynomialRoot

namespace RootGram
open Matrix
open scoped MatrixOrder

/-- A common Gram factorization for the two spectra, including repeated values. -/
theorem joint_factors {d : ℕ} (n i : ℕ) (hin : i < n) (x y : Fin d → ℝ)
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    ∃ v : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → ℝ, ∀ j k,
      (∑ l, v l j*v l k) =
        ((Sum.elim x y j)^i + (Sum.elim x y k)^i) /
        ((Sum.elim x y j)^n + (Sum.elim x y k)^n) := by
  let t := Sum.elim x y
  have ht (j) : 0 < t j := by cases j with | inl j => exact hx j | inr j => exact hy j
  have hK := SymmetricPolynomialRoot.power_kernel_psd n i hin t ht
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  refine ⟨fun l j => B l j, fun j k => ?_⟩
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_trivial, Matrix.of_apply, t] using congrArg (fun A => A j k) hB.symm

end RootGram

namespace RootGram
open Matrix
variable {d : ℕ}

noncomputable def op (U : (Matrix.unitaryGroup (Fin d) ℝ)) (s : Fin d → ℝ) : (Matrix (Fin d) (Fin d) ℝ) :=
  Unitary.conjStarAlgAut ℝ _ U (diagonal s)

def coord (U V : (Matrix.unitaryGroup (Fin d) ℝ)) (Z : (Matrix (Fin d) (Fin d) ℝ)) : (Matrix (Fin d) (Fin d) ℝ) := (star U : (Matrix (Fin d) (Fin d) ℝ))*Z*V

private theorem left_op (U : (Matrix.unitaryGroup (Fin d) ℝ)) (s : Fin d → ℝ) :
    (star U : (Matrix (Fin d) (Fin d) ℝ))*op U s = diagonal s*(star U : (Matrix (Fin d) (Fin d) ℝ)) := by
  rw [op,Unitary.conjStarAlgAut_apply]
  simp only [← mul_assoc,U.property.1,one_mul]

private theorem right_op (U : (Matrix.unitaryGroup (Fin d) ℝ)) (s : Fin d → ℝ) :
    op U s*(U : (Matrix (Fin d) (Fin d) ℝ)) = (U : (Matrix (Fin d) (Fin d) ℝ))*diagonal s := by
  rw [op,Unitary.conjStarAlgAut_apply]
  simp only [mul_assoc,U.property.1,mul_one]

theorem coord_inj (U V : (Matrix.unitaryGroup (Fin d) ℝ)) : Function.Injective (coord U V) := by
  intro X Y eq
  have inv (Z : (Matrix (Fin d) (Fin d) ℝ)) : (U : (Matrix (Fin d) (Fin d) ℝ))*coord U V Z*(star V : (Matrix (Fin d) (Fin d) ℝ)) = Z := by
    unfold coord
    calc _ = ((U : (Matrix (Fin d) (Fin d) ℝ))*(star U : (Matrix (Fin d) (Fin d) ℝ)))*Z*((V : (Matrix (Fin d) (Fin d) ℝ))*(star V : (Matrix (Fin d) (Fin d) ℝ))) := by simp only [mul_assoc]
         _ = Z := by rw [U.property.2,V.property.2,one_mul,mul_one]
  rw [←inv X,eq,inv]

theorem coord_left (U V : (Matrix.unitaryGroup (Fin d) ℝ)) (s : Fin d → ℝ) (Z : (Matrix (Fin d) (Fin d) ℝ)) (j k : Fin d) :
    coord U V (op U s*Z) j k = s j * coord U V Z j k := by
  have e : coord U V (op U s*Z) = diagonal s*coord U V Z := by
    unfold coord
    rw [←mul_assoc (star U : (Matrix (Fin d) (Fin d) ℝ)),left_op]
    simp only [mul_assoc]
  rw [e,diagonal_mul]

theorem coord_right (U V : (Matrix.unitaryGroup (Fin d) ℝ)) (s : Fin d → ℝ) (Z : (Matrix (Fin d) (Fin d) ℝ)) (j k : Fin d) :
    coord U V (Z*op V s) j k = coord U V Z j k * s k := by
  have e : coord U V (Z*op V s) = coord U V Z*diagonal s := by
    unfold coord
    simp only [mul_assoc,right_op]
  rw [e,mul_diagonal]

theorem coord_add (U V : (Matrix.unitaryGroup (Fin d) ℝ)) (A B : (Matrix (Fin d) (Fin d) ℝ)) :
    coord U V (A+B) = coord U V A + coord U V B := by
  simp [coord,mul_add,add_mul]

theorem coord_gram {L : Type*} [Fintype L] (U V : (Matrix.unitaryGroup (Fin d) ℝ)) (r s : L → Fin d → ℝ)
    (Z : (Matrix (Fin d) (Fin d) ℝ)) (j k : Fin d) :
    coord U V (∑ l, op U (r l)*Z*op V (s l)) j k =
    (∑ l, r l j*s l k)*coord U V Z j k := by
  have e : coord U V (∑ l, op U (r l)*Z*op V (s l)) =
      ∑ l, coord U V (op U (r l)*Z*op V (s l)) := by
    simp only [coord,Finset.mul_sum,Finset.sum_mul]
  rw [e,Matrix.sum_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [coord_right,coord_left]
  ring

theorem coord_op_add (U V : (Matrix.unitaryGroup (Fin d) ℝ)) (s t : Fin d → ℝ) (j k : Fin d) :
    coord U V (op U s + op V t) j k =
    (s j+t k)*coord U V 1 j k := by
  rw [coord_add,Matrix.add_apply]
  have h := coord_left U V s 1 j k
  have g := coord_right U V t 1 j k
  rw [mul_one] at h
  rw [one_mul] at g
  rw [h,g]; ring

/-- A mixed change of eigenbasis cancels the scalar kernel denominator. -/
theorem mixed {L : Type*} [Fintype L] (U V : (Matrix.unitaryGroup (Fin d) ℝ))
    (p q f g : Fin d → ℝ) (r s : L → Fin d → ℝ)
    (gram : ∀ j k, (∑ l, r l j*s l k)*(p j+q k)= f j+g k) :
    ∑ l, op U (r l)*(op U p + op V q)*op V (s l) = op U f + op V g := by
  apply coord_inj U V
  ext j k
  rw [coord_gram,coord_op_add,coord_op_add,←mul_assoc,gram]

/-- The inverse of the Sylvester operator Z ↦ PZ+ZP in the eigenbasis of P. -/
noncomputable def syl (U : (Matrix.unitaryGroup (Fin d) ℝ)) (p : Fin d → ℝ) (Z : (Matrix (Fin d) (Fin d) ℝ)) : (Matrix (Fin d) (Fin d) ℝ) :=
  Unitary.conjStarAlgAut ℝ _ U (Matrix.of fun j k => coord U U Z j k/(p j+p k))

private theorem coord_syl (U : (Matrix.unitaryGroup (Fin d) ℝ)) (p : Fin d → ℝ) (Z : (Matrix (Fin d) (Fin d) ℝ)) (j k : Fin d) :
    coord U U (syl U p Z) j k = coord U U Z j k / (p j+p k) := by
  unfold coord syl
  rw [Unitary.conjStarAlgAut_apply]
  have id' (D : (Matrix (Fin d) (Fin d) ℝ)) : (star U : (Matrix (Fin d) (Fin d) ℝ))*((U : (Matrix (Fin d) (Fin d) ℝ))*D*(star U : (Matrix (Fin d) (Fin d) ℝ)))*(U : (Matrix (Fin d) (Fin d) ℝ))=D := by
    calc _ = ((star U : (Matrix (Fin d) (Fin d) ℝ))*(U : (Matrix (Fin d) (Fin d) ℝ)))*D*((star U : (Matrix (Fin d) (Fin d) ℝ))*(U : (Matrix (Fin d) (Fin d) ℝ))) := by simp only [mul_assoc]
         _ = D := by rw [U.property.1,one_mul,mul_one]
  rw [id']
  rfl

theorem syl_eq (U : (Matrix.unitaryGroup (Fin d) ℝ)) (p : Fin d → ℝ) (pos : ∀ j, 0<p j) (Z : (Matrix (Fin d) (Fin d) ℝ)) :
    op U p*syl U p Z + syl U p Z*op U p = Z := by
  apply coord_inj U U
  ext j k
  rw [coord_add,Matrix.add_apply,coord_left,coord_right,coord_syl]
  field_simp [ne_of_gt (add_pos (pos j) (pos k))]

theorem same_gram {L : Type*} [Fintype L] (U : (Matrix.unitaryGroup (Fin d) ℝ))
    (p f : Fin d → ℝ) (r : L → Fin d → ℝ) (Z : (Matrix (Fin d) (Fin d) ℝ))
    (gram : ∀ j k, ∑ l, r l j*r l k = (f j+f k)/(p j+p k)) :
    ∑ l, op U (r l)*Z*op U (r l) = op U f*syl U p Z + syl U p Z*op U f := by
  apply coord_inj U U
  ext j k
  rw [coord_gram,gram,coord_add,Matrix.add_apply,coord_left,coord_right,coord_syl]
  ring

theorem op_hermitian (U : (Matrix.unitaryGroup (Fin d) ℝ)) (s : Fin d → ℝ) : (op U s).IsHermitian := by
  rw [op,Unitary.conjStarAlgAut_apply]
  change ((U : (Matrix (Fin d) (Fin d) ℝ))*diagonal s*(U : (Matrix (Fin d) (Fin d) ℝ))ᴴ)ᴴ = (U : (Matrix (Fin d) (Fin d) ℝ))*diagonal s*(U : (Matrix (Fin d) (Fin d) ℝ))ᴴ
  simp [mul_assoc]

end RootGram

namespace RootGram
open Matrix
variable {d : ℕ}

private theorem traced_anti (C P T : (Matrix (Fin d) (Fin d) ℝ)) :
    (C*(P*T+T*P)).trace = ((C*P+P*C)*T).trace := by
  simp only [mul_add,add_mul,trace_add]
  rw [←mul_assoc, ←mul_assoc C,trace_mul_cycle C T P]

/-- At one root, pairing each coefficient with the change in its Gram operator
gives half the trace difference of the two leading powers. -/
theorem trace_energy {I : Type*} [Fintype I] (C P test : I → (Matrix (Fin d) (Fin d) ℝ)) (X Y T : (Matrix (Fin d) (Fin d) ℝ))
    (root : X=∑ i, (C i*P i + P i*C i)) (syl : X*T+T*X=Y)
    (data : ∀ i, test i=P i*T+T*P i) :
    2*(∑ i, (C i*(test i-P i)).trace) = Y.trace-X.trace := by
  have work : (∑ i, (C i*test i).trace)=(X*T).trace := by
    rw [root,Finset.sum_mul,trace_sum]
    exact Finset.sum_congr rfl fun i _ => (data i) ▸ traced_anti (C i) (P i) T
  have base : X.trace=2*(∑ i, (C i*P i).trace) := by
    rw [root,trace_sum]
    simp only [trace_add, trace_mul_comm (P _) (C _), Finset.sum_add_distrib, two_mul]
  have target : Y.trace = 2*(X*T).trace := by rw [←syl,trace_add,trace_mul_comm T X,two_mul]
  simp only [mul_sub,trace_sub,Finset.sum_sub_distrib,work]
  linarith

theorem block_expand {L : Type*} [Fintype L] (A B : L → (Matrix (Fin d) (Fin d) ℝ)) (X Y P Q : (Matrix (Fin d) (Fin d) ℝ))
    (selfX : (∑ l,A l*X*A l)=P) (selfY : (∑ l,B l*Y*B l)=Q)
    (cross : (∑ l,A l*(X+Y)*B l)=P+Q)
    (cross' : (∑ l,B l*(X+Y)*A l)=P+Q) :
    (∑ l, (A l-B l)*(X+Y)*(A l-B l)) =
    ((∑ l,A l*Y*A l)-P) + ((∑ l,B l*X*B l)-Q) := by
  have expand (l : L) : (A l-B l)*(X+Y)*(A l-B l) =
      (A l*X*A l + A l*Y*A l) + (B l*X*B l+B l*Y*B l) -
      A l*(X+Y)*B l-B l*(X+Y)*A l := by noncomm_ring
  simp only [expand, Finset.sum_sub_distrib,Finset.sum_add_distrib,selfX,selfY,cross,cross']
  abel

theorem self_gram {L : Type*} [Fintype L] (A : L → (Matrix (Fin d) (Fin d) ℝ)) (X P : (Matrix (Fin d) (Fin d) ℝ))
    (dual : (∑ l, A l*(X+X)*A l)=P+P) : (∑ l,A l*X*A l)=P := by
  simp only [mul_add,add_mul,Finset.sum_add_distrib] at dual
  ext j k
  have h := congrArg (fun Z : (Matrix (Fin d) (Fin d) ℝ) => Z j k) dual
  simp only [Matrix.add_apply] at h
  linarith

end RootGram

namespace SymmetricPolynomialRoot
open Matrix
open scoped MatrixOrder
variable {d : ℕ}

/-- Pairing with a positive definite coefficient gives a nonnegative, faithful trace on
positive semidefinite matrices. -/
theorem faithful_trace {C P : M d} (hC : C.PosDef) (hP : P.PosSemidef) :
    0 ≤ (C*P).trace ∧ ((C*P).trace = 0 ↔ P = 0) := by
  obtain ⟨U,hu,rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hC.isStrictlyPositive
  rw [← trace_mul_cycle U P (star U)]
  have pos := hP.mul_mul_conjTranspose_same U
  refine ⟨pos.trace_nonneg, ?_⟩
  rw [show (U*P*star U).trace=0 ↔ U*P*star U=0 from pos.trace_eq_zero_iff]
  constructor
  · intro h
    have hu' : IsUnit (star U) := hu.star
    have left := hu'.mul_left_injective (show U*P*star U=0*star U by simpa using h)
    exact hu.mul_right_injective (show U*P=U*0 by simpa using left)
  · rintro rfl
    simp

/-- With positive definite middle factor, an adjoint sandwich vanishes only at the zero matrix. -/
theorem faithful_sandwich {W B : M d} (hW : W.PosDef) (h : Bᴴ*W*B=0) : B=0 := by
  have t : (W*(B*Bᴴ)).trace=0 := by
    rw [← mul_assoc, trace_mul_cycle W B Bᴴ,h,trace_zero]
  have zero := (faithful_trace hW (posSemidef_self_mul_conjTranspose B)).2.mp t
  exact trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [zero,trace_zero])

/-- Every factor vanishes when a weighted sum of its positive trace contributions is zero. -/
theorem zero_all_sandwiches {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (C : ι → M d) (W : M d) (B : (i : ι) → κ i → M d)
    (hC : ∀ i, (C i).PosDef) (hW : W.PosDef)
    (hz : ∑ i, (C i * ∑ k, (B i k)ᴴ * W * (B i k)).trace = 0) :
    ∀ i k, B i k = 0 := by
  intro i k
  let P (i : ι) := ∑ k, (B i k)ᴴ*W*(B i k)
  have terms (i : ι) (k : κ i) : 0 ≤ (B i k)ᴴ*W*(B i k) :=
    (hW.posSemidef.conjTranspose_mul_mul_same (B i k)).nonneg
  have hp (i : ι) : (P i).PosSemidef := (Finset.sum_nonneg fun k _ => terms i k).posSemidef
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (faithful_trace (hC j) (hp j)).1)).mp hz
  have zp := (faithful_trace (hC i) (hp i)).2.mp (each i (Finset.mem_univ _))
  have zf := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => terms i j)).mp zp
  exact faithful_sandwich hW (zf k (Finset.mem_univ _))

/-- Taking the positive n-th root recovers a positive definite matrix. -/
theorem posDef_pow_injective {X Y : M d} {n : ℕ}
    (hn : 0<n) (hx : X.PosDef) (hy : Y.PosDef) (eq : X^n=Y^n) : X=Y := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc X = (X ^ (n:ℝ)) ^ (n:ℝ)⁻¹ := (CFC.rpow_rpow_inv X _ hn' hx.isStrictlyPositive).symm
       _ = (Y ^ (n:ℝ)) ^ (n:ℝ)⁻¹ := by rw [CFC.rpow_natCast X n hx.posSemidef.nonneg,eq,CFC.rpow_natCast Y n hy.posSemidef.nonneg]
       _ = Y := CFC.rpow_rpow_inv Y _ hn' hy.isStrictlyPositive

end SymmetricPolynomialRoot

namespace RootGram
open Matrix
variable {d n : ℕ}

structure FactorData (n : ℕ) (X Y : (Matrix (Fin d) (Fin d) ℝ)) where
  A : Fin n → (Fin d ⊕ Fin d) → (Matrix (Fin d) (Fin d) ℝ)
  B : Fin n → (Fin d ⊕ Fin d) → (Matrix (Fin d) (Fin d) ℝ)
  TX : (Matrix (Fin d) (Fin d) ℝ)
  TY : (Matrix (Fin d) (Fin d) ℝ)
  hermA : ∀ i l, (A i l).IsHermitian
  hermB : ∀ i l, (B i l).IsHermitian
  commuteA : ∀ i l, Commute (A i l) (X^n)
  commuteB : ∀ i l, Commute (B i l) (Y^n)
  selfA : ∀ i, (∑ l,A i l*X^n*A i l) = X^i.val
  selfB : ∀ i, (∑ l,B i l*Y^n*B i l) = Y^i.val
  cross : ∀ i, (∑ l,A i l*(X^n+Y^n)*B i l) = X^i.val+Y^i.val
  crossRev : ∀ i, (∑ l,B i l*(X^n+Y^n)*A i l) = X^i.val+Y^i.val
  testA : ∀ i, (∑ l,A i l*Y^n*A i l) = X^i.val*TX + TX*X^i.val
  testB : ∀ i, (∑ l,B i l*X^n*B i l) = Y^i.val*TY + TY*Y^i.val
  sylX : X^n*TX+TX*X^n=Y^n
  sylY : Y^n*TY+TY*Y^n=X^n

end RootGram

namespace RootGram
open Matrix
variable {d n : ℕ}

private theorem spectral_power (X : (Matrix (Fin d) (Fin d) ℝ)) (hX : X.PosDef) (m : ℕ) :
    X^m = op hX.1.eigenvectorUnitary (fun j => (hX.1.eigenvalues j)^m) := by
  let U := hX.1.eigenvectorUnitary
  let x := hX.1.eigenvalues
  have spec : X = op U x := hX.1.spectral_theorem
  change X^m = op U (fun j => x j^m)
  rw [spec, op, ← map_pow, diagonal_pow]
  rfl

private theorem op_commutes (U : Matrix.unitaryGroup (Fin d) ℝ) (s t : Fin d → ℝ) :
    Commute (op U s) (op U t) := by
  apply Commute.map _ (Unitary.conjStarAlgAut ℝ _ U)
  change diagonal s * diagonal t = diagonal t * diagonal s
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext j
  exact mul_comm _ _

/-- All spectral and Sylvester factors needed to compare two roots in a common
trace inequality. Both matrices may have repeated eigenvalues. -/
theorem factor_data (X Y : Matrix (Fin d) (Fin d) ℝ) (hx : X.PosDef) (hy : Y.PosDef) :
    Nonempty (FactorData n X Y) := by
  classical
  let U := hx.1.eigenvectorUnitary
  let V := hy.1.eigenvectorUnitary
  let x := hx.1.eigenvalues
  let y := hy.1.eigenvalues
  let P (m : ℕ) (j : Fin d) := x j^m
  let Q (m : ℕ) (j : Fin d) := y j^m
  have xp (m : ℕ) : X^m = op U (P m) := spectral_power X hx m
  have yp (m : ℕ) : Y^m = op V (Q m) := spectral_power Y hy m
  have hp (j : Fin d) : 0 < P n j := pow_pos (hx.eigenvalues_pos j) _
  have hq (j : Fin d) : 0 < Q n j := pow_pos (hy.eigenvalues_pos j) _
  choose v hv using fun i : Fin n => joint_factors n i.val i.isLt x y hx.eigenvalues_pos hy.eigenvalues_pos
  let a (i : Fin n) (l : (Fin d ⊕ Fin d)) (j : Fin d) := v i l (Sum.inl j)
  let b (i : Fin n) (l : (Fin d ⊕ Fin d)) (j : Fin d) := v i l (Sum.inr j)
  have gram (i : Fin n) (s t : (Fin d ⊕ Fin d)) :
      (∑ l, v i l s * v i l t)*((Sum.elim x y s)^n + (Sum.elim x y t)^n)
      = (Sum.elim x y s)^i.val + (Sum.elim x y t)^i.val := by
    rw [hv]
    have h (z : (Fin d ⊕ Fin d)) : 0 < (Sum.elim x y z)^n := by
      cases z with | inl j => exact hp j | inr j => exact hq j
    exact div_mul_cancel₀ _ (add_pos (h s) (h t)).ne'
  refine ⟨{
    A := fun i l => op U (a i l)
    B := fun i l => op V (b i l)
    TX := syl U (P n) (Y^n)
    TY := syl V (Q n) (X^n)
    hermA := fun _ _ => op_hermitian _ _
    hermB := fun _ _ => op_hermitian _ _
    commuteA := fun i l => (xp n) ▸ op_commutes U (a i l) (P n)
    commuteB := fun i l => (yp n) ▸ op_commutes V (b i l) (Q n)
    selfA := ?_
    selfB := ?_
    cross := ?_
    crossRev := ?_
    testA := ?_
    testB := ?_
    sylX := ?_
    sylY := ?_
  }⟩
  · intro i
    rw [xp n, xp i]
    apply self_gram
    exact mixed U U _ _ _ _ (a i) (a i) fun j k => gram i (.inl j) (.inl k)
  · intro i
    rw [yp n, yp i]
    apply self_gram
    exact mixed V V _ _ _ _ (b i) (b i) fun j k => gram i (.inr j) (.inr k)
  · intro i
    rw [xp n, yp n, xp i, yp i]
    exact mixed U V _ _ _ _ (a i) (b i) fun j k => gram i (.inl j) (.inr k)
  · intro i
    rw [xp n, yp n, xp i, yp i, add_comm (op U (P n)), add_comm (op U (P i))]
    exact mixed V U _ _ _ _ (b i) (a i) fun j k => gram i (.inr j) (.inl k)
  · intro i
    rw [xp i]
    exact same_gram U _ _ (a i) (Y^n) fun j k => hv i (.inl j) (.inl k)
  · intro i
    rw [yp i]
    exact same_gram V _ _ (b i) (X^n) fun j k => hv i (.inr j) (.inr k)
  · rw [xp n]
    exact syl_eq U (P n) hp _
  · rw [yp n]
    exact syl_eq V (Q n) hq _

end RootGram

namespace RootGram
open Matrix OMA.S_mo_104645
open scoped MatrixOrder
variable {d n : ℕ}

private theorem left_identity {L : Type*} [Fintype L] (P : (Matrix (Fin d) (Fin d) ℝ)) (A : L → (Matrix (Fin d) (Fin d) ℝ))
    (comm : ∀ l, Commute (A l) P) (selfA : (∑ l,A l*P*A l)=1) :
    (∑ l,A l*A l)*P=1 := by
  rw [Finset.sum_mul,←selfA]
  apply Finset.sum_congr rfl
  intro l _
  exact (mul_assoc _ _ _).trans ((congrArg (A l * ·) (comm l).eq).trans (mul_assoc _ _ _).symm)

/-- Equality in the weighted Gram trace at degree zero identifies the leading powers. -/
theorem equal_of_factor_data (hn : 0<n) (C : Fin n → (Matrix (Fin d) (Fin d) ℝ)) {X Y : (Matrix (Fin d) (Fin d) ℝ)}
    (hC : ∀ i,(C i).PosDef) (hx : X.PosDef) (hy : Y.PosDef)
    (ex : G C X=0) (ey : G C Y=0) (D : FactorData n X Y) : X=Y := by
  let testX (i : Fin n) := ∑ l, D.A i l*Y^n*D.A i l
  let testY (i : Fin n) := ∑ l, D.B i l*X^n*D.B i l
  have workX := trace_energy C (fun i => X^i.val) testX (X^n) (Y^n) D.TX
    (sub_eq_zero.mp ex) D.sylX D.testA
  have workY := trace_energy C (fun i => Y^i.val) testY (Y^n) (X^n) D.TY
    (sub_eq_zero.mp ey) D.sylY D.testB
  let E (i : Fin n) l := D.A i l - D.B i l
  have expand (i : Fin n) :
      (∑ l,(E i l)ᴴ*(X^n+Y^n)*E i l) = (testX i-X^i.val)+(testY i-Y^i.val) := by
    have herm (l) := ((D.hermA i l).sub (D.hermB i l)).eq
    simp only [E,herm]
    exact block_expand (D.A i) (D.B i) (X^n) (Y^n) (X^i.val) (Y^i.val) (D.selfA i)
      (D.selfB i) (D.cross i) (D.crossRev i)
  have zero : ∑ i, (C i * ∑ l,(E i l)ᴴ*(X^n+Y^n)*E i l).trace = 0 := by
    simp only [expand]
    simp only [mul_add,trace_add,Finset.sum_add_distrib]
    linarith
  have px := (hx.posSemidef.pow n).posDef_iff_isUnit.mpr (hx.isUnit.pow n)
  have py := (hy.posSemidef.pow n).posDef_iff_isUnit.mpr (hy.isUnit.pow n)
  have vanish := SymmetricPolynomialRoot.zero_all_sandwiches C (X^n+Y^n) E hC (px.add py) zero
  let i : Fin n := ⟨0,hn⟩
  have idX := left_identity (X^n) (D.A i) (D.commuteA i) (by simpa [i] using D.selfA i)
  have idY := left_identity (Y^n) (D.B i) (D.commuteB i) (by simpa [i] using D.selfB i)
  have ab : D.B i=D.A i := funext fun l => (sub_eq_zero.mp (vanish i l)).symm
  rw [ab] at idY
  have u := IsUnit.of_mul_eq_one _ idX
  exact SymmetricPolynomialRoot.posDef_pow_injective hn hx hy (u.mul_right_injective (idX.trans idY.symm))

end RootGram

theorem OMA.solution : OMA.R_mo_104645_R1.H2 := by
  intro d n hd hn C hC _ X Y hX hY hGX hGY
  obtain ⟨D⟩ := RootGram.factor_data (n := n) X Y hX hY
  exact RootGram.equal_of_factor_data (by omega) C hC hX hY hGX hGY D
