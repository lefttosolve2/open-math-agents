import OMAStatements.S_mo_165452
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The full quantitative estimate in MathOverflow165452 follows from orthogonal
projection and the Rayleigh-quotient characterization of the Euclidean
operator norm. For y=Sx and z=Pᵀy, put t=xᵀEx=||y||²-||z||². Then
0≤t≤||E||||x||² and
|xᵀT x|≤t+||F||||z||²≤(||E||+||F||(1-||E||))||x||².

The source already contains jarauh's weaker strict-contraction argument:
https://mathoverflow.net/a/165650
We use the same orthogonal decomposition to obtain the requested numerical
bound. The Rayleigh characterization and elementary operator-norm facts
are existing Mathlib results; no new research theorem or first-ever
formalization is claimed.
-/

open Matrix WithLp
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace MO165452
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

noncomputable def quad (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  x ⬝ᵥ A *ᵥ x

lemma abs_quad_le (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    |quad A x| ≤ ‖A‖ * ‖x‖ ^ 2 := by
  rw [quad, ← Matrix.inner_toEuclideanCLM]
  calc
    |⟪x, Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x⟫| ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A x‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A).le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ ^ 2 := by rw [← Matrix.cstar_norm_def]; ring

lemma norm_le_of_quad (A : Matrix n n ℝ) (hA : A.IsHermitian) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ x : EuclideanSpace ℝ n, |quad A x| ≤ c * ‖x‖ ^ 2) :
    ‖A‖ ≤ c := by
  rw [Matrix.cstar_norm_def,
    ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx] using hc
  have hn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    abs_div, abs_of_pos hn, div_le_iff₀ hn]
  simpa only [RCLike.re_to_real, real_inner_comm, Matrix.inner_toEuclideanCLM, quad] using h x

omit [DecidableEq n] in
lemma dot_self_norm (x : EuclideanSpace ℝ n) : x ⬝ᵥ x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, pow_two]

omit [DecidableEq n] [DecidableEq m] in
lemma quad_congr (S : Matrix m n ℝ) (T : Matrix m m ℝ) (x : EuclideanSpace ℝ n) :
    quad (Sᵀ * T * S) x = quad T (toLp 2 (S *ᵥ x)) := by
  simp only [quad, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

lemma quad_projection (P : Matrix n m ℝ) (y : EuclideanSpace ℝ n) :
    quad (1 - P * Pᵀ) y = ‖y‖ ^ 2 - ‖toLp 2 (Pᵀ *ᵥ y)‖ ^ 2 := by
  simp only [quad, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    ← Matrix.mulVec_mulVec]
  rw [dot_self_norm]
  congr 1
  rw [← Matrix.transpose_transpose P, Matrix.dotProduct_transpose_mulVec]
  exact dot_self_norm (toLp 2 (Pᵀ *ᵥ y))

lemma projection_posSemidef (P : Matrix n m ℝ) (hP : Pᵀ * P = 1) :
    (1 - P * Pᵀ).PosSemidef := by
  have hPP : (P * Pᵀ) * (P * Pᵀ) = P * Pᵀ := by
    calc
      (P * Pᵀ) * (P * Pᵀ) = P * (Pᵀ * P) * Pᵀ := by simp [Matrix.mul_assoc]
      _ = P * Pᵀ := by rw [hP, Matrix.mul_one]
  have hQ : (1 - P * Pᵀ)ᵀ * (1 - P * Pᵀ) = 1 - P * Pᵀ := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, sub_mul, mul_sub, one_mul, mul_one, hPP,
      sub_self, sub_zero]
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - P * Pᵀ)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hQ] using hp

omit [DecidableEq n] in
lemma quad_add (A B : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    quad (A + B) x = quad A x + quad B x := by
  simp only [quad, Matrix.add_mulVec, dotProduct_add]

lemma quad_perturb (P : Matrix n m ℝ) (F : Matrix m m ℝ)
    (y : EuclideanSpace ℝ n) :
    quad (1 - P * (1 - F) * Pᵀ) y =
      quad (1 - P * Pᵀ) y + quad F (toLp 2 (Pᵀ *ᵥ y)) := by
  have hmat : 1 - P * (1 - F) * Pᵀ = (1 - P * Pᵀ) + P * F * Pᵀ := by
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    abel
  rw [hmat, quad_add]
  congr 1
  simpa only [Matrix.transpose_transpose] using quad_congr Pᵀ F y

lemma main_bound (S : Matrix n n ℝ) (P : Matrix n m ℝ) (F : Matrix m m ℝ)
    (hS : ‖S‖ ≤ 1) (hP : Pᵀ * P = 1) (hF : F.IsHermitian) (hf : ‖F‖ < 1)
    (he : ‖Sᵀ * (1 - P * Pᵀ) * S‖ < 1) :
    ‖Sᵀ * (1 - P * (1 - F) * Pᵀ) * S‖ ≤
      ‖Sᵀ * (1 - P * Pᵀ) * S‖ + ‖F‖ * (1 - ‖Sᵀ * (1 - P * Pᵀ) * S‖) := by
  let E := Sᵀ * (1 - P * Pᵀ) * S
  let T := Sᵀ * (1 - P * (1 - F) * Pᵀ) * S
  have hE : E.PosSemidef := by
    simpa only [E, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (projection_posSemidef P hP).conjTranspose_mul_mul_same S
  have hT : T.IsHermitian := by
    have hp := Matrix.isHermitian_mul_mul_conjTranspose P (Matrix.isHermitian_one.sub hF)
    have ht := Matrix.isHermitian_conjTranspose_mul_mul S (Matrix.isHermitian_one.sub hp)
    simpa only [T, Matrix.conjTranspose_eq_transpose_of_trivial] using ht
  change ‖T‖ ≤ ‖E‖ + ‖F‖ * (1 - ‖E‖)
  apply norm_le_of_quad T hT
  · exact add_nonneg (norm_nonneg E) (mul_nonneg (norm_nonneg F) (sub_nonneg.mpr he.le))
  intro x
  let y : EuclideanSpace ℝ n := toLp 2 (S *ᵥ x)
  let z : EuclideanSpace ℝ m := toLp 2 (Pᵀ *ᵥ y)
  have heq : quad E x = ‖y‖ ^ 2 - ‖z‖ ^ 2 := by
    dsimp only [E, y, z]
    rw [quad_congr, quad_projection]
  have htq : quad T x = quad E x + quad F z := by
    dsimp only [T, E, y, z]
    rw [quad_congr, quad_perturb, quad_congr]
  have hq0 : 0 ≤ quad E x := by
    simpa only [quad, star_trivial] using hE.dotProduct_mulVec_nonneg x
  have hqbound : quad E x ≤ ‖E‖ * ‖x‖ ^ 2 :=
    (le_abs_self _).trans (abs_quad_le E x)
  have hy : ‖y‖ ≤ ‖x‖ := by
    calc
      ‖y‖ ≤ ‖S‖ * ‖x‖ := S.l2_opNorm_mulVec x
      _ ≤ ‖x‖ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hS (norm_nonneg x)
  have hysq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hy
  calc
    |quad T x| = |quad E x + quad F z| := congrArg abs htq
    _ ≤ |quad E x| + |quad F z| := abs_add_le _ _
    _ = quad E x + |quad F z| := by rw [abs_of_nonneg hq0]
    _ ≤ quad E x + ‖F‖ * ‖z‖ ^ 2 := add_le_add le_rfl (abs_quad_le F z)
    _ = ‖F‖ * ‖y‖ ^ 2 + (1 - ‖F‖) * quad E x := by rw [heq]; ring
    _ ≤ ‖F‖ * ‖x‖ ^ 2 + (1 - ‖F‖) * (‖E‖ * ‖x‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hysq (norm_nonneg F))
        (mul_le_mul_of_nonneg_left hqbound (sub_nonneg.mpr hf.le))
    _ = (‖E‖ + ‖F‖ * (1 - ‖E‖)) * ‖x‖ ^ 2 := by ring

end MO165452

theorem OMA.solution : type_of% @OMA.S_mo_165452.main := by
  intro n m _hmn S P F hS hP hF hf
  dsimp only
  intro he
  have hb := MO165452.main_bound S P F hS hP hF hf he
  refine ⟨hb, hb.trans_lt ?_⟩
  have hp := mul_pos (sub_pos.mpr he) (sub_pos.mpr hf)
  nlinarith
