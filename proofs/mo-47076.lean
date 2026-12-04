import OMAStatements.S_mo_47076

open scoped Matrix.Norms.L2Operator BigOperators

namespace MatrixExample
universe u
abbrev Idx := ULift.{u} (Fin 3)
abbrev Mat := Matrix Idx.{u} Idx.{u} ℂ

def vec3 {R : Type*} (x y z : R) (i : Idx.{u}) : R :=
  if i.down.val = 0 then x else if i.down.val = 1 then y else z

def mat3 (a b c d e f g h i : ℂ) : Mat.{u} :=
  vec3 (vec3 a b c) (vec3 d e f) (vec3 g h i)

noncomputable def a : Mat.{u} := mat3 0 (4/5) 0 (4/5) 0 0 0 0 0
noncomputable def b : Mat.{u} := mat3 0 ⟨0, 1/5⟩ ⟨0, 3/5⟩ ⟨0, -1/5⟩ 0 0 ⟨0, -3/5⟩ 0 0
noncomputable def d : Idx.{u} → ℂ := vec3 (763/1000) (769/1000) (369/1000)
def p : Mat.{u} := mat3 1 0 0 0 0 1 0 1 0

lemma sumIdx {R : Type*} [AddCommMonoid R] (f : Idx.{u} → R) :
    ∑ i, f i = f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ := by
  rw [← Fintype.sum_equiv (Equiv.ulift.symm : Fin 3 ≃ Idx.{u}) (fun i => f ⟨i⟩) f (fun i => rfl)]
  exact Fin.sum_univ_three _

lemma a_sa : IsSelfAdjoint (a : Mat.{u}) := by
  change star a = a
  ext ⟨i⟩ ⟨j⟩
  simp only [Matrix.star_apply]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [a, mat3, vec3, Complex.div_re, Complex.div_im, Complex.normSq_apply]

lemma b_sa : IsSelfAdjoint (b : Mat.{u}) := by
  change star b = b
  ext ⟨i⟩ ⟨j⟩
  simp only [Matrix.star_apply]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [b, mat3, vec3]

lemma pp : star (p : Mat.{u}) * p = 1 := by
  ext ⟨i⟩ ⟨j⟩
  simp only [Matrix.mul_apply, sumIdx, Matrix.star_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num [p, mat3, vec3, Fin.ext_iff]

lemma explicit :
    (41/40 : ℂ) • ((a : Mat.{u}) * a + b * b) +
      (9/40 : ℂ) • ((-Complex.I) • (a * b) + Complex.I • (b * a)) =
    Matrix.diagonal d + (231/1000 : ℂ) • p := by
  ext ⟨i⟩ ⟨j⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, sumIdx]
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [a, b, mat3, vec3, d, p, Matrix.diagonal_apply, Fin.ext_iff,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]

lemma np : ‖(p : Mat.{u})‖ = 1 := by
  have h := CStarRing.norm_star_mul_self (x := (p : Mat.{u}))
  rw [pp, norm_one] at h
  nlinarith [norm_nonneg (p : Mat.{u})]

lemma entry {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (i j : n) :
    ‖M i j‖ ≤ ‖M‖ := by
  let x : EuclideanSpace ℂ n := PiLp.single 2 j 1
  have hx : ‖x‖ = 1 := by simp [x]
  have h := Matrix.l2_opNorm_mulVec M x
  rw [hx, mul_one] at h
  refine le_trans ?_ h
  have hi := PiLp.norm_apply_le ((EuclideanSpace.equiv n ℂ).symm (M.mulVec x.ofLp)) i
  change ‖(M.mulVec x.ofLp) i‖ ≤ _ at hi
  simpa [x, Matrix.mulVec_single_one, Matrix.col] using hi

lemma hyp : Real.cosh (Real.log (5/4)) = 41/40 ∧ Real.sinh (Real.log (5/4)) = 9/40 := by
  constructor <;>
    first | rw [Real.cosh_eq] | rw [Real.sinh_eq]
  all_goals rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5/4)]; norm_num

lemma dd : ‖Matrix.diagonal (d : Idx.{u} → ℂ)‖ ≤ 769/1000 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 769/1000)).2
  intro ⟨i⟩
  fin_cases i <;> norm_num [d, vec3, norm_div]

lemma diagonal_bad (s : ℝ) (w : ℂ) (hw : w = 1 ∨ w = -1) :
    ((Complex.ofReal (Real.cosh s) • ((a : Mat.{u}) * a + b * b) +
      Complex.ofReal (Real.sinh s) • (w • (a * b) + star w • (b * a))) : Mat.{u}) ⟨0⟩ ⟨0⟩ =
    Complex.ofReal (Real.cosh s * (26/25)) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, sumIdx]
  rcases hw with rfl | rfl <;>
    apply Complex.ext <;>
    norm_num [a, b, mat3, vec3, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]

lemma witness : ∃ (t : ℝ) (z : ℂ), ‖z‖ = 1 ∧
    ‖Complex.ofReal (Real.cosh t) • ((a : Mat.{u}) * a + b * b) +
      Complex.ofReal (Real.sinh t) • (z • (a * b) + star z • (b * a))‖ ≤ 1 := by
  refine ⟨Real.log (5/4), -Complex.I, by simp, ?_⟩
  rw [hyp.1, hyp.2]
  push_cast
  rw [show star (-Complex.I) = Complex.I by simp, explicit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, np, mul_one]
  have hd := dd.{u}
  norm_num [norm_div] at hd ⊢
  linarith
end MatrixExample

open MatrixExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47076.main) := by
  intro h
  obtain ⟨s, w, hw, hsw⟩ := @h Mat inferInstance a b a_sa b_sa witness
  have hb := entry _ (⟨0⟩ : Idx) ⟨0⟩ |>.trans hsw
  rw [diagonal_bad s w hw, Complex.norm_real, Real.norm_eq_abs] at hb
  have hs := Real.one_le_cosh s
  linarith [le_abs_self (Real.cosh s * (26/25))]
