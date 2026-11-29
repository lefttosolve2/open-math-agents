import OMAStatements.S_mo_339067
import Mathlib

open scoped Kronecker

namespace OMA.Aux339067

abbrev M (n : ℕ) := Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ

/-- The flip matrix. -/
noncomputable def F (n : ℕ) : M n := Matrix.of fun p q => if q = p.swap then (1 : ℂ) else 0

lemma F_mul {n : ℕ} (A : M n) (p q) : (F n * A) p q = A p.swap q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p.swap]
  · simp [F]
  · intro b _ hb
    simp [F, hb]
  · simp

lemma mul_F {n : ℕ} (A : M n) (p q) : (A * F n) p q = A p q.swap := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q.swap]
  · simp [F]
  · intro b _ hb
    have : ¬ q = b.swap := by
      intro h
      apply hb
      rw [h]
      simp
    simp [F, this]
  · simp

lemma F_sq (n : ℕ) : F n * F n = 1 := by
  ext p q
  rw [F_mul]
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  simp only [F, Matrix.of_apply, Prod.swap_prod_mk, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2, eq_comm]

lemma F_star (n : ℕ) : star (F n) = F n := by
  ext p q
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  simp only [F, Matrix.star_apply, Matrix.of_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h1 : p1 = q2 <;> by_cases h2 : p2 = q1 <;> simp [h1, h2, eq_comm]

/-- `x + y F`. -/
noncomputable def W (n : ℕ) (x y : ℂ) : M n := x • (1 : M n) + y • F n

lemma W_mul (n : ℕ) (x y : ℂ) (h : x * x - y * y = 1) : W n x y * W n x (-y) = 1 := by
  unfold W
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, F_sq,
    smul_add, smul_smul]
  have : (x * x + -y * y) = 1 := by linear_combination h
  calc (x * x) • (1 : M n) + (x * y) • F n + ((-y * x) • F n + (-y * y) • (1 : M n))
      = (x * x + -y * y) • (1 : M n) := by module
    _ = 1 := by rw [this, one_smul]

lemma W_star (n : ℕ) (x y : ℂ) : star (W n x y) = W n (star x) (star y) := by
  unfold W
  rw [star_add, star_smul, star_smul, star_one, F_star]

noncomputable def cc (t : ℝ) : ℂ := ((Real.cos (Real.pi * t / 2) : ℝ) : ℂ)
noncomputable def ss (t : ℝ) : ℂ := Complex.I * ((Real.sin (Real.pi * t / 2) : ℝ) : ℂ)

lemma cs (t : ℝ) : cc t * cc t - ss t * ss t = 1 := by
  unfold cc ss
  have h := Real.cos_sq_add_sin_sq (Real.pi * t / 2)
  have h' : ((Real.cos (Real.pi * t / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (Real.pi * t / 2) : ℝ) : ℂ) ^ 2
      = 1 := by exact_mod_cast h
  linear_combination h' + (-((Real.sin (Real.pi * t / 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq

lemma cs' (t : ℝ) : cc t * cc t - (-ss t) * (-ss t) = 1 := by
  have := cs t
  linear_combination this

lemma star_cc (t : ℝ) : star (cc t) = cc t := by
  unfold cc
  simp only [Complex.star_def, Complex.conj_ofReal]

lemma star_ss (t : ℝ) : star (ss t) = -ss t := by
  unfold ss
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

noncomputable def U (n : ℕ) (t : ℝ) : M n := W n (cc t) (ss t)
noncomputable def V (n : ℕ) (t : ℝ) : M n := W n (cc t) (-ss t)

lemma UV (n : ℕ) (t : ℝ) : U n t * V n t = 1 := W_mul n _ _ (cs t)
lemma VU (n : ℕ) (t : ℝ) : V n t * U n t = 1 := by
  have := W_mul n (cc t) (-ss t) (cs' t)
  rwa [neg_neg] at this
lemma star_U (n : ℕ) (t : ℝ) : star (U n t) = V n t := by
  unfold U V
  rw [W_star, star_cc, star_ss]
lemma star_V (n : ℕ) (t : ℝ) : star (V n t) = U n t := by
  unfold U V
  rw [W_star, star_cc, star_neg, star_ss, neg_neg]

lemma cont_U (n : ℕ) : Continuous (U n) := by
  unfold U W cc ss
  fun_prop

lemma cont_V (n : ℕ) : Continuous (V n) := by
  unfold V W cc ss
  fun_prop

/-- The homotopy. -/
noncomputable def al (n : ℕ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ where
  toFun a := U n t * (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * V n t
  map_one' := by
    rw [Matrix.one_kronecker_one, mul_one, UV]
  map_mul' a b := by
    have h : (a * b) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
        = a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) * b ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← Matrix.mul_kronecker_mul, mul_one]
    rw [h]
    calc U n t * (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) * b ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * V n t
        = U n t * a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) * 1
            * b ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) * V n t := by
          simp only [mul_one, mul_assoc]
      _ = _ := by
          rw [← VU n t]
          simp only [mul_assoc]
  map_zero' := by
    rw [Matrix.zero_kronecker, mul_zero, zero_mul]
  map_add' a b := by
    rw [Matrix.add_kronecker, mul_add, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker,
      Matrix.one_kronecker_one, mul_smul_comm, smul_mul_assoc, mul_one, UV]
  map_star' a := by
    change U n t * ((star a) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * V n t
      = star (U n t * (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * V n t)
    rw [star_mul, star_mul, star_U, star_V, mul_assoc]
    congr 2
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]

lemma al_apply (n : ℕ) (t : ℝ) (a : Matrix (Fin n) (Fin n) ℂ) :
    al n t a = U n t * (a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * V n t := rfl

lemma W_zero (n : ℕ) : W n 1 0 = 1 := by simp [W]

end OMA.Aux339067

open OMA.Aux339067 in
theorem OMA.solution : type_of% @OMA.S_mo_339067.main := by
  intro n
  refine ⟨al n, ?_, ?_, ?_⟩
  · intro a
    simp only [al_apply]
    exact ((cont_U n).mul continuous_const).mul (cont_V n)
  · intro a
    have hc : cc 0 = 1 := by simp [cc]
    have hs : ss 0 = 0 := by simp [ss]
    rw [al_apply, U, V, hc, hs, neg_zero, W_zero, one_mul, mul_one]
  · intro a
    have hc : cc 1 = 0 := by simp [cc]
    have hs : ss 1 = Complex.I := by simp [ss]
    rw [al_apply, U, V, hc, hs]
    unfold W
    simp only [zero_smul, zero_add]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    have : Complex.I * -Complex.I = 1 := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [this, one_smul]
    ext p q
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    rw [mul_F, F_mul]
    simp only [Prod.swap_prod_mk, Matrix.kronecker_apply]
    rw [mul_comm]
