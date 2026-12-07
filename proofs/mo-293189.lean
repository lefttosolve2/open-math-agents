import OMAStatements.S_mo_293189
import Mathlib
open Real

open Matrix OMA.S_mo_293189

lemma det_id {n : ℕ} (s : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) :
    (cm s).det = (-1 : ℝ)^(n+1) * (reduced s).det := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let B : Matrix (Fin 2) (Fin n) ℝ := fun i j => if i = 0 then 1 else s none (some j)
  let C : Matrix (Fin n) (Fin 2) ℝ := fun i j => if j = 0 then 1 else s (some i) none
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j => s (some i) (some j)
  change (fromBlocks A B C D).det = _
  have ha : A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Matrix.one_apply]
  have hd : A.det = -1 := by norm_num [A, det_fin_two]
  have he : D - C * (A * B) = (-1 : ℝ) • reduced s := by
    apply ext
    intro i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [A, B, C, D, reduced, Matrix.smul_apply]
    ring
  have hh := congrArg det (show fromBlocks A (0 : Matrix (Fin 2) (Fin n) ℝ) 0 1 * fromBlocks A B C D = fromBlocks 1 (A * B) C D by
    rw [fromBlocks_multiply]
    simp [ha])
  rw [det_mul, det_fromBlocks_zero₂₁, hd, det_one,
    mul_one, det_fromBlocks_one₁₁, he, det_smul,
    Fintype.card_fin] at hh
  rw [pow_succ]
  nlinarith [hh]

lemma gram_id {n : ℕ} (p : Option (Fin n) → EuclideanSpace ℝ (Fin n)) :
    reduced (squaredSides p) = (2 : ℝ) • edgeGram p := by
  apply ext
  intro i j
  simp only [reduced, squaredSides, Matrix.smul_apply, smul_eq_mul, edgeGram,
    dist_comm (p none) (p (some j)), dist_eq_norm]
  rw [show p (some i) - p (some j) = (p (some i) - p none) - (p (some j) - p none) by abel]
  rw [norm_sub_sq_real (p (some i) - p none) (p (some j) - p none)]
  ring

lemma gram_nonneg {n : ℕ} (p : Option (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ (edgeGram p).det := by
  let X : Matrix (Fin n) (Fin n) ℝ := fun i k => (p (some i) - p none) k
  have h : edgeGram p = X * X.transpose := by
    apply ext
    intro i j
    rw [Matrix.mul_apply]
    change edgeGram p i j = ∑ k, X i k * X j k
    simp only [edgeGram, PiLp.inner_apply, X, RCLike.inner_apply,
      conj_trivial, mul_comm]
  rw [h, det_mul, det_transpose]
  exact mul_self_nonneg _

theorem OMA.solution : type_of% @OMA.S_mo_293189.main := by
  intro n
  refine ⟨?_, det_id, ?_⟩
  · simp only [denseCost]
    have h : n*n ≤ (n+1)*(n+1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · intro p q
    rw [gram_id, gram_id, det_smul, det_smul, Fintype.card_fin]
    rw [mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ n)]
    unfold vol
    rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n.factorial)]
    exact sqrt_lt_sqrt_iff (gram_nonneg p)
