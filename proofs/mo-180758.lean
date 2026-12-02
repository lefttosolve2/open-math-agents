import OMAStatements.S_mo_180758

namespace D8MatrixCurve
open OMA.S_mo_180758

lemma form_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x : Fin n → ℂ) :
    Form M (c • x)=Complex.normSq c*Form M x := by
  have he : star (c • x) ⬝ᵥ M.mulVec (c • x) =
      (Complex.normSq c : ℂ)*(star x ⬝ᵥ M.mulVec x) := by
    rw [Matrix.mulVec_smul,star_smul,smul_dotProduct,dotProduct_smul,smul_smul]
    simp only [smul_eq_mul,Complex.star_def,←Complex.normSq_eq_conj_mul_self]
  unfold Form
  rw [he]
  simp [Complex.mul_re]

lemma continuous_form {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Continuous (Form M) := by
  unfold Form Matrix.mulVec dotProduct
  fun_prop

lemma extend_nonneg (f : ℂ → ℝ) (hc : Continuous f) (h : ∀ z, z≠0 → 0 ≤ f z) :
    ∀ z, 0 ≤ f z := by
  intro z
  refine (dense_compl_singleton (0 : ℂ)).induction (P := fun w => 0 ≤ f w) ?_
    (isClosed_le continuous_const hc) z
  intro w hw
  exact h w (by simpa using hw)

lemma small (M : Matrix (Fin 2) (Fin 2) ℂ) (_hM : M.IsHermitian) : CurvePos M ↔ AllPos M := by
  constructor
  · intro h
    have hchart : ∀ z : ℂ, 0 ≤ Form M ![1,z] := by
      apply extend_nonneg
      · apply (continuous_form M).comp
        apply continuous_pi
        intro i
        fin_cases i <;> fun_prop
      · intro z hz
        have he : (fun i : Fin 2 => z^((i : ℕ)+1))=z • (![1,z] : Fin 2 → ℂ) := by
          ext i
          fin_cases i <;> simp [pow_two]
        have h0 := h z
        rw [he,form_smul] at h0
        exact nonneg_of_mul_nonneg_right h0 (Complex.normSq_pos.mpr hz)
    have hchart' : ∀ w : ℂ, 0 ≤ Form M ![w,1] := by
      apply extend_nonneg
      · apply (continuous_form M).comp
        apply continuous_pi
        intro i
        fin_cases i <;> fun_prop
      · intro w hw
        have he : (![w,1] : Fin 2 → ℂ)=w • (![1,w⁻¹] : Fin 2 → ℂ) := by
          ext i
          fin_cases i <;> simp [hw]
        rw [he,form_smul]
        exact mul_nonneg (Complex.normSq_nonneg w) (hchart w⁻¹)
    intro x
    by_cases hx : x 0=0
    · have he : x=(x 1) • (![0,1] : Fin 2 → ℂ) := by
        ext i
        fin_cases i <;> simp [hx]
      rw [he,form_smul]
      exact mul_nonneg (Complex.normSq_nonneg _) (hchart' 0)
    · have he : x=(x 0) • (![1,(x 1)/(x 0)] : Fin 2 → ℂ) := by
        ext i
        fin_cases i
        · simp
        · simp [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,hx]
      rw [he,form_smul]
      exact mul_nonneg (Complex.normSq_nonneg _) (hchart _)
  · intro h z
    exact h _

def bad : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,-1;0,2,0;-1,0,0]

lemma bad_hermitian : bad.IsHermitian := by
  change bad.conjTranspose=bad
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [bad,Matrix.conjTranspose_apply]

lemma bad_formula (z : ℂ) : Form bad (fun i : Fin 3 => z^((i : ℕ)+1)) =
    4*z.im^2*(z.re^2+z.im^2) := by
  norm_num [Form,bad,dotProduct,Matrix.mulVec,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,pow_succ,
    Complex.mul_re,Complex.mul_im,Complex.star_def]
  ring

lemma bad_curve : CurvePos bad := by
  intro z
  rw [bad_formula]
  positivity

lemma bad_not_all : ¬ AllPos bad := by
  intro h
  have hn := h (![1,0,1] : Fin 3 → ℂ)
  norm_num [Form,bad,dotProduct,Matrix.mulVec,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at hn

lemma witness : ∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.IsHermitian ∧ CurvePos M ∧ ¬ AllPos M :=
  ⟨bad,bad_hermitian,bad_curve,bad_not_all⟩

end D8MatrixCurve

theorem OMA.solution : type_of% @OMA.S_mo_180758.main :=
  ⟨D8MatrixCurve.small,D8MatrixCurve.witness⟩
