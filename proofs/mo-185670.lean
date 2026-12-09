import OMAStatements.S_mo_185670

open OMA.S_mo_185670

namespace OMA.Aux185670

lemma dd {Y : ℂ → ℂ} (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (x : ℂ) : DifferentiableAt ℝ Y x :=
  hY.differentiable (by simp) x

noncomputable def conn (c : ℂ →L[ℝ] ℝ) (X Y : ℂ → ℂ) (x : ℂ) : ℂ :=
  fderiv ℝ Y x (X x) + c (X x) • (Complex.I * Y x)

lemma conn_smooth (c : ℂ →L[ℝ] ℝ) (X Y : ℂ → ℂ) (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) : ContDiff ℝ (⊤ : ℕ∞) (conn c X Y) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Y) :=
    hY.fderiv_right (by simp)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ Y x (X x)) := h1.clm_apply hX
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun x => c (X x) • (Complex.I * Y x)) :=
    (c.contDiff.comp hX).smul (contDiff_const.mul hY)
  exact h2.add h3

lemma conn_herm (c : ℂ →L[ℝ] ℝ) : IsHermConn (conn c) := by
  refine ⟨conn_smooth c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X X' Y hX hX' hY
    funext x
    simp only [conn, map_add, add_smul]
    abel
  · intro f X Y hf hX hY
    funext x
    simp only [conn, map_smul, smul_eq_mul, mul_smul, smul_add]
  · intro X Y Y' hX hY hY'
    funext x
    have : fderiv ℝ (fun w => Y w + Y' w) x = fderiv ℝ Y x + fderiv ℝ Y' x :=
      fderiv_fun_add (dd hY x) (dd hY' x)
    simp only [conn, this, add_apply, mul_add, smul_add]
    abel
  · intro f X Y hf hX hY
    funext x
    have : fderiv ℝ (fun w => (f w : ℝ) • Y w) x =
        f x • fderiv ℝ Y x + (fderiv ℝ f x).smulRight (Y x) :=
      fderiv_fun_smul (hf.differentiable (by simp) x) (dd hY x)
    simp only [conn, this, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_add]
    rw [mul_smul_comm, smul_comm (c (X x)) (f x)]
    abel
  · intro X Y Z hX hY hZ x
    rw [fderiv_inner_apply ℝ (dd hY x) (dd hZ x)]
    have hI : ∀ y z : ℂ, inner ℝ (Complex.I * y) z + inner ℝ y (Complex.I * z) = 0 := by
      intro y z
      simp [Complex.inner]
    have := hI (Y x) (Z x)
    simp only [conn, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    linear_combination (-(c (X x))) * this
  · intro X Y hX hY
    funext x
    have : fderiv ℝ (fun w => Complex.I * Y w) x = Complex.I • fderiv ℝ Y x :=
      fderiv_const_mul (dd hY x) Complex.I
    simp only [conn, this, smul_apply, smul_eq_mul]
    rw [mul_add, mul_smul_comm, mul_left_comm]

end OMA.Aux185670

open OMA.Aux185670 in
theorem OMA.solution : type_of% @OMA.S_mo_185670.main := by
  refine ⟨conn Complex.reCLM, conn 0, conn_herm _, conn_herm _, fun _ => 1, fun _ => 1,
    contDiff_const, contDiff_const, 0, ?_⟩
  simp [potential, conn]
  exact Complex.I_ne_zero.symm
