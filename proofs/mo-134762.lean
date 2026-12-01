import OMAStatements.S_mo_134762

open OMA.S_mo_134762

private lemma polynomialTest_iff_productAt {n : ℕ} (u v : Fin n → ℝ) (s : ℝ) :
    polynomialTest u v s ↔
      productAt u v ((s ^ 2 - 1) / (s ^ 2 + 1)) (2 * s / (s ^ 2 + 1)) <
        productAt u v 1 0 := by
  have hd : 0 < s ^ 2 + 1 := by positivity
  have hfactor (i : Fin n) :
      (1 - u i) * s ^ 2 - 2 * v i * s + (1 + u i) =
        (s ^ 2 + 1) * (1 - (u i * ((s ^ 2 - 1) / (s ^ 2 + 1)) +
          v i * (2 * s / (s ^ 2 + 1)))) := by
    field_simp [hd.ne']
    ring
  unfold polynomialTest productAt
  simp only [hfactor, Finset.prod_mul_distrib, Fin.prod_const]
  exact mul_lt_mul_iff_right₀ (pow_pos hd n)

theorem OMA.solution : type_of% @OMA.S_mo_134762.main := by
  intro n _ u v _ _
  constructor
  · intro h s
    have hd : 0 < s ^ 2 + 1 := by positivity
    apply (polynomialTest_iff_productAt u v s).2
    apply h
    · field_simp [hd.ne']
      ring
    · left
      intro hx
      linarith only [(div_eq_iff hd.ne').1 hx]
  · intro h x y hcircle hpunctured
    have hx : x ≠ 1 := by
      intro heq
      have hy : y = 0 := sq_eq_zero_iff.mp (by simpa [heq] using hcircle)
      exact hpunctured.elim (fun h => h heq) (fun h => h hy)
    have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    let s := y / (1 - x)
    have hs : s * (1 - x) = y := div_mul_cancel₀ _ hne
    have hd : 0 < s ^ 2 + 1 := by positivity
    have hdenom : (s ^ 2 + 1) * (1 - x) = 2 := by
      apply mul_right_cancel₀ hne
      calc
        (s ^ 2 + 1) * (1 - x) * (1 - x) = (s * (1 - x)) ^ 2 + (1 - x) ^ 2 := by ring
        _ = 2 * (1 - x) := by
          rw [hs]
          nlinarith only [hcircle]
    have hparamX : (s ^ 2 - 1) / (s ^ 2 + 1) = x := by
      apply (div_eq_iff hd.ne').2
      linear_combination hdenom
    have hparamY : 2 * s / (s ^ 2 + 1) = y := by
      apply (div_eq_iff hd.ne').2
      calc
        2 * s = ((s ^ 2 + 1) * (1 - x)) * s := by rw [hdenom]
        _ = (s * (1 - x)) * (s ^ 2 + 1) := by ring
        _ = y * (s ^ 2 + 1) := by rw [hs]
    simpa only [hparamX, hparamY] using (polynomialTest_iff_productAt u v s).1 (h s)
