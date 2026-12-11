import OMAStatements.S_mo_235774

open OMA.S_mo_235774 MeasureTheory

private lemma gradComponent_sq1 (x : ℝ × ℝ) :
    gradComponent (fun p : ℝ × ℝ => p.1 ^ 2) 0 x = 2 * x.1 ∧
    gradComponent (fun p : ℝ × ℝ => p.1 ^ 2) 1 x = 0 := by
  constructor
  · simp only [gradComponent, ↓reduceIte]
    exact (by simpa using hasDerivAt_pow 2 x.1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x.1) x.1).deriv
  · simp [gradComponent]

private lemma gradComponent_neg_sq1 (x : ℝ × ℝ) :
    gradComponent (fun p : ℝ × ℝ => -(p.1 ^ 2)) 0 x = -(2 * x.1) ∧
    gradComponent (fun p : ℝ × ℝ => -(p.1 ^ 2)) 1 x = 0 := by
  constructor
  · simp only [gradComponent, ↓reduceIte]
    exact (by simpa using (hasDerivAt_pow 2 x.1).fun_neg : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * x.1)) x.1).deriv
  · simp [gradComponent]

private lemma gradComponent_x1 (x : ℝ × ℝ) :
    gradComponent (fun p : ℝ × ℝ => p.1) 0 x = 1 ∧
    gradComponent (fun p : ℝ × ℝ => p.1) 1 x = 0 := by
  constructor <;> simp [gradComponent]

private lemma gradComponent_zero (i : Fin 2) (x : ℝ × ℝ) :
    gradComponent (fun _ : ℝ × ℝ => (0 : ℝ)) i x = 0 := by
  fin_cases i <;> simp [gradComponent]

theorem OMA.solution : type_of% @OMA.S_mo_235774.main := by
  constructor
  · refine ⟨fun p => p.1 ^ 2, fun p => -(p.1 ^ 2), contDiff_fst.pow 2, (contDiff_fst.pow 2).neg, ?_, ?_⟩
    · intro x; ext i j; simp only [structureTensor]; congr 1; ext z
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, (gradComponent_sq1 _).1, (gradComponent_sq1 _).2,
          (gradComponent_neg_sq1 _).1, (gradComponent_neg_sq1 _).2] <;> ring
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hessian]
      have hf0 : gradComponent (fun p : ℝ × ℝ => p.1 ^ 2) 0 = fun p => 2 * p.1 := funext fun p => (gradComponent_sq1 p).1
      have hf1 : gradComponent (fun p : ℝ × ℝ => p.1 ^ 2) 1 = fun _ => 0 := funext fun p => (gradComponent_sq1 p).2
      have hg0 : gradComponent (fun p : ℝ × ℝ => -(p.1 ^ 2)) 0 = fun p => -(2 * p.1) := funext fun p => (gradComponent_neg_sq1 p).1
      have hg1 : gradComponent (fun p : ℝ × ℝ => -(p.1 ^ 2)) 1 = fun _ => 0 := funext fun p => (gradComponent_neg_sq1 p).2
      rw [hf0, hf1, hg0, hg1]
      have h1 : gradComponent (fun p : ℝ × ℝ => 2 * p.1) 0 0 = 2 := by
        simp only [gradComponent, ↓reduceIte]
        exact (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2 : HasDerivAt (fun t : ℝ => 2 * t) 2 0).deriv
      have h2 : gradComponent (fun p : ℝ × ℝ => -(2 * p.1)) 0 0 = -2 := by
        simp only [gradComponent, ↓reduceIte]
        exact (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_neg : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) 0).deriv
      rw [h1, h2, gradComponent_zero]; norm_num
  · refine ⟨fun _ => 0, fun p => p.1, contDiff_const, contDiff_fst, ?_, ?_⟩
    · intro x; ext i j; simp only [hessian]
      have h0 : gradComponent (fun _ : ℝ × ℝ => (0 : ℝ)) j = fun _ => 0 := funext fun p => gradComponent_zero j p
      rw [h0, gradComponent_zero]
      fin_cases j <;> dsimp only
      · have hg0 : gradComponent (fun p : ℝ × ℝ => p.1) 0 = fun _ => 1 := funext fun p => (gradComponent_x1 p).1
        change 0 = gradComponent (gradComponent (fun p : ℝ × ℝ => p.1) 0) i x; rw [hg0]; fin_cases i <;> simp [gradComponent]
      · have hg1 : gradComponent (fun p : ℝ × ℝ => p.1) 1 = fun _ => 0 := funext fun p => (gradComponent_x1 p).2
        change 0 = gradComponent (gradComponent (fun p : ℝ × ℝ => p.1) 1) i x; rw [hg1, gradComponent_zero]
    · simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, structureTensor]
      have hf0 : ∀ z, gradComponent (fun _ : ℝ × ℝ => (0 : ℝ)) 0 (0 - z) = 0 := fun z => gradComponent_zero 0 _
      have hf1 : ∀ z, gradComponent (fun _ : ℝ × ℝ => (0 : ℝ)) 1 (0 - z) = 0 := fun z => gradComponent_zero 1 _
      have hg0 : ∀ z, gradComponent (fun p : ℝ × ℝ => p.1) 0 (0 - z) = 1 := fun z => (gradComponent_x1 _).1
      have hg1 : ∀ z, gradComponent (fun p : ℝ × ℝ => p.1) 1 (0 - z) = 0 := fun z => (gradComponent_x1 _).2
      simp only [hf0, hf1, hg0, hg1, mul_zero, mul_one, integral_zero, add_zero]
      have hgauss : (∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) = Real.pi := by
        have h1 : (∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) =
            ∫ z : ℝ × ℝ, Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2) ∂(volume.prod volume) := by
          change (∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) ∂(volume.prod volume)) = _
          congr 1; ext ⟨a, b⟩; rw [← Real.exp_add]; ring_nf
        rw [h1, MeasureTheory.integral_prod_mul (f := fun a : ℝ => Real.exp (-1 * a ^ 2))
          (g := fun b : ℝ => Real.exp (-1 * b ^ 2)), integral_gaussian]
        simp [Real.mul_self_sqrt (le_of_lt Real.pi_pos)]
      rw [hgauss]
      exact ne_of_lt Real.pi_pos
