import OMAStatements.S_mo_392511

open OMA.S_mo_392511

noncomputable section

private def badW : Form :=
  LinearMap.mk₂ ℝ
    (fun x y : V =>
      x.1.re * y.1.im - x.1.im * y.1.re +
        (x.2.re * y.2.im - x.2.im * y.2.re))
    (by
      intro x₁ x₂ y
      simp
      ring)
    (by
      intro c x y
      simp [Complex.real_smul, smul_eq_mul]
      ring)
    (by
      intro x y₁ y₂
      simp
      ring)
    (by
      intro c x y
      simp [Complex.real_smul, smul_eq_mul]
      ring)

private def badMap (t : ℂ) : V →ₗ[ℝ] V where
  toFun x := (x.1 + t * (starRingEnd ℂ) x.2, x.2)
  map_add' x y := by
    apply Prod.ext
    · simp [mul_add]
      ring
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · simp [Complex.real_smul]
      ring
    · simp [Complex.real_smul]

private def badFrame (t : ℂ) : Frame where
  toFun x := badMap t x
  invFun x := badMap (-t) x
  left_inv := by
    intro x
    apply Prod.ext
    · simp [badMap]
    · rfl
  right_inv := by
    intro x
    apply Prod.ext
    · simp [badMap]
    · rfl
  map_add' := fun x y => (badMap t).map_add' x y
  map_smul' := fun c x => (badMap t).map_smul' c x

private lemma badFrame_apply (t : ℂ) (x : V) :
    badFrame t x = (x.1 + t * (starRingEnd ℂ) x.2, x.2) := by
  rfl

private lemma badFrame_symm_apply (t : ℂ) (x : V) :
    (badFrame t).symm x = (x.1 - t * (starRingEnd ℂ) x.2, x.2) := by
  apply Prod.ext
  · simp [badFrame, badMap, sub_eq_add_neg]
  · rfl

private lemma badFrame_zero_symm (x : V) : (badFrame 0).symm x = x := by
  apply Prod.ext
  · simp [badFrame, badMap]
  · rfl

private lemma badW_self (x : V) : badW x x = 0 := by
  simp [badW]
  ring

private lemma badW_commutes (x y : V) :
    badW (Complex.I • x) (Complex.I • y) = badW x y := by
  simp [badW, smul_eq_mul, Complex.mul_re, Complex.mul_im]
  ring

private lemma badW_self_I (x : V) :
    badW x (Complex.I • x) =
      (x.1.re * x.1.re + x.1.im * x.1.im) +
        (x.2.re * x.2.re + x.2.im * x.2.im) := by
  simp [badW, smul_eq_mul, Complex.mul_re, Complex.mul_im]

private lemma bad_kahler_zero : KahlerAt (badFrame 0) badW := by
  constructor
  · intro x y
    simp only [badFrame_zero_symm]
    exact badW_commutes x y
  · intro x hx
    simp only [badFrame_zero_symm]
    rw [badW_self_I]
    have hx' : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
      by_contra h'
      apply hx
      apply Prod.ext
      · by_contra h1
        exact h' (Or.inl h1)
      · by_contra h2
        exact h' (Or.inr h2)
    rcases hx' with h1 | h2
    · have hpos : 0 < x.1.re * x.1.re + x.1.im * x.1.im := by
        simpa only [Complex.normSq_apply] using (Complex.normSq_pos.mpr h1)
      have hnonneg : 0 ≤ x.2.re * x.2.re + x.2.im * x.2.im :=
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      linarith
    · have hpos : 0 < x.2.re * x.2.re + x.2.im * x.2.im := by
        simpa only [Complex.normSq_apply] using (Complex.normSq_pos.mpr h2)
      have hnonneg : 0 ≤ x.1.re * x.1.re + x.1.im * x.1.im :=
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      linarith

private lemma badFrame_differentiable (x : V) :
    DifferentiableOn ℂ (fun t => badFrame t x) (Metric.ball 0 1) := by
  have h : Differentiable ℂ
      (fun t : ℂ => (x.1 + t * (starRingEnd ℂ) x.2, x.2)) := by
    fun_prop
  simpa only [badFrame_apply] using h.differentiableOn

private lemma badFrame_not_kahler {s : ℝ} (hs : s ≠ 0) :
    ¬ KahlerAt (badFrame (s : ℂ)) badW := by
  intro h
  have heq := h.1 ((0 : ℂ), (1 : ℂ)) (Complex.I, (0 : ℂ))
  simp only [badFrame_symm_apply] at heq
  norm_num [badW, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im] at heq
  have hs0 : s = 0 := by
    linarith
  exact hs hs0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392511.main) := by
  intro h
  obtain ⟨r, hr, hsmall⟩ :=
    h badFrame badFrame_differentiable badW badW_self bad_kahler_zero
  let s : ℝ := min r 1 / 2
  have hmin : 0 < min r 1 := lt_min hr zero_lt_one
  have hs : 0 < s := by
    dsimp [s]
    exact div_pos hmin (by norm_num)
  have hsr : s < r := by
    have hle := min_le_left r 1
    dsimp [s]
    nlinarith
  have hs1 : s < 1 := by
    have hle := min_le_right r 1
    dsimp [s]
    nlinarith
  have hnorm : ‖(s : ℂ)‖ = s := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  exact badFrame_not_kahler (ne_of_gt hs)
    (hsmall (s : ℂ) (by simpa only [hnorm] using hs)
      (by simpa only [hnorm] using hsr) (by simpa only [hnorm] using hs1))

end
