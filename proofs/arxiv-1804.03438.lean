import OMAStatements.S_arxiv_1804_03438

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03438.main := by
  intro H _ _ _ T f A B hA hB hframe
  let U (n : ℤ) : H →L[ℂ] H := ↑(T ^ n)
  have hU (i j : ℤ) (x : H) : U i (U j x) = U (i + j) x := by
    simp [U, zpow_add]
  let energy (x : H) := ∑' j : ℤ, ‖⟪x, U j f⟫_ℂ‖ ^ 2
  have henergy (n : ℤ) (x : H) : energy ((U n).adjoint x) = energy x := by
    unfold energy
    simp only [ContinuousLinearMap.adjoint_inner_left, hU]
    exact (Equiv.addLeft n).tsum_eq (fun j : ℤ => ‖⟪x, U j f⟫_ℂ‖ ^ 2)
  have hbounds (x : H) : A * ‖x‖ ^ 2 ≤ energy x ∧ energy x ≤ B * ‖x‖ ^ 2 :=
    (hframe x).2
  have sqrt_bound (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (h : a * u ^ 2 ≤ b * v ^ 2) : Real.sqrt (a / b) * u ≤ v := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hu) hv).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hb]
    simpa [mul_comm] using h
  have upper (n : ℤ) (x : H) :
      ‖(U n).adjoint x‖ ≤ Real.sqrt (B / A) * ‖x‖ := by
    have h := (hbounds ((U n).adjoint x)).1
    rw [henergy] at h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hA]
    simpa [mul_comm] using h.trans (hbounds x).2
  intro n x
  constructor
  · have hop : ‖U (-n)‖ ≤ Real.sqrt (B / A) := by
      rw [← (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)).norm_map (U (-n))]
      exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (upper (-n))
    have hcancel : U (-n) (U n x) = x := by
      rw [hU, neg_add_cancel]
      simp [U]
    have h := (ContinuousLinearMap.le_opNorm (U (-n)) (U n x)).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
    rw [hcancel] at h
    have hr : Real.sqrt (A / B) * Real.sqrt (B / A) = 1 := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ A / B)]
      rw [show A / B * (B / A) = 1 by field_simp, Real.sqrt_one]
    calc
      Real.sqrt (A / B) * ‖x‖ ≤ Real.sqrt (A / B) * (Real.sqrt (B / A) * ‖U n x‖) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ = ‖U n x‖ := by rw [← mul_assoc, hr, one_mul]
  · have h := (hbounds ((U n).adjoint x)).2
    rw [henergy] at h
    exact sqrt_bound A B ‖x‖ ‖(U n).adjoint x‖ hA hB (norm_nonneg _) (norm_nonneg _)
      ((hbounds x).1.trans h)
