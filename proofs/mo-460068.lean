import OMAStatements.S_mo_460068

open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_460068.main := by
  intro K hK ψ φ hψ hψc hφ hφc
  let G : ℝ := ∫ x, ‖fderiv ℝ ψ x‖ ^ 2
  have hF_le : ∀ y : EuclideanSpace ℝ (Fin 3),
      ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 ≤ K * G := by
    intro y
    have hshift : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : EuclideanSpace ℝ (Fin 3) => z + y) :=
      contDiff_id.add contDiff_const
    have hψy_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : EuclideanSpace ℝ (Fin 3) => ψ (z + y)) := by
      simpa [Function.comp_def] using hψ.comp hshift
    have hψy_cs : HasCompactSupport (fun z : EuclideanSpace ℝ (Fin 3) => ψ (z + y)) := by
      simpa [Function.comp_def] using hψc.comp_homeomorph (Homeomorph.addRight y)
    have hK_y := hK (fun z : EuclideanSpace ℝ (Fin 3) => ψ (z + y)) hψy_diff hψy_cs
    have htrans : ∫ z : EuclideanSpace ℝ (Fin 3), ψ (z + y) ^ 2 / ‖z‖ ^ 2
        = ∫ x : EuclideanSpace ℝ (Fin 3), ψ x ^ 2 / ‖x - y‖ ^ 2 := by
      rw [← integral_add_right_eq_self
        (f := fun x : EuclideanSpace ℝ (Fin 3) => ψ x ^ 2 / ‖x - y‖ ^ 2) y]
      simp [add_sub_cancel_right]
    have hderiv_point : ∀ z : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ (fun z => ψ (z + y)) z = fderiv ℝ ψ (z + y) := by
      intro z
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z + y)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) z := by
        simpa using (hasFDerivAt_id z).add_const y
      have h2 : HasFDerivAt ψ (fderiv ℝ ψ (z + y)) (z + y) :=
        (hψ.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => ψ (z + y))
          ((fderiv ℝ ψ (z + y)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) z :=
        HasFDerivAt.comp z h2 h1
      have h4 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => ψ (z + y)) z
          = (fderiv ℝ ψ (z + y)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
        h3.fderiv
      rw [h4]
      simp
    have hderiv_int : ∫ z : EuclideanSpace ℝ (Fin 3),
        ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => ψ (z + y)) z‖ ^ 2
        = ∫ z : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ ψ (z + y)‖ ^ 2 := by
      simp only [hderiv_point]
    have hderiv_trans : ∫ z : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ ψ (z + y)‖ ^ 2 = G := by
      dsimp [G]
      rw [← integral_add_right_eq_self
        (f := fun x : EuclideanSpace ℝ (Fin 3) => ‖fderiv ℝ ψ x‖ ^ 2) y]
    calc
      ∫ x : EuclideanSpace ℝ (Fin 3), ψ x ^ 2 / ‖x - y‖ ^ 2
          = ∫ z : EuclideanSpace ℝ (Fin 3), ψ (z + y) ^ 2 / ‖z‖ ^ 2 := htrans.symm
      _ ≤ K * ∫ z : EuclideanSpace ℝ (Fin 3),
            ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => ψ (z + y)) z‖ ^ 2 := hK_y
      _ = K * G := by rw [hderiv_int, hderiv_trans]
  have hR_eq_all : ∀ y : EuclideanSpace ℝ (Fin 3),
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2
        = φ y ^ 2 * G := by
    intro y
    rw [show (fun x : EuclideanSpace ℝ (Fin 3) => ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2)
        = fun x : EuclideanSpace ℝ (Fin 3) => φ y ^ 2 * (‖fderiv ℝ ψ x‖ ^ 2) by
      funext x
      ring]
    rw [integral_const_mul]
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin 3),
      ∫ x : EuclideanSpace ℝ (Fin 3), ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2
        ≤ K * ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 := by
    intro y
    have hφ2_nonneg : 0 ≤ φ y ^ 2 := sq_nonneg _
    have hL_eq : ∫ x : EuclideanSpace ℝ (Fin 3), ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2
        = φ y ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 3), ψ x ^ 2 / ‖x - y‖ ^ 2 := by
      rw [show (fun x : EuclideanSpace ℝ (Fin 3) => ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2)
          = fun x : EuclideanSpace ℝ (Fin 3) => φ y ^ 2 * (ψ x ^ 2 / ‖x - y‖ ^ 2) by
        funext x
        ring]
      rw [integral_const_mul]
    calc
      ∫ x : EuclideanSpace ℝ (Fin 3), ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2
          = φ y ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 3), ψ x ^ 2 / ‖x - y‖ ^ 2 := hL_eq
      _ ≤ φ y ^ 2 * (K * G) := mul_le_mul_of_nonneg_left (hF_le y) hφ2_nonneg
      _ = K * ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2 := by
          rw [hR_eq_all y]
          ring
  have hL_nonneg : ∀ y : EuclideanSpace ℝ (Fin 3),
      0 ≤ ∫ x : EuclideanSpace ℝ (Fin 3), ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2 := by
    intro y
    apply integral_nonneg
    intro x
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · exact sq_nonneg _
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ2_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2) :=
    hφ_cont.pow 2
  have hφ2_cs : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2) := by
    have hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2)
        = Function.support φ := by
      ext y
      simp only [Function.mem_support]
      constructor
      · intro h h0
        exact h (by rw [h0]; ring)
      · intro h h0
        rw [pow_two] at h0
        exact mul_ne_zero h h h0
    have htsupp : tsupport (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2) = tsupport φ := by
      unfold tsupport
      rw [hsupp]
    unfold HasCompactSupport at hφc ⊢
    rw [htsupp]
    exact hφc
  have hφ2_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2) volume :=
    hφ2_cont.integrable_of_hasCompactSupport hφ2_cs
  have hR_int_aux :
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) => K * (φ y ^ 2 * G)) volume := by
    have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2 * G) volume :=
      hφ2_int.mul_const G
    exact h1.const_mul K
  have hR_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) =>
      K * ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2) volume := by
    simpa [hR_eq_all] using hR_int_aux
  have hmono : ∫ y : EuclideanSpace ℝ (Fin 3),
        (∫ x : EuclideanSpace ℝ (Fin 3), ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2)
      ≤ ∫ y : EuclideanSpace ℝ (Fin 3),
        K * (∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2) :=
    integral_mono_of_nonneg (μ := volume)
      (Filter.Eventually.of_forall hL_nonneg) hR_int
      (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hmono
  exact hmono
