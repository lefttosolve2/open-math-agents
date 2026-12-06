import OMAStatements.S_mo_294597

open scoped CStarAlgebra ComplexOrder Matrix

theorem OMA.solution : type_of% @OMA.S_mo_294597.main := by
  refine ⟨?_, ?_⟩
  · intro A B _ _ _ _ _ _ φ
    refine ⟨?_, ?_⟩
    · intro m n X Y
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, map_zero]
    · intro hord a b ha hb hab
      have hφa : 0 ≤ φ a := map_nonneg φ ha
      have hφb : 0 ≤ φ b := map_nonneg φ hb
      have hφab : φ a * φ b = 0 := hord a b ha hb hab
      have hφa_sa : star (φ a) = φ a := (IsSelfAdjoint.of_nonneg hφa).star_eq
      have hφb_sa : star (φ b) = φ b := (IsSelfAdjoint.of_nonneg hφb).star_eq
      have hφba : φ b * φ a = 0 := by
        have h := congrArg star hφab
        rw [star_mul, star_zero, hφa_sa, hφb_sa] at h
        exact h
      let x : B := CFC.sqrt (φ a)
      let y : B := CFC.sqrt (φ b)
      have hx_sq : x * x = φ a := CFC.sqrt_mul_sqrt_self (φ a) hφa
      have hy_sq : y * y = φ b := CFC.sqrt_mul_sqrt_self (φ b) hφb
      have hx_sa : star x = x := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (φ a))).star_eq
      have hy_sa : star y = y := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (φ b))).star_eq
      have hxφb : x * φ b = 0 := by
        rw [← CStarRing.star_mul_self_eq_zero_iff]
        rw [star_mul, hφb_sa, hx_sa]
        calc
          φ b * x * (x * φ b) = φ b * (x * x) * φ b := by simp only [mul_assoc]
          _ = (φ b * φ a) * φ b := by rw [hx_sq]
          _ = 0 := by rw [hφba, zero_mul]
      have hxy : x * y = 0 := by
        rw [← CStarRing.mul_star_self_eq_zero_iff]
        rw [star_mul, hy_sa, hx_sa]
        calc
          x * y * (y * x) = x * (y * y) * x := by simp only [mul_assoc]
          _ = (x * φ b) * x := by rw [hy_sq]
          _ = 0 := by rw [hxφb, zero_mul]
      have hyx : y * x = 0 := by
        have h := congrArg star hxy
        rw [star_mul, star_zero, hx_sa, hy_sa] at h
        exact h
      refine ⟨!![x, y], ?_, ?_⟩
      · ext i j
        fin_cases i
        fin_cases j
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          hx_sa, hy_sa, hx_sq, hy_sq, map_add]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply,
            hx_sa, hy_sa, hx_sq, hy_sq, hxy, hyx]
  · let p₁ : (ℂ × ℂ) →⋆ₐ[ℂ] ℂ := StarAlgHom.fst ℂ ℂ ℂ
    let p₂ : (ℂ × ℂ) →⋆ₐ[ℂ] ℂ := StarAlgHom.snd ℂ ℂ ℂ
    let φLin : (ℂ × ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun z => (1 / 2 : ℂ) * z.1 + (1 / 2 : ℂ) * z.2
        map_add' := fun z w => by simp; ring
        map_smul' := fun c z => by simp; ring }
    let φ : (ℂ × ℂ) →CP ℂ :=
      { φLin with
        map_cstarMatrix_nonneg' := fun k M hM => by
          have h1 : 0 ≤ M.map p₁ :=
            CompletelyPositiveMapClass.map_cstarMatrix_nonneg' p₁ k M hM
          have h2 : 0 ≤ M.map p₂ :=
            CompletelyPositiveMapClass.map_cstarMatrix_nonneg' p₂ k M hM
          let c : CStarMatrix (Fin k) (Fin k) ℂ :=
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : CStarMatrix (Fin k) (Fin k) ℂ)
          have hc_mul : ∀ X : CStarMatrix (Fin k) (Fin k) ℂ,
              star c * X * c = (1 / 2 : ℂ) • X := by
            intro X
            dsimp only [c]
            rw [star_smul, star_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
            congr 1
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
              Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          have hmap_eq : M.map φLin = star c * (M.map p₁) * c + star c * (M.map p₂) * c := by
            rw [hc_mul, hc_mul]
            ext i j
            rfl
          rw [hmap_eq]
          exact add_nonneg (star_left_conjugate_nonneg h1 c) (star_left_conjugate_nonneg h2 c) }
    refine ⟨φ, ?_, ?_⟩
    · intro x
      change ‖(1 / 2 : ℂ) * x.1 + (1 / 2 : ℂ) * x.2‖ ≤ ‖x‖
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left ‖x.1‖ ‖x.2‖
      have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right ‖x.1‖ ‖x.2‖
      calc
        ‖(1 / 2 : ℂ) * x.1 + (1 / 2 : ℂ) * x.2‖
            ≤ ‖(1 / 2 : ℂ) * x.1‖ + ‖(1 / 2 : ℂ) * x.2‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖x.1‖ + (1 / 2 : ℝ) * ‖x.2‖ := by
            rw [norm_mul, norm_mul, hhalf]
        _ ≤ (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖x‖ := by linarith
        _ = ‖x‖ := by ring
    · intro hord
      have h10 : (0 : ℂ × ℂ) ≤ (1, 0) := ⟨zero_le_one, le_rfl⟩
      have h01 : (0 : ℂ × ℂ) ≤ (0, 1) := ⟨le_rfl, zero_le_one⟩
      have hmul : ((1 : ℂ), (0 : ℂ)) * ((0 : ℂ), (1 : ℂ)) = 0 := by simp
      have h0 := hord (1, 0) (0, 1) h10 h01 hmul
      change ((1 / 2 : ℂ) * 1 + (1 / 2 : ℂ) * 0) * ((1 / 2 : ℂ) * 0 + (1 / 2 : ℂ) * 1) = 0 at h0
      norm_num at h0
