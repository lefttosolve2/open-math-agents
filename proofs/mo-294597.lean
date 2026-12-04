import OMAStatements.S_mo_294597

open Matrix OMA.S_mo_294597 in
open scoped ComplexOrder CStarAlgebra Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_294597.main := by
  constructor
  · intro A B _ _ _ _ _ _ φ
    constructor
    · intro m n X Y
      simp [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero φ)]
    · intro ortho a b ha hb hab
      let u := CFC.sqrt (φ a)
      let v := CFC.sqrt (φ b)
      have ps : 0 ≤ φ a := by simpa using (OrderHomClass.mono φ ha)
      have pt : 0 ≤ φ b := by simpa using (OrderHomClass.mono φ hb)
      have su : star u = u := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
      have sv : star v = v := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
      have uu : u*u=φ a := CFC.sqrt_mul_sqrt_self _ ps
      have vv : v*v=φ b := CFC.sqrt_mul_sqrt_self _ pt
      have hv : φ a * v = 0 := by
        apply (CStarRing.mul_star_self_eq_zero_iff _).mp
        rw [star_mul,sv,mul_assoc,← mul_assoc v,vv,← mul_assoc,ortho a b ha hb hab,zero_mul]
      have huv : u*v=0 := by
        apply (CStarRing.star_mul_self_eq_zero_iff _).mp
        rw [star_mul,su,sv,mul_assoc,← mul_assoc u,uu,hv,mul_zero]
      have hvu : v*u=0 := by simpa [star_mul,su,sv] using congrArg star huv
      refine ⟨!![u,v],?_,?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply,Fin.sum_univ_succ,su,sv,uu,vv,map_add]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply,Fin.sum_univ_succ,su,sv,uu,vv,huv,hvu]
  · let F := StarAlgHom.fst ℂ ℂ ℂ
    let G := StarAlgHom.snd ℂ ℂ ℂ
    let L : (ℂ × ℂ) →ₗ[ℂ] ℂ := (2:ℂ)⁻¹ • (F.toLinearMap + G.toLinearMap)
    let φ : (ℂ × ℂ) →CP ℂ :=
      { L with
        map_cstarMatrix_nonneg' := by
          intro k M hM
          have hp := (F : (ℂ × ℂ) →CP ℂ).map_cstarMatrix_nonneg M hM
          have hq := (G : (ℂ × ℂ) →CP ℂ).map_cstarMatrix_nonneg M hM
          have he : M.map L = (2:ℝ)⁻¹ • (M.map F + M.map G) := by
            ext i j
            change (2:ℂ)⁻¹ * (F (M i j) + G (M i j)) = (2:ℝ)⁻¹ • (F (M i j) + G (M i j))
            simp [Complex.real_smul,mul_add]
          rw [he]
          exact smul_nonneg (by norm_num) (add_nonneg hp hq) }
    refine ⟨φ,?_,?_⟩
    · rintro ⟨x,y⟩
      change ‖(2:ℂ)⁻¹ * (x+y)‖ ≤ max ‖x‖ ‖y‖
      rw [norm_mul,norm_inv]
      rw [show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      linarith [norm_add_le x y, le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]
    · intro h
      have hh := h (1,0) (0,1) (by exact ⟨zero_le_one,le_rfl⟩) (by exact ⟨le_rfl,zero_le_one⟩) (by simp)
      change (2:ℂ)⁻¹*(1+0)*((2:ℂ)⁻¹*(0+1))=0 at hh
      norm_num at hh
