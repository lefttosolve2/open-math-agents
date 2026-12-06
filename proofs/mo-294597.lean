import OMAStatements.S_mo_294597

open scoped CStarAlgebra ComplexOrder Matrix
open OMA.S_mo_294597

theorem OMA.solution : type_of% @OMA.S_mo_294597.main := by
  constructor
  · intro A B _ _ _ _ _ _ φ
    constructor
    · intro m n X Y
      ext i j
      cases i <;> cases j <;> simp [Matrix.fromBlocks, map_zero]
    · intro horth a b ha hb hab
      have hφa : 0 ≤ φ a := map_nonneg φ ha
      have hφb : 0 ≤ φ b := map_nonneg φ hb
      have hφab : φ a * φ b = 0 := horth a b ha hb hab
      have hφa_sa : IsSelfAdjoint (φ a) := hφa.isSelfAdjoint
      have hφb_sa : IsSelfAdjoint (φ b) := hφb.isSelfAdjoint
      have hφba : φ b * φ a = 0 := by
        have h := congr_arg star hφab
        rw [star_mul, hφa_sa.star_eq, hφb_sa.star_eq, star_zero] at h
        exact h
      set sa : B := CFC.sqrt (φ a)
      set sb : B := CFC.sqrt (φ b)
      have hsa_nn : 0 ≤ sa := CFC.sqrt_nonneg (φ a)
      have hsb_nn : 0 ≤ sb := CFC.sqrt_nonneg (φ b)
      have hsa_sa : star sa = sa := hsa_nn.isSelfAdjoint.star_eq
      have hsb_sa : star sb = sb := hsb_nn.isSelfAdjoint.star_eq
      have hsa2 : sa * sa = φ a := CFC.sqrt_mul_sqrt_self (φ a)
      have hsb2 : sb * sb = φ b := CFC.sqrt_mul_sqrt_self (φ b)
      have hsa_φb : sa * φ b = 0 := by
        rw [← CStarRing.star_mul_self_eq_zero_iff]
        calc star (sa * φ b) * (sa * φ b)
            = (star (φ b) * star sa) * (sa * φ b) := by rw [star_mul]
          _ = φ b * (sa * sa) * φ b := by rw [hφb_sa.star_eq, hsa_sa]; noncomm_ring
          _ = (φ b * φ a) * φ b := by rw [hsa2]
          _ = 0 := by rw [hφba, zero_mul]
      have hsab : sa * sb = 0 := by
        rw [← CStarRing.mul_star_self_eq_zero_iff]
        calc (sa * sb) * star (sa * sb)
            = (sa * sb) * (star sb * star sa) := by rw [star_mul]
          _ = (sa * (sb * sb)) * sa := by rw [hsa_sa, hsb_sa]; noncomm_ring
          _ = (sa * φ b) * sa := by rw [hsb2]
          _ = 0 := by rw [hsa_φb, zero_mul]
      have hsba : sb * sa = 0 := by
        have h := congr_arg star hsab
        rw [star_mul, hsa_sa, hsb_sa, star_zero] at h
        exact h
      refine ⟨!![sa, sb], ?_, ?_⟩
      · ext i j
        fin_cases i; fin_cases j
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          hsa_sa, hsb_sa, hsa2, hsb2, map_add]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply,
            hsa_sa, hsb_sa, hsa2, hsb2, hsab, hsba]
  · -- Counterexample: φ (x, y) = (1 / 2) * (x + y)
    let f1 : (ℂ × ℂ) →CP ℂ := (NonUnitalStarAlgHom.fst ℂ ℂ ℂ : (ℂ × ℂ) →⋆ₙₐ[ℂ] ℂ)
    let f2 : (ℂ × ℂ) →CP ℂ := (NonUnitalStarAlgHom.snd ℂ ℂ ℂ : (ℂ × ℂ) →⋆ₙₐ[ℂ] ℂ)
    let φ : (ℂ × ℂ) →CP ℂ := {
      toFun := fun x => (1 / 2 : ℂ) * (x.1 + x.2)
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring
      map_cstarMatrix_nonneg' := fun n M hM => by
        have h1 : 0 ≤ M.map f1 := CompletelyPositiveMap.map_cstarMatrix_nonneg f1 M hM
        have h2 : 0 ≤ M.map f2 := CompletelyPositiveMap.map_cstarMatrix_nonneg f2 M hM
        have hpos : (0 : CStarMatrix (Fin n) (Fin n) ℂ) ≤ ((1 / 2 : ℝ) : ℝ) • (M.map f1 + M.map f2) :=
          smul_nonneg (by norm_num) (add_nonneg h1 h2)
        convert hpos using 1
        ext i j
        change (1 / 2 : ℂ) * ((M i j).1 + (M i j).2) =
          ((1 / 2 : ℝ) : ℂ) * ((M i j).1 + (M i j).2)
        push_cast; rfl
    }
    refine ⟨φ, ?_, ?_⟩
    · intro x
      change ‖(1 / 2 : ℂ) * (x.1 + x.2)‖ ≤ ‖x‖
      rw [norm_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
      have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
      calc (1 / 2 : ℝ) * ‖x.1 + x.2‖
          ≤ (1 / 2 : ℝ) * (‖x.1‖ + ‖x.2‖) := by gcongr; exact norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * (‖x‖ + ‖x‖) := by linarith
        _ = ‖x‖ := by ring
    · intro horth
      have ha : (0 : ℂ × ℂ) ≤ (1, 0) := ⟨by norm_num, le_rfl⟩
      have hb : (0 : ℂ × ℂ) ≤ (0, 1) := ⟨le_rfl, by norm_num⟩
      have hab : ((1, 0) : ℂ × ℂ) * (0, 1) = 0 := by ext <;> simp
      have h0 := horth (1, 0) (0, 1) ha hb hab
      change ((1 / 2 : ℂ) * (1 + 0)) * ((1 / 2 : ℂ) * (0 + 1)) = 0 at h0
      norm_num at h0
