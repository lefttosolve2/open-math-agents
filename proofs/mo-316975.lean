import OMAStatements.S_mo_316975

open OMA.S_mo_316975

private lemma norm_two_padic : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using (Padic.norm_p (p := 2))

private lemma norm_four_padic : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
  have h4 : (4 : ℚ_[2]) = (2 : ℚ_[2]) * (2 : ℚ_[2]) := by norm_num
  rw [h4, norm_mul, norm_two_padic]
  norm_num

private lemma padic2_dichotomy (x : ℚ_[2]) (hx : ‖x‖ ≤ 1) :
    ‖x‖ ≤ (2 : ℝ)⁻¹ ∨ ‖x - 1‖ ≤ (2 : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let z : ℤ_[2] := ⟨x, hx⟩
  have hlt : PadicInt.appr z 1 < 2 ^ 1 := PadicInt.appr_lt z 1
  have hsub : ‖z - (PadicInt.appr z 1 : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(1 : ℤ)) := by
    have hdvd : ((2 : ℤ_[2]) ^ 1) ∣ (z - (PadicInt.appr z 1 : ℤ_[2])) := by
      have hmem := PadicInt.appr_spec 1 z
      rwa [Ideal.mem_span_singleton] at hmem
    rcases hdvd with ⟨w, hw⟩
    rw [hw, norm_mul, pow_one, show ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ by
      change ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹; exact norm_two_padic]
    have hw1 : ‖w‖ ≤ 1 := PadicInt.norm_le_one w
    have : (2 : ℝ)⁻¹ * ‖w‖ ≤ (2 : ℝ)⁻¹ * 1 := by
      nlinarith
    simpa [zpow_neg_one] using this
  have h01 : PadicInt.appr z 1 = 0 ∨ PadicInt.appr z 1 = 1 := by omega
  rcases h01 with h0 | h1
  · left
    rw [h0, Nat.cast_zero, sub_zero, zpow_neg_one] at hsub
    exact hsub
  · right
    rw [h1, Nat.cast_one, zpow_neg_one, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one] at hsub
    exact hsub

private lemma box_basisFun_iff (c : Fin 3 → ℚ_[2]) (v : Fin 3 → ℚ_[2]) :
    v ∈ box (Pi.basisFun ℚ_[2] (Fin 3)) c ↔
      ∃ x : Fin 3 → ℚ_[2], (∀ i, ‖x i‖ ≤ 1) ∧ ∀ i, v i = x i * c i := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, fun i => ?_⟩
    simp [Pi.basisFun_apply, Pi.single_apply]
  · rintro ⟨x, hx, hv⟩
    refine ⟨x, hx, ?_⟩
    ext i
    simp [Pi.basisFun_apply, Pi.single_apply, hv i]

private lemma box_basisFun_one_iff (v : Fin 3 → ℚ_[2]) :
    v ∈ box (Pi.basisFun ℚ_[2] (Fin 3)) 1 ↔ ∀ i, ‖v i‖ ≤ 1 := by
  rw [box_basisFun_iff]
  constructor
  · rintro ⟨x, hx, hv⟩ i
    simpa [hv i] using hx i
  · intro hv
    exact ⟨v, hv, fun i => by simp⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316975.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : Module.Basis (Fin 3) ℚ_[2] (Fin 3 → ℚ_[2]) := Pi.basisFun ℚ_[2] (Fin 3)
  let cY : Fin 3 → ℚ_[2] := ![(4 : ℚ_[2]), (2 : ℚ_[2])⁻¹, (2 : ℚ_[2])⁻¹]
  let cY' : Fin 3 → ℚ_[2] := ![(4 : ℚ_[2])⁻¹, (2 : ℚ_[2]), (2 : ℚ_[2])]
  let X : Set (Fin 3 → ℚ_[2]) := box e 1
  let Y : Set (Fin 3 → ℚ_[2]) := box e cY
  let Y' : Set (Fin 3 → ℚ_[2]) := box e cY'
  have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have h4ne : (4 : ℚ_[2]) ≠ 0 := by norm_num
  have hcY_ne : ∀ i : Fin 3, cY i ≠ 0 := by
    intro i; fin_cases i <;> simp [cY, h2ne, h4ne]
  have hcY'_ne : ∀ i : Fin 3, cY' i ≠ 0 := by
    intro i; fin_cases i <;> simp [cY', h2ne, h4ne]
  have hprodY : (∏ i : Fin 3, cY i) = 1 := by
    simp [Fin.prod_univ_three, cY]
    norm_num
  have hprodY' : (∏ i : Fin 3, cY' i) = 1 := by
    simp [Fin.prod_univ_three, cY']
    norm_num
  have hST_XY : SameType X Y :=
    ⟨e, cY, hcY_ne, rfl, rfl, 1, one_ne_zero, by simp [hprodY]⟩
  have hST_XX : SameType X X :=
    ⟨e, 1, fun _ => one_ne_zero, rfl, rfl, 1, one_ne_zero, by simp⟩
  have hST_XY' : SameType X Y' :=
    ⟨e, cY', hcY'_ne, rfl, rfl, 1, one_ne_zero, by simp [hprodY']⟩
  have hdist : ∃ r : ℝ, SqDist X Y r ∧ SqDist X Y' r := by
    refine ⟨6 * (Real.log 2) ^ 2, ?_, ?_⟩
    · refine ⟨e, cY, hcY_ne, rfl, rfl, ?_⟩
      simp only [Fin.sum_univ_three, cY, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_four_padic,
        norm_inv, norm_two_padic, inv_inv]
      have hlog4 : Real.log ((4 : ℝ)⁻¹) = -2 * Real.log 2 := by
        rw [Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        ring
      rw [hlog4]
      norm_num
      ring
    · refine ⟨e, cY', hcY'_ne, rfl, rfl, ?_⟩
      simp only [Fin.sum_univ_three, cY', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_inv,
        norm_four_padic, norm_two_padic, inv_inv]
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        ring
      have hlog2i : Real.log ((2 : ℝ)⁻¹) = -Real.log 2 := Real.log_inv 2
      rw [hlog4, hlog2i]
      norm_num
      ring
  obtain ⟨g, a, b, ha, hb, hgX, hgY⟩ :=
    hmain 2 ℚ_[2] 3 (by omega) X Y X Y' hST_XY hST_XX hST_XY' hdist
  have htwoY_sub_X : ∀ v ∈ Y, (2 : ℚ_[2]) • v ∈ X := by
    intro v hv
    rw [box_basisFun_iff] at hv
    rcases hv with ⟨x, hx, hvx⟩
    rw [box_basisFun_one_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, hvx i, norm_mul, norm_two_padic]
    fin_cases i
    · have hxi : ‖x 0‖ ≤ 1 := hx 0
      change (2 : ℝ)⁻¹ * (‖x 0‖ * ‖cY 0‖) ≤ 1
      have hc0 : cY 0 = (4 : ℚ_[2]) := rfl
      rw [hc0, norm_four_padic]
      linarith
    · have hxi : ‖x 1‖ ≤ 1 := hx 1
      change (2 : ℝ)⁻¹ * (‖x 1‖ * ‖cY 1‖) ≤ 1
      have hc1 : cY 1 = (2 : ℚ_[2])⁻¹ := rfl
      rw [hc1, norm_inv, norm_two_padic, inv_inv]
      linarith
    · have hxi : ‖x 2‖ ≤ 1 := hx 2
      change (2 : ℝ)⁻¹ * (‖x 2‖ * ‖cY 2‖) ≤ 1
      have hc2 : cY 2 = (2 : ℚ_[2])⁻¹ := rfl
      rw [hc2, norm_inv, norm_two_padic, inv_inv]
      linarith
  -- Step 1: bound ‖2 * b / a‖ ≤ 1/4 using w₀ = ![4⁻¹, 0, 0] ∈ Y'
  have hw0 : (![(4 : ℚ_[2])⁻¹, 0, 0] : Fin 3 → ℚ_[2]) ∈ Y' := by
    rw [box_basisFun_iff]
    refine ⟨![1, 0, 0], ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [cY']
  have hbw0 : b • (![(4 : ℚ_[2])⁻¹, 0, 0] : Fin 3 → ℚ_[2]) ∈ Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) '' Y := by
    rw [hgY]
    exact ⟨_, hw0, rfl⟩
  rcases hbw0 with ⟨y0, hy0, hgy0⟩
  have h2y0X : (2 : ℚ_[2]) • y0 ∈ X := htwoY_sub_X y0 hy0
  have hg2y0 : Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) ((2 : ℚ_[2]) • y0) ∈ (fun v => a • v) '' X := by
    rw [← hgX]
    exact ⟨_, h2y0X, rfl⟩
  rcases hg2y0 with ⟨u0, hu0, hgu0⟩
  rw [Matrix.mulVec_smul, hgy0] at hgu0
  have hcoord0 := congrFun hgu0 0
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hcoord0
  have hu0_le : ‖u0 0‖ ≤ 1 := (box_basisFun_one_iff u0).mp hu0 0
  have hnorm_ba : ‖(2 : ℚ_[2]) * b / a‖ ≤ (4 : ℝ)⁻¹ := by
    have hmul : ‖(2 : ℚ_[2]) * b‖ * (4 : ℝ) = ‖a‖ * ‖u0 0‖ := by
      have := congrArg norm hcoord0
      simp only [norm_mul, norm_inv, norm_four_padic, inv_inv] at this
      rw [norm_mul]
      linarith
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [norm_div, div_le_iff₀ ha_pos]
    nlinarith
  -- Step 2: v₁ = ![0, 1, 0] and v₂ = ![0, 0, 1] are in 2 • Y
  have hy1 : (![0, (2 : ℚ_[2])⁻¹, 0] : Fin 3 → ℚ_[2]) ∈ Y := by
    rw [box_basisFun_iff]
    refine ⟨![0, 1, 0], fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [cY]⟩
  have hy2 : (![0, 0, (2 : ℚ_[2])⁻¹] : Fin 3 → ℚ_[2]) ∈ Y := by
    rw [box_basisFun_iff]
    refine ⟨![0, 0, 1], fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [cY]⟩
  let v1 : Fin 3 → ℚ_[2] := ![0, 1, 0]
  let v2 : Fin 3 → ℚ_[2] := ![0, 0, 1]
  have hv1_eq : v1 = (2 : ℚ_[2]) • (![0, (2 : ℚ_[2])⁻¹, 0] : Fin 3 → ℚ_[2]) := by
    ext i; fin_cases i <;> simp [v1, h2ne]
  have hv2_eq : v2 = (2 : ℚ_[2]) • (![0, 0, (2 : ℚ_[2])⁻¹] : Fin 3 → ℚ_[2]) := by
    ext i; fin_cases i <;> simp [v2, h2ne]
  have himage_2Y : ∀ y ∈ Y,
      ∃ u : Fin 3 → ℚ_[2],
        a⁻¹ • Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) ((2 : ℚ_[2]) • y) = u ∧
        ‖u 0‖ ≤ 1 ∧ ‖u 1‖ ≤ (2 : ℝ)⁻¹ ∧ ‖u 2‖ ≤ (2 : ℝ)⁻¹ := by
    intro y hy
    have hgy : Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) y ∈ (fun v => b • v) '' Y' := by
      rw [← hgY]; exact ⟨y, hy, rfl⟩
    rcases hgy with ⟨w, hw, hgw⟩
    rw [box_basisFun_iff] at hw
    rcases hw with ⟨x, hx, hwx⟩
    refine ⟨((2 : ℚ_[2]) * b / a) • w, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, ← hgw, smul_smul, smul_smul]
      congr 1; field_simp [ha]
    · have hc0 : cY' 0 = (4 : ℚ_[2])⁻¹ := rfl
      simp only [Pi.smul_apply, smul_eq_mul, hwx 0, hc0, norm_mul, norm_inv, norm_four_padic, inv_inv]
      have hx0 := hx 0
      have h0 : 0 ≤ ‖(2 : ℚ_[2]) * b / a‖ := norm_nonneg _
      have h1 : 0 ≤ ‖x 0‖ := norm_nonneg _
      nlinarith
    · have hc1 : cY' 1 = (2 : ℚ_[2]) := rfl
      simp only [Pi.smul_apply, smul_eq_mul, hwx 1, hc1, norm_mul, norm_two_padic]
      have hx1 := hx 1
      have h0 : 0 ≤ ‖(2 : ℚ_[2]) * b / a‖ := norm_nonneg _
      have h1 : 0 ≤ ‖x 1‖ := norm_nonneg _
      nlinarith
    · have hc2 : cY' 2 = (2 : ℚ_[2]) := rfl
      simp only [Pi.smul_apply, smul_eq_mul, hwx 2, hc2, norm_mul, norm_two_padic]
      have hx2 := hx 2
      have h0 : 0 ≤ ‖(2 : ℚ_[2]) * b / a‖ := norm_nonneg _
      have h1 : 0 ≤ ‖x 2‖ := norm_nonneg _
      nlinarith
  obtain ⟨u1, hu1_eq, hu1_0, hu1_1, hu1_2⟩ := himage_2Y _ hy1
  obtain ⟨u2, hu2_eq, hu2_0, hu2_1, hu2_2⟩ := himage_2Y _ hy2
  rw [← hv1_eq] at hu1_eq
  rw [← hv2_eq] at hu2_eq
  -- Helper: if ‖(a⁻¹ • g *ᵥ v) i‖ ≤ 1/2 for all i, then ‖v i‖ ≤ 1/2 for all i
  have hpull : ∀ v : Fin 3 → ℚ_[2],
      (∀ i, ‖(a⁻¹ • Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) v) i‖ ≤ (2 : ℝ)⁻¹) →
      ∀ i, ‖v i‖ ≤ (2 : ℝ)⁻¹ := by
    intro v hv
    let z : Fin 3 → ℚ_[2] := (2 : ℚ_[2])⁻¹ • (a⁻¹ • Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) v)
    have hzX : z ∈ X := by
      rw [box_basisFun_one_iff]
      intro i
      have hvi := hv i
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv] at hvi
      simp only [z, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_two_padic, inv_inv]
      linarith
    have haz : a • z ∈ Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) '' X := by
      rw [hgX]; exact ⟨z, hzX, rfl⟩
    rcases haz with ⟨w, hwX, hgw⟩
    have hgz : a • z = Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) ((2 : ℚ_[2])⁻¹ • v) := by
      rw [Matrix.mulVec_smul]
      simp only [z, smul_smul]
      congr 1; field_simp [ha]
    rw [hgz] at hgw
    have hginj : w = (2 : ℚ_[2])⁻¹ • v := by
      have hmul := congrArg (Matrix.mulVec ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ_[2]) : Matrix (Fin 3) (Fin 3) ℚ_[2])) hgw
      simp only [Matrix.mulVec_mulVec] at hmul
      have hinv : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) ℚ_[2]) : Matrix (Fin 3) (Fin 3) ℚ_[2]) *
          (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [hinv, Matrix.one_mulVec, Matrix.one_mulVec] at hmul
      exact hmul
    intro i
    have hwi := (box_basisFun_one_iff w).mp hwX i
    rw [hginj] at hwi
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_two_padic, inv_inv] at hwi
    linarith
  rcases padic2_dichotomy (u1 0) hu1_0 with h1_0 | h1_1
  · have hv1_le := hpull v1 (by
      intro i; rw [hu1_eq]; fin_cases i
      · exact h1_0
      · exact hu1_1
      · exact hu1_2) 1
    simp [v1] at hv1_le
    norm_num at hv1_le
  · rcases padic2_dichotomy (u2 0) hu2_0 with h2_0 | h2_1
    · have hv2_le := hpull v2 (by
        intro i; rw [hu2_eq]; fin_cases i
        · exact h2_0
        · exact hu2_1
        · exact hu2_2) 2
      simp [v2] at hv2_le
      norm_num at hv2_le
    · have h12_0 : ‖u1 0 + u2 0‖ ≤ (2 : ℝ)⁻¹ := by
        have hdecomp : u1 0 + u2 0 = ((u1 0 - 1) + (u2 0 - 1)) + (2 : ℚ_[2]) := by ring
        rw [hdecomp]
        have hA : ‖(u1 0 - 1) + (u2 0 - 1)‖ ≤ max ‖u1 0 - 1‖ ‖u2 0 - 1‖ :=
          IsUltrametricDist.norm_add_le_max _ _
        have hB : ‖((u1 0 - 1) + (u2 0 - 1)) + (2 : ℚ_[2])‖ ≤
            max ‖(u1 0 - 1) + (u2 0 - 1)‖ ‖(2 : ℚ_[2])‖ :=
          IsUltrametricDist.norm_add_le_max _ _
        rw [norm_two_padic] at hB
        exact le_trans hB (max_le (le_trans hA (max_le h1_1 h2_1)) (le_refl _))
      have h12_1 : ‖u1 1 + u2 1‖ ≤ (2 : ℝ)⁻¹ :=
        le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hu1_1 hu2_1)
      have h12_2 : ‖u1 2 + u2 2‖ ≤ (2 : ℝ)⁻¹ :=
        le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hu1_2 hu2_2)
      have hv12_eq : a⁻¹ • Matrix.mulVec (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) (v1 + v2) = u1 + u2 := by
        rw [Matrix.mulVec_add, smul_add, hu1_eq, hu2_eq]
      have hv12_le := hpull (v1 + v2) (by
        intro i; rw [hv12_eq]; fin_cases i
        · exact h12_0
        · exact h12_1
        · exact h12_2) 1
      simp [v1, v2] at hv12_le
      norm_num at hv12_le
