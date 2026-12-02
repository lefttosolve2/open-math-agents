import OMAStatements.S_mo_437908

namespace OMA.S_mo_437908_proof

open scoped Matrix.Norms.Operator

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

private def QG : Set M2ˣ :=
  {u : M2ˣ | ∀ A : M2, ‖((u⁻¹ : M2ˣ) : M2) * A * (u : M2)‖ = ‖A‖}

private lemma norm_m2 (A : M2) :
    ‖A‖ = max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := by
  have hsup (g : Fin 2 → NNReal) : Finset.univ.sup g = max (g 0) (g 1) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup (f := g) (Finset.mem_univ (0 : Fin 2)))
        (Finset.le_sup (f := g) (Finset.mem_univ (1 : Fin 2)))
  rw [Matrix.linfty_opNorm_def, hsup]
  simp only [Fin.sum_univ_two, NNReal.coe_max, NNReal.coe_add, coe_nnnorm]

private lemma norm_m2_of (a b c d : ℂ) :
    ‖(!![a, b; c, d] : M2)‖ = max (‖a‖ + ‖b‖) (‖c‖ + ‖d‖) := by
  rw [norm_m2]
  simp

private lemma eta_m2 (A : M2) : A = !![A 0 0, A 0 1; A 1 0, A 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma one_m2_eq : (1 : M2) = !![1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

private lemma mul_m2_of (a b c d e f g h : ℂ) :
    (!![a, b; c, d] : M2) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma smul_m2_of (z a b c d : ℂ) :
    z • (!![a, b; c, d] : M2) = !![z * a, z * b; z * c, z * d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma one_mem_QG : (1 : M2ˣ) ∈ QG := by
  intro A
  simp

private def swapUnit : M2ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by
    rw [mul_m2_of, one_m2_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    rw [mul_m2_of, one_m2_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private lemma swapUnit_mem_QG : swapUnit ∈ QG := by
  intro A
  have hJ : ((swapUnit⁻¹ : M2ˣ) : M2) * A * (swapUnit : M2) =
      !![A 1 1, A 1 0; A 0 1, A 0 0] := by
    change (!![0, 1; 1, 0] : M2) * A * !![0, 1; 1, 0] = _
    rw [eta_m2 A, mul_m2_of, mul_m2_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hJ, norm_m2_of, norm_m2 A, max_comm, add_comm ‖A 1 1‖, add_comm ‖A 0 1‖]

private lemma mem_QG_entry_zero (u : M2ˣ) (hu : u ∈ QG) :
    u.val 0 0 = 0 ∨ u.val 0 1 = 0 := by
  by_contra hne
  push_neg at hne
  obtain ⟨ha, hb⟩ := hne
  set a : ℂ := u.val 0 0
  set b : ℂ := u.val 0 1
  set c : ℂ := u.val 1 0
  set d : ℂ := u.val 1 1
  set Δ : ℂ := a * d - b * c
  have hΔ : Δ ≠ 0 := by
    simpa [Δ, a, b, c, d, Matrix.det_fin_two] using (Matrix.isUnits_det_units u).ne_zero
  have huval : (u : M2) = !![a, b; c, d] := eta_m2 u.val
  have huinv : ((u⁻¹ : M2ˣ) : M2) = Δ⁻¹ • !![d, -b; -c, a] := by
    have hBu : (Δ⁻¹ • (!![d, -b; -c, a] : M2)) * (u : M2) = 1 := by
      have h11 : Δ⁻¹ * d * a + Δ⁻¹ * -b * c = 1 := by
        calc Δ⁻¹ * d * a + Δ⁻¹ * -b * c = Δ⁻¹ * Δ := by simp only [Δ]; ring
          _ = 1 := inv_mul_cancel₀ hΔ
      have h12 : Δ⁻¹ * d * b + Δ⁻¹ * -b * d = 0 := by ring
      have h21 : Δ⁻¹ * -c * a + Δ⁻¹ * a * c = 0 := by ring
      have h22 : Δ⁻¹ * -c * b + Δ⁻¹ * a * d = 1 := by
        calc Δ⁻¹ * -c * b + Δ⁻¹ * a * d = Δ⁻¹ * Δ := by simp only [Δ]; ring
          _ = 1 := inv_mul_cancel₀ hΔ
      rw [huval, smul_m2_of, mul_m2_of, h11, h12, h21, h22, one_m2_eq]
    calc ((u⁻¹ : M2ˣ) : M2)
        = 1 * ((u⁻¹ : M2ˣ) : M2) := (one_mul _).symm
      _ = ((Δ⁻¹ • (!![d, -b; -c, a] : M2)) * (u : M2)) * ((u⁻¹ : M2ˣ) : M2) := by rw [hBu]
      _ = (Δ⁻¹ • (!![d, -b; -c, a] : M2)) * ((u : M2) * ((u⁻¹ : M2ˣ) : M2)) := mul_assoc _ _ _
      _ = (Δ⁻¹ • (!![d, -b; -c, a] : M2)) * 1 := by
            rw [show (u : M2) * ((u⁻¹ : M2ˣ) : M2) = 1 from u.val_inv]
      _ = Δ⁻¹ • !![d, -b; -c, a] := mul_one _
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ
  have hmax_mul (x y r : ℝ) (hr : 0 ≤ r) : max (x * r) (y * r) = max x y * r := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h hr)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h hr)]
  have hconj (A : M2) : ‖(!![d, -b; -c, a] : M2) * A * !![a, b; c, d]‖ = ‖Δ‖ * ‖A‖ := by
    have h1 := hu A
    rw [huinv, huval, smul_mul_assoc, smul_mul_assoc, norm_smul, norm_inv] at h1
    calc ‖(!![d, -b; -c, a] : M2) * A * !![a, b; c, d]‖
        = ‖Δ‖ * (‖Δ‖⁻¹ * ‖(!![d, -b; -c, a] : M2) * A * !![a, b; c, d]‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hΔ_pos.ne', one_mul]
      _ = ‖Δ‖ * ‖A‖ := by rw [h1]
  have hE00 : ‖Δ‖ = max ‖d‖ ‖c‖ * (‖a‖ + ‖b‖) := by
    have h := hconj !![1, 0; 0, 0]
    have hmul : (!![d, -b; -c, a] : M2) * !![1, 0; 0, 0] * !![a, b; c, d] =
        !![d * a, d * b; -(c * a), -(c * b)] := by
      rw [mul_m2_of, mul_m2_of]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hnorm : ‖(!![1, 0; 0, 0] : M2)‖ = 1 := by rw [norm_m2_of]; simp
    rw [hmul, hnorm, mul_one, norm_m2_of] at h
    simp only [norm_neg, norm_mul, ← mul_add] at h
    rw [hmax_mul _ _ _ (add_nonneg (norm_nonneg a) (norm_nonneg b))] at h
    exact h.symm
  have hE00' : ‖Δ‖ = ‖a‖ * max ‖d‖ ‖c‖ + ‖b‖ * max ‖d‖ ‖c‖ := by
    rw [hE00]; ring
  have htri : ‖Δ‖ ≤ ‖a‖ * ‖d‖ + ‖b‖ * ‖c‖ := by
    calc ‖Δ‖ = ‖a * d - b * c‖ := rfl
      _ ≤ ‖a * d‖ + ‖b * c‖ := norm_sub_le _ _
      _ = ‖a‖ * ‖d‖ + ‖b‖ * ‖c‖ := by rw [norm_mul, norm_mul]
  have hd_eq : ‖d‖ = max ‖d‖ ‖c‖ := by
    by_contra hne'
    have hlt : ‖d‖ < max ‖d‖ ‖c‖ := lt_of_le_of_ne (le_max_left _ _) hne'
    have h1 : ‖a‖ * ‖d‖ < ‖a‖ * max ‖d‖ ‖c‖ := mul_lt_mul_of_pos_left hlt ha_pos
    have h2 : ‖b‖ * ‖c‖ ≤ ‖b‖ * max ‖d‖ ‖c‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hb_pos.le
    linarith
  have hc_eq : ‖c‖ = max ‖d‖ ‖c‖ := by
    by_contra hne'
    have hlt : ‖c‖ < max ‖d‖ ‖c‖ := lt_of_le_of_ne (le_max_right _ _) hne'
    have h1 : ‖a‖ * ‖d‖ ≤ ‖a‖ * max ‖d‖ ‖c‖ :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ha_pos.le
    have h2 : ‖b‖ * ‖c‖ < ‖b‖ * max ‖d‖ ‖c‖ := mul_lt_mul_of_pos_left hlt hb_pos
    linarith
  have hcd_norm : ‖c‖ = ‖d‖ := hc_eq.trans hd_eq.symm
  have hΔ_eq1 : ‖Δ‖ = ‖c‖ * (‖a‖ + ‖b‖) := by rw [hE00, ← hc_eq]
  have hc_pos : 0 < ‖c‖ := by
    rcases (norm_nonneg c).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul] at hΔ_eq1
      linarith
    · exact hpos
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hE11 : ‖Δ‖ = max ‖b‖ ‖a‖ * (‖c‖ + ‖d‖) := by
    have h := hconj !![0, 0; 0, 1]
    have hmul : (!![d, -b; -c, a] : M2) * !![0, 0; 0, 1] * !![a, b; c, d] =
        !![-(b * c), -(b * d); a * c, a * d] := by
      rw [mul_m2_of, mul_m2_of]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hnorm : ‖(!![0, 0; 0, 1] : M2)‖ = 1 := by rw [norm_m2_of]; simp
    rw [hmul, hnorm, mul_one, norm_m2_of] at h
    simp only [norm_neg, norm_mul, ← mul_add] at h
    rw [hmax_mul _ _ _ (add_nonneg (norm_nonneg c) (norm_nonneg d))] at h
    exact h.symm
  have hab_norm : ‖a‖ = ‖b‖ := by
    have hmul_eq : ‖c‖ * (‖a‖ + ‖b‖) = ‖c‖ * (2 * max ‖b‖ ‖a‖) := by
      rw [← hΔ_eq1, hE11, ← hcd_norm]
      ring
    have hsum : ‖a‖ + ‖b‖ = 2 * max ‖b‖ ‖a‖ := mul_left_cancel₀ hc_pos.ne' hmul_eq
    linarith [le_max_left ‖b‖ ‖a‖, le_max_right ‖b‖ ‖a‖]
  have hΔ_eq2 : ‖Δ‖ = 2 * ‖a‖ * ‖c‖ := by
    rw [hΔ_eq1, ← hab_norm]
    ring
  have had_eq : a * d = -(b * c) := by
    have hpara : ‖a * d - b * c‖ ^ 2 + ‖a * d + b * c‖ ^ 2 =
        2 * (‖a * d‖ ^ 2 + ‖b * c‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im]
      ring
    have h1 : ‖a * d - b * c‖ = 2 * ‖a‖ * ‖c‖ := hΔ_eq2
    have h2 : ‖a * d‖ = ‖a‖ * ‖c‖ := by rw [norm_mul, ← hcd_norm]
    have h3 : ‖b * c‖ = ‖a‖ * ‖c‖ := by rw [norm_mul, ← hab_norm]
    rw [h1, h2, h3] at hpara
    have hsq : ‖a * d + b * c‖ ^ 2 = 0 := by
      have hring : (2 * ‖a‖ * ‖c‖) ^ 2 + ‖a * d + b * c‖ ^ 2 -
          2 * ((‖a‖ * ‖c‖) ^ 2 + (‖a‖ * ‖c‖) ^ 2) = ‖a * d + b * c‖ ^ 2 := by ring
      linarith
    have hzero : a * d + b * c = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact eq_neg_of_add_eq_zero_left hzero
  have hac_norm : ‖a‖ = ‖c‖ := by
    have h := hconj !![0, 1; 0, 0]
    have hmul : (!![d, -b; -c, a] : M2) * !![0, 1; 0, 0] * !![a, b; c, d] =
        !![d * c, d * d; -(c * c), -(c * d)] := by
      rw [mul_m2_of, mul_m2_of]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hnorm : ‖(!![0, 1; 0, 0] : M2)‖ = 1 := by rw [norm_m2_of]; simp
    rw [hmul, hnorm, mul_one, norm_m2_of] at h
    simp only [norm_neg, norm_mul, ← hcd_norm, max_self] at h
    have hmul_eq : ‖c‖ * (2 * ‖a‖) = ‖c‖ * (2 * ‖c‖) := by
      calc ‖c‖ * (2 * ‖a‖) = 2 * ‖a‖ * ‖c‖ := by ring
        _ = ‖Δ‖ := hΔ_eq2.symm
        _ = ‖c‖ * ‖c‖ + ‖c‖ * ‖c‖ := h.symm
        _ = ‖c‖ * (2 * ‖c‖) := by ring
    have h2 := mul_left_cancel₀ hc_pos.ne' hmul_eq
    linarith
  set ζ : ℂ := -(a / c)
  have hζ_norm : ‖ζ‖ = 1 := by
    simp only [ζ, norm_neg, norm_div, hac_norm, div_self hc_pos.ne']
  have hM_norm : ‖(!![1, ζ; 0, 0] : M2)‖ = 2 := by
    rw [norm_m2_of]
    simp only [norm_one, hζ_norm, norm_zero, add_zero]
    norm_num
  have hmul : (!![d, -b; -c, a] : M2) * !![1, ζ; 0, 0] * !![a, b; c, d] =
      !![0, 2 * (d * b); 0, -(2 * (c * b))] := by
    have hstep1 : (!![d, -b; -c, a] : M2) * !![1, ζ; 0, 0] = !![d, d * ζ; -c, -c * ζ] := by
      rw [mul_m2_of]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hstep1, mul_m2_of]
    have hζc : ζ * c = -a := by simp only [ζ, neg_mul, div_mul_cancel₀ a hc_ne]
    have h11 : d * a + d * ζ * c = 0 := by
      calc d * a + d * ζ * c = d * a + d * (ζ * c) := by ring
        _ = d * a + d * (-a) := by rw [hζc]
        _ = 0 := by ring
    have h12 : d * b + d * ζ * d = 2 * (d * b) := by
      apply mul_right_cancel₀ hc_ne
      calc (d * b + d * ζ * d) * c = d * b * c + d * d * (ζ * c) := by ring
        _ = d * b * c + d * d * (-a) := by rw [hζc]
        _ = d * b * c - d * (a * d) := by ring
        _ = d * b * c - d * (-(b * c)) := by rw [had_eq]
        _ = 2 * (d * b) * c := by ring
    have h21 : -c * a + -c * ζ * c = 0 := by
      calc -c * a + -c * ζ * c = -c * a - c * (ζ * c) := by ring
        _ = -c * a - c * (-a) := by rw [hζc]
        _ = 0 := by ring
    have h22 : -c * b + -c * ζ * d = -(2 * (c * b)) := by
      calc -c * b + -c * ζ * d = -c * b - (ζ * c) * d := by ring
        _ = -c * b - (-a) * d := by rw [hζc]
        _ = -c * b + a * d := by ring
        _ = -c * b + -(b * c) := by rw [had_eq]
        _ = -(2 * (c * b)) := by ring
    rw [h11, h12, h21, h22]
  have h := hconj !![1, ζ; 0, 0]
  rw [hmul, hM_norm, norm_m2_of] at h
  simp only [norm_zero, zero_add, norm_neg, norm_mul, Complex.norm_two, ← hcd_norm, ← hab_norm,
    max_self] at h
  rw [hΔ_eq2] at h
  have hpos : 0 < ‖a‖ * ‖c‖ := mul_pos ha_pos hc_pos
  have hcontra : 2 * (‖a‖ * ‖c‖) = 4 * (‖a‖ * ‖c‖) := by
    calc 2 * (‖a‖ * ‖c‖) = 2 * (‖c‖ * ‖a‖) := by ring
      _ = 2 * ‖a‖ * ‖c‖ * 2 := h
      _ = 4 * (‖a‖ * ‖c‖) := by ring
  linarith

private lemma not_isPreconnected_QG : ¬ IsPreconnected QG := by
  intro hQG
  let U₁ : Set M2ˣ := {u : M2ˣ | u.val 0 0 ≠ 0}
  let U₂ : Set M2ˣ := {u : M2ˣ | u.val 0 1 ≠ 0}
  have hU₁ : IsOpen U₁ :=
    isOpen_compl_singleton.preimage (Units.continuous_val.matrix_elem 0 0)
  have hU₂ : IsOpen U₂ :=
    isOpen_compl_singleton.preimage (Units.continuous_val.matrix_elem 0 1)
  have hcov : QG ⊆ U₁ ∪ U₂ := by
    intro u _
    by_contra h
    simp only [U₁, U₂, Set.mem_union, Set.mem_setOf_eq, not_or, not_ne_iff] at h
    have hdet : (u : M2).det ≠ 0 := (Matrix.isUnits_det_units u).ne_zero
    rw [Matrix.det_fin_two, h.1, h.2] at hdet
    simp at hdet
  have h1U₁ : (QG ∩ U₁).Nonempty := ⟨1, one_mem_QG, by simp [U₁, Matrix.one_apply]⟩
  have hJU₂ : (QG ∩ U₂).Nonempty := ⟨swapUnit, swapUnit_mem_QG, by simp [U₂, swapUnit]⟩
  obtain ⟨u, huQG, hu1, hu2⟩ := hQG U₁ U₂ hU₁ hU₂ hcov h1U₁ hJU₂
  rcases mem_QG_entry_zero u huQG with h0 | h1
  · exact hu1 h0
  · exact hu2 h1

private noncomputable def mkUnit2 (a b c d : ℂ) (h : a * d - b * c ≠ 0) : M2ˣ where
  val := !![a, b; c, d]
  inv := (a * d - b * c)⁻¹ • !![d, -b; -c, a]
  val_inv := by
    have h11 : a * ((a * d - b * c)⁻¹ * d) + b * ((a * d - b * c)⁻¹ * -c) = 1 := by
      calc a * ((a * d - b * c)⁻¹ * d) + b * ((a * d - b * c)⁻¹ * -c)
          = (a * d - b * c) * (a * d - b * c)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h
    have h12 : a * ((a * d - b * c)⁻¹ * -b) + b * ((a * d - b * c)⁻¹ * a) = 0 := by ring
    have h21 : c * ((a * d - b * c)⁻¹ * d) + d * ((a * d - b * c)⁻¹ * -c) = 0 := by ring
    have h22 : c * ((a * d - b * c)⁻¹ * -b) + d * ((a * d - b * c)⁻¹ * a) = 1 := by
      calc c * ((a * d - b * c)⁻¹ * -b) + d * ((a * d - b * c)⁻¹ * a)
          = (a * d - b * c) * (a * d - b * c)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h
    rw [smul_m2_of, mul_m2_of, h11, h12, h21, h22, one_m2_eq]
  inv_val := by
    have h11 : (a * d - b * c)⁻¹ * d * a + (a * d - b * c)⁻¹ * -b * c = 1 := by
      calc (a * d - b * c)⁻¹ * d * a + (a * d - b * c)⁻¹ * -b * c
          = (a * d - b * c)⁻¹ * (a * d - b * c) := by ring
        _ = 1 := inv_mul_cancel₀ h
    have h12 : (a * d - b * c)⁻¹ * d * b + (a * d - b * c)⁻¹ * -b * d = 0 := by ring
    have h21 : (a * d - b * c)⁻¹ * -c * a + (a * d - b * c)⁻¹ * a * c = 0 := by ring
    have h22 : (a * d - b * c)⁻¹ * -c * b + (a * d - b * c)⁻¹ * a * d = 1 := by
      calc (a * d - b * c)⁻¹ * -c * b + (a * d - b * c)⁻¹ * a * d
          = (a * d - b * c)⁻¹ * (a * d - b * c) := by ring
        _ = 1 := inv_mul_cancel₀ h
    rw [smul_m2_of, mul_m2_of, h11, h12, h21, h22, one_m2_eq]

private lemma continuous_mkUnit2 {X : Type*} [TopologicalSpace X]
    {a b c d : X → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d)
    (h : ∀ x, a x * d x - b x * c x ≠ 0) :
    Continuous fun x => mkUnit2 (a x) (b x) (c x) (d x) (h x) := by
  rw [Units.continuous_iff]
  constructor
  · change Continuous fun x => (!![a x, b x; c x, d x] : M2)
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · simpa using ha
    · simpa using hb
    · simpa using hc
    · simpa using hd
  · have hdet : Continuous fun x => (a x * d x - b x * c x)⁻¹ :=
      ((ha.mul hd).sub (hb.mul hc)).inv₀ h
    have hadj : Continuous fun x => (!![d x, -b x; -c x, a x] : M2) := by
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j
      · change Continuous d; exact hd
      · change Continuous fun x => -b x; exact hb.neg
      · change Continuous fun x => -c x; exact hc.neg
      · change Continuous a; exact ha
    change Continuous fun x => (a x * d x - b x * c x)⁻¹ • (!![d x, -b x; -c x, a x] : M2)
    exact hdet.smul hadj

private noncomputable def pathOfEntries {u₁ u₂ : M2ˣ}
    (a b c d : unitInterval → ℂ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (hdet : ∀ t, a t * d t - b t * c t ≠ 0)
    (h0 : mkUnit2 (a 0) (b 0) (c 0) (d 0) (hdet 0) = u₁)
    (h1 : mkUnit2 (a 1) (b 1) (c 1) (d 1) (hdet 1) = u₂) : Path u₁ u₂ where
  toFun t := mkUnit2 (a t) (b t) (c t) (d t) (hdet t)
  continuous_toFun := continuous_mkUnit2 ha hb hc hd hdet
  source' := h0
  target' := h1

private def tC (t : unitInterval) : ℂ := ((t : ℝ) : ℂ)

private lemma continuous_tC : Continuous tC :=
  Complex.continuous_ofReal.comp continuous_subtype_val

private lemma joinedIn_seg {z w : ℂ}
    (h : ∀ t : unitInterval, (1 - tC t) * z + tC t * w ≠ 0) :
    JoinedIn ({0}ᶜ : Set ℂ) z w :=
  ⟨{ toFun := fun t => (1 - tC t) * z + tC t * w
     continuous_toFun :=
       ((continuous_const.sub continuous_tC).mul continuous_const).add
         (continuous_tC.mul continuous_const)
     source' := by simp [tC]
     target' := by simp [tC] },
   fun t => h t⟩

private lemma joinedIn_compl_zero (z : ℂ) (hz : z ≠ 0) :
    JoinedIn ({0}ᶜ : Set ℂ) z 1 := by
  by_cases hzim : z.im = 0
  · have hzre : z.re ≠ 0 := by
      intro hre
      exact hz (Complex.ext hre hzim)
    have h1 : JoinedIn ({0}ᶜ : Set ℂ) z Complex.I := by
      refine joinedIn_seg fun t ht => ?_
      have him : (t : ℝ) = 0 := by
        have := congr_arg Complex.im ht
        simpa only [tC, hzim, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_im,
          sub_self, mul_zero, zero_mul, add_zero, zero_add, mul_one] using this
      have hre : (1 - (t : ℝ)) * z.re = 0 := by
        have := congr_arg Complex.re ht
        simpa only [tC, hzim, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_re,
          sub_self, mul_zero, zero_mul, sub_zero, add_zero] using this
      rw [him, sub_zero, one_mul] at hre
      exact hzre hre
    have h2 : JoinedIn ({0}ᶜ : Set ℂ) Complex.I 1 := by
      refine joinedIn_seg fun t ht => ?_
      have him : 1 - (t : ℝ) = 0 := by
        have := congr_arg Complex.im ht
        simpa only [tC, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_im,
          sub_self, mul_zero, zero_mul, add_zero, mul_one] using this
      have hre : (t : ℝ) = 0 := by
        have := congr_arg Complex.re ht
        simpa only [tC, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_re,
          sub_self, mul_zero, zero_mul, sub_zero, zero_add, mul_one] using this
      linarith
    exact h1.trans h2
  · refine joinedIn_seg fun t ht => ?_
    by_cases ht1 : (t : ℝ) = 1
    · have h1 : tC t = 1 := by simp [tC, ht1]
      rw [h1] at ht
      simp at ht
    · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
      have him : (1 - (t : ℝ)) * z.im = 0 := by
        have := congr_arg Complex.im ht
        simpa only [tC, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_im, sub_self, zero_mul, add_zero, mul_one] using this
      rcases mul_eq_zero.mp him with h1 | h2
      · linarith
      · exact hzim h2

private lemma joined_one (u : M2ˣ) : Joined u 1 := by
  have hstep1 : ∃ u₁ : M2ˣ, u₁.val 0 0 ≠ 0 ∧ Joined u u₁ := by
    by_cases ha0 : u.val 0 0 = 0
    · set b : ℂ := u.val 0 1
      set c : ℂ := u.val 1 0
      set d : ℂ := u.val 1 1
      have hdet : u.val 0 0 * d - b * c ≠ 0 := by
        simpa [b, c, d, Matrix.det_fin_two] using (Matrix.isUnits_det_units u).ne_zero
      rw [ha0, zero_mul, zero_sub] at hdet
      have hc : c ≠ 0 := fun hc0 => hdet (by simp [hc0])
      have hdet_t : ∀ t : unitInterval, (tC t * c) * d - (b + tC t * d) * c ≠ 0 := by
        intro t
        have heq : (tC t * c) * d - (b + tC t * d) * c = -(b * c) := by ring
        rw [heq]
        exact hdet
      let u₁ : M2ˣ := mkUnit2 c (b + d) c d (by simpa [tC] using hdet_t 1)
      refine ⟨u₁, by simpa [u₁, mkUnit2] using hc, ⟨pathOfEntries
        (fun t => tC t * c) (fun t => b + tC t * d) (fun _ => c) (fun _ => d)
        (continuous_tC.mul continuous_const)
        (continuous_const.add (continuous_tC.mul continuous_const))
        continuous_const continuous_const hdet_t ?_ ?_⟩⟩
      · apply Units.val_injective
        change (!![tC 0 * c, b + tC 0 * d; c, d] : M2) = u.val
        rw [eta_m2 u.val, ha0]
        simp [tC, b, c, d]
      · apply Units.val_injective
        change (!![tC 1 * c, b + tC 1 * d; c, d] : M2) = !![c, b + d; c, d]
        simp [tC]
    · exact ⟨u, ha0, Joined.refl u⟩
  obtain ⟨u₁, ha₁, hu_u₁⟩ := hstep1
  set a₁ : ℂ := u₁.val 0 0
  set b₁ : ℂ := u₁.val 0 1
  set c₁ : ℂ := u₁.val 1 0
  set d₁ : ℂ := u₁.val 1 1
  have hdet₁ : a₁ * d₁ - b₁ * c₁ ≠ 0 := by
    simpa [a₁, b₁, c₁, d₁, Matrix.det_fin_two] using (Matrix.isUnits_det_units u₁).ne_zero
  set k : ℂ := c₁ / a₁
  have hdet₂ : ∀ t : unitInterval,
      a₁ * (d₁ - tC t * k * b₁) - b₁ * (c₁ - tC t * k * a₁) ≠ 0 := by
    intro t
    have heq : a₁ * (d₁ - tC t * k * b₁) - b₁ * (c₁ - tC t * k * a₁) = a₁ * d₁ - b₁ * c₁ := by
      ring
    rw [heq]
    exact hdet₁
  set d₂ : ℂ := d₁ - k * b₁
  have hd₂_det : a₁ * d₂ - b₁ * 0 ≠ 0 := by
    have h1 := hdet₂ 1
    have hkc : c₁ - 1 * k * a₁ = 0 := by
      simp only [one_mul, k, div_mul_cancel₀ c₁ ha₁, sub_self]
    have ht1 : tC 1 = 1 := by simp [tC]
    rw [ht1, hkc, one_mul] at h1
    exact h1
  have hd₂ : d₂ ≠ 0 := fun h0 => hd₂_det (by simp [h0])
  let u₂ : M2ˣ := mkUnit2 a₁ b₁ 0 d₂ hd₂_det
  have hu₁_u₂ : Joined u₁ u₂ := by
    refine ⟨pathOfEntries
      (fun _ => a₁) (fun _ => b₁) (fun t => c₁ - tC t * k * a₁) (fun t => d₁ - tC t * k * b₁)
      continuous_const continuous_const
      (continuous_const.sub ((continuous_tC.mul continuous_const).mul continuous_const))
      (continuous_const.sub ((continuous_tC.mul continuous_const).mul continuous_const))
      hdet₂ ?_ ?_⟩
    · apply Units.val_injective
      change (!![a₁, b₁; c₁ - tC 0 * k * a₁, d₁ - tC 0 * k * b₁] : M2) = u₁.val
      rw [eta_m2 u₁.val]
      simp [tC, a₁, b₁, c₁, d₁]
    · apply Units.val_injective
      change (!![a₁, b₁; c₁ - tC 1 * k * a₁, d₁ - tC 1 * k * b₁] : M2) = !![a₁, b₁; 0, d₂]
      have hkc : c₁ - tC 1 * k * a₁ = 0 := by
        simp [tC, k, div_mul_cancel₀ c₁ ha₁]
      have hkd : d₁ - tC 1 * k * b₁ = d₂ := by
        simp [tC, d₂]
      rw [hkc, hkd]
  have hdet₃ : ∀ t : unitInterval, a₁ * d₂ - ((1 - tC t) * b₁) * 0 ≠ 0 := by
    intro t
    simp only [mul_zero, sub_zero]
    exact mul_ne_zero ha₁ hd₂
  let u₃ : M2ˣ := mkUnit2 a₁ 0 0 d₂ (by simpa [tC] using hdet₃ 1)
  have hu₂_u₃ : Joined u₂ u₃ := by
    refine ⟨pathOfEntries
      (fun _ => a₁) (fun t => (1 - tC t) * b₁) (fun _ => 0) (fun _ => d₂)
      continuous_const ((continuous_const.sub continuous_tC).mul continuous_const)
      continuous_const continuous_const hdet₃ ?_ ?_⟩
    · apply Units.val_injective
      change (!![a₁, (1 - tC 0) * b₁; 0, d₂] : M2) = !![a₁, b₁; 0, d₂]
      simp [tC]
    · apply Units.val_injective
      change (!![a₁, (1 - tC 1) * b₁; 0, d₂] : M2) = !![a₁, 0; 0, d₂]
      simp [tC]
  obtain ⟨γ₁, hγ₁⟩ := joinedIn_compl_zero a₁ ha₁
  obtain ⟨γ₂, hγ₂⟩ := joinedIn_compl_zero d₂ hd₂
  have hdet₄ : ∀ t : unitInterval, γ₁ t * γ₂ t - 0 * 0 ≠ 0 := by
    intro t
    simp only [mul_zero, sub_zero]
    exact mul_ne_zero (hγ₁ t) (hγ₂ t)
  have hu₃_1 : Joined u₃ 1 := by
    refine ⟨pathOfEntries
      (fun t => γ₁ t) (fun _ => 0) (fun _ => 0) (fun t => γ₂ t)
      γ₁.continuous continuous_const continuous_const γ₂.continuous hdet₄ ?_ ?_⟩
    · apply Units.val_injective
      change (!![γ₁ 0, 0; 0, γ₂ 0] : M2) = !![a₁, 0; 0, d₂]
      simp
    · apply Units.val_injective
      change (!![γ₁ 1, 0; 0, γ₂ 1] : M2) = (1 : M2)
      rw [one_m2_eq]
      simp
  exact hu_u₁.trans (hu₁_u₂.trans (hu₂_u₃.trans hu₃_1))

private lemma isPathConnected_univ_M2Units : IsPathConnected (Set.univ : Set M2ˣ) := by
  refine ⟨1, Set.mem_univ _, fun u _ => ?_⟩
  rw [joinedIn_univ]
  exact (joined_one u).symm

private lemma no_retraction :
    ¬ ∃ r : M2ˣ → QG, Continuous r ∧ ∀ u : QG, r u.1 = u := by
  rintro ⟨r, hr_cont, hr_ret⟩
  let f : M2ˣ → M2ˣ := fun u => (r u).1
  have hf_cont : Continuous f := continuous_subtype_val.comp hr_cont
  have hf_img : f '' Set.univ = QG := by
    ext u
    simp only [Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      exact (r v).2
    · intro hu
      exact ⟨u, congr_arg Subtype.val (hr_ret ⟨u, hu⟩)⟩
  have hQG : IsPreconnected QG :=
    hf_img ▸ isPathConnected_univ_M2Units.isConnected.isPreconnected.image f hf_cont.continuousOn
  exact not_isPreconnected_QG hQG

theorem main_proof : type_of% @OMA.S_mo_437908.main := by
  haveI : FiniteDimensional ℂ M2 :=
    (Matrix.stdBasis ℂ (Fin 2) (Fin 2)).finiteDimensional_of_finite
  refine ⟨M2, inferInstance, ⟨by rw [one_m2_eq, norm_m2_of]; simp⟩,
    FiniteDimensional.complete ℂ M2, inferInstance, no_retraction⟩

end OMA.S_mo_437908_proof

theorem OMA.solution : type_of% @OMA.S_mo_437908.main :=
  OMA.S_mo_437908_proof.main_proof
