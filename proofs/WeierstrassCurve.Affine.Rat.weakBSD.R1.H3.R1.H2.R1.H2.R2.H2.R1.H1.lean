import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1

-- Credit: @Oceanswave
/-! Proves `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R2.H2.R1.H1`: normalizes `C ≠ 0`
to `c > 0` by sign flip `(A, B, C, D) ↦ (-A, -B, -C, -D)`, reduces `A, D` modulo `c` into
`a, d ∈ [0, c)` with `a * d ≡ 1 [MOD c]`, and absorbs the integer shifts into
`Complex.exp_int_mul_two_pi_mul_I`. -/

private lemma exp_shift_int (n : ℕ) (r y : ℝ) (z : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * n *
      ((((r + (z : ℝ) : ℝ) : ℂ)) + Complex.I * (y : ℂ))) =
    Complex.exp (2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * (y : ℂ))) := by
  have harg :
      2 * Real.pi * Complex.I * n * ((((r + (z : ℝ) : ℝ) : ℂ)) + Complex.I * (y : ℂ)) =
      2 * Real.pi * Complex.I * n * (((r : ℝ) : ℂ) + Complex.I * (y : ℂ)) +
      (((n : ℤ) * z : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h2 E hE
  obtain ⟨N, hN, hmod⟩ := h2 E
  refine ⟨N, hN, fun A B C D hdet hNC hCne t ht => ?_⟩
  let A₁ : ℤ := if 0 < C then A else -A
  let B₁ : ℤ := if 0 < C then B else -B
  let C₁ : ℤ := if 0 < C then C else -C
  let D₁ : ℤ := if 0 < C then D else -D
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    split_ifs with h
    · exact h
    · omega
  have hdet₁ : A₁ * D₁ - B₁ * C₁ = 1 := by
    dsimp only [A₁, B₁, C₁, D₁]
    split_ifs
    · exact hdet
    · linear_combination hdet
  have hNC₁ : (N : ℤ) ∣ C₁ := by
    dsimp only [C₁]
    split_ifs
    · exact hNC
    · exact dvd_neg.mpr hNC
  have hAC_eq : (A : ℝ) / (C : ℝ) = (A₁ : ℝ) / (C₁ : ℝ) := by
    dsimp only [A₁, C₁]
    split_ifs
    · rfl
    · push_cast
      rw [neg_div_neg_eq]
  have hCsq_eq : (C : ℝ) ^ 2 = (C₁ : ℝ) ^ 2 := by
    dsimp only [C₁]
    split_ifs
    · rfl
    · push_cast
      rw [neg_sq]
  have hDC_eq : -(D : ℝ) / (C : ℝ) = -(D₁ : ℝ) / (C₁ : ℝ) := by
    dsimp only [D₁, C₁]
    split_ifs
    · rfl
    · push_cast
      rw [neg_neg, div_neg, neg_div]
  let c : ℕ := C₁.toNat
  have hc_pos : 0 < c := by
    dsimp only [c]
    omega
  have hc_cast : (c : ℤ) = C₁ := Int.toNat_of_nonneg hC₁_pos.le
  have hc_castR : (c : ℝ) = (C₁ : ℝ) := by
    rw [← hc_cast]
    push_cast
    rfl
  have hc_neR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hNc : N ∣ c := Int.natCast_dvd_natCast.mp (hc_cast.symm ▸ hNC₁)
  let a : ℕ := (A₁ % (c : ℤ)).toNat
  let d : ℕ := (D₁ % (c : ℤ)).toNat
  have ha_mod_nn : 0 ≤ A₁ % (c : ℤ) := Int.emod_nonneg A₁ (by omega)
  have hd_mod_nn : 0 ≤ D₁ % (c : ℤ) := Int.emod_nonneg D₁ (by omega)
  have ha_cast : (a : ℤ) = A₁ % (c : ℤ) := Int.toNat_of_nonneg ha_mod_nn
  have hd_cast : (d : ℤ) = D₁ % (c : ℤ) := Int.toNat_of_nonneg hd_mod_nn
  have ha_lt : a < c := by
    have hlt : A₁ % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos A₁ (by omega)
    omega
  have hd_lt : d < c := by
    have hlt : D₁ % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos D₁ (by omega)
    omega
  have hcong : a * d ≡ 1 [MOD c] := by
    rw [← Int.natCast_modEq_iff]
    push_cast
    rw [ha_cast, hd_cast]
    have h1 : A₁ % (c : ℤ) ≡ A₁ [ZMOD (c : ℤ)] := Int.mod_modEq A₁ (c : ℤ)
    have h2' : D₁ % (c : ℤ) ≡ D₁ [ZMOD (c : ℤ)] := Int.mod_modEq D₁ (c : ℤ)
    have hmul : A₁ % (c : ℤ) * (D₁ % (c : ℤ)) ≡ A₁ * D₁ [ZMOD (c : ℤ)] := h1.mul h2'
    refine hmul.trans (Int.modEq_iff_dvd.mpr ?_)
    refine ⟨-B₁, ?_⟩
    rw [hc_cast]
    linear_combination -hdet₁
  let k : ℤ := A₁ / (c : ℤ)
  let m : ℤ := D₁ / (c : ℤ)
  have hA₁_div : (A₁ : ℝ) / (c : ℝ) = (a : ℝ) / (c : ℝ) + (k : ℝ) := by
    have hZ : A₁ = (a : ℤ) + (c : ℤ) * k := by
      rw [ha_cast]
      exact (Int.emod_add_mul_ediv A₁ (c : ℤ)).symm
    have hR : (A₁ : ℝ) = (a : ℝ) + (c : ℝ) * (k : ℝ) := by exact_mod_cast hZ
    rw [hR, add_div, mul_div_cancel_left₀ _ hc_neR]
  have hD₁_div : -(D₁ : ℝ) / (c : ℝ) = -(d : ℝ) / (c : ℝ) + ((-m : ℤ) : ℝ) := by
    have hZ : D₁ = (d : ℤ) + (c : ℤ) * m := by
      rw [hd_cast]
      exact (Int.emod_add_mul_ediv D₁ (c : ℤ)).symm
    have hR : (D₁ : ℝ) = (d : ℝ) + (c : ℝ) * (m : ℝ) := by exact_mod_cast hZ
    rw [hR, Int.cast_neg]
    field_simp [hc_neR]
    ring
  rw [hAC_eq, hCsq_eq, hDC_eq, ← hc_castR, hA₁_div, hD₁_div]
  have hL :
      (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n *
        (((((a : ℝ) / (c : ℝ) + (k : ℝ) : ℝ) : ℂ)) +
          Complex.I * ((1 / ((c : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
      (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n *
        ((((a : ℝ) / (c : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((c : ℝ) ^ 2 * t) : ℝ) : ℂ)))) := by
    refine tsum_congr fun n => ?_
    rw [exp_shift_int n ((a : ℝ) / (c : ℝ)) (1 / ((c : ℝ) ^ 2 * t)) k]
  have hR :
      (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n *
        ((((-(d : ℝ) / (c : ℝ) + ((-m : ℤ) : ℝ) : ℝ) : ℂ)) + Complex.I * (t : ℂ)))) =
      (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n *
        ((((-(d : ℝ) / (c : ℝ) : ℝ) : ℂ)) + Complex.I * (t : ℂ)))) := by
    refine tsum_congr fun n => ?_
    rw [exp_shift_int n (-(d : ℝ) / (c : ℝ)) t (-m)]
  rw [hL, hR]
  exact hmod c hc_pos hNc a d ha_lt hd_lt hcong t ht
