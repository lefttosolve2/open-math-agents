import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1

/-!
Proof of `OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1.H1`:
reduces base-`b` normality of irrational algebraic integers to the interval `(0, 1 / 2)`
via fractional part and digit-complement reflection `y ↦ 1 - y`.
-/

theorem OMA.solution : OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1.H1 := by
  intro h x hx_int hx_irr b hb hb_pow
  set y : ℝ := Int.fract x with hy_def
  have hfract_yx : Int.fract y = Int.fract x := Int.fract_fract x
  have hnorm_iff : NormalNumber.IsNormalInBase b y → NormalNumber.IsNormalInBase b x := by
    intro hy k w hw
    have hseq : ∀ m, NormalNumber.digitSeq b x m = NormalNumber.digitSeq b y m := fun m => by
      simp [NormalNumber.digitSeq, hfract_yx]
    simpa only [hseq] using hy k w hw
  have hy_int : IsIntegral ℤ y := by
    rw [hy_def, Int.fract]
    exact hx_int.sub (isIntegral_intCast ⌊x⌋)
  have hy_irr : Irrational y := by
    intro ⟨q, hq⟩
    apply hx_irr
    refine ⟨q + (⌊x⌋ : ℚ), ?_⟩
    push_cast
    linarith [hq, Int.fract_add_floor x]
  have hy_nonneg : 0 ≤ y := Int.fract_nonneg x
  have hy_lt_one : y < 1 := Int.fract_lt_one x
  have hy_ne_zero : y ≠ 0 := by
    intro h0
    apply hy_irr
    exact ⟨0, by simp [h0]⟩
  have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg (Ne.symm hy_ne_zero)
  have hy_ne_half : y ≠ 1 / 2 := by
    intro hhalf
    apply hy_irr
    exact ⟨1 / 2, by push_cast; exact hhalf.symm⟩
  apply hnorm_iff
  rcases lt_or_gt_of_ne hy_ne_half with hy_lt_half | hy_gt_half
  · exact h y hy_pos hy_lt_half hy_int hy_irr b hb hb_pow
  · set z : ℝ := 1 - y with hz_def
    have hz_pos : 0 < z := by linarith
    have hz_lt_half : z < 1 / 2 := by linarith
    have hz_lt_one : z < 1 := by linarith
    have hz_int : IsIntegral ℤ z := isIntegral_one.sub hy_int
    have hz_irr : Irrational z := by
      intro ⟨q, hq⟩
      apply hy_irr
      refine ⟨1 - q, ?_⟩
      push_cast
      linarith
    have hz_norm : NormalNumber.IsNormalInBase b z :=
      h z hz_pos hz_lt_half hz_int hz_irr b hb hb_pow
    have hdigit_comp : ∀ m : ℕ,
        NormalNumber.digitSeq b y m = b - 1 - NormalNumber.digitSeq b z m := by
      intro m
      have hfy : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy_pos.le, hy_lt_one⟩
      have hfz : Int.fract z = z := Int.fract_eq_self.mpr ⟨hz_pos.le, hz_lt_one⟩
      simp only [NormalNumber.digitSeq, hfy, hfz]
      set M : ℕ := b ^ (m + 1) with hM_def
      have hM_pos : 0 < M := pow_pos (by omega) (m + 1)
      have hM_cast : (M : ℝ) = (b : ℝ) ^ (m + 1) := by simp [hM_def]
      rw [← hM_cast]
      set u : ℝ := (M : ℝ) * y
      set v : ℝ := (M : ℝ) * z
      have huv : u + v = (M : ℝ) := by
        simp only [u, v, hz_def]
        ring
      have hu_nonneg : 0 ≤ u := mul_nonneg (Nat.cast_nonneg M) hy_pos.le
      have hv_nonneg : 0 ≤ v := mul_nonneg (Nat.cast_nonneg M) hz_pos.le
      have hu_lt_M : u < (M : ℝ) := by
        have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        nlinarith
      set a : ℕ := ⌊u⌋₊
      have ha_le : (a : ℝ) ≤ u := Nat.floor_le hu_nonneg
      have ha_ne : (a : ℝ) ≠ u := by
        intro hau
        apply hy_irr
        refine ⟨(a : ℚ) / (M : ℚ), ?_⟩
        have hM_rne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
        push_cast
        rw [div_eq_iff hM_rne]
        linarith
      have ha_lt : (a : ℝ) < u := lt_of_le_of_ne ha_le ha_ne
      have hu_lt_a1 : u < (a : ℝ) + 1 := Nat.lt_floor_add_one u
      have ha_lt_M : a < M := by
        exact_mod_cast lt_trans ha_lt hu_lt_M
      have hv_floor : ⌊v⌋₊ = M - 1 - a := by
        rw [Nat.floor_eq_iff hv_nonneg]
        have hsub : ((M - 1 - a : ℕ) : ℝ) = (M : ℝ) - 1 - (a : ℝ) := by
          have h1 : a + 1 ≤ M := ha_lt_M
          have h2 : 1 ≤ M := by omega
          have h3 : a ≤ M - 1 := by omega
          rw [Nat.cast_sub h3, Nat.cast_sub h2, Nat.cast_one]
        constructor <;> linarith
      rw [hv_floor]
      have hM_mul : M = b * b ^ m := by
        rw [hM_def, pow_succ']
      set q : ℕ := a / b
      set r : ℕ := a % b
      have ha_div : a = b * q + r := (Nat.div_add_mod a b).symm
      have hr_lt : r < b := Nat.mod_lt a (by omega)
      have hq_lt : q < b ^ m := by
        have : b * q < b * b ^ m := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hcomp_eq : M - 1 - a = b * (b ^ m - 1 - q) + (b - 1 - r) := by
        have h1 : b * (b ^ m - 1 - q) + b * q + b = b * b ^ m := by
          have : (b ^ m - 1 - q) + q + 1 = b ^ m := by omega
          calc
            b * (b ^ m - 1 - q) + b * q + b = b * ((b ^ m - 1 - q) + q + 1) := by ring
            _ = b * b ^ m := by rw [this]
        omega
      rw [hcomp_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    intro k w hw
    let w' : Fin k → ℕ := fun j => b - 1 - w j
    have hw' : ∀ j, w' j < b := fun j => by
      have := hw j
      dsimp [w']
      omega
    have htarget := hz_norm k w' hw'
    have hpred : ∀ i : ℕ,
        (∀ j : Fin k, NormalNumber.digitSeq b y (i + j) = w j) ↔
        (∀ j : Fin k, NormalNumber.digitSeq b z (i + j) = w' j) := by
      intro i
      constructor <;> intro hi j
      · have h1 := hi j
        have h2 := hdigit_comp (i + j)
        have h3 : NormalNumber.digitSeq b z (i + j) < b :=
          Nat.mod_lt _ (by omega)
        have h4 := hw j
        dsimp [w']
        omega
      · have h1 := hi j
        have h2 := hdigit_comp (i + j)
        have h3 : NormalNumber.digitSeq b z (i + j) < b :=
          Nat.mod_lt _ (by omega)
        have h4 := hw j
        dsimp [w'] at h1
        omega
    simpa only [hpred] using htarget
