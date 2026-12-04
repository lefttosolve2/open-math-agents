import OMAStatements.S_mo_108713

open MeasureTheory OMA.S_mo_108713

namespace OMA.X_mo_108713

theorem parseval {n : ℕ} (f : Lp ℂ 2 (torusMeasure n)) :
    HasSum (fun ξ => ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2) (∫ t, ‖f t‖ ^ 2 ∂(torusMeasure n)) :=
  UnitAddTorus.hasSum_sq_mFourierCoeff f

theorem coeff_le {n : ℕ} (f : Lp ℂ 2 (torusMeasure n)) (ξ : Fin n → ℤ) :
    ‖UnitAddTorus.mFourierCoeff f ξ‖ ≤ ∫ t, ‖f t‖ ∂(torusMeasure n) := by
  have hint : Integrable (fun t => ‖f t‖) (torusMeasure n) :=
    ((Lp.memLp f).integrable (by norm_num)).norm
  unfold UnitAddTorus.mFourierCoeff
  refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_smul]
  have h1 : ‖UnitAddTorus.mFourier (-ξ) t‖ ≤ 1 := by
    have := (UnitAddTorus.mFourier (-ξ)).norm_coe_le_norm t
    rwa [UnitAddTorus.mFourier_norm] at this
  calc ‖UnitAddTorus.mFourier (-ξ) t‖ * ‖f t‖ ≤ 1 * ‖f t‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖f t‖ := one_mul _

theorem card_box (n K : ℕ) :
    ((Fintype.piFinset fun _ : Fin n => Finset.Icc (-(K : ℤ)) K).card : ℝ) = (2 * K + 1) ^ n := by
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  have : (K + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
  rw [this]; push_cast; ring

theorem split (n K : ℕ) (c : (Fin n → ℤ) → ℝ) (A B E : ℝ)
    (hA : HasSum (fun ξ => c ξ ^ 2) A)
    (hE : HasSum (fun ξ => (∑ j, ((ξ j : ℤ) : ℝ) ^ 2) * c ξ ^ 2) E)
    (hc : ∀ ξ, c ξ ^ 2 ≤ B ^ 2) :
    A ≤ (2 * K + 1) ^ n * B ^ 2 + E / ((K : ℝ) + 1) ^ 2 := by
  set S := Fintype.piFinset fun _ : Fin n => Finset.Icc (-(K : ℤ)) K
  have hK : (0 : ℝ) < ((K : ℝ) + 1) ^ 2 := by positivity
  have h1 : HasSum (fun ξ => if ξ ∈ S then B ^ 2 else 0) ((2 * K + 1) ^ n * B ^ 2) := by
    have : HasSum (fun ξ => if ξ ∈ S then B ^ 2 else (0 : ℝ))
        (∑ ξ ∈ S, if ξ ∈ S then B ^ 2 else (0 : ℝ)) :=
      hasSum_sum_of_ne_finset_zero (by intro ξ h; simp [h])
    convert this using 1
    rw [Finset.sum_congr rfl (fun ξ h => if_pos h), Finset.sum_const, nsmul_eq_mul, card_box]
  refine hasSum_le (fun ξ => ?_) hA (h1.add (hE.div_const _))
  have hs : 0 ≤ (∑ j, ((ξ j : ℤ) : ℝ) ^ 2) * c ξ ^ 2 / ((K : ℝ) + 1) ^ 2 := by positivity
  by_cases hξ : ξ ∈ S
  · simp only [hξ, if_true]; linarith [hc ξ]
  · simp only [hξ, if_false, zero_add]
    have : ∃ j, ξ j ∉ Finset.Icc (-(K : ℤ)) K := by
      by_contra h; push Not at h; exact hξ (Fintype.mem_piFinset.mpr h)
    obtain ⟨j, hj⟩ := this
    rw [Finset.mem_Icc] at hj
    have hj2 : ((K : ℝ) + 1) ^ 2 ≤ ((ξ j : ℤ) : ℝ) ^ 2 := by
      have : (K : ℤ) + 1 ≤ |ξ j| := by
        rcases le_or_gt 0 (ξ j) with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      have : ((K : ℝ) + 1) ≤ |((ξ j : ℤ) : ℝ)| := by exact_mod_cast this
      rw [← sq_abs ((ξ j : ℤ) : ℝ)]
      exact pow_le_pow_left₀ (by positivity) this 2
    have hsum : ((ξ j : ℤ) : ℝ) ^ 2 ≤ ∑ j, ((ξ j : ℤ) : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun j => ((ξ j : ℤ) : ℝ) ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ j)
    rw [le_div_iff₀ hK]
    have hc2 : 0 ≤ c ξ ^ 2 := by positivity
    nlinarith

theorem gsum {n : ℕ} (f : Lp ℂ 2 (torusMeasure n)) (g : Fin n → Lp ℂ 2 (torusMeasure n))
    (hg : ∀ (j : Fin n) (ξ : Fin n → ℤ),
      UnitAddTorus.mFourierCoeff (g j) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * UnitAddTorus.mFourierCoeff f ξ) :
    HasSum (fun ξ => (∑ j, ((ξ j : ℤ) : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2)
      ((∑ j : Fin n, ∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)) / (4 * Real.pi ^ 2)) := by
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasSum (fun ξ => 4 * Real.pi ^ 2 * ((ξ j : ℤ) : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2)
        (∫ t, ‖g j t‖ ^ 2 ∂(torusMeasure n)) := by
    intro j _
    have := parseval (g j)
    have e : (fun ξ => ‖UnitAddTorus.mFourierCoeff (g j) ξ‖ ^ 2) = (fun ξ =>
        4 * Real.pi ^ 2 * ((ξ j : ℤ) : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2) := by
      funext ξ
      rw [hg j ξ, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast]
      have : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num
      rw [this, mul_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [e] at this; exact this
  have := (hasSum_sum hj).div_const (4 * Real.pi ^ 2)
  have hpi : (4 * Real.pi ^ 2) ≠ 0 := by positivity
  have e2 : (fun ξ => (∑ j ∈ (Finset.univ : Finset (Fin n)),
      4 * Real.pi ^ 2 * ((ξ j : ℤ) : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2) / (4 * Real.pi ^ 2))
      = (fun ξ => (∑ j, ((ξ j : ℤ) : ℝ) ^ 2) * ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2) := by
    funext ξ
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e2] at this; exact this

theorem opt (n : ℕ) (hn : 1 ≤ n) (A B Dg : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hDg : 0 ≤ Dg)
    (hsplit : ∀ K : ℕ, A ≤ (2 * K + 1) ^ n * B ^ 2 + Dg / (4 * Real.pi ^ 2) / ((K : ℝ) + 1) ^ 2)
    (hB0 : B = 0 → A = 0) :
    (Real.sqrt A) ^ (1 + (n : ℝ) / 2) ≤ B * (12 * A + 12 * Dg) ^ ((n : ℝ) / 4) := by
  have hs0 : (0 : ℝ) < 1 + (n : ℝ) / 2 := by positivity
  rcases hA.eq_or_lt with h0 | hApos
  · rw [← h0, Real.sqrt_zero, Real.zero_rpow hs0.ne']
    positivity
  have hBpos : 0 < B := by
    rcases hB.eq_or_lt with h | h
    · exact absurd (hB0 h.symm) hApos.ne'
    · exact h
  set E := Dg / (4 * Real.pi ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  set u := Real.sqrt (2 * E / A) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 2 * E / A := Real.sq_sqrt (by positivity)
  set K := ⌊u⌋₊
  have hKu : (K : ℝ) ≤ u := Nat.floor_le hu0
  have huK : u < K + 1 := Nat.lt_floor_add_one u
  have hsp := hsplit K
  have hK1 : (0 : ℝ) < ((K : ℝ) + 1) ^ 2 := by positivity
  have hEhalf : E / ((K : ℝ) + 1) ^ 2 ≤ A / 2 := by
    rw [div_le_iff₀ hK1]
    have : u ^ 2 ≤ ((K : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hu0 huK.le 2
    have hEu : E = A * u ^ 2 / 2 := by rw [hu2]; field_simp
    rw [hEu]; nlinarith
  set M := 2 * u + 1 with hM
  have hM1 : 1 ≤ M := by linarith
  have hAM : A ≤ 2 * B ^ 2 * M ^ n := by
    have : ((2 * K + 1 : ℝ)) ^ n ≤ M ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
    nlinarith [sq_nonneg B]
  set X := 3 * (A + Dg) with hX
  have hMX : M ^ 2 * A ≤ X := by
    have h1 : M ^ 2 ≤ 6 * u ^ 2 + 3 := by nlinarith [sq_nonneg (u - 1)]
    have h2 : 12 * E ≤ 3 * Dg := by
      rw [hE, mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith
    have h3 : u ^ 2 * A = 2 * E := by rw [hu2]; field_simp
    nlinarith
  set s : ℝ := (n : ℝ) / 2 with hs
  have hs0' : 0 ≤ s := by positivity
  have hMn : M ^ n = (M ^ 2) ^ s := by
    rw [← Real.rpow_natCast M 2, ← Real.rpow_mul (by linarith), hs, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have hXpos : 0 < X := by positivity
  have hMs : (M ^ 2) ^ s ≤ (X / A) ^ s :=
    Real.rpow_le_rpow (by positivity) (by rw [le_div_iff₀ hApos]; exact hMX) hs0'
  have hkey : A ^ (1 + s) ≤ 2 * B ^ 2 * X ^ s := by
    rw [Real.rpow_add hApos, Real.rpow_one]
    rw [Real.div_rpow hXpos.le hApos.le] at hMs
    have hAs : 0 < A ^ s := Real.rpow_pos_of_pos hApos s
    have := hAM.trans (mul_le_mul_of_nonneg_left (hMn ▸ hMs) (by positivity))
    rw [mul_div_assoc', le_div_iff₀ hAs] at this
    linarith
  have h4 : (2 : ℝ) ≤ 4 ^ s := by
    have : (4 : ℝ) ^ s = 2 ^ n := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num), hs,
        ← Real.rpow_natCast]
      congr 1; ring
    rw [this]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hY : 12 * A + 12 * Dg = 4 * X := by rw [hX]; ring
  have hkey2 : A ^ (1 + s) ≤ B ^ 2 * (12 * A + 12 * Dg) ^ s := by
    rw [hY, Real.mul_rpow (by norm_num) hXpos.le]
    have hXs : 0 ≤ B ^ 2 * X ^ s := by positivity
    have := mul_le_mul_of_nonneg_left h4 hXs
    nlinarith
  have hL : (Real.sqrt A) ^ (1 + (n : ℝ) / 2) = (A ^ (1 + s)) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA, ← Real.rpow_mul hA, hs]; congr 1; ring
  have hR : B * (12 * A + 12 * Dg) ^ ((n : ℝ) / 4) =
      (B ^ 2 * (12 * A + 12 * Dg) ^ s) ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast B 2,
      ← Real.rpow_mul hB, ← Real.rpow_mul (by positivity), hs]
    norm_num
    left; ring_nf
  rw [hL, hR]
  exact Real.rpow_le_rpow (by positivity) hkey2 (by norm_num)

end OMA.X_mo_108713

open OMA.X_mo_108713 in
theorem OMA.solution : type_of% @OMA.S_mo_108713.main := by
  intro n hn
  refine ⟨12, 12, by norm_num, by norm_num, fun f g hg => ?_⟩
  have hB : 0 ≤ ∫ t, ‖f t‖ ∂(torusMeasure n) := integral_nonneg fun t => norm_nonneg _
  have hc2 : ∀ ξ, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 ≤ (∫ t, ‖f t‖ ∂(torusMeasure n)) ^ 2 :=
    fun ξ => pow_le_pow_left₀ (norm_nonneg _) (coeff_le f ξ) 2
  refine opt n hn _ _ _ ((parseval f).nonneg (fun ξ => by positivity)) hB
    (Finset.sum_nonneg fun j _ => integral_nonneg fun t => by positivity) ?_ ?_
  · intro K
    exact split n K _ _ _ _ (parseval f) (gsum f g hg) hc2
  · intro h0
    have hz : ∀ ξ, ‖UnitAddTorus.mFourierCoeff f ξ‖ ^ 2 = 0 := fun ξ => by
      have := hc2 ξ; rw [h0] at this; exact le_antisymm (by simpa using this) (by positivity)
    have := (parseval f)
    simp only [hz] at this
    exact this.unique hasSum_zero |>.symm ▸ rfl
