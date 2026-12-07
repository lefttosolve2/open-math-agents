import OMAStatements.S_mo_111457

-- Crux. For every integral Weierstrass curve W with W.Δ ≠ 0,
-- ¬ (2 : ℕ) ∣ W.Δ.natAbs, and W.Δ.natAbs < (3 : ℕ) ^ 12, for every
-- V : WeierstrassCurve ℤ and C : WeierstrassCurve.VariableChange ℚ,
-- C • W.baseChange ℚ = V.baseChange ℚ implies W.Δ ∣ V.Δ.

open OMA.S_mo_111457

private def sourceCurve : WeierstrassCurve ℤ := ⟨1, 0, 0, 4, 1⟩
private def targetCurve : WeierstrassCurve ℤ := ⟨1, 0, 0, -1, 0⟩

private theorem source_discriminant : sourceCurve.Δ = -4225 := by decide
private theorem target_discriminant : targetCurve.Δ = 65 := by decide

private theorem minimal_of_small_odd_discriminant (W : WeierstrassCurve ℤ)
    (hne : W.Δ ≠ 0) (hodd : ¬ (2 : ℕ) ∣ W.Δ.natAbs)
    (hsmall : W.Δ.natAbs < (3 : ℕ) ^ 12) : GlobalMinimal W := by
  intro V C hC
  let q : ℚ := ↑(C.u⁻¹)
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [WeierstrassCurve.variableChange_Δ] at hΔ
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, algebraMap_int_eq] at hΔ
  change q ^ 12 * (W.Δ : ℚ) = (V.Δ : ℚ) at hΔ
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hmul : (q.num : ℚ) ^ 12 * (W.Δ : ℚ) = (V.Δ : ℚ) * (q.den : ℚ) ^ 12 := by
    rw [← Rat.num_div_den q, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hden)] at hΔ
    exact hΔ
  have hmul_int : q.num ^ 12 * W.Δ = V.Δ * (q.den : ℤ) ^ 12 := by exact_mod_cast hmul
  have habs := congrArg Int.natAbs hmul_int
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
  have hpow : q.den ^ 12 ∣ W.Δ.natAbs := by
    apply (q.reduced.symm.pow_left 12 |>.pow_right 12).dvd_of_dvd_mul_left
    rw [habs, mul_comm]
    exact dvd_mul_right _ _
  have hden_one : q.den = 1 := by
    by_contra hn
    have hpos := q.den_pos
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hpow
    by_cases htwo : q.den = 2
    · apply hodd
      rw [htwo] at hpow
      exact (dvd_pow_self 2 (by decide : 12 ≠ 0)).trans hpow
    · have hthree : 3 ≤ q.den := by omega
      exact (not_le_of_gt hsmall) ((Nat.pow_le_pow_left hthree 12).trans hle)
  refine ⟨q.num ^ 12, ?_⟩
  simpa [hden_one, mul_comm] using hmul_int.symm

private theorem source_c4 : sourceCurve.c₄ = -191 := by decide

private theorem elliptic_of_discriminant_ne_zero (W : WeierstrassCurve ℤ) (h : W.Δ ≠ 0) :
    (W.baseChange ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  change (W.Δ : ℚ) ≠ 0
  exact_mod_cast h

private theorem source_semistable : Semistable sourceCurve := by
  intro p hp
  by_contra! h
  have hcop : IsCoprime sourceCurve.Δ sourceCurve.c₄ := by
    rw [source_discriminant, source_c4, Int.isCoprime_iff_gcd_eq_one]
    decide
  have hone := Int.isUnit_iff_natAbs_eq.mp (hcop.isUnit_of_dvd' h.1 h.2)
  exact hp.ne_one (by simpa using hone)

open Polynomial

private noncomputable def numerator : Polynomial ℚ := C (1 / 4) * X ^ 2 + 1
private noncomputable def denominator : Polynomial ℚ := X + C (1 / 4)

private theorem denominator_monic : denominator.Monic := monic_X_add_C _

private theorem isCoprime_num_den : IsCoprime numerator denominator := by
  have hsub : denominator = X - C (-(1 / 4) : ℚ) := by simp [denominator, sub_eq_add_neg]
  have hr := modByMonic_add_div numerator denominator
  have heval : numerator.eval (-(1 / 4)) = 65 / 64 := by
    norm_num [numerator]
  rw [show numerator %ₘ denominator = C (65 / 64) by
    rw [hsub, modByMonic_X_sub_C_eq_C_eval, heval]] at hr
  refine ⟨C (64 / 65), -(C (64 / 65) * (numerator /ₘ denominator)), ?_⟩
  calc
    _ = C (64 / 65) * (numerator - denominator * (numerator /ₘ denominator)) := by ring
    _ = C (64 / 65) * C (65 / 64) := by rw [sub_eq_iff_eq_add.mpr hr.symm]
    _ = 1 := by rw [← map_mul]; norm_num

private noncomputable def isogenyX : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ) numerator /
    algebraMap (Polynomial ℚ) (RatFunc ℚ) denominator

private theorem isogenyX_num_den : isogenyX.num = numerator ∧ isogenyX.denom = denominator := by
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff
    (x := isogenyX) (p := numerator) denominator_monic.ne_zero).mpr rfl
  have hdiv : denominator ∣ isogenyX.denom := by
    apply isCoprime_num_den.symm.dvd_of_dvd_mul_left
    rw [← hcross]
    exact dvd_mul_left _ _
  have hle : isogenyX.denom.natDegree ≤ denominator.natDegree :=
    natDegree_le_of_dvd (RatFunc.denom_div_dvd numerator denominator) denominator_monic.ne_zero
  have hden := eq_of_monic_of_dvd_of_natDegree_le denominator_monic
    (RatFunc.monic_denom isogenyX) hdiv hle
  rw [hden] at hcross
  exact ⟨mul_right_cancel₀ denominator_monic.ne_zero hcross, hden⟩

private theorem numerator_degree : numerator.natDegree = 2 := by
  unfold numerator
  rw [natDegree_add_eq_left_of_natDegree_lt (show
    (1 : Polynomial ℚ).natDegree < (C (1 / 4 : ℚ) * X ^ 2).natDegree by
      rw [natDegree_C_mul (by norm_num : (1 / 4 : ℚ) ≠ 0), natDegree_X_pow, natDegree_one]
      decide)]
  rw [natDegree_C_mul (by norm_num : (1 / 4 : ℚ) ≠ 0), natDegree_X_pow]

private theorem source_square {K : Type*} [Field K] (x : K) :
    completedSquare (sourceCurve.baseChange K) x = x ^ 3 + 4 * x + 1 + (x / 2) ^ 2 := by
  norm_num [completedSquare, sourceCurve, WeierstrassCurve.baseChange]

private theorem map_num :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) numerator = RatFunc.X ^ 2 / 4 + 1 := by
  rw [numerator, map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, map_div₀, map_one, map_ofNat]
  ring

private theorem map_den :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) denominator = RatFunc.X + 1 / 4 := by
  simp [denominator, map_div₀]

private theorem isogeny_equation :
    (RatFunc.C (2 : ℚ)) ^ 2 * completedSquare (targetCurve.baseChange (RatFunc ℚ)) isogenyX =
      rationalDerivative isogenyX ^ 2 *
        completedSquare (sourceCurve.baseChange (RatFunc ℚ)) RatFunc.X := by
  have hden : (RatFunc.X : RatFunc ℚ) + 1 / 4 ≠ 0 := by
    rw [← map_den]
    exact RatFunc.algebraMap_ne_zero denominator_monic.ne_zero
  have hdiff_num : numerator.derivative = C (1 / 2 : ℚ) * X := by
    rw [numerator, derivative_add, derivative_one, add_zero, derivative_C_mul_X_sq]
    norm_num
  have hdiff_den : denominator.derivative = 1 := by
    simp [denominator]
  norm_num [completedSquare, sourceCurve, targetCurve, WeierstrassCurve.baseChange]
  rw [rationalDerivative, isogenyX_num_den.1, isogenyX_num_den.2, hdiff_num, hdiff_den]
  simp only [map_sub, map_mul, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    map_num, map_den, mul_one, map_div₀, map_ofNat]
  rw [isogenyX, map_num, map_den]
  generalize hD : (RatFunc.X : RatFunc ℚ) + 1 / 4 = D at hden ⊢
  field_simp [hden]
  rw [← hD]
  ring

private noncomputable def degreeTwoIsogeny : CyclicIsogeny sourceCurve targetCurve 2 where
  xMap := isogenyX
  multiplier := 2
  multiplier_ne_zero := by norm_num
  degree := by rw [isogenyX_num_den.1, numerator_degree]
  pole_at_infinity := by
    rw [isogenyX_num_den.1, isogenyX_num_den.2, numerator_degree]
    simp [denominator]
  equation := isogeny_equation

private theorem rational_kernel : RationalKernel degreeTwoIsogeny := by
  intro x y hy hx
  change isogenyX.denom.eval₂ _ x = 0 at hx
  rw [isogenyX_num_den.2] at hx
  have hx' : x = -(1 / 4 : AlgebraicClosure ℚ) := by
    have hx'' : x + (1 / 4 : AlgebraicClosure ℚ) = 0 := by
      simpa [denominator, map_div₀] using hx
    exact eq_neg_of_add_eq_zero_left hx''
  erw [source_square (K := AlgebraicClosure ℚ) x, hx'] at hy
  have hy' : y = 0 := by
    have : y ^ 2 = 0 := by
      norm_num at hy ⊢
      exact hy
    exact eq_zero_of_pow_eq_zero this
  refine ⟨-(1 / 4), 0, ?_, ?_⟩
  · simp [hx', map_div₀]
  · simp [hy']

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111457.main) := by
  intro h
  have hd := h sourceCurve targetCurve 2
    (elliptic_of_discriminant_ne_zero _ (by rw [source_discriminant]; decide))
    (elliptic_of_discriminant_ne_zero _ (by rw [target_discriminant]; decide))
    (minimal_of_small_odd_discriminant _ (by rw [source_discriminant]; decide)
      (by rw [source_discriminant]; decide) (by rw [source_discriminant]; decide))
    (minimal_of_small_odd_discriminant _ (by rw [target_discriminant]; decide)
      (by rw [target_discriminant]; decide) (by rw [target_discriminant]; decide))
    source_semistable (by decide) degreeTwoIsogeny
  have hm := hd.mpr rational_kernel
  norm_num [degreeTwoIsogeny] at hm
