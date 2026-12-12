import OMAStatements.S_mo_12302

open OMA.S_mo_12302 MeasureTheory intervalIntegral

private theorem constInt {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : Set.EqOn f (fun _ => c) (Set.Ioo a b)) : IntervalIntegrable f volume a b :=
  intervalIntegrable_const.congr_uIoo (by simpa [Set.uIoo_of_le hab] using h.symm)

private theorem linearInt (p q a b : ℝ) :
    ∫ t in a..b, (p + q * t) = p * (b - a) + q * ((b ^ 2 - a ^ 2) / 2) := by
  rw [integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun t : ℝ => q * t).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

private theorem acc1 (A Ts Tf t : ℝ) (ht : t ≤ Ts) :
    Set.EqOn (accel A Ts Tf) (fun _ => A) (Set.Ioo 0 t) := by
  intro s hs
  simp [accel, hs.1, hs.2.le.trans ht]

private theorem acc2 (A Ts Tf t : ℝ) (ht : t ≤ Tf) :
    Set.EqOn (accel A Ts Tf) (fun _ => -A) (Set.Ioo Ts t) := by
  intro s hs
  simp [accel, not_le.mpr hs.1, hs.1, hs.2.trans_le ht]

private theorem vel1 (A Ts Tf t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ Ts) :
    ∫ s in (0 : ℝ)..t, accel A Ts Tf s = A * t := by
  rw [integral_congr_Ioo_of_le h0 (acc1 A Ts Tf t ht), intervalIntegral.integral_const]
  simp [smul_eq_mul, mul_comm]

private theorem vel2 (A Ts Tf t : ℝ) (hTs : 0 ≤ Ts) (h1 : Ts ≤ t) (ht : t ≤ Tf) :
    ∫ s in (0 : ℝ)..t, accel A Ts Tf s = A * Ts - A * (t - Ts) := by
  rw [← integral_add_adjacent_intervals
    (constInt hTs (acc1 A Ts Tf Ts le_rfl)) (constInt h1 (acc2 A Ts Tf t ht)),
    vel1 A Ts Tf Ts hTs le_rfl,
    integral_congr_Ioo_of_le h1 (acc2 A Ts Tf t ht), intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem energy (A vi Ts Tf : ℝ) (hTs : 0 ≤ Ts) (hTf : Ts ≤ Tf) :
    A * (∫ t in (0 : ℝ)..Tf, (vi + ∫ s in (0 : ℝ)..t, accel A Ts Tf s)) =
      (A * Ts + vi)^2 - (vi^2 + (vi + A * Ts - A * (Tf - Ts))^2) / 2 := by
  let v (t : ℝ) := vi + ∫ s in (0 : ℝ)..t, accel A Ts Tf s
  have h₁ : Set.EqOn v (fun t => vi + A * t) (Set.Ioo 0 Ts) := by
    intro t ht
    simp [v, vel1 A Ts Tf t ht.1.le ht.2.le]
  have h₂ : Set.EqOn v (fun t => (vi + 2 * A * Ts) + -A * t) (Set.Ioo Ts Tf) := by
    intro t ht
    dsimp [v]
    rw [vel2 A Ts Tf t hTs ht.1.le ht.2.le]
    ring
  have i₁ : IntervalIntegrable v volume 0 Ts :=
    ((by fun_prop : Continuous fun t : ℝ => vi + A * t).intervalIntegrable _ _).congr_uIoo
      (by simpa [Set.uIoo_of_le hTs] using h₁.symm)
  have i₂ : IntervalIntegrable v volume Ts Tf :=
    ((by fun_prop : Continuous fun t : ℝ => (vi + 2 * A * Ts) + -A * t).intervalIntegrable _ _).congr_uIoo
      (by simpa [Set.uIoo_of_le hTf] using h₂.symm)
  change A * (∫ t in (0 : ℝ)..Tf, v t) = _
  rw [← integral_add_adjacent_intervals i₁ i₂, integral_congr_Ioo_of_le hTs h₁,
    integral_congr_Ioo_of_le hTf h₂, linearInt, linearInt]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_12302.main := by
  intro A vi vf d Ts hA hd
  have hAd := mul_pos hA hd
  constructor
  · rintro ⟨hTs, Tf, hTf, hv, hx⟩
    rw [vel2 A Ts Tf Tf hTs hTf le_rfl, ← add_sub_assoc] at hv
    have e := energy A vi Ts Tf hTs hTf
    rw [hx, hv] at e
    have key : (A * Ts + vi) ^ 2 = (vi ^ 2 + vf ^ 2) / 2 + A * d := by linarith
    have h1 : vi ≤ A * Ts + vi := by nlinarith [mul_nonneg hA.le hTs]
    have h2 : vf ≤ A * Ts + vi := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hTf)]
    have hX : 0 ≤ A * Ts + vi := by
      by_contra! hneg
      have h3 : (A * Ts + vi) ^ 2 ≤ vi ^ 2 := by nlinarith
      have h4 : (A * Ts + vi) ^ 2 ≤ vf ^ 2 := by nlinarith
      nlinarith
    rw [← key, Real.sqrt_sq hX]
    refine ⟨?_, h1, h2⟩
    field_simp
    ring
  · let S := Real.sqrt ((vi ^ 2 + vf ^ 2) / 2 + A * d)
    rintro ⟨hTsEq, h1, h2⟩
    change Ts = (-vi + S) / A at hTsEq
    change vi ≤ S at h1
    change vf ≤ S at h2
    have hS2 : S ^ 2 = (vi ^ 2 + vf ^ 2) / 2 + A * d :=
      Real.sq_sqrt (by nlinarith [sq_nonneg vi, sq_nonneg vf])
    have hATs : A * Ts = S - vi := by rw [hTsEq]; field_simp; ring
    have hTs : 0 ≤ Ts := by rw [hTsEq]; exact div_nonneg (by linarith : 0 ≤ -vi + S) hA.le
    let Δ := (S - vf) / A
    have hTf : Ts ≤ Ts + Δ := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h2) hA.le)
    have hΔ : A * Δ = S - vf := by dsimp [Δ]; field_simp
    have hv : vi + A * Ts - A * (Ts + Δ - Ts) = vf := by
      rw [add_sub_cancel_left]
      linarith
    refine ⟨hTs, Ts + Δ, hTf, ?_, ?_⟩
    · rw [vel2 A Ts _ _ hTs hTf le_rfl, ← add_sub_assoc, hv]
    · apply mul_left_cancel₀ hA.ne'
      rw [energy A vi Ts _ hTs hTf, hv, show A * Ts + vi = S by linarith]
      linarith
