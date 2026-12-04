import OMAStatements.S_mo_335398

open Finset PowerSeries OMA.S_mo_335398

private lemma constantCoeff_subst_zero {K : Type*} [Field K] {f g : PowerSeries K}
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.constantCoeff (f.subst g) = PowerSeries.constantCoeff f := by
  have hsub : HasSubst g := HasSubst.of_constantCoeff_zero hg
  change MvPowerSeries.constantCoeff (f.subst g) = PowerSeries.constantCoeff f
  rw [constantCoeff_subst hsub f]
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro d hd
    have hpow : MvPowerSeries.constantCoeff (g ^ d) = 0 := by
      rw [map_pow, show MvPowerSeries.constantCoeff g = 0 from hg, zero_pow hd]
    rw [hpow, smul_zero]

private lemma subst_X_eq_self {K : Type*} [Field K] (f : PowerSeries K) :
    f.subst (X : PowerSeries K) = f := by
  ext n
  have h := coeff_subst_X_pow (R := K) (S := K) (k := 1) one_ne_zero f n
  simpa using h

private lemma schurLog_constantCoeff {K : Type*} [Field K] [CharZero K] (q : ℕ → K) :
    (schurLog q).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [schurLog]

private lemma oneRow_constantCoeff {K : Type*} [Field K] [CharZero K] (q : ℕ → K) :
    (oneRow q).constantCoeff = 1 := by
  rw [oneRow, constantCoeff_subst_zero (schurLog_constantCoeff q)]
  simp

private lemma coeff_derivative_schurLog {K : Type*} [Field K] [CharZero K] (q : ℕ → K) (j : ℕ) :
    coeff j (derivative K (schurLog q)) = q (j + 1) := by
  rw [coeff_derivative, schurLog, coeff_mk]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hne : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  push_cast
  field_simp

private lemma derivative_oneRow {K : Type*} [Field K] [CharZero K] (q : ℕ → K) :
    derivative K (oneRow q) = oneRow q * derivative K (schurLog q) := by
  have hsub : HasSubst (schurLog q) := HasSubst.of_constantCoeff_zero (schurLog_constantCoeff q)
  rw [oneRow, derivative_subst hsub, derivative_exp K]

private lemma coeff_oneRow_succ {K : Type*} [Field K] [CharZero K] (q : ℕ → K) (m : ℕ) :
    coeff (m + 1) (oneRow q) * ((m : K) + 1) =
      ∑ j ∈ range (m + 1), q (j + 1) * coeff (m - j) (oneRow q) := by
  have h := congrArg (coeff m) (derivative_oneRow q)
  rw [coeff_derivative, coeff_mul] at h
  rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (oneRow q) * coeff b (derivative K (schurLog q)))]
  rw [← Finset.sum_range_reflect (fun j => q (j + 1) * coeff (m - j) (oneRow q)) (m + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : m + 1 - 1 - k = m - k := by omega
  have h2 : m - (m - k) = k := by omega
  rw [h1, h2, coeff_derivative_schurLog, mul_comm]

private lemma coeff_iterate_raise {K : Type*} [Field K] {W : ℕ → K}
    (hW : ∀ d, W d ≠ 0) (f : PowerSeries K) (k n : ℕ) :
    coeff n ((raise W)^[k] f) =
      if k ≤ n then W n / W (n - k) * coeff (n - k) f else 0 := by
  induction k generalizing n with
  | zero =>
    simp [div_self (hW n)]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases n with
    | zero =>
      simp [raise]
    | succ d =>
      simp only [raise, coeff_mk, ih d]
      by_cases hkd : k ≤ d
      · have hkd' : k + 1 ≤ d + 1 := Nat.succ_le_succ hkd
        rw [if_pos hkd, if_pos hkd', Nat.succ_sub_succ_eq_sub]
        have hd : W d ≠ 0 := hW d
        have hdk : W (d - k) ≠ 0 := hW (d - k)
        field_simp
      · have hkd' : ¬ (k + 1 ≤ d + 1) := by omega
        rw [if_neg hkd, if_neg hkd', mul_zero]

private lemma diagonal_ne_zero (w : ℕ → ℂ) (d : ℕ) : diagonal w d ≠ 0 := by
  have hpot : PowerSeries.constantCoeff (potential w d) = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [potential]
  have hconst : PowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst (potential w d)) = 1 := by
    rw [constantCoeff_subst_zero hpot]
    simp
  have hne : (PowerSeries.exp ℂ).subst (potential w d) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hconst
    exact zero_ne_one hconst
  intro h0
  apply hne
  exact IsFractionRing.injective (PowerSeries ℂ) FormalField (by rw [map_zero]; exact h0)

private lemma hvar_ne_zero : hvar ≠ 0 := by
  intro h0
  have hX : (X : PowerSeries ℂ) = 0 :=
    IsFractionRing.injective (PowerSeries ℂ) FormalField (by rw [map_zero]; exact h0)
  have h1 := congrArg (coeff 1) hX
  simp at h1

private lemma hEuler_wave_eq_raisedSum {K : Type*} [Field K] [CharZero K]
    (q W : ℕ → K) (h : K) (hh : h ≠ 0) (hW : ∀ d, W d ≠ 0) :
    hEuler h (wave q W h) = raisedSum q W h (wave q W h) := by
  ext n
  cases n with
  | zero =>
    simp [hEuler, raisedSum]
  | succ m =>
    simp only [hEuler, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, wave, coeff_mk, raisedSum]
    have hsum :
        ∑ j ∈ range (m + 1),
          h * h⁻¹ ^ (j + 1) * q (j + 1) * coeff (m + 1) ((raise W)^[j + 1] (wave q W h)) =
        h * W (m + 1) * h⁻¹ ^ (m + 1) *
          ∑ j ∈ range (m + 1), q (j + 1) * coeff (m - j) (oneRow q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [coeff_iterate_raise hW (wave q W h) (j + 1) (m + 1), if_pos hjm,
          Nat.succ_sub_succ_eq_sub, wave, coeff_mk]
      have hWmj : W (m - j) ≠ 0 := hW (m - j)
      have hexp : h⁻¹ ^ (j + 1) * h⁻¹ ^ (m - j) = h⁻¹ ^ (m + 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc h * h⁻¹ ^ (j + 1) * q (j + 1) *
            (W (m + 1) / W (m - j) * (W (m - j) * h⁻¹ ^ (m - j) * coeff (m - j) (oneRow q)))
          = h * (h⁻¹ ^ (j + 1) * h⁻¹ ^ (m - j)) *
              (W (m + 1) / W (m - j) * W (m - j)) * (q (j + 1) * coeff (m - j) (oneRow q)) := by ring
        _ = h * h⁻¹ ^ (m + 1) * W (m + 1) * (q (j + 1) * coeff (m - j) (oneRow q)) := by
              rw [hexp, div_mul_cancel₀ _ hWmj]
        _ = h * W (m + 1) * h⁻¹ ^ (m + 1) * (q (j + 1) * coeff (m - j) (oneRow q)) := by ring
    change h * (W (m + 1) * h⁻¹ ^ (m + 1) * coeff (m + 1) (oneRow q) * ((m : K) + 1)) =
      ∑ j ∈ range (m + 1),
        h * h⁻¹ ^ (j + 1) * q (j + 1) * coeff (m + 1) ((raise W)^[j + 1] (wave q W h))
    rw [hsum, ← coeff_oneRow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_335398.main := by
  refine ⟨?_, ?_, ?_, hvar_ne_zero, ?_⟩
  · have hlog : schurLog (fun j : ℕ => if j = 1 then (1 : ℚ) else 0) = X := by
      ext d
      simp only [schurLog, coeff_mk, coeff_X]
      by_cases h0 : d = 0 <;> by_cases h1 : d = 1 <;> simp [h0, h1]
    ext n
    simp only [wave, oneRow, hlog, subst_X_eq_self, coeff_mk]
    simp
  · intro heq
    have h1 := congrArg (coeff 1) heq
    simp [hEuler, coeff_derivative] at h1
  · dsimp only
    intro heq
    set p : ℕ → ℚ := fun j => if j = 2 then (1 : ℚ) else 0
    have hc0 : coeff 0 (oneRow p) = 1 := by
      rw [coeff_zero_eq_constantCoeff, oneRow_constantCoeff]
    have hc1 : coeff 1 (oneRow p) = 0 := by
      have h := coeff_oneRow_succ p 0
      simp [p] at h
      exact h
    have hc2 : coeff 2 (oneRow p) = 1 / 2 := by
      have h := coeff_oneRow_succ p 1
      simp [p, hc0] at h
      linarith
    have h2 := congrArg (coeff 2) heq
    simp [hEuler, wave, coeff_derivative, hc0, hc2] at h2
    norm_num at h2
  · intro q w
    exact hEuler_wave_eq_raisedSum _ _ hvar hvar_ne_zero (diagonal_ne_zero w)
