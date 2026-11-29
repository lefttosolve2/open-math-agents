import OMAStatements.S_mo_451279
import Mathlib

open MeasureTheory OMA.S_mo_451279

private theorem continuous_mode (n : ℕ) : Continuous (mode n) := by
  unfold mode
  fun_prop

private theorem integral_mode_zero (n : ℕ) (hn : 0 < n) :
    (∫ x in (0 : ℝ)..1, mode n x) = 0 := by
  have hc : (2 * Real.pi * (n : ℝ)) ≠ 0 := by positivity
  have hs : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
    convert Real.sin_nat_mul_pi (2 * n) using 1
    push_cast
    ring
  unfold mode
  rw [intervalIntegral.integral_comp_mul_left _ hc, integral_cos]
  simp [hs]

private theorem integral_modes (n : ℕ) (hn : 0 < n) :
    (∫ x in (0 : ℝ)..1, mode n x * mode 1 x) = if n = 1 then 1 / 2 else 0 := by
  have hcos (x : ℝ) :
      mode n x * mode 1 x = (mode (n + 1) x + mode (n - 1) x) / 2 := by
    unfold mode
    have hc₁ : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x =
        2 * Real.pi * (n : ℝ) * x + 2 * Real.pi * (1 : ℕ) * x := by push_cast; ring
    have hc₂ : 2 * Real.pi * ((n - 1 : ℕ) : ℝ) * x =
        2 * Real.pi * (n : ℝ) * x - 2 * Real.pi * (1 : ℕ) * x := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    rw [hc₁, hc₂, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hcos]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((continuous_mode _).intervalIntegrable _ _) ((continuous_mode _).intervalIntegrable _ _),
    integral_mode_zero _ (by omega)]
  split_ifs with h
  · subst n
    norm_num [mode]
  · rw [integral_mode_zero _ (by omega)]
    norm_num

private theorem eigenvalue_ge (n : ℕ) (hn : 0 < n) : (n : ℝ) ≤ eigenvalue n := by
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (n : ℝ) ≤ 2 * Real.pi * n := by
    simpa using (mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ n))
  unfold eigenvalue
  exact ha.trans (le_self_pow₀ (hn'.trans ha) (by decide : (2 : ℕ) ≠ 0))

private theorem product_lower (n : ℕ) (hn : 0 < n) :
    (eigenvalue 1)⁻¹ ^ 3 / 4 ≤ productL1 n (n + 1) := by
  have hsub : n + 1 - n = 1 := by omega
  let g : ℝ → ℝ := fun x =>
    ((eigenvalue 1)⁻¹ ^ 3 * mode 1 x + (eigenvalue (n + 1 + n))⁻¹ ^ 3 * mode (n + 1 + n) x) / 2
  have hg : Continuous g := by
    dsimp [g]
    exact ((continuous_const.mul (continuous_mode _)).add
      (continuous_const.mul (continuous_mode _))).div_const _
  have horth : (∫ x in (0 : ℝ)..1, g x * mode 1 x) = (eigenvalue 1)⁻¹ ^ 3 / 4 := by
    have he (x : ℝ) : g x * mode 1 x =
        ((eigenvalue 1)⁻¹ ^ 3 * (mode 1 x * mode 1 x) +
         (eigenvalue (n + 1 + n))⁻¹ ^ 3 * (mode (n + 1 + n) x * mode 1 x)) / 2 := by
      dsimp [g]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_modes _ (by omega), integral_modes _ (by omega),
        if_pos rfl, if_neg (by omega : n + 1 + n ≠ 1)]
      ring
    · exact (continuous_const.mul ((continuous_mode _).mul (continuous_mode _))).intervalIntegrable _ _
    · exact (continuous_const.mul ((continuous_mode _).mul (continuous_mode _))).intervalIntegrable _ _
  rw [← horth, productL1, hsub]
  apply intervalIntegral.integral_mono_on (by norm_num) ((hg.mul (continuous_mode 1)).intervalIntegrable _ _)
    (hg.abs.intervalIntegrable _ _)
  intro x _
  calc
    g x * mode 1 x ≤ |g x * mode 1 x| := le_abs_self _
    _ = |g x| * |mode 1 x| := abs_mul _ _
    _ ≤ |g x| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451279.main) := by
  rintro ⟨C, hC, h⟩
  let S : ℝ := ∑ i : Fin 4, C i
  let a : ℝ := (eigenvalue 1)⁻¹ ^ 3 / 4
  have ha : 0 < a := by
    have hp : 0 < eigenvalue 1 := lt_of_lt_of_le (by norm_num) (eigenvalue_ge 1 (by decide))
    dsimp [a]
    positivity
  obtain ⟨n, hN⟩ := exists_nat_gt (max 1 (S / a))
  have hn : 0 < n := by
    have hh := (le_max_left (1 : ℝ) (S / a)).trans_lt hN
    exact_mod_cast (zero_lt_one.trans hh : (0 : ℝ) < n)
  have hr : (S / a) < n := (le_max_right _ _).trans_lt hN
  have hnR : 0 < (n : ℝ) := by positivity
  have hscale : S / n < a := (div_lt_iff₀ hnR).mpr (by
    have := (div_lt_iff₀ ha).mp hr
    linarith)
  have hfreq (k : ℕ) (hk : n ≤ k) : 0 ≤ (eigenvalue k)⁻¹ ∧
      (eigenvalue k)⁻¹ ≤ (n : ℝ)⁻¹ := by
    have hkn : (n : ℝ) ≤ eigenvalue k :=
      (by exact_mod_cast hk : (n : ℝ) ≤ k).trans (eigenvalue_ge k (by omega))
    exact ⟨inv_nonneg.mpr (hnR.le.trans hkn), inv_anti₀ hnR hkn⟩
  have hbase : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have ht : Real.sqrt (1 / 2) ≤ 1 := by
    simpa using (Real.sqrt_le_sqrt (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hu (k p : ℕ) (hk : n ≤ k) : 0 ≤ inverseL2 k p ∧
      inverseL2 k p ≤ (n : ℝ)⁻¹ ^ p := by
    obtain ⟨hz, hl⟩ := hfreq k hk
    exact ⟨mul_nonneg (pow_nonneg hz _) (Real.sqrt_nonneg _),
      (mul_le_of_le_one_right (pow_nonneg hz _) ht).trans (pow_le_pow_left₀ hz hl _)⟩
  have hsum : (∑ i : Fin 4, C i * inverseL2 n (3 - i.val) * inverseL2 (n + 1) i.val) ≤ S / n := by
    rw [div_eq_mul_inv, show S = ∑ i : Fin 4, C i from rfl, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨h₁, h₁'⟩ := hu n (3 - i.val) le_rfl
    obtain ⟨h₂, h₂'⟩ := hu (n + 1) i.val (by omega)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hC i).le
    calc
      _ ≤ (n : ℝ)⁻¹ ^ (3 - i.val) * (n : ℝ)⁻¹ ^ i.val :=
        mul_le_mul h₁' h₂' h₂ (pow_nonneg (inv_nonneg.mpr hnR.le) _)
      _ = (n : ℝ)⁻¹ ^ 3 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ (n : ℝ)⁻¹ := by
        simpa only [pow_one] using
          pow_le_pow_of_le_one (inv_nonneg.mpr hnR.le) hbase (by decide : 1 ≤ 3)
  exact (not_lt_of_ge ((product_lower n hn).trans ((h n (n + 1) hn (by omega)).trans hsum))) hscale
