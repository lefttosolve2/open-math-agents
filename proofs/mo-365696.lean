import OMAStatements.S_mo_365696

open scoped ENNReal
open OMA.S_mo_365696

private def hadamard : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 0 + x 1, x 0 - x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring

private theorem hadamard_zero (x : Fin 2 → ℝ) : hadamard x 0 = x 0 + x 1 := rfl

private theorem hadamard_one (x : Fin 2 → ℝ) : hadamard x 1 = x 0 - x 1 := rfl

private theorem normL2 (x : Fin 2 → ℝ) :
    lpNorm 2 x = √(x 0 ^ 2 + x 1 ^ 2) := by
  simp [lpNorm, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem boundL2 (x : Fin 2 → ℝ) : lpNorm 2 (hadamard x) ≤ √2 * lpNorm 2 x := by
  rw [normL2, normL2, hadamard_zero, hadamard_one, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : (x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2 = 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
  rw [hs]

private theorem boundLInfty (x : Fin 2 → ℝ) : lpNorm 1 (hadamard x) ≤ 2 * lpNorm ∞ x := by
  have h₂ : lpNorm ∞ x = max |x 0| |x 1| := by
    simp only [lpNorm, PiLp.norm_eq_ciSup, Real.norm_eq_abs]
    exact eq_of_forall_ge_iff (by simp [ciSup_le_iff, Fin.forall_fin_two])
  rw [h₂]
  simp only [lpNorm, PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs,
    hadamard_zero, hadamard_one]
  have h₀ := le_max_left |x 0| |x 1|
  have h₁ := le_max_right |x 0| |x 1|
  rcases le_total 0 (x 0 + x 1) with hp | hp <;>
    rcases le_total 0 (x 0 - x 1) with hm | hm <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hp, hm] <;>
    linarith [neg_le_abs (x 0), neg_le_abs (x 1), le_abs_self (x 0), le_abs_self (x 1)]

private theorem reciprocal (x : ℝ) (hx : 0 < x) :
    (ENNReal.ofReal x)⁻¹ = ENNReal.ofReal x⁻¹ :=
  (ENNReal.ofReal_inv_of_pos hx).symm

private theorem normExample (x : Fin 2 → ℝ) (p : ℝ≥0∞) (hp : 0 < p.toReal) :
    lpNorm p x = (|x 0| ^ p.toReal + |x 1| ^ p.toReal) ^ (1 / p.toReal) := by
  simp [lpNorm, PiLp.norm_eq_sum hp, Fin.sum_univ_two, Real.norm_eq_abs]

private theorem fourthPower {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (a ^ b) ^ (4 : ℕ) = a ^ (b * 4) := by
  rw [Real.rpow_mul ha]
  exact (Real.rpow_natCast _ 4).symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365696.main) := by
  intro h
  let q : ℝ≥0∞ := ENNReal.ofReal (4 / 3)
  have eq₂ : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, reciprocal 2 (by norm_num), one_div]
  have eq₄ : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, reciprocal 4 (by norm_num), one_div]
  have hp : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - 1 / 2) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal (1 / 2) * (∞ : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_top, mul_zero, add_zero, eq₄, eq₂, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
    congr 1
    norm_num
  have hq : q⁻¹ = ENNReal.ofReal (1 - 1 / 2) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal (1 / 2) * (1 : ℝ≥0∞)⁻¹ := by
    rw [inv_one, mul_one, eq₂, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2),
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (1 - 1 / 2) * (1 / 2))
        (by norm_num : (0 : ℝ) ≤ 1 / 2), reciprocal (4 / 3) (by norm_num)]
    congr 1
    norm_num
  let x : Fin 2 → ℝ := ![2, 1]
  have hbound := h 2 2 hadamard 2 2 ∞ 1 4 q (1 / 2)
    (by norm_num) (by norm_num) (by simp) (by simp) (by norm_num) (by norm_num)
    hp hq (√2) 2 (Real.sqrt_nonneg _) (by norm_num) boundL2 boundLInfty x
  have hqReal : q.toReal = (4 / 3 : ℝ) := ENNReal.toReal_ofReal (by norm_num)
  have hx : lpNorm 4 x = (17 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [normExample x 4 (by norm_num)]
    norm_num [x, Real.rpow_ofNat]
  have hTx : lpNorm q (hadamard x) = ((3 : ℝ) ^ (4 / 3 : ℝ) + 1) ^ (3 / 4 : ℝ) := by
    rw [normExample (hadamard x) q (by rw [hqReal]; norm_num), hqReal]
    norm_num [hadamard_zero, hadamard_one, x]
  rw [hx, hTx, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow] at hbound
  have hfour := pow_le_pow_left₀ (by positivity) hbound 4
  rw [mul_pow, mul_pow,
    fourthPower (by positivity : 0 ≤ (3 : ℝ) ^ (4 / 3 : ℝ) + 1),
    fourthPower (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ)),
    fourthPower (by norm_num : (0 : ℝ) ≤ 2),
    fourthPower (by norm_num : (0 : ℝ) ≤ 17)] at hfour
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hfour
  have hfour' : ((3 : ℝ) ^ (4 / 3 : ℝ) + 1) ^ (3 : ℕ) ≤ 136 := by
    norm_num [Real.rpow_ofNat] at hfour
    exact hfour
  have hbase : (17 / 4 : ℝ) < (3 : ℝ) ^ (4 / 3 : ℝ) := by
    by_contra! hle
    have hcubed := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 ^ (4 / 3 : ℝ)) hle 3
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)] at hcubed
    norm_num [Real.rpow_ofNat] at hcubed
  have hlower := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 17 / 4 + 1)
    (add_le_add_left hbase.le 1) 3
  exact (by norm_num : ¬ ((17 / 4 : ℝ) + 1) ^ (3 : ℕ) ≤ 136) (hlower.trans hfour')
