import OMAStatements.S_mo_281008

-- Credit: @Oceanswave

/-!
# Disproof of mo-281008: Unrestricted Multiplicative Chernoff Bound Fails for Large ε

Sampling `n = 1` weight from a population of `m ≥ 2` weights consisting of a single `1` and
`m - 1` zeros gives `sampleMean = 1 / m`. Setting `ε = m - 1 > 0` makes `(1 + ε) * sampleMean = 1`,
so the favorable singleton `{0}` witnesses `sampleTail ≥ 1 / m`. The proposed upper bound
`exp (-c * (m - 1)^2 / m)` decays exponentially in `m`, yielding a contradiction via the quadratic
Taylor bound `1 + t + t^2 / 2 ≤ exp t` for sufficiently large `m`.
-/

open OMA.S_mo_281008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  rintro ⟨c, hc, hbound⟩
  let m : ℕ := max 2 (Nat.ceil (64 / c ^ 2) + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hm_gt : 64 / c ^ 2 < (m : ℝ) := by
    have h1 : Nat.ceil (64 / c ^ 2) + 1 ≤ m := le_max_right _ _
    have h2 : (Nat.ceil (64 / c ^ 2) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (64 / c ^ 2)]
  let i0 : Fin m := ⟨0, by omega⟩
  let x : Fin m → ℝ := fun i => if i = i0 then 1 else 0
  have hx_mem : ∀ i : Fin m, 0 ≤ x i ∧ x i ≤ 1 := by
    intro i
    dsimp only [x]
    split_ifs <;> norm_num
  have hsum : ∑ i : Fin m, x i = 1 := by
    simp [x]
  have hmean : sampleMean m 1 x = 1 / (m : ℝ) := by
    simp [sampleMean, hsum]
  have hε_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h := hbound m 1 x (by omega) (by omega) hx_mem ((m : ℝ) - 1) hε_pos
  have hcard : 1 ≤ (((Finset.univ : Finset (Fin m)).powersetCard 1).filter
      (fun S => (1 + ((m : ℝ) - 1)) * sampleMean m 1 x ≤ S.sum x)).card := by
    apply Finset.card_pos.mpr
    refine ⟨{i0}, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, Finset.card_singleton _⟩, ?_⟩
    rw [hmean, Finset.sum_singleton]
    have h1 : (1 + ((m : ℝ) - 1)) * (1 / (m : ℝ)) = 1 := by
      rw [add_sub_cancel, one_div, mul_inv_cancel₀ hm_ne]
    rw [h1]
    simp
  have htail : 1 / (m : ℝ) ≤ sampleTail m 1 x ((m : ℝ) - 1) := by
    rw [sampleTail, Nat.choose_one_right]
    have hcard_r : (1 : ℝ) ≤
        ((((Finset.univ : Finset (Fin m)).powersetCard 1).filter
          (fun S => (1 + ((m : ℝ) - 1)) * sampleMean m 1 x ≤ S.sum x)).card : ℝ) := by
      exact_mod_cast hcard
    exact div_le_div_of_nonneg_right hcard_r (le_of_lt hm_pos)
  set t : ℝ := c * ((m : ℝ) - 1) ^ 2 / (m : ℝ)
  have ht_nonneg : 0 ≤ t := by positivity
  have hexp_eq : -c * ((m : ℝ) - 1) ^ 2 * sampleMean m 1 x = -t := by
    rw [hmean]
    simp only [t]
    ring
  have hle_exp : 1 / (m : ℝ) ≤ Real.exp (-t) := by
    rw [← hexp_eq]
    exact htail.trans h
  have hexp_le : Real.exp t ≤ (m : ℝ) := by
    rw [Real.exp_neg, one_div] at hle_exp
    have hmul := mul_le_mul_of_nonneg_left hle_exp (le_of_lt (mul_pos hm_pos (Real.exp_pos t)))
    have h1 : (m : ℝ) * Real.exp t * (m : ℝ)⁻¹ = Real.exp t := by
      rw [mul_right_comm, mul_inv_cancel₀ hm_ne, one_mul]
    have h2 : (m : ℝ) * Real.exp t * (Real.exp t)⁻¹ = (m : ℝ) := by
      rw [mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero t), mul_one]
    linarith
  have ht_quad : 1 + t + t ^ 2 / 2 ≤ Real.exp t := Real.quadratic_le_exp_of_nonneg ht_nonneg
  have ht_lb : c * (m : ℝ) / 4 ≤ t := by
    have hsq : (m : ℝ) ^ 2 / 4 ≤ ((m : ℝ) - 1) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ c / (m : ℝ))
    have hL : c / (m : ℝ) * ((m : ℝ) ^ 2 / 4) = c * (m : ℝ) / 4 := by
      calc c / (m : ℝ) * ((m : ℝ) ^ 2 / 4)
          = c * (m : ℝ) / 4 * ((m : ℝ) / (m : ℝ)) := by ring
        _ = c * (m : ℝ) / 4 := by rw [div_self hm_ne, mul_one]
    have hR : c / (m : ℝ) * ((m : ℝ) - 1) ^ 2 = t := by
      simp only [t]
      ring
    linarith
  have hcm : 64 < (m : ℝ) * c ^ 2 := (div_lt_iff₀ (by positivity)).mp hm_gt
  have hcm4 : 0 ≤ c * (m : ℝ) / 4 := by positivity
  have ht_sq : 2 * (m : ℝ) < t ^ 2 / 2 := by
    have h1 : (c * (m : ℝ) / 4) ^ 2 / 2 ≤ t ^ 2 / 2 := by nlinarith
    have h2 : 2 * (m : ℝ) < (c * (m : ℝ) / 4) ^ 2 / 2 := by nlinarith
    linarith
  linarith
