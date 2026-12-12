import OMAStatements.S_mse_1726236

open OMA.S_mse_1726236

private lemma prime_factor_pos {p : ℕ} (hp : p.Prime) :
    0 < (1 - 1 / (p : ℚ))⁻¹ := by
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hpos : 0 < 1 - 1 / (p : ℚ) := by
    have hdiv : 1 / (p : ℚ) = (p : ℚ)⁻¹ := by rw [one_div]
    rw [hdiv]
    have hlt : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  exact inv_pos.mpr hpos

private lemma product_pos (n : ℕ) : 0 < product n := by
  unfold product
  apply Finset.prod_pos
  intro p hp
  by_cases hpp : p.Prime
  · simp only [hpp, if_true]
    exact prime_factor_pos hpp
  · simp only [hpp, if_false]
    exact zero_lt_one

private lemma product_succ_prime {p : ℕ} (hp : p.Prime) :
    product p - product (p - 1) = product (p - 1) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (p : ℚ) := by linarith
    exact ne_of_gt this
  have hpm1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have hpred : p - 1 + 1 = p := Nat.sub_add_cancel (le_of_lt hp.one_lt)
  have hprod : product p = product (p - 1) * (1 - 1 / (p : ℚ))⁻¹ := by
    unfold product
    rw [Finset.prod_range_succ]
    rw [hpred]
    simp [hp]
  have h1 : 1 - 1 / (p : ℚ) = ((p : ℚ) - 1) / (p : ℚ) := by
    field_simp [hp0]
  have hf : (1 - 1 / (p : ℚ))⁻¹ = (p : ℚ) / ((p : ℚ) - 1) := by
    rw [h1, inv_div]
  rw [hprod, hf]
  have key : (p : ℚ) / ((p : ℚ) - 1) - 1 = 1 / ((p : ℚ) - 1) := by
    field_simp
    ring
  calc product (p - 1) * ((p : ℚ) / ((p : ℚ) - 1)) - product (p - 1)
      = product (p - 1) * ((p : ℚ) / ((p : ℚ) - 1) - 1) := by ring
    _ = product (p - 1) * (1 / ((p : ℚ) - 1)) := by rw [key]
    _ = product (p - 1) / ((p : ℚ) - 1) := by ring

private lemma product_of_not_prime {n : ℕ} (hn : 0 < n) (hnp : ¬ n.Prime) :
    product n = product (n - 1) := by
  have hpred : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt hn)
  unfold product
  rw [Finset.prod_range_succ]
  rw [hpred]
  simp [hnp]

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  constructor
  · exact product_pos
  constructor
  · intro p hp
    exact product_succ_prime hp
  · intro n hn hnp
    exact product_of_not_prime hn hnp
