import OMAStatements.S_mo_94143

open OMA.S_mo_94143


namespace OMA.S_mo_94143

lemma sum_Icc_one_id (k : ℕ) : (∑ l ∈ Finset.Icc 1 k, l) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      rw [ih]
      have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [h]
      rw [Nat.add_div_of_dvd_left (dvd_mul_right 2 (k + 1))]
      simp

/-- The `k`-th product in the `s = 1` case. -/

lemma prod_eq (k : ℕ) :
    ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ))
      = ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
  have hterm : ∀ l : ℕ, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) = (2 : ℝ)⁻¹ ^ l := by
    intro l
    simp
  simp_rw [hterm]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [sum_Icc_one_id]

/-- For every natural `k`, `k ≤ k * (k + 1) / 2`. -/

lemma le_div_two (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  cases k with
  | zero => simp
  | succ k =>
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      have h : (k + 1) * 2 ≤ (k + 1) * (k + 1 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith

/-- A rapidly decreasing power series is summable. -/

lemma summable_pow (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Summable (fun k : ℕ => a ^ (k * (k + 1) / 2)) := by
  have hgeom : Summable (fun k : ℕ => a ^ k) := by
    apply summable_geometric_of_norm_lt_one
    rw [Real.norm_eq_abs, abs_of_nonneg ha0]
    exact ha1
  refine Summable.of_nonneg_of_le (f := fun k : ℕ => a ^ k) ?_ ?_ hgeom
  · intro k
    positivity
  · intro k
    exact pow_le_pow_of_le_one ha0 ha1.le (le_div_two k)

end OMA.S_mo_94143

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  constructor
  · exact prod_eq
  · have hsum : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2)) :=
      summable_pow ((2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    simpa only [prod_eq] using hsum
