import OMAStatements.S_mse_1726236
-- Credit: @longvvy

open OMA.S_mse_1726236 in
theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  have step : ∀ q : ℕ, product (q + 1) =
      product q * (if (q + 1).Prime then (1 - 1 / ((q + 1 : ℕ) : ℚ))⁻¹ else 1) := by
    intro q
    unfold product
    rw [Finset.prod_range_succ (n := q + 1)]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simp [product]
    | succ q ih =>
      rw [step]
      refine mul_pos ih ?_
      split_ifs with hp
      · have h1 : (1 : ℚ) < ((q + 1 : ℕ) : ℚ) := by exact_mod_cast hp.one_lt
        have h2 : 1 / ((q + 1 : ℕ) : ℚ) < 1 := by
          rw [div_lt_one (by linarith)]; exact h1
        exact inv_pos.2 (by linarith)
      · norm_num
  · intro p hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast (by have := hp.two_le; omega : 1 ≤ q)
    rw [step, if_pos hp, Nat.add_sub_cancel]
    have h0 : (q : ℚ) ≠ 0 := by positivity
    have h1 : (q : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    have key : (1 - 1 / ((q : ℚ) + 1))⁻¹ = ((q : ℚ) + 1) / q := by
      have h5 : (1 - 1 / ((q : ℚ) + 1)) = q / ((q : ℚ) + 1) := by
        first | (field_simp; ring) | field_simp
      rw [h5, inv_div]
    rw [key, show ((q : ℚ) + 1 - 1) = q by ring]
    first | (field_simp; ring) | field_simp
  · intro n hn hnp
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
    rw [step, if_neg hnp, mul_one, Nat.add_sub_cancel]