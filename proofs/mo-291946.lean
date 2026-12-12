import OMAStatements.S_mo_291946

open OMA.S_mo_291946


namespace OMA.S_mo_291946

lemma sum_range_choose_even_half (z : ℕ) :
    (∑ i ∈ Finset.range z, ((2 * z).choose i : ℚ)) =
      ((4 : ℚ) ^ z - ((2 * z).choose z : ℚ)) / 2 := by
  let f : ℕ → ℚ := fun i => ((2 * z).choose i : ℚ)
  have htotal : (∑ m ∈ Finset.range (2 * z + 1), f m) = (4 : ℚ) ^ z := by
    dsimp [f]
    rw [← Nat.cast_sum, Nat.sum_range_choose]
    norm_num [pow_mul]
  have hsplit : (∑ m ∈ Finset.range (2 * z + 1), f m) =
      (∑ i ∈ Finset.range z, f i) + f z +
        (∑ i ∈ Finset.Ico (z + 1) (2 * z + 1), f i) := by
    have h1 := Finset.sum_range_add_sum_Ico f (show z + 1 ≤ 2 * z + 1 by omega)
    have h2 := Finset.sum_range_succ f z
    rw [h2] at h1
    linarith
  have hupper : (∑ i ∈ Finset.Ico (z + 1) (2 * z + 1), f i) =
      ∑ i ∈ Finset.range z, f i := by
    have hrefl := Finset.sum_Ico_reflect f (z + 1) (m := 2 * z + 1) (n := 2 * z) (by omega)
    have h0 : 2 * z + 1 - (2 * z + 1) = 0 := by omega
    have hz : 2 * z + 1 - (z + 1) = z := by omega
    rw [h0, hz] at hrefl
    have hrefl' : (∑ j ∈ Finset.Ico (z + 1) (2 * z + 1), f (2 * z - j)) =
        ∑ j ∈ Finset.range z, f j := by
      rw [Finset.range_eq_Ico]
      exact hrefl
    rw [← hrefl']
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f]
    rw [Nat.choose_symm (show j ≤ 2 * z by
      have hj' : j < 2 * z + 1 := (Finset.mem_Ico.mp hj).2
      omega)]
  dsimp [f] at hsplit hupper
  linarith

/-- Reindexing `∑ k ∈ Icc 1 z` by `j = z - k`. -/

lemma sum_Icc_choose_eq_sum_range (z : ℕ) :
    (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) =
      ∑ i ∈ Finset.range z, ((2 * z).choose i : ℚ) := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.sum_Ico_eq_sum_range]
  have hz : z + 1 - 1 = z := by omega
  rw [hz]
  rw [← Finset.sum_range_reflect (fun i => ((2 * z).choose i : ℚ)) z]
  apply Finset.sum_congr rfl
  intro k hk
  exact congrArg (fun i : ℕ => ((2 * z).choose i : ℚ)) (by omega)

end OMA.S_mo_291946

theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  rw [sum_Icc_choose_eq_sum_range, sum_range_choose_even_half]
