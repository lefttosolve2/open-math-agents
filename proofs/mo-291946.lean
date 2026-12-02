import OMAStatements.S_mo_291946

lemma binomial_half_sum_nat_291946 (z : ℕ) :
    2 * (∑ i ∈ Finset.range z, (2 * z).choose i) + (2 * z).choose z = 4 ^ z := by
  let S := ∑ i ∈ Finset.range z, (2 * z).choose i
  let T := ∑ i ∈ Finset.range z, (2 * z).choose (2 * z - i)
  let U := ∑ i ∈ Finset.Ico (z + 1) (2 * z + 1), (2 * z).choose i
  have hsymm : T = S := by
    dsimp [T, S]
    apply Finset.sum_congr rfl
    intro i hi
    apply Nat.choose_symm
    have hlt : i < z := Finset.mem_range.mp hi
    omega
  have hupper : T = U := by
    dsimp [T, U]
    rw [Finset.range_eq_Ico,
      Finset.sum_Ico_reflect (fun j ↦ (2 * z).choose j) 0 (m := z) (n := 2 * z) (by omega)]
    congr
    omega
  have hsplit : (∑ i ∈ Finset.range (z + 1), (2 * z).choose i) = S + (2 * z).choose z := by
    dsimp [S]
    rw [Finset.sum_range_succ]
  have hfull : (∑ i ∈ Finset.range (z + 1), (2 * z).choose i) + U =
      ∑ i ∈ Finset.range (2 * z + 1), (2 * z).choose i := by
    dsimp [U]
    exact Finset.sum_range_add_sum_Ico (fun i ↦ (2 * z).choose i) (m := z + 1)
      (n := 2 * z + 1) (by omega)
  change 2 * S + (2 * z).choose z = 4 ^ z
  calc
    2 * S + (2 * z).choose z = (S + (2 * z).choose z) + S := by ring
    _ = (S + (2 * z).choose z) + T := by rw [hsymm]
    _ = (S + (2 * z).choose z) + U := by rw [hupper]
    _ = (∑ i ∈ Finset.range (z + 1), (2 * z).choose i) + U := by rw [hsplit]
    _ = ∑ i ∈ Finset.range (2 * z + 1), (2 * z).choose i := hfull
    _ = 2 ^ (2 * z) := Nat.sum_range_choose (2 * z)
    _ = 4 ^ z := by
      rw [pow_mul]
      rfl

lemma binomial_half_sum_reindex_291946 (z : ℕ) :
    (∑ k ∈ Finset.Icc 1 z, ((2 * z).choose (z - k) : ℚ)) =
      ((∑ i ∈ Finset.range z, (2 * z).choose i) : ℚ) := by
  rw [← Finset.Ico_add_one_right_eq_Icc 1 z]
  rw [Finset.sum_Ico_reflect (fun j ↦ (((2 * z).choose j : ℕ) : ℚ)) 1
    (m := z + 1) (n := z) (by omega)]
  have hlo : z + 1 - (z + 1) = 0 := by omega
  have hhi : z + 1 - 1 = z := by omega
  rw [hlo, hhi, Finset.range_eq_Ico, ← Nat.cast_sum]

theorem OMA.solution : type_of% @OMA.S_mo_291946.main := by
  intro z
  rw [binomial_half_sum_reindex_291946 z]
  have hnat := binomial_half_sum_nat_291946 z
  have hq : (2 : ℚ) * (∑ i ∈ Finset.range z, (((2 * z).choose i : ℕ) : ℚ)) +
      (((2 * z).choose z : ℕ) : ℚ) = (4 : ℚ) ^ z := by
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  linarith
