import OMAStatements.S_mo_354390

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α hα hpoly n
  set k : ℤ := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ with hk
  have hrel : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    have e : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n =
        α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
    rw [e, hpoly, mul_zero]
  have a3 := Int.floor_le (α ^ (n + 3))
  have b3 := Int.lt_floor_add_one (α ^ (n + 3))
  have a2 := Int.floor_le (α ^ (n + 2))
  have b2 := Int.lt_floor_add_one (α ^ (n + 2))
  have a1 := Int.floor_le (α ^ (n + 1))
  have b1 := Int.lt_floor_add_one (α ^ (n + 1))
  have a0 := Int.floor_le (α ^ n)
  have b0 := Int.lt_floor_add_one (α ^ n)
  have hkr : (k : ℝ) = (⌊α ^ (n + 3)⌋ : ℝ) - 2 * (⌊α ^ (n + 2)⌋ : ℝ) + (⌊α ^ (n + 1)⌋ : ℝ) -
      (⌊α ^ n⌋ : ℝ) := by rw [hk]; push_cast; ring
  have hlo : -2 < k := by
    have : (-2 : ℝ) < (k : ℝ) := by rw [hkr]; linarith
    exact_mod_cast this
  have hhi : k < 3 := by
    have : (k : ℝ) < 3 := by rw [hkr]; linarith
    exact_mod_cast this
  apply Finset.prod_eq_zero (i := k)
  · rw [Finset.mem_Icc]
    omega
  · exact sub_self k
