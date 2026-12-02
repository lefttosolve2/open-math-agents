import OMAStatements.S_mo_354390

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α hα hpoly n
  let b : ℤ := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋
  have hreal : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    have : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n =
        α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
    rw [this, hpoly, mul_zero]
  have hf0 : (⌊α ^ n⌋ : ℝ) ≤ α ^ n ∧ α ^ n < (⌊α ^ n⌋ : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hf1 : (⌊α ^ (n + 1)⌋ : ℝ) ≤ α ^ (n + 1) ∧ α ^ (n + 1) < (⌊α ^ (n + 1)⌋ : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hf2 : (⌊α ^ (n + 2)⌋ : ℝ) ≤ α ^ (n + 2) ∧ α ^ (n + 2) < (⌊α ^ (n + 2)⌋ : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hf3 : (⌊α ^ (n + 3)⌋ : ℝ) ≤ α ^ (n + 3) ∧ α ^ (n + 3) < (⌊α ^ (n + 3)⌋ : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hb_cast : (b : ℝ) = (⌊α ^ (n + 3)⌋ : ℝ) - 2 * (⌊α ^ (n + 2)⌋ : ℝ) +
      (⌊α ^ (n + 1)⌋ : ℝ) - (⌊α ^ n⌋ : ℝ) := by
    dsimp [b]; push_cast; ring
  have hb_gt : (-2 : ℝ) < (b : ℝ) := by linarith
  have hb_lt : (b : ℝ) < (3 : ℝ) := by linarith
  have hb_lo : (-2 : ℤ) ≤ b := by
    have : (-2 : ℤ) < b := by exact_mod_cast hb_gt
    omega
  have hb_hi : b ≤ 3 := by
    have : b < 3 := by exact_mod_cast hb_lt
    omega
  have hmem : b ∈ Finset.Icc (-2 : ℤ) 3 := Finset.mem_Icc.mpr ⟨hb_lo, hb_hi⟩
  rw [← Finset.mul_prod_erase _ _ hmem, sub_self, zero_mul]
