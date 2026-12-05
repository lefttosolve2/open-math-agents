import OMAStatements.S_oeis_a019952

open OMA.S_oeis_a019952

private theorem digit_one : digit 1 = 1 := by
  have hroot_pos : 0 ≤ Real.sqrt (5 : ℝ) := Real.sqrt_nonneg _
  have hroot_sq : (Real.sqrt (5 : ℝ)) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hroot_lt : Real.sqrt (5 : ℝ) < 3 := by nlinarith
  have hnonneg : 0 ≤ (25 : ℝ) + 10 * Real.sqrt 5 := by positivity
  have hs := Real.sq_sqrt hnonneg
  have hp := Real.sqrt_nonneg (25 + 10 * Real.sqrt 5)
  have ht₁ : 1 ≤ target := by unfold target; nlinarith
  have ht₂ : target < 2 := by unfold target; nlinarith
  have hf : ⌊target⌋₊ = 1 := by
    apply (Nat.floor_eq_iff (by linarith)).mpr
    constructor <;> norm_num <;> linarith
  norm_num [digit, hf]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a019952.main) := by
  rintro ⟨a, b, _, _, ha, hb, _, _, _, _, _, _, _, _, _, hsum, _⟩
  have h := hsum 1 (by decide)
  rw [ha, hb, digit_one] at h
  omega
