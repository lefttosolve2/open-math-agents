import OMAReductions.R_Green60_green_60_R2

-- Step Green60.green_60.R2.H1: take c = 1/k; |A|^(1+1/k) = (|A|^(k+1))^(1/k) <= (|A+A|^k)^(1/k) = |A+A|.
-- Credit: @umutakova7

open Filter Asymptotics

open scoped Pointwise

theorem OMA.solution : OMA.R_Green60_green_60_R2.H1 := by
  rintro ⟨k, hk, h⟩
  refine ⟨1 / (k : ℝ), by positivity, fun A hA hA2 => ?_⟩
  have h1 : ((A.card : ℝ)) ^ (k + 1) ≤ (((A + A).card : ℕ) : ℝ) ^ k := by
    exact_mod_cast h A hA hA2
  have ha : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ ((A + A).card : ℕ) := Nat.cast_nonneg _
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [ge_iff_le]
  calc (A.card : ℝ) ^ (1 + 1 / (k : ℝ))
      = ((A.card : ℝ) ^ (k + 1)) ^ ((k : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
        congr 1
        push_cast
        field_simp
    _ ≤ ((((A + A).card : ℕ) : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = (((A + A).card : ℕ) : ℝ) := Real.pow_rpow_inv_natCast hb hk.ne'
