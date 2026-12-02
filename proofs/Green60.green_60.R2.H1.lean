import OMAReductions.R_Green60_green_60_R2

-- Step Green60.green_60.R2.H1: hypothesis H1 of reduction Green60.green_60.R2
-- Credit: @ryanchard
-- Take c = 1 / k and extract k-th roots from |A|^(k+1) ≤ |A + A|^k.

open scoped Pointwise

theorem OMA.solution : OMA.R_Green60_green_60_R2.H1 := by
  rintro ⟨k, hk, h⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  intro A hA h2
  have hn := h A hA h2
  set n := A.card
  set s := (A + A).card
  have hnR : (n : ℝ) ^ (k + 1) ≤ (s : ℝ) ^ k := by exact_mod_cast hn
  have e1 : (n : ℝ) ^ (1 + 1 / (k : ℝ)) = ((n : ℝ) ^ (k + 1)) ^ (1 / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    field_simp
  have e2 : ((s : ℝ) ^ k) ^ (1 / (k : ℝ)) = (s : ℝ) := by
    rw [one_div]
    exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)
  rw [ge_iff_le, e1, ← e2]
  exact Real.rpow_le_rpow (by positivity) hnR (by positivity)
