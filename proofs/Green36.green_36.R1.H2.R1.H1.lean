import OMAReductions.R_Green36_green_36_R1_H2_R1

/-!
Proves the bridge from the natural-number power form to the real-power form of the
Green 36 reduction: the same witnesses work, because `x ^ d ≤ n ^ (2d+1)` and
`n ^ (2d-1) ≤ y ^ d` give `x ≤ n ^ (2 + 1/d)` and `n ^ (2 - 1/d) ≤ y` after taking
`d`-th roots (`Real.pow_rpow_inv_natCast`, `Real.rpow_mul`, `Real.rpow_le_rpow`).
-/

namespace Green36H1Bridge

lemma root_pow (n : ℝ) (hn : 0 ≤ n) (k d : ℕ) :
    ((n ^ k : ℝ) ^ ((d : ℝ)⁻¹)) = n ^ ((k : ℝ) / d) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn, div_eq_mul_inv]

lemma upper (x n : ℝ) (hx : 0 ≤ x) (hn : 0 ≤ n) (d : ℕ) (hd : 1 ≤ d)
    (h : x ^ d ≤ n ^ (2 * d + 1)) : x ≤ n ^ (2 + (1 : ℝ) / d) := by
  have hd0 : d ≠ 0 := by omega
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have h1 := Real.rpow_le_rpow (pow_nonneg hx d) h (inv_nonneg.mpr (Nat.cast_nonneg d))
  rw [Real.pow_rpow_inv_natCast hx hd0, root_pow n hn] at h1
  convert h1 using 2
  push_cast
  field_simp

lemma lower (y n : ℝ) (hy : 0 ≤ y) (hn : 0 ≤ n) (d : ℕ) (hd : 1 ≤ d)
    (h : n ^ (2 * d - 1) ≤ y ^ d) : n ^ (2 - (1 : ℝ) / d) ≤ y := by
  have hd0 : d ≠ 0 := by omega
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have h1 := Real.rpow_le_rpow (pow_nonneg hn _) h (inv_nonneg.mpr (Nat.cast_nonneg d))
  rw [Real.pow_rpow_inv_natCast hy hd0, root_pow n hn] at h1
  convert h1 using 2
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp

end Green36H1Bridge

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  intro hnat d N hd
  obtain ⟨n, hN, hn1, H, i1, i2, A, B, hH, hAB, hP⟩ := hnat d N hd
  refine ⟨n, hN, hn1, H, i1, i2, A, B, ?_, ?_, hP⟩
  · apply Green36H1Bridge.upper _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) d hd
    exact_mod_cast hH
  · intro i
    apply Green36H1Bridge.lower _ _ (by positivity) (Nat.cast_nonneg _) d hd
    exact_mod_cast hAB i
