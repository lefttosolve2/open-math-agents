import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1

/-! Convert the integer dyadic bound into the eventual real estimate. -/

open Filter in
theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK, htail⟩ := h (r + 1) (by omega)
  refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨A, hA, hbound⟩ := htail k hk
  refine ⟨A, hA, ?_⟩
  let d := (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card
  have hreal : ((r : ℝ) + 1) * k * d ≤ (2 : ℝ) ^ k := by exact_mod_cast hbound
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply (le_div_iff₀ hkpos).mpr
  change (d : ℝ) * k ≤ ε * 2 ^ k
  have hscale := ((div_lt_iff₀ (by positivity : (0 : ℝ) < r + 1)).mp hr).le
  calc
    (d : ℝ) * k ≤ (ε * (r + 1)) * (d * k) := le_mul_of_one_le_left (by positivity) hscale
    _ = ε * (((r : ℝ) + 1) * k * d) := by ring
    _ ≤ ε * 2 ^ k := mul_le_mul_of_nonneg_left hreal hε.le
