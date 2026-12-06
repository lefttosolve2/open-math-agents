import OMAReductions.R_Erdos854_erdos_854_parts_ii_R1

-- Step Erdos854.erdos_854.parts.ii.R1.H1: hypothesis H1 of reduction Erdos854.erdos_854.parts.ii.R1
-- Credit: @xor2k

open Filter

theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R1.H1 := by
  rintro ⟨D, hD, hfreq⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  refine ⟨(D : ℝ)⁻¹, by positivity, ?_⟩
  filter_upwards [hfreq] with k hk
  have hmax : Erdos854.maxGap (Erdos854.kthPrimorial k) ≤
      D * (Erdos854.gapSet (Erdos854.kthPrimorial k)).card := by
    unfold Erdos854.maxGap
    exact Finset.sup_le fun g hg => hk g hg
  have hmaxR : (Erdos854.maxGap (Erdos854.kthPrimorial k) : ℝ) ≤
      (D : ℝ) * ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ) := by
    exact_mod_cast hmax
  calc (D : ℝ)⁻¹ * (Erdos854.maxGap (Erdos854.kthPrimorial k) : ℝ)
      ≤ (D : ℝ)⁻¹ * ((D : ℝ) * ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hmaxR (by positivity)
    _ = ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ) := by field_simp
